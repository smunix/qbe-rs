#![allow(dead_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::iter;
use std::path::{Path, PathBuf};

use itertools::Itertools;

pub fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("qbe-cli manifest resides under crates/qbe-cli")
        .to_path_buf()
}

pub fn fixture_dir() -> PathBuf {
    workspace_root().join("tests").join("fixtures").join("qbe")
}

/// Extracts `# >>> <marker>` .. `# <<<` blocks following `tools/test.sh:145-156`.
pub fn extract_section(src: &str, marker: &str) -> String {
    let start_prefix = format!("# >>> {marker}");
    let (_, lines) = src
        .lines()
        .fold((false, Vec::new()), |(in_section, mut acc), line| {
            if line.starts_with(&start_prefix) {
                (true, acc)
            } else if line.starts_with("# <<<") {
                (false, acc)
            } else if in_section {
                let without_prefix = line.strip_prefix("# ").unwrap_or(line);
                let cleaned = without_prefix.strip_suffix('#').unwrap_or(without_prefix);
                acc.push(cleaned);
                (true, acc)
            } else {
                (false, acc)
            }
        });

    if lines.is_empty() {
        String::new()
    } else {
        let mut joined = lines.into_iter().join("\n");
        joined.push('\n');
        joined
    }
}

/// Matches line-1 `# skip ... <target>` filtering from `tools/test.sh:169-170`.
pub fn is_skipped(src: &str, target: &str) -> bool {
    src.lines()
        .next()
        .and_then(|first| first.split_once("skip"))
        .is_some_and(|(_, rest)| {
            rest.starts_with(char::is_whitespace)
                && rest.split_whitespace().any(|token| token == target)
        })
}

/// Evaluates process stdout and exit status per `tools/test.sh:205-214`.
pub fn check_run_outcome(
    expected_stdout: &str,
    exit_code: Option<i32>,
    actual_stdout: &str,
) -> Result<(), String> {
    if expected_stdout.is_empty() {
        if exit_code == Some(0) {
            Ok(())
        } else {
            Err(format!("expected exit status 0, got {exit_code:?}"))
        }
    } else if exit_code.is_none() {
        Err("process terminated by signal".to_string())
    } else {
        let normalized = actual_stdout.replace('\r', "");
        if normalized == expected_stdout {
            Ok(())
        } else {
            Err(format!(
                "stdout mismatch:\nexpected:\n{expected_stdout}\nactual:\n{normalized}"
            ))
        }
    }
}

pub fn collect_rust_sources(dir: &Path) -> Vec<PathBuf> {
    let entries = fs::read_dir(dir)
        .unwrap_or_else(|err| panic!("failed to read directory {}: {err}", dir.display()));
    entries
        .map(|entry| entry.expect("directory entry readable").path())
        .flat_map(|path| {
            if path.is_dir() {
                collect_rust_sources(&path)
            } else if path.extension().is_some_and(|ext| ext == "rs") {
                vec![path]
            } else {
                Vec::new()
            }
        })
        .sorted()
        .collect_vec()
}

/// Parses `cargo metadata --no-deps --format-version 1` JSON and extracts normal
/// (`dep.kind.is_none()`) intra-workspace dependencies per crate.
pub fn parse_workspace_normal_deps(
    metadata_json: &str,
) -> Result<BTreeMap<String, Vec<String>>, String> {
    let root = parse_json(metadata_json)?;
    let packages = root
        .as_object()?
        .get("packages")
        .ok_or_else(|| "missing 'packages' field in cargo metadata".to_string())?
        .as_array()?;

    let member_names: BTreeSet<String> = packages
        .iter()
        .map(|pkg| {
            pkg.as_object()?
                .get("name")
                .ok_or_else(|| "package missing 'name'".to_string())?
                .as_str()
                .map(str::to_string)
        })
        .collect::<Result<_, _>>()?;

    packages
        .iter()
        .map(|pkg| {
            let obj = pkg.as_object()?;
            let pkg_name = obj
                .get("name")
                .ok_or_else(|| "package missing 'name'".to_string())?
                .as_str()?
                .to_string();
            let deps = obj
                .get("dependencies")
                .ok_or_else(|| format!("package '{pkg_name}' missing 'dependencies'"))?
                .as_array()?;

            let normal_workspace_deps = deps
                .iter()
                .map(|dep| {
                    let dep_obj = dep.as_object()?;
                    let name = dep_obj
                        .get("name")
                        .ok_or_else(|| "dependency missing 'name'".to_string())?
                        .as_str()?
                        .to_string();
                    let kind = match dep_obj.get("kind") {
                        None | Some(JsonValue::Null) => None,
                        Some(JsonValue::String(s)) => Some(s.clone()),
                        Some(_) => {
                            return Err(format!("dependency '{name}' has non-string 'kind'"));
                        }
                    };
                    Ok((name, kind))
                })
                .collect::<Result<Vec<_>, String>>()?
                .into_iter()
                .filter(|(name, kind)| kind.is_none() && member_names.contains(name))
                .map(|(name, _)| name)
                .sorted()
                .unique()
                .collect_vec();

            Ok((pkg_name, normal_workspace_deps))
        })
        .collect()
}

/// Kahn's topological sort with deterministic lexicographic ordering.
pub fn topological_sort(dag: &BTreeMap<String, Vec<String>>) -> Result<Vec<String>, String> {
    let mut in_degree: BTreeMap<String, usize> = dag
        .iter()
        .map(|(node, deps)| (node.clone(), deps.len()))
        .collect();

    let dependents: BTreeMap<String, Vec<String>> = dag
        .iter()
        .flat_map(|(node, deps)| deps.iter().map(move |dep| (dep.clone(), node.clone())))
        .into_group_map()
        .into_iter()
        .collect();

    let mut ready: BTreeSet<String> = in_degree
        .iter()
        .filter(|(_, deg)| **deg == 0)
        .map(|(node, _)| node.clone())
        .collect();

    let order: Vec<String> = iter::from_fn(|| {
        let next = ready.pop_first()?;
        if let Some(children) = dependents.get(&next) {
            children.iter().for_each(|child| {
                if let Some(deg) = in_degree.get_mut(child) {
                    *deg -= 1;
                    if *deg == 0 {
                        ready.insert(child.clone());
                    }
                }
            });
        }
        Some(next)
    })
    .collect();

    if order.len() == dag.len() {
        Ok(order)
    } else {
        let remaining = in_degree
            .into_iter()
            .filter(|(_, deg)| *deg > 0)
            .map(|(node, _)| node)
            .join(", ");
        Err(format!(
            "cycle detected in workspace crate DAG involving: {remaining}"
        ))
    }
}

#[derive(Debug)]
enum JsonValue {
    Null,
    Bool(bool),
    Number,
    String(String),
    Array(Vec<JsonValue>),
    Object(BTreeMap<String, JsonValue>),
}

impl JsonValue {
    fn as_object(&self) -> Result<&BTreeMap<String, JsonValue>, String> {
        match self {
            Self::Object(map) => Ok(map),
            _ => Err("expected JSON object".to_string()),
        }
    }

    fn as_array(&self) -> Result<&[JsonValue], String> {
        match self {
            Self::Array(items) => Ok(items),
            _ => Err("expected JSON array".to_string()),
        }
    }

    fn as_str(&self) -> Result<&str, String> {
        match self {
            Self::String(s) => Ok(s.as_str()),
            _ => Err("expected JSON string".to_string()),
        }
    }
}

struct JsonCursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonCursor<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            bytes: input.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        let offset = self.bytes[self.pos..]
            .iter()
            .position(|b| !b.is_ascii_whitespace())
            .unwrap_or(self.bytes.len() - self.pos);
        self.pos += offset;
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn bump(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos += 1;
        Some(b)
    }

    fn expect_literal(&mut self, literal: &[u8]) -> Result<(), String> {
        if self.bytes[self.pos..].starts_with(literal) {
            self.pos += literal.len();
            Ok(())
        } else {
            Err(format!(
                "expected '{}' at byte {}",
                String::from_utf8_lossy(literal),
                self.pos
            ))
        }
    }

    fn parse_value(&mut self) -> Result<JsonValue, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'n') => {
                self.expect_literal(b"null")?;
                Ok(JsonValue::Null)
            }
            Some(b't') => {
                self.expect_literal(b"true")?;
                Ok(JsonValue::Bool(true))
            }
            Some(b'f') => {
                self.expect_literal(b"false")?;
                Ok(JsonValue::Bool(false))
            }
            Some(b'"') => self.parse_string().map(JsonValue::String),
            Some(b'[') => self.parse_array().map(JsonValue::Array),
            Some(b'{') => self.parse_object().map(JsonValue::Object),
            Some(b'-' | b'0'..=b'9') => {
                self.parse_number()?;
                Ok(JsonValue::Number)
            }
            Some(other) => Err(format!(
                "unexpected byte '{}' at byte {}",
                other as char, self.pos
            )),
            None => Err("unexpected end of JSON input".to_string()),
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.bump() != Some(b'"') {
            return Err(format!("expected '\"' at byte {}", self.pos));
        }
        let mut out = String::new();
        let mut closed = false;
        iter::from_fn(|| {
            if closed {
                return None;
            }
            match self.bump() {
                None => Some(Err("unterminated JSON string".to_string())),
                Some(b'"') => {
                    closed = true;
                    None
                }
                Some(b'\\') => Some(self.parse_escape(&mut out)),
                Some(first) => {
                    let start = self.pos - 1;
                    let char_len = utf8_char_len(first);
                    let end = start + char_len;
                    if end > self.bytes.len() {
                        return Some(Err("truncated UTF-8 sequence in JSON string".to_string()));
                    }
                    self.pos = end;
                    match std::str::from_utf8(&self.bytes[start..end]) {
                        Ok(s) => {
                            out.push_str(s);
                            Some(Ok(()))
                        }
                        Err(err) => Some(Err(format!("invalid UTF-8 in JSON string: {err}"))),
                    }
                }
            }
        })
        .try_for_each(|step| step)?;
        Ok(out)
    }

    fn parse_escape(&mut self, out: &mut String) -> Result<(), String> {
        match self.bump() {
            Some(b'"') => out.push('"'),
            Some(b'\\') => out.push('\\'),
            Some(b'/') => out.push('/'),
            Some(b'b') => out.push('\u{0008}'),
            Some(b'f') => out.push('\u{000C}'),
            Some(b'n') => out.push('\n'),
            Some(b'r') => out.push('\r'),
            Some(b't') => out.push('\t'),
            Some(b'u') => {
                let code = self.parse_hex4()?;
                let ch = char::from_u32(u32::from(code)).unwrap_or(char::REPLACEMENT_CHARACTER);
                out.push(ch);
            }
            Some(other) => {
                return Err(format!(
                    "invalid JSON escape '\\{}' at byte {}",
                    other as char, self.pos
                ));
            }
            None => return Err("unterminated JSON escape".to_string()),
        }
        Ok(())
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        let end = self.pos + 4;
        let slice = self
            .bytes
            .get(self.pos..end)
            .ok_or_else(|| "truncated \\u escape".to_string())?;
        self.pos = end;
        let hex = std::str::from_utf8(slice).map_err(|err| err.to_string())?;
        u16::from_str_radix(hex, 16).map_err(|err| format!("invalid \\u escape '{hex}': {err}"))
    }

    fn parse_number(&mut self) -> Result<(), String> {
        let len = self.bytes[self.pos..]
            .iter()
            .position(|b| !matches!(b, b'0'..=b'9' | b'-' | b'+' | b'.' | b'e' | b'E'))
            .unwrap_or(self.bytes.len() - self.pos);
        if len == 0 {
            return Err(format!("expected JSON number at byte {}", self.pos));
        }
        self.pos += len;
        Ok(())
    }

    fn parse_array(&mut self) -> Result<Vec<JsonValue>, String> {
        self.bump();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.bump();
            return Ok(Vec::new());
        }
        let mut done = false;
        iter::from_fn(|| {
            if done {
                return None;
            }
            let item = match self.parse_value() {
                Ok(v) => v,
                Err(err) => {
                    done = true;
                    return Some(Err(err));
                }
            };
            self.skip_ws();
            match self.bump() {
                Some(b',') => Some(Ok(item)),
                Some(b']') => {
                    done = true;
                    Some(Ok(item))
                }
                other => {
                    done = true;
                    Some(Err(format!(
                        "expected ',' or ']' in array at byte {}, got {other:?}",
                        self.pos
                    )))
                }
            }
        })
        .collect()
    }

    fn parse_object(&mut self) -> Result<BTreeMap<String, JsonValue>, String> {
        self.bump();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.bump();
            return Ok(BTreeMap::new());
        }
        let mut done = false;
        iter::from_fn(|| {
            if done {
                return None;
            }
            self.skip_ws();
            let key = match self.parse_string() {
                Ok(k) => k,
                Err(err) => {
                    done = true;
                    return Some(Err(err));
                }
            };
            self.skip_ws();
            if self.bump() != Some(b':') {
                done = true;
                return Some(Err(format!("expected ':' at byte {}", self.pos)));
            }
            let val = match self.parse_value() {
                Ok(v) => v,
                Err(err) => {
                    done = true;
                    return Some(Err(err));
                }
            };
            self.skip_ws();
            match self.bump() {
                Some(b',') => Some(Ok((key, val))),
                Some(b'}') => {
                    done = true;
                    Some(Ok((key, val)))
                }
                other => {
                    done = true;
                    Some(Err(format!(
                        "expected ',' or '}}' in object at byte {}, got {other:?}",
                        self.pos
                    )))
                }
            }
        })
        .collect()
    }
}

fn utf8_char_len(first: u8) -> usize {
    if first & 0x80 == 0 {
        1
    } else if first & 0xE0 == 0xC0 {
        2
    } else if first & 0xF0 == 0xE0 {
        3
    } else {
        4
    }
}

fn parse_json(input: &str) -> Result<JsonValue, String> {
    let mut cursor = JsonCursor::new(input);
    let value = cursor.parse_value()?;
    cursor.skip_ws();
    if cursor.pos != cursor.bytes.len() {
        return Err(format!("trailing JSON bytes at byte {}", cursor.pos));
    }
    Ok(value)
}
