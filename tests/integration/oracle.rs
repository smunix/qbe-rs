#[path = "common.rs"]
mod common;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::process::Command;

use itertools::Itertools;

const EXPECTED_UPSTREAM_LICENSE: &str = "\u{a9} 2015-2026 Quentin Carbonneaux <quentin@c9x.me>\n\
\n\
Permission is hereby granted, free of charge, to any person obtaining a\n\
copy of this software and associated documentation files (the \"Software\"),\n\
to deal in the Software without restriction, including without limitation\n\
the rights to use, copy, modify, merge, publish, distribute, sublicense,\n\
and/or sell copies of the Software, and to permit persons to whom the\n\
Software is furnished to do so, subject to the following conditions:\n\
\n\
The above copyright notice and this permission notice shall be included in\n\
all copies or substantial portions of the Software.\n\
\n\
THE SOFTWARE IS PROVIDED \"AS IS\", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR\n\
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,\n\
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT.  IN NO EVENT SHALL\n\
THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER\n\
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING\n\
FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER\n\
DEALINGS IN THE SOFTWARE.\n";

const EXPECTED_MANDEL_OUTPUT: &str = concat!(
    "                                                               \n",
    "                                                               \n",
    "                                                               \n",
    "                                                               \n",
    "                               *                               \n",
    "                              ****                             \n",
    "                              ****                             \n",
    "                              ***                              \n",
    "                             *****                             \n",
    "                            *********                          \n",
    "                          ************                         \n",
    "                       *****************                       \n",
    "                        ****************                       \n",
    "                        ***************                        \n",
    "                        ****************                       \n",
    "                        ****************                       \n",
    "                       *****************                       \n",
    "                        ****************                       \n",
    "                        ****************                       \n",
    "                         **************                        \n",
    "                         *************                         \n",
    "                          ************                         \n",
    "                           *********                           \n",
    "                             *****                             \n",
    "                           ***********                         \n",
    "                        *****************                      \n",
    "                     **********************                    \n",
    "                  * *********************** **                 \n",
    "                  ***************************                  \n",
    "                 *****************************                 \n",
    "              * *******************************  **            \n",
    "             ** ***********************************            \n",
    "             *********************************** *             \n",
    "              ***********************************              \n",
    "             *************************************             \n",
    "             *************************************             \n",
    "            ***************************************            \n",
    "            ***************************************            \n",
    "            ***************************************            \n",
    "            ****************************************           \n",
    "      *     ****************************************           \n",
    "      ********************************************** ****      \n",
    "      ****************************************************     \n",
    "    * *****************************************************    \n",
    "    * *****************************************************    \n",
    "      ***** **************************************** ****      \n",
    "        *   ****************************************    *      \n",
    "            ****************************************           \n",
    "            ***************************************            \n",
    "           ****************************************            \n",
    "             ***************************************           \n",
    "            ****************************************           \n",
    "              ************************************             \n",
    "              ***********************************              \n",
    "               *********************************               \n",
    "              ************************************             \n",
    "              *** ************* ************** ***             \n",
    "                   ***********   ************   **             \n",
    "                     ********      ********                    \n",
    "                    **                *   *                    \n",
    "                                                               \n",
    "                                                               \n",
    "                                                               \n",
);

#[test]
fn verify_workspace_dag_is_acyclic_six_crates() {
    let output = Command::new(env!("CARGO"))
        .args(["metadata", "--no-deps", "--format-version", "1"])
        .current_dir(common::workspace_root())
        .output()
        .expect("cargo metadata invocation must succeed");

    assert_eq!(output.status.code(), Some(0));
    let stdout = String::from_utf8(output.stdout).expect("cargo metadata emits valid UTF-8");

    let actual_dag = common::parse_workspace_normal_deps(&stdout)
        .expect("cargo metadata JSON must parse cleanly");

    let expected_dag = BTreeMap::from([
        ("qbe-cli".to_string(), vec!["qbe-driver".to_string()]),
        (
            "qbe-driver".to_string(),
            vec![
                "qbe-ir".to_string(),
                "qbe-opt".to_string(),
                "qbe-parse".to_string(),
                "qbe-target".to_string(),
            ],
        ),
        ("qbe-ir".to_string(), vec![]),
        ("qbe-opt".to_string(), vec!["qbe-ir".to_string()]),
        ("qbe-parse".to_string(), vec!["qbe-ir".to_string()]),
        (
            "qbe-target".to_string(),
            vec!["qbe-ir".to_string(), "qbe-opt".to_string()],
        ),
    ]);
    assert_eq!(actual_dag, expected_dag);

    let topo = common::topological_sort(&actual_dag);
    assert_eq!(
        topo,
        Ok(vec![
            "qbe-ir".to_string(),
            "qbe-opt".to_string(),
            "qbe-parse".to_string(),
            "qbe-target".to_string(),
            "qbe-driver".to_string(),
            "qbe-cli".to_string(),
        ])
    );

    let cyclic = BTreeMap::from([
        ("a".to_string(), vec!["b".to_string()]),
        ("b".to_string(), vec!["a".to_string()]),
    ]);
    assert_eq!(
        common::topological_sort(&cyclic),
        Err("cycle detected in workspace crate DAG involving: a, b".to_string())
    );
}

#[test]
fn verify_vendored_fixture_inventory() {
    let dir = common::fixture_dir();
    let license_path = dir.join("LICENSE");
    let license_text = fs::read_to_string(&license_path).unwrap_or_else(|err| {
        panic!(
            "missing vendored LICENSE at {}: {err}",
            license_path.display()
        )
    });
    assert_eq!(license_text, EXPECTED_UPSTREAM_LICENSE);

    let entries = fs::read_dir(&dir)
        .unwrap_or_else(|err| panic!("failed to read {}: {err}", dir.display()))
        .map(|entry| {
            entry
                .expect("dir entry readable")
                .file_name()
                .into_string()
                .expect("fixture filename is valid UTF-8")
        })
        .filter(|name| name != "LICENSE")
        .sorted()
        .collect_vec();

    let active_ssa = entries
        .iter()
        .filter(|name| name.ends_with(".ssa") && !name.starts_with('_'))
        .cloned()
        .collect_vec();
    let underscore_ssa = entries
        .iter()
        .filter(|name| name.ends_with(".ssa") && name.starts_with('_'))
        .cloned()
        .collect_vec();
    let other_files = entries
        .iter()
        .filter(|name| !name.ends_with(".ssa"))
        .cloned()
        .collect_vec();

    assert_eq!(
        (
            entries.len(),
            active_ssa.len(),
            underscore_ssa.len(),
            other_files
        ),
        (77, 59, 17, vec!["_slow.qbe".to_string()])
    );

    let slow_lines = fs::read_to_string(dir.join("_slow.qbe"))
        .expect("_slow.qbe must be readable")
        .lines()
        .count();
    assert_eq!(slow_lines, 35_762);

    let active_contents: Vec<(String, String)> = active_ssa
        .iter()
        .map(|name| {
            let content = fs::read_to_string(dir.join(name))
                .unwrap_or_else(|err| panic!("failed to read {name}: {err}"));
            (name.clone(), content)
        })
        .collect();

    let targets = [
        "amd64_sysv",
        "amd64_apple",
        "amd64_win",
        "arm64",
        "arm64_apple",
        "rv64",
    ];

    let active_counts: BTreeMap<&str, usize> = targets
        .into_iter()
        .map(|target| {
            let count = active_contents
                .iter()
                .filter(|(_, src)| !common::is_skipped(src, target))
                .count();
            (target, count)
        })
        .collect();

    assert_eq!(
        active_counts,
        BTreeMap::from([
            ("amd64_apple", 59),
            ("amd64_sysv", 59),
            ("amd64_win", 56),
            ("arm64", 58),
            ("arm64_apple", 58),
            ("rv64", 58),
        ])
    );

    let skipped_files: BTreeMap<&str, Vec<String>> = targets
        .into_iter()
        .map(|target| {
            let skipped = active_contents
                .iter()
                .filter(|(_, src)| common::is_skipped(src, target))
                .map(|(name, _)| name.clone())
                .collect_vec();
            (target, skipped)
        })
        .collect();

    assert_eq!(
        skipped_files,
        BTreeMap::from([
            ("amd64_apple", vec![]),
            ("amd64_sysv", vec![]),
            (
                "amd64_win",
                vec![
                    "conaddr.ssa".to_string(),
                    "dark.ssa".to_string(),
                    "tls.ssa".to_string(),
                ],
            ),
            ("arm64", vec!["dark.ssa".to_string()]),
            ("arm64_apple", vec!["dark.ssa".to_string()]),
            ("rv64", vec!["dark.ssa".to_string()]),
        ])
    );
}

#[test]
fn verify_tools_test_sh_oracle_semantics() {
    let dir = common::fixture_dir();

    let mandel_src =
        fs::read_to_string(dir.join("mandel.ssa")).expect("vendored mandel.ssa must exist");
    let mandel_output = common::extract_section(&mandel_src, "output");
    assert_eq!(mandel_output, EXPECTED_MANDEL_OUTPUT);
    assert_eq!(common::extract_section(&mandel_src, "driver"), "");

    assert_eq!(
        common::check_run_outcome(&mandel_output, Some(0), &mandel_output),
        Ok(())
    );
    let mandel_crlf = mandel_output.replace('\n', "\r\n");
    assert_eq!(
        common::check_run_outcome(&mandel_output, Some(0), &mandel_crlf),
        Ok(())
    );

    let puts10_src =
        fs::read_to_string(dir.join("puts10.ssa")).expect("vendored puts10.ssa must exist");
    let puts10_output = common::extract_section(&puts10_src, "output");
    assert_eq!(puts10_output, "0\n1\n2\n3\n4\n5\n6\n7\n8\n9\n");
    assert_eq!(common::extract_section(&puts10_src, "driver"), "");

    assert_eq!(
        common::check_run_outcome(&puts10_output, Some(2), &puts10_output),
        Ok(())
    );
    assert_eq!(
        common::check_run_outcome(&puts10_output, None, &puts10_output),
        Err("process terminated by signal".to_string())
    );
    assert_eq!(
        common::check_run_outcome(&puts10_output, Some(0), "0\n1\n"),
        Err(format!(
            "stdout mismatch:\nexpected:\n{puts10_output}\nactual:\n0\n1\n"
        ))
    );

    assert_eq!(common::check_run_outcome("", Some(0), ""), Ok(()));
    assert_eq!(
        common::check_run_outcome("", Some(2), ""),
        Err("expected exit status 0, got Some(2)".to_string())
    );
    assert_eq!(
        common::check_run_outcome("", None, ""),
        Err("expected exit status 0, got None".to_string())
    );
}

#[test]
fn verify_zero_process_exit_in_libraries() {
    let crates_dir = common::workspace_root().join("crates");
    let library_crates = ["qbe-driver", "qbe-ir", "qbe-opt", "qbe-parse", "qbe-target"];

    let scanned: Vec<(&str, std::path::PathBuf)> = library_crates
        .into_iter()
        .flat_map(|crate_name| {
            let src_dir = crates_dir.join(crate_name).join("src");
            common::collect_rust_sources(&src_dir)
                .into_iter()
                .map(move |path| (crate_name, path))
        })
        .collect();

    let scanned_crates: BTreeSet<&str> = scanned.iter().map(|(name, _)| *name).collect();
    assert_eq!(scanned_crates, BTreeSet::from(library_crates));

    let hits: Vec<(String, usize, String)> = scanned
        .into_iter()
        .flat_map(|(_, path)| {
            let content = fs::read_to_string(&path)
                .unwrap_or_else(|err| panic!("failed to read {}: {err}", path.display()));
            let rel = path
                .strip_prefix(common::workspace_root())
                .unwrap_or(&path)
                .display()
                .to_string();
            content
                .lines()
                .enumerate()
                .filter(|(_, line)| line.contains("process::exit"))
                .map(move |(idx, line)| (rel.clone(), idx + 1, line.trim().to_string()))
                .collect_vec()
        })
        .collect();

    assert_eq!(hits, Vec::<(String, usize, String)>::new());
}
