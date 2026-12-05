// Offline Publication-Grade Systems Architecture Template for qbe-rs
// O'Reilly Crown Quarto (504pt x 661.5pt) & Simon Marlow Systems Standard
// Author Attribution: Providence Salumu, Principal Systems Engineer
// Hermetic Nix Typst 0.15+: zero external Typst packages, zero system fonts, zero ASCII art

// --- Font Families (Nix-pinned Libertinus + Ubuntu Classic) ---
#let text-font = ("Libertinus Serif",)
#let heading-font = ("Ubuntu",)
#let code-font = ("Ubuntu Mono",)
#let math-font = ("Libertinus Math", "New Computer Modern Math")

// --- O'Reilly Color Palette ---
#let oreilly-black = rgb("#111111")
#let oreilly-charcoal = rgb("#1a1a1a")
#let oreilly-red = rgb("#a91c1c")
#let oreilly-muted = rgb("#555555")
#let oreilly-slate = rgb("#475569")
#let oreilly-border = rgb("#cccccc")
#let oreilly-bg-subtle = rgb("#fafafa")

// Extract plain text recursively from Typst content for heading classification
#let plain-text(c) = {
  if type(c) == str {
    c
  } else if c == none {
    ""
  } else if c.has("text") {
    c.text
  } else if c.has("children") {
    c.children.map(plain-text).join()
  } else if c.has("body") {
    plain-text(c.body)
  } else {
    ""
  }
}

// --- Simon Marlow Circular Code Callout Badge ---
#let callout-badge(n) = box(
  baseline: 12%,
  circle(
    radius: 4.1pt,
    fill: oreilly-black,
    align(
      center + horizon,
      text(
        fill: white,
        size: if n > 9 { 4.9pt } else { 6.0pt },
        font: heading-font,
        weight: "bold",
      )[#n],
    ),
  ),
)

// --- Hanging-Indent Code Callout Explanation Grid ---
#let code-callouts(..items) = {
  v(5pt)
  grid(
    columns: (22pt, 1fr),
    row-gutter: 6.5pt,
    align: (left + top, left + top),
    ..items
      .pos()
      .enumerate()
      .map(((idx, it)) => {
        let (n, body) = if type(it) == array { (it.at(0), it.at(1)) } else { (idx + 1, it) }
        (
          box(inset: (top: 1.0pt), callout-badge(n)),
          text(font: text-font, size: 10pt, fill: oreilly-charcoal)[#body],
        )
      })
      .flatten(),
  )
  v(6pt)
}

// --- Master Document Wrapper (O'Reilly Crown Quarto) ---
#let systems-doc(
  title: "Systems Architecture Treatise",
  subtitle: none,
  chapter-label: none,
  author: "Providence Salumu",
  role: "Principal Systems Engineer",
  date: "December 5, 2026",
  abstract: none,
  doc,
) = {
  set document(title: title, author: author)

  set page(
    width: 504pt,
    height: 661.5pt,
    margin: (top: 54pt, bottom: 54pt, left: 72pt, right: 72pt),
    header: none,
    footer: context {
      let page-num = counter(page).display("1", both: false)
      let current-page = here().page()

      if current-page == 1 {
        align(right)[
          #line(length: 100%, stroke: 0.4pt + oreilly-border)
          #v(3pt)
          #text(font: heading-font, size: 9pt, weight: "bold", fill: oreilly-charcoal)[#page-num]
        ]
      } else if calc.even(current-page) {
        block(width: 100%)[
          #line(length: 100%, stroke: 0.4pt + oreilly-border)
          #v(3pt)
          #grid(
            columns: (auto, auto, 1fr),
            gutter: 5pt,
            text(font: heading-font, size: 9pt, weight: "bold", fill: oreilly-charcoal)[#page-num],
            text(size: 9pt, fill: oreilly-muted)[|],
            text(font: heading-font, size: 8.5pt, weight: "bold", fill: oreilly-charcoal)[#title],
          )
        ]
      } else {
        let prev-headings = query(selector(heading.where(level: 1)).before(here()))
        let running-sec = if prev-headings.len() > 0 {
          prev-headings.last().body
        } else {
          title
        }
        block(width: 100%)[
          #line(length: 100%, stroke: 0.4pt + oreilly-border)
          #v(3pt)
          #grid(
            columns: (1fr, auto, auto),
            gutter: 5pt,
            align(right)[
              #text(font: heading-font, size: 8.5pt, weight: "medium", fill: oreilly-charcoal)[#running-sec]
            ],
            text(size: 9pt, fill: oreilly-muted)[|],
            text(font: heading-font, size: 9pt, weight: "bold", fill: oreilly-charcoal)[#page-num],
          )
        ]
      }
    },
  )

  // Body typography: Libertinus Serif 10pt, leading 0.72em, justified, #1a1a1a
  set text(
    font: text-font,
    size: 10pt,
    fill: oreilly-charcoal,
    lang: "en",
    spacing: 100%,
    overhang: false,
  )

  set par(
    justify: true,
    leading: 0.72em,
    spacing: 0.85em,
    first-line-indent: 0pt,
  )

  // Code typography: Ubuntu Mono 7.2pt block / 8.0pt inline
  show raw: set text(font: code-font)
  show raw.where(block: false): set text(font: code-font, size: 8.0pt)
  show raw.where(block: true): it => {
    set text(font: code-font, size: 7.2pt)
    block(
      width: 100%,
      inset: (left: 12pt, top: 4pt, bottom: 4pt),
      stroke: (left: 1.5pt + rgb("#d1d5db")),
      breakable: it.text.split("\n").len() > 35,
      it,
    )
  }

  // Global Simon Marlow circular callout substitutions active inside document body
  show "❶": callout-badge(1)
  show "❷": callout-badge(2)
  show "❸": callout-badge(3)
  show "❹": callout-badge(4)
  show "❺": callout-badge(5)
  show "❻": callout-badge(6)
  show "❼": callout-badge(7)
  show "❽": callout-badge(8)
  show "❾": callout-badge(9)
  show "❿": callout-badge(10)
  show "⓫": callout-badge(11)
  show "⓬": callout-badge(12)
  show "⓭": callout-badge(13)
  show "⓮": callout-badge(14)
  show "⓯": callout-badge(15)
  show "⓰": callout-badge(16)
  show "⓱": callout-badge(17)
  show "⓲": callout-badge(18)
  show "⓳": callout-badge(19)
  show "⓴": callout-badge(20)

  // Hyperlinks & Math
  show link: set text(fill: oreilly-red)
  show math.equation: set text(font: math-font)

  // Figure caption styling
  show figure.caption: it => text(
    font: text-font,
    size: 8.8pt,
    style: "italic",
    fill: oreilly-slate,
  )[#it]

  // Strictly unnumbered, descriptive headings
  set heading(numbering: none)

  // Level 1 heading rule:
  // - PART headings render centered inside #part-divider without injecting internal page breaks.
  // - Chapter / Appendix / References headings always start on a fresh page via pagebreak(weak: true).
  show heading.where(level: 1): it => {
    let label-str = plain-text(it.body)
    if label-str.starts-with("PART ") {
      align(center)[
        #text(font: heading-font, size: 17pt, weight: "bold", fill: oreilly-black)[#it.body]
      ]
    } else if (
      label-str.starts-with("Chapter ")
        or label-str.starts-with("Appendix ")
        or label-str.starts-with("APPENDICES")
        or label-str == "References"
    ) {
      pagebreak(weak: true)
      block(width: 100%, sticky: true)[
        #line(length: 100%, stroke: 0.5pt + oreilly-black)
        #v(5pt)
        #text(font: heading-font, size: 15.5pt, weight: "bold", fill: oreilly-black)[#it.body]
        #v(0.55em)
      ]
    } else {
      block(width: 100%, sticky: true)[
        #v(1.4em)
        #text(font: heading-font, size: 15.5pt, weight: "bold", fill: oreilly-black)[#it.body]
        #v(0.5em)
      ]
    }
  }

  show heading.where(level: 2): it => block(width: 100%, sticky: true)[
    #v(1.25em)
    #text(font: heading-font, size: 12pt, weight: "bold", fill: rgb("#1f2937"))[#it.body]
    #v(0.35em)
  ]

  show heading.where(level: 3): it => block(width: 100%, sticky: true)[
    #v(0.95em)
    #text(font: text-font, size: 10pt, weight: "bold", style: "italic", fill: oreilly-charcoal)[#it.body]
    #v(0.25em)
  ]

  show heading.where(level: 4): it => block(width: 100%, sticky: true)[
    #v(0.75em)
    #text(font: text-font, size: 9.5pt, weight: "bold", fill: oreilly-charcoal)[#it.body]
    #v(0.2em)
  ]

  // Outline styling for Detailed Table of Contents
  show outline.entry.where(level: 1): it => {
    let entry-str = plain-text(it.element.body)
    if entry-str.starts-with("PART ") {
      v(8pt, weak: true)
      text(font: heading-font, size: 9.2pt, weight: "bold", fill: oreilly-red)[#it]
    } else {
      v(4pt, weak: true)
      text(font: heading-font, size: 8.8pt, weight: "bold", fill: oreilly-black)[#it]
    }
  }
  show outline.entry.where(level: 2): it => {
    text(font: text-font, size: 8.5pt, fill: oreilly-charcoal)[#it]
  }

  // --- Title Page Opener ---
  block(width: 100%)[
    #v(0.5cm)
    #if chapter-label != none {
      grid(
        columns: (1fr, auto),
        align: horizon,
        line(length: 96%, stroke: 0.5pt + oreilly-black),
        text(font: heading-font, size: 11pt, weight: "bold", fill: oreilly-red)[
          #upper(chapter-label)
        ],
      )
      v(0.3cm)
    } else {
      line(length: 100%, stroke: 0.5pt + oreilly-black)
      v(0.3cm)
    }
    #text(font: heading-font, size: 23pt, weight: "bold", fill: oreilly-black)[#title]
    #if subtitle != none [
      \ #v(6pt)
      #text(font: text-font, size: 11.2pt, style: "italic", fill: oreilly-slate)[#subtitle]
    ]
    #v(0.5cm)
    #text(font: text-font, size: 9.5pt)[
      *#author* #h(4pt) | #h(4pt) #role #h(8pt) #text(fill: oreilly-muted)[(#date)]
    ]
    #v(0.6cm)
  ]

  if abstract != none {
    rect(
      width: 100%,
      fill: oreilly-bg-subtle,
      stroke: (left: 3pt + oreilly-red, rest: 0.4pt + oreilly-border),
      inset: (x: 12pt, y: 10pt),
      radius: (right: 3pt),
    )[
      #text(font: heading-font, weight: "bold", size: 9.2pt, fill: oreilly-red)[EXECUTIVE ABSTRACT]
      #v(4pt)
      #text(font: text-font, size: 9.2pt, fill: oreilly-charcoal)[#abstract]
    ]
  }

  doc
}

// --- Centered Single-Page Part Divider with Per-Part Mini-TOC ---
#let part-divider(part-num, part-title, summary, chapters) = {
  pagebreak(weak: true)
  align(center + horizon)[
    #block(width: 94%)[
      #line(length: 28%, stroke: 1.2pt + oreilly-red)
      #v(10pt)
      #heading(level: 1)[PART #part-num: #part-title]
      #v(8pt)
      #line(length: 48%, stroke: 0.7pt + oreilly-border)
      #v(10pt)
      #text(font: text-font, size: 9.6pt, style: "italic", fill: oreilly-slate)[#summary]
      #v(16pt)
      #block(
        width: 92%,
        fill: oreilly-bg-subtle,
        stroke: 0.5pt + rgb("#e2e8f0"),
        inset: 12pt,
        radius: 4pt,
      )[
        #align(left)[
          #text(font: heading-font, size: 8.8pt, weight: "bold", fill: oreilly-black)[
            CHAPTERS IN THIS PART:
          ]
          #v(6pt)
          #stack(
            spacing: 5pt,
            ..chapters.map(((ch-label, ch-title)) => text(
              font: text-font,
              size: 8.8pt,
              fill: oreilly-charcoal,
            )[*#ch-label:* #ch-title]),
          )
        ]
      ]
    ]
  ]
  pagebreak(weak: true)
}

// --- O'Reilly Standard Sidebar Box ---
#let sidebar(title, body) = {
  block(breakable: true, width: 100%)[
    #rect(
      width: 100%,
      fill: oreilly-bg-subtle,
      stroke: (top: 1.2pt + oreilly-black, bottom: 1.2pt + oreilly-black, rest: 0.4pt + oreilly-border),
      inset: (x: 12pt, y: 9pt),
    )[
      #text(font: heading-font, weight: "bold", size: 9.5pt, fill: oreilly-black)[#title]
      #v(4pt)
      #text(font: text-font, size: 9.2pt, fill: oreilly-charcoal)[#body]
    ]
  ]
}

// --- Definition Box (Marlow Conceptual Disambiguation) ---
#let definition-box(term, body) = {
  block(breakable: false, width: 100%)[
    #rect(
      width: 100%,
      fill: rgb("#fefbfb"),
      stroke: (left: 3.5pt + oreilly-red, rest: 0.4pt + rgb("#fca5a5")),
      radius: (right: 3pt),
      inset: (x: 12pt, y: 8.5pt),
    )[
      #text(font: heading-font, weight: "bold", size: 9.2pt, fill: oreilly-red)[Definition: #term]
      #v(3pt)
      #text(font: text-font, size: 9.2pt, fill: oreilly-charcoal)[#body]
    ]
  ]
}

// --- Formal Invariant & Proof Box ---
#let proof-box(title, statement, proof) = {
  block(breakable: true, width: 100%)[
    #rect(
      width: 100%,
      fill: rgb("#fdfdfd"),
      stroke: 0.6pt + rgb("#a3a3a3"),
      radius: 3pt,
      inset: (x: 11pt, y: 9pt),
    )[
      #text(font: heading-font, weight: "bold", size: 9.2pt, fill: oreilly-black)[#title]
      #v(3pt)
      #rect(width: 100%, fill: rgb("#f4f4f5"), stroke: none, inset: (x: 8pt, y: 5.5pt), radius: 2pt)[
        #text(font: text-font, style: "italic", size: 9.0pt, fill: oreilly-charcoal)[
          *Statement:* #statement
        ]
      ]
      #v(4pt)
      #text(font: heading-font, weight: "bold", size: 8.5pt, fill: oreilly-muted)[Proof:]
      #v(2pt)
      #text(font: text-font, size: 9.0pt, fill: oreilly-charcoal)[#proof]
      #align(right)[#text(size: 9.5pt, fill: oreilly-muted)[$square$]]
    ]
  ]
}

// --- Physical Memory Layout Table ---
#let memory-layout(title, fields, notes: none) = {
  set par(justify: false)
  let header = block(
    fill: rgb("#f4f4f5"),
    width: 100%,
    inset: (x: 9pt, y: 5.5pt),
    stroke: (bottom: 0.5pt + oreilly-border),
    breakable: false,
    sticky: true,
    [
      #text(font: heading-font, weight: "bold", size: 8.5pt, fill: oreilly-black)[#title]
      #if notes != none [
        \ #v(1.5pt)
        #text(font: text-font, size: 7.5pt, style: "italic", fill: oreilly-muted)[#notes]
      ]
    ],
  )
  let tbl = table(
    columns: (0.7fr, 1.35fr, 1.55fr, 2.4fr),
    fill: (_, row) => if row == 0 { rgb("#18181b") } else if calc.even(row) { rgb("#fafafa") } else { white },
    stroke: 0.4pt + rgb("#e4e4e7"),
    inset: (x: 5pt, y: 4pt),
    table.header(
      text(font: heading-font, weight: "bold", size: 7.5pt, fill: white)[Region],
      text(font: heading-font, weight: "bold", size: 7.5pt, fill: white)[Field Identifier],
      text(font: heading-font, weight: "bold", size: 7.5pt, fill: white)[Rust Type],
      text(font: heading-font, weight: "bold", size: 7.5pt, fill: white)[Operational Semantics],
    ),
    ..fields
      .map(row => (
        text(font: code-font, size: 7.0pt, fill: oreilly-red)[#row.at(0)],
        text(font: code-font, size: 7.0pt, fill: oreilly-black)[#row.at(1)],
        text(font: code-font, size: 6.9pt, fill: oreilly-slate)[#row.at(2)],
        text(font: text-font, size: 7.8pt, fill: oreilly-charcoal)[#row.at(3)],
      ))
      .flatten(),
  )
  block(
    width: 100%,
    stroke: 0.5pt + oreilly-border,
    radius: 3pt,
    clip: true,
    breakable: fields.len() > 14,
    [
      #header
      #v(0pt)
      #tbl
    ],
  )
}

// --- Structured Diagnostic & Telemetry Table ---
#let diag-table(headers, rows, col-widths: auto) = {
  set par(justify: false)
  let cols = if col-widths == auto { headers.map(_ => 1fr) } else { col-widths }
  show raw.where(block: false): set text(font: code-font, size: 7.2pt)
  table(
    columns: cols,
    fill: (_, row) => if row == 0 { rgb("#18181b") } else if calc.even(row) { rgb("#fafafa") } else { white },
    stroke: 0.4pt + rgb("#e4e4e7"),
    inset: (x: 5pt, y: 4.5pt),
    table.header(
      ..headers.map(h => text(font: heading-font, weight: "bold", size: 7.6pt, fill: white)[#h]),
    ),
    ..rows.flatten().map(cell => text(font: text-font, size: 7.8pt, fill: oreilly-charcoal)[#cell]),
  )
}

// --- Callout Box (Note / Warning / Critical / Success) ---
#let callout(title: "NOTE", body, kind: "info") = {
  let (border-color, bg-color, text-color) = if kind == "important" or kind == "warning" {
    (oreilly-red, rgb("#fef2f2"), rgb("#991b1b"))
  } else if kind == "critical" or kind == "danger" {
    (rgb("#b91c1c"), rgb("#fef2f2"), rgb("#7f1d1d"))
  } else if kind == "success" {
    (rgb("#15803d"), rgb("#f0fdf4"), rgb("#166534"))
  } else {
    (rgb("#2563eb"), rgb("#eff6ff"), rgb("#1e40af"))
  }
  block(breakable: false, width: 100%)[
    #rect(
      width: 100%,
      fill: bg-color,
      stroke: (left: 3pt + border-color, rest: 0.4pt + border-color.lighten(70%)),
      inset: (x: 11pt, y: 8pt),
      radius: (right: 3pt),
    )[
      #text(font: heading-font, weight: "bold", size: 8.8pt, fill: text-color)[#title]
      #v(2.5pt)
      #text(font: text-font, size: 8.9pt, fill: oreilly-charcoal)[#body]
    ]
  ]
}

// --- Pure Native Typst Vector Diagram Primitives (Local-Only, Zero ASCII) ---

#let arch-card(
  title: "",
  tag: none,
  status: "neutral",
  width: 100%,
  body,
) = {
  let (border-color, header-bg, body-bg, title-color, tag-bg, tag-color) = if status == "critical" {
    (rgb("#ef4444"), rgb("#fee2e2"), rgb("#fff5f5"), rgb("#991b1b"), rgb("#dc2626"), white)
  } else if status == "success" {
    (rgb("#10b981"), rgb("#d1fae5"), rgb("#f0fdf4"), rgb("#065f46"), rgb("#059669"), white)
  } else if status == "warning" {
    (rgb("#f59e0b"), rgb("#fef3c7"), rgb("#fffbeb"), rgb("#92400e"), rgb("#d97706"), white)
  } else if status == "info" {
    (rgb("#3b82f6"), rgb("#dbeafe"), rgb("#eff6ff"), rgb("#1e40af"), rgb("#2563eb"), white)
  } else {
    (rgb("#94a3b8"), rgb("#f1f5f9"), rgb("#f8fafc"), rgb("#334155"), rgb("#64748b"), white)
  }

  let header = block(
    fill: header-bg,
    width: 100%,
    inset: (x: 9pt, y: 5pt),
    stroke: (bottom: 0.6pt + border-color),
    grid(
      columns: (1fr, auto),
      align(left + horizon)[
        #text(font: heading-font, weight: "bold", size: 8.5pt, fill: title-color)[#title]
      ],
      if tag != none {
        align(right + horizon)[
          #box(
            fill: tag-bg,
            radius: 2pt,
            inset: (x: 4.5pt, y: 1.8pt),
            text(font: heading-font, size: 6.6pt, weight: "bold", fill: tag-color)[#tag],
          )
        ]
      },
    ),
  )
  let content = block(
    fill: body-bg,
    width: 100%,
    inset: (x: 9pt, y: 7pt),
    {
      set par(justify: false)
      text(font: text-font, size: 8.4pt, fill: oreilly-charcoal)[#body]
    },
  )
  block(
    width: width,
    stroke: 0.8pt + border-color,
    radius: 4pt,
    clip: true,
    breakable: false,
    stack(header, content),
  )
}

#let step-node(
  title,
  subtitle: none,
  fill: rgb("#f8fafc"),
  stroke: rgb("#475569"),
  width: 175pt,
) = {
  set par(justify: false)
  box(
    fill: fill,
    stroke: 0.8pt + stroke,
    radius: 3.5pt,
    width: width,
    inset: (x: 8pt, y: 5pt),
    align(center)[
      #text(font: heading-font, weight: "bold", size: 7.8pt, fill: stroke.darken(35%))[#title]
      #if subtitle != none [
        \ #v(1.5pt)
        #text(font: code-font, size: 6.7pt, fill: oreilly-muted)[#subtitle]
      ]
    ],
  )
}

// Pure vector arrow drawn with Typst line() + polygon() (zero Unicode/ASCII)
#let vector-arrow(direction: "down", length: 14pt, color: oreilly-red) = {
  if direction == "down" {
    box(width: 8pt, height: length + 5pt)[
      #place(top + center, line(start: (0pt, 0pt), end: (0pt, length), stroke: 1.0pt + color))
      #place(
        top + center,
        dy: length - 0.5pt,
        polygon(fill: color, (0pt, 5pt), (-3.2pt, 0pt), (3.2pt, 0pt)),
      )
    ]
  } else if direction == "up" {
    box(width: 8pt, height: length + 5pt)[
      #place(
        top + center,
        polygon(fill: color, (0pt, 0pt), (-3.2pt, 5pt), (3.2pt, 5pt)),
      )
      #place(top + center, dy: 4.5pt, line(start: (0pt, 0pt), end: (0pt, length), stroke: 1.0pt + color))
    ]
  } else {
    box(width: length + 5pt, height: 8pt)[
      #place(left + horizon, line(start: (0pt, 0pt), end: (length, 0pt), stroke: 1.0pt + color))
      #place(
        left + horizon,
        dx: length - 0.5pt,
        polygon(fill: color, (5pt, 0pt), (0pt, -3.2pt), (0pt, 3.2pt)),
      )
    ]
  }
}

#let flow-arrow(label: none, direction: "down", length: 13pt, color: oreilly-red) = {
  set par(justify: false)
  if direction == "down" or direction == "up" {
    grid(
      columns: (1fr, auto, 1fr),
      align: (right + horizon, center + horizon, left + horizon),
      column-gutter: 6pt,
      [],
      vector-arrow(direction: direction, length: length, color: color),
      if label != none {
        text(font: heading-font, size: 6.5pt, weight: "bold", fill: oreilly-muted)[#label]
      },
    )
  } else {
    align(center + horizon)[
      #stack(
        dir: ttb,
        spacing: 2pt,
        if label != none {
          align(center)[#text(font: heading-font, size: 6.3pt, weight: "bold", fill: oreilly-muted)[#label]]
        },
        align(center)[#vector-arrow(direction: "right", length: length, color: color)],
      )
    ]
  }
}

// Vertical Top-to-Bottom Pipeline Diagram (Crown Quarto 360pt safe)
// Each stage: (title, subtitle, fill, stroke, edge-label-after)
#let v-pipeline(stages, width: 178pt) = {
  block(width: 100%, breakable: false)[
    #stack(
      dir: ttb,
      spacing: 2pt,
      ..stages
        .enumerate()
        .map(((i, s)) => {
          let node-el = align(center)[
            #step-node(s.at(0), subtitle: s.at(1), fill: s.at(2), stroke: s.at(3), width: width)
          ]
          if i + 1 < stages.len() or s.at(4) != none {
            (node-el, flow-arrow(label: s.at(4), direction: "down", length: 11pt))
          } else {
            (node-el,)
          }
        })
        .flatten(),
    )
  ]
}

// 2-Column Vertical U-Loop Diagram (Column 0 descends, bottom crosses right, Column 1 ascends or descends)
#let u-loop(
  left-header,
  left-stages,
  right-header,
  right-stages,
  bridge-label: "ABI / Lowering Handoff",
  right-direction: "down",
) = {
  set par(justify: false)
  let col-w = 152pt
  let render-col(hdr, hdr-fill, stages, dir) = {
    stack(
      dir: ttb,
      spacing: 2pt,
      align(center)[
        #box(
          width: col-w,
          fill: hdr-fill,
          radius: 3pt,
          inset: (x: 6pt, y: 3.5pt),
          align(center)[
            #text(font: heading-font, size: 7.2pt, weight: "bold", fill: white)[#hdr]
          ],
        )
      ],
      v(2pt),
      ..stages
        .enumerate()
        .map(((i, s)) => {
          let nd = align(center)[
            #step-node(s.at(0), subtitle: s.at(1), fill: s.at(2), stroke: s.at(3), width: col-w)
          ]
          if i + 1 < stages.len() {
            (nd, flow-arrow(label: s.at(4), direction: dir, length: 9pt))
          } else if s.at(4) != none {
            (
              nd,
              align(center)[
                #v(2pt)
                #text(font: heading-font, size: 6.3pt, weight: "bold", fill: oreilly-muted)[#s.at(4)]
              ],
            )
          } else {
            (nd,)
          }
        })
        .flatten(),
    )
  }

  block(width: 100%, breakable: false)[
    #grid(
      columns: (1fr, 30pt, 1fr),
      align: (center + top, center + horizon, center + top),
      render-col(left-header, rgb("#18181b"), left-stages, "down"),
      align(center + horizon)[
        #stack(
          dir: ttb,
          spacing: 3pt,
          align(center)[#text(font: heading-font, size: 6.2pt, weight: "bold", fill: oreilly-red)[#bridge-label]],
          align(center)[#vector-arrow(direction: "right", length: 18pt, color: oreilly-red)],
        )
      ],
      render-col(right-header, oreilly-red, right-stages, right-direction),
    )
  ]
}

// --- Bibliographic Reference Item ---
#let bib-item(key, authors, title, venue, year, url: none) = {
  block(
    inset: (left: 16pt),
    outset: (left: -16pt),
    breakable: false,
    [
      #text(font: heading-font, weight: "bold", size: 8.4pt, fill: oreilly-red)[[#key]] #h(4pt)
      #text(font: text-font, size: 8.4pt, fill: oreilly-charcoal)[#authors, _"#title"_, #venue, #year.]
      #if url != none [ #h(3pt) #link(url)[#text(size: 7.8pt, fill: oreilly-red)[\[link\]]] ]
    ],
  )
}
