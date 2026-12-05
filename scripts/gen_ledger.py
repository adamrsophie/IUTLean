#!/usr/bin/env python3
"""The assumptions ledger: what each source-linked declaration of the library assumes.

Usage:
  python3 scripts/gen_ledger.py names     write data/ledger/names.txt from the records
  python3 scripts/gen_ledger.py           write docs/ASSUMPTIONS_LEDGER.md
  python3 scripts/gen_ledger.py --check   write nothing; exit 1 if names.txt or the document
                                          differ from what would be generated, or if an
                                          entry is missing, stale or incomplete
  python3 scripts/gen_ledger.py digests [NAME ...]
                                          write nothing; print the digests of the current
                                          export for the named selected declarations (all
                                          when none is named), as JSON
  python3 scripts/gen_ledger.py acknowledge NAME [NAME ...]
                                          record the digests of the current export in the
                                          entries of the named declarations, and nothing else

Options: --root DIR (the repository whose data/ is read; default: the parent of scripts/).

Inputs
  data/curated/*.json           the statement records (scripts/records.py)
  data/lean_declarations.json   the Lean inventory (scripts/LeanDeclarations.lean): modules,
                                kinds, references, used to select names and find consumers
  data/ledger/types.jsonl       the elaborated types (scripts/AssumptionsLedger.lean), one
                                JSON object per line, for the names of names.txt
  data/ledger/entries.json      the hand-written part: for each selected declaration, the
                                reading of each hypothesis and the obligations (see ENTRY_FIELDS)

Selection (rule names as printed in the document)
  formalized_parent   a record that is not a fragment and not a statement of another paper,
                      whose statement_status is STATEMENT_FORMALIZED or STATEMENT_REVIEWED: its
                      lean_declaration.
  central_module      a record whose lean_declaration lies in a module of CENTRAL_MODULES.
  conditional_app     a record with proof_status CONDITIONALLY_VERIFIED whose lean_declaration
                      lies in a module IUT.Applications.*.
  supporting          not selected above, and either named in `lemmas` of a selected record
                      ("lemma"), or a theorem, definition or structure of a module of
                      CENTRAL_MODULES that is not an internal detail ("module"). Exported and
                      listed in a table with its records (possibly none), without an entry.

Hypothesis classes (entries.json, field `binders`): every binder of a selected theorem whose
type is a proposition, and every field of a selected structure whose type is a proposition,
gets exactly one class of HYP_CLASSES. The check fails when a binder of the export has no
class or a class names a binder that the export does not have. A hypothesis of class
conclusion_form also carries a `kind` of CF_KINDS.

Digests (entries.json, field `digest`): what the entry was read against, written only by
`acknowledge` for the declarations named on its command line: the toolchain and the Mathlib
revision, a digest of the whole exported type (`type_explicit`, with the fields of a
structure and the body of a definition), one per classified hypothesis (its printed
type), one per project definition the type unfolds through (each named proposition of
`propositions`: signature and body; each project structure of `structures`: its fields), and
the body hash of each project definition that occurs in the type, the fields or the body
(`definitions`). The check fails when an entry has no digest or a recorded digest differs
from the export, and names the declaration and the hypothesis, proposition, structure or
definition that changed. A person acknowledges a change by rereading the type, updating the
classes and notes, and running `acknowledge` with the name. A digest detects a change of the
export; it is not a proof that the reading is right, and a definition that occurs only
inside the body of another one is not digested.
"""
import argparse
import hashlib
import json
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build_graph import contract_lean  # noqa: E402  (the contraction of internal helpers)

ROOT = Path(__file__).resolve().parent.parent
CENTRAL_MODULES = (
    "IUT.PaperIII.Corollary312.Comparison",
    "IUT.PaperIII.Corollary312.Places",
    "IUT.PaperIII.Corollary312.AdmissiblePlaces",
    "IUT.PaperIII.Corollary312.Numerical",
    "IUT.PaperIV.Theorem1_10.Arithmetic",
    "IUT.PaperIV.Theorem1_10.StepV",
    "IUT.PaperIV.Theorem1_10.StepsIVtoVII",
    "IUT.PaperIV.Corollary2_3",
)
FORMALIZED = {"STATEMENT_FORMALIZED", "STATEMENT_REVIEWED"}
HYP_CLASSES = {
    "page": "a hypothesis that the cited page states",
    "side": "a side condition that the page cites or that holds for the paper's objects "
            "(a range of a parameter, a sign, nonemptiness, finiteness)",
    "regularity": "a condition added in Lean so that the objects are defined (a domain, a "
                  "measurability or membership condition); the paper does not state it",
    "claim": "a result or an earlier step of the papers or of another paper, assumed here "
             "and not proved, from which the conclusion needs a further argument",
    "conclusion_form": "a hypothesis that has the form of the conclusion or of its decisive "
                       "step; its kind is one of those listed below",
}
# The kinds of a hypothesis of class conclusion_form (entries.json, field `kind`).
CF_KINDS = {
    "equivalent": "the conclusion of the statement itself or a form of it that the "
                  "declaration shows equivalent",
    "stronger_form": "a stronger form of the conclusion of the same statement (a containment "
                     "of regions for a comparison of log-volumes, the same inequality with a "
                     "smaller term) from which the declaration derives it",
    "earlier_theorem": "a form of Corollary 3.12 of IUT III (the authors' versions included), "
                       "the decisive comparison of the chain, assumed as the input of a later "
                       "statement",
    "last_step_display": "a display of the same proof from which the conclusion follows by "
                         "rearrangement and the other hypotheses of the declaration",
}
# Modules outside CENTRAL_MODULES on the chain of Corollary 3.12 of IUT III and of the final
# step of Theorem 1.10 of IUT IV (prefixes of module names). They do not change the selection;
# the section "Not yet in the ledger" lists what a rule that took them as central would add.
WIDER_PREFIXES = (
    "IUT.PaperII.Ism",
    "IUT.PaperIII.Corollary312.",
    "IUT.PaperIII.Remark3_9_5.",
    "IUT.PaperIV.Theorem1_10.",
    "IUT.Audit.TensorOrderIndex",
    "IUT.Audit.ScholzeStix.LossBudget",
    "IUT.Prerequisites.PadicVolumeDomain",
)
# A flag of an entry, and its heading in the findings section.
FLAGS = {
    "conclusion_as_hypothesis": "Statements with a hypothesis that has the form of the "
                                "conclusion or of its decisive step",
    "no_paper_instance": "Interfaces with no instance built from the objects of the papers",
    "free_reals": "Statements about free real numbers (no object of the papers occurs)",
    "model_test": "Model tests (a chosen example, not an object of the papers)",
}
# Fields of an entry. `binders` maps each hypothesis to {"class", "note"}; `inhabitation`
# maps each structure the declaration quantifies over (and the declaration itself, for a
# structure) to a sentence; `joint` (optional) says whether the hypotheses hold together
# anywhere; `flags` are keys of FLAGS.
ENTRY_FIELDS = ("summary", "page_hypotheses", "binders", "inhabitation", "paper_objects",
                "missing_implication", "flags")
APP_PREFIX = "IUT.Applications."
SUPPORT_KINDS = ("theorem", "definition", "structure", "class", "inductive")


def load_json(path):
    return json.loads(Path(path).read_text())


def load_records(root):
    recs = {}
    for f in sorted((root / "data" / "curated").glob("*.json")):
        for k, v in load_json(f).items():
            recs[k] = dict(v, id=k, curated_in=f.name)
    return recs


def select(recs, inventory):
    """The selected names, as a list of (name, rules, record ids) sorted by name, and the
    supporting names in the same form."""
    decls = {d["name"]: d for d in inventory["declarations"]}
    module = lambda n: (decls.get(n) or {}).get("module")
    chosen = defaultdict(lambda: [set(), set()])
    for rid, r in sorted(recs.items()):
        d = r.get("lean_declaration")
        if not d:
            continue
        if (r.get("kind") not in ("fragment", "external_statement")
                and r.get("statement_status") in FORMALIZED):
            chosen[d][0].add("formalized_parent")
            chosen[d][1].add(rid)
        if module(d) in CENTRAL_MODULES:
            chosen[d][0].add("central_module")
            chosen[d][1].add(rid)
        if (r.get("proof_status") == "CONDITIONALLY_VERIFIED"
                and (module(d) or "").startswith(APP_PREFIX)):
            chosen[d][0].add("conditional_app")
            chosen[d][1].add(rid)
    named = defaultdict(set)
    for rid, r in recs.items():
        for x in ([r["lean_declaration"]] if r.get("lean_declaration") else []) + list(
                r.get("lemmas") or []):
            named[x].add(rid)
    support = {}
    for rid, r in sorted(recs.items()):
        if r.get("lean_declaration") in chosen:
            for x in r.get("lemmas") or []:
                if x not in chosen and x in decls:
                    support[x] = "lemma"
    for n, d in decls.items():
        if (d["module"] in CENTRAL_MODULES and not d.get("internal") and n not in chosen
                and d["kind"] in SUPPORT_KINDS):
            support.setdefault(n, "module")
    main = [(n, sorted(rules), sorted(ids)) for n, (rules, ids) in sorted(chosen.items())]
    sup = [(n, [support[n]], sorted(named.get(n, ()))) for n in sorted(support)]
    return main, sup


def names_text(main, voc):
    lines = ["# Declarations of the assumptions ledger. Generated by scripts/gen_ledger.py names",
             "# from data/curated/*.json and data/lean_declarations.json. Do not edit by hand.",
             "# rules: formalized_parent, central_module, conditional_app; then supporting"]
    lines += [n for n, _, _ in main] + ["# supporting"] + [n for n, _, _ in voc]
    return "\n".join(lines) + "\n"


def load_types(path):
    """The export records by name. A binder without a user name (an arrow `0 < ε → ...` or an
    anonymous instance) gets the name `#k`, its position among the binders, counted from 1."""
    out = {}
    for line in Path(path).read_text().splitlines():
        if line.strip():
            j = json.loads(line)
            for k, b in enumerate(j.get("binders") or [], 1):
                if "._@." in b["name"] or "_hyg" in b["name"]:
                    b["name"] = f"#{k}"
            out[j["name"]] = j
    return out


def is_structure(t):
    return (t or {}).get("kind") in ("structure", "class")


def hyp_items(t):
    """The binders (theorems, definitions) or the fields (structures) of an export record."""
    return (t.get("fields") if is_structure(t) else t.get("binders")) or []


def prop_binders(t):
    """The names of the binders or fields of an export record whose type is a proposition,
    instance arguments excepted (they fix the algebraic setting: `Fact p.Prime`,
    `IsScalarTower`, `FiniteDimensional`, a Haar measure; the signature shows them)."""
    return [b["name"] for b in hyp_items(t)
            if b.get("is_prop") and b.get("bracket") != "instance"]


def screened(t):
    """The hypotheses that the mechanical screen marks: a proposition with the same head as
    the conclusion ("same head as the conclusion"), or a proposition whose head is a named
    proposition of the library ("named proposition")."""
    named = {p["name"] for p in t.get("propositions") or []}
    out = {}
    for b in hyp_items(t):
        if not b.get("is_prop") or b.get("bracket") == "instance":
            continue
        marks = []
        if b.get("head") and b["head"] == t.get("conclusion_head"):
            marks.append("same head as the conclusion")
        if b.get("head") in named:
            marks.append("named proposition")
        if marks:
            out[b["name"]] = marks
    return out


def project_heads(t, decls):
    """The structures of the library that a binder of the declaration quantifies over, and
    the declaration itself when it is a structure."""
    heads = [t["name"]] if is_structure(t) else []
    for b in t.get("binders") or []:
        h = b.get("head")
        if h and (decls.get(h) or {}).get("kind") in ("structure", "class") and h not in heads:
            heads.append(h)
    return heads


def witnesses(inventory, structure):
    """The non-internal declarations that mention the constructor of a structure: the places
    where the library builds a term of it."""
    ctor = structure + ".mk"
    own = {structure, structure + ".casesOn", structure + ".rec", structure + ".recOn"}
    return sorted(d["name"] for d in inventory["declarations"]
                  if not d.get("internal") and ctor in (d.get("refs") or [])
                  and d["name"] not in own and not d["name"].startswith(ctor + "."))


def consumers(inventory, names):
    """For each name, the non-internal project declarations whose type or value mention it,
    directly or through internal auxiliary declarations (`build_graph.contract_lean`)."""
    users = defaultdict(set)
    refs, _ = contract_lean(inventory["declarations"])
    for d, rs in refs.items():
        for r in rs:
            if r in names and r != d:
                users[r].add(d)
    return {n: sorted(users[n]) for n in names}


def stamp(root):
    """The toolchain and the Mathlib revision of the tree, recorded with each digest."""
    manifest = load_json(root / "lake-manifest.json")
    rev = next((p.get("rev") for p in manifest.get("packages") or []
                if p.get("name") == "mathlib"), None)
    return {"toolchain": (root / "lean-toolchain").read_text().strip(), "mathlib": rev}


def sha(*parts):
    """A digest of printed Lean text; runs of white space count as one space."""
    text = "\n".join(" ".join(str("" if p is None else p).split()) for p in parts)
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]


def digests(t):
    """The digests of an export record (see the module docstring)."""
    whole = [t.get("type_explicit")]
    whole += [f"{f['name']} : {f['type']}" for f in t.get("fields") or []]
    if t.get("kind") == "definition":
        whole.append(t.get("value"))
    hyp = {b["name"]: sha(b.get("type")) for b in hyp_items(t)
           if b["name"] in prop_binders(t)}
    unf = {p["name"]: sha(p.get("signature"), p.get("value"))
           for p in t.get("propositions") or []}
    for s in t.get("structures") or []:
        unf[s["name"]] = sha(*(f"{f['name']} : {f['type']}" for f in s.get("fields") or []))
    defs = {d["name"]: d["body_hash"] for d in t.get("definitions") or []}
    return {"type": sha(*whole), "hypotheses": hyp, "unfolds": unf, "definitions": defs}


def digest_errors(n, t, e, now):
    """The differences between the digest an entry records and the export."""
    rec = e.get("digest")
    redo = f"; reread it, then run scripts/gen_ledger.py acknowledge {n}"
    if not isinstance(rec, dict):
        return [f"{n}: the entry records no digest of the type it was read against" + redo]
    cur = digests(t)
    where = ""
    if (rec.get("toolchain"), rec.get("mathlib")) != (now["toolchain"], now["mathlib"]):
        where = (f" (read under {rec.get('toolchain')}, Mathlib {rec.get('mathlib')}; "
                 f"now {now['toolchain']}, Mathlib {now['mathlib']})")
    out = []
    old_h, new_h = rec.get("hypotheses") or {}, cur["hypotheses"]
    for b in sorted(set(old_h) | set(new_h)):
        if b not in new_h:
            out.append(f"{n}: the hypothesis {b} is no longer in the exported type")
        elif b not in old_h:
            out.append(f"{n}: the hypothesis {b} was not in the type the entry was read against")
        elif old_h[b] != new_h[b]:
            out.append(f"{n}: the type of the hypothesis {b} changed since the entry was read")
    old_u, new_u = rec.get("unfolds") or {}, cur["unfolds"]
    for p in sorted(set(old_u) | set(new_u)):
        if old_u.get(p) != new_u.get(p):
            what = ("is new in" if p not in old_u else "is no longer in" if p not in new_u
                    else "changed in")
            out.append(f"{n}: the body of {p}, which the type unfolds through, {what} the "
                       f"export since the entry was read")
    old_d, new_d = rec.get("definitions") or {}, cur["definitions"]
    for p in sorted(set(old_d) | set(new_d)):
        if p not in old_u and p not in new_u and old_d.get(p) != new_d.get(p):
            what = ("is new in" if p not in old_d else "is no longer in" if p not in new_d
                    else "changed since the entry was read; it occurs in")
            out.append(f"{n}: the definition {p} {what} the exported type")
    if rec.get("type") != cur["type"] and not out:
        out.append(f"{n}: the exported type changed since the entry was read, outside the "
                   f"classified hypotheses (the conclusion, an implicit or instance argument, a "
                   f"binder that is not a hypothesis, a field or a body)")
    return [m + where + redo for m in out]


def entry_errors(main, sup, types, entries, decls, now):
    errors = []
    names = {n for n, _, _ in main}
    for n, _, _ in main + sup:
        t = types.get(n)
        if t is None or t.get("missing"):
            errors.append(f"{n}: not in data/ledger/types.jsonl (run scripts/AssumptionsLedger.lean)")
    for n in sorted(names):
        t, e = types.get(n), entries.get(n)
        if t is None or t.get("missing"):
            continue
        if e is None:
            errors.append(f"{n}: no entry in data/ledger/entries.json")
            continue
        for f in ENTRY_FIELDS:
            if not e.get(f) and f not in ("binders", "flags", "inhabitation"):
                errors.append(f"{n}: entry without {f}")
        want = prop_binders(t)
        got = e.get("binders") or {}
        for b in want:
            if b not in got:
                errors.append(f"{n}: the hypothesis {b} has no class in the entry")
        for b, c in got.items():
            if b not in want:
                errors.append(f"{n}: the entry classifies {b}, which is not a hypothesis of "
                              f"the exported type")
            if not isinstance(c, dict) or c.get("class") not in HYP_CLASSES:
                errors.append(f"{n}: hypothesis {b} has no class of {', '.join(HYP_CLASSES)}")
                continue
            if not (c.get("note") or "").strip():
                errors.append(f"{n}: hypothesis {b} has no note")
            if (c["class"] == "conclusion_form") != ("kind" in c):
                errors.append(f"{n}: hypothesis {b} has a kind exactly when its class is "
                              f"conclusion_form")
            elif "kind" in c and c["kind"] not in CF_KINDS:
                errors.append(f"{n}: hypothesis {b} has no kind of {', '.join(CF_KINDS)}")
        for h in project_heads(t, decls):
            if h not in (e.get("inhabitation") or {}):
                errors.append(f"{n}: quantifies over {h} (or is it), and the entry says nothing "
                              f"on its inhabitation")
        flags = e.get("flags") or []
        for f in flags:
            if f not in FLAGS:
                errors.append(f"{n}: unknown flag {f}")
        has_cf = any(isinstance(c, dict) and c.get("class") == "conclusion_form"
                     for c in got.values())
        if has_cf != ("conclusion_as_hypothesis" in flags):
            errors.append(f"{n}: a hypothesis of class conclusion_form goes with the flag "
                          f"conclusion_as_hypothesis, and conversely")
        errors += digest_errors(n, t, e, now)
    for n in sorted(set(entries) - names):
        errors.append(f"{n}: entry for a declaration that the rules do not select")
    return errors


def one_line(s):
    return " ".join(str("" if s is None else s).split()).replace("|", "\\|")


def code_block(text):
    fence = "```"
    while fence in text:
        fence += "`"
    return [fence + "lean", text.rstrip(), fence]


def anchor(name):
    return "l-" + "".join(c if c.isalnum() else "-" for c in name).lower()


def coverage(main, sup, recs, decls, types):
    """The counts of the opening of the document; the declarations that a curated record
    names as its primary declaration, that have no entry and that lie in a module of
    WIDER_PREFIXES, by module; and the project structures that selected declarations quantify
    over and that have no entry, with those declarations."""
    names = {n for n, _, _ in main}
    supn = {n for n, _, _ in sup}
    prim = {r["lean_declaration"] for r in recs.values() if r.get("lean_declaration")}
    rows = [("Declarations with an entry (selected by the rules below)", len(names)),
            ("Supporting declarations, exported without an entry", len(supn)),
            ("Distinct declarations that a curated record names as its primary declaration "
             "(`lean_declaration`)", len(prim)),
            ("of these, with an entry", len(prim & names)),
            ("of these, without an entry", len(prim - names)),
            ("of these, without an entry and not exported as supporting",
             len(prim - names - supn))]
    wider = defaultdict(list)
    for p in sorted(prim - names):
        m = (decls.get(p) or {}).get("module") or ""
        if m.startswith(WIDER_PREFIXES):
            wider[m].append(p)
    heads = defaultdict(list)
    for n in sorted(names):
        for h in project_heads(types.get(n) or {"name": n}, decls):
            if h not in names:
                heads[h].append(n)
    return rows, dict(sorted(wider.items())), dict(sorted(heads.items()))


def render(main, sup, types, entries, recs, users, decls, inventory):
    cov, wider, heads = coverage(main, sup, recs, decls, types)
    doc = ["# Assumptions ledger", "",
           "Generated by `scripts/gen_ledger.py` from `data/ledger/entries.json`, "
           "`data/ledger/types.jsonl` (written by `scripts/AssumptionsLedger.lean`), the "
           "curated records and `data/lean_declarations.json`. Do not edit by hand.", "",
           "This ledger covers selected declarations: among the Lean declarations that "
           "curated records tie to statements of the papers, those that the rules of the next "
           "section pick; the table below gives the coverage and the section \"Not yet in "
           "the ledger\" lists what a wider rule would add. For each selected declaration it "
           "prints the elaborated type with every binder and reads each hypothesis: stated "
           "on the page, a side condition, a condition added in Lean, an assumed claim, or the "
           "conclusion itself in another form. A proposition in instance brackets (`Fact "
           "p.Prime`, `IsScalarTower`, a Haar measure) is shown in the signature and not "
           "classified: it fixes the algebraic setting. The axiom check of the "
           "library cannot make that distinction: a theorem whose hypothesis is the "
           "inequality it is about uses no axiom beyond the standard three. The ledger also "
           "says whether each structure a declaration quantifies over has a term in the "
           "library, which objects of the papers would instantiate it and whether that is "
           "done in Lean, which declarations use it, and which implication is missing to "
           "reach the statement of the paper. Nothing here says that a statement of the "
           "papers, Corollary 3.12 of IUT III or the abc conjecture is proved or refuted.", "",
           "Page references in the entries are those of the cited curated records; the "
           "entries say \"per record\" where a page is quoted from a record.", "",
           "Each entry records digests of the type it was read against (the whole type, each "
           "classified hypothesis, each named proposition and project structure the type "
           "unfolds through, the body of each project definition that occurs in the type, the "
           "fields or the body), "
           "with the toolchain and the Mathlib revision. The check fails when the export "
           "differs from them, until a person rereads the entry and acknowledges the change "
           "by name (`scripts/gen_ledger.py acknowledge`). A digest detects a change; it does "
           "not show that the reading is right, and a definition that occurs only inside the "
           "body of another one is not covered.", "",
           "## Coverage", "", "| Quantity | Count |", "|---|---|"]
    doc += [f"| {k} | {v} |" for k, v in cov]
    doc += ["", "The counts are of distinct primary declarations of records, not of the "
            "declarations named in `lemmas`, and say nothing about how much of the papers is "
            "proved.", "",
            "## How the list is chosen", "",
           "* `formalized_parent`: the declaration that a record of a statement of the papers "
           "(not a fragment) names, when the record has the status STATEMENT_FORMALIZED or "
           "STATEMENT_REVIEWED.",
           "* `central_module`: the declaration of any record, when it lies in one of the "
           "modules " + ", ".join(f"`{m}`" for m in CENTRAL_MODULES) + ".",
           "* `conditional_app`: the declaration of a record with proof status "
           "CONDITIONALLY_VERIFIED, when it lies in a module `IUT.Applications.*`.",
           "* supporting: the other declarations named in the `lemmas` of a selected record, "
           "and every theorem, definition and structure of the modules above; listed at the "
           "end with their records, without an entry.", "",
           "## Hypothesis classes", ""]
    doc += [f"* `{k}`: {v}." for k, v in HYP_CLASSES.items()]
    doc += ["", "Kinds of `conclusion_form`:", ""]
    doc += [f"* `{k}`: {v}." for k, v in CF_KINDS.items()]
    doc += ["", "## How the types are printed", "",
            "Binders are printed with their brackets: `(x : A)` explicit, `{x : A}` implicit, "
            "`⦃x : A⦄` strict implicit, `[x : C]` instance. Universe levels and full names are "
            "shown. Inside a term, implicit and instance arguments of applications are hidden "
            "(the instances behind `+`, `≤`, `∑`, coercions written `↑`); the field "
            "`type_explicit` of `data/ledger/types.jsonl` shows them. A hypothesis written "
            "with a named proposition of the library (in a binder, a field of a structure or "
            "the conclusion) is printed unfolded under the entry, one level deep: a "
            "definition used inside the unfolded body is not unfolded.", "",
            "The screen column is mechanical: \"same head as the conclusion\" marks a "
            "hypothesis built with the same constant as the conclusion, \"named "
            "proposition\" one built with a proposition defined in the library. A mark is a "
            "prompt to read the hypothesis, not a finding.", "",
            "\"Used by\" lists the declarations of the library that are not internal details "
            "and whose type or value mentions the declaration, directly or through internal "
            "auxiliary declarations (proof terms and equation lemmas that Lean generates).", ""]
    doc += ["## Findings", ""]
    for flag, title in FLAGS.items():
        rows = [n for n, _, _ in main if flag in (entries.get(n) or {}).get("flags", [])]
        doc += [f"### {title}", ""]
        doc += [f"* [`{n}`](#{anchor(n)}): {one_line(entries[n]['summary'])}" for n in rows] \
            or ["None."]
        doc.append("")
    unrecorded = [n for n, _, ids in sup if not ids]
    doc += ["### Declarations of the central modules that no record names", "",
            f"{len(unrecorded)} of the {len(sup)} supporting declarations are named by no "
            "record; they are listed in the last section with \"none\".", ""]
    doc += ["## Index", "", "| Declaration | Kind | Rules | Records | Flags |",
            "|---|---|---|---|---|"]
    for n, rules, ids in main:
        t = types.get(n) or {}
        doc.append(f"| [`{n}`](#{anchor(n)}) | {t.get('kind', '')} | {', '.join(rules)} | "
                   f"{', '.join(f'`{i}`' for i in ids)} | "
                   f"{', '.join((entries.get(n) or {}).get('flags', []))} |")
    doc += ["", "## Entries", ""]
    for n, rules, ids in main:
        t = types.get(n) or {}
        e = entries.get(n) or {}
        doc += [f"<a id=\"{anchor(n)}\"></a>", "", f"### {n}", ""]
        doc += [f"Kind: {t.get('kind')}. Module: `{t.get('module')}`, line {t.get('line')}. "
                f"Axioms: {', '.join(t.get('axioms') or []) or 'none'}. Rules: "
                f"{', '.join(rules)}.", ""]
        doc += ["Records: " + "; ".join(
            f"`{i}` ({recs[i].get('statement_status')}, {recs[i].get('proof_status')}"
            + (f", scope: {one_line(recs[i]['scope'])}" if recs[i].get("scope") else "") + ")"
            for i in ids) + ".", ""]
        doc += [e.get("summary", ""), ""]
        doc += code_block(t.get("signature", ""))
        if t.get("fields"):
            doc += ["", "Fields:", ""]
            doc += code_block("\n".join(f"{f['name']} : {f['type']}" for f in t["fields"]))
        if t.get("kind") == "definition" and t.get("value") is not None:
            doc += ["", "Body:", ""]
            doc += code_block(t["value"])
        doc += ["", "Hypotheses stated on the page:", ""]
        doc += [f"* {h}" for h in e.get("page_hypotheses") or ["none"]]
        cls = e.get("binders") or {}
        scr = screened(t)
        if cls:
            doc += ["", "| Hypothesis | Type | Class | Screen | Reading |", "|---|---|---|---|---|"]
            for b in hyp_items(t):
                if b["name"] in cls:
                    c = cls[b["name"]]
                    cl = c["class"] + (f" ({c['kind']})" if c.get("kind") else "")
                    doc.append(f"| `{one_line(b['name'])}` | `{one_line(b['type'])}` | "
                               f"{cl} | {'; '.join(scr.get(b['name'], []))} | "
                               f"{one_line(c.get('note', ''))} |")
        if t.get("propositions"):
            doc += ["", "Named propositions in the hypotheses or the conclusion, unfolded:", ""]
            for p in t["propositions"]:
                if p.get("kind") == "structure":
                    body = " where\n  " + p["value"].replace("\n", "\n  ")
                else:
                    body = " :=\n  " + p["value"]
                doc += code_block(p["signature"] + body)
        doc += ["", "Existence and inhabitation:", ""]
        inh = e.get("inhabitation") or {}
        for k, v in inh.items():
            w = witnesses(inventory, k) if (decls.get(k) or {}).get("kind") in (
                "structure", "class") else []
            extra = (" Declarations that build a term with the constructor: "
                     + ", ".join(f"`{x}`" for x in w) + ".") if w else ""
            doc.append(f"* `{k}`: {v}{extra}")
        if not inh:
            doc.append("* no project structure or class in the type, so no obligation beyond "
                       "the hypotheses above")
        if e.get("joint"):
            doc += ["", f"Joint satisfiability of the hypotheses: {e['joint']}"]
        doc += ["", f"Objects of the papers: {e.get('paper_objects', '')}", ""]
        u = users.get(n) or []
        doc += ["Used by: " + (", ".join(f"`{x}`" for x in u) if u else "no declaration") + ".",
                ""]
        doc += [f"Missing implication: {e.get('missing_implication', '')}", ""]
    doc += ["## Not yet in the ledger", "",
            "Declarations that a curated record names as its primary declaration, that have "
            "no entry, and that lie in a module on the chain of Corollary 3.12 of IUT III or "
            "of the final step of Theorem 1.10 of IUT IV outside the central modules (module "
            "names starting with " + ", ".join(f"`{p}`" for p in WIDER_PREFIXES) + "). The "
            "selection rule does not take them; a rule that took these modules as central "
            f"would add these {sum(map(len, wider.values()))} declarations.", "",
            "| Module | Declarations |", "|---|---|"]
    doc += [f"| `{m}` | {', '.join(f'`{x}`' for x in xs)} |" for m, xs in wider.items()]
    supn = {n for n, _, _ in sup}
    doc += ["", "Structures of the library that selected declarations quantify over and that "
            "have no entry of their own (their inhabitation is discussed in the entries that "
            "quantify over them):", ""]
    doc += [f"* `{h}`, " + ("a supporting declaration" if h in supn else "not exported")
            + f"; quantified over by {len(us)} selected declaration"
            + ("s" if len(us) != 1 else "") + ": " + ", ".join(f"`{u}`" for u in us)
            for h, us in heads.items()] or ["* none"]
    doc += ["", "## Supporting declarations", "",
            "| Declaration | Kind | Source | Records | Hypotheses that are propositions |",
            "|---|---|---|---|---|"]
    for n, src, ids in sup:
        t = types.get(n) or {}
        hyps = ", ".join(f"`{b}`" for b in prop_binders(t)) if t.get("kind") == "theorem" else ""
        doc.append(f"| `{n}` | {t.get('kind', '')} | {src[0]} | "
                   f"{', '.join(f'`{i}`' for i in ids) or 'none'} | {hyps} |")
    return "\n".join(doc).rstrip() + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("command", nargs="?", default="render",
                    choices=("render", "names", "digests", "acknowledge"))
    ap.add_argument("names", nargs="*", help="declarations, for digests and acknowledge")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--root", default=str(ROOT))
    ap.add_argument("--ledger-dir", default=None)
    ap.add_argument("--out", default=None)
    a = ap.parse_args()
    root = Path(a.root)
    ledger = Path(a.ledger_dir) if a.ledger_dir else root / "data" / "ledger"
    out = Path(a.out) if a.out else root / "docs" / "ASSUMPTIONS_LEDGER.md"
    recs = load_records(root)
    inventory = load_json(root / "data" / "lean_declarations.json")
    decls = {d["name"]: d for d in inventory["declarations"]}
    main_list, sup = select(recs, inventory)
    names = names_text(main_list, sup)
    if a.command == "names" and not a.check:
        (ledger / "names.txt").write_text(names)
        print(f"ledger: {len(main_list)} declarations, {len(sup)} supporting")
        return
    types = load_types(ledger / "types.jsonl")
    entries = load_json(ledger / "entries.json")
    now = stamp(root)
    if a.command in ("digests", "acknowledge"):
        selected = {n for n, _, _ in main_list}
        if a.command == "acknowledge" and not a.names:
            sys.exit("gen_ledger: acknowledge needs the names of the declarations")
        bad = [n for n in a.names if n not in selected or n not in entries
               or n not in types or types[n].get("missing")]
        if bad:
            sys.exit("gen_ledger: not a selected declaration with an entry and an export: "
                     + ", ".join(bad))
        found = {n: dict(now, **digests(types[n])) for n in (a.names or sorted(selected))
                 if n in types and not types[n].get("missing")}
        if a.command == "digests":
            print(json.dumps(found, indent=1, ensure_ascii=False, sort_keys=True))
            return
        for n, d in found.items():
            entries[n]["digest"] = d
        (ledger / "entries.json").write_text(
            json.dumps(entries, indent=1, ensure_ascii=False, sort_keys=True) + "\n")
        print(f"ledger: digests recorded for {len(found)} entries: " + ", ".join(found))
        return
    errors = entry_errors(main_list, sup, types, entries, decls, now)
    users = consumers(inventory, {n for n, _, _ in main_list})
    text = render(main_list, sup, types, entries, recs, users, decls, inventory)
    if a.check:
        if (ledger / "names.txt").read_text() != names:
            errors.append("data/ledger/names.txt differs from the selection; run "
                          "scripts/gen_ledger.py names, then scripts/AssumptionsLedger.lean")
        if not out.exists() or out.read_text() != text:
            errors.append(f"{out.name} differs from what the inputs generate")
    else:
        out.write_text(text)
        print(f"ledger: {len(main_list)} entries written to {out.name}")
    for e in errors:
        print("error: " + e, file=sys.stderr)
    if errors:
        sys.exit(f"gen_ledger: {len(errors)} errors")


if __name__ == "__main__":
    main()
