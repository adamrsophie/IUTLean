#!/usr/bin/env python3
"""The assumptions ledger: what each source-linked declaration of the library assumes.

Usage:
  python3 scripts/gen_ledger.py names     write data/ledger/names.txt from the records
  python3 scripts/gen_ledger.py           write docs/ASSUMPTIONS_LEDGER.md
  python3 scripts/gen_ledger.py --check   write nothing; exit 1 if names.txt or the document
                                          differ from what would be generated, or if an
                                          entry is missing, stale or incomplete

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
class or a class names a binder that the export does not have; so a changed signature forces
the entry to be read again.
"""
import argparse
import json
import sys
from collections import defaultdict
from pathlib import Path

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
    "conclusion_form": "one of three: the conclusion of the statement restated; a form of "
                       "Corollary 3.12 of IUT III (the authors' versions included), the "
                       "decisive comparison of the chain; or the display of the same proof "
                       "from which the conclusion follows by rearrangement alone",
}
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
    """For each name, the non-internal project declarations whose type or value mention it."""
    users = defaultdict(set)
    for d in inventory["declarations"]:
        if d.get("internal"):
            continue
        for r in d.get("refs") or []:
            if r in names and r != d["name"]:
                users[r].add(d["name"])
    return {n: sorted(users[n]) for n in names}


def entry_errors(main, sup, types, entries, decls):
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
            elif not (c.get("note") or "").strip():
                errors.append(f"{n}: hypothesis {b} has no note")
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


def render(main, sup, types, entries, recs, users, decls, inventory):
    doc = ["# Assumptions ledger", "",
           "Generated by `scripts/gen_ledger.py` from `data/ledger/entries.json`, "
           "`data/ledger/types.jsonl` (written by `scripts/AssumptionsLedger.lean`), the "
           "curated records and `data/lean_declarations.json`. Do not edit by hand.", "",
           "For each Lean declaration that a curated record ties to a statement of the "
           "papers, this ledger prints the elaborated type with every binder and reads each "
           "hypothesis: stated on the page, a side condition, a condition added in Lean, an "
           "assumed claim, or the conclusion itself in another form. The axiom check of the "
           "library cannot make that distinction: a theorem whose hypothesis is the "
           "inequality it is about uses no axiom beyond the standard three. The ledger also "
           "says whether each structure a declaration quantifies over has a term in the "
           "library, which objects of the papers would instantiate it and whether that is "
           "done in Lean, which declarations use it, and which implication is missing to "
           "reach the statement of the paper. Nothing here says that a statement of the "
           "papers, Corollary 3.12 of IUT III or the abc conjecture is proved or refuted.", "",
           "Page references in the entries are those of the cited curated records; the "
           "entries say \"per record\" where a page is quoted from a record.", "",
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
    doc += ["", "## How the types are printed", "",
            "Binders are printed with their brackets: `(x : A)` explicit, `{x : A}` implicit, "
            "`⦃x : A⦄` strict implicit, `[x : C]` instance. Universe levels and full names are "
            "shown. Inside a term, implicit and instance arguments of applications are hidden "
            "(the instances behind `+`, `≤`, `∑`, coercions written `↑`); the field "
            "`type_explicit` of `data/ledger/types.jsonl` shows them. A hypothesis written "
            "with a named proposition of the library is printed unfolded under the entry.", "",
            "The screen column is mechanical: \"same head as the conclusion\" marks a "
            "hypothesis built with the same constant as the conclusion, \"named "
            "proposition\" one built with a proposition defined in the library. A mark is a "
            "prompt to read the hypothesis, not a finding.", ""]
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
                    doc.append(f"| `{one_line(b['name'])}` | `{one_line(b['type'])}` | "
                               f"{c['class']} | {'; '.join(scr.get(b['name'], []))} | "
                               f"{one_line(c.get('note', ''))} |")
        if t.get("propositions"):
            doc += ["", "Named propositions in the hypotheses or the conclusion, unfolded:", ""]
            for p in t["propositions"]:
                doc += code_block(p["signature"] + " :=\n  " + p["value"])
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
    doc += ["## Supporting declarations", "",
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
    ap.add_argument("command", nargs="?", default="render", choices=("render", "names"))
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
    errors = entry_errors(main_list, sup, types, entries, decls)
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
