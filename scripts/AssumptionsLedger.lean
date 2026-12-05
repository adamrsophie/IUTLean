import IUT
import Challenge.Defs

/-!
# Elaborated types of chosen declarations, for the assumptions ledger

Run after `lake build` with

    LEDGER_NAMES=data/ledger/names.txt LEDGER_TYPES_OUT=data/ledger/types.jsonl \
      lake env lean scripts/AssumptionsLedger.lean

`LEDGER_NAMES` is a text file with one full declaration name per line; empty lines and lines
starting with `#` are skipped. Without `LEDGER_TYPES_OUT` the output goes to standard output.
The output has one JSON object per line, one line per name, in the order of the names file,
so that the same names and the same build give the same bytes.

For each declaration the object records:

* `name`, `kind` (theorem, definition, structure, class, inductive, constructor, projection,
  instance, axiom, opaque), `module`, `line` (first line of the declaration in its source file);
* `universe_params`: the universe level parameters;
* `signature`: the declaration as `#check` prints its signature, with every binder kept and
  shown with its bracket: `(x : A)` explicit, `{x : A}` implicit, `⦃x : A⦄` strict implicit,
  `[inst : C]` instance;
* `binders`: the leading binders of the type, each with its name, its bracket (`explicit`,
  `implicit`, `strict_implicit`, `instance`), its type, and two flags: `is_prop` (the binder is a
  hypothesis: its type is a proposition) and `is_class` (its type is a class), and `head`, the
  constant at the head of its type (it names the structure a binder quantifies over);
* `conclusion`: the type after the leading binders;
* `conclusion_head`: the constant at the head of the conclusion, or null;
* `propositions`: for each project definition whose type ends in `Prop` and that heads a
  hypothesis, a field of the declaration (structures and classes) whose type is a
  proposition, or the conclusion, its signature and its body, so that a hypothesis written
  with a named proposition (`S.Containment`, a `...Claim`, `IsHullMap`) can be read unfolded;
* `structures`: for each project structure or class at the head of a leading binder, its
  fields (name, type, `is_prop`, `head`), so that a change of the structure changes the
  record;
* `definitions`: for each project definition that occurs in the type, in the fields (a
  structure or class) or in the body (a definition), but not those that occur only inside
  the bodies of others, its name and `body_hash`, the structural hash (`Expr.hash`) of its
  body, so that a change of its body changes the record;
* `type_explicit`: the whole type printed with `pp.explicit`, so that every implicit argument
  and every instance argument of every application is shown;
* `fields` (structures and classes only): the fields of the constructor after the parameters,
  each with its name, type, the flag `is_prop` and `head`;
* `value` (definitions only): the body of the definition;
* `axioms`: the axioms the declaration depends on (`Lean.collectAxioms`);
* `doc`: the docstring, or null.

Printing choices. All fields except `type_explicit` use the default notation with these
options: `pp.fullNames`, `pp.proofs`, `pp.deepTerms`, `pp.piBinderTypes`,
`pp.funBinderTypes` on, `pp.fieldNotation.generalized` on (`S.Containment` for
`Containment S`), width 100. Universe levels are given once, in `universe_params`, and in
`type_explicit`, which is printed with `pp.explicit` and `pp.universes` (with `pp.universes`
the notation `≤`, `+` is lost, so the readable fields keep it off). What this hides: implicit and instance arguments of applications
inside a term (the type class instances behind `+`, `≤`, `∑`, coercions written `↑`), which
`type_explicit` shows; binders are never hidden. The pretty printer is not a parser: the
output is for reading, and the kernel term is the authority.

This file is a reporting script. It is not part of the library and nothing imports it.
-/

open Lean Elab Command Meta

namespace AssumptionsLedger

/-- A short name for the kind of a constant. -/
def kindOf (env : Environment) (ci : ConstantInfo) : String :=
  match ci with
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .inductInfo _ =>
    if isClass env ci.name then "class"
    else if isStructure env ci.name then "structure"
    else "inductive"
  | .defnInfo _ =>
    if Meta.isInstanceCore env ci.name then "instance"
    else if env.isProjectionFn ci.name then "projection"
    else "definition"

/-- The bracket of a binder. -/
def binderString : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strict_implicit"
  | .instImplicit => "instance"

/-- The options of the readable fields. -/
def readable (o : Options) : Options :=
  let o := o.setBool `pp.fullNames true
  let o := o.setBool `pp.proofs true
  let o := o.setBool `pp.deepTerms true
  let o := o.setBool `pp.piBinderTypes true
  let o := o.setBool `pp.funBinderTypes true
  let o := o.setBool `pp.fieldNotation.generalized true
  let o := o.set `pp.maxSteps (1000000 : Nat)
  o.set `format.width (100 : Nat)

/-- The options of `type_explicit`. -/
def explicitOpts (o : Options) : Options :=
  ((readable o).setBool `pp.explicit true).setBool `pp.universes true

/-- Print an expression with the readable options. -/
def pp (e : Expr) : MetaM String :=
  withOptions readable do return toString (← ppExpr e)

/-- The constant at the head of a type, after its own leading binders (`S` for `S X ι` and
for `∀ x, S x`), or null. -/
def headOf (e : Expr) : Option String :=
  (e.getForallBody.getAppFn.constName?).map toString

/-- The leading binders of a type, with their flags, and the conclusion. -/
def bindersOf (type : Expr) : MetaM (Array Json × String) :=
  forallTelescope type fun xs body => do
    let mut out := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      out := out.push <| Json.mkObj [
        ("name", toJson d.userName.toString),
        ("bracket", toJson (binderString d.binderInfo)),
        ("type", toJson (← pp d.type)),
        ("is_prop", toJson (← isProp d.type)),
        ("is_class", toJson ((← isClass? d.type).isSome)),
        ("head", toJson (headOf d.type))]
    return (out, ← pp body)

/-- The fields of a structure: the constructor binders after the parameters. -/
def fieldsOf (env : Environment) (n : Name) : MetaM (Option (Array Json)) := do
  let some (.inductInfo ii) := env.find? n | return none
  unless isStructure env n do return none
  let [ctor] := ii.ctors | return none
  let some cinfo := env.find? ctor | return none
  forallTelescope cinfo.type fun xs _ => do
    let mut out := #[]
    for x in xs[ii.numParams:] do
      let d ← x.fvarId!.getDecl
      out := out.push <| Json.mkObj [
        ("name", toJson d.userName.toString),
        ("type", toJson (← pp d.type)),
        ("is_prop", toJson (← isProp d.type)),
        ("head", toJson (headOf d.type))]
    return some out

/-- The heads of the fields of a structure whose type is a proposition. -/
def fieldPropHeads (env : Environment) (n : Name) : MetaM (Array String) := do
  let some (.inductInfo ii) := env.find? n | return #[]
  unless isStructure env n do return #[]
  let [ctor] := ii.ctors | return #[]
  let some cinfo := env.find? ctor | return #[]
  forallTelescope cinfo.type fun xs _ => do
    let mut hs : Array String := #[]
    for x in xs[ii.numParams:] do
      let t ← inferType x
      if ← isProp t then
        if let some h := headOf t then hs := hs.push h
    return hs

/-- Whether a module belongs to the project. -/
def isProjectModule (m : Name) : Bool :=
  (`IUT).isPrefixOf m || (`Challenge).isPrefixOf m || m == `Solution

/-- The fields of a structure as lines `name : type`, or none. -/
def fieldsText (env : Environment) (n : Name) : MetaM (Option String) := do
  let some (.inductInfo ii) := env.find? n | return none
  unless isStructure env n do return none
  let [ctor] := ii.ctors | return none
  let some cinfo := env.find? ctor | return none
  forallTelescope cinfo.type fun xs _ => do
    let mut out : Array String := #[]
    for x in xs[ii.numParams:] do
      let d ← x.fvarId!.getDecl
      out := out.push (d.userName.toString ++ " : " ++ (← pp d.type))
    return some ("\n".intercalate out.toList)

/-- The project definitions and structures whose type ends in `Prop` among the given heads,
with their signature and body (the fields, for a structure, with `kind` "structure"): what a
hypothesis or a conclusion written with them unfolds to. -/
def propositionsOf (heads : Array String) : MetaM (Array Json) := do
  let env ← getEnv
  let mut out := #[]
  let mut seen : Array String := #[]
  for h in heads do
    if seen.contains h then continue
    seen := seen.push h
    let n := h.toName
    let some ci := env.find? n | continue
    let some idx := env.getModuleIdxFor? n | continue
    unless isProjectModule env.header.moduleNames[idx]! do continue
    let endsInProp ← forallTelescope ci.type fun _ body => return body.isProp
    unless endsInProp do continue
    let mut kind := "definition"
    let mut value? : Option String := none
    if let .defnInfo di := ci then
      value? := some (← pp di.value)
    else
      kind := "structure"
      value? ← fieldsText env n
    let some value := value? | continue
    let sig ← withOptions readable do return toString (← PrettyPrinter.ppSignature n).fmt
    out := out.push <| Json.mkObj [("name", toJson h), ("kind", toJson kind),
      ("signature", toJson sig), ("value", toJson value)]
  return out

/-- The project structures and classes among the given heads, with their fields. -/
def structuresOf (heads : Array String) : MetaM (Array Json) := do
  let env ← getEnv
  let mut out := #[]
  let mut seen : Array String := #[]
  for h in heads do
    if seen.contains h then continue
    seen := seen.push h
    let n := h.toName
    let some idx := env.getModuleIdxFor? n | continue
    unless isProjectModule env.header.moduleNames[idx]! do continue
    let some fs ← fieldsOf env n | continue
    out := out.push <| Json.mkObj [("name", toJson h), ("fields", Json.arr fs)]
  return out

/-- The project definitions (instances and `self` excepted) that occur in the given terms,
with the structural hash of each body. -/
def definitionsIn (self : Name) (es : Array Expr) : MetaM (Array Json) := do
  let env ← getEnv
  let mut out := #[]
  let mut seen : Array Name := #[self]
  for c in es.foldl (fun acc e => acc ++ e.getUsedConstants) #[] do
    if seen.contains c then continue
    seen := seen.push c
    let some (.defnInfo di) := env.find? c | continue
    let some idx := env.getModuleIdxFor? c | continue
    unless isProjectModule env.header.moduleNames[idx]! do continue
    if Meta.isInstanceCore env c then continue
    out := out.push <| Json.mkObj [("name", toJson c.toString),
      ("body_hash", toJson (toString di.value.hash))]
  return out

/-- The record of one declaration. -/
def record (n : Name) : MetaM Json := do
  let env ← getEnv
  let some ci := env.find? n |
    return Json.mkObj [("name", toJson n.toString), ("missing", toJson true)]
  let moduleName := ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i]!).getD
    .anonymous
  let line := (← findDeclarationRanges? n).map (·.range.pos.line)
  let sig ← withOptions readable do return toString (← PrettyPrinter.ppSignature n).fmt
  let (binders, conclusion) ← bindersOf ci.type
  let conclusionHead := headOf (← forallTelescope ci.type fun _ b => return b.getAppFn)
  let propHeads ← forallTelescope ci.type fun xs _ => do
    let mut hs : Array String := #[]
    for x in xs do
      let t ← inferType x
      if ← isProp t then
        if let some h := headOf t then hs := hs.push h
    return hs
  let props ← propositionsOf (propHeads ++ (← fieldPropHeads env n) ++ conclusionHead.toArray)
  let binderHeads ← forallTelescope ci.type fun xs _ => do
    let mut hs : Array String := #[]
    for x in xs do
      if let some h := headOf (← inferType x) then hs := hs.push h
    return hs
  let structs ← structuresOf binderHeads
  let mut scanned : Array Expr := #[ci.type]
  if let .defnInfo di := ci then scanned := scanned.push di.value
  if let .inductInfo ii := ci then
    for c in ii.ctors do
      if let some cc := env.find? c then scanned := scanned.push cc.type
  let explicitType ← withOptions explicitOpts do return toString (← ppExpr ci.type)
  let axioms ← collectAxioms n
  let doc ← findDocString? env n
  let mut fields : List (String × Json) := [
    ("name", toJson n.toString),
    ("kind", toJson (kindOf env ci)),
    ("module", toJson moduleName.toString),
    ("line", toJson line),
    ("universe_params", toJson (ci.levelParams.map toString)),
    ("signature", toJson sig),
    ("binders", Json.arr binders),
    ("conclusion", toJson conclusion),
    ("conclusion_head", toJson conclusionHead),
    ("propositions", Json.arr props),
    ("structures", Json.arr structs),
    ("definitions", Json.arr (← definitionsIn n scanned)),
    ("type_explicit", toJson explicitType),
    ("axioms", toJson ((axioms.map toString).qsort (· < ·))),
    ("doc", toJson doc)]
  if let some fs ← fieldsOf env n then
    fields := fields ++ [("fields", Json.arr fs)]
  if let .defnInfo di := ci then
    fields := fields ++ [("value", toJson (← pp di.value))]
  return Json.mkObj fields

end AssumptionsLedger

open AssumptionsLedger in
#eval show CommandElabM Unit from do
  let some path ← IO.getEnv "LEDGER_NAMES" |
    throwError "set LEDGER_NAMES to a file with one declaration name per line"
  let lines := (← IO.FS.lines path).toList.map fun l => l.trimAscii.toString
  let names := lines.filter fun l => !l.isEmpty && !l.startsWith "#"
  let mut out := ""
  for s in names do
    let j ← liftTermElabM (record s.toName)
    out := out ++ j.compress ++ "\n"
  match ← IO.getEnv "LEDGER_TYPES_OUT" with
  | some p => IO.FS.writeFile p out
  | none => IO.print out
