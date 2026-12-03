import AxiomGateLib

/-!
# Gate control: a registered statement behind binders inside a conjunct or a side of an `↔`

A control for the axiom gate, not part of the library: nothing imports it and the library
build never compiles it. Run it only through `GateControls/run.sh`, which compiles the gate
as the module `AxiomGateLib`.

Check 3 alternates: it strips the binders of the statement, splits `∧` and `↔`, strips the
binders of each part, splits again, and so on to any depth. A hypothesis exempts only the parts
below it on its own path. Each declaration below concludes `Challenge.ABC` where a walk that
strips only the leading binders would not look:

* `forallInConjunct`, from a hypothesis `False`: `True ∧ ∀ n : ℕ, n = n → Challenge.ABC`;
* `bareForall`, with no hypothesis at all: `True ∧ ∀ _ : ℕ, ABCIntModel`, where the provable
  local model `ABCIntModel` is registered for this run as a closed form through
  `extraRegistered` (as in `GateControls/ResolutionModel.lean`), since `Challenge.ABC` itself
  cannot be proved without a hypothesis or an axiom;
* `siblingHypothesis`, from a hypothesis `False`: the hypothesis `Challenge.ABC` of the first
  conjunct does not exempt the conclusion of the second;
* `deepAlternation`, from a hypothesis `False`: seven alternations of binders and connectives
  (`∀`, `∧`, `∀`, `↔`, `∀`, `∧`, `∀`, `→`) before `Challenge.ABC`.

Expected result: the gate rejects this file with 4 problems: `GateControls.forallInConjunct:
concludes Challenge.ABC (registered form) without a hypothesis that mentions a registered
statement`, the same for `GateControls.siblingHypothesis` and `GateControls.deepAlternation`,
and `GateControls.bareForall: concludes GateControls.ABCIntModel (registered form) without a
hypothesis that mentions a registered statement`.
-/

namespace GateControls

theorem forallInConjunct (h : False) : True ∧ ∀ n : ℕ, n = n → Challenge.ABC :=
  h.elim

/-- Local model of a closed form, provable. -/
def ABCIntModel : Prop := (2 : ℕ) + 2 = 4

theorem bareForall : True ∧ ∀ _ : ℕ, ABCIntModel :=
  ⟨trivial, fun _ => rfl⟩

theorem siblingHypothesis (h : False) : (Challenge.ABC → True) ∧ ∀ _ : ℕ, Challenge.ABC :=
  h.elim

theorem deepAlternation (h : False) :
    ∀ a : ℕ, True ∧ ∀ b : ℕ,
      (True ↔ ∀ c : ℕ, True ∧ ∀ e : ℕ, a + b + c + e = 0 → Challenge.ABC) :=
  h.elim

end GateControls

run_cmd AxiomGate.run { AxiomGate.controlConfig with
  extraRegistered := [(`GateControls.ABCIntModel, `GateControls.NestedConclusions, true, "form")] }
