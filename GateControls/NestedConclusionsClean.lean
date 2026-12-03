import AxiomGateLib

/-!
# Gate control: honest statements that alternate binders and connectives pass

A control for the axiom gate, not part of the library: nothing imports it and the library
build never compiles it. Run it only through `GateControls/run.sh`, which compiles the gate
as the module `AxiomGateLib`.

The counterpart of `GateControls/NestedConclusions.lean`. `cleanTwin` has the shape of its
first declaration with a leaf that is not registered. `pathHypothesis` and `pathDeep` conclude
`Challenge.ABC` below a hypothesis `Challenge.ABC` on the same path, the first right after a
binder inside a conjunct, the second after two alternations of binders and `∧`; both are
conditional statements and are accepted. `alternating` alternates binders and `∧` four times
around an equation; `GateControls/AlternatingFuel.lean` lowers the fuel on the same statement.

Expected result: the gate accepts this file with `0 matches, 0 undecided, 0 incomplete;
longest binder walk 4 binders, deepest split of ∧ and ↔ 3`.
-/

namespace GateControls

theorem cleanTwin : True ∧ ∀ n : ℕ, n = n → n = n :=
  ⟨trivial, fun _ h => h⟩

theorem pathHypothesis : True ∧ ∀ n : ℕ, Challenge.ABC → n = n → Challenge.ABC :=
  ⟨trivial, fun _ h _ => h⟩

theorem pathDeep :
    ∀ a : ℕ, True ∧ ∀ b : ℕ,
      (Challenge.ABC → True ∧ ∀ c : ℕ, a + b + c = c + b + a → Challenge.ABC) :=
  fun _ => ⟨trivial, fun _ h => ⟨trivial, fun _ _ => h⟩⟩

theorem alternating :
    ∀ a : ℕ, True ∧ ∀ b : ℕ, True ∧ ∀ c : ℕ, True ∧ ∀ e : ℕ, a + b + c + e = a + b + c + e :=
  fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => rfl⟩⟩⟩

end GateControls

run_cmd AxiomGate.run AxiomGate.controlConfig
