import AxiomGateLib

/-!
# Gate control: fuel exhaustion on an alternating statement fails

A control for the axiom gate, not part of the library: nothing imports it and the library
build never compiles it. Run it only through `GateControls/run.sh`, which compiles the gate
as the module `AxiomGateLib`.

The walk of check 3 over binders, `∧` and `↔` has one fuel for the whole statement: each part
it inspects, on any path, costs one unit. This control lowers the fuel to 8 (through `walkFuel`
of the configuration) on `alternating`, which alternates binders and `∧` four times and has 11
parts; it passes with the default fuel (`GateControls/NestedConclusionsClean.lean` has the same
statement). The walk inspects the statement, the first `∧` (the body behind `a`), its `True`,
the conjunct `∀ b`, the second `∧`, its `True`, the conjunct `∀ c` and the third `∧`, and then
reaches the third `True` with no fuel left. Running out is an error, never a pass.

Expected result: the gate rejects this file with 1 problem: `GateControls.alternating:
inspection by check 3 incomplete: the walk of binders, ∧ and ↔ ran out of fuel after 8 parts,
at a part behind 3 binders and 3 splits`.
-/

namespace GateControls

theorem alternating :
    ∀ a : ℕ, True ∧ ∀ b : ℕ, True ∧ ∀ c : ℕ, True ∧ ∀ e : ℕ, a + b + c + e = a + b + c + e :=
  fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => rfl⟩⟩⟩

end GateControls

run_cmd AxiomGate.run { AxiomGate.controlConfig with walkFuel := 8 }
