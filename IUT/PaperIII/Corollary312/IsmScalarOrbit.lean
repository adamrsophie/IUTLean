import IUT.PaperII.IsmRigidity
import IUT.PaperIII.Corollary312.ScalarOrbitHull
import IUT.PaperIII.Corollary312.UpperSemiCompatibility
import IUT.PaperIV.LocalFields.TensorAdditivity

/-!
# Scalar orbits of compatible finite-level families

This is a model of independent copies of `Ism` acting on direct summands. Its hull, volume,
and stability results assume `ismRigidClassFieldClaim`, the existence theorem of local
class field theory in the lattice form used by the finite-level rigidity theorem. That
hypothesis is not proved here. The regions are inputs, not reconstructed pilot regions.

Source: Mochizuki, *Inter-universal Teichmüller Theory III*, Proposition 1.2 (vi), page 32,
and Theorem 3.11 (i), (ii), pages 154 to 156. Pages read and checked against rendered
images: 32, 154, 155 and 156. Page 32 gives an orbit of log-module isomorphisms compatible
with Galois actions, log-shells and log-volumes. Page 154 specifies independent copies
on each direct summand of each tensor factor at a nonarchimedean place. Part (ii) compares
the packet data before the actions of (i). The finite-level realization of `Ism` enters
only through the library definitions and theorems, not a rereading of IUT II.

The action is formed by restricting tuples of compatible permutations of one ambient field
to finite levels. On the product of these levels, the named hypothesis implies coordinatewise
unit scalarity and hence no enlargement of the hull by the orbit. A product of one-factor
log-shells is a stable container for the modeled slot.

## Not proved

* The source transport: that every allowed nonarchimedean summand action of Theorem 3.11 (i)
  restricts from an `ismRigidFamily` after the reconstruction of Proposition 1.2 (vi), and
  that the induced maps on tensor packets intertwine with the modeled action.
  `Ind2TensorTransport.lean` supplies the finite-level factorwise tensor construction,
  distinguishing the input summands from the output fields of each split block. It does
  not identify the reconstructed summand or packet actions with that construction.
  No source identification between the input summands and the split output fields
  is asserted.
* Stability of an arbitrary submodule for independent coordinate scalars, or that the
  image of an actual tensor log-shell under a splitting is a product of coordinate
  submodules. The only tensor transport here is conjugation through a supplied equivalence.
* The other conjunct of `ContainerStable` remains the condition on the first slot, unchanged.
  No claim about (Ind1), (Ind3), or Corollary 3.12 as a whole is made.
-/

namespace IUT.PaperIII.Corollary312

open MeasureTheory Set IUT.Prerequisites.PadicVolume IUT.Prerequisites.PadicLog
  IUT.PaperII.IsmRigidity IUT.PaperII.IsmFiniteLevel IUT.PaperIV.LocalFields
open scoped Pointwise

variable (p : ℕ) [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω]
  [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω]

/-- The subgroup of ambient permutations that are compatible finite-level families.
This model definition does not require the class field hypothesis. -/
def ismScalarFamilyGroup : Subgroup (Equiv.Perm Ω) where
  carrier := {g | ismRigidFamily p Ω g}
  one_mem' F _ := ⟨1, Subgroup.one_mem _, fun _ => rfl⟩
  mul_mem' {g h} hg hh F _ := by
    obtain ⟨a, ha, hga⟩ := hg F
    obtain ⟨b, hb, hhb⟩ := hh F
    refine ⟨a * b, Subgroup.mul_mem _ ha hb, fun x => ?_⟩
    change ((a (b x) : F) : Ω) = g (h x)
    rw [hga, hhb]
  inv_mem' {g} hg F _ := by
    obtain ⟨a, ha, hga⟩ := hg F
    refine ⟨a⁻¹, Subgroup.inv_mem _ ha, fun x => ?_⟩
    apply g.injective
    change g ((a.symm x : F) : Ω) = g (g.symm (x : Ω))
    rw [← hga, LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- In an algebraic ambient extension, every compatible family is the underlying function of
a group element. This model identification does not require the class field hypothesis. -/
theorem ismScalarFamily_exists_perm [Algebra.IsAlgebraic ℚ_[p] Ω] (Φ : Ω → Ω)
    (hΦ : ismRigidFamily p Ω Φ) :
    ∃ g : ismScalarFamilyGroup p (Ω := Ω), ⇑(g : Equiv.Perm Ω) = Φ := by
  have fin (S : Set Ω) [Finite S] :
      FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have bij : Function.Bijective Φ := by
    constructor
    · intro x y hxy
      let _ := fin ({x, y} : Set Ω)
      let F := IntermediateField.adjoin ℚ_[p] ({x, y} : Set Ω)
      let a : F := ⟨x, IntermediateField.subset_adjoin _ _ (by simp)⟩
      let b : F := ⟨y, IntermediateField.subset_adjoin _ _ (by simp)⟩
      obtain ⟨f, _, hf⟩ := hΦ F
      exact congrArg Subtype.val (f.injective (Subtype.ext ((hf a).trans (hxy.trans (hf b).symm))))
    · intro x
      let _ := fin ({x} : Set Ω)
      let F := IntermediateField.adjoin ℚ_[p] ({x} : Set Ω)
      let a : F := ⟨x, IntermediateField.subset_adjoin _ _ (by simp)⟩
      obtain ⟨f, _, hf⟩ := hΦ F
      exact ⟨f.symm a, (hf (f.symm a)).symm.trans (congrArg Subtype.val (f.apply_symm_apply a))⟩
  exact ⟨⟨Equiv.ofBijective Φ bij, hΦ⟩, rfl⟩

variable {ι : Type*} (L : ι → IntermediateField ℚ_[p] Ω)
  [∀ s, FiniteDimensional ℚ_[p] (L s)]

/-- Restrict one family to one finite level, with no class field hypothesis. -/
private noncomputable def ismScalarLevel (g : ismScalarFamilyGroup p (Ω := Ω))
    (F : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] F] : F ≃ₗ[ℤ_[p]] F :=
  (g.property F).choose

/-- The chosen restriction acts by the given ambient permutation, without the class field
hypothesis. -/
private theorem ismScalarLevel_coe (g : ismScalarFamilyGroup p (Ω := Ω))
    (F : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] F] (x : F) :
    ((ismScalarLevel p g F x : F) : Ω) = (g : Equiv.Perm Ω) x :=
  (g.property F).choose_spec.2 x

/-- The factorwise action of tuples of compatible families, defined without the class field
hypothesis. The acting subgroup on the product is the range of this homomorphism. -/
noncomputable def ismScalarAction :
    (ι → ismScalarFamilyGroup p (Ω := Ω)) →* Equiv.Perm (∀ s, L s) where
  toFun g := Equiv.piCongrRight fun s => (ismScalarLevel p (g s) (L s)).toEquiv
  map_one' := by
    ext x s
    exact ismScalarLevel_coe p 1 (L s) (x s)
  map_mul' g h := by
    ext x s
    change ((ismScalarLevel p (g s * h s) (L s) (x s) : L s) : Ω) =
      ((ismScalarLevel p (g s) (L s) (ismScalarLevel p (h s) (L s) (x s)) : L s) : Ω)
    rw [ismScalarLevel_coe, ismScalarLevel_coe, ismScalarLevel_coe]
    rfl

/-- The modeled second slot is the image of the action. The first slot is arbitrary.
This model definition does not require the class field hypothesis. -/
noncomputable def ismScalarOrbit (A : Subgroup (Equiv.Perm (∀ s, L s))) (S : Set (∀ s, L s)) :
    IndeterminacyOrbit (∀ s, L s) (Equiv.Perm (∀ s, L s)) :=
  ⟨A, (ismScalarAction p L).range, S⟩

/-- Under the named class field hypothesis, each tuple acts by one `ℤ_p` unit per coordinate. -/
theorem ismScalar_action_units (hCFT : ismRigidClassFieldClaim p Ω)
    (g : ι → ismScalarFamilyGroup p (Ω := Ω)) :
    ∃ c : ι → ℤ_[p]ˣ, ∀ x : ∀ s, L s, ∀ s,
      (ismScalarAction p L g x) s = (c s : ℤ_[p]) • x s := by
  choose c hc using fun s => ismRigid_family_scalar p Ω hCFT (g s : Equiv.Perm Ω) (g s).property
  refine ⟨c, fun x s => Subtype.ext ?_⟩
  change ((ismScalarLevel p (g s) (L s) (x s) : L s) : Ω) = _
  rw [ismScalarLevel_coe, hc s (L s)]
  rw [← IntermediateField.coe_smul]

/-- Under the named class field hypothesis, the action is by the units of `ScalarOrbitHull`. -/
theorem ismScalar_action_scalar (hCFT : ismRigidClassFieldClaim p Ω)
    (g : ι → ismScalarFamilyGroup p (Ω := Ω)) :
    letI : ∀ s, NormedField (L s) := fun s => spectralNorm.normedField ℚ_[p] (L s)
    letI : ∀ s, NormedAlgebra ℚ_[p] (L s) := fun s => spectralNorm.normedAlgebra ℚ_[p] (L s)
    ∃ c : ι → ℤ_[p]ˣ, ∀ x : ∀ s, L s,
      ismScalarAction p L g x = scalHullScalar p (L := fun s => L s) c • x := by
  let _ : ∀ s, NormedField (L s) := fun s => spectralNorm.normedField ℚ_[p] (L s)
  let _ : ∀ s, NormedAlgebra ℚ_[p] (L s) := fun s => spectralNorm.normedAlgebra ℚ_[p] (L s)
  obtain ⟨c, hc⟩ := ismScalar_action_units p L hCFT g
  refine ⟨c, fun x => funext fun s => ?_⟩
  rw [hc]
  change (c s : ℤ_[p]) • x s =
    ((scalHullScalar p (L := fun s => L s) c : (∀ s, L s)ˣ) : ∀ s, L s) s * x s
  rw [scalHullScalar_apply, Algebra.smul_def,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (L s), PadicInt.algebraMap_apply]

/-- The orbit with only the modeled second slot ranges over tuples of families, with no class
field hypothesis. -/
theorem ismScalar_orbitUnion_eq (S : Set (∀ s, L s)) :
    (ismScalarOrbit p L ⊥ S).orbitUnion = ⋃ g, ismScalarAction p L g '' S := by
  have h : (ismScalarOrbit p L ⊥ S).jointGroup = (ismScalarAction p L).range := bot_sup_eq _
  unfold IndeterminacyOrbit.orbitUnion IndeterminacyOrbit.orbitImage
  rw [h]
  simp only [← Set.image_smul, Equiv.Perm.smul_def]
  change (⋃ a : (ismScalarAction p L).range, ⇑(a : Equiv.Perm (∀ s, L s)) '' S) = _
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun ⟨_, ⟨g, rfl⟩⟩ => ?_
    exact Set.subset_iUnion (fun g => ⇑(ismScalarAction p L g) '' S) g
  · refine Set.iUnion_subset fun g => ?_
    exact Set.subset_iUnion
      (fun a : (ismScalarAction p L).range => ⇑(a : Equiv.Perm (∀ s, L s)) '' S)
      ⟨_, ⟨g, rfl⟩⟩

/-- Under the named class field hypothesis, the model orbit adds nothing to the hull of any
region on the product of finite levels, with the spectral norms. -/
theorem ismScalar_orbitHull [Fintype ι] (hCFT : ismRigidClassFieldClaim p Ω)
    (S : Set (∀ s, L s)) :
    letI : ∀ s, NormedField (L s) := fun s => spectralNorm.normedField ℚ_[p] (L s)
    pktHull (ismScalarOrbit p L ⊥ S).orbitUnion = pktHull S := by
  let _ : ∀ s, NormedField (L s) := fun s => spectralNorm.normedField ℚ_[p] (L s)
  let _ : ∀ s, NormedAlgebra ℚ_[p] (L s) := fun s => spectralNorm.normedAlgebra ℚ_[p] (L s)
  have _ : ∀ s, ProperSpace (L s) := fun s => FiniteDimensional.proper ℚ_[p] (L s)
  choose c hc using ismScalar_action_scalar p L hCFT
  have h1 : scalHullScalar p (L := fun s => L s) (c 1) = 1 := by
    ext s
    simpa [scalHull_smul_apply] using congrFun (hc 1 (1 : ∀ s, L s)).symm s
  rw [ismScalar_orbitUnion_eq]
  have hf (g : ι → ismScalarFamilyGroup p (Ω := Ω)) :
      ⇑(ismScalarAction p L g) = fun x => scalHullScalar p (L := fun s => L s) (c g) • x :=
    funext (hc g)
  simp_rw [hf, Set.image_smul]
  exact scalHull_iUnion (fun g => scalHullScalar p (c g)) (fun g => scalHullScalar_mem p _)
    ⟨1, h1⟩ S

/-- Under the named class field hypothesis, the normalized log-volume of the hull does not
increase under the model orbit, for any region and any family of measures. -/
theorem ismScalar_muLog_orbit [Fintype ι] (hCFT : ismRigidClassFieldClaim p Ω) :
    letI : ∀ s, NormedField (L s) := fun s => spectralNorm.normedField ℚ_[p] (L s)
    letI : ∀ s, NormedAlgebra ℚ_[p] (L s) := fun s => spectralNorm.normedAlgebra ℚ_[p] (L s)
    letI : ∀ s, MeasurableSpace (L s) := fun s => borel (L s)
    ∀ (μ : ∀ s, Measure (L s)) (S : Set (∀ s, L s)),
      padicMuLog p (Measure.pi μ) pktHullIntegers (pktHull (ismScalarOrbit p L ⊥ S).orbitUnion) =
        padicMuLog p (Measure.pi μ) pktHullIntegers (pktHull S) := by
  intro μ S
  rw [ismScalar_orbitHull p L hCFT S]

/-- Under the named class field hypothesis, hull equality holds after conjugating the model
action by any supplied packet splitting. This is not an identification of the source action. -/
theorem ismScalar_tensor_orbit [Fintype ι] (hCFT : ismRigidClassFieldClaim p Ω)
    {T : Type*} [Ring T] [Algebra ℚ_[p] T] (e : T ≃ₐ[ℚ_[p]] ∀ s, L s) (U : Set T) :
    letI : ∀ s, NormedField (L s) := fun s => spectralNorm.normedField ℚ_[p] (L s)
    pktHull (e '' ⋃ g, e.symm '' (ismScalarAction p L g '' (e '' U))) = pktHull (e '' U) := by
  rw [← ismScalar_orbitHull p L hCFT (e '' U), ismScalar_orbitUnion_eq, Set.image_iUnion]
  congr 1
  apply Set.iUnion_congr
  intro g
  rw [Set.image_image]
  simp

/-- Under the named class field hypothesis, products of submodules automatically satisfy
the second conjunct of `ContainerStable`. The first conjunct stays exactly as in the API. -/
theorem ismScalar_containerStable_iff (hCFT : ismRigidClassFieldClaim p Ω)
    (A : Subgroup (Equiv.Perm (∀ s, L s))) (S : Set (∀ s, L s))
    {κ : Type*} (F : VerticalRegionFamily (∀ s, L s) κ) (M : ∀ s, Submodule ℤ_[p] (L s))
    (hF : F.shellContainer = {x | ∀ s, x s ∈ M s}) :
    (ismScalarOrbit p L A S).ContainerStable F ↔
      ∀ a ∈ A, a • F.shellContainer = F.shellContainer := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have hsub :
      ∀ a ∈ (ismScalarAction p L).range, a • F.shellContainer ⊆ F.shellContainer := by
    rintro _ ⟨g, rfl⟩ _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc⟩ := ismScalar_action_units p L hCFT g
    rw [hF] at hx ⊢
    intro s
    change (ismScalarAction p L g x) s ∈ M s
    rw [hc]
    exact (M s).smul_mem _ (hx s)
  intro a ha
  change a ∈ (ismScalarAction p L).range at ha
  refine Set.Subset.antisymm (hsub a ha) ?_
  calc
    F.shellContainer = a • (a⁻¹ • F.shellContainer) := (smul_inv_smul _ _).symm
    _ ⊆ a • F.shellContainer := Set.smul_set_mono (hsub a⁻¹ (Subgroup.inv_mem _ ha))

/-- The one-factor log-shell as a submodule, using the log-unit submodule and multiplication by
`p*`. This construction does not require the class field hypothesis. -/
noncomputable def ismScalarLogShell (K : Type*) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K] :
    Submodule ℤ_[p] K :=
  (tensorAddLogSubmodule p K).comap ((padicLogPStar p : ℤ_[p]) • LinearMap.id)

/-- Under the named class field hypothesis, the product of the actual one-factor
`extLogShell` containers satisfies the modeled second slot, leaving the first unchanged. -/
theorem ismScalar_logShell_containerStable_iff (hCFT : ismRigidClassFieldClaim p Ω)
    (A : Subgroup (Equiv.Perm (∀ s, L s))) (S : Set (∀ s, L s))
    {κ : Type*} (F : VerticalRegionFamily (∀ s, L s) κ)
    (hF : letI : ∀ s, NormedField (L s) := fun s => spectralNorm.normedField ℚ_[p] (L s)
      F.shellContainer = {x | ∀ s, x s ∈ extLogShell p (L s)}) :
    (ismScalarOrbit p L A S).ContainerStable F ↔
      ∀ a ∈ A, a • F.shellContainer = F.shellContainer := by
  apply ismScalar_containerStable_iff p L hCFT A S F (fun s => ismScalarLogShell p (L s))
  let _ : ∀ s, NormedField (L s) := fun s => spectralNorm.normedField ℚ_[p] (L s)
  let _ : ∀ s, NormedAlgebra ℚ_[p] (L s) := fun s => spectralNorm.normedAlgebra ℚ_[p] (L s)
  rw [hF]
  ext x
  apply forall_congr'
  intro s
  rw [extLogShell_mem_iff p]
  change _ ↔ ((padicLogPStar p : ℤ_[p]) • x s) ∈ tensorLogUnits p (L s)
  rw [Algebra.smul_def, map_natCast, tensorLogUnits, padicBridge_range_units_eq_unitSphere]

end IUT.PaperIII.Corollary312
