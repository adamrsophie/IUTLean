import IUT.PaperIII.Corollary312.IsmScalarOrbit
import IUT.PaperIV.LocalFields.Packets
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Localization.Module

/-!
# Tensor transport of compatible finite-level families

Source: Mochizuki, *Inter-universal Teichmüller Theory III*, Proposition 3.1, pages 92
and 93, and Theorem 3.11 (i), pages 154 and 155. Pages read and checked against rendered
images: 92, 93, 154 and 155. Page 92 indexes the tensor blocks by tuples of summands.
Page 93 describes the decomposition into ind-topological fields. Page 154 places the
independent copies of Ism on the input summands of each factor at nonarchimedean places.

This file treats finite levels, intermediate fields of one ambient extension of `ℚ_p`.
Finite products represent the finite direct sums. A splitting into fields is supplied
with its coordinate maps factoring through the indicated tensor blocks. The action on
the tensor is defined without class field theory. With `ismRigidClassFieldClaim`, a whole
block inherits the product of the input units, not independently selected output units.
The hull is taken after splitting and uses the spectral norms and the normalization of
`ScalarOrbitHull`. The regions are inputs, not reconstructed pilot regions.

## Not proved

* The realization of the reconstructed summands at these finite levels, the compatible
  family lifts, and the pure tensor formula for the reconstructed packet automorphisms.
  In particular, `ind2Restricts` is assumed in the general hull theorem.
  The quadratic example `ind2RestrictionWitness_five`
  satisfies the restriction for identity and global negation, but not after
  adjoining a single-output sign flip. It does not identify the reconstructed action or
  discharge the class field premise of the general result.
* The identification of actual packet containers and pilot regions in these coordinates.
  Hull invariance does not identify or establish stability of an actual container.
-/

namespace IUT.PaperIII.Corollary312

open Set MeasureTheory IUT.PaperII.IsmRigidity IUT.Prerequisites.PadicVolume
open scoped Pointwise

variable (p : ℕ) [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω]
  [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω]
variable {ι : Type*} {S : ι → Type*} (L : ∀ i, S i → IntermediateField ℚ_[p] Ω)
  [∀ i s, FiniteDimensional ℚ_[p] (L i s)]

/-- The tensor product of the finite-level factors, each a product of intermediate fields. -/
abbrev ind2Packet := PiTensorProduct ℚ_[p] (fun i => ∀ s, L i s)

/-- The tensor product of the intermediate fields selected by a tuple of input summands. -/
abbrev ind2Block (b : ∀ i, S i) := PiTensorProduct ℚ_[p] (fun i => L i (b i))

/-- The product of the chosen finite-level restrictions, linear over the fraction field. -/
noncomputable def ind2FactorAction (i : ι) (g : S i → ismScalarFamilyGroup p (Ω := Ω)) :
    (∀ s, L i s) ≃ₗ[ℚ_[p]] (∀ s, L i s) :=
  LinearEquiv.piCongrRight fun s =>
    ((g s).property (L i s)).choose.extendScalarsOfIsLocalization
      (nonZeroDivisors ℤ_[p]) ℚ_[p]

/-- The factor equivalence acts by the existing compatible-family product permutation. -/
theorem ind2FactorAction_apply (i : ι) (g : S i → ismScalarFamilyGroup p (Ω := Ω))
    (x : ∀ s, L i s) :
    ind2FactorAction p L i g x = ismScalarAction p (L i) g x := rfl

/-- The n-ary tensor of the factorwise equivalences. No class field premise is needed. -/
noncomputable def ind2PacketAction (g : ∀ i, S i → ismScalarFamilyGroup p (Ω := Ω)) :
    ind2Packet p L ≃ₗ[ℚ_[p]] ind2Packet p L :=
  PiTensorProduct.congr fun i => ind2FactorAction p L i (g i)

/-- The packet equivalence is the tensor of the compatible-family restrictions on pure tensors. -/
theorem ind2PacketAction_tprod (g : ∀ i, S i → ismScalarFamilyGroup p (Ω := Ω))
    (x : ∀ i s, L i s) :
    ind2PacketAction p L g (PiTensorProduct.tprod ℚ_[p] x) =
      PiTensorProduct.tprod ℚ_[p] (fun i => ismScalarAction p (L i) (g i) (x i)) := by
  rw [ind2PacketAction, PiTensorProduct.congr_tprod]
  rfl

omit [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω] [∀ i s, FiniteDimensional ℚ_[p] (L i s)] in
/-- Evaluate each factor at the input summand specified by the block index. -/
noncomputable def ind2BlockProjection (b : ∀ i, S i) :
    ind2Packet p L →ₐ[ℚ_[p]] ind2Block p L b :=
  PiTensorProduct.liftAlgHom
    ((PiTensorProduct.tprod ℚ_[p]).compLinearMap fun i => LinearMap.proj (b i))
    rfl (fun x y => (PiTensorProduct.tprod_mul_tprod (R := ℚ_[p])
      (fun i => x i (b i)) (fun i => y i (b i))).symm)

omit [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω] [∀ i s, FiniteDimensional ℚ_[p] (L i s)] in
/-- Projection of a pure tensor takes each entry from the specified summand. -/
theorem ind2BlockProjection_tprod (b : ∀ i, S i) (x : ∀ i s, L i s) :
    ind2BlockProjection p L b (PiTensorProduct.tprod ℚ_[p] x) =
      PiTensorProduct.tprod ℚ_[p] (fun i => x i (b i)) :=
  PiTensorProduct.lift.tprod _

/-- One product of input units acts on each whole tensor block. -/
theorem ind2PacketAction_block [Fintype ι] (hCFT : ismRigidClassFieldClaim p Ω)
    (g : ∀ i, S i → ismScalarFamilyGroup p (Ω := Ω)) :
    ∃ u : ∀ i, S i → ℤ_[p]ˣ, ∀ (b : ∀ i, S i) (x : ind2Packet p L),
      ind2BlockProjection p L b (ind2PacketAction p L g x) =
        (((↑(∏ i, u i (b i)) : ℤ_[p]) : ℚ_[p])) • ind2BlockProjection p L b x := by
  choose u hu using fun i => ismScalar_action_units p (L i) hCFT (g i)
  refine ⟨u, fun b x => ?_⟩
  let q := (ind2BlockProjection p L b).toLinearMap
  let c : ℚ_[p] := (↑(∏ i, u i (b i)) : ℤ_[p])
  suffices h : q.comp (ind2PacketAction p L g).toLinearMap = c • q by
    exact LinearMap.congr_fun h x
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro y
  change q (ind2PacketAction p L g (PiTensorProduct.tprod ℚ_[p] y)) =
    c • q (PiTensorProduct.tprod ℚ_[p] y)
  rw [ind2PacketAction_tprod]
  simp only [q, AlgHom.toLinearMap_apply, ind2BlockProjection_tprod, hu]
  have hsm (i : ι) : (u i (b i) : ℤ_[p]) • y i (b i) =
      algebraMap ℤ_[p] ℚ_[p] (u i (b i) : ℤ_[p]) • y i (b i) :=
    (IsScalarTower.algebraMap_smul ℚ_[p] _ _).symm
  simp only [hsm]
  rw [MultilinearMap.map_smul_univ]
  simp only [RingHom.id_apply]
  rw [← map_prod (algebraMap ℤ_[p] ℚ_[p])]
  exact congrArg (fun d : ℤ_[p] => (algebraMap ℤ_[p] ℚ_[p] d) •
    PiTensorProduct.tprod ℚ_[p] (fun i => y i (b i)))
    (map_prod (Units.coeHom ℤ_[p]) (fun i => u i (b i)) Finset.univ).symm

/-- Assumed restriction condition for a supplied set of packet automorphisms: every map on
pure tensors is the tensor of compatible-family restrictions on the input summands.
Instantiating the supplied set with the action reconstructed in IUT III, Theorem 3.11 (i),
via Proposition 1.2 (vi), is not done. -/
def ind2Restricts (A : Set (ind2Packet p L ≃ₗ[ℚ_[p]] ind2Packet p L)) : Prop :=
  ∀ a ∈ A, ∃ g : ∀ i, S i → ismScalarFamilyGroup p (Ω := Ω),
    ∀ x : ∀ i s, L i s, a (PiTensorProduct.tprod ℚ_[p] x) =
      ind2PacketAction p L g (PiTensorProduct.tprod ℚ_[p] x)

/-- The pure tensor restriction condition determines the automorphism on the packet. -/
private theorem ind2Restricts_equiv {A : Set (ind2Packet p L ≃ₗ[ℚ_[p]] ind2Packet p L)}
    (hA : ind2Restricts p L A) {a : ind2Packet p L ≃ₗ[ℚ_[p]] ind2Packet p L}
    (ha : a ∈ A) : ∃ g, a = ind2PacketAction p L g := by
  obtain ⟨g, hg⟩ := hA a ha
  refine ⟨g, LinearEquiv.toLinearMap_injective (PiTensorProduct.ext ?_)⟩
  exact MultilinearMap.ext hg

section Split

variable [Fintype ι] {J : Type*} [Fintype J] {K : J → Type*}
  [∀ j, NormedField (K j)] [∀ j, NormedAlgebra ℚ_[p] (K j)]
  (b : J → ∀ i, S i)
  (e : ind2Packet p L ≃ₐ[ℚ_[p]] (∀ j, K j))
  (q : ∀ j, ind2Block p L (b j) →ₐ[ℚ_[p]] K j)

omit [Fintype J] in
/-- After a block-respecting splitting, the action is a scalar from `ScalarOrbitHull`,
with the same product of input units on all output coordinates of each block. -/
theorem ind2PacketAction_split
    (he : ∀ x j, e x j = q j (ind2BlockProjection p L (b j) x))
    (hCFT : ismRigidClassFieldClaim p Ω)
    (g : ∀ i, S i → ismScalarFamilyGroup p (Ω := Ω)) :
    ∃ u : ∀ i, S i → ℤ_[p]ˣ, ∀ x,
      e (ind2PacketAction p L g x) =
        scalHullScalar p (L := K) (fun j => ∏ i, u i (b j i)) • e x := by
  obtain ⟨u, hu⟩ := ind2PacketAction_block p L hCFT g
  refine ⟨u, fun x => funext fun j => ?_⟩
  rw [he, hu, map_smul, scalHull_smul_apply, scalHullScalar_apply, Algebra.smul_def, he]

/-- Hull and normalized log-volume are unchanged by a supplied identity-containing set
of automorphisms satisfying the pure tensor restriction condition. The field splitting
must respect the block projections. The class field premise is assumed. -/
theorem ind2Restricts_orbitHull [∀ j, ProperSpace (K j)] [∀ j, MeasurableSpace (K j)]
    (he : ∀ x j, e x j = q j (ind2BlockProjection p L (b j) x))
    (A : Set (ind2Packet p L ≃ₗ[ℚ_[p]] ind2Packet p L))
    (h1 : LinearEquiv.refl ℚ_[p] (ind2Packet p L) ∈ A)
    (hA : ind2Restricts p L A) (hCFT : ismRigidClassFieldClaim p Ω)
    (μ : ∀ j, Measure (K j)) (U : Set (ind2Packet p L)) :
    let H := pktHull (e '' (⋃ a : A, (a.val : ind2Packet p L → ind2Packet p L) '' U))
    H = pktHull (e '' U) ∧
      padicMuLog p (Measure.pi μ) pktHullIntegers H =
        padicMuLog p (Measure.pi μ) pktHullIntegers (pktHull (e '' U)) := by
  have ha (a : A) : ∃ c : J → ℤ_[p]ˣ, ∀ x,
      e (a.val x) = scalHullScalar p (L := K) c • e x := by
    obtain ⟨g, hg⟩ := ind2Restricts_equiv p L hA a.property
    obtain ⟨u, hu⟩ := ind2PacketAction_split p L b e q he hCFT g
    exact ⟨fun j => ∏ i, u i (b j i), fun x => by rw [hg, hu]⟩
  choose c hc using ha
  let a₁ : A := ⟨LinearEquiv.refl ℚ_[p] (ind2Packet p L), h1⟩
  have hc₁ : scalHullScalar p (L := K) (c a₁) = 1 := by
    have h := (hc a₁ 1).symm
    change scalHullScalar p (L := K) (c a₁) • e 1 = e 1 at h
    ext j
    simpa [scalHull_smul_apply] using congrFun h j
  have himage :
      (e '' (⋃ a : A, (a.val : ind2Packet p L → ind2Packet p L) '' U)) =
        ⋃ a : A, scalHullScalar p (L := K) (c a) • (e '' U) := by
    rw [Set.image_iUnion]
    apply Set.iUnion_congr
    intro a
    rw [← Set.image_smul, Set.image_image, Set.image_image]
    exact congrArg (fun f => f '' U) (funext (hc a))
  dsimp only
  rw [himage, scalHull_iUnion (fun a => scalHullScalar p (L := K) (c a))
    (fun a => scalHullScalar_mem p _) ⟨a₁, hc₁⟩]
  exact ⟨rfl, rfl⟩

end Split

section Sharpness

/-- Negation is a compatible family: each lattice is closed under negation by inversion
of units and the unit logarithm homomorphism. -/
private noncomputable def ind2NegFamily : ismScalarFamilyGroup p (Ω := Ω) := by
  refine ⟨(LinearEquiv.neg ℚ_[p] : Ω ≃ₗ[ℚ_[p]] Ω).toEquiv, fun F _ => ?_⟩
  refine ⟨LinearEquiv.neg ℤ_[p], ⟨fun g x => by simp, fun E => ?_⟩, fun x => rfl⟩
  let := spectralNorm.normedField ℚ_[p] F
  let := spectralNorm.normedAlgebra ℚ_[p] F
  let v : (integralClosure ℤ_[p] F)ˣ →* F :=
    (integralClosure ℤ_[p] F).val.toMonoidHom.comp (Units.coeHom _)
  let log := IUT.PaperIV.LocalFields.unitVolLogHom p v (fun w =>
    (IUT.PaperIV.LocalFields.padicBridge_isUnit_iff p F _).mp w.isUnit)
  have hneg (x : F) (hx : x ∈ IUT.PaperII.IsmFiniteLevel.ismLogLattice p ℚ_[p] F E) :
      -x ∈ IUT.PaperII.IsmFiniteLevel.ismLogLattice p ℚ_[p] F E := by
    rcases hx with ⟨y, ⟨hy, w, hw⟩, rfl⟩
    change v w = y at hw
    subst y
    have hv : v w⁻¹ = (v w)⁻¹ := map_inv v w
    refine ⟨v w⁻¹, ⟨by rw [hv]; exact E.inv_mem hy, w⁻¹, rfl⟩, ?_⟩
    exact congrArg Multiplicative.toAdd (map_inv log w)
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hneg x hx
  · intro x hx
    exact ⟨-x, hneg x hx, by simp⟩

/-- On the tensor of ones, restriction to the bottom intermediate field already forces
one base-field scalar on each block. No class field premise is used. -/
theorem ind2PacketAction_block_one [Fintype ι]
    (g : ∀ i, S i → ismScalarFamilyGroup p (Ω := Ω)) (b : ∀ i, S i) :
    ∃ r : ℚ_[p], ind2BlockProjection p L b (ind2PacketAction p L g 1) =
      r • (1 : ind2Block p L b) := by
  let F : IntermediateField ℚ_[p] Ω := ⊥
  let _ : FiniteDimensional ℚ_[p] F :=
    Module.finite_of_finrank_pos (by simp [F, IntermediateField.finrank_bot])
  have h (i : ι) : ∃ r : ℚ_[p],
      (ismScalarAction p (L i) (g i) 1) (b i) = algebraMap ℚ_[p] (L i (b i)) r := by
    let f := g i (b i)
    obtain ⟨φ, -, hφ⟩ := f.property F
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp (φ (1 : F)).property
    refine ⟨r, Subtype.ext ?_⟩
    change ((((f.property (L i (b i))).choose 1) : L i (b i)) : Ω) =
      algebraMap ℚ_[p] Ω r
    rw [(f.property (L i (b i))).choose_spec.2]
    exact (hφ 1).symm.trans hr.symm
  choose r hr using h
  refine ⟨∏ i, r i, ?_⟩
  rw [PiTensorProduct.one_def, ind2PacketAction_tprod]
  simp only [ind2BlockProjection_tprod, Pi.one_apply, hr]
  simp only [Algebra.algebraMap_eq_smul_one]
  rw [MultilinearMap.map_smul_univ]
  rfl

/-- Flip the sign of exactly one split field coordinate and conjugate back to the packet. -/
noncomputable def ind2SplitSign {J : Type*} {K : J → Type*}
    [∀ j, Field (K j)] [∀ j, Algebra ℚ_[p] (K j)]
    (e : ind2Packet p L ≃ₐ[ℚ_[p]] (∀ j, K j)) (j₀ : J) :
    ind2Packet p L ≃ₗ[ℚ_[p]] ind2Packet p L := by
  classical
  exact e.toLinearEquiv.trans ((LinearEquiv.piCongrRight fun j =>
    if j = j₀ then LinearEquiv.neg ℚ_[p] else LinearEquiv.refl ℚ_[p] (K j)).trans
    e.toLinearEquiv.symm)

omit [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω] [∀ i s, FiniteDimensional ℚ_[p] (L i s)] in
/-- In the split coordinates the sign flip is multiplication by the units `-1` and `1`. -/
theorem ind2SplitSign_apply {J : Type*} {K : J → Type*}
    [∀ j, Field (K j)] [∀ j, Algebra ℚ_[p] (K j)]
    (e : ind2Packet p L ≃ₐ[ℚ_[p]] (∀ j, K j)) (j₀ : J)
    (x : ind2Packet p L) (j : J) [DecidableEq J] :
    e (ind2SplitSign p L e j₀ x) j =
      if j = j₀ then -e x j else e x j := by
  classical
  by_cases h : j = j₀ <;> simp [ind2SplitSign, h]

/-- Opposite signs on two components of one block cannot come from any factorwise action.
This test does not require the class field premise. -/
theorem ind2SplitSign_not_factorwise [Fintype ι] {J : Type*} {K : J → Type*}
    [∀ j, Field (K j)] [∀ j, Algebra ℚ_[p] (K j)]
    (b : J → ∀ i, S i) (e : ind2Packet p L ≃ₐ[ℚ_[p]] (∀ j, K j))
    (q : ∀ j, ind2Block p L (b j) →ₐ[ℚ_[p]] K j)
    (he : ∀ x j, e x j = q j (ind2BlockProjection p L (b j) x))
    {j₀ j₁ : J} (hne : j₁ ≠ j₀) (hb : b j₁ = b j₀)
    (g : ∀ i, S i → ismScalarFamilyGroup p (Ω := Ω)) :
    ind2SplitSign p L e j₀ ≠ ind2PacketAction p L g := by
  classical
  let x := ind2PacketAction p L g 1
  obtain ⟨r, hr⟩ := ind2PacketAction_block_one p L g (b j₀)
  have hval (j : J) (hj : b j = b j₀) : e x j = algebraMap ℚ_[p] (K j) r := by
    rw [he]
    have hproj : ind2BlockProjection p L (b j) x = r • (1 : ind2Block p L (b j)) := by
      rw [hj]
      exact hr
    rw [hproj]
    change (q j).toLinearMap (r • (1 : ind2Block p L (b j))) = _
    rw [(q j).toLinearMap.map_smul]
    change r • q j (1 : ind2Block p L (b j)) = _
    exact (congrArg (fun w : K j => r • w) (q j).map_one).trans
      (Algebra.algebraMap_eq_smul_one r).symm
  intro hg
  have h₀ := ind2SplitSign_apply p L e j₀ 1 j₀
  have h₁ := ind2SplitSign_apply p L e j₀ 1 j₁
  rw [hg] at h₀ h₁
  change e x j₀ = _ at h₀
  change e x j₁ = _ at h₁
  rw [hval j₀ rfl] at h₀
  rw [hval j₁ hb] at h₁
  simp only [ite_true, map_one, Pi.one_apply] at h₀
  simp only [ite_eq_right hne, map_one, Pi.one_apply] at h₁
  have hr₀ : r = -1 := (algebraMap ℚ_[p] (K j₀)).injective (by simpa using h₀)
  have hr₁ : r = 1 := (algebraMap ℚ_[p] (K j₁)).injective (by simpa using h₁)
  exact (by norm_num : (-1 : ℚ_[p]) ≠ 1) (hr₀.symm.trans hr₁)

omit [∀ i s, FiniteDimensional ℚ_[p] (L i s)] in
/-- If the split fields are realized as finite levels, the sign flip is an element of
the independent coordinate action of `IsmScalarOrbit`. No class field premise is used. -/
theorem ind2SplitSign_mem_ismScalarAction {J : Type*}
    (K : J → IntermediateField ℚ_[p] Ω) [∀ j, FiniteDimensional ℚ_[p] (K j)]
    (e : ind2Packet p L ≃ₐ[ℚ_[p]] (∀ j, K j)) (j₀ : J) :
    ∃ g : J → ismScalarFamilyGroup p (Ω := Ω), ∀ x,
      e (ind2SplitSign p L e j₀ x) = ismScalarAction p K g (e x) := by
  classical
  let g (j : J) : ismScalarFamilyGroup p (Ω := Ω) :=
    if j = j₀ then ind2NegFamily p else 1
  refine ⟨g, fun x => funext fun j => ?_⟩
  rw [ind2SplitSign_apply]
  apply Subtype.ext
  change _ = (((((g j).property (K j)).choose (e x j)) : K j) : Ω)
  rw [((g j).property (K j)).choose_spec.2]
  by_cases h : j = j₀ <;> simp [g, h, ind2NegFamily]

end Sharpness

section Quadratic

/-- A quadratic self-tensor splits by multiplication and multiplication twisted in the
second slot. The two coordinates are independent because the twist moves `s`. -/
private theorem ind2QuadraticSplit {F : Type} [Field F] [Algebra ℚ_[p] F]
    [FiniteDimensional ℚ_[p] F] (hd : Module.finrank ℚ_[p] F = 2)
    (σ : F ≃ₐ[ℚ_[p]] F) (s : F) (hs : σ s ≠ s) :
    Nonempty (PiTensorProduct ℚ_[p] (fun _ : Fin 2 => F) ≃ₐ[ℚ_[p]] (Fin 2 → F)) := by
  let h (j : Fin 2) : F ≃ₐ[ℚ_[p]] F := if j = 0 then AlgEquiv.refl else σ
  let m (j : Fin 2) := (MultilinearMap.mkPiAlgebra ℚ_[p] (Fin 2) F).compLinearMap
    (fun i => if i = 0 then LinearMap.id else (h j).toLinearEquiv.toLinearMap)
  have hm (j : Fin 2) (x : Fin 2 → F) : m j x = x 0 * h j (x 1) := by
    simp [m, Fin.prod_univ_two, show (1 : Fin 2) ≠ 0 by decide]
  let f : PiTensorProduct ℚ_[p] (fun _ : Fin 2 => F) →ₐ[ℚ_[p]] (Fin 2 → F) :=
    AlgHom.pi fun j => PiTensorProduct.liftAlgHom (m j) (by simp [hm]) (by
      intro x y
      simp [hm, Pi.mul_apply, mul_mul_mul_comm])
  have hf (x : Fin 2 → F) (j : Fin 2) :
      f (PiTensorProduct.tprod ℚ_[p] x) j = x 0 * h j (x 1) :=
    (PiTensorProduct.lift.tprod (φ := m j) x).trans (hm j x)
  have hsurj : Function.Surjective f := by
    intro y
    let d := (y 1 - y 0) / (σ s - s)
    let c := y 0 - d * s
    refine ⟨PiTensorProduct.tprod ℚ_[p] ![c, 1] + PiTensorProduct.tprod ℚ_[p] ![d, s], ?_⟩
    funext j
    fin_cases j
    · simp [hf, h, c]
    · simp [hf, h, c, show (1 : Fin 2) ≠ 0 by decide]
      calc
        y 0 - d * s + d * σ s = y 0 + d * (σ s - s) := by ring
        _ = y 1 := by rw [show d * (σ s - s) = y 1 - y 0 from
          div_mul_cancel₀ _ (sub_ne_zero.mpr hs)]; ring
  have hdim : Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] (fun _ : Fin 2 => F)) =
      Module.finrank ℚ_[p] (Fin 2 → F) := by
    rw [IUT.PaperIV.LocalFields.packet_finrank p (fun _ : Fin 2 => F),
      Module.finrank_pi_fintype, Fin.prod_univ_two, Fin.sum_univ_two, hd]
    rfl
  exact ⟨AlgEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := f.toLinearMap)).mpr hsurj, hsurj⟩⟩

/-- A concrete one-block sharpness test at `p = 5`. Both input levels are
`ℚ₅(√2)` (the top intermediate field of that ambient field), with one summand per label.
The sign flip is an independent split-coordinate action, but is not factorwise. -/
theorem ind2Sharpness_five :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ_[5] E) (_ : Algebra ℤ_[5] E)
      (_ : IsScalarTower ℤ_[5] ℚ_[5] E) (F : IntermediateField ℚ_[5] E)
      (_ : FiniteDimensional ℚ_[5] F),
      let L : Fin 2 → Unit → IntermediateField ℚ_[5] E := fun _ _ => F
      Module.finrank ℚ_[5] F = 2 ∧
      ∃ e : ind2Packet 5 L ≃ₐ[ℚ_[5]] (Fin 2 → F),
        (∀ g, ind2SplitSign 5 L e 0 ≠ ind2PacketAction 5 L g) ∧
        ∃ g : Fin 2 → ismScalarFamilyGroup 5 (Ω := E), ∀ x,
          e (ind2SplitSign 5 L e 0 x) = ismScalarAction 5 (fun _ => F) g (e x) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (∀ r : ℚ_[5], r ^ 2 ≠ 2 + 0 * r) :=
    ⟨fun r => by simpa using ismRigid_two_not_square rfl r⟩
  let E := QuadraticAlgebra ℚ_[5] 2 0
  let F : IntermediateField ℚ_[5] E := ⊤
  have hd : Module.finrank ℚ_[5] F = 2 := by
    rw [IntermediateField.finrank_top']
    exact QuadraticAlgebra.finrank_eq_two (2 : ℚ_[5]) 0
  let t : F ≃ₐ[ℚ_[5]] E := IntermediateField.topEquiv
  let σ : F ≃ₐ[ℚ_[5]] F := t.trans (QuadraticAlgebra.starAlgEquiv.trans t.symm)
  let s := t.symm (QuadraticAlgebra.omega : E)
  have hs : σ s ≠ s := by
    intro h
    have h' : QuadraticAlgebra.starAlgEquiv (QuadraticAlgebra.omega : E) =
        QuadraticAlgebra.omega := by
      simpa only [σ, s, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply] using congrArg t h
    have him := congrArg (fun z : E => z.im) h'
    change (star (QuadraticAlgebra.omega : E)).im = (QuadraticAlgebra.omega : E).im at him
    exact (by norm_num : (-1 : ℚ_[5]) ≠ 1)
      (by simpa only [QuadraticAlgebra.im_star, QuadraticAlgebra.im_omega] using him)
  obtain ⟨f⟩ := ind2QuadraticSplit 5 hd σ s hs
  let L : Fin 2 → Unit → IntermediateField ℚ_[5] E := fun _ _ => F
  let b : Fin 2 → Unit := fun _ => ()
  let d : ind2Packet 5 L ≃ₗ[ℚ_[5]] ind2Block 5 L b :=
    PiTensorProduct.congr (fun _ => LinearEquiv.piUnique ℚ_[5] (fun _ : Unit => F))
  have hproj : (ind2BlockProjection 5 L b).toLinearMap = d.toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change ind2BlockProjection 5 L b (PiTensorProduct.tprod ℚ_[5] x) =
      d (PiTensorProduct.tprod ℚ_[5] x)
    rw [ind2BlockProjection_tprod, PiTensorProduct.congr_tprod]
    rfl
  let dA := AlgEquiv.ofBijective (ind2BlockProjection 5 L b)
    (show Function.Bijective ((ind2BlockProjection 5 L b).toLinearMap) by
      rw [hproj]; exact d.bijective)
  let e := dA.trans f
  let q (j : Fin 2) := (Pi.evalAlgHom ℚ_[5] (fun _ : Fin 2 => F) j).comp f.toAlgHom
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, F, inferInstance, hd, e,
    fun g => ind2SplitSign_not_factorwise 5 L (fun _ => b) e q (fun _ _ => rfl)
      (by decide : (1 : Fin 2) ≠ 0) rfl g,
    ind2SplitSign_mem_ismScalarAction 5 L (fun _ => F) e 0⟩

end Quadratic

end IUT.PaperIII.Corollary312
