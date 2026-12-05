import IUT.PaperIII.Corollary312.UpperSemiCompatibility
import IUT.PaperIII.Corollary312.PacketHull
import IUT.PaperIV.LocalFields.LogLatticeIdentification
import IUT.PaperII.IsmNormTrace

/-!
# Equivariance and stability for explicit packet symmetries

Source: Mochizuki, *Inter-universal Teichmüller Theory III*, Theorem 3.11 (i), page 154
(the description of the first indeterminacy), and Proposition 3.2, pages 97 to 99
(local mono-analytic tensor packets and integral structures).
Pages read and checked against rendered images: 97, 98, 99 and 154.

This file tests permutations and factor algebra isomorphisms of finite local tensor
products. The lattice is the tensor of logarithms of local units used in TensorLogShellMany.
Hull transport uses the split model of PacketHull. The swap example uses field components
of a split product, not indices of a tensor product. It separates equivariance of the
hull map from stability of an individual region.

## Not proved

No procession of prime-strips or induced packet action is constructed here. Identifying
those actions with the explicit packet maps, and identifying their container with the
invariant integral tensor in this file, are not checked in Lean. No claim about the
paper's indeterminacies follows from the two-coordinate calculation.
-/

namespace IUT.PaperIII.Corollary312

open IUT.PaperIV.LocalFields IUT.PaperII.IsmNormTrace IUT.Prerequisites.PadicVolume
open MeasureTheory Set
open scoped Pointwise

section Tensor

variable (p : ℕ) [Fact p.Prime] {ι κ : Type} (K : ι → Type) (J : κ → Type)
  [∀ i, Field (K i)] [∀ i, Algebra ℚ_[p] (K i)]
  [∀ j, Field (J j)] [∀ j, Algebra ℚ_[p] (J j)]
  (π : ι ≃ κ) (e : ∀ j, K (π.symm j) ≃ₐ[ℚ_[p]] J j)

/-- Reindex the tensor factors and apply the supplied field isomorphisms. -/
noncomputable def ind1PacketEquiv :
    PiTensorProduct ℚ_[p] K ≃ₐ[ℚ_[p]] PiTensorProduct ℚ_[p] J := by
  let f := (PiTensorProduct.reindex ℚ_[p] K π).trans
    (PiTensorProduct.congr fun j => (e j).toLinearEquiv)
  have ht (x : ∀ i, K i) :
      f (PiTensorProduct.tprod ℚ_[p] x) =
        PiTensorProduct.tprod ℚ_[p] (fun j => e j (x (π.symm j))) := by
    simp [f, PiTensorProduct.reindex_tprod, PiTensorProduct.congr_tprod]
  refine AlgEquiv.ofLinearEquiv f ?_ ?_
  · rw [PiTensorProduct.one_def, ht, PiTensorProduct.one_def]
    congr 1
    funext j
    exact map_one (e j)
  · change ∀ x y, f.toLinearMap (x * y) = f.toLinearMap x * f.toLinearMap y
    rw [LinearMap.map_mul_iff]
    ext x y
    change f (PiTensorProduct.tprod ℚ_[p] x * PiTensorProduct.tprod ℚ_[p] y) =
      f (PiTensorProduct.tprod ℚ_[p] x) * f (PiTensorProduct.tprod ℚ_[p] y)
    simp only [PiTensorProduct.tprod_mul_tprod, ht, Pi.mul_apply, map_mul]
    rfl

/-- The packet equivalence acts on pure tensors by reindexing and mapping the factors. -/
theorem ind1PacketEquiv_tprod (x : ∀ i, K i) :
    ind1PacketEquiv p K J π e (PiTensorProduct.tprod ℚ_[p] x) =
      PiTensorProduct.tprod ℚ_[p] (fun j => e j (x (π.symm j))) := by
  simp [ind1PacketEquiv, PiTensorProduct.reindex_tprod, PiTensorProduct.congr_tprod]

variable [∀ i, FiniteDimensional ℚ_[p] (K i)] [∀ j, FiniteDimensional ℚ_[p] (J j)]
  [∀ i, Algebra ℤ_[p] (K i)] [∀ i, IsScalarTower ℤ_[p] ℚ_[p] (K i)]
  [∀ j, Algebra ℤ_[p] (J j)] [∀ j, IsScalarTower ℤ_[p] ℚ_[p] (J j)]

/-- An algebra isomorphism takes the images of local unit logarithms onto one another. -/
private theorem ind1_logUnits_image {F E : Type} [Field F] [Field E]
    [Algebra ℚ_[p] F] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] F]
    [FiniteDimensional ℚ_[p] E] [Algebra ℤ_[p] F] [Algebra ℤ_[p] E]
    [IsScalarTower ℤ_[p] ℚ_[p] F] [IsScalarTower ℤ_[p] ℚ_[p] E]
    (g : F ≃ₐ[ℚ_[p]] E) :
    g '' tensorLogUnits p F = tensorLogUnits p E := by
  have hn (u : F) : spectralNorm ℚ_[p] E (g u) = spectralNorm ℚ_[p] F u := by
    change spectralValue (minpoly ℚ_[p] (g.toAlgHom u)) = _
    rw [minpoly.algHom_eq g.toAlgHom g.injective]
    rfl
  unfold tensorLogUnits
  rw [padicBridge_range_units_eq_unitSphere, padicBridge_range_units_eq_unitSphere]
  change g '' (ismTraceLog p F '' {u | spectralNorm ℚ_[p] F u = 1}) =
    ismTraceLog p E '' {u | spectralNorm ℚ_[p] E u = 1}
  rw [Set.image_image]
  apply Set.Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨g u, (hn u).trans hu, ismTrace_log_map p g.toAlgHom u hu⟩
  · rintro _ ⟨v, hv, rfl⟩
    have h : spectralNorm ℚ_[p] F (g.symm v) = 1 := by
      rw [← hn, g.apply_symm_apply]
      exact hv
    refine ⟨g.symm v, h, ?_⟩
    simpa only [AlgEquiv.coe_toAlgHom, g.apply_symm_apply] using
      (ismTrace_log_map p g.toAlgHom (g.symm v) h).symm

/-- The tensor map carries the integral log lattice onto the target integral log lattice. -/
theorem ind1PacketEquiv_lattice :
    ind1PacketEquiv p K J π e '' tlsmLattice p K = tlsmLattice p J := by
  rw [← logLattice_range p K, ← logLattice_range p J]
  let g := (ind1PacketEquiv p K J π e).toLinearEquiv.restrictScalars ℤ_[p]
  let f (j : κ) := ((e j).toLinearEquiv.restrictScalars ℤ_[p]).ofSubmodules
    (tensorAddLogSubmodule p (K (π.symm j))) (tensorAddLogSubmodule p (J j))
    (SetLike.coe_injective (ind1_logUnits_image p (e j)))
  let ψ : logLatticeTensor p K ≃ₗ[ℤ_[p]] logLatticeTensor p J :=
    (PiTensorProduct.reindex ℤ_[p] (fun i => tensorAddLogSubmodule p (K i)) π).trans
      (PiTensorProduct.congr f)
  have h : g.toLinearMap.comp (logLatticePacketMap p K) =
      (logLatticePacketMap p J).comp ψ.toLinearMap := by
    ext x
    change ind1PacketEquiv p K J π e (logLatticePacketMap p K (PiTensorProduct.tprod ℤ_[p] x)) =
      logLatticePacketMap p J (ψ (PiTensorProduct.tprod ℤ_[p] x))
    rw [logLatticeTensorMap_tprod, ind1PacketEquiv_tprod]
    simp only [ψ, LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod,
      PiTensorProduct.congr_tprod, logLatticeTensorMap_tprod]
    rfl
  have hh : (ind1PacketEquiv p K J π e : _ → _) ∘ logLatticePacketMap p K =
      logLatticePacketMap p J ∘ ψ :=
    funext fun x => LinearMap.congr_fun h x
  rw [← Set.range_comp, hh, ψ.surjective.range_comp]

/-- The first container-stability conjunct for a subgroup acting by the indicated tensor
symmetries, when its container is the integral tensor of local logarithms. -/
theorem ind1Packet_containerStable {α : Type*}
    (O : IndeterminacyOrbit (PiTensorProduct ℚ_[p] K) (Equiv.Perm (PiTensorProduct ℚ_[p] K)))
    (F : VerticalRegionFamily (PiTensorProduct ℚ_[p] K) α)
    (hF : F.shellContainer = tlsmLattice p K)
    (hO : ∀ a ∈ O.ind1, ∃ (σ : Equiv.Perm ι) (d : ∀ i, K (σ.symm i) ≃ₐ[ℚ_[p]] K i),
      (a : _ → _) = ind1PacketEquiv p K K σ d) :
    ∀ a ∈ O.ind1, a • F.shellContainer = F.shellContainer := by
  intro a ha
  obtain ⟨σ, d, hd⟩ := hO a ha
  change a '' F.shellContainer = F.shellContainer
  rw [hF, hd]
  exact ind1PacketEquiv_lattice p K K σ d

end Tensor

section Hull

variable (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ]
  (L : ι → Type) (M : κ → Type)
  [∀ i, Field (L i)] [∀ i, Algebra ℚ_[p] (L i)] [∀ i, FiniteDimensional ℚ_[p] (L i)]
  [∀ i, Algebra ℤ_[p] (L i)] [∀ i, IsScalarTower ℤ_[p] ℚ_[p] (L i)]
  [∀ j, Field (M j)] [∀ j, Algebra ℚ_[p] (M j)] [∀ j, FiniteDimensional ℚ_[p] (M j)]
  [∀ j, Algebra ℤ_[p] (M j)] [∀ j, IsScalarTower ℤ_[p] ℚ_[p] (M j)]

/-- Integrality in a finite product is equivalent to integrality in every coordinate. -/
private theorem ind1_isIntegral_pi {R : Type*} [CommRing R] {α : Type*} [Fintype α]
    {A : α → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] (x : ∀ i, A i) :
    IsIntegral R x ↔ ∀ i, IsIntegral R (x i) := by
  classical
  refine ⟨fun h i => h.map (Pi.evalAlgHom R A i), fun h => ?_⟩
  choose f hm hz using h
  refine ⟨∏ i, f i, Polynomial.monic_prod_of_monic _ _ (fun i _ => hm i), ?_⟩
  ext i
  change Pi.evalAlgHom R A i (Polynomial.aeval x (∏ j, f j)) = 0
  rw [← Polynomial.aeval_algHom_apply, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hz i)

/-- On finite products of local fields, the hull commutes with every algebra isomorphism.
Integral points and their unit multiples are intrinsic, even when the splittings differ. -/
theorem ind1Split_hull_equiv (g : (∀ i, L i) ≃ₐ[ℚ_[p]] (∀ j, M j))
    (U : Set (∀ i, L i)) :
    letI : ∀ i, NormedField (L i) := fun i => spectralNorm.normedField ℚ_[p] (L i)
    letI : ∀ j, NormedField (M j) := fun j => spectralNorm.normedField ℚ_[p] (M j)
    g '' pktHull U = pktHull (g '' U) := by
  let _ : ∀ i, NormedField (L i) := fun i => spectralNorm.normedField ℚ_[p] (L i)
  let _ : ∀ j, NormedField (M j) := fun j => spectralNorm.normedField ℚ_[p] (M j)
  have _ : ∀ i, ProperSpace (L i) :=
    fun i => letI := spectralNorm.normedAlgebra ℚ_[p] (L i); FiniteDimensional.proper ℚ_[p] (L i)
  have _ : ∀ j, ProperSpace (M j) :=
    fun j => letI := spectralNorm.normedAlgebra ℚ_[p] (M j); FiniteDimensional.proper ℚ_[p] (M j)
  change g '' pktHull U = pktHull (g '' U)
  let gZ := g.restrictScalars ℤ_[p]
  have hInt (x : ∀ i, L i) : g x ∈ pktHullIntegers ↔ x ∈ pktHullIntegers := by
    rw [pktHullIntegers_eq_pi_integralClosure p M, pktHullIntegers_eq_pi_integralClosure p L]
    simp only [Set.mem_univ_pi]
    change (∀ i, IsIntegral ℤ_[p] (g x i)) ↔ ∀ i, IsIntegral ℤ_[p] (x i)
    rw [← ind1_isIntegral_pi, ← ind1_isIntegral_pi]
    exact isIntegral_algEquiv gZ
  have hmem (x : ∀ i, L i) (V : Set (∀ i, L i)) : g x ∈ g '' V ↔ x ∈ V := by
    rw [Set.mem_image_iff_of_inverse g.symm_apply_apply g.apply_symm_apply, g.symm_apply_apply]
  have hO : g '' pktHullIntegers = pktHullIntegers := by
    ext y
    obtain ⟨x, rfl⟩ := g.surjective y
    exact (hmem x _).trans (hInt x).symm
  let u := Units.mapEquiv g.toMulEquiv
  let v : (∀ i, (L i)ˣ) ≃ (∀ j, (M j)ˣ) :=
    (MulEquiv.piUnits.symm.trans (u.trans MulEquiv.piUnits)).toEquiv
  have hP (c : ∀ i, (L i)ˣ) : g '' pktHullPrincipal c = pktHullPrincipal (v c) := by
    rw [pktHullPrincipal, pktHullPrincipal, ← hO]
    simp only [← Set.image_smul, Set.image_image, smul_eq_mul]
    exact Set.image_congr fun x _ => by
      rw [map_mul]
      rfl
  have hall {α : Type} [Fintype α] {N : α → Type}
      [∀ i, NormedField (N i)] [∀ i, ProperSpace (N i)] (V : Set (∀ i, N i)) :
      pktHull V = ⋂₀ {H | H ∈ pktHullForms ∧ V ⊆ H} := by
    by_cases hV : IsCompact (closure V)
    · exact pktHull_of_relCompact hV
    · rw [pktHull_of_not_relCompact hV]
      symm
      apply Set.eq_univ_of_forall
      rintro x H ⟨⟨c, rfl⟩, hsub⟩
      exact False.elim (hV ((pktHull_isCompact_principal c).of_isClosed_subset
        isClosed_closure (closure_minimal hsub (pktHull_isCompact_principal c).isClosed)))
  rw [hall U, hall (g '' U)]
  ext y
  obtain ⟨x, rfl⟩ := g.surjective y
  rw [hmem]
  simp only [Set.mem_sInter, Set.mem_ofPred_eq, and_imp]
  constructor
  · rintro hx _ ⟨c, rfl⟩ hc
    obtain ⟨b, rfl⟩ := v.surjective c
    rw [← hP b] at hc ⊢
    exact ⟨x, hx _ ⟨b, rfl⟩ (Set.image_subset_image_iff g.injective |>.mp hc), rfl⟩
  · rintro hx _ ⟨b, rfl⟩ hb
    have hsub : g '' U ⊆ pktHullPrincipal (v b) := by
      rw [← hP b]
      exact Set.image_mono hb
    exact (hmem x _).mp (hP b ▸ hx _ ⟨v b, rfl⟩ hsub)

end Hull

section PacketHull

variable (p : ℕ) [Fact p.Prime] {ι κ : Type} (K : ι → Type) (J : κ → Type)
  [∀ i, Field (K i)] [∀ i, Algebra ℚ_[p] (K i)]
  [∀ j, Field (J j)] [∀ j, Algebra ℚ_[p] (J j)]
  (π : ι ≃ κ) (e : ∀ j, K (π.symm j) ≃ₐ[ℚ_[p]] J j)
  {α β : Type} [Fintype α] [Fintype β] (L : α → Type) (M : β → Type)
  [∀ i, Field (L i)] [∀ i, Algebra ℚ_[p] (L i)] [∀ i, FiniteDimensional ℚ_[p] (L i)]
  [∀ i, Algebra ℤ_[p] (L i)] [∀ i, IsScalarTower ℤ_[p] ℚ_[p] (L i)]
  [∀ j, Field (M j)] [∀ j, Algebra ℚ_[p] (M j)] [∀ j, FiniteDimensional ℚ_[p] (M j)]
  [∀ j, Algebra ℤ_[p] (M j)] [∀ j, IsScalarTower ℤ_[p] ℚ_[p] (M j)]

/-- The induced tensor isomorphism commutes with taking the hull computed via any supplied
source and target algebra splittings into finite products of local fields. -/
theorem ind1PacketEquiv_hull (s : PiTensorProduct ℚ_[p] K ≃ₐ[ℚ_[p]] ∀ i, L i)
    (t : PiTensorProduct ℚ_[p] J ≃ₐ[ℚ_[p]] ∀ j, M j)
    (U : Set (PiTensorProduct ℚ_[p] K)) :
    letI : ∀ i, NormedField (L i) := fun i => spectralNorm.normedField ℚ_[p] (L i)
    letI : ∀ j, NormedField (M j) := fun j => spectralNorm.normedField ℚ_[p] (M j)
    ind1PacketEquiv p K J π e '' (s ⁻¹' pktHull (s '' U)) =
      t ⁻¹' pktHull (t '' (ind1PacketEquiv p K J π e '' U)) := by
  let _ : ∀ i, NormedField (L i) := fun i => spectralNorm.normedField ℚ_[p] (L i)
  let _ : ∀ j, NormedField (M j) := fun j => spectralNorm.normedField ℚ_[p] (M j)
  let f := ind1PacketEquiv p K J π e
  let g := s.symm.trans (f.trans t)
  have h (V : Set (∀ i, L i)) : t '' (f '' (s ⁻¹' V)) = g '' V := by
    rw [← Set.image_eq_preimage_of_inverse s.apply_symm_apply s.symm_apply_apply]
    simp only [Set.image_image]
    rfl
  change f '' (s ⁻¹' pktHull (s '' U)) = t ⁻¹' pktHull (t '' (f '' U))
  apply Set.image_injective.mpr t.injective
  rw [h, t.surjective.image_preimage, ind1Split_hull_equiv p L M]
  congr 1
  rw [← h, Set.preimage_image_eq _ s.injective]

end PacketHull

section Swap

variable (p : ℕ) [hp : Fact p.Prime]

/-- The permutation of the split packet that swaps its two field components. -/
def ind1SplitSwap : Equiv.Perm (Fin 2 → ℚ_[p]) where
  toFun x i := x (Equiv.swap (0 : Fin 2) 1 i)
  invFun x i := x (Equiv.swap (0 : Fin 2) 1 i)
  left_inv x := funext fun i => by simp
  right_inv x := funext fun i => by simp

/-- The model with the swap-generated first subgroup and a trivial second subgroup. -/
def ind1SplitOrbit (S : Set (Fin 2 → ℚ_[p])) :
    IndeterminacyOrbit (Fin 2 → ℚ_[p]) (Equiv.Perm (Fin 2 → ℚ_[p])) where
  ind1 := Subgroup.closure {ind1SplitSwap p}
  ind2 := ⊥
  baseRegion := S

/-- The first conjunct of container stability holds for any product of two equal factors in
the split model. -/
theorem ind1Split_containerStable {α : Type*} (S : Set (Fin 2 → ℚ_[p]))
    (F : VerticalRegionFamily (Fin 2 → ℚ_[p]) α) (B : Set ℚ_[p])
    (hF : F.shellContainer = Set.univ.pi (fun _ => B)) :
    ∀ a ∈ (ind1SplitOrbit p S).ind1, a • F.shellContainer = F.shellContainer := by
  have hle : (ind1SplitOrbit p S).ind1 ≤ MulAction.stabilizer _ F.shellContainer := by
    apply (Subgroup.closure_le _).mpr
    rw [Set.singleton_subset_iff]
    change ind1SplitSwap p ∈ MulAction.stabilizer _ F.shellContainer
    rw [MulAction.mem_stabilizer_iff, hF]
    change ind1SplitSwap p '' (Set.univ.pi (fun _ => B)) = Set.univ.pi (fun _ => B)
    ext y
    rw [(ind1SplitSwap p).image_eq_preimage_symm, Set.mem_preimage]
    simp only [Set.mem_univ_pi]
    change (∀ i, y (Equiv.swap (0 : Fin 2) 1 i) ∈ B) ↔ ∀ i, y i ∈ B
    constructor
    · intro hy i
      obtain ⟨j, rfl⟩ := (Equiv.swap (0 : Fin 2) 1).surjective i
      exact hy j
    · exact fun hy i => hy _
  exact fun a ha => MulAction.mem_stabilizer_iff.mp (hle ha)

/-- Principal generators for the region with first coordinate integral and second in pO. -/
noncomputable def ind1SplitGenerators : Fin 2 → (ℚ_[p])ˣ :=
  ![1, Units.mk0 (p : ℚ_[p]) (by exact_mod_cast hp.out.ne_zero)]

/-- The principal region tested by the swap is the box O × pO. -/
theorem ind1Split_region :
    pktHullPrincipal (ind1SplitGenerators p) =
      Set.univ.pi ![{x : ℚ_[p] | ‖x‖ ≤ 1}, (p : ℚ_[p]) • {x : ℚ_[p] | ‖x‖ ≤ 1}] := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  ext x
  rw [pktHull_mem_principal, Set.mem_univ_pi]
  refine forall_congr' fun i => ?_
  fin_cases i
  · simp [ind1SplitGenerators]
  · change ‖x 1‖ ≤ ‖(p : ℚ_[p])‖ ↔ x 1 ∈ (p : ℚ_[p]) • {x : ℚ_[p] | ‖x‖ ≤ 1}
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hp0, Set.mem_ofPred_eq, smul_eq_mul, norm_mul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.mpr hp0), mul_one]

/-- Any first subgroup containing the swap enlarges the hull of O × pO. In fact the orbit
hull contains all of O × O, even if additional symmetries move that larger box. -/
theorem ind1Split_swap_enlarges
    (O : IndeterminacyOrbit (Fin 2 → ℚ_[p]) (Equiv.Perm (Fin 2 → ℚ_[p])))
    (hO : O.baseRegion = pktHullPrincipal (ind1SplitGenerators p))
    (hs : ind1SplitSwap p ∈ O.ind1) :
    pktHullIntegers ⊆ pktHull O.orbitUnion ∧
      pktHull O.baseRegion ⊂ pktHull O.orbitUnion := by
  let v : Fin 2 → ℚ_[p] := ![1, (p : ℚ_[p])]
  let w : Fin 2 → ℚ_[p] := ![(p : ℚ_[p]), 1]
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hv : v ∈ O.baseRegion := by
    rw [hO, pktHull_mem_principal]
    intro i
    fin_cases i <;> simp [v, ind1SplitGenerators]
  have hw : ind1SplitSwap p v = w := by
    funext i
    fin_cases i
    · simp [ind1SplitSwap, v, w]
    · simp [ind1SplitSwap, v, w]
  have hvO := O.baseRegion_subset_orbitUnion hv
  have hwO : w ∈ O.orbitUnion := by
    rw [IndeterminacyOrbit.orbitUnion]
    refine Set.mem_iUnion.mpr ⟨⟨ind1SplitSwap p, Subgroup.mem_sup_left hs⟩, ?_⟩
    exact ⟨v, hv, hw⟩
  have hlo : pktHullIntegers ⊆ pktHull O.orbitUnion := by
    intro x hx
    by_cases hc : IsCompact (closure O.orbitUnion)
    · rw [pktHull_of_relCompact hc]
      rintro H ⟨⟨c, rfl⟩, hsub⟩
      apply pktHull_mem_principal.mpr
      intro i
      have h1 : 1 ≤ ‖(c i : ℚ_[p])‖ := by
        fin_cases i
        · simpa [v] using pktHull_mem_principal.mp (hsub hvO) 0
        · simpa [w] using pktHull_mem_principal.mp (hsub hwO) 1
      exact (hx i).trans h1
    · rw [pktHull_of_not_relCompact hc]
      exact Set.mem_univ _
  refine ⟨hlo, Set.ssubset_iff_subset_ne.mpr ⟨pktHull_mono O.baseRegion_subset_orbitUnion, ?_⟩⟩
  intro heq
  have h1 : (fun _ : Fin 2 => (1 : ℚ_[p])) ∈ pktHull O.baseRegion := by
    rw [heq]
    exact hlo (fun i => by simp)
  have hsub : pktHull O.baseRegion ⊆ pktHullPrincipal (ind1SplitGenerators p) :=
    pktHull_subset_of_form ⟨_, rfl⟩ hO.subset
  have h := pktHull_mem_principal.mp (hsub h1) 1
  exact hp1.not_ge (by simpa [ind1SplitGenerators, Padic.norm_p] using h)

/-- For the swap alone, the orbit hull of O × pO is exactly O × O. Its base hull is O × pO. -/
theorem ind1Split_orbitHull :
    let S := pktHullPrincipal (ind1SplitGenerators p)
    pktHull (ind1SplitOrbit p S).orbitUnion = pktHullIntegers ∧ pktHull S = S := by
  intro S
  let O := ind1SplitOrbit p S
  let F : VerticalRegionFamily (Fin 2 → ℚ_[p]) Unit :=
    ⟨pktHullIntegers, fun _ => S⟩
  have hstable : O.ContainerStable F :=
    ⟨ind1Split_containerStable p S F {x | ‖x‖ ≤ 1} (by
      ext x
      simp [F, pktHullIntegers]), fun a ha => by
        have h : a = 1 := ha
        simp [h]⟩
  have hsub : S ⊆ F.shellContainer := by
    intro x hx i
    have hxi := pktHull_mem_principal.mp hx i
    have hp1 : (p : ℝ)⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀
      (by exact_mod_cast hp.out.one_lt)).le
    exact hxi.trans (by fin_cases i <;> simp [ind1SplitGenerators, Padic.norm_p, hp1])
  have hU : O.orbitUnion ⊆ (O.containerOrbit F).orbitUnion :=
    Set.iUnion_mono fun g => Set.smul_set_mono hsub
  rw [O.orbitUnion_containerOrbit_eq F hstable] at hU
  have hlo := (ind1Split_swap_enlarges p O rfl
    (Subgroup.subset_closure (Set.mem_singleton _))).1
  refine ⟨Set.Subset.antisymm (pktHull_subset_of_form ?_ hU) hlo, ?_⟩
  · exact ⟨1, pktHullPrincipal_one⟩
  · exact Set.Subset.antisymm (pktHull_subset_of_form ⟨_, rfl⟩ Set.Subset.rfl)
      (pktHull_extensive S)

/-- With product Haar measure and degree-two normalization, the base hull has log-volume
minus half log p, the orbit hull has zero, and their difference is positive half log p. -/
theorem ind1Split_orbitLogVolume [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure] :
    let S := pktHullPrincipal (ind1SplitGenerators p)
    let ν := Measure.pi (fun _ : Fin 2 => μ)
    padicMuLog p ν pktHullIntegers (pktHull S) = -Real.log p / 2 ∧
    padicMuLog p ν pktHullIntegers (pktHull (ind1SplitOrbit p S).orbitUnion) = 0 ∧
    padicMuLog p ν pktHullIntegers (pktHull (ind1SplitOrbit p S).orbitUnion) -
        padicMuLog p ν pktHullIntegers (pktHull S) = Real.log p / 2 ∧ 0 < Real.log p / 2 := by
  intro S ν
  obtain ⟨hO, hS⟩ := ind1Split_orbitHull p
  change pktHull (ind1SplitOrbit p S).orbitUnion = pktHullIntegers at hO
  change pktHull S = S at hS
  rw [hO, hS, padicMuLog_self]
  have hm (c : Fin 2 → (ℚ_[p])ˣ) := pktHull_measure_principal (fun _ => 1)
    (fun _ : Fin 2 => μ) (fun _ y hy A => by
      simpa only [Module.finrank_self, pow_one] using padicVol_measure_smul p μ hy A) c
  let B : Set ℚ_[p] := {x | ‖x‖ ≤ 1}
  have hpos : 0 < (μ B).toReal :=
    ENNReal.toReal_pos (padicVol_unitBall_ne_zero p μ) (padicVol_unitBall_ne_top p μ)
  have hμO := hm 1
  rw [pktHullPrincipal_one] at hμO
  have hμS := hm (ind1SplitGenerators p)
  have hV : padicMuLog p ν pktHullIntegers S = -Real.log p / 2 := by
    unfold padicMuLog
    change Real.log ((ν (pktHullPrincipal (ind1SplitGenerators p))).toReal /
      (ν pktHullIntegers).toReal) / _ = _
    rw [hμS, hμO, Module.finrank_pi_fintype]
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, pow_one, Units.val_one, Pi.one_apply,
      nnNorm_one, ENNReal.coe_one, one_mul, Module.finrank_self]
    simp only [ind1SplitGenerators, Matrix.cons_val_zero, Matrix.cons_val_one,
      Units.val_one, Units.val_mk0, nnNorm_one, ENNReal.coe_one, one_mul,
      ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm, Padic.norm_p]
    change Real.log ((μ B).toReal * ((p : ℝ)⁻¹ * (μ B).toReal) /
      ((μ B).toReal * (μ B).toReal)) / 2 = _
    have he : (μ B).toReal * ((p : ℝ)⁻¹ * (μ B).toReal) /
        ((μ B).toReal * (μ B).toReal) = (p : ℝ)⁻¹ := by
      rw [show (μ B).toReal * ((p : ℝ)⁻¹ * (μ B).toReal) =
          (p : ℝ)⁻¹ * ((μ B).toReal * (μ B).toReal) by ring,
        mul_div_assoc, div_self (mul_ne_zero hpos.ne' hpos.ne'), mul_one]
    rw [he, Real.log_inv]
  rw [hV]
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  refine ⟨rfl, rfl, by ring, div_pos (Real.log_pos hpR) (by norm_num)⟩

end Swap

end IUT.PaperIII.Corollary312
