import IUT.PaperIV.LocalFields.PacketPrincipalVolume
import Mathlib.RingTheory.Localization.Module

/-!
# The abstract tensor product of the logarithm lattices

Source: IUT IV, Proposition 1.2, pages 10 and 11, in the setting of Proposition 1.1,
page 9, and Proposition 1.4 (iii), pages 13 and 14. Pages read and checked against
rendered images: 9, 10, 11, 13 and 14.

Page 10 defines the log-lattice by an integral tensor product and uses it as a submodule
of its rationalization. In the finite-extension setting below, the canonical map into
the rational packet is injective and its range has exactly the carrier `tlsmLattice`. The general injectivity lemma works over a
principal ideal domain and its fraction field, with arbitrary submodules of vector spaces
and any finite index type. As with `packetId_map_injective`, tensor bases detect the
kernel. Here the submodules need not be finitely generated or span their vector spaces.
Each element comes from finitely generated free submodules whose bases extend after
passing to the fraction field.

The estimates use the abstract tensor product via its embedding and an automorphism
commuting with that embedding. They retain the fields, spectral norm witnesses for the
fractional shifts, and nonempty index type of `TensorLogShellMany`. Proposition 1.4 (iii)
uses the normalized Haar model of `PacketPrincipalVolume`.

## Not proved

The identification of the normalized Haar model with the log-volume of [AbsTopIII],
Proposition 5.7, and the comparison of the two-factor statements with the binary tensor
product statements are not supplied here. The explicit base-change comparison from
the rationalization of the integral tensor to the packet and the construction of
shift witnesses from the printed grid are not checked here.
-/

open MeasureTheory IUT.Prerequisites.PadicVolume
open scoped Pointwise

namespace IUT.PaperIV.LocalFields

section FractionField

variable {ι : Type*} (R F : Type*) [CommRing R]
  [Field F] [Algebra R F] (V : ι → Type*)
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [∀ i, Module F (V i)]
  [∀ i, IsScalarTower R F (V i)]

/-- The canonical map induced by the factor inclusions and change of scalars. -/
noncomputable def logLatticeTensorMap (M : ∀ i, Submodule R (V i)) :
    PiTensorProduct R (fun i => M i) →ₗ[R] PiTensorProduct F V :=
  PiTensorProduct.lift <|
    ((PiTensorProduct.tprod F (s := V)).restrictScalars R).compLinearMap (fun i => (M i).subtype)

/-- The canonical map sends a pure tensor to the tensor of its inclusions. -/
theorem logLatticeTensorMap_tprod (M : ∀ i, Submodule R (V i)) (x : ∀ i, M i) :
    logLatticeTensorMap R F V M (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod F (fun i => (x i : V i)) :=
  PiTensorProduct.lift.tprod _

variable [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R F]

/-- For finitely generated submodules, tensoring the extended bases detects the kernel. -/
private theorem logLatticeTensorMap_injective_of_fg [Finite ι]
    (M : ∀ i, Submodule R (V i)) (hM : ∀ i, (M i).FG) :
    Function.Injective (logLatticeTensorMap R F V M) := by
  classical
  let _ : ∀ i, Module.IsTorsionFree R (V i) := fun i =>
    Module.IsTorsionFree.comap (algebraMap R F)
      (fun r hr => IsRegular.of_ne_zero (fun h =>
        hr.ne_zero ((IsFractionRing.injective R F) (h.trans (map_zero _).symm))))
      (fun r x => algebraMap_smul F r x)
  let _ : ∀ i, Module.Finite R (M i) := fun i => Module.Finite.of_fg (hM i)
  let b := fun i => Module.Free.chooseBasis R (M i)
  have hli : ∀ i, LinearIndependent F (fun j => (b i j : V i)) := fun i =>
    (LinearIndependent.iff_fractionRing R F).mp <|
      (b i).linearIndependent.map' (M i).subtype (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
  let c := fun i => Module.Basis.extend (hli i).linearIndepOn_id
  let e (j : ∀ i, Module.Free.ChooseBasisIndex R (M i)) :=
    fun i => (⟨b i (j i), (hli i).linearIndepOn_id.subset_extend _ (Set.mem_range_self _)⟩ :
      (hli i).linearIndepOn_id.extend (Set.subset_univ _))
  have he : Function.Injective e := fun j k h =>
    funext fun i => (hli i).injective
      (congrArg (fun x : (hli i).linearIndepOn_id.extend (Set.subset_univ _) => (x : V i))
        (congrFun h i))
  have hcomp : logLatticeTensorMap R F V M ∘ Basis.piTensorProduct b =
      Basis.piTensorProduct c ∘ e := by
    funext j
    simp only [Function.comp_apply, Basis.piTensorProduct_apply, logLatticeTensorMap_tprod]
    congr 1
    funext i
    exact (Module.Basis.extend_apply_self _ (e j i)).symm
  have hli' : LinearIndependent R (logLatticeTensorMap R F V M ∘
      Basis.piTensorProduct b) := by
    rw [hcomp]
    exact (LinearIndependent.iff_fractionRing R F).mpr
      ((Basis.piTensorProduct c).linearIndependent.comp e he)
  have hdis := Submodule.range_ker_disjoint hli'
  rw [(Basis.piTensorProduct b).span_eq, top_disjoint] at hdis
  exact LinearMap.ker_eq_bot.mp hdis

/-- Tensor products of submodules of fraction-field vector spaces embed in the rational
tensor product. No finite generation or spanning condition on the factors is required. -/
theorem logLatticeTensorMap_injective [Finite ι] (M : ∀ i, Submodule R (V i)) :
    Function.Injective (logLatticeTensorMap R F V M) := by
  classical
  let incl (N : ∀ i, Submodule R (V i)) (h : ∀ i, N i ≤ M i) :=
    PiTensorProduct.map (fun i => Submodule.inclusion (h i))
  have hfactor (N : ∀ i, Submodule R (V i)) (h : ∀ i, N i ≤ M i) :
      (logLatticeTensorMap R F V M).comp (incl N h) = logLatticeTensorMap R F V N := by
    apply PiTensorProduct.ext
    ext x
    simp [incl, logLatticeTensorMap_tprod]
  have hsupp (x : PiTensorProduct R (fun i => M i)) :
      ∃ (N : ∀ i, Submodule R (V i)) (h : ∀ i, N i ≤ M i),
        (∀ i, (N i).FG) ∧ x ∈ LinearMap.range (incl N h) := by
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      let N (i : ι) := Submodule.span R {((x i : M i) : V i)}
      refine ⟨N, fun i => (Submodule.span_singleton_le_iff_mem _ _).mpr (x i).2,
        fun i => Submodule.fg_span_singleton _, r • PiTensorProduct.tprod R
          (fun i => ⟨(x i : V i), Submodule.mem_span_singleton_self _⟩), ?_⟩
      rw [map_smul]
      congr 1
      dsimp only [incl]
      rw [PiTensorProduct.map_tprod]
      rfl
    | add x y hx hy =>
      obtain ⟨N, hN, hfgN, u, rfl⟩ := hx
      obtain ⟨L, hL, hfgL, v, rfl⟩ := hy
      let S (i : ι) := N i ⊔ L i
      let hS (i : ι) : S i ≤ M i := sup_le (hN i) (hL i)
      let g := PiTensorProduct.map (fun i => Submodule.inclusion (le_sup_left : N i ≤ S i))
      let k := PiTensorProduct.map (fun i => Submodule.inclusion (le_sup_right : L i ≤ S i))
      have hg : (incl S hS).comp g = incl N hN := by
        dsimp only [incl, g]
        rw [← PiTensorProduct.map_comp]
        rfl
      have hk : (incl S hS).comp k = incl L hL := by
        dsimp only [incl, k]
        rw [← PiTensorProduct.map_comp]
        rfl
      refine ⟨S, hS, fun i => (hfgN i).sup (hfgL i), g u + k v, ?_⟩
      rw [map_add, ← LinearMap.comp_apply, hg, ← LinearMap.comp_apply, hk]
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx => ?_)
  obtain ⟨N, hN, hfg, y, rfl⟩ := hsupp x
  have hy : logLatticeTensorMap R F V N y = 0 := by
    rw [← hfactor N hN, LinearMap.comp_apply, hx]
  rw [logLatticeTensorMap_injective_of_fg R F V N hfg (hy.trans (map_zero _).symm), map_zero]

end FractionField

section LogLattice

variable (p : ℕ) [Fact p.Prime] {ι : Type} (K : ι → Type)
  [∀ i, Field (K i)] [∀ i, Algebra ℚ_[p] (K i)] [∀ i, FiniteDimensional ℚ_[p] (K i)]
  [∀ i, Algebra ℤ_[p] (K i)] [∀ i, IsScalarTower ℤ_[p] ℚ_[p] (K i)]

/-- The abstract integral tensor product of the logarithms of local units. -/
noncomputable abbrev logLatticeTensor :=
  PiTensorProduct ℤ_[p] (fun i => tensorAddLogSubmodule p (K i))

/-- The canonical inclusion of the abstract tensor of logarithm lattices into the packet. -/
noncomputable abbrev logLatticePacketMap : logLatticeTensor p K →ₗ[ℤ_[p]] PiTensorProduct ℚ_[p] K :=
  logLatticeTensorMap ℤ_[p] ℚ_[p] K (fun i => tensorAddLogSubmodule p (K i))

/-- The canonical map identifies the abstract tensor with the packet submodule it generates. -/
noncomputable def logLatticeEquiv [Finite ι] :
    logLatticeTensor p K ≃ₗ[ℤ_[p]] LinearMap.range (logLatticePacketMap p K) :=
  LinearEquiv.ofInjective _ (logLatticeTensorMap_injective ℤ_[p] ℚ_[p] K _)

/-- The packet submodule in the equivalence has exactly the carrier used for the estimates. -/
theorem logLattice_range :
    Set.range (logLatticePacketMap p K) = tlsmLattice p K := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      rw [map_smul, logLatticeTensorMap_tprod, ← algebraMap_smul ℚ_[p], PadicInt.algebraMap_apply]
      exact AddSubmonoid.subset_closure ⟨r, fun i => (x i : K i), fun i => (x i).2, rfl⟩
    | add x y hx hy =>
      rw [map_add]
      exact AddSubmonoid.add_mem _ hx hy
  · change _ ⊆ ((LinearMap.range (logLatticePacketMap p K)).toAddSubmonoid :
      Set (PiTensorProduct ℚ_[p] K))
    apply AddSubmonoid.closure_le.mpr
    rintro _ ⟨r, x, hx, rfl⟩
    refine ⟨r • PiTensorProduct.tprod ℤ_[p] (fun i => ⟨x i, hx i⟩), ?_⟩
    rw [map_smul, logLatticeTensorMap_tprod, ← algebraMap_smul ℚ_[p], PadicInt.algebraMap_apply]

/-- Preservation of the packet submodule is equivalent to inducing an integral automorphism
of the abstract tensor product via the canonical equivalence to the range. -/
theorem logLattice_preserves_iff [Finite ι]
    (φ : PiTensorProduct ℚ_[p] K ≃ₗ[ℚ_[p]] PiTensorProduct ℚ_[p] K) :
    φ '' tlsmLattice p K = tlsmLattice p K ↔
      ∃ ψ : logLatticeTensor p K ≃ₗ[ℤ_[p]] logLatticeTensor p K,
        ∀ x, φ (logLatticePacketMap p K x) = logLatticePacketMap p K (ψ x) := by
  rw [← logLattice_range p K]
  let E := logLatticeEquiv p K
  let J := LinearMap.range (logLatticePacketMap p K)
  constructor
  · intro h
    have hm : J.map (φ.restrictScalars ℤ_[p]).toLinearMap = J := SetLike.coe_injective h
    let φJ := (φ.restrictScalars ℤ_[p]).ofSubmodules J J hm
    exact ⟨E.trans (φJ.trans E.symm), fun x => by
      change φ (logLatticePacketMap p K x) = ((E (E.symm (φJ (E x)))) : PiTensorProduct ℚ_[p] K)
      rw [E.apply_symm_apply]
      rfl⟩
  · rintro ⟨ψ, hψ⟩
    have hh : (φ : PiTensorProduct ℚ_[p] K → PiTensorProduct ℚ_[p] K) ∘
        logLatticePacketMap p K = logLatticePacketMap p K ∘ ψ := funext hψ
    rw [← Set.range_comp, hh, ψ.surjective.range_comp]

variable [Fintype ι] [DecidableEq ι]
  (P : ∀ i, Ideal (integralClosure ℤ_[p] (K i))) [∀ i, (P i).IsPrime]
  [∀ i, (P i).LiesOver (IsLocalRing.maximalIdeal ℤ_[p])]

/-- Proposition 1.2 (ii) with the integral automorphism on the abstract tensor. -/
theorem logLattice_prop1_2_ii [Nonempty ι]
    (φ : PiTensorProduct ℚ_[p] K ≃ₗ[ℚ_[p]] PiTensorProduct ℚ_[p] K)
    (hφ : ∃ ψ : logLatticeTensor p K ≃ₗ[ℤ_[p]] logLatticeTensor p K,
      ∀ x, φ (logLatticePacketMap p K x) = logLatticePacketMap p K (ψ x)) (lam : ℝ) {t : ∀ i, K i}
    (ht : ∏ i, spectralNorm ℚ_[p] (K i) (t i) = (p : ℝ) ^ (-lam)) {z : ∀ i, K i}
    (hz : ∀ i, spectralNorm ℚ_[p] (K i) (z i) =
      (p : ℝ) ^ Proposition1_2.b p ((P i).ramificationIdx ℤ_[p])) :
    φ '' tlsmShift p K t ⊆
        ((p : ℚ_[p]) ^ ⌊lam - tlsmDiffSum p K P - tlsmASum p K P⌋) •
          (Set.range (logLatticePacketMap p K)) ∧
      ((p : ℚ_[p]) ^ ⌊lam - tlsmDiffSum p K P - tlsmASum p K P⌋) •
        (Set.range (logLatticePacketMap p K)) ⊆
        ((p : ℚ_[p]) ^ ⌊lam - tlsmDiffSum p K P - tlsmASum p K P⌋) • tlsmShift p K z := by
  simpa only [logLattice_range] using
    tlsm_prop1_2_ii p K P φ ((logLattice_preserves_iff p K φ).mpr hφ) lam ht hz

/-- Proposition 1.2 (iii) with the integral automorphism on the abstract tensor. -/
theorem logLattice_prop1_2_iii [Nonempty ι] (hp2 : 2 < p)
    (he : ∀ i, (P i).ramificationIdx ℤ_[p] ≤ p - 2)
    (φ : PiTensorProduct ℚ_[p] K ≃ₗ[ℚ_[p]] PiTensorProduct ℚ_[p] K)
    (hφ : ∃ ψ : logLatticeTensor p K ≃ₗ[ℤ_[p]] logLatticeTensor p K,
      ∀ x, φ (logLatticePacketMap p K x) = logLatticePacketMap p K (ψ x)) (lam : ℝ) {t : ∀ i, K i}
    (ht : ∏ i, spectralNorm ℚ_[p] (K i) (t i) = (p : ℝ) ^ (-lam)) {w : ∀ i, K i}
    (hw : ∏ i, spectralNorm ℚ_[p] (K i) (w i) =
      (p : ℝ) ^ (-(lam - tlsmDiffSum p K P - 1))) :
    φ '' tlsmShift p K t ⊆ tlsmShift p K w := by
  simpa only [logLattice_range] using
    tlsm_prop1_2_iii p K P hp2 he φ ((logLattice_preserves_iff p K φ).mpr hφ) lam ht hw

/-- Proposition 1.2 (iv) with the integral automorphism on the abstract tensor. -/
theorem logLattice_prop1_2_iv [Nonempty ι] (hp2 : 2 < p) (he : ∀ i, (P i).ramificationIdx ℤ_[p] = 1)
    (φ : PiTensorProduct ℚ_[p] K ≃ₗ[ℚ_[p]] PiTensorProduct ℚ_[p] K)
    (hφ : ∃ ψ : logLatticeTensor p K ≃ₗ[ℤ_[p]] logLatticeTensor p K,
      ∀ x, φ (logLatticePacketMap p K x) = logLatticePacketMap p K (ψ x)) :
    φ '' packetNormalizationSet p (PiTensorProduct ℚ_[p] K) ⊆
      packetNormalizationSet p (PiTensorProduct ℚ_[p] K) := by
  simpa only [logLattice_range] using
    tlsm_prop1_2_iv p K P hp2 he φ ((logLattice_preserves_iff p K φ).mpr hφ)

variable [MeasurableSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p])]
  [BorelSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p])]
  (μ : Measure (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p]))
  [μ.IsAddHaarMeasure]

/-- Proposition 1.4 (iii) on the abstract log-lattice tensor, in the normalized Haar model. -/
theorem logLattice_prop1_4_iii [Nonempty ι] (Istar : Finset ι)
    (hIstar : ∀ i, i ∉ Istar → (P i).ramificationIdx ℤ_[p] ≤ p - 2)
    (φ : PiTensorProduct ℚ_[p] K ≃ₗ[ℚ_[p]] PiTensorProduct ℚ_[p] K)
    (hφ : ∃ ψ : logLatticeTensor p K ≃ₗ[ℤ_[p]] logLatticeTensor p K,
      ∀ x, φ (logLatticePacketMap p K x) = logLatticePacketMap p K (ψ x)) (lam : ℝ) {t : ∀ i, K i}
    (ht : ∏ i, spectralNorm ℚ_[p] (K i) (t i) = (p : ℝ) ^ (-lam)) {z : ∀ i, K i}
    (hz : ∀ i, spectralNorm ℚ_[p] (K i) (z i) =
      (p : ℝ) ^ Proposition1_2.b p ((P i).ramificationIdx ℤ_[p])) :
    φ '' tlsmShift p K t ⊆
        ((p : ℚ_[p]) ^ ⌊lam - tlsmDiffSum p K P - tlsmASum p K P⌋) •
          (Set.range (logLatticePacketMap p K)) ∧
      ((p : ℚ_[p]) ^ ⌊lam - tlsmDiffSum p K P - tlsmASum p K P⌋) •
        (Set.range (logLatticePacketMap p K)) ⊆
        ((p : ℚ_[p]) ^ ⌊lam - tlsmDiffSum p K P - tlsmASum p K P⌋) • tlsmShift p K z ∧
      padicPacketMuLog p (PiTensorProduct ℚ_[p] K) μ
          (packetNormalizationSet p (PiTensorProduct ℚ_[p] K))
          (((p : ℚ_[p]) ^ ⌊lam - tlsmDiffSum p K P - tlsmASum p K P⌋) •
            (Set.range (logLatticePacketMap p K))) ≤
        (-lam + tlsmDiffSum p K P + 1 + 4 * Istar.card / p) * Real.log p ∧
      padicPacketMuLog p (PiTensorProduct ℚ_[p] K) μ
          (packetNormalizationSet p (PiTensorProduct ℚ_[p] K))
          (((p : ℚ_[p]) ^ ⌊lam - tlsmDiffSum p K P - tlsmASum p K P⌋) • tlsmShift p K z) ≤
        (-lam + tlsmDiffSum p K P + 1) * Real.log p +
          ∑ i ∈ Istar, (3 + Real.log ((P i).ramificationIdx ℤ_[p] : ℝ)) ∧
      (2 < p → (Fintype.card ι : ℝ) ≤ tlsmDiffSum p K P + tlsmASum p K P) ∧
      (p = 2 → 2 * (Fintype.card ι : ℝ) ≤ tlsmDiffSum p K P + tlsmASum p K P) := by
  simpa only [logLattice_range] using
    ppv_prop1_4_iii p K μ P Istar hIstar φ ((logLattice_preserves_iff p K φ).mpr hφ) lam ht hz

end LogLattice

end IUT.PaperIV.LocalFields
