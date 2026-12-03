import Mathlib
import IUT.Audit.TensorOrderIndexMixed

/-!
# The split `16 = 5 + 11` for `K ⊗ K`, `K = ℚ_3(3^{1/3})`

Sources: IUT IV, Proposition 1.4 (i) (page 13: tensor products of finitely many finite extensions
of `ℚ_p` decompose as finite products of finite extensions of `ℚ_p`). No page was read for this
file and no formula of it was checked against a render: the page enters only through the
library's modules `IUT.Audit.TensorOrderIndexMixed` and
`IUT.PaperIV.LocalFields.LocalDiscriminantCubic`, which cite it (checked there against the
render). The fields `K = ℚ_3(π)`, `π ^ 3 = 3`, and `L = ℚ_3(ϖ)`, `ϖ ^ 6 = −3`, are chosen here.
Everything in this file is a model test: an explicit computation for one non-Galois field, not a
printed statement, and not a statement about IUT.

## What is proved

Let `K` be a field of degree `3` over `ℚ_3` with `π ^ 3 = 3`, and `L` a field of degree `6` over
`ℚ_3` with `ϖ ^ 6 = −3`.

* `locDiscCs_exists`: such an `L` exists (in `Type`): `ℚ_3[X] / (g)` for an irreducible factor `g`
  of `X ^ 6 + 3` has degree exactly `6`. `locDiscCs_irreducible`: `X ^ 6 + 3` is irreducible over
  `ℚ_3`. `locDiscCs_minpoly`: it is the minimal polynomial of `ϖ`. Both follow from the linear
  independence of `1, ϖ, …, ϖ⁵` (`locDiscCs_linearIndependent`, from the six distinct norm
  classes of `locDiscCu_coeff_le_one`), not from the Eisenstein criterion.
* `locDiscCsEquiv`, `locDiscCsEquiv_apply`: a `ℚ_3`-algebra isomorphism `K ⊗_{ℚ_3} K ≃ K × L`,
  `u ⊗ v ↦ (u v, φ₁(u) φ₂(v))` with `φ₁(π) = −ϖ²`, `φ₂(π) = ϖ² (ϖ³ + 1) / 2`
  (`locDiscCsMap_surjective`, `locDiscCsMap_bijective`).
* `locDiscCs_discr_eleven`, `locDiscCs_discr_valuation`: `v_3(disc c) = 11` for every integral
  basis `c` of `L` (the second with no `K` supplied, for `L` in any universe).
  `locDiscCs_split`: `5 + 11 = 16`, the two terms of the sum `Σ_α v_3(disc L_α) = 16` of
  `tOrdMix_cubic_sum` for this decomposition.
* `locDiscCs_cross_check`: independently of `tOrdMix_cubic_sum`, `1, ϖ, …, ϖ⁵` is an integral
  basis of `L` and its discriminant is `−6⁶ · 3⁵`, of valuation `11`.

## Method

The map `K ⊗ K → K × L` is the multiplication map paired with `φ₁ ⊗ φ₂` (`locDiscCuLift`). The
idempotent `e = (1 + x + x²) / 3`, `x = (π ⊗ π²) / 3`, maps to `(1, 0)`, and
`(π ⊗ 1)(π ⊗ 1 + 2 (1 ⊗ π)) / 3` maps to an element with second component `ϖ`, which generates
`L`. So the map is surjective; both sides have dimension `9`, so it is bijective. The sketch of
the split recorded before this file needed this second element: the idempotent alone separates the
factors but does not show that the second component is onto `L`.

## Not proved

Nothing of the target is open. The isomorphism is stated for `K` and `L` in one universe (the two
factors of a family indexed by `Fin 2` must share one); the valuation statement
`locDiscCs_discr_valuation` has no universe restriction.
-/

open IUT.Audit.TensorOrderIndex IUT.Audit.TensorOrderIndexMixed IUT.Prerequisites.PadicVolume

namespace IUT.PaperIV.LocalFields

section Sixth

variable {L : Type*} [Field L] [Algebra ℚ_[3] L] [FiniteDimensional ℚ_[3] L] {ϖ : L}

omit [FiniteDimensional ℚ_[3] L] in
/-- An element `q` of `ℚ_3` with `‖q‖ ≤ 1` is integral over `ℤ_3` in `L`. -/
theorem locDiscCs_integral_algebraMap (q : ℚ_[3]) (hq : ‖q‖ ≤ 1) :
    padicVolIntegral 3 (algebraMap ℚ_[3] L q) := by
  obtain ⟨a, rfl⟩ : ∃ a : ℤ_[3], (a : ℚ_[3]) = q := ⟨⟨q, hq⟩, rfl⟩
  refine ⟨Polynomial.X - Polynomial.C a, Polynomial.monic_X_sub_C _, ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  exact sub_self _

omit [FiniteDimensional ℚ_[3] L] in
/-- `Σ_{i < 6} g_i ϖ^i` written out term by term. -/
theorem locDiscCs_expand6 (g : Fin 6 → ℚ_[3]) :
    ∑ i, g i • ϖ ^ (i : ℕ) = algebraMap ℚ_[3] L (g 0) + algebraMap ℚ_[3] L (g 1) * ϖ +
      algebraMap ℚ_[3] L (g 2) * ϖ ^ 2 + algebraMap ℚ_[3] L (g 3) * ϖ ^ 3 +
      algebraMap ℚ_[3] L (g 4) * ϖ ^ 4 + algebraMap ℚ_[3] L (g 5) * ϖ ^ 5 := by
  simp [Fin.sum_univ_succ, Algebra.smul_def, add_assoc]

/-- **Integral coordinates**: if `ϖ ^ 6 = −3` and `Σ_{i < 6} g_i ϖ^i` is integral over `ℤ_3`,
every `g_k ∈ ℤ_3` (`locDiscCu_coeff_le_one`). -/
theorem locDiscCs_coeff_all (hϖ : ϖ ^ 6 = -3) (g : Fin 6 → ℚ_[3])
    (h : padicVolIntegral 3 (∑ i, g i • ϖ ^ (i : ℕ))) (k : Fin 6) : ‖g k‖ ≤ 1 := by
  rw [locDiscCs_expand6] at h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ :=
    locDiscCu_coeff_le_one 3 (locDiscCu_spectralNorm_six hϖ) _ _ _ _ _ _ h
  fin_cases k
  exacts [h0, h1, h2, h3, h4, h5]

/-- **`1, ϖ, …, ϖ⁵` are linearly independent** over `ℚ_3` when `ϖ ^ 6 = −3`: a relation scaled
by `(3 g_i)⁻¹` is still `0`, hence integral, so `‖3⁻¹‖ ≤ 1` by `locDiscCs_coeff_all`; false. -/
theorem locDiscCs_linearIndependent (hϖ : ϖ ^ 6 = -3) :
    LinearIndependent ℚ_[3] (fun i : Fin 6 => ϖ ^ (i : ℕ)) := by
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  by_contra hgi
  have h0 : padicVolIntegral 3 (∑ k, ((g i)⁻¹ * 3⁻¹ * g k) • ϖ ^ (k : ℕ)) := by
    have hs : ∑ k, ((g i)⁻¹ * 3⁻¹ * g k) • ϖ ^ (k : ℕ) = algebraMap ℚ_[3] L 0 := by
      simp_rw [mul_smul, ← Finset.smul_sum, hg, smul_zero, map_zero]
    rw [hs]
    exact locDiscCs_integral_algebraMap 0 (by simp)
  have h1 := locDiscCs_coeff_all hϖ _ h0 i
  rw [show (g i)⁻¹ * 3⁻¹ * g i = (((3 : ℕ) : ℚ_[3]))⁻¹ by field_simp; norm_num, norm_inv,
    Padic.norm_p] at h1
  norm_num at h1

/-- The power basis `1, ϖ, …, ϖ⁵` of a field `L` with `[L : ℚ_3] = 6` and `ϖ ^ 6 = −3`. -/
noncomputable def locDiscCsPowerBasis (hL : Module.finrank ℚ_[3] L = 6) (hϖ : ϖ ^ 6 = -3) :
    PowerBasis ℚ_[3] L where
  gen := ϖ
  dim := 6
  basis := basisOfLinearIndependentOfCardEqFinrank (locDiscCs_linearIndependent hϖ)
    (by rw [Fintype.card_fin, hL])
  basis_eq_pow i := by simp

/-- The minimal polynomial of `ϖ` over `ℚ_3` is `X ^ 6 + 3`. -/
theorem locDiscCs_minpoly (hL : Module.finrank ℚ_[3] L = 6) (hϖ : ϖ ^ 6 = -3) :
    minpoly ℚ_[3] ϖ = Polynomial.X ^ 6 + Polynomial.C 3 := by
  have hdvd : minpoly ℚ_[3] ϖ ∣ Polynomial.X ^ 6 + Polynomial.C 3 :=
    minpoly.dvd _ _ (by
      rw [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hϖ, map_ofNat]
      exact neg_add_cancel 3)
  have hdeg : (minpoly ℚ_[3] ϖ).natDegree = 6 :=
    (locDiscCsPowerBasis hL hϖ).natDegree_minpoly
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (locDiscCsPowerBasis hL hϖ).isIntegral_gen)
    (Polynomial.monic_X_pow_add_C _ (by norm_num)) hdvd
    (by rw [Polynomial.natDegree_X_pow_add_C]; exact hdeg.ge)).symm

end Sixth

/-- **A field of degree exactly `6`**: `ℚ_3[X] / (g)` for an irreducible factor `g` of `X ^ 6 + 3`
has degree `6` (at most `deg g ≤ 6`, at least `6` by `locDiscCs_linearIndependent`) and
contains a root `ϖ` of `X ^ 6 + 3`. -/
theorem locDiscCs_exists : ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ_[3] L)
    (_ : FiniteDimensional ℚ_[3] L), Module.finrank ℚ_[3] L = 6 ∧ ∃ ϖ : L, ϖ ^ 6 = -3 := by
  have hne : (Polynomial.X ^ 6 + Polynomial.C (3 : ℚ_[3])) ≠ 0 :=
    (Polynomial.monic_X_pow_add_C _ (by norm_num)).ne_zero
  have hdeg : 0 < (Polynomial.X ^ 6 + Polynomial.C (3 : ℚ_[3])).degree := by
    rw [Polynomial.degree_X_pow_add_C (by norm_num)]
    exact WithBot.coe_lt_coe.2 (by norm_num)
  obtain ⟨g, hg, hdvd⟩ := Polynomial.exists_irreducible_of_degree_pos hdeg
  have : Fact (Irreducible g) := ⟨hg⟩
  have hfin : FiniteDimensional ℚ_[3] (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
  have h0 : Polynomial.aeval (AdjoinRoot.root g) g = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have h := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd h0
  rw [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat] at h
  have hϖ : AdjoinRoot.root g ^ 6 = -3 := by linear_combination h
  have hle : Module.finrank ℚ_[3] (AdjoinRoot g) ≤ 6 := by
    rw [(AdjoinRoot.powerBasis hg.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    calc g.natDegree ≤ (Polynomial.X ^ 6 + Polynomial.C (3 : ℚ_[3])).natDegree :=
          Polynomial.natDegree_le_of_dvd hdvd hne
      _ = 6 := Polynomial.natDegree_X_pow_add_C
  have hge := (locDiscCs_linearIndependent hϖ).fintype_card_le_finrank
  rw [Fintype.card_fin] at hge
  exact ⟨AdjoinRoot g, inferInstance, inferInstance, hfin, le_antisymm hle hge, _, hϖ⟩

section Split

variable {K : Type*} [Field K] [Algebra ℚ_[3] K] [FiniteDimensional ℚ_[3] K] {π : K}
  {L : Type*} [Field L] [Algebra ℚ_[3] L] [FiniteDimensional ℚ_[3] L] {ϖ : L}

omit [Algebra ℚ_[3] L] [FiniteDimensional ℚ_[3] L] in
/-- `(−ϖ²)³ = 3`. -/
theorem locDiscCs_cube_one (hϖ : ϖ ^ 6 = -3) : (-ϖ ^ 2) ^ 3 = (3 : L) := by
  linear_combination (-1 : L) * hϖ

omit [FiniteDimensional ℚ_[3] L] in
/-- `(ϖ² (ϖ³ + 1) / 2)³ = 3`: with `s = ϖ³`, `s² = −3` and `(s + 1)³ = −8`. -/
theorem locDiscCs_cube_two (hϖ : ϖ ^ 6 = -3) : (ϖ ^ 2 * (ϖ ^ 3 + 1) / 2) ^ 3 = (3 : L) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[3] L).injective
  linear_combination ((ϖ ^ 9 + 3 * ϖ ^ 6 - 8) / 8) * hϖ

/-- The `ℚ_3`-algebra map `K ⊗ K → K × L`, `u ⊗ v ↦ (u v, φ₁(u) φ₂(v))`, where `φ₁, φ₂ : K → L`
send `π` to `−ϖ²` and to `ϖ² (ϖ³ + 1) / 2` (`locDiscCuLift`). -/
noncomputable def locDiscCsMap (hK : Module.finrank ℚ_[3] K = 3) (hπ : π ^ 3 = 3)
    (hϖ : ϖ ^ 6 = -3) : TensorProduct ℚ_[3] K K →ₐ[ℚ_[3]] K × L :=
  (Algebra.TensorProduct.lmul' ℚ_[3] (S := K)).prod
    (Algebra.TensorProduct.productMap (locDiscCuLift hK hπ _ (locDiscCs_cube_one hϖ))
      (locDiscCuLift hK hπ _ (locDiscCs_cube_two hϖ)))

omit [FiniteDimensional ℚ_[3] L] in
/-- The value on a pure tensor. -/
theorem locDiscCsMap_tmul (hK : Module.finrank ℚ_[3] K = 3) (hπ : π ^ 3 = 3)
    (hϖ : ϖ ^ 6 = -3) (u v : K) :
    locDiscCsMap hK hπ hϖ (u ⊗ₜ v) = (u * v, locDiscCuLift hK hπ _ (locDiscCs_cube_one hϖ) u *
      locDiscCuLift hK hπ _ (locDiscCs_cube_two hϖ) v) := by
  simp [locDiscCsMap]

/-- **Surjectivity**. The idempotent `e = (1 + x + x²) / 3`, `x = (π ⊗ π²) / 3`, maps to `(1, 0)`
(in `L`, `x` maps to `ω = (ϖ³ − 1) / 2` and `1 + ω + ω² = (ϖ⁶ + 3) / 4 = 0`), and
`(π ⊗ 1)(π ⊗ 1 + 2 (1 ⊗ π)) / 3` maps to `(_, ϖ)`. Since `ϖ` generates `L`, every `(a, b)` is the
image of `(a ⊗ 1) e + (1 − e) z` for some `z ↦ (_, b)`. -/
theorem locDiscCsMap_surjective (hK : Module.finrank ℚ_[3] K = 3) (hπ : π ^ 3 = 3)
    (hL : Module.finrank ℚ_[3] L = 6) (hϖ : ϖ ^ 6 = -3) :
    Function.Surjective (locDiscCsMap hK hπ hϖ) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[3] L).injective
  set Φ := locDiscCsMap hK hπ hϖ with hΦ
  have hu : Φ (π ⊗ₜ (1 : K)) = (π, -ϖ ^ 2) := by
    rw [hΦ, locDiscCsMap_tmul, locDiscCuLift_apply, map_one, mul_one, mul_one]
  have hv : Φ ((1 : K) ⊗ₜ π) = (π, ϖ ^ 2 * (ϖ ^ 3 + 1) / 2) := by
    rw [hΦ, locDiscCsMap_tmul, locDiscCuLift_apply, map_one, one_mul, one_mul]
  set k : TensorProduct ℚ_[3] K K := algebraMap ℚ_[3] _ 3⁻¹ with hkdef
  have hk : Φ k = (algebraMap ℚ_[3] K 3⁻¹, algebraMap ℚ_[3] L 3⁻¹) := by
    rw [hkdef, AlgHom.commutes, Prod.algebraMap_apply]
  have hkK : algebraMap ℚ_[3] K 3⁻¹ * 3 = 1 := by
    rw [show (3 : K) = algebraMap ℚ_[3] K 3 from (map_ofNat _ 3).symm, ← map_mul,
      inv_mul_cancel₀ (by norm_num), map_one]
  have hkL : algebraMap ℚ_[3] L 3⁻¹ * 3 = 1 := by
    rw [show (3 : L) = algebraMap ℚ_[3] L 3 from (map_ofNat _ 3).symm, ← map_mul,
      inv_mul_cancel₀ (by norm_num), map_one]
  set u : TensorProduct ℚ_[3] K K := π ⊗ₜ (1 : K)
  set v : TensorProduct ℚ_[3] K K := (1 : K) ⊗ₜ π
  -- the idempotent `e = (1 + x + x²) / 3`, `x = (π ⊗ π²) / 3`
  set e : TensorProduct ℚ_[3] K K := k * (1 + k * u * v ^ 2 + (k * u * v ^ 2) ^ 2) with hedef
  have he : Φ e = (1, 0) := by
    rw [hedef]
    simp only [map_mul, map_add, map_pow, map_one, hu, hv, hk]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_mul, Prod.fst_add, Prod.pow_fst, Prod.fst_one]
      have hx : algebraMap ℚ_[3] K 3⁻¹ * π * π ^ 2 = 1 := by
        linear_combination algebraMap ℚ_[3] K 3⁻¹ * hπ + hkK
      rw [hx]
      linear_combination hkK
    · simp only [Prod.snd_mul, Prod.snd_add, Prod.pow_snd, Prod.snd_one]
      have hx : algebraMap ℚ_[3] L 3⁻¹ * -ϖ ^ 2 * (ϖ ^ 2 * (ϖ ^ 3 + 1) / 2) ^ 2 =
          (ϖ ^ 3 - 1) / 2 := by
        linear_combination (1 / 4 - algebraMap ℚ_[3] L 3⁻¹ * (ϖ ^ 3 + 1) ^ 2 / 4) * hϖ +
          ((ϖ ^ 3 + 1) ^ 2 / 4) * hkL
      rw [hx]
      linear_combination (algebraMap ℚ_[3] L 3⁻¹ / 4) * hϖ
  -- an element whose second component is `ϖ`
  have hw : (Φ (k * u * (2 * v + u))).2 = ϖ := by
    simp only [map_mul, map_add, map_ofNat, hu, hv, hk, Prod.snd_mul, Prod.snd_add,
      Prod.snd_ofNat]
    linear_combination (-(algebraMap ℚ_[3] L 3⁻¹) * ϖ) * hϖ + ϖ * hkL
  rintro ⟨a, b⟩
  have htop := (locDiscCsPowerBasis hL hϖ).adjoin_gen_eq_top
  change Algebra.adjoin ℚ_[3] {ϖ} = ⊤ at htop
  have hle : Algebra.adjoin ℚ_[3] {ϖ} ≤ Φ.range.map (AlgHom.snd ℚ_[3] K L) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨_, ⟨_, rfl⟩, hw⟩)
  rw [htop] at hle
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hle (Algebra.mem_top (x := b))
  refine ⟨(a ⊗ₜ (1 : K)) * e + (1 - e) * z, ?_⟩
  rw [map_add, map_mul Φ (a ⊗ₜ (1 : K)) e, map_mul Φ (1 - e) z, map_sub, map_one, he, hΦ,
    locDiscCsMap_tmul, map_one, mul_one]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_add, Prod.snd_mul, Prod.snd_sub, Prod.snd_one]
    rw [← hΦ]
    have hz' : (Φ z).2 = b := hz
    rw [hz']
    ring

/-- **Bijectivity**: a surjection between spaces of dimension `3 · 3 = 9` and `3 + 6 = 9`. -/
theorem locDiscCsMap_bijective (hK : Module.finrank ℚ_[3] K = 3) (hπ : π ^ 3 = 3)
    (hL : Module.finrank ℚ_[3] L = 6) (hϖ : ϖ ^ 6 = -3) :
    Function.Bijective (locDiscCsMap hK hπ hϖ) := by
  have hsurj := locDiscCsMap_surjective hK hπ hL hϖ
  have h9 : Module.finrank ℚ_[3] (TensorProduct ℚ_[3] K K) = Module.finrank ℚ_[3] (K × L) := by
    rw [Module.finrank_tensorProduct, Module.finrank_prod, hK, hL]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h9
    (f := (locDiscCsMap hK hπ hϖ).toLinearMap)).2 hsurj, hsurj⟩

/-- **The splitting** `K ⊗_{ℚ_3} K ≃ K × L` of `ℚ_3`-algebras, for `K = ℚ_3(π)`, `π ^ 3 = 3`, and
`L = ℚ_3(ϖ)`, `ϖ ^ 6 = −3`, `[L : ℚ_3] = 6`. -/
noncomputable def locDiscCsEquiv (hK : Module.finrank ℚ_[3] K = 3) (hπ : π ^ 3 = 3)
    (hL : Module.finrank ℚ_[3] L = 6) (hϖ : ϖ ^ 6 = -3) :
    TensorProduct ℚ_[3] K K ≃ₐ[ℚ_[3]] K × L :=
  AlgEquiv.ofBijective _ (locDiscCsMap_bijective hK hπ hL hϖ)

/-- The splitting on a pure tensor: `u ⊗ v ↦ (u v, φ₁(u) φ₂(v))`. -/
theorem locDiscCsEquiv_apply (hK : Module.finrank ℚ_[3] K = 3) (hπ : π ^ 3 = 3)
    (hL : Module.finrank ℚ_[3] L = 6) (hϖ : ϖ ^ 6 = -3) (u v : K) :
    locDiscCsEquiv hK hπ hL hϖ (u ⊗ₜ v) = (u * v,
      locDiscCuLift hK hπ _ (locDiscCs_cube_one hϖ) u *
        locDiscCuLift hK hπ _ (locDiscCs_cube_two hϖ) v) :=
  locDiscCsMap_tmul hK hπ hϖ u v

end Split

section Sum

universe w

variable {K : Type*} [Field K] [Algebra ℚ_[3] K] [FiniteDimensional ℚ_[3] K] {π : K}

/-- **A two-factor decomposition in the cubic check**: for any `ℚ_3`-algebra isomorphism
`K ⊗ K ≃ M × L` onto two fields of finite degree (in one universe) and integral bases `c₀`,
`c₁`, `v_3(disc c₀) + v_3(disc c₁) = 16` (`tOrdMix_cubic_sum` for the family `(M, L)` on `Fin 2`). -/
theorem locDiscCs_sum_two (hK : Module.finrank ℚ_[3] K = 3) (hπ : π ^ 3 = 3)
    {M L : Type w} [Field M] [Field L] [Algebra ℚ_[3] M] [Algebra ℚ_[3] L]
    [FiniteDimensional ℚ_[3] M] [FiniteDimensional ℚ_[3] L]
    (e : TensorProduct ℚ_[3] K K ≃ₐ[ℚ_[3]] M × L) {m n : ℕ}
    (c₀ : Module.Basis (Fin m) ℚ_[3] M) (c₁ : Module.Basis (Fin n) ℚ_[3] L)
    (h₀ : tOrdIdxIntegralBasis 3 c₀) (h₁ : tOrdIdxIntegralBasis 3 c₁) :
    (Algebra.discr ℚ_[3] c₀).valuation + (Algebra.discr ℚ_[3] c₁).valuation = 16 := by
  let A : Fin 2 → Type w := Fin.cases M (fun _ => L)
  let iF : ∀ j, Field (A j) :=
    Fin.cases (motive := fun j => Field (A j)) ‹Field M› (fun _ => ‹Field L›)
  let iA : ∀ j, Algebra ℚ_[3] (A j) :=
    Fin.cases (motive := fun j => Algebra ℚ_[3] (A j)) ‹Algebra ℚ_[3] M›
      (fun _ => ‹Algebra ℚ_[3] L›)
  have iD : ∀ j, FiniteDimensional ℚ_[3] (A j) :=
    Fin.cases (motive := fun j => FiniteDimensional ℚ_[3] (A j)) ‹FiniteDimensional ℚ_[3] M›
      (fun _ => ‹FiniteDimensional ℚ_[3] L›)
  let k : Fin 2 → ℕ := Fin.cases m (fun _ => n)
  let cA : ∀ j, Module.Basis (Fin (k j)) ℚ_[3] (A j) :=
    Fin.cases (motive := fun j => Module.Basis (Fin (k j)) ℚ_[3] (A j)) c₀ (fun _ => c₁)
  have hcA : ∀ j, tOrdIdxIntegralBasis 3 (cA j) :=
    Fin.cases (motive := fun j => tOrdIdxIntegralBasis 3 (cA j)) h₀ (fun _ => h₁)
  let ePi : (M × L) ≃ₐ[ℚ_[3]] ∀ j, A j :=
    AlgEquiv.ofRingEquiv (f := (RingEquiv.piFinTwo A).symm) (fun r => by
      funext j
      fin_cases j <;> rfl)
  have h := tOrdMix_cubic_sum A hK hπ (e.trans ePi) cA hcA
  rw [Fin.sum_univ_two] at h
  exact h

end Sum

section Eleven

universe w

/-- Reindexing keeps an integral basis integral. -/
theorem locDiscCs_integral_reindex {L : Type*} [Field L] [Algebra ℚ_[3] L] {ι κ : Type*}
    (c : Module.Basis ι ℚ_[3] L) (f : ι ≃ κ) (hc : tOrdIdxIntegralBasis 3 c) :
    tOrdIdxIntegralBasis 3 (c.reindex f) := fun x => by
  rw [hc x]
  simp only [Module.Basis.repr_reindex_apply]
  exact ⟨fun h i => h _, fun h i => by simpa using h (f i)⟩

/-- **`v_3(disc L) = 11`** for every integral basis `c` of `L`: `5 + v_3(disc c) = 16` by
`locDiscCs_sum_two` with `locDiscCsEquiv` and the integral basis `1, π, π²` of `K`
(`locDiscEx_three_valuation`). -/
theorem locDiscCs_discr_eleven {K L : Type w} [Field K] [Algebra ℚ_[3] K]
    [FiniteDimensional ℚ_[3] K] {π : K} [Field L] [Algebra ℚ_[3] L] [FiniteDimensional ℚ_[3] L]
    {ϖ : L} (hK : Module.finrank ℚ_[3] K = 3) (hπ : π ^ 3 = 3)
    (hL : Module.finrank ℚ_[3] L = 6) (hϖ : ϖ ^ 6 = -3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Module.Basis ι ℚ_[3] L)
    (hc : tOrdIdxIntegralBasis 3 c) : (Algebra.discr ℚ_[3] c).valuation = 11 := by
  have hd : Algebra.discr ℚ_[3] (c.reindex (Fintype.equivFin ι)) = Algebra.discr ℚ_[3] c := by
    rw [Module.Basis.coe_reindex, Algebra.discr_reindex]
  have h := locDiscCs_sum_two hK hπ (locDiscCsEquiv hK hπ hL hϖ)
    (locDiscExBasis 3 hK (locDiscEx_three_cast hπ)) (c.reindex (Fintype.equivFin ι))
    (locDiscExBasis_integral 3 hK (locDiscEx_three_cast hπ))
    (locDiscCs_integral_reindex c _ hc)
  rw [locDiscEx_three_valuation hK hπ, hd] at h
  omega

/-- **`v_3(disc L) = 11` with no field `K` supplied**: `K = ℚ_3(∛3)` comes from `locDiscEx_exists`,
lifted to the universe of `L`. -/
theorem locDiscCs_discr_valuation {L : Type w} [Field L] [Algebra ℚ_[3] L]
    [FiniteDimensional ℚ_[3] L] {ϖ : L} (hL : Module.finrank ℚ_[3] L = 6) (hϖ : ϖ ^ 6 = -3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Module.Basis ι ℚ_[3] L)
    (hc : tOrdIdxIntegralBasis 3 c) : (Algebra.discr ℚ_[3] c).valuation = 11 := by
  obtain ⟨K₀, _, _, _, hK₀, π₀, hπ₀⟩ := locDiscEx_exists
  have : FiniteDimensional ℚ_[3] (ULift.{w} K₀) :=
    Module.Finite.equiv (ULift.moduleEquiv (R := ℚ_[3]) (M := K₀)).symm
  have hK : Module.finrank ℚ_[3] (ULift.{w} K₀) = 3 := by
    rw [(ULift.moduleEquiv (R := ℚ_[3]) (M := K₀)).finrank_eq, hK₀]
  have hπ : (ULift.up.{w} π₀) ^ 3 = 3 := by
    apply ULift.down_injective
    simp [hπ₀]
  exact locDiscCs_discr_eleven hK hπ hL hϖ c hc

end Eleven

section Cross

variable {L : Type*} [Field L] [Algebra ℚ_[3] L] [FiniteDimensional ℚ_[3] L] {ϖ : L}

/-- The vectors of the power basis. -/
theorem locDiscCs_powerBasis_apply (hL : Module.finrank ℚ_[3] L = 6) (hϖ : ϖ ^ 6 = -3)
    (i : Fin 6) : (locDiscCsPowerBasis hL hϖ).basis i = ϖ ^ (i : ℕ) :=
  (locDiscCsPowerBasis hL hϖ).basis_eq_pow i

/-- **`1, ϖ, …, ϖ⁵` is an integral basis** (the ring of integers of `L` is `ℤ_3[ϖ]`): integral
elements have integral coordinates (`locDiscCs_coeff_all`), and conversely `ϖ` is a root of the
monic `X ^ 6 + 3 ∈ ℤ_3[X]`. -/
theorem locDiscCs_powerBasis_integral (hL : Module.finrank ℚ_[3] L = 6) (hϖ : ϖ ^ 6 = -3) :
    tOrdIdxIntegralBasis 3 (locDiscCsPowerBasis hL hϖ).basis := by
  intro x
  set B := (locDiscCsPowerBasis hL hϖ).basis
  have hx : x = ∑ i : Fin 6, B.repr x i • ϖ ^ (i : ℕ) := by
    conv_lhs => rw [← B.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerBasis.basis_eq_pow]
    rfl
  constructor
  · intro h i
    rw [hx] at h
    exact locDiscCs_coeff_all hϖ _ h i
  · intro h
    have hϖi : padicVolIntegral 3 ϖ := by
      refine ⟨Polynomial.X ^ 6 + Polynomial.C 3, Polynomial.monic_X_pow_add_C _ (by norm_num), ?_⟩
      rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hϖ, map_ofNat]
      exact neg_add_cancel 3
    have hpow : ∀ n : ℕ, padicVolIntegral 3 (ϖ ^ n) := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, ← map_one (algebraMap ℚ_[3] L)]
        exact locDiscCs_integral_algebraMap 1 (by simp)
      | succ n ih => rw [pow_succ]; exact ih.mul _ hϖi
    rw [hx]
    refine Finset.sum_induction _ (padicVolIntegral 3) (fun a b ha hb => ha.add _ hb) ?_ ?_
    · have h0 := locDiscCs_integral_algebraMap (L := L) 0 (by simp)
      rwa [map_zero] at h0
    · intro i _
      rw [Algebra.smul_def]
      exact (locDiscCs_integral_algebraMap _ (h i)).mul _ (hpow _)

/-- **The discriminant of `1, ϖ, …, ϖ⁵`** is `(−1)^15 N(6 ϖ⁵) = −6⁶ · 3⁵`
(`Algebra.discr_powerBasis_eq_norm`, `N(ϖ) = 3`). -/
theorem locDiscCs_discr_powerBasis (hL : Module.finrank ℚ_[3] L = 6) (hϖ : ϖ ^ 6 = -3) :
    Algebra.discr ℚ_[3] (locDiscCsPowerBasis hL hϖ).basis = -(6 ^ 6 * 3 ^ 5) := by
  rw [Algebra.discr_powerBasis_eq_norm]
  have hg : (locDiscCsPowerBasis hL hϖ).gen = ϖ := rfl
  have hd : (locDiscCsPowerBasis hL hϖ).dim = 6 := rfl
  have hn := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (locDiscCsPowerBasis hL hϖ)
  rw [hg, hd, locDiscCs_minpoly hL hϖ] at hn
  rw [hg, hL, locDiscCs_minpoly hL hϖ, Polynomial.derivative_add, Polynomial.derivative_X_pow,
    Polynomial.derivative_C, add_zero, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    map_mul, map_pow, hn, Algebra.norm_algebraMap, hL]
  simp
  norm_num

/-- Its valuation is `6 + 5 = 11`. -/
theorem locDiscCs_discr_powerBasis_valuation (hL : Module.finrank ℚ_[3] L = 6)
    (hϖ : ϖ ^ 6 = -3) :
    (Algebra.discr ℚ_[3] (locDiscCsPowerBasis hL hϖ).basis).valuation = 11 := by
  have hne := Algebra.discr_not_zero_of_basis ℚ_[3] (locDiscCsPowerBasis hL hϖ).basis
  have h : ‖Algebra.discr ℚ_[3] (locDiscCsPowerBasis hL hϖ).basis‖ = (3 : ℝ) ^ (-11 : ℤ) := by
    rw [locDiscCs_discr_powerBasis hL hϖ]
    have e : -(6 ^ 6 * 3 ^ 5 : ℚ_[3]) = -(((2 : ℕ) : ℚ_[3]) ^ 6 * ((3 : ℕ) : ℚ_[3]) ^ 11) := by
      push_cast
      ring
    have h2 : ‖((2 : ℕ) : ℚ_[3])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 (by norm_num)
    rw [e, norm_neg, norm_mul, norm_pow, norm_pow, h2, Padic.norm_p]
    norm_num
  rw [Padic.norm_eq_zpow_neg_valuation hne] at h
  have h' : (3 : ℝ) ^ (-(Algebra.discr ℚ_[3] (locDiscCsPowerBasis hL hϖ).basis).valuation) =
      (3 : ℝ) ^ (-11 : ℤ) := by
    exact_mod_cast h
  have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≠ 1) h'
  omega

/-- **The cross-check**: `1, ϖ, …, ϖ⁵` is an integral basis of `L`, its discriminant is
`−6⁶ · 3⁵`, of valuation `11`, computed with no use of `tOrdMix_cubic_sum`. -/
theorem locDiscCs_cross_check (hL : Module.finrank ℚ_[3] L = 6) (hϖ : ϖ ^ 6 = -3) :
    tOrdIdxIntegralBasis 3 (locDiscCsPowerBasis hL hϖ).basis ∧
      Algebra.discr ℚ_[3] (locDiscCsPowerBasis hL hϖ).basis = -(6 ^ 6 * 3 ^ 5) ∧
        (Algebra.discr ℚ_[3] (locDiscCsPowerBasis hL hϖ).basis).valuation = 11 :=
  ⟨locDiscCs_powerBasis_integral hL hϖ, locDiscCs_discr_powerBasis hL hϖ,
    locDiscCs_discr_powerBasis_valuation hL hϖ⟩

end Cross

/-- **`X ^ 6 + 3` is irreducible over `ℚ_3`**: it is the minimal polynomial of `ϖ` in the field of
`locDiscCs_exists`. -/
theorem locDiscCs_irreducible :
    Irreducible (Polynomial.X ^ 6 + Polynomial.C (3 : ℚ_[3])) := by
  obtain ⟨L, _, _, _, hL, ϖ, hϖ⟩ := locDiscCs_exists
  rw [← locDiscCs_minpoly hL hϖ]
  exact minpoly.irreducible (locDiscCsPowerBasis hL hϖ).isIntegral_gen

/-- **The split `16 = 5 + 11`**: for `K = ℚ_3(π)`, `π ^ 3 = 3`, `L = ℚ_3(ϖ)`, `ϖ ^ 6 = −3`,
`[L : ℚ_3] = 6` (one universe), the decomposition `locDiscCsEquiv` of `K ⊗ K` with the integral
basis `1, π, π²` of `K` and any integral basis `c` of `L` has `v_3(disc) = 5` and `11`, which sum
to the value `16` of `tOrdMix_cubic_sum`. -/
theorem locDiscCs_split {K L : Type*} [Field K] [Algebra ℚ_[3] K] [FiniteDimensional ℚ_[3] K]
    {π : K} [Field L] [Algebra ℚ_[3] L] [FiniteDimensional ℚ_[3] L] {ϖ : L}
    (hK : Module.finrank ℚ_[3] K = 3) (hπ : π ^ 3 = 3) (hL : Module.finrank ℚ_[3] L = 6)
    (hϖ : ϖ ^ 6 = -3) {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Module.Basis ι ℚ_[3] L)
    (hc : tOrdIdxIntegralBasis 3 c) :
    (Algebra.discr ℚ_[3] (locDiscExBasis 3 hK (locDiscEx_three_cast hπ))).valuation = 5 ∧
      (Algebra.discr ℚ_[3] c).valuation = 11 ∧
        (Algebra.discr ℚ_[3] (locDiscExBasis 3 hK (locDiscEx_three_cast hπ))).valuation +
          (Algebra.discr ℚ_[3] c).valuation = 16 := by
  have h5 := locDiscEx_three_valuation hK hπ
  have h11 := locDiscCs_discr_valuation hL hϖ c hc
  exact ⟨h5, h11, by rw [h5, h11]; norm_num⟩


end IUT.PaperIV.LocalFields
