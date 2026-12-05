import IUT.Audit.TensorOrderIndexMany
import IUT.PaperIV.LocalFields.LocalDiscriminantCubic
import IUT.PaperIV.LocalFields.Tower

/-!
# The index of `R_I` in its normalization for unequal and for non-Galois factors

Sources: Mochizuki, *Inter-universal Teichmüller Theory IV*, Proposition 1.1 (page 9) and
Proposition 1.4 (i) (page 13). Pages read for this file: 9 and 13; both were checked against
rendered images. Displays relied on:
* page 9: for finite extensions `k_i` of `ℚ_p` with rings of integers `R_i`, `R_E = ⊗_{i ∈ E} R_i`
  with "the tensor product over `ℤ_p`", `(−)^∼` "the normalization of the [reduced] ring in
  parentheses in its ring of fractions", and `𝔡_i ∈ ℚ_{≥0}` the order, with `ord(p) = 1`, of a
  generator of the different ideal of `R_i` over `ℤ_p`;
* page 13, Proposition 1.4 (i): tensor products of finitely many finite extensions of `ℚ_p`
  "decompose, naturally, as direct sums of finitely many finite extensions of `ℚ_p`", and the
  log-volume on them is normalized "by dividing by the degree", with `μ^log((R_E)^∼) = 0` and
  `μ^log(p · (R_E)^∼) = −log(p)`.

This file is not a formalization of Proposition 1.1 or of Proposition 1.4. No formula proved here
is printed on those pages: each is a computation, on the library's objects, of the index of
`R_I` in `(R_I)^∼` and of its normalized log-volume, for factors that need not be equal and need
not be Galois. It continues `IUT.Audit.TensorOrderIndexMany` (equal Galois factors) and
`IUT.PaperIV.LocalFields.LocalDiscriminant` (two factors, the index with the discriminant of
`(R_E)^∼` left as an unknown).

## The objects

`K_i` (`i` in a finite type `I`) are fields of finite degree `d_i` over `ℚ_[p]`, `D = ∏_i d_i`;
the packet `A = ⊗_{ℚ_p} K_i` is `PiTensorProduct ℚ_[p] K` (two factors: `TensorProduct`).
`R` is the library's `tdManyIntegers` (two factors: `tensorIdxRing`), the span of the pure
tensors of integral elements; it is the image of `⊗_{ℤ_p} O_{K_i}` by `packetId_range_eq`.
`B` is `packetNormalizationSet` (two factors: `tensorIdxNormRing`), the elements integral over
`ℤ_p`. A decomposition is any `ℚ_p`-algebra isomorphism `e : A ≃ Π_α L_α` onto a finite product of
fields of finite degree over `ℚ_p` (one exists, `packet_equiv_pi`); the statements below hold for
every such `e`. `v_p` is `Padic.valuation`; for an integral basis `b` of a field `K` of degree `d`
(`tOrdIdxIntegralBasis`), `v_p(disc b)` is the valuation of the discriminant of `K`, and
`δ_K = v_p(disc b)/d` is the order `𝔡` of the different of page 9 (`locDisc_valuation_discr`).

## What is proved

1. *Index and discriminant of two lattices.* `tOrdMix_relIndex_sq`,
   `tOrdMix_two_mul_multiplicity`: for bases `e₁`, `e₂` of a commutative `ℚ_p`-algebra with
   `ℤ_p e₁ ⊆ ℤ_p e₂`, `[ℤ_p e₂ : ℤ_p e₁]² = p ^ (v_p(disc e₁) − v_p(disc e₂))`.
2. *A finite product of fields.* `tOrdMix_trace_pi`: the trace of `Π_α L_α` is the sum of the
   traces; `tOrdMix_traceMatrix_pi`, `tOrdMix_det_blockDiagonal'`, `tOrdMix_discr_pi`: the product
   basis has discriminant `∏_α disc c_α`; `tOrdMix_normalization_pi`: for integral bases `c_α`,
   the integral elements of `Π_α L_α` are the lattice of the product basis.
   `tOrdMix_normalization_eq`, `tOrdMix_discr_normBasis`: transported by any decomposition `e`,
   `(R_I)^∼` is the lattice of the basis `tOrdMixNormBasis` (the product basis pulled back by
   `e`), of discriminant `∏_α disc c_α`. So `v_p(disc B) = Σ_α v_p(disc L_α)`.
3. *Two factors.* `tOrdMix_index_two`: for any finite extensions `K₁`, `K₂` and any decomposition
   of `K₁ ⊗ K₂`, `2 v_p([(R_E)^∼ : R_E]) = d₂ v_p(disc K₁) + d₁ v_p(disc K₂) − Σ_α v_p(disc L_α)`.
4. *Unequal factors, any finite number.* `tOrdMix_discr_tensor`: the tensor basis `⊗_i b_i` has
   discriminant `∏_i disc(b_i) ^ (∏_{j ≠ i} d_j)` (induction on `|I|` through the split
   `tdMany_splitMap_bijective` and the two-factor `tOrdIdx_discr_tensor`).
   `tOrdMix_integers_eq_lattice`: `R` is the lattice of `⊗_i b_i`. `tOrdMix_index_many`: for
   `I` nonempty and any decomposition,
   `2 v_p([B : R]) = Σ_i (D/d_i) v_p(disc K_i) − Σ_α v_p(disc L_α)`.
   `tOrdMix_muLog_many`: with the library's normalized log-volume on the packet,
   `μ^log(R) = −½ (Σ_i δ_i − Σ_α (d_α/D) δ_α) log p`.
5. *The bound.* `tOrdMix_discOrder_le`: for a `ℚ_p`-algebra map `K → L` of finite extensions,
   `δ_K ≤ δ_L` (from the library's tower inequality `towerProp1_3i_ge`, IUT IV Proposition 1.3
   (i), pages 11 and 12, which were not read for this file, and `e_{L/K} ≥ 1`).
   `tOrdMix_muLog_bound`: for every `i₀`, `0 ≤ −μ^log(R) ≤ ½ (Σ_i δ_i − δ_{i₀}) log p`;
   `tOrdMix_muLog_bound_max`: the same with `max_i δ_i`. `tOrdMix_bound_eq_galois`: for `n`
   copies of one Galois field the upper bound is an equality (from `tOrdMany_muLog`, where
   `μ^log(R) = −((n − 1)/2) δ log p`, and `Σ_i δ_i − δ_{i₀} = (n − 1) δ`).
6. *The cubic `ℚ_3(∛3)`.* `tOrdMix_cubic_sum`: for `K` with `[K : ℚ_3] = 3`, `π³ = 3`, every
   decomposition of `K ⊗ K` and all integral bases of its factors satisfy
   `Σ_α v_3(disc L_α) = 16` (from `tOrdMix_normBasis_two` and `locDiscCu_normDiscr_valuation`,
   which rests on `locDiscCu_index`). `tOrdMix_cubic_exists`: such a decomposition with integral
   bases exists (`tOrdMix_exists_decomp_two`), so the check is not vacuous.
7. *Unconditional forms.* `tOrdMix_exists_decomp_two`: `K₁ ⊗ K₂` has a decomposition.
   `tOrdMix_muLog_bound_packet`: the bound with `max_i δ_i` with no decomposition supplied.

## The bound is a volume bound

The upper bound concerns `log [B : R]`, the sum of the elementary divisors of `R` in `B`. The
inclusion `p^{𝔡_{I*}} · B ⊆ R` of Proposition 1.1 (page 9) concerns the largest elementary
divisor. Through the log-volume the inclusion would give `−μ^log(R) ≤ 𝔡_{I*} log p =
(Σ_i δ_i − δ_*) log p` (the missing step is the scaling of Haar measure by `⊗ δ_i`, see
`IUT.Audit.TensorOrderIndexAllowance`); the bound proved here is half of that for `* = i₀`. The
volume bound does not give an inclusion `p^{c} · B ⊆ R` with `c = ½ (Σ_i δ_i − δ_*)`.

## Not proved

* For the cubic, the split `16 = 5 + 11` (the factor `K` and a degree six factor `K(ω)` with
  `v_3(disc K(ω)) = 11`), here; the value `16` itself is proved here for every decomposition.
  The split is proved in `IUT.PaperIV.LocalFields.LocalDiscriminantCubicSplit`, which imports
  this file: a decomposition `K ⊗ K ≅ K × L` with `[L : ℚ_3] = 6`, `ϖ ^ 6 = −3`
  (`locDiscCsEquiv`, with `K` and `L` in one universe), and `v_3(disc L) = 11`
  (`locDiscCs_split`; computed a second way by `locDiscCs_cross_check`).
* Nothing here identifies the normalization used by the hull step of IUT III Corollary 3.12, or
  says whether an allowance of IUT IV pays for the loss `−μ^log(R)`, here. The mean of the
  loss under the normalized weights of IUT III page 94, its bounds by levels and for a
  procession, the case of at most one factor with positive different order (`R_I = (R_I)^∼`),
  and the place of the loss in the proof of Proposition 1.4 (iii) (page 14) are in
  `IUT.PaperIII.Corollary312.WeightedPacketCost`.
-/

open MeasureTheory IUT.PaperIV.LocalFields IUT.Audit.TensorOrderIndex
  IUT.Audit.TensorOrderIndexMany IUT.Prerequisites.PadicVolume

namespace IUT.Audit.TensorOrderIndexMixed

/-! ## 1. Index and discriminants of two lattices -/

section Index

variable {p : ℕ} [hp : Fact p.Prime] {V : Type*} [CommRing V] [Algebra ℚ_[p] V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Index and discriminants**: for `ℚ_p`-bases `e₁`, `e₂` of a commutative `ℚ_p`-algebra with
`ℤ_p e₁ ⊆ ℤ_p e₂` and `disc e₂ ≠ 0`,
`[ℤ_p e₂ : ℤ_p e₁]² = p ^ (v_p(disc e₁) − v_p(disc e₂))`. -/
theorem tOrdMix_relIndex_sq (e₁ e₂ : Module.Basis ι ℚ_[p] V)
    (h : tOrdIdxLattice e₁ ≤ tOrdIdxLattice e₂) (hd : Algebra.discr ℚ_[p] e₂ ≠ 0) :
    ((tOrdIdxLattice e₁).relIndex (tOrdIdxLattice e₂) : ℝ) ^ 2 =
      (p : ℝ) ^ ((Algebra.discr ℚ_[p] e₁).valuation - (Algebra.discr ℚ_[p] e₂).valuation) := by
  have hdet : e₂.det e₁ ≠ 0 := (e₂.isUnit_det e₁).ne_zero
  have hch := tOrdIdx_discr_change e₁ e₂
  have hd1 : Algebra.discr ℚ_[p] e₁ ≠ 0 := by
    rw [hch]
    exact mul_ne_zero (pow_ne_zero _ hdet) hd
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hn := congrArg norm hch
  rw [norm_mul, norm_pow, Padic.norm_eq_zpow_neg_valuation hd1,
    Padic.norm_eq_zpow_neg_valuation hd] at hn
  rw [tOrdIdx_relIndex_eq e₁ e₂ h, inv_pow]
  have ht : ‖e₂.det e₁‖ ^ 2 = (p : ℝ) ^ (-(Algebra.discr ℚ_[p] e₁).valuation) /
      (p : ℝ) ^ (-(Algebra.discr ℚ_[p] e₂).valuation) := by
    rw [hn, mul_div_cancel_right₀ _ (zpow_pos hp0 _).ne']
  rw [ht, inv_div, ← zpow_sub₀ hp0.ne']
  congr 1
  ring

/-- **The same in valuations**: `2 · v_p([ℤ_p e₂ : ℤ_p e₁]) = v_p(disc e₁) − v_p(disc e₂)`, with
`v_p` of the index written `multiplicity p`. -/
theorem tOrdMix_two_mul_multiplicity (e₁ e₂ : Module.Basis ι ℚ_[p] V)
    (h : tOrdIdxLattice e₁ ≤ tOrdIdxLattice e₂) (hd : Algebra.discr ℚ_[p] e₂ ≠ 0) :
    2 * (multiplicity p ((tOrdIdxLattice e₁).relIndex (tOrdIdxLattice e₂)) : ℤ) =
      (Algebra.discr ℚ_[p] e₁).valuation - (Algebra.discr ℚ_[p] e₂).valuation := by
  have hsq := tOrdMix_relIndex_sq e₁ e₂ h hd
  have hI0 : (tOrdIdxLattice e₁).relIndex (tOrdIdxLattice e₂) ≠ 0 := by
    intro h0
    have h1 := tOrdIdx_relIndex_eq e₁ e₂ h
    have h2 : (0 : ℝ) < ‖e₂.det e₁‖⁻¹ :=
      inv_pos.2 (norm_pos_iff.2 (e₂.isUnit_det e₁).ne_zero)
    rw [h0, Nat.cast_zero] at h1
    exact (ne_of_lt h2) h1
  set I := (tOrdIdxLattice e₁).relIndex (tOrdIdxLattice e₂) with hI
  set E := (Algebra.discr ℚ_[p] e₁).valuation - (Algebra.discr ℚ_[p] e₂).valuation with hE
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hE0 : 0 ≤ E := by
    have h1 : (1 : ℝ) ≤ (I : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ I := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hI0
      nlinarith
    rw [hsq] at h1
    exact (one_le_zpow_iff_right₀ hp1).1 h1
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hE0
  rw [hm, zpow_natCast] at hsq
  have hnat : I ^ 2 = p ^ m := by exact_mod_cast hsq
  have hv := congrArg (multiplicity p) hnat
  rw [Nat.multiplicity_pow, Nat.multiplicity_prime_pow] at hv
  rw [hm, ← hv]
  push_cast
  ring

/-- `v_p` of a finite product of nonzero elements of `ℚ_p` is the sum of the valuations. -/
theorem tOrdMix_valuation_prod {α : Type*} (s : Finset α) (f : α → ℚ_[p])
    (hf : ∀ a ∈ s, f a ≠ 0) : (∏ a ∈ s, f a).valuation = ∑ a ∈ s, (f a).valuation := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Padic.valuation_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun x hx => hf x (Finset.mem_insert_of_mem hx)),
      ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]

end Index

/-! ## 2. A finite product of fields -/

section Product

variable {p : ℕ} [hp : Fact p.Prime] {J : Type*} [Fintype J] [DecidableEq J]
  (A : J → Type*) [∀ j, Field (A j)] [∀ j, Algebra ℚ_[p] (A j)]
  [∀ j, FiniteDimensional ℚ_[p] (A j)]
  {η : J → Type*} [∀ j, Fintype (η j)] [∀ j, DecidableEq (η j)]

omit [∀ j, FiniteDimensional ℚ_[p] (A j)] in
/-- **The trace of a finite product** of finite-dimensional `ℚ_p`-algebras is the sum of the
traces of the components (computed in the product basis of bases `c_j`). -/
theorem tOrdMix_trace_pi (c : ∀ j, Module.Basis (η j) ℚ_[p] (A j)) (w : ∀ j, A j) :
    Algebra.trace ℚ_[p] (∀ j, A j) w = ∑ j, Algebra.trace ℚ_[p] (A j) (w j) := by
  rw [Algebra.trace_eq_matrix_trace (Pi.basis c), Matrix.trace, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.trace_eq_matrix_trace (c j), Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, Pi.basis_apply, Pi.basis_repr,
    Pi.mul_apply, Pi.single_eq_same]

omit [∀ j, FiniteDimensional ℚ_[p] (A j)] in
/-- **The trace matrix of the product basis is block diagonal**, with blocks the trace matrices
of the `c_j`. -/
theorem tOrdMix_traceMatrix_pi (c : ∀ j, Module.Basis (η j) ℚ_[p] (A j)) :
    Algebra.traceMatrix ℚ_[p] (Pi.basis c) =
      Matrix.blockDiagonal' fun j => Algebra.traceMatrix ℚ_[p] (c j) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, tOrdMix_trace_pi A c,
    Pi.basis_apply, Pi.basis_apply]
  by_cases h : i = j
  · subst h
    rw [Matrix.blockDiagonal'_apply_eq, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      Finset.sum_eq_single i]
    · simp only [Pi.mul_apply, Pi.single_eq_same]
    · intro ρ _ hρ
      rw [Pi.mul_apply, Pi.single_eq_of_ne hρ, zero_mul, map_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [Pi.mul_apply]
    by_cases h1 : ρ = i
    · subst h1
      rw [Pi.single_eq_of_ne h, mul_zero, map_zero]
    · rw [Pi.single_eq_of_ne h1, zero_mul, map_zero]

omit [∀ j, DecidableEq (η j)] in
/-- **Determinant of a block diagonal matrix with blocks of different sizes**: the product of the
determinants of the blocks. -/
theorem tOrdMix_det_blockDiagonal' {R : Type*} [CommRing R] [∀ j, DecidableEq (η j)]
    (M : ∀ j, Matrix (η j) (η j) R) :
    (Matrix.blockDiagonal' M).det = ∏ j, (M j).det := by
  let : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
  rw [(Matrix.blockTriangular_blockDiagonal' M).det_fintype]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Matrix.det_reindex_self (Equiv.sigmaSubtype j)]
  congr 1
  ext k l
  show Matrix.blockDiagonal' M ⟨j, k⟩ ⟨j, l⟩ = M j k l
  exact Matrix.blockDiagonal'_apply_eq M j k l

omit [∀ j, FiniteDimensional ℚ_[p] (A j)] in
/-- **The discriminant of the product basis** is the product of the discriminants. -/
theorem tOrdMix_discr_pi (c : ∀ j, Module.Basis (η j) ℚ_[p] (A j)) :
    Algebra.discr ℚ_[p] (Pi.basis c) = ∏ j, Algebra.discr ℚ_[p] (c j) := by
  simp only [Algebra.discr_def, tOrdMix_traceMatrix_pi, tOrdMix_det_blockDiagonal']

omit [DecidableEq J] [∀ j, FiniteDimensional ℚ_[p] (A j)] [∀ j, Fintype (η j)]
  [∀ j, DecidableEq (η j)] in
/-- **The integral elements of a product of fields** are the lattice of the product basis of
integral bases `c_j`. -/
theorem tOrdMix_normalization_pi (c : ∀ j, Module.Basis (η j) ℚ_[p] (A j))
    (hc : ∀ j, tOrdIdxIntegralBasis p (c j)) :
    packetNormalizationSet p (∀ j, A j) = (tOrdIdxLattice (Pi.basis c) : Set (∀ j, A j)) := by
  ext x
  rw [SetLike.mem_coe, tOrdIdx_mem_lattice]
  change padicVolIntegral p x ↔ _
  rw [volBridge_padicVolIntegral_pi p A x]
  constructor
  · rintro h ⟨j, k⟩
    rw [Pi.basis_repr]
    exact (hc j _).1 (h j) k
  · intro h j
    refine (hc j _).2 fun k => ?_
    have := h ⟨j, k⟩
    rwa [Pi.basis_repr] at this

variable {W : Type*} [CommRing W] [Algebra ℚ_[p] W]

/-- The basis of `W` that a decomposition `e : W ≃ Π_j A_j` sends to the product basis of the
`c_j`. -/
noncomputable def tOrdMixNormBasis (e : W ≃ₐ[ℚ_[p]] ∀ j, A j)
    (c : ∀ j, Module.Basis (η j) ℚ_[p] (A j)) : Module.Basis (Σ j, η j) ℚ_[p] W :=
  (Pi.basis c).map e.symm.toLinearEquiv

omit [DecidableEq J] [∀ j, FiniteDimensional ℚ_[p] (A j)] [∀ j, Fintype (η j)]
  [∀ j, DecidableEq (η j)] in
/-- Coordinates in `tOrdMixNormBasis`: the `c_j`-coordinates of the components of `e z`. -/
theorem tOrdMixNormBasis_repr (e : W ≃ₐ[ℚ_[p]] ∀ j, A j)
    (c : ∀ j, Module.Basis (η j) ℚ_[p] (A j)) (z : W) (x : Σ j, η j) :
    (tOrdMixNormBasis A e c).repr z x = (c x.1).repr (e z x.1) x.2 := by
  simp [tOrdMixNormBasis, Module.Basis.map_repr]

omit [DecidableEq J] [∀ j, FiniteDimensional ℚ_[p] (A j)] [∀ j, Fintype (η j)]
  [∀ j, DecidableEq (η j)] in
/-- **`(R_E)^∼` in any decomposition** (IUT IV page 13: the decomposition into finite
extensions): for every `ℚ_p`-algebra isomorphism `e : W ≃ Π_j A_j` onto a finite product of
fields and integral bases `c_j`, the elements of `W` integral over `ℤ_p` are the `ℤ_p`-span of
`tOrdMixNormBasis A e c`. -/
theorem tOrdMix_normalization_eq (e : W ≃ₐ[ℚ_[p]] ∀ j, A j)
    (c : ∀ j, Module.Basis (η j) ℚ_[p] (A j)) (hc : ∀ j, tOrdIdxIntegralBasis p (c j)) :
    packetNormalizationSet p W = (tOrdIdxLattice (tOrdMixNormBasis A e c) : Set W) := by
  ext z
  have h1 : z ∈ packetNormalizationSet p W ↔ e z ∈ packetNormalizationSet p (∀ j, A j) := by
    constructor
    · intro h
      exact padicVolIntegral_map p e.toAlgHom h
    · intro h
      have h2 := padicVolIntegral_map p e.symm.toAlgHom h
      have h3 : (e.symm.toAlgHom : _ → _) (e z) = z := e.symm_apply_apply z
      rw [h3] at h2
      exact h2
  rw [h1, tOrdMix_normalization_pi A c hc, SetLike.mem_coe, SetLike.mem_coe, tOrdIdx_mem_lattice,
    tOrdIdx_mem_lattice]
  simp only [Pi.basis_repr, tOrdMixNormBasis_repr]

omit [∀ j, FiniteDimensional ℚ_[p] (A j)] in
/-- **The discriminant of `tOrdMixNormBasis`** is `∏_j disc c_j`. -/
theorem tOrdMix_discr_normBasis (e : W ≃ₐ[ℚ_[p]] ∀ j, A j)
    (c : ∀ j, Module.Basis (η j) ℚ_[p] (A j)) :
    Algebra.discr ℚ_[p] (tOrdMixNormBasis A e c) = ∏ j, Algebra.discr ℚ_[p] (c j) := by
  rw [← tOrdMix_discr_pi A c, Algebra.discr_eq_discr_of_algEquiv (Pi.basis c) e.symm]
  congr 1

omit [DecidableEq J] in
/-- `∏_j disc c_j ≠ 0`. -/
theorem tOrdMix_prod_discr_ne_zero (c : ∀ j, Module.Basis (η j) ℚ_[p] (A j)) :
    ∏ j, Algebra.discr ℚ_[p] (c j) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => Algebra.discr_not_zero_of_basis ℚ_[p] (c j)

end Product

/-! ## 3. Two factors -/

section Two

variable {p : ℕ} [hp : Fact p.Prime] {K₁ K₂ : Type*} [Field K₁] [Field K₂] [Algebra ℚ_[p] K₁]
  [Algebra ℚ_[p] K₂] [FiniteDimensional ℚ_[p] K₁] [FiniteDimensional ℚ_[p] K₂]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {J : Type*} [Fintype J] [DecidableEq J]
  (A : J → Type*) [∀ j, Field (A j)] [∀ j, Algebra ℚ_[p] (A j)]
  [∀ j, FiniteDimensional ℚ_[p] (A j)]
  {η : J → Type*} [∀ j, Fintype (η j)] [∀ j, DecidableEq (η j)]

omit [FiniteDimensional ℚ_[p] K₁] [FiniteDimensional ℚ_[p] K₂]
  [∀ j, FiniteDimensional ℚ_[p] (A j)] in
/-- **`(R_E)^∼` for two factors, from a decomposition**: for any decomposition
`e : K₁ ⊗ K₂ ≃ Π_α L_α` and integral bases `c_α`, `(R_E)^∼` is the `ℤ_p`-span of a basis `n`
indexed by `ι × κ` with `disc n = ∏_α disc c_α`. -/
theorem tOrdMix_normBasis_two (b : Module.Basis ι ℚ_[p] K₁) (c : Module.Basis κ ℚ_[p] K₂)
    (e : TensorProduct ℚ_[p] K₁ K₂ ≃ₐ[ℚ_[p]] ∀ j, A j)
    (cA : ∀ j, Module.Basis (η j) ℚ_[p] (A j)) (hcA : ∀ j, tOrdIdxIntegralBasis p (cA j)) :
    ∃ n : Module.Basis (ι × κ) ℚ_[p] (TensorProduct ℚ_[p] K₁ K₂),
      (tensorIdxNormRing p K₁ K₂).toAddSubgroup = tOrdIdxLattice n ∧
      Algebra.discr ℚ_[p] n = ∏ j, Algebra.discr ℚ_[p] (cA j) := by
  classical
  have hcard : Fintype.card (Σ j, η j) = Fintype.card (ι × κ) := by
    rw [← Module.finrank_eq_card_basis (tOrdMixNormBasis A e cA),
      ← Module.finrank_eq_card_basis (b.tensorProduct c)]
  refine ⟨(tOrdMixNormBasis A e cA).reindex (Fintype.equivOfCardEq hcard), ?_, ?_⟩
  · rw [tOrdMany_lattice_reindex p]
    apply SetLike.coe_injective
    exact tOrdMix_normalization_eq A e cA hcA
  · rw [Module.Basis.coe_reindex, Algebra.discr_reindex, tOrdMix_discr_normBasis]

/-- **The index formula for two factors with the components named**: for any finite extensions
`K₁`, `K₂` of `ℚ_p` with integral bases `b`, `c` (degrees `d₁ = |ι|`, `d₂ = |κ|`), any
decomposition `e : K₁ ⊗ K₂ ≃ Π_α L_α` into finite extensions and any integral bases `c_α`,
`2 v_p([(R_E)^∼ : R_E]) = d₂ v_p(disc b) + d₁ v_p(disc c) − Σ_α v_p(disc c_α)`. -/
theorem tOrdMix_index_two (b : Module.Basis ι ℚ_[p] K₁) (c : Module.Basis κ ℚ_[p] K₂)
    (hb : tOrdIdxIntegralBasis p b) (hc : tOrdIdxIntegralBasis p c)
    (e : TensorProduct ℚ_[p] K₁ K₂ ≃ₐ[ℚ_[p]] ∀ j, A j)
    (cA : ∀ j, Module.Basis (η j) ℚ_[p] (A j)) (hcA : ∀ j, tOrdIdxIntegralBasis p (cA j)) :
    2 * (multiplicity p ((tensorIdxRing p K₁ K₂).toAddSubgroup.relIndex
        (tensorIdxNormRing p K₁ K₂).toAddSubgroup) : ℤ) =
      Fintype.card κ * (Algebra.discr ℚ_[p] b).valuation +
        Fintype.card ι * (Algebra.discr ℚ_[p] c).valuation -
          ∑ j, (Algebra.discr ℚ_[p] (cA j)).valuation := by
  obtain ⟨n, hn, hd⟩ := tOrdMix_normBasis_two A b c e cA hcA
  rw [locDisc_index_valuation b c hb hc n hn, hd,
    tOrdMix_valuation_prod _ _ fun j _ => Algebra.discr_not_zero_of_basis ℚ_[p] (cA j)]

end Two

/-! ## 4. The discriminant of a tensor basis of unequal factors -/

section TensorDisc

variable (p : ℕ) [hp : Fact p.Prime]

/-- **The discriminant of a tensor basis, unequal factors**: for a finite family of finite
extensions `K_i` of `ℚ_p` with bases `b_i` (`d_i = |b_i|`), the tensor basis `⊗_i b_i` of
`⊗_i K_i` has discriminant `∏_i disc(b_i) ^ (∏_{j ≠ i} d_j)`. By induction on `|I| = m`, through
the split `⊗_I K ≅ K_s ⊗ (⊗_{I ∖ {s}} K)` and the two-factor `tOrdIdx_discr_tensor`. -/
theorem tOrdMix_discr_tensor (m : ℕ) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (K : ι → Type) [∀ i, Field (K i)]
      [∀ i, Algebra ℚ_[p] (K i)] [∀ i, FiniteDimensional ℚ_[p] (K i)] (κ : ι → Type)
      [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
      (b : ∀ i, Module.Basis (κ i) ℚ_[p] (K i)), Fintype.card ι = m →
      Algebra.discr ℚ_[p] (Basis.piTensorProduct b) =
        ∏ i, Algebra.discr ℚ_[p] (b i) ^ (∏ j ∈ Finset.univ.erase i, Fintype.card (κ j)) := by
  induction m with
  | zero =>
    intro ι _ _ K _ _ _ κ _ _ b hι
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hι
    have : Unique (∀ i, κ i) := Pi.uniqueOfIsEmpty _
    rw [Finset.univ_eq_empty, Finset.prod_empty, Algebra.discr_def, Matrix.det_unique,
      Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    have h1 : (Basis.piTensorProduct b) default = 1 := by
      rw [Basis.piTensorProduct_apply, PiTensorProduct.one_def]
      congr 1
      funext i
      exact isEmptyElim i
    rw [h1, mul_one, ← map_one (algebraMap ℚ_[p] (PiTensorProduct ℚ_[p] K)),
      Algebra.trace_algebraMap, packet_finrank p K]
    simp
  | succ m ih =>
    intro ι _ _ K _ _ _ κ _ _ b hι
    obtain ⟨s⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    have hι' : Fintype.card {i // i ≠ s} = m := by
      have := tOrdMany_card_eq s
      omega
    have hcpos : ∀ i, 0 < Fintype.card (κ i) := fun i =>
      Fintype.card_pos_iff.2 (b i).index_nonempty
    have hcomp : (Basis.piTensorProduct b) ∘ (Equiv.piSplitAt s κ).symm =
        AlgEquiv.ofBijective _ (tdMany_splitMap_bijective p K s) ∘
          ((b s).tensorProduct (Basis.piTensorProduct fun i : {i // i ≠ s} => b i)) := by
      funext ⟨k, j⟩
      simp only [Function.comp_apply, Module.Basis.tensorProduct_apply,
        Basis.piTensorProduct_apply]
      rw [AlgEquiv.ofBijective_apply, tdMany_splitMap_tmul]
      congr 1
      funext i
      by_cases h : i = s
      · subst h
        simp
      · simp [h]
    have h1 := Algebra.discr_reindex ℚ_[p] (Basis.piTensorProduct b) (Equiv.piSplitAt s κ)
    rw [← h1, hcomp, ← Algebra.discr_eq_discr_of_algEquiv, tOrdIdx_discr_tensor,
      ih {i // i ≠ s} (fun i => K i) (fun i => κ i) (fun i => b i) hι', Fintype.card_pi,
      Fintype.prod_eq_mul_prod_subtype_ne _ s, ← Finset.prod_pow]
    congr 1
    · congr 1
      apply Nat.eq_of_mul_eq_mul_left (hcpos s)
      rw [← Fintype.prod_eq_mul_prod_subtype_ne (fun j => Fintype.card (κ j)) s,
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ s), mul_comm]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul]
      congr 1
      apply Nat.eq_of_mul_eq_mul_right (hcpos i)
      rw [Finset.prod_erase_mul _ _ (Finset.mem_univ (i : ι)), mul_right_comm,
        Finset.prod_erase_mul _ (fun j : {j // j ≠ s} => Fintype.card (κ j)) (Finset.mem_univ i),
        Fintype.prod_eq_mul_prod_subtype_ne (fun j => Fintype.card (κ j)) s, mul_comm]

end TensorDisc

/-! ## 5. Unequal factors, any finite number -/

section Many

variable (p : ℕ) [hp : Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  (K : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra ℚ_[p] (K i)]
  [∀ i, FiniteDimensional ℚ_[p] (K i)]
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

omit [∀ i, FiniteDimensional ℚ_[p] (K i)] [∀ i, DecidableEq (κ i)] in
/-- **`R_I` is the lattice of the tensor basis, unequal factors**: for integral bases `b_i` of the
`K_i`, `R_I` (`tdManyIntegers`) is the `ℤ_p`-span of the `⊗_i b_i(j_i)`. -/
theorem tOrdMix_integers_eq_lattice [Nonempty ι] (b : ∀ i, Module.Basis (κ i) ℚ_[p] (K i))
    (hb : ∀ i, tOrdIdxIntegralBasis p (b i)) :
    tdManyIntegers p K = (tOrdIdxLattice (Basis.piTensorProduct b) : Set _) := by
  obtain ⟨s⟩ := ‹Nonempty ι›
  apply Set.Subset.antisymm
  · intro z hz
    have hgen : {w | ∃ x : ∀ i, K i, (∀ i, padicVolIntegral p (x i)) ∧
        w = PiTensorProduct.tprod ℚ_[p] x} ⊆
        ((tOrdIdxLattice (Basis.piTensorProduct b)).toAddSubmonoid : Set _) := by
      rintro _ ⟨x, hx, rfl⟩
      refine (tOrdIdx_mem_lattice _ _).2 fun j => ?_
      rw [Basis.piTensorProduct_repr_tprod_apply, norm_prod]
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => (hb i (x i)).1 (hx i) (j i)
    exact (AddSubmonoid.closure_le.mpr hgen) hz
  · intro z hz
    rw [SetLike.mem_coe, tOrdIdx_mem_lattice] at hz
    rw [← (Basis.piTensorProduct b).sum_repr z]
    unfold tdManyIntegers
    rw [SetLike.mem_coe]
    refine sum_mem fun j _ => AddSubmonoid.subset_closure ?_
    set r := (Basis.piTensorProduct b).repr z j
    refine ⟨Function.update (fun i => b i (j i)) s (r • (fun i => b i (j i)) s), fun i => ?_, ?_⟩
    · by_cases h : i = s
      · subst h
        rw [Function.update_self]
        exact tOrdMany_smul_integral p (hz j) (tOrdIdxIntegralBasis_mem (hb i) _)
      · rw [Function.update_of_ne h]
        exact tOrdIdxIntegralBasis_mem (hb i) (j i)
    · rw [Basis.piTensorProduct_apply, MultilinearMap.map_update_smul, Function.update_eq_self]
      rfl

variable {J : Type*} [Fintype J] [DecidableEq J]
  (A : J → Type*) [∀ j, Field (A j)] [∀ j, Algebra ℚ_[p] (A j)]
  [∀ j, FiniteDimensional ℚ_[p] (A j)]
  {η : J → Type*} [∀ j, Fintype (η j)] [∀ j, DecidableEq (η j)]

omit [∀ i, FiniteDimensional ℚ_[p] (K i)] [∀ j, FiniteDimensional ℚ_[p] (A j)] in
/-- **The two lattices with their discriminants, unequal factors**: `R_I` is the lattice of the
tensor basis `⊗_i b_i`, and for every decomposition `e` and integral bases `c_j` of its factors,
`(R_I)^∼` is the lattice of a basis `N` with the same index set and `disc N = ∏_j disc c_j`. -/
theorem tOrdMix_lattices_many (s : ι) (b : ∀ i, Module.Basis (κ i) ℚ_[p] (K i))
    (hb : ∀ i, tOrdIdxIntegralBasis p (b i)) (e : PiTensorProduct ℚ_[p] K ≃ₐ[ℚ_[p]] ∀ j, A j)
    (c : ∀ j, Module.Basis (η j) ℚ_[p] (A j)) (hc : ∀ j, tOrdIdxIntegralBasis p (c j)) :
    ∃ N : Module.Basis (∀ i, κ i) ℚ_[p] (PiTensorProduct ℚ_[p] K),
      tOrdManyRingGrp p K s = tOrdIdxLattice (Basis.piTensorProduct b) ∧
      tOrdManyNormGrp p (PiTensorProduct ℚ_[p] K) = tOrdIdxLattice N ∧
      Algebra.discr ℚ_[p] N = ∏ j, Algebra.discr ℚ_[p] (c j) := by
  have hcard : Fintype.card (Σ j, η j) = Fintype.card (∀ i, κ i) := by
    rw [← Module.finrank_eq_card_basis (tOrdMixNormBasis A e c),
      ← Module.finrank_eq_card_basis (Basis.piTensorProduct b)]
  refine ⟨(tOrdMixNormBasis A e c).reindex (Fintype.equivOfCardEq hcard), ?_, ?_, ?_⟩
  · have : Nonempty ι := ⟨s⟩
    exact SetLike.coe_injective (tOrdMix_integers_eq_lattice p K b hb)
  · apply SetLike.coe_injective
    rw [tOrdMany_lattice_reindex p]
    exact tOrdMix_normalization_eq A e c hc
  · rw [Module.Basis.coe_reindex, Algebra.discr_reindex, tOrdMix_discr_normBasis]

omit [∀ i, FiniteDimensional ℚ_[p] (K i)] in
/-- **The index, unequal factors, square form**: with `R_I`, `(R_I)^∼`, `e` and `c_j` as in
`tOrdMix_lattices_many`, `[(R_I)^∼ : R_I]² = p ^ (v_p(disc ⊗_i b_i) − Σ_j v_p(disc c_j))`. -/
theorem tOrdMix_relIndex_sq_many (s : ι) (b : ∀ i, Module.Basis (κ i) ℚ_[p] (K i))
    (hb : ∀ i, tOrdIdxIntegralBasis p (b i)) (e : PiTensorProduct ℚ_[p] K ≃ₐ[ℚ_[p]] ∀ j, A j)
    (c : ∀ j, Module.Basis (η j) ℚ_[p] (A j)) (hc : ∀ j, tOrdIdxIntegralBasis p (c j)) :
    (((tOrdManyRingGrp p K s).relIndex (tOrdManyNormGrp p (PiTensorProduct ℚ_[p] K)) : ℝ)) ^ 2 =
      (p : ℝ) ^ ((Algebra.discr ℚ_[p] (Basis.piTensorProduct b)).valuation -
        ∑ j, (Algebra.discr ℚ_[p] (c j)).valuation) := by
  obtain ⟨N, hR, hN, hdN⟩ := tOrdMix_lattices_many p K A s b hb e c hc
  have hle : tOrdIdxLattice (Basis.piTensorProduct b) ≤ tOrdIdxLattice N := by
    rw [← hR, ← hN]
    exact fun z hz => tdMany_integers_subset p K hz
  have hd : Algebra.discr ℚ_[p] N ≠ 0 := by
    rw [hdN]
    exact tOrdMix_prod_discr_ne_zero A c
  rw [hR, hN, tOrdMix_relIndex_sq _ _ hle hd, hdN,
    tOrdMix_valuation_prod _ _ fun j _ => Algebra.discr_not_zero_of_basis ℚ_[p] (c j)]

/-- `v_p(disc ⊗_i b_i) = Σ_i (D/d_i) · v_p(disc b_i)` with `D = ∏_i d_i`, `d_i = [K_i : ℚ_p]`. -/
theorem tOrdMix_valuation_tensor (b : ∀ i, Module.Basis (κ i) ℚ_[p] (K i)) :
    ((Algebra.discr ℚ_[p] (Basis.piTensorProduct b)).valuation : ℝ) =
      ∑ i, ((∏ k, (Module.finrank ℚ_[p] (K k) : ℝ)) / Module.finrank ℚ_[p] (K i)) *
        (Algebra.discr ℚ_[p] (b i)).valuation := by
  rw [tOrdMix_discr_tensor p (Fintype.card ι) ι K κ b rfl,
    tOrdMix_valuation_prod _ _ fun i _ =>
      pow_ne_zero _ (Algebra.discr_not_zero_of_basis ℚ_[p] (b i))]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Padic.valuation_pow]
  push_cast
  congr 1
  have hd : ∀ k, (Module.finrank ℚ_[p] (K k) : ℝ) = Fintype.card (κ k) := fun k => by
    rw [Module.finrank_eq_card_basis (b k)]
  have hpos : (0 : ℝ) < Fintype.card (κ i) := by
    exact_mod_cast Fintype.card_pos_iff.2 (b i).index_nonempty
  simp only [hd]
  rw [eq_div_iff hpos.ne']
  exact_mod_cast Finset.prod_erase_mul _ (fun k => Fintype.card (κ k)) (Finset.mem_univ i)

/-- **The index formula, unequal factors** (in valuations): for a nonempty finite family of
finite extensions `K_i` of `ℚ_p` (degrees `d_i`, `D = ∏_i d_i`) with integral bases `b_i`, any
decomposition `e : ⊗_i K_i ≃ Π_α L_α` into finite extensions and any integral bases `c_α`,
`2 v_p([(R_I)^∼ : R_I]) = Σ_i (D/d_i) v_p(disc K_i) − Σ_α v_p(disc L_α)`. -/
theorem tOrdMix_index_many (s : ι) (b : ∀ i, Module.Basis (κ i) ℚ_[p] (K i))
    (hb : ∀ i, tOrdIdxIntegralBasis p (b i)) (e : PiTensorProduct ℚ_[p] K ≃ₐ[ℚ_[p]] ∀ j, A j)
    (c : ∀ j, Module.Basis (η j) ℚ_[p] (A j)) (hc : ∀ j, tOrdIdxIntegralBasis p (c j)) :
    2 * (multiplicity p ((tOrdManyRingGrp p K s).relIndex
        (tOrdManyNormGrp p (PiTensorProduct ℚ_[p] K))) : ℝ) =
      ∑ i, ((∏ k, (Module.finrank ℚ_[p] (K k) : ℝ)) / Module.finrank ℚ_[p] (K i)) *
          (Algebra.discr ℚ_[p] (b i)).valuation -
        ∑ j, ((Algebra.discr ℚ_[p] (c j)).valuation : ℝ) := by
  obtain ⟨N, hR, hN, hdN⟩ := tOrdMix_lattices_many p K A s b hb e c hc
  have hle : tOrdIdxLattice (Basis.piTensorProduct b) ≤ tOrdIdxLattice N := by
    rw [← hR, ← hN]
    exact fun z hz => tdMany_integers_subset p K hz
  have hd : Algebra.discr ℚ_[p] N ≠ 0 := by
    rw [hdN]
    exact tOrdMix_prod_discr_ne_zero A c
  have h := tOrdMix_two_mul_multiplicity _ _ hle hd
  rw [← hR, ← hN, hdN,
    tOrdMix_valuation_prod _ _ fun j _ => Algebra.discr_not_zero_of_basis ℚ_[p] (c j)] at h
  obtain ⟨m, hm⟩ : ∃ m, multiplicity p ((tOrdManyRingGrp p K s).relIndex
      (tOrdManyNormGrp p (PiTensorProduct ℚ_[p] K))) = m := ⟨_, rfl⟩
  rw [hm] at h ⊢
  have h' := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at h'
  rw [h', tOrdMix_valuation_tensor p K b]

/-- **The normalized log-volume, unequal factors**: with the library's normalized log-volume on
the packet (`padicPacketMuLog`, normalized at `(R_I)^∼` and divided by the degree
`D = ∏_i d_i`), for every decomposition `e` and integral bases `c_α`,
`μ^log(R_I) = −½ (Σ_i δ_i − (Σ_α v_p(disc L_α))/D) log p` with `δ_i = v_p(disc K_i)/d_i`.
Since `Σ_α v_p(disc L_α)/D = Σ_α (d_α/D) δ_α`, this is `−½ (Σ_i δ_i − Σ_α (d_α/D) δ_α) log p`. -/
theorem tOrdMix_muLog_many
    [MeasurableSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p])]
    [BorelSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p])]
    (μ : Measure (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p]))
    [μ.IsAddHaarMeasure] (s : ι) (b : ∀ i, Module.Basis (κ i) ℚ_[p] (K i))
    (hb : ∀ i, tOrdIdxIntegralBasis p (b i)) (e : PiTensorProduct ℚ_[p] K ≃ₐ[ℚ_[p]] ∀ j, A j)
    (c : ∀ j, Module.Basis (η j) ℚ_[p] (A j)) (hc : ∀ j, tOrdIdxIntegralBasis p (c j)) :
    padicPacketMuLog p (PiTensorProduct ℚ_[p] K) μ
        (packetNormalizationSet p (PiTensorProduct ℚ_[p] K)) (tdManyIntegers p K) =
      -(1 / 2) * (∑ i, ((Algebra.discr ℚ_[p] (b i)).valuation : ℝ) / Module.finrank ℚ_[p] (K i) -
        (∑ j, ((Algebra.discr ℚ_[p] (c j)).valuation : ℝ)) /
          ∏ k, (Module.finrank ℚ_[p] (K k) : ℝ)) * Real.log p := by
  obtain ⟨N, hR, hN, -⟩ := tOrdMix_lattices_many p K A s b hb e c hc
  have hle : tOrdIdxLattice (Basis.piTensorProduct b) ≤ tOrdIdxLattice N := by
    rw [← hR, ← hN]
    exact fun z hz => tdMany_integers_subset p K hz
  have hsq := tOrdMix_relIndex_sq_many p K A s b hb e c hc
  rw [hR, hN] at hsq
  rw [← tOrdManyRingGrp_coe p K s, ← tOrdManyNormGrp_coe, hR, hN,
    tOrdMany_muLog_lattice p μ _ _ hle, packet_finrank p K]
  set x : ℝ := ((tOrdIdxLattice (Basis.piTensorProduct b)).relIndex (tOrdIdxLattice N) : ℝ)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hxpos : 0 < x := by
    rcases (Nat.cast_nonneg _ : (0 : ℝ) ≤ x).lt_or_eq with h | h
    · exact h
    · exfalso
      have : (0 : ℝ) < (p : ℝ) ^ ((Algebra.discr ℚ_[p] (Basis.piTensorProduct b)).valuation -
          ∑ j, (Algebra.discr ℚ_[p] (c j)).valuation) := zpow_pos hp0 _
      have hx0 : x = 0 := h.symm
      rw [hsq.symm, hx0] at this
      norm_num at this
  have hl := congrArg Real.log hsq
  rw [Real.log_pow, Real.log_zpow] at hl
  push_cast at hl
  rw [tOrdMix_valuation_tensor p K b] at hl
  set D : ℝ := ∏ k, (Module.finrank ℚ_[p] (K k) : ℝ) with hDdef
  have hD : 0 < D := Finset.prod_pos fun k _ => by exact_mod_cast Module.finrank_pos
  have hsum : ∑ i, D / Module.finrank ℚ_[p] (K i) *
      ((Algebra.discr ℚ_[p] (b i)).valuation : ℝ) =
      D * ∑ i, ((Algebra.discr ℚ_[p] (b i)).valuation : ℝ) / Module.finrank ℚ_[p] (K i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum] at hl
  have hlx : Real.log x = (D * ∑ i, ((Algebra.discr ℚ_[p] (b i)).valuation : ℝ) /
      Module.finrank ℚ_[p] (K i) - ∑ j, ((Algebra.discr ℚ_[p] (c j)).valuation : ℝ)) *
        Real.log p / 2 := by
    linarith
  push_cast
  rw [← hDdef, hlx]
  field_simp

end Many

/-! ## 6. The bound -/

section Bound

variable {p : ℕ} [hp : Fact p.Prime]

/-- **`δ` does not decrease along a field map**: for finite extensions `K`, `L` of `ℚ_p`, a
`ℚ_p`-algebra map `K → L` and integral bases `b`, `c`,
`v_p(disc b)/[K : ℚ_p] ≤ v_p(disc c)/[L : ℚ_p]`, that is `𝔡_K ≤ 𝔡_L` (from the tower formula
`towerProp1_3i_ge`, IUT IV Proposition 1.3 (i), and `e_{L/K} ≥ 1`). -/
theorem tOrdMix_discOrder_le {K L : Type*} [Field K] [Field L] [Algebra ℚ_[p] K]
    [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] L]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (φ : K →ₐ[ℚ_[p]] L) (b : Module.Basis ι ℚ_[p] K) (hb : tOrdIdxIntegralBasis p b)
    (c : Module.Basis κ ℚ_[p] L) (hc : tOrdIdxIntegralBasis p c) :
    ((Algebra.discr ℚ_[p] b).valuation : ℝ) / Module.finrank ℚ_[p] K ≤
      ((Algebra.discr ℚ_[p] c).valuation : ℝ) / Module.finrank ℚ_[p] L := by
  let : Algebra ℤ_[p] K := ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra ℤ_[p] L := ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra K L := φ.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] K L := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have := padicBridge_isLocalRing p K
  have := padicBridge_isLocalRing p L
  have := padicBridge_maximalIdeal_liesOver p K
  have := padicBridge_maximalIdeal_liesOver p L
  let := isDedekindDomain_ringOfIntegers_padic p K
  let := isDedekindDomain_ringOfIntegers_padic p L
  let := isTorsionFree_ringOfIntegers_padic p K
  let := isTorsionFree_ringOfIntegers_padic p L
  have hK := locDisc_valuation_discr (IsLocalRing.maximalIdeal (integralClosure ℤ_[p] K)) b hb
  have hL := locDisc_valuation_discr (IsLocalRing.maximalIdeal (integralClosure ℤ_[p] L)) c hc
  have ht := towerProp1_3i_ge p K L (IsLocalRing.maximalIdeal (integralClosure ℤ_[p] K))
    (IsLocalRing.maximalIdeal (integralClosure ℤ_[p] L))
  have hmul := towerRamificationIdx_eq_mul p K L
    (IsLocalRing.maximalIdeal (integralClosure ℤ_[p] K))
    (IsLocalRing.maximalIdeal (integralClosure ℤ_[p] L))
  let := towerAlgebra p K L
  have heL : 0 < (IsLocalRing.maximalIdeal (integralClosure ℤ_[p] L)).ramificationIdx ℤ_[p] :=
    ramificationIdx_pos_of_liesOver (IsDiscreteValuationRing.not_a_field ℤ_[p]) _
  have hrel : (1 : ℝ) ≤ ((IsLocalRing.maximalIdeal (integralClosure ℤ_[p] L)).ramificationIdx
      (integralClosure ℤ_[p] K) : ℝ) := by
    rw [hmul] at heL
    exact_mod_cast Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at heL; exact lt_irrefl 0 heL
  have h0 : 0 ≤ (((IsLocalRing.maximalIdeal (integralClosure ℤ_[p] L)).ramificationIdx
      (integralClosure ℤ_[p] K) : ℝ) - 1) /
        (IsLocalRing.maximalIdeal (integralClosure ℤ_[p] L)).ramificationIdx ℤ_[p] :=
    div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hdK : (0 : ℝ) < Module.finrank ℚ_[p] K := by exact_mod_cast Module.finrank_pos
  have hdL : (0 : ℝ) < Module.finrank ℚ_[p] L := by exact_mod_cast Module.finrank_pos
  rw [hK, hL, mul_div_cancel_left₀ _ hdK.ne', mul_div_cancel_left₀ _ hdL.ne']
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ι → Type} [∀ i, Field (K i)] [∀ i, Algebra ℚ_[p] (K i)]
  [∀ i, FiniteDimensional ℚ_[p] (K i)]
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {J : Type*} [Fintype J] [DecidableEq J]
  {A : J → Type*} [∀ j, Field (A j)] [∀ j, Algebra ℚ_[p] (A j)]
  [∀ j, FiniteDimensional ℚ_[p] (A j)]
  {η : J → Type*} [∀ j, Fintype (η j)] [∀ j, DecidableEq (η j)]

/-- **The bound, unequal factors**: for every `i₀` and every decomposition `e` with integral
bases `c_α`, `0 ≤ −μ^log(R_I) ≤ ½ (Σ_i δ_i − δ_{i₀}) log p`, `δ_i = v_p(disc K_i)/d_i`. The
upper bound uses `δ_α ≥ δ_{i₀}` for each factor map `K_{i₀} → ⊗_i K_i → L_α`
(`tOrdMix_discOrder_le`) and `Σ_α d_α = D`. -/
theorem tOrdMix_muLog_bound
    [MeasurableSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p])]
    [BorelSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p])]
    (μ : Measure (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p]))
    [μ.IsAddHaarMeasure] (i₀ : ι) (b : ∀ i, Module.Basis (κ i) ℚ_[p] (K i))
    (hb : ∀ i, tOrdIdxIntegralBasis p (b i)) (e : PiTensorProduct ℚ_[p] K ≃ₐ[ℚ_[p]] ∀ j, A j)
    (c : ∀ j, Module.Basis (η j) ℚ_[p] (A j)) (hc : ∀ j, tOrdIdxIntegralBasis p (c j)) :
    0 ≤ -padicPacketMuLog p (PiTensorProduct ℚ_[p] K) μ
        (packetNormalizationSet p (PiTensorProduct ℚ_[p] K)) (tdManyIntegers p K) ∧
    -padicPacketMuLog p (PiTensorProduct ℚ_[p] K) μ
        (packetNormalizationSet p (PiTensorProduct ℚ_[p] K)) (tdManyIntegers p K) ≤
      (1 / 2) * (∑ i, ((Algebra.discr ℚ_[p] (b i)).valuation : ℝ) /
          Module.finrank ℚ_[p] (K i) -
        ((Algebra.discr ℚ_[p] (b i₀)).valuation : ℝ) / Module.finrank ℚ_[p] (K i₀)) *
          Real.log p := by
  rw [tOrdMix_muLog_many p K A μ i₀ b hb e c hc]
  set S := ∑ i, ((Algebra.discr ℚ_[p] (b i)).valuation : ℝ) / Module.finrank ℚ_[p] (K i)
  set T := ∑ j, ((Algebra.discr ℚ_[p] (c j)).valuation : ℝ)
  set D : ℝ := ∏ k, (Module.finrank ℚ_[p] (K k) : ℝ) with hDdef
  set δ₀ := ((Algebra.discr ℚ_[p] (b i₀)).valuation : ℝ) / Module.finrank ℚ_[p] (K i₀)
  have hD : 0 < D := Finset.prod_pos fun k _ => by exact_mod_cast Module.finrank_pos
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.out.one_lt)
  -- the lower bound: the index is at least `1`
  have hidx := tOrdMix_index_many p K A i₀ b hb e c hc
  have hsum : ∑ i, D / Module.finrank ℚ_[p] (K i) *
      ((Algebra.discr ℚ_[p] (b i)).valuation : ℝ) = D * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum] at hidx
  have hm : (0 : ℝ) ≤ 2 * (multiplicity p ((tOrdManyRingGrp p K i₀).relIndex
      (tOrdManyNormGrp p (PiTensorProduct ℚ_[p] K))) : ℝ) := by positivity
  have hST : T / D ≤ S := by
    rw [div_le_iff₀ hD]
    linarith
  -- the upper bound: `δ_α ≥ δ_{i₀}` and `Σ_α d_α = D`
  have hfin : (∑ j, Module.finrank ℚ_[p] (A j) : ℕ) = ∏ k, Module.finrank ℚ_[p] (K k) := by
    rw [← Module.finrank_pi_fintype, ← packet_finrank p K]
    exact e.toLinearEquiv.finrank_eq.symm
  have hfinR : (∑ j, (Module.finrank ℚ_[p] (A j) : ℝ)) = D := by
    rw [hDdef]
    exact_mod_cast hfin
  have hj : ∀ j, δ₀ * Module.finrank ℚ_[p] (A j) ≤
      ((Algebra.discr ℚ_[p] (c j)).valuation : ℝ) := by
    intro j
    have hdj : (0 : ℝ) < Module.finrank ℚ_[p] (A j) := by exact_mod_cast Module.finrank_pos
    have h := tOrdMix_discOrder_le ((Pi.evalAlgHom ℚ_[p] A j).comp
      (e.toAlgHom.comp (PiTensorProduct.singleAlgHom i₀))) (b i₀) (hb i₀) (c j) (hc j)
    rwa [le_div_iff₀ hdj] at h
  have hT : δ₀ * D ≤ T := by
    rw [← hfinR, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hj j
  have hT' : δ₀ ≤ T / D := by
    rw [le_div_iff₀ hD]
    exact hT
  constructor
  · have : 0 ≤ (S - T / D) * Real.log p := mul_nonneg (by linarith) hlp.le
    linarith
  · have : (S - T / D) * Real.log p ≤ (S - δ₀) * Real.log p :=
      mul_le_mul_of_nonneg_right (by linarith) hlp.le
    linarith

/-- **The bound with `max_i δ_i`**: `−μ^log(R_I) ≤ ½ (Σ_i δ_i − max_i δ_i) log p` for
`I` nonempty. -/
theorem tOrdMix_muLog_bound_max [Nonempty ι]
    [MeasurableSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p])]
    [BorelSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p])]
    (μ : Measure (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p]))
    [μ.IsAddHaarMeasure] (b : ∀ i, Module.Basis (κ i) ℚ_[p] (K i))
    (hb : ∀ i, tOrdIdxIntegralBasis p (b i)) (e : PiTensorProduct ℚ_[p] K ≃ₐ[ℚ_[p]] ∀ j, A j)
    (c : ∀ j, Module.Basis (η j) ℚ_[p] (A j)) (hc : ∀ j, tOrdIdxIntegralBasis p (c j)) :
    -padicPacketMuLog p (PiTensorProduct ℚ_[p] K) μ
        (packetNormalizationSet p (PiTensorProduct ℚ_[p] K)) (tdManyIntegers p K) ≤
      (1 / 2) * (∑ i, ((Algebra.discr ℚ_[p] (b i)).valuation : ℝ) /
          Module.finrank ℚ_[p] (K i) -
        Finset.univ.sup' Finset.univ_nonempty (fun i =>
          ((Algebra.discr ℚ_[p] (b i)).valuation : ℝ) / Module.finrank ℚ_[p] (K i))) *
          Real.log p := by
  obtain ⟨i₀, -, h⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι))
    (fun i => ((Algebra.discr ℚ_[p] (b i)).valuation : ℝ) / Module.finrank ℚ_[p] (K i))
  rw [h]
  exact (tOrdMix_muLog_bound μ i₀ b hb e c hc).2

/-- **Equality for a repeated Galois field**: for `n = |I| ≥ 1` copies of one Galois extension
`K` with integral basis `b`, `−μ^log(R_I) = ½ (Σ_i δ_i − δ_{i₀}) log p` for every `i₀`: the
bound of `tOrdMix_muLog_bound` is attained (from `tOrdMany_muLog`). -/
theorem tOrdMix_bound_eq_galois {F : Type} [Field F] [Algebra ℚ_[p] F]
    [FiniteDimensional ℚ_[p] F] [IsGalois ℚ_[p] F] {τ : Type} [Fintype τ] [DecidableEq τ]
    [MeasurableSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] (fun _ : ι => F))) →
      ℚ_[p])]
    [BorelSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] (fun _ : ι => F))) → ℚ_[p])]
    (μ : Measure (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] (fun _ : ι => F))) → ℚ_[p]))
    [μ.IsAddHaarMeasure] (i₀ : ι) (b : Module.Basis τ ℚ_[p] F) (hb : tOrdIdxIntegralBasis p b) :
    -padicPacketMuLog p (PiTensorProduct ℚ_[p] (fun _ : ι => F)) μ
        (packetNormalizationSet p (PiTensorProduct ℚ_[p] (fun _ : ι => F)))
        (tdManyIntegers p (fun _ : ι => F)) =
      (1 / 2) * (∑ _i : ι, ((Algebra.discr ℚ_[p] b).valuation : ℝ) / Module.finrank ℚ_[p] F -
        ((Algebra.discr ℚ_[p] b).valuation : ℝ) / Module.finrank ℚ_[p] F) * Real.log p := by
  have : Nonempty ι := ⟨i₀⟩
  rw [tOrdMany_muLog p F μ b hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos_iff.2 ‹Nonempty ι›)]
  push_cast
  ring

/-- **The bound on a packet, no decomposition supplied**: for a nonempty finite family of finite
extensions `K_i` with integral bases `b_i`, `0 ≤ −μ^log(R_I) ≤ ½ (Σ_i δ_i − max_i δ_i) log p`.
The decomposition is the one of `packet_equiv_pi` (IUT IV page 13), with integral bases from
`tOrdIdx_exists_integralBasis`. -/
theorem tOrdMix_muLog_bound_packet [Nonempty ι]
    [MeasurableSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p])]
    [BorelSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p])]
    (μ : Measure (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p]))
    [μ.IsAddHaarMeasure] (b : ∀ i, Module.Basis (κ i) ℚ_[p] (K i))
    (hb : ∀ i, tOrdIdxIntegralBasis p (b i)) :
    0 ≤ -padicPacketMuLog p (PiTensorProduct ℚ_[p] K) μ
        (packetNormalizationSet p (PiTensorProduct ℚ_[p] K)) (tdManyIntegers p K) ∧
    -padicPacketMuLog p (PiTensorProduct ℚ_[p] K) μ
        (packetNormalizationSet p (PiTensorProduct ℚ_[p] K)) (tdManyIntegers p K) ≤
      (1 / 2) * (∑ i, ((Algebra.discr ℚ_[p] (b i)).valuation : ℝ) /
          Module.finrank ℚ_[p] (K i) -
        Finset.univ.sup' Finset.univ_nonempty (fun i =>
          ((Algebra.discr ℚ_[p] (b i)).valuation : ℝ) / Module.finrank ℚ_[p] (K i))) *
          Real.log p := by
  classical
  obtain ⟨J', hJ', A', hF, hA, e, hs⟩ := packet_equiv_pi (p := p) (K := K)
  have hfd : ∀ j, FiniteDimensional ℚ_[p] (A' j) := fun j => (hs j).2
  have hex : ∀ j, ∃ (n : ℕ) (c : Module.Basis (Fin n) ℚ_[p] (A' j)),
      tOrdIdxIntegralBasis p c := fun j => tOrdIdx_exists_integralBasis (p := p) (A' j)
  choose n c hc using hex
  obtain ⟨s⟩ := ‹Nonempty ι›
  exact ⟨(tOrdMix_muLog_bound μ s b hb e c hc).1, tOrdMix_muLog_bound_max μ b hb e c hc⟩

end Bound

/-! ## 7. Decompositions of a tensor product of two fields exist -/

section Exist

universe u

variable {p : ℕ} [hp : Fact p.Prime]

/-- **A decomposition of `K₁ ⊗ K₂` exists**: for finite extensions `K₁`, `K₂` of `ℚ_p` there is a
`ℚ_p`-algebra isomorphism `K₁ ⊗ K₂ ≃ Π_α L_α` onto a finite product of fields of finite degree
over `ℚ_p` (from `volBridge_tensor_formallyUnramified` and `packet_equiv_pi_of_unramified`). So
the statements quantified over decompositions of `K₁ ⊗ K₂` are not vacuous. -/
theorem tOrdMix_exists_decomp_two (K₁ K₂ : Type u) [Field K₁] [Field K₂] [Algebra ℚ_[p] K₁]
    [Algebra ℚ_[p] K₂] [FiniteDimensional ℚ_[p] K₁] [FiniteDimensional ℚ_[p] K₂] :
    ∃ (J : Type u) (_ : Fintype J) (A : J → Type u) (_ : ∀ j, Field (A j))
      (_ : ∀ j, Algebra ℚ_[p] (A j)) (_ : TensorProduct ℚ_[p] K₁ K₂ ≃ₐ[ℚ_[p]] Π j, A j),
      ∀ j, FiniteDimensional ℚ_[p] (A j) := by
  have := volBridge_tensor_formallyUnramified (p := p) K₁ K₂
  obtain ⟨J, hJ, A, hF, hA, e, hs⟩ :=
    packet_equiv_pi_of_unramified (p := p) (W := TensorProduct ℚ_[p] K₁ K₂)
  exact ⟨J, hJ, A, hF, hA, e, fun j => (hs j).2⟩

end Exist

/-! ## 8. The cubic `ℚ_3(∛3)` -/

section Cubic

universe v

variable {K : Type v} [Field K] [Algebra ℚ_[3] K] [FiniteDimensional ℚ_[3] K] {π : K}
  {J : Type*} [Fintype J] [DecidableEq J]
  (A : J → Type*) [∀ j, Field (A j)] [∀ j, Algebra ℚ_[3] (A j)]
  [∀ j, FiniteDimensional ℚ_[3] (A j)]
  {η : J → Type*} [∀ j, Fintype (η j)] [∀ j, DecidableEq (η j)]

/-- **The cubic check**: for `K` with `[K : ℚ_3] = 3` and `π ∈ K`, `π³ = 3`, every decomposition
`e : K ⊗ K ≃ Π_α L_α` into finite extensions and all integral bases `c_α` give
`Σ_α v_3(disc L_α) = 16`. With `v_3(disc K) = 5` and `[(R_E)^∼ : R_E] = 3^7`
(`locDiscCu_index`) the two-factor formula reads `2 · 7 = 3 · 5 + 3 · 5 − 16`. -/
theorem tOrdMix_cubic_sum (hK : Module.finrank ℚ_[3] K = 3) (hπ : π ^ 3 = 3)
    (e : TensorProduct ℚ_[3] K K ≃ₐ[ℚ_[3]] ∀ j, A j)
    (cA : ∀ j, Module.Basis (η j) ℚ_[3] (A j)) (hcA : ∀ j, tOrdIdxIntegralBasis 3 (cA j)) :
    ∑ j, (Algebra.discr ℚ_[3] (cA j)).valuation = 16 := by
  obtain ⟨n, hn, hd⟩ := tOrdMix_normBasis_two A (locDiscExBasis 3 hK (locDiscEx_three_cast hπ))
    (locDiscExBasis 3 hK (locDiscEx_three_cast hπ)) e cA hcA
  have h := locDiscCu_normDiscr_valuation hK hπ n hn
  rw [hd, tOrdMix_valuation_prod _ _ fun j _ => Algebra.discr_not_zero_of_basis ℚ_[3] (cA j)]
    at h
  exact h

omit [Fintype J] [DecidableEq J] [∀ j, Field (A j)] [∀ j, Algebra ℚ_[3] (A j)]
  [∀ j, FiniteDimensional ℚ_[3] (A j)] [∀ j, Fintype (η j)] [∀ j, DecidableEq (η j)] in
/-- **The cubic check is not vacuous**: for `K = ℚ_3(π)`, `π³ = 3`, some decomposition
`K ⊗ K ≃ Π_α L_α` with integral bases `c_α` exists, and for it `Σ_α v_3(disc L_α) = 16`. -/
theorem tOrdMix_cubic_exists (hK : Module.finrank ℚ_[3] K = 3) (hπ : π ^ 3 = 3) :
    ∃ (J' : Type v) (_ : Fintype J') (A' : J' → Type v) (_ : ∀ j, Field (A' j))
      (_ : ∀ j, Algebra ℚ_[3] (A' j)) (_ : TensorProduct ℚ_[3] K K ≃ₐ[ℚ_[3]] Π j, A' j)
      (n : J' → ℕ) (c : ∀ j, Module.Basis (Fin (n j)) ℚ_[3] (A' j)),
      (∀ j, tOrdIdxIntegralBasis 3 (c j)) ∧
        ∑ j, (Algebra.discr ℚ_[3] (c j)).valuation = 16 := by
  classical
  obtain ⟨J', hJ', A', hF, hA, e, hfd⟩ := tOrdMix_exists_decomp_two (p := 3) K K
  have hex : ∀ j, ∃ (n : ℕ) (c : Module.Basis (Fin n) ℚ_[3] (A' j)),
      tOrdIdxIntegralBasis 3 c := fun j => tOrdIdx_exists_integralBasis (p := 3) (A' j)
  choose n c hc using hex
  exact ⟨J', hJ', A', hF, hA, e, n, c, hc, tOrdMix_cubic_sum A' hK hπ e c hc⟩

end Cubic

end IUT.Audit.TensorOrderIndexMixed
