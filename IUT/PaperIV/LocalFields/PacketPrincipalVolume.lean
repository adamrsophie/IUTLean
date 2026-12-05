import IUT.PaperIII.Corollary312.PacketHull
import IUT.PaperIV.LocalFields.PacketSuitable
import IUT.PaperIV.LocalFields.TensorAdditivityMany

/-!
# Principal log-volumes on a tensor packet; IUT IV, Proposition 1.4 (iii) for `n` factors

Source: Mochizuki, *Inter-universal Teichmüller Theory IV*, Proposition 1.4 (i) and (iii)
(page 13) with the proof of (iii) (page 14), in the notation of Proposition 1.1 (page 9: `ord`
normalized by `ord(p) = 1`, and `p^λ` for "some" element with `ord(p^λ) = λ`) and of
Proposition 1.2 (page 10: `a_i`, `b_i`, `p^λ · R_i`, and the inclusions of (ii)). Pages read for
this file: 9, 10, 13 and 14. Pages checked against rendered images: 9, 10, 13 and 14.

Displays relied on (page 13, (iii)): for `I* ⊆ I` with `p − 2 ≥ e_i (≥ 1)` for `i ∈ I \ I*` and
`λ ∈ (1/e_{i†}) · ℤ`, the inclusions
`φ(p^λ · (R_I)^∼) ⊆ p^{⌊λ − 𝔡_I − a_I⌋} · log_p(R_I^×) ⊆ p^{⌊λ − 𝔡_I − a_I⌋ − b_I} · (R_I)^∼`
and the inequalities
`μ^log(p^{⌊λ − 𝔡_I − a_I⌋} · log_p(R_I^×)) ≤ (−λ + 𝔡_I + 1 + 4 · |I*|/p) · log(p)`,
`μ^log(p^{⌊λ − 𝔡_I − a_I⌋ − b_I} · (R_I)^∼) ≤ (−λ + 𝔡_I + 1) · log(p) + ∑_{i ∈ I*} {3 + log(e_i)}`;
"Moreover, `𝔡_I + a_I ≥ |I|` if `p > 2`; `𝔡_I + a_I ≥ 2 · |I|` if `p = 2`". Page 14: the second
inequality is the chain `μ^log(p^{⌊λ − 𝔡_I − a_I⌋ − b_I} · (R_I)^∼) ≤ (−λ + 𝔡_I + a_I + b_I + 1) ·
log(p) ≤ (−λ + 𝔡_I + 1) · log(p) + ∑_{i ∈ I*} {3 + log(e_i)}`.

## What is proved

1. *Transport of the principal log-volume* (`ppv_muLog_principal`). Let `W` be a finite
   commutative `ℚ_p`-algebra, `e : W ≃ Π_j L_j` an isomorphism of `ℚ_p`-algebras onto a finite
   product of finite extensions of `ℚ_p`, `μ` an additive Haar measure on the coordinates of
   `W`, `(R_W)^∼` the elements integral over `ℤ_p` (`packetNormalizationSet`), and `u ∈ W` with
   every component `e(u)_j` nonzero. Then, for the packet log-volume `padicPacketMuLog`
   normalized at `(R_W)^∼`,
   `μ^log(u · (R_W)^∼) = (∑_j d_j log ‖e(u)_j‖) / ∑_j d_j`, `d_j = [L_j : ℚ_p]`, `‖·‖` the
   spectral norm. The proof transports the computation
   `IUT.PaperIII.Corollary312.pktHull_muLog_principal` on the product `Π_j L_j` through `e`
   (`packet_muLog_transport`): `e` maps `(R_W)^∼` onto the product of the closed unit balls
   (`ppv_image_normalization`) and `u · (R_W)^∼` onto the box of radii `‖e(u)_j‖`
   (`ppv_image_principal`). The Haar scaling on each field is not reproved here.
2. *Orders* (`ppv_muLog_orders`, `ppv_muLog_hasOrder`): if `e(u)_j` has order `λ_j`
   (`‖e(u)_j‖ = p^{−λ_j}`), the value is `−(∑_j d_j λ_j / ∑_j d_j) · log(p)`, minus the
   degree-weighted mean of the `λ_j` times `log(p)`, with `∑_j d_j = dim W`
   (`ppv_sum_finrank`). If `u` has order `λ` in every field component (`psuitHasOrder`, the
   reading of "`p^λ`" of page 9 fixed in `IUT.PaperIV.LocalFields.PacketSuitable`) and `W` is
   formally unramified and nonzero, the value is `−λ · log(p)`, the normalization of page 13
   (i) extended from `p^n`, `n ∈ ℤ`, to every element of order `λ ∈ ℝ`. On a packet
   `⊗_{i ∈ I} K_i`: `μ^log((⊗_i x_i) · (R_I)^∼) = log(∏_i ‖x_i‖)` (`ppv_muLog_tlsmShift`), the
   `n`-factor form of `tensorLog_muLog_shift`.
3. *The second inequality of Proposition 1.4 (iii) for any finite nonempty index type*, on the
   set `p^{⌊λ − 𝔡_I − a_I⌋} · (p^{−b_I} · (R_I)^∼)` of `tlsm_prop1_2_ii`, with `p^{−b_I}`
   represented by `⊗_i z_i`, `‖z_i‖ = p^{b_i}` (`ppv_prop1_4_iii_second`), and on
   `u · (R_I)^∼` for every element `u` of the packet of order `⌊λ − 𝔡_I − a_I⌋ − b_I`
   (`ppv_prop1_4_iii_second_order`, which needs no nonempty index type). The proof is the chain
   of page 14: the exact value of item 2, the floor, and `Proposition1_4.iii_second`.
4. *All clauses of Proposition 1.4 (iii) for any finite nonempty index type*
   (`ppv_prop1_4_iii`): the two inclusions (`tlsm_prop1_2_ii`), the first inequality
   (`tam_prop1_4_iii_first`), the second inequality (item 3) and the last sentence
   (`padic_dI_add_aI_ge`), in one statement with the same `λ`, `I*`, `φ` and representatives.

The two-factor statement `tensorLog_prop1_4_iii_shift` concerns `K₁ ⊗ K₂` (`TensorProduct`);
`ppv_prop1_4_iii_second` concerns `PiTensorProduct` over any finite index type and has the same
shape (index set `I`, the same `I*` condition, the same right side). That the latter specializes
to the former for a two-element index type is not proved (the identification of
`PiTensorProduct` over two indices with `TensorProduct` is not made in the library).

## Readings

* `μ^log` is the library's model `padicPacketMuLog`: the logarithm of a ratio of Haar measures
  in coordinates, normalized at `(R_I)^∼` and divided by the dimension, which satisfies the
  normalization of page 13 (i) (`tlsm_prop1_4_i`). The one-field comparison is proved
  in `CompactOpenContent.lean`. The corresponding identification on packets is open.
* The `K_i` are abstract finite extensions of `ℚ_p`, not subfields of `ℚ̄_p`; `ord` is read
  through the spectral norm; `𝔡_i`, `e_i` are taken at a prime `P_i` of `R_i` over `p` (a
  parameter); `R_I`, `(R_I)^∼`, `log_p(R_I^×)` are `tdManyIntegers`, `packetNormalizationSet`,
  `tlsmLattice` (the tensor products over `ℤ_p` taken as their images in the packet over `ℚ_p`).
  The logarithm tensor identification is in `IUT.PaperIV.LocalFields.LogLatticeIdentification`.
* `λ` ranges over all real numbers; the page's `λ ∈ (1/e_{i†}) · ℤ` is a special case, and the
  page's `p^λ · (R_I)^∼` is `tlsmShift` of a family `t` with `∏_i ‖t_i‖ = p^{−λ}` (for
  `λ ∈ (1/e_i) · ℤ` one with `t_i = p^λ ∈ k_i` and `t_j = 1` otherwise).
* The page writes `|I| ≥ 2` (page 9); the statements here need a nonempty index type at most.

## Not proved

* The identification of `padicPacketMuLog` with the extension of [AbsTopIII], Proposition
  5.7 (i)(a), to general compact open packet regions as in IUT IV, Proposition 1.4 (i).
* The specialization of the `PiTensorProduct` statements to the binary `TensorProduct` ones.
* The shift `μ^log(u · A) = μ^log(A) + μ^log(u · (R_W)^∼)` for every region `A` of positive
  finite measure (only `A = (R_W)^∼` is treated).
-/

open MeasureTheory IUT.Prerequisites.PadicVolume
open scoped Pointwise

namespace IUT.PaperIV.LocalFields

/-! ## Transport through a decomposition into fields -/

section Transport

variable (p : ℕ) [hp : Fact p.Prime] {W : Type*} [CommRing W] [Algebra ℚ_[p] W]
  {J : Type*} [Fintype J] (L : J → Type*) [∀ j, Field (L j)] [∀ j, Algebra ℚ_[p] (L j)]
  [∀ j, FiniteDimensional ℚ_[p] (L j)]

/-- **`(R_W)^∼` in the product**: under `e : W ≃ Π_j L_j`, the elements of `W` integral over
`ℤ_p` go onto the product of the closed unit balls of the spectral norms
(`IUT.PaperIII.Corollary312.pktHullIntegers`). -/
theorem ppv_image_normalization (e : W ≃ₐ[ℚ_[p]] Π j, L j) :
    letI : ∀ j, NormedField (L j) := fun j => spectralNorm.normedField ℚ_[p] (L j)
    e '' packetNormalizationSet p W = IUT.PaperIII.Corollary312.pktHullIntegers := by
  let _ : ∀ j, NormedField (L j) := fun j => spectralNorm.normedField ℚ_[p] (L j)
  rw [psuit_normalization_eq p W L e, Set.image_preimage_eq _ e.surjective]
  ext x
  simp only [Set.mem_univ_pi]
  exact Iff.rfl

/-- **`u · (R_W)^∼` in the product**: for `u ∈ W` with every component `e(u)_j` nonzero, `e`
maps `u · (R_W)^∼` onto the box `{y | ∀ j, ‖y_j‖ ≤ ‖e(u)_j‖}`, the set `λ · 𝒪` of
`IUT.PaperIII.Corollary312.pktHullPrincipal` with `λ = e(u)`. -/
theorem ppv_image_principal (e : W ≃ₐ[ℚ_[p]] Π j, L j) (u : W) (hu : ∀ j, e u j ≠ 0) :
    letI : ∀ j, NormedField (L j) := fun j => spectralNorm.normedField ℚ_[p] (L j)
    e '' ((fun w => u * w) '' packetNormalizationSet p W) =
      IUT.PaperIII.Corollary312.pktHullPrincipal (fun j => Units.mk0 (e u j) (hu j)) := by
  let _ : ∀ j, NormedField (L j) := fun j => spectralNorm.normedField ℚ_[p] (L j)
  have hR := psuit_normalization_eq p W L e
  ext y
  rw [IUT.PaperIII.Corollary312.pktHull_mem_principal]
  simp only [Units.val_mk0]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩ j
    rw [hR] at hw
    have hwj : ‖e w j‖ ≤ 1 := hw j (Set.mem_univ j)
    rw [map_mul, Pi.mul_apply, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hwj
  · intro hy
    refine ⟨u * e.symm (fun j => y j / e u j), ⟨e.symm (fun j => y j / e u j), ?_, rfl⟩, ?_⟩
    · rw [hR]
      simp only [Set.mem_preimage, Set.mem_univ_pi, AlgEquiv.apply_symm_apply]
      intro j
      show ‖y j / e u j‖ ≤ 1
      rw [norm_div, div_le_one (norm_pos_iff.2 (hu j))]
      exact hy j
    · rw [map_mul, AlgEquiv.apply_symm_apply]
      funext j
      simp only [Pi.mul_apply]
      field_simp [hu j]

/-- **`∑_j [L_j : ℚ_p] = dim W`** for a decomposition `e : W ≃ Π_j L_j`: the weights
`d_j / ∑_j d_j` of the transported formula are `[L_j : ℚ_p] / dim W`. -/
theorem ppv_sum_finrank [FiniteDimensional ℚ_[p] W] (e : W ≃ₐ[ℚ_[p]] Π j, L j) :
    (∑ j, (Module.finrank ℚ_[p] (L j) : ℝ)) = Module.finrank ℚ_[p] W := by
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]

variable [∀ j, Algebra ℤ_[p] (L j)] [∀ j, IsScalarTower ℤ_[p] ℚ_[p] (L j)]
  [FiniteDimensional ℚ_[p] W] [MeasurableSpace (Fin (Module.finrank ℚ_[p] W) → ℚ_[p])]
  [BorelSpace (Fin (Module.finrank ℚ_[p] W) → ℚ_[p])]
  (μ : Measure (Fin (Module.finrank ℚ_[p] W) → ℚ_[p])) [μ.IsAddHaarMeasure]

/-- **The principal log-volume on `W`** (item 1 of the module docstring): for `u` with every
component `e(u)_j` nonzero,
`μ^log(u · (R_W)^∼) = (∑_j d_j log ‖e(u)_j‖) / ∑_j d_j`, with `d_j = [L_j : ℚ_p]`, `‖·‖` the
spectral norm and `μ^log` the packet log-volume normalized at `(R_W)^∼`. Transported from
`IUT.PaperIII.Corollary312.pktHull_muLog_principal` through `e`. -/
theorem ppv_muLog_principal (e : W ≃ₐ[ℚ_[p]] Π j, L j) (u : W) (hu : ∀ j, e u j ≠ 0) :
    padicPacketMuLog p W μ (packetNormalizationSet p W)
        ((fun w => u * w) '' packetNormalizationSet p W) =
      (∑ j, (Module.finrank ℚ_[p] (L j) : ℝ) *
          Real.log (spectralNorm ℚ_[p] (L j) (e u j))) /
        ∑ j, (Module.finrank ℚ_[p] (L j) : ℝ) := by
  let _ : ∀ j, NormedField (L j) := fun j => spectralNorm.normedField ℚ_[p] (L j)
  let _ : ∀ j, NormedAlgebra ℚ_[p] (L j) := fun j => spectralNorm.normedAlgebra ℚ_[p] (L j)
  let _ : ∀ j, MeasurableSpace (L j) := fun j => borel (L j)
  have _ : ∀ j, BorelSpace (L j) := fun j => ⟨rfl⟩
  have _ : ∀ j, ProperSpace (L j) := fun j => FiniteDimensional.proper ℚ_[p] (L j)
  have hν : ∀ j, (Measure.addHaar : Measure (L j)).IsAddHaarMeasure := fun j => inferInstance
  rw [packet_muLog_transport p W μ (Measure.pi fun j => (Measure.addHaar : Measure (L j)))
    e.toLinearEquiv]
  show padicMuLog p (Measure.pi fun j => (Measure.addHaar : Measure (L j)))
      (e '' packetNormalizationSet p W) (e '' ((fun w => u * w) '' packetNormalizationSet p W)) = _
  rw [ppv_image_normalization p L e, ppv_image_principal p L e u hu,
    IUT.PaperIII.Corollary312.pktHull_muLog_principal p L]
  simp only [Units.val_mk0]
  rfl

/-- **Component orders** (item 2 of the module docstring): if `‖e(u)_j‖ = p^{−λ_j}` for every
`j`, then `μ^log(u · (R_W)^∼) = −(∑_j d_j λ_j / ∑_j d_j) · log(p)`. -/
theorem ppv_muLog_orders (e : W ≃ₐ[ℚ_[p]] Π j, L j) (u : W) (lam : J → ℝ)
    (hu : ∀ j, spectralNorm ℚ_[p] (L j) (e u j) = (p : ℝ) ^ (-lam j)) :
    padicPacketMuLog p W μ (packetNormalizationSet p W)
        ((fun w => u * w) '' packetNormalizationSet p W) =
      -((∑ j, (Module.finrank ℚ_[p] (L j) : ℝ) * lam j) /
          ∑ j, (Module.finrank ℚ_[p] (L j) : ℝ)) * Real.log p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hne : ∀ j, e u j ≠ 0 := fun j h0 => by
    have h := hu j
    rw [h0, tlsm_sn_zero] at h
    exact (Real.rpow_pos_of_pos hp0 _).ne' h.symm
  rw [ppv_muLog_principal p L μ e u hne]
  have hs : ∑ j, (Module.finrank ℚ_[p] (L j) : ℝ) *
      Real.log (spectralNorm ℚ_[p] (L j) (e u j)) =
      -(∑ j, (Module.finrank ℚ_[p] (L j) : ℝ) * lam j) * Real.log p := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hu j, Real.log_rpow hp0]
    ring
  rw [hs]
  ring

end Transport

/-! ## Elements of one order -/

section Order

universe u

variable (p : ℕ) [hp : Fact p.Prime] {W : Type u} [CommRing W] [Algebra ℚ_[p] W]
  [FiniteDimensional ℚ_[p] W] [MeasurableSpace (Fin (Module.finrank ℚ_[p] W) → ℚ_[p])]
  [BorelSpace (Fin (Module.finrank ℚ_[p] W) → ℚ_[p])]
  (μ : Measure (Fin (Module.finrank ℚ_[p] W) → ℚ_[p])) [μ.IsAddHaarMeasure]

/-- **Elements of order `λ`** (item 2 of the module docstring): in a nonzero finite formally
unramified `ℚ_p`-algebra `W` (for example a packet `⊗_i K_i`), if `u` has order `λ` in every
field component (`psuitHasOrder`), then `μ^log(u · (R_W)^∼) = −λ · log(p)`. -/
theorem ppv_muLog_hasOrder [Algebra.FormallyUnramified ℚ_[p] W] [Nontrivial W] (u : W)
    (lam : ℝ) (hu : psuitHasOrder p u lam) :
    padicPacketMuLog p W μ (packetNormalizationSet p W)
        ((fun w => u * w) '' packetNormalizationSet p W) = -(lam * Real.log p) := by
  obtain ⟨J, _, A, _, _, e, hA⟩ := packet_equiv_pi_of_unramified p W
  have : ∀ j, FiniteDimensional ℚ_[p] (A j) := fun j => (hA j).2
  let _ : ∀ j, Algebra ℤ_[p] (A j) := fun j =>
    ((algebraMap ℚ_[p] (A j)).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  have _ : ∀ j, IsScalarTower ℤ_[p] ℚ_[p] (A j) := fun j =>
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h := (psuit_hasOrder_iff_components p A e u lam).1 hu
  rw [ppv_muLog_orders p A μ e u (fun _ => lam) h, ← Finset.sum_mul, ppv_sum_finrank p A e]
  have hD : (0 : ℝ) < Module.finrank ℚ_[p] W := by exact_mod_cast Module.finrank_pos
  rw [mul_div_cancel_left₀ lam hD.ne']
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] (K : ι → Type) [∀ i, Field (K i)]
  [∀ i, Algebra ℚ_[p] (K i)] [∀ i, FiniteDimensional ℚ_[p] (K i)]
  [MeasurableSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p])]
  [BorelSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p])]
  (ν : Measure (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p]))
  [ν.IsAddHaarMeasure]

/-- **`μ^log(p^λ · (R_I)^∼) = −λ log(p)` on a packet of any finite number of factors**, with
`p^λ` represented by a pure tensor (`tlsmShift`): for nonzero `x_i ∈ K_i`,
`μ^log((⊗_i x_i) · (R_I)^∼) = log(∏_i ‖x_i‖)` (spectral norms). The `n`-factor form of
`tensorLog_muLog_shift`. -/
theorem ppv_muLog_tlsmShift (x : ∀ i, K i) (hx : ∀ i, x i ≠ 0) :
    padicPacketMuLog p (PiTensorProduct ℚ_[p] K) ν
        (packetNormalizationSet p (PiTensorProduct ℚ_[p] K)) (tlsmShift p K x) =
      Real.log (∏ i, spectralNorm ℚ_[p] (K i) (x i)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hL : Real.log p ≠ 0 := (Real.log_pos hp1).ne'
  have hpos : ∀ i, 0 < spectralNorm ℚ_[p] (K i) (x i) := fun i => tlsm_sn_pos p (K i) (hx i)
  have hδ : ∀ i, spectralNorm ℚ_[p] (K i) (x i) =
      (p : ℝ) ^ (-(fun i => -Real.logb p (spectralNorm ℚ_[p] (K i) (x i))) i) := by
    intro i
    simp only [neg_neg]
    exact (Real.rpow_logb hp0 hp1.ne' (hpos i)).symm
  have hord := psuit_tprod_hasOrder p K x _ hδ
  have := packet_formallyUnramified p K
  have := packet_nontrivial p K
  unfold tlsmShift
  rw [ppv_muLog_hasOrder p ν _ _ hord, Real.log_prod fun i _ => (hpos i).ne']
  simp only [Finset.sum_neg_distrib, neg_mul, neg_neg, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.logb, div_mul_cancel₀ _ hL]

end Order

/-! ## Proposition 1.4 (iii) for any finite number of factors -/

section Prop1_4

variable (p : ℕ) [hp : Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (K : ι → Type)
  [∀ i, Field (K i)] [∀ i, Algebra ℚ_[p] (K i)] [∀ i, FiniteDimensional ℚ_[p] (K i)]
  [∀ i, Algebra ℤ_[p] (K i)] [∀ i, IsScalarTower ℤ_[p] ℚ_[p] (K i)]
  [MeasurableSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p])]
  [BorelSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p])]
  (μ : Measure (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p]))
  [μ.IsAddHaarMeasure]
  (P : ∀ i, Ideal (integralClosure ℤ_[p] (K i))) [∀ i, (P i).IsPrime]
  [∀ i, (P i).LiesOver (IsLocalRing.maximalIdeal ℤ_[p])]

omit [MeasurableSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p])]
  [BorelSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p])] in
/-- The chain of page 14 from the exact value: if `μ^log(S) = (−k + b_I) log(p)` with
`k = ⌊λ − 𝔡_I − a_I⌋`, then `μ^log(S) ≤ (−λ + 𝔡_I + 1) log(p) + ∑_{i ∈ I*} (3 + log(e_i))`. -/
theorem ppv_second_of_eq (Istar : Finset ι)
    (hIstar : ∀ i, i ∉ Istar → (P i).ramificationIdx ℤ_[p] ≤ p - 2) (lam m : ℝ)
    (hm : m = (-(⌊lam - tlsmDiffSum p K P - tlsmASum p K P⌋ : ℝ) + tlsmBSum p K P) *
      Real.log p) :
    m ≤ (-lam + tlsmDiffSum p K P + 1) * Real.log p +
      ∑ i ∈ Istar, (3 + Real.log ((P i).ramificationIdx ℤ_[p] : ℝ)) := by
  have hL : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.out.one_lt)
  have hk1 := Int.sub_one_lt_floor (lam - tlsmDiffSum p K P - tlsmASum p K P)
  refine Proposition1_4.iii_second hp.out.two_le Finset.univ Istar (Finset.subset_univ _)
    (fun i => (P i).ramificationIdx ℤ_[p])
    (fun i => tensorLog_one_le_ramificationIdx p (K i) (P i)) (fun i _ hi => hIstar i hi)
    (dI := tlsmDiffSum p K P) ?_
  rw [hm]
  have h := mul_le_mul_of_nonneg_right (show
    -(⌊lam - tlsmDiffSum p K P - tlsmASum p K P⌋ : ℝ) + tlsmBSum p K P ≤
      -lam + tlsmDiffSum p K P + tlsmASum p K P + tlsmBSum p K P + 1 by linarith) hL.le
  exact h.trans_eq rfl

/-- **IUT IV Proposition 1.4 (iii), second inequality, for every element of the page's order**
(page 13, proof on page 14), any finite index type: for `I* ⊆ I` with `e_i ≤ p − 2` for
`i ∉ I*`, every real `λ` and every `u` in the packet of order `⌊λ − 𝔡_I − a_I⌋ − b_I` in every
field component (the page's `p^{⌊λ − 𝔡_I − a_I⌋ − b_I}`, page 9):
`μ^log(u · (R_I)^∼) ≤ (−λ + 𝔡_I + 1) log(p) + ∑_{i ∈ I*} (3 + log(e_i))`, the packet log-volume
normalized at `(R_I)^∼`. -/
theorem ppv_prop1_4_iii_second_order (Istar : Finset ι)
    (hIstar : ∀ i, i ∉ Istar → (P i).ramificationIdx ℤ_[p] ≤ p - 2) (lam : ℝ)
    (u : PiTensorProduct ℚ_[p] K)
    (hu : psuitHasOrder p u
      ((⌊lam - tlsmDiffSum p K P - tlsmASum p K P⌋ : ℝ) - tlsmBSum p K P)) :
    padicPacketMuLog p (PiTensorProduct ℚ_[p] K) μ
        (packetNormalizationSet p (PiTensorProduct ℚ_[p] K))
        ((fun w => u * w) '' packetNormalizationSet p (PiTensorProduct ℚ_[p] K)) ≤
      (-lam + tlsmDiffSum p K P + 1) * Real.log p +
        ∑ i ∈ Istar, (3 + Real.log ((P i).ramificationIdx ℤ_[p] : ℝ)) := by
  have := packet_formallyUnramified p K
  have := packet_nontrivial p K
  refine ppv_second_of_eq p K P Istar hIstar lam _ ?_
  rw [ppv_muLog_hasOrder p μ u _ hu]
  ring

/-- **IUT IV Proposition 1.4 (iii), second inequality, for any finite nonempty index type**
(page 13, proof on page 14), on the set of `tlsm_prop1_2_ii`: for `I* ⊆ I` with `e_i ≤ p − 2`
for `i ∉ I*`, every real `λ` and `z_i` with `ord(z_i) = −b_i` (`‖z_i‖ = p^{b_i}`):
`μ^log(p^{⌊λ − 𝔡_I − a_I⌋} · ((⊗_i z_i) · (R_I)^∼)) ≤ (−λ + 𝔡_I + 1) log(p) +
∑_{i ∈ I*} (3 + log(e_i))`. The `n`-factor form of `tensorLog_prop1_4_iii_shift`. -/
theorem ppv_prop1_4_iii_second [Nonempty ι] (Istar : Finset ι)
    (hIstar : ∀ i, i ∉ Istar → (P i).ramificationIdx ℤ_[p] ≤ p - 2) (lam : ℝ) {z : ∀ i, K i}
    (hz : ∀ i, spectralNorm ℚ_[p] (K i) (z i) =
      (p : ℝ) ^ Proposition1_2.b p ((P i).ramificationIdx ℤ_[p])) :
    padicPacketMuLog p (PiTensorProduct ℚ_[p] K) μ
        (packetNormalizationSet p (PiTensorProduct ℚ_[p] K))
        (((p : ℚ_[p]) ^ ⌊lam - tlsmDiffSum p K P - tlsmASum p K P⌋) • tlsmShift p K z) ≤
      (-lam + tlsmDiffSum p K P + 1) * Real.log p +
        ∑ i ∈ Istar, (3 + Real.log ((P i).ramificationIdx ℤ_[p] : ℝ)) := by
  obtain ⟨s⟩ := ‹Nonempty ι›
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hpq : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  set k := ⌊lam - tlsmDiffSum p K P - tlsmASum p K P⌋ with hk
  have hz0 : ∀ i, z i ≠ 0 := fun i h0 => by
    have h := hz i
    rw [h0, tlsm_sn_zero] at h
    exact (Real.rpow_pos_of_pos hp0 _).ne' h.symm
  have hx0 : ∀ i, Function.update z s (((p : ℚ_[p]) ^ k) • z s) i ≠ 0 := by
    intro i
    by_cases h : i = s
    · subst h
      rw [Function.update_self]
      exact smul_ne_zero (zpow_ne_zero _ hpq) (hz0 i)
    · rw [Function.update_of_ne h]
      exact hz0 i
  refine ppv_second_of_eq p K P Istar hIstar lam _ ?_
  rw [tlsmShift_smul p K s, ppv_muLog_tlsmShift p K μ _ hx0,
    tlsm_prod_update p K s z _ _ (tlsm_sn_zpow_smul p (K s) k (z s)), tlsm_prod_b p K P hz,
    ← Real.rpow_add hp0, Real.log_rpow hp0]

/-- **IUT IV Proposition 1.4 (iii), all clauses, for any finite nonempty index type** (page 13,
proof on page 14). Let `φ` be a `ℚ_p`-linear automorphism of the packet mapping
`log_p(R_I^×)` onto itself, `I* ⊆ I` with `e_i ≤ p − 2` for `i ∉ I*`, `λ` real, `⊗_i t_i` a
representative of `p^λ` (`∏_i ‖t_i‖ = p^{−λ}`) and `z_i` with `‖z_i‖ = p^{b_i}`. With
`k = ⌊λ − 𝔡_I − a_I⌋`:
`φ(p^λ · (R_I)^∼) ⊆ p^k · log_p(R_I^×) ⊆ p^k · (p^{−b_I} · (R_I)^∼)`,
`μ^log(p^k · log_p(R_I^×)) ≤ (−λ + 𝔡_I + 1 + 4 |I*|/p) log(p)`,
`μ^log(p^k · (p^{−b_I} · (R_I)^∼)) ≤ (−λ + 𝔡_I + 1) log(p) + ∑_{i ∈ I*} (3 + log(e_i))`, and
`𝔡_I + a_I ≥ |I|` if `p > 2`, `𝔡_I + a_I ≥ 2 |I|` if `p = 2`. -/
theorem ppv_prop1_4_iii [Nonempty ι] (Istar : Finset ι)
    (hIstar : ∀ i, i ∉ Istar → (P i).ramificationIdx ℤ_[p] ≤ p - 2)
    (φ : PiTensorProduct ℚ_[p] K ≃ₗ[ℚ_[p]] PiTensorProduct ℚ_[p] K)
    (hφ : φ '' tlsmLattice p K = tlsmLattice p K) (lam : ℝ) {t : ∀ i, K i}
    (ht : ∏ i, spectralNorm ℚ_[p] (K i) (t i) = (p : ℝ) ^ (-lam)) {z : ∀ i, K i}
    (hz : ∀ i, spectralNorm ℚ_[p] (K i) (z i) =
      (p : ℝ) ^ Proposition1_2.b p ((P i).ramificationIdx ℤ_[p])) :
    φ '' tlsmShift p K t ⊆
        ((p : ℚ_[p]) ^ ⌊lam - tlsmDiffSum p K P - tlsmASum p K P⌋) • tlsmLattice p K ∧
      ((p : ℚ_[p]) ^ ⌊lam - tlsmDiffSum p K P - tlsmASum p K P⌋) • tlsmLattice p K ⊆
        ((p : ℚ_[p]) ^ ⌊lam - tlsmDiffSum p K P - tlsmASum p K P⌋) • tlsmShift p K z ∧
      padicPacketMuLog p (PiTensorProduct ℚ_[p] K) μ
          (packetNormalizationSet p (PiTensorProduct ℚ_[p] K))
          (((p : ℚ_[p]) ^ ⌊lam - tlsmDiffSum p K P - tlsmASum p K P⌋) • tlsmLattice p K) ≤
        (-lam + tlsmDiffSum p K P + 1 + 4 * Istar.card / p) * Real.log p ∧
      padicPacketMuLog p (PiTensorProduct ℚ_[p] K) μ
          (packetNormalizationSet p (PiTensorProduct ℚ_[p] K))
          (((p : ℚ_[p]) ^ ⌊lam - tlsmDiffSum p K P - tlsmASum p K P⌋) • tlsmShift p K z) ≤
        (-lam + tlsmDiffSum p K P + 1) * Real.log p +
          ∑ i ∈ Istar, (3 + Real.log ((P i).ramificationIdx ℤ_[p] : ℝ)) ∧
      (2 < p → (Fintype.card ι : ℝ) ≤ tlsmDiffSum p K P + tlsmASum p K P) ∧
      (p = 2 → 2 * (Fintype.card ι : ℝ) ≤ tlsmDiffSum p K P + tlsmASum p K P) := by
  obtain ⟨h1, h2⟩ := tlsm_prop1_2_ii p K P φ hφ lam ht hz
  have hd := padic_dI_add_aI_ge p Finset.univ K P
  rw [Finset.card_univ] at hd
  exact ⟨h1, h2, tam_prop1_4_iii_first p K μ P Istar hIstar lam,
    ppv_prop1_4_iii_second p K μ P Istar hIstar lam hz, hd.1, hd.2⟩

end Prop1_4

end IUT.PaperIV.LocalFields
