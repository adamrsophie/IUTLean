import IUT.PaperIII.Corollary312.WeightedPacket
import IUT.Audit.TensorOrderIndexMixed
import IUT.PaperIV.LocalFields.PacketIdentifications
import IUT.PaperIV.Theorem1_10.StepsIVtoVII

/-!
# The index cost of `R_I` in `(R_I)^∼` under the normalized weights of tensor packets

Sources: Mochizuki, *Inter-universal Teichmüller Theory III*, Remark 3.1.1 (ii), page 94 (the
normalized weights); *Inter-universal Teichmüller Theory IV*, Proposition 1.4 (i), (iii), pages
13 and 14, and the proof of Theorem 1.10, Steps (iv) and (v), pages 27 and 28. Pages read for
this file: IUT III page 94; IUT IV pages 13, 14, 27 and 28. Pages checked against rendered
images: all of them.

This file is not a formalization of a statement of the papers. No formula proved here is printed
on those pages: each is a computation with the library's objects, a model test. It combines the
weighted log-volume of `IUT.PaperIII.Corollary312.WeightedPacket` (the weights of page 94) with
the index bound of `IUT.Audit.TensorOrderIndexMixed` (the loss `−μ^log(R_I)` of the passage from
`R_I = ⊗_i R_i` to its normalization `(R_I)^∼`, for any finite extensions of `ℚ_p`).

## The weights

`wPktWeight e f t = 1 / ((∏_α e(t_α)) · Σ_{w : A → V} ∏_α f(w_α))` and
`wPktDim e f t = ∏_α e(t_α) f(t_α)`, where `e(v) = [K_v : (F_mod)_v]` and
`f(v) = [(F_mod)_v : ℚ_p]` are degrees of field extensions (`wPktE`, `wPktF`), not a
ramification index and a residue degree. The factors `e` cancel:
`w_t · D_t = ∏_α ρ(t_α)` with `ρ(v) = f(v) / Σ_w f(w)` (`wPc_weight_dim`). The weighted
log-volume `wPktLogVol` multiplies the weights by the unnormalized log-volume
`L_t = D_t · μ^log_t` of each summand (interpretation choice 2 of `WeightedPacket`), and
`μ^log_t = padicPacketMuLog` is normalized at `packetNormalizationSet` and divided by the degree,
as on page 13 (Proposition 1.4 (i)). So `wPktLogVol (X) = Σ_t (∏_α ρ(t_α)) · μ^log_t(X_t)`
(`wPc_logVol_eq_mean`): the product weights act on log-volumes divided by the degree, the
normalization in which `TensorOrderIndexMixed` bounds the cost. Under the other reading of
`WeightedPacket` (weights on log-volumes already divided by the degree) the effective weights are
`w_t` themselves, which do not sum to `1` (`wPkt_weight_sum`); nothing here concerns that
reading. The weights `ρ` are those of Proposition 1.7 with `λ_v = [(F_mod)_v : ℚ_{v_ℚ}]`, as Step
(v) takes them (page 28): `stepsIVCollectionAvg` with `λ = f` is the mean of this file
(`wPc_collectionAvg_eq`).

## What is proved

Notation: `C_t = −μ^log_t(R_t)` (`wPcCost`), the cost of the summand `⊗_α K_{t_α}`, with
`R_t = tdManyIntegers`; `δ(v) = v_p(disc b_v)/[K_v : ℚ_p]` (`wPcDelta`) for an integral basis
`b_v` of `K_v`, the order of the different (`locDisc_valuation_discr`); `E g = Σ_t ∏_α ρ(t_α)
g(t)` (`wPcMean`, a finite sum); `n = |A|`; `r(s) = Σ_v ρ(v) [s ≤ δ(v)]` (`wPcTail`).

1. *Product weights.* `wPc_weight_dim`, `wPc_weight_dim_sum_mul`:
   `Σ_t w_t D_t g(t) = E g`; `wPcRho_sum`: `Σ_v ρ(v) = 1`; `wPcMean_one`, `wPcMean_eval`,
   `wPcMean_sum_eval`, `wPcMean_prod`: `E 1 = 1`, `E g(t_β) = Σ_v ρ(v) g(v)`,
   `E Σ_α g(t_α) = n Σ_v ρ(v) g(v)`, `E ∏_α g_α(t_α) = ∏_α Σ_v ρ(v) g_α(v)`.
   `wPc_logVol_integers`: `−wPktLogVol(Π_t R_t) = E C`.
2. *Mean of the cost.* `wPc_mean_cost_le` (any `C` with `C_t ≤ (L/2)(Σ_α δ(t_α) −
   max_α δ(t_α))`): `E C ≤ (L/2)(n Σ_v ρ(v) δ(v) − E max_α δ(t_α))`. On the actual objects,
   `wPcCost_bound` (`0 ≤ C_t ≤ (log p/2)(Σ_α δ(t_α) − max_α δ(t_α))`, from
   `tOrdMix_muLog_bound_packet`) and `wPc_logVol_integers_bound`:
   `0 ≤ −wPktLogVol(Π_t R_t) ≤ (log p/2)(n Σ_v ρ(v) δ(v) − E max_α δ(t_α))`.
3. *Levels.* `wPc_level_repr`, `wPc_gap_levels`, `wPc_mean_gap_levels`: for levels
   `0 = t_0 < t_1 < … < t_m` containing every value of `δ`,
   `n Σ_v ρ(v) δ(v) − E max = Σ_{k=1}^m (t_k − t_{k−1})(n r_k − 1 + (1 − r_k)^n)` with
   `r_k = r(t_k)` (an equality); so `E C ≤ (L/2) Σ_k (t_k − t_{k−1})(n r_k − 1 + (1 − r_k)^n)`
   (`wPc_mean_cost_levels`).
4. *Two levels.* `wPc_tail_quadratic`: `n r − 1 + (1 − r)^n ≤ n(n − 1) r²/2` for `0 ≤ r ≤ 1`;
   `wPc_mean_cost_two_levels`: for `δ ∈ {0, δ_*}`, `δ_* > 0`, `r = r(δ_*)`,
   `E C ≤ (L/2) δ_* (n r − 1 + (1 − r)^n) ≤ δ_* n(n − 1) r² L/4`.
5. *Procession.* `wPc_sum_Icc_mul`, `wPc_procession_bound`: if `c_j ≤ δ_* (j + 1) j r² L/4` for
   `j = 1, …, J`, then `(1/J) Σ_j c_j ≤ δ_* r² (J + 1)(J + 2) L/12`.
   `wPc_stepsIVProcession_bound`: the procession-normalized value `stepsIVProcession` of
   `StepsIVtoVII`, with `λ = f` and the costs `C` of the summands of `j + 1` factors, is at most
   `δ_* r² (l^⋇ + 1)(l^⋇ + 2) log p/12` when `δ ∈ {0, δ_*}`.
6. *At most one factor with positive different order.* `wPc_index_one`: for finite extensions
   `K_i` with integral bases `b_i` and `v_p(disc b_i) = 0` for all `i ≠ i₀`,
   `[(R_I)^∼ : R_I] = 1` and `R_I = (R_I)^∼` as sets; `wPc_muLog_integers_zero`:
   `μ^log(R_I) = 0` for every measure.
   `wPc_zpTensor_normal`: the image of `⊗_{ℤ_p} R_i` under `packetIdMap` is
   `packetNormalizationSet`, and every element of the packet integral over `⊗_{ℤ_p} R_i` lies in
   that image (the ring is normal in its total ring of fractions, by `packetId_isLocalization`).

## Where the cost sits in IUT IV

On page 14 the proof of Proposition 1.4 (iii) writes the log-volume of
`p^{⌊λ − 𝔡_I − a_I⌋} · log_p(R_I^×)` as a sum containing the term `μ^log(R_I)` and then uses
`μ^log(R_I) ≤ μ^log((R_I)^∼) = 0`. So `−C = μ^log(R_I)` stands on the upper-bound side of the
first inequality of (iii), and the proof drops it. Step (v) (pages 27 and 28) uses the second
inequality of (iii), stated on the container `p^{⌊λ − 𝔡_I − a_I⌋ − b_I} · (R_I)^∼`, whose
log-volume is measured from `μ^log((R_I)^∼) = 0`; that inequality contains no term
`μ^log(R_I)`, so adding `C` to the bound of Step (v) would add a term the printed bound does not
have. Whether the term `𝔡_I` (through the inclusions of Proposition 1.2 (ii), which page 14
cites and which was not read for this file) pays for `C` is not established here. Nothing here
adds `C` to that bound.

## Not proved

* No family of the papers is instantiated: `V`, the fields `F v`, `K v`, the integral bases and
  the levels are inputs. No dependence on the prime `l`, on the height or on the place `v_ℚ` is
  bounded here, and nothing says the bounds are small.
* The capsule sizes `j + 1`, `j = 1, …, l^⋇`, are the reading of page 27 used by
  `StepsIVtoVII`; IUT III Proposition 3.4 was not read for this file.
* Which normalization the hull step of IUT III, Corollary 3.12 uses, and whether a region of the
  papers is the product `Π_t R_t`.
* That `v_p(disc b_i) = 0` is equivalent to `K_i/ℚ_p` unramified (used in words only, for Step
  (vi)).
-/

namespace IUT.PaperIII.Corollary312

open MeasureTheory IUT.Prerequisites.PadicVolume IUT.PaperIV.LocalFields
  IUT.Audit.TensorOrderIndex IUT.Audit.TensorOrderIndexMany IUT.Audit.TensorOrderIndexMixed

/-! ## 1. Means over tuples with product weights -/

section Mean

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq A]

/-- The product weight `∏_α ρ(t_α)` of a tuple `t : A → V`. -/
noncomputable def wPcProd (ρ : V → ℝ) (t : A → V) : ℝ := ∏ α, ρ (t α)

/-- The weighted sum `Σ_t (∏_α ρ(t_α)) · g(t)` over all tuples `t : A → V` (a finite sum; the mean
of `g` for the product weights when `Σ_v ρ(v) = 1`). -/
noncomputable def wPcMean (ρ : V → ℝ) (g : (A → V) → ℝ) : ℝ := ∑ t : A → V, wPcProd ρ t * g t

omit [Fintype V] [DecidableEq A] in
theorem wPcProd_nonneg {ρ : V → ℝ} (hρ : ∀ v, 0 ≤ ρ v) (t : A → V) : 0 ≤ wPcProd ρ t :=
  Finset.prod_nonneg fun α _ => hρ (t α)

/-- **Products factor**: `E ∏_α g_α(t_α) = ∏_α Σ_v ρ(v) g_α(v)`. -/
theorem wPcMean_prod (ρ : V → ℝ) (g : A → V → ℝ) :
    wPcMean ρ (fun t : A → V => ∏ α, g α (t α)) = ∏ α, ∑ v, ρ v * g α v := by
  unfold wPcMean wPcProd
  calc ∑ t : A → V, (∏ α, ρ (t α)) * ∏ α, g α (t α)
      = ∑ t : A → V, ∏ α, ρ (t α) * g α (t α) := by simp_rw [Finset.prod_mul_distrib]
    _ = ∏ α, ∑ v, ρ v * g α v := (Fintype.prod_sum (fun (α : A) (v : V) => ρ v * g α v)).symm

/-- `E ∏_α g(t_α) = (Σ_v ρ(v) g(v)) ^ |A|`. -/
theorem wPcMean_prod_const (ρ g : V → ℝ) :
    wPcMean ρ (fun t : A → V => ∏ α, g (t α)) = (∑ v, ρ v * g v) ^ Fintype.card A := by
  rw [wPcMean_prod ρ (fun _ => g), Finset.prod_const, Finset.card_univ]

/-- **The product weights sum to one**: `Σ_t ∏_α ρ(t_α) = 1` when `Σ_v ρ(v) = 1`. -/
theorem wPcMean_one {ρ : V → ℝ} (hρ : ∑ v, ρ v = 1) :
    wPcMean (A := A) ρ (fun _ => 1) = 1 := by
  have h := wPcMean_prod_const (A := A) ρ (fun _ => 1)
  simp only [Finset.prod_const_one, mul_one, hρ, one_pow] at h
  exact h

/-- **The marginal**: `E g(t_β) = Σ_v ρ(v) g(v)` when `Σ_v ρ(v) = 1`. -/
theorem wPcMean_eval {ρ : V → ℝ} (hρ : ∑ v, ρ v = 1) (β : A) (h : V → ℝ) :
    wPcMean ρ (fun t : A → V => h (t β)) = ∑ v, ρ v * h v := by
  calc wPcMean ρ (fun t : A → V => h (t β))
      = wPcMean ρ (fun t : A → V => ∏ α, (if α = β then h (t α) else 1)) := by
        congr 1
        funext t
        rw [Finset.prod_ite_eq']
        simp
    _ = ∏ α, ∑ v, ρ v * (if α = β then h v else 1) :=
        wPcMean_prod ρ (fun α v => if α = β then h v else 1)
    _ = ∏ α, (if α = β then ∑ v, ρ v * h v else 1) := by
        refine Finset.prod_congr rfl fun α _ => ?_
        by_cases hab : α = β
        · simp [hab]
        · simp [hab, hρ]
    _ = ∑ v, ρ v * h v := by
        rw [Finset.prod_ite_eq']
        simp

theorem wPcMean_add (ρ : V → ℝ) (g g' : (A → V) → ℝ) :
    wPcMean ρ (fun t => g t + g' t) = wPcMean ρ g + wPcMean ρ g' := by
  simp only [wPcMean, mul_add, Finset.sum_add_distrib]

theorem wPcMean_sub (ρ : V → ℝ) (g g' : (A → V) → ℝ) :
    wPcMean ρ (fun t => g t - g' t) = wPcMean ρ g - wPcMean ρ g' := by
  simp only [wPcMean, mul_sub, Finset.sum_sub_distrib]

theorem wPcMean_neg (ρ : V → ℝ) (g : (A → V) → ℝ) :
    wPcMean ρ (fun t => -g t) = -wPcMean ρ g := by
  simp only [wPcMean, mul_neg, Finset.sum_neg_distrib]

theorem wPcMean_const_mul (ρ : V → ℝ) (c : ℝ) (g : (A → V) → ℝ) :
    wPcMean ρ (fun t => c * g t) = c * wPcMean ρ g := by
  unfold wPcMean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem wPcMean_finsetSum (ρ : V → ℝ) (s : Finset ℕ) (g : ℕ → (A → V) → ℝ) :
    wPcMean ρ (fun t => ∑ k ∈ s, g k t) = ∑ k ∈ s, wPcMean ρ (g k) := by
  unfold wPcMean
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem wPcMean_mono {ρ : V → ℝ} (hρ : ∀ v, 0 ≤ ρ v) {g g' : (A → V) → ℝ}
    (h : ∀ t, g t ≤ g' t) : wPcMean ρ g ≤ wPcMean ρ g' :=
  Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (wPcProd_nonneg hρ t)

theorem wPcMean_nonneg {ρ : V → ℝ} (hρ : ∀ v, 0 ≤ ρ v) {g : (A → V) → ℝ}
    (h : ∀ t, 0 ≤ g t) : 0 ≤ wPcMean ρ g :=
  Finset.sum_nonneg fun t _ => mul_nonneg (wPcProd_nonneg hρ t) (h t)

/-- **Sums over the slots**: `E Σ_α g(t_α) = |A| · Σ_v ρ(v) g(v)` when `Σ_v ρ(v) = 1`. -/
theorem wPcMean_sum_eval {ρ : V → ℝ} (hρ : ∑ v, ρ v = 1) (h : V → ℝ) :
    wPcMean ρ (fun t : A → V => ∑ α, h (t α)) = Fintype.card A * ∑ v, ρ v * h v := by
  have : wPcMean ρ (fun t : A → V => ∑ α, h (t α)) =
      ∑ α : A, wPcMean ρ (fun t : A → V => h (t α)) := by
    unfold wPcMean
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [this, Finset.sum_congr rfl fun α _ => wPcMean_eval hρ α h, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

/-- **One indicator**: for `χ : V → ℝ` (an indicator in the applications) with mass
`r = Σ_v ρ(v) χ(v)`, `E (Σ_α χ(t_α) − 1 + ∏_α (1 − χ(t_α))) = n r − 1 + (1 − r) ^ n`. -/
theorem wPc_mean_indicator {ρ : V → ℝ} (hρ : ∑ v, ρ v = 1) (χ : V → ℝ) :
    wPcMean ρ (fun t : A → V => (∑ α, χ (t α)) - 1 + ∏ α, (1 - χ (t α))) =
      Fintype.card A * ∑ v, ρ v * χ v - 1 + (1 - ∑ v, ρ v * χ v) ^ Fintype.card A := by
  calc wPcMean ρ (fun t : A → V => (∑ α, χ (t α)) - 1 + ∏ α, (1 - χ (t α)))
      = wPcMean ρ (fun t : A → V => ∑ α, χ (t α)) - wPcMean ρ (fun _ : A → V => (1 : ℝ)) +
          wPcMean ρ (fun t : A → V => ∏ α, (1 - χ (t α))) := by
        rw [wPcMean_add, wPcMean_sub]
    _ = Fintype.card A * ∑ v, ρ v * χ v - 1 + (∑ v, ρ v * (1 - χ v)) ^ Fintype.card A := by
        rw [wPcMean_sum_eval hρ, wPcMean_one hρ]
        congr 1
        exact wPcMean_prod_const ρ (fun v => 1 - χ v)
    _ = _ := by simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hρ]

end Mean

/-! ## 2. The weights of page 94 are product weights -/

section Weights

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq A]

/-- `ρ(v) = f(v) / Σ_w f(w)`, with `f(v) = [(F_mod)_v : ℚ_p]`. -/
noncomputable def wPcRho (f : V → ℕ) (v : V) : ℝ := (f v : ℝ) / ∑ w, (f w : ℝ)

theorem wPcRho_nonneg (f : V → ℕ) (v : V) : 0 ≤ wPcRho f v := by
  unfold wPcRho
  positivity

theorem wPcRho_sum [Nonempty V] {f : V → ℕ} (hf : ∀ v, 0 < f v) : ∑ v, wPcRho f v = 1 := by
  have hF : (∑ w, (f w : ℝ)) ≠ 0 :=
    (Finset.sum_pos (fun w _ => by exact_mod_cast hf w) Finset.univ_nonempty).ne'
  simp only [wPcRho]
  rw [← Finset.sum_div, div_self hF]

/-- **The factors `[K_v : (F_mod)_v]` cancel**: `w_t · D_t = ∏_α ρ(t_α)` with
`ρ(v) = f(v) / Σ_w f(w)`, for the weight `wPktWeight` of page 94 and the dimension `wPktDim` of
the summand. -/
theorem wPc_weight_dim [Nonempty V] {e f : V → ℕ} (he : ∀ v, 0 < e v) (hf : ∀ v, 0 < f v)
    (t : A → V) : wPktWeight e f t * (wPktDim e f t : ℝ) = wPcProd (wPcRho f) t := by
  have hE : (∏ α, (e (t α) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun α _ => by exact_mod_cast (he (t α)).ne'
  have hF : (∑ w, (f w : ℝ)) ≠ 0 :=
    (Finset.sum_pos (fun w _ => by exact_mod_cast hf w) Finset.univ_nonempty).ne'
  rw [wPktWeight, wPktDim, wPktDenom_eq_pow, wPcProd]
  simp only [wPcRho]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  push_cast
  rw [Finset.prod_mul_distrib]
  field_simp

/-- **The weighted sum is a product-weight sum**: `Σ_t w_t D_t g(t) = Σ_t ∏_α ρ(t_α) g(t)`. -/
theorem wPc_weight_dim_sum_mul [Nonempty V] {e f : V → ℕ} (he : ∀ v, 0 < e v)
    (hf : ∀ v, 0 < f v) (g : (A → V) → ℝ) :
    ∑ t : A → V, wPktWeight e f t * (wPktDim e f t : ℝ) * g t = wPcMean (wPcRho f) g := by
  unfold wPcMean
  exact Finset.sum_congr rfl fun t _ => by rw [wPc_weight_dim he hf]

/-- **The average over collections of `StepsIVtoVII` is this mean**: with `λ_v = f(v)` (Step (v),
page 28: `λ_e = [(F_mod)_v : ℚ_{v_ℚ}]`), `stepsIVCollectionAvg λ n b = Σ_t ∏_i ρ(t_i) b(t)`. -/
theorem wPc_collectionAvg_eq (f : V → ℕ) (n : ℕ) (b : (Fin n → V) → ℝ) :
    IUT.PaperIV.Theorem1_10.stepsIVCollectionAvg (fun v => (f v : ℝ)) n b =
      wPcMean (wPcRho f) b := by
  unfold IUT.PaperIV.Theorem1_10.stepsIVCollectionAvg wPcMean
  rw [IUT.PaperIV.Proposition1_7.sum_lamProd, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [wPcProd, wPcRho, IUT.PaperIV.Proposition1_7.lamProd, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

end Weights

/-! ## 3. The mean of the cost, abstractly -/

section Abstract

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq A]

/-- **The mean of a cost bounded by `(L/2)(Σ δ − max δ)`**: if `C_t ≤ (L/2)(Σ_α δ(t_α) −
max_α δ(t_α))` for every tuple, then `E C ≤ (L/2)(n Σ_v ρ(v) δ(v) − E max_α δ(t_α))`. -/
theorem wPc_mean_cost_le [Nonempty A] {ρ : V → ℝ} (hρ0 : ∀ v, 0 ≤ ρ v) (hρ : ∑ v, ρ v = 1)
    (δ : V → ℝ) (L : ℝ) (C : (A → V) → ℝ)
    (hC : ∀ t, C t ≤ L / 2 * (∑ α, δ (t α) -
      Finset.univ.sup' Finset.univ_nonempty (fun α => δ (t α)))) :
    wPcMean ρ C ≤ L / 2 * (Fintype.card A * ∑ v, ρ v * δ v -
      wPcMean ρ (fun t : A → V => Finset.univ.sup' Finset.univ_nonempty (fun α => δ (t α)))) := by
  calc wPcMean ρ C ≤ wPcMean ρ (fun t => L / 2 * (∑ α, δ (t α) -
        Finset.univ.sup' Finset.univ_nonempty (fun α => δ (t α)))) := wPcMean_mono hρ0 hC
    _ = _ := by rw [wPcMean_const_mul, wPcMean_sub, wPcMean_sum_eval hρ]

/-- The tail mass `r(s) = Σ_v ρ(v) [s ≤ δ(v)]`. -/
noncomputable def wPcTail (ρ δ : V → ℝ) (s : ℝ) : ℝ := ∑ v, ρ v * if s ≤ δ v then 1 else 0

omit [Fintype V] in
/-- **A level is the sum of the steps below it**: for strictly increasing levels with `t_0 = 0`
and `j ≤ m`, `t_j = Σ_{k < m} (t_{k+1} − t_k) [t_{k+1} ≤ t_j]`. -/
theorem wPc_level_repr {lv : ℕ → ℝ} (hlv : StrictMono lv) (h0 : lv 0 = 0) {m j : ℕ}
    (hj : j ≤ m) :
    lv j = ∑ k ∈ Finset.range m, (lv (k + 1) - lv k) * if lv (k + 1) ≤ lv j then 1 else 0 := by
  have hterm : ∀ k ∈ Finset.range m,
      (lv (k + 1) - lv k) * (if lv (k + 1) ≤ lv j then (1 : ℝ) else 0) =
        if k < j then lv (k + 1) - lv k else 0 := by
    intro k _
    by_cases hk : k < j
    · rw [ite_eq_left (hlv.le_iff_le.2 (by omega)), ite_eq_left hk, mul_one]
    · rw [ite_eq_right (fun h => hk (by have := hlv.le_iff_le.1 h; omega)), ite_eq_right hk,
        mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hf : (Finset.range m).filter (fun k => k < j) = Finset.range j := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf, Finset.sum_range_sub, h0, sub_zero]

omit [Fintype V] [DecidableEq A] in
/-- **The gap `Σ δ − max δ` by levels**, for one tuple: with `s_k = t_{k+1}`,
`Σ_α δ(t_α) − max_α δ(t_α) = Σ_k (t_{k+1} − t_k)(Σ_α [s_k ≤ δ(t_α)] − 1 + ∏_α (1 − [s_k ≤
δ(t_α)]))`, when every value of `δ` is one of the levels `t_0, …, t_m`. -/
theorem wPc_gap_levels [Nonempty A] {δ : V → ℝ} {lv : ℕ → ℝ} (hlv : StrictMono lv)
    (h0 : lv 0 = 0) {m : ℕ} (hδ : ∀ v, ∃ k ≤ m, δ v = lv k) (t : A → V) :
    ∑ α, δ (t α) - Finset.univ.sup' Finset.univ_nonempty (fun α => δ (t α)) =
      ∑ k ∈ Finset.range m, (lv (k + 1) - lv k) *
        ((∑ α, if lv (k + 1) ≤ δ (t α) then (1 : ℝ) else 0) - 1 +
          ∏ α, (1 - if lv (k + 1) ≤ δ (t α) then (1 : ℝ) else 0)) := by
  have hrep : ∀ x, (∃ k ≤ m, x = lv k) →
      x = ∑ k ∈ Finset.range m, (lv (k + 1) - lv k) * if lv (k + 1) ≤ x then 1 else 0 := by
    rintro x ⟨j, hj, rfl⟩
    exact wPc_level_repr hlv h0 hj
  obtain ⟨α₀, -, hα₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun α => δ (t α))
  set M := Finset.univ.sup' Finset.univ_nonempty (fun α => δ (t α)) with hM
  have hMrep := hrep M (by rw [hα₀]; exact hδ (t α₀))
  have hind : ∀ s : ℝ, (if s ≤ M then (1 : ℝ) else 0) =
      1 - ∏ α, (1 - if s ≤ δ (t α) then (1 : ℝ) else 0) := by
    intro s
    by_cases hs : ∃ α, s ≤ δ (t α)
    · obtain ⟨α, hα⟩ := hs
      have hsM : s ≤ M := Finset.le_sup'_of_le _ (Finset.mem_univ α) hα
      rw [ite_eq_left hsM,
        Finset.prod_eq_zero (Finset.mem_univ α) (by rw [ite_eq_left hα, sub_self]), sub_zero]
    · simp only [not_exists, not_le] at hs
      have hsM : ¬ s ≤ M := by
        rw [hα₀]
        exact not_le.2 (hs α₀)
      rw [ite_eq_right hsM,
        Finset.prod_eq_one (fun α _ => by rw [ite_eq_right (not_le.2 (hs α)), sub_zero]),
        sub_self]
  calc ∑ α, δ (t α) - M
      = ∑ α, (∑ k ∈ Finset.range m, (lv (k + 1) - lv k) *
            if lv (k + 1) ≤ δ (t α) then (1 : ℝ) else 0) -
          ∑ k ∈ Finset.range m, (lv (k + 1) - lv k) * if lv (k + 1) ≤ M then (1 : ℝ) else 0 := by
        congr 1
        exact Finset.sum_congr rfl fun α _ => hrep _ (hδ (t α))
    _ = _ := by
        rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hind, ← Finset.mul_sum]
        ring

/-- **The tail formula** (an equality): for levels `0 = t_0 < … < t_m` containing every value of
`δ` and `Σ_v ρ(v) = 1`,
`n Σ_v ρ(v) δ(v) − E max_α δ(t_α) = Σ_k (t_{k+1} − t_k)(n r_{k+1} − 1 + (1 − r_{k+1}) ^ n)`. -/
theorem wPc_mean_gap_levels [Nonempty A] {ρ δ : V → ℝ} (hρ : ∑ v, ρ v = 1) {lv : ℕ → ℝ}
    (hlv : StrictMono lv) (h0 : lv 0 = 0) {m : ℕ} (hδ : ∀ v, ∃ k ≤ m, δ v = lv k) :
    Fintype.card A * ∑ v, ρ v * δ v -
        wPcMean ρ (fun t : A → V => Finset.univ.sup' Finset.univ_nonempty (fun α => δ (t α))) =
      ∑ k ∈ Finset.range m, (lv (k + 1) - lv k) * (Fintype.card A * wPcTail ρ δ (lv (k + 1)) -
        1 + (1 - wPcTail ρ δ (lv (k + 1))) ^ Fintype.card A) := by
  have hgap := fun t => wPc_gap_levels (A := A) hlv h0 hδ t
  calc (Fintype.card A : ℝ) * ∑ v, ρ v * δ v -
        wPcMean ρ (fun t : A → V => Finset.univ.sup' Finset.univ_nonempty (fun α => δ (t α)))
      = wPcMean ρ (fun t : A → V => ∑ α, δ (t α) -
          Finset.univ.sup' Finset.univ_nonempty (fun α => δ (t α))) := by
        rw [wPcMean_sub, wPcMean_sum_eval hρ]
    _ = ∑ k ∈ Finset.range m, (lv (k + 1) - lv k) * wPcMean ρ (fun t : A → V =>
          (∑ α, if lv (k + 1) ≤ δ (t α) then (1 : ℝ) else 0) - 1 +
            ∏ α, (1 - if lv (k + 1) ≤ δ (t α) then (1 : ℝ) else 0)) := by
        simp_rw [hgap]
        rw [wPcMean_finsetSum]
        simp_rw [wPcMean_const_mul]
    _ = _ := Finset.sum_congr rfl fun k _ => by
        congr 1
        exact wPc_mean_indicator hρ (fun v => if lv (k + 1) ≤ δ v then (1 : ℝ) else 0)

/-- **The cost by levels**: `E C ≤ (L/2) Σ_k (t_{k+1} − t_k)(n r_{k+1} − 1 + (1 − r_{k+1}) ^ n)`
for any cost bounded by `(L/2)(Σ δ − max δ)`. -/
theorem wPc_mean_cost_levels [Nonempty A] {ρ : V → ℝ} (hρ0 : ∀ v, 0 ≤ ρ v)
    (hρ : ∑ v, ρ v = 1) (δ : V → ℝ) {lv : ℕ → ℝ} (hlv : StrictMono lv) (h0 : lv 0 = 0) {m : ℕ}
    (hδ : ∀ v, ∃ k ≤ m, δ v = lv k) (L : ℝ) (C : (A → V) → ℝ)
    (hC : ∀ t, C t ≤ L / 2 * (∑ α, δ (t α) -
      Finset.univ.sup' Finset.univ_nonempty (fun α => δ (t α)))) :
    wPcMean ρ C ≤ L / 2 * ∑ k ∈ Finset.range m, (lv (k + 1) - lv k) *
      (Fintype.card A * wPcTail ρ δ (lv (k + 1)) - 1 +
        (1 - wPcTail ρ δ (lv (k + 1))) ^ Fintype.card A) := by
  calc wPcMean ρ C ≤ _ := wPc_mean_cost_le hρ0 hρ δ L C hC
    _ = _ := by rw [wPc_mean_gap_levels hρ hlv h0 hδ]

/-- **The quadratic bound**: `n r − 1 + (1 − r) ^ n ≤ n (n − 1) r² / 2` for `0 ≤ r ≤ 1`. -/
theorem wPc_tail_quadratic (n : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    n * r - 1 + (1 - r) ^ n ≤ n * (n - 1) * r ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hq : 0 ≤ 1 - r := by linarith
    have hnn : (0 : ℝ) ≤ n * (n - 1) := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    have hstep : (1 - r) ^ (n + 1) ≤ (1 - n * r + n * (n - 1) * r ^ 2 / 2) * (1 - r) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (by linarith) hq
    push_cast
    nlinarith [mul_nonneg hnn (pow_nonneg h0 3)]

/-- **Two levels**: if `δ(v) ∈ {0, δ_*}` with `δ_* > 0` and `r = r(δ_*)` is the mass of the
positive level, any cost bounded by `(L/2)(Σ δ − max δ)` with `L ≥ 0` satisfies
`E C ≤ (L/2) δ_* (n r − 1 + (1 − r) ^ n) ≤ δ_* n (n − 1) r² L / 4`. -/
theorem wPc_mean_cost_two_levels [Nonempty A] {ρ δ : V → ℝ} (hρ0 : ∀ v, 0 ≤ ρ v)
    (hρ : ∑ v, ρ v = 1) {δs : ℝ} (hδs : 0 < δs) (hδ : ∀ v, δ v = 0 ∨ δ v = δs) {L : ℝ}
    (hL : 0 ≤ L) (C : (A → V) → ℝ)
    (hC : ∀ t, C t ≤ L / 2 * (∑ α, δ (t α) -
      Finset.univ.sup' Finset.univ_nonempty (fun α => δ (t α)))) :
    wPcMean ρ C ≤ L / 2 * (δs * (Fintype.card A * wPcTail ρ δ δs - 1 +
        (1 - wPcTail ρ δ δs) ^ Fintype.card A)) ∧
      wPcMean ρ C ≤
        δs * Fintype.card A * (Fintype.card A - 1) * wPcTail ρ δ δs ^ 2 * L / 4 := by
  have hlv : StrictMono (fun k : ℕ => δs * (k : ℝ)) := fun a b hab =>
    mul_lt_mul_of_pos_left (by exact_mod_cast hab) hδs
  have hlev : ∀ v, ∃ k ≤ 1, δ v = δs * ((k : ℕ) : ℝ) := fun v => by
    rcases hδ v with h | h
    · exact ⟨0, by omega, by simp [h]⟩
    · exact ⟨1, le_rfl, by simp [h]⟩
  have h1 := wPc_mean_cost_levels hρ0 hρ δ hlv (by simp) hlev L C hC
  simp only [Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, zero_add, mul_zero, mul_one,
    sub_zero] at h1
  have hr0 : 0 ≤ wPcTail ρ δ δs :=
    Finset.sum_nonneg fun v _ => mul_nonneg (hρ0 v) (by split_ifs <;> norm_num)
  have hr1 : wPcTail ρ δ δs ≤ 1 := by
    rw [← hρ]
    exact Finset.sum_le_sum fun v _ => by split_ifs <;> simp [hρ0 v]
  refine ⟨h1, h1.trans ?_⟩
  have hq := wPc_tail_quadratic (Fintype.card A) hr0 hr1
  have hLd : 0 ≤ L / 2 * δs := by positivity
  calc L / 2 * (δs * (Fintype.card A * wPcTail ρ δ δs - 1 +
        (1 - wPcTail ρ δ δs) ^ Fintype.card A))
      = L / 2 * δs * (Fintype.card A * wPcTail ρ δ δs - 1 +
        (1 - wPcTail ρ δ δs) ^ Fintype.card A) := by ring
    _ ≤ L / 2 * δs * (Fintype.card A * (Fintype.card A - 1) * wPcTail ρ δ δs ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hq hLd
    _ = _ := by ring

omit [Fintype V] [Fintype A] [DecidableEq A] in
/-- `Σ_{j=1}^J (j + 1) j = J (J + 1)(J + 2) / 3`. -/
theorem wPc_sum_Icc_mul (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, ((j : ℝ) + 1) * j = J * (J + 1) * (J + 2) / 3 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

omit [Fintype V] [Fintype A] [DecidableEq A] in
/-- **The procession average of the two-level bound**: if `c_j ≤ δ_* (j + 1) j r² L / 4` for
`j = 1, …, J` (`n = j + 1` factors), then `(1/J) Σ_j c_j ≤ δ_* r² (J + 1)(J + 2) L / 12`. -/
theorem wPc_procession_bound {J : ℕ} (hJ : 1 ≤ J) {δs r L : ℝ} (c : ℕ → ℝ)
    (hc : ∀ j ∈ Finset.Icc 1 J,
      c j ≤ δs * ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) * r ^ 2 * L / 4) :
    1 / (J : ℝ) * ∑ j ∈ Finset.Icc 1 J, c j ≤ δs * r ^ 2 * (J + 1) * (J + 2) * L / 12 := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hsum : ∑ j ∈ Finset.Icc 1 J, c j ≤
      ∑ j ∈ Finset.Icc 1 J, δs * r ^ 2 * L / 4 * (((j : ℝ) + 1) * j) :=
    Finset.sum_le_sum fun j hj => (hc j hj).trans_eq (by push_cast; ring)
  rw [← Finset.mul_sum, wPc_sum_Icc_mul] at hsum
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hJ']
  calc ∑ j ∈ Finset.Icc 1 J, c j ≤ _ := hsum
    _ = _ := by ring

end Abstract

/-! ## 4. The cost on the actual summands -/

section Real

variable (p : ℕ) [hp : Fact p.Prime] {V A : Type} [Fintype V] [Fintype A] [DecidableEq A]
  (F K : V → Type) [∀ v, Field (F v)] [∀ v, Field (K v)] [∀ v, Algebra ℚ_[p] (F v)]
  [∀ v, Algebra ℚ_[p] (K v)] [∀ v, Algebra (F v) (K v)] [∀ v, IsScalarTower ℚ_[p] (F v) (K v)]
  [∀ v, FiniteDimensional ℚ_[p] (F v)] [∀ v, FiniteDimensional (F v) (K v)]
  [∀ v, FiniteDimensional ℚ_[p] (K v)]

/-- The normalized different order `δ(v) = v_p(disc b_v) / [K_v : ℚ_p]` for a basis `b_v` of
`K_v`; for an integral basis it is the order `𝔡` of the different with `ord(p) = 1`
(`locDisc_valuation_discr`). -/
noncomputable def wPcDelta {κ : V → Type} [∀ v, Fintype (κ v)] [∀ v, DecidableEq (κ v)]
    (b : ∀ v, Module.Basis (κ v) ℚ_[p] (K v)) (v : V) : ℝ :=
  ((Algebra.discr ℚ_[p] (b v)).valuation : ℝ) / Module.finrank ℚ_[p] (K v)

variable [∀ t : A → V, MeasurableSpace (Fin (Module.finrank ℚ_[p] (wPktSummand p K t)) → ℚ_[p])]
  [hB : ∀ t : A → V, BorelSpace (Fin (Module.finrank ℚ_[p] (wPktSummand p K t)) → ℚ_[p])]
  (μ : ∀ t : A → V, Measure (Fin (Module.finrank ℚ_[p] (wPktSummand p K t)) → ℚ_[p]))
  [hμ : ∀ t, (μ t).IsAddHaarMeasure]

/-- **The index cost of a summand**: `C_t = −μ^log(R_t)`, with `R_t = tdManyIntegers` the span of
the integral pure tensors of `⊗_α K_{t_α}` and `μ^log` normalized at `(R_t)^∼` and divided by the
degree (IUT IV Proposition 1.4 (i), page 13). -/
noncomputable def wPcCost (t : A → V) : ℝ :=
  -padicPacketMuLog p (wPktSummand p K t) (μ t) (packetNormalizationSet p _)
    (tdManyIntegers p (fun α => K (t α)))

omit hB hμ in
/-- **The weighted log-volume with product weights** (target 1 on the definitions of
`WeightedPacket`): `wPktLogVol (X) = Σ_t ∏_α ρ(t_α) · μ^log_t(X_t)`, with `ρ(v) = f(v)/Σ_w f(w)`
and `μ^log_t` divided by the degree. -/
theorem wPc_logVol_eq_mean [Nonempty V] (X : ∀ t : A → V, Set (wPktSummand p K t)) :
    wPktLogVol p F K μ X = wPcMean (wPcRho (wPktF p F)) (fun t =>
      padicPacketMuLog p (wPktSummand p K t) (μ t) (packetNormalizationSet p _) (X t)) := by
  unfold wPktLogVol wPcMean
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [wPktSummandLogVol, wPkt_summand_finrank p F K, ← mul_assoc,
    wPc_weight_dim (wPktE_pos F K) (wPktF_pos p F)]

omit hB hμ in
/-- **The weighted log-volume of `Π_t R_t` is minus the mean cost**:
`−wPktLogVol(Π_t R_t) = Σ_t ∏_α ρ(t_α) C_t`. -/
theorem wPc_logVol_integers [Nonempty V] :
    -wPktLogVol p F K μ (fun t => tdManyIntegers p (fun α => K (t α))) =
      wPcMean (wPcRho (wPktF p F)) (wPcCost p K μ) := by
  rw [wPc_logVol_eq_mean p F K μ, ← wPcMean_neg]
  rfl

omit [Fintype V] in
/-- **The bound of `TensorOrderIndexMixed` for one summand**: `0 ≤ C_t ≤ (log p/2)(Σ_α δ(t_α) −
max_α δ(t_α))` (`tOrdMix_muLog_bound_packet`). -/
theorem wPcCost_bound [Nonempty A] {κ : V → Type} [∀ v, Fintype (κ v)] [∀ v, DecidableEq (κ v)]
    (b : ∀ v, Module.Basis (κ v) ℚ_[p] (K v)) (hb : ∀ v, tOrdIdxIntegralBasis p (b v))
    (t : A → V) :
    0 ≤ wPcCost p K μ t ∧ wPcCost p K μ t ≤ Real.log p / 2 * (∑ α, wPcDelta p K b (t α) -
      Finset.univ.sup' Finset.univ_nonempty (fun α => wPcDelta p K b (t α))) := by
  obtain ⟨h0, h1⟩ := tOrdMix_muLog_bound_packet (p := p) (K := fun α => K (t α)) (μ t)
    (fun α => b (t α)) (fun α => hb (t α))
  have h1' : wPcCost p K μ t ≤ (1 / 2) * (∑ α, wPcDelta p K b (t α) -
      Finset.univ.sup' Finset.univ_nonempty (fun α => wPcDelta p K b (t α))) * Real.log p := h1
  refine ⟨h0, h1'.trans_eq ?_⟩
  ring

/-- **Target 2 on the actual objects**: for nonempty `V`, `A` and integral bases `b_v`,
`0 ≤ −wPktLogVol(Π_t R_t) ≤ (log p/2)(n Σ_v ρ(v) δ(v) − Σ_t ∏_α ρ(t_α) max_α δ(t_α))`. -/
theorem wPc_logVol_integers_bound [Nonempty V] [Nonempty A] {κ : V → Type}
    [∀ v, Fintype (κ v)] [∀ v, DecidableEq (κ v)] (b : ∀ v, Module.Basis (κ v) ℚ_[p] (K v))
    (hb : ∀ v, tOrdIdxIntegralBasis p (b v)) :
    0 ≤ -wPktLogVol p F K μ (fun t => tdManyIntegers p (fun α => K (t α))) ∧
      -wPktLogVol p F K μ (fun t => tdManyIntegers p (fun α => K (t α))) ≤
        Real.log p / 2 * (Fintype.card A * ∑ v, wPcRho (wPktF p F) v * wPcDelta p K b v -
          wPcMean (wPcRho (wPktF p F)) (fun t : A → V =>
            Finset.univ.sup' Finset.univ_nonempty (fun α => wPcDelta p K b (t α)))) := by
  rw [wPc_logVol_integers p F K μ]
  exact ⟨wPcMean_nonneg (wPcRho_nonneg _) fun t => (wPcCost_bound p K μ b hb t).1,
    wPc_mean_cost_le (wPcRho_nonneg _) (wPcRho_sum (wPktF_pos p F)) _ _ _
      fun t => (wPcCost_bound p K μ b hb t).2⟩

/-- **Two levels on the actual objects**: if every `δ(v)` is `0` or `δ_* > 0`, with
`r = Σ_v ρ(v) [δ(v) = δ_*]`,
`−wPktLogVol(Π_t R_t) ≤ δ_* n (n − 1) r² log p / 4`. -/
theorem wPc_logVol_integers_two_levels [Nonempty V] [Nonempty A] {κ : V → Type}
    [∀ v, Fintype (κ v)] [∀ v, DecidableEq (κ v)] (b : ∀ v, Module.Basis (κ v) ℚ_[p] (K v))
    (hb : ∀ v, tOrdIdxIntegralBasis p (b v)) {δs : ℝ} (hδs : 0 < δs)
    (hδ : ∀ v, wPcDelta p K b v = 0 ∨ wPcDelta p K b v = δs) :
    -wPktLogVol p F K μ (fun t => tdManyIntegers p (fun α => K (t α))) ≤
      δs * Fintype.card A * (Fintype.card A - 1) *
        wPcTail (wPcRho (wPktF p F)) (wPcDelta p K b) δs ^ 2 * Real.log p / 4 := by
  have hL : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.out.one_lt.le)
  rw [wPc_logVol_integers p F K μ]
  exact (wPc_mean_cost_two_levels (wPcRho_nonneg _) (wPcRho_sum (wPktF_pos p F)) hδs hδ hL
    (wPcCost p K μ) fun t => (wPcCost_bound p K μ b hb t).2).2

end Real

/-! ## 5. The procession average of `StepsIVtoVII` -/

section Procession

variable (p : ℕ) [hp : Fact p.Prime] {V : Type} [Fintype V]
  (F K : V → Type) [∀ v, Field (F v)] [∀ v, Field (K v)] [∀ v, Algebra ℚ_[p] (F v)]
  [∀ v, Algebra ℚ_[p] (K v)] [hA : ∀ v, Algebra (F v) (K v)]
  [hT : ∀ v, IsScalarTower ℚ_[p] (F v) (K v)]
  [∀ v, FiniteDimensional ℚ_[p] (F v)] [hFK : ∀ v, FiniteDimensional (F v) (K v)]
  [∀ v, FiniteDimensional ℚ_[p] (K v)]
  [∀ (j : ℕ) (t : Fin (j + 1) → V),
    MeasurableSpace (Fin (Module.finrank ℚ_[p] (wPktSummand p K t)) → ℚ_[p])]
  [∀ (j : ℕ) (t : Fin (j + 1) → V),
    BorelSpace (Fin (Module.finrank ℚ_[p] (wPktSummand p K t)) → ℚ_[p])]
  (μ : ∀ (j : ℕ) (t : Fin (j + 1) → V),
    Measure (Fin (Module.finrank ℚ_[p] (wPktSummand p K t)) → ℚ_[p]))
  [∀ j t, (μ j t).IsAddHaarMeasure]

omit hA hT hFK in
/-- **The procession-normalized cost, two levels** (target 5 on the actual objects): with the
weights `λ_v = [(F_mod)_v : ℚ_p]` of Step (v) and the cost `C` of the summands of `j + 1`
factors, `j = 1, …, l^⋇`, if every `δ(v)` is `0` or `δ_* > 0` then
`stepsIVProcession λ l^⋇ C ≤ δ_* r² (l^⋇ + 1)(l^⋇ + 2) log p / 12`. -/
theorem wPc_stepsIVProcession_bound [Nonempty V] {κ : V → Type} [∀ v, Fintype (κ v)]
    [∀ v, DecidableEq (κ v)] (b : ∀ v, Module.Basis (κ v) ℚ_[p] (K v))
    (hb : ∀ v, tOrdIdxIntegralBasis p (b v)) {δs : ℝ} (hδs : 0 < δs)
    (hδ : ∀ v, wPcDelta p K b v = 0 ∨ wPcDelta p K b v = δs) {lstar : ℕ} (hl : 1 ≤ lstar) :
    IUT.PaperIV.Theorem1_10.stepsIVProcession (fun v => (wPktF p F v : ℝ)) lstar
        (fun j t => wPcCost p K (μ j) t) ≤
      δs * wPcTail (wPcRho (wPktF p F)) (wPcDelta p K b) δs ^ 2 * (lstar + 1) * (lstar + 2) *
        Real.log p / 12 := by
  have hL : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.out.one_lt.le)
  unfold IUT.PaperIV.Theorem1_10.stepsIVProcession
  refine wPc_procession_bound hl _ fun j _ => ?_
  rw [wPc_collectionAvg_eq]
  have h := (wPc_mean_cost_two_levels (A := Fin (j + 1)) (wPcRho_nonneg _)
    (wPcRho_sum (wPktF_pos p F)) hδs hδ hL (wPcCost p K (μ j))
    fun t => (wPcCost_bound p K (μ j) b hb t).2).2
  rw [Fintype.card_fin] at h
  exact h

end Procession

/-! ## 6. At most one factor with positive different order: `R_I` is normal -/

section Normal

variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ι → Type} [∀ i, Field (K i)] [∀ i, Algebra ℚ_[p] (K i)]
  [∀ i, FiniteDimensional ℚ_[p] (K i)]
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- **At most one factor with positive different order**: for finite extensions `K_i` of `ℚ_p`
with integral bases `b_i` and `v_p(disc b_i) = 0` for every `i ≠ i₀`, the index
`[(R_I)^∼ : R_I]` is `1` and `R_I = (R_I)^∼` as sets (`tdManyIntegers = packetNormalizationSet`).
The index is computed through
`tOrdMix_lattices_many` and `tOrdMany_muLog_lattice`, with the bound of `tOrdMix_muLog_bound` at
`i₀`, which is `0` here. -/
theorem wPc_index_one (b : ∀ i, Module.Basis (κ i) ℚ_[p] (K i))
    (hb : ∀ i, tOrdIdxIntegralBasis p (b i)) (i₀ : ι)
    (h0 : ∀ i, i ≠ i₀ → (Algebra.discr ℚ_[p] (b i)).valuation = 0) :
    (tOrdManyRingGrp p K i₀).relIndex (tOrdManyNormGrp p (PiTensorProduct ℚ_[p] K)) = 1 ∧
      tdManyIntegers p K = packetNormalizationSet p (PiTensorProduct ℚ_[p] K) := by
  classical
  let : MeasurableSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p]) :=
    borel _
  have : BorelSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p]) := ⟨rfl⟩
  obtain ⟨J', hJ', A', hF, hA, e, hs⟩ := packet_equiv_pi (p := p) (K := K)
  have hfd : ∀ j, FiniteDimensional ℚ_[p] (A' j) := fun j => (hs j).2
  have hex : ∀ j, ∃ (n : ℕ) (c : Module.Basis (Fin n) ℚ_[p] (A' j)),
      tOrdIdxIntegralBasis p c := fun j => tOrdIdx_exists_integralBasis (p := p) (A' j)
  choose n c hc using hex
  obtain ⟨hlo, hhi⟩ := tOrdMix_muLog_bound (Measure.addHaar) i₀ b hb e c hc
  have hsum : ∑ i, ((Algebra.discr ℚ_[p] (b i)).valuation : ℝ) / Module.finrank ℚ_[p] (K i) =
      ((Algebra.discr ℚ_[p] (b i₀)).valuation : ℝ) / Module.finrank ℚ_[p] (K i₀) :=
    Finset.sum_eq_single i₀ (fun i _ hi => by rw [h0 i hi]; simp)
      (fun h => absurd (Finset.mem_univ i₀) h)
  rw [hsum, sub_self, mul_zero, zero_mul] at hhi
  have hzero : padicPacketMuLog p (PiTensorProduct ℚ_[p] K) Measure.addHaar
      (packetNormalizationSet p (PiTensorProduct ℚ_[p] K)) (tdManyIntegers p K) = 0 := by
    linarith
  obtain ⟨N, hR, hN, -⟩ := tOrdMix_lattices_many p K A' i₀ b hb e c hc
  have hle : tOrdIdxLattice (Basis.piTensorProduct b) ≤ tOrdIdxLattice N := by
    rw [← hR, ← hN]
    exact fun z hz => tdMany_integers_subset p K hz
  have hsq := tOrdMix_relIndex_sq_many p K A' i₀ b hb e c hc
  rw [hR, hN] at hsq
  rw [← tOrdManyRingGrp_coe p K i₀, ← tOrdManyNormGrp_coe, hR, hN,
    tOrdMany_muLog_lattice p _ _ _ hle] at hzero
  have hpos : (0 : ℝ) < Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K) := by
    rw [packet_finrank p K]
    push_cast
    exact Finset.prod_pos fun i _ => by exact_mod_cast Module.finrank_pos
  have hlog : Real.log ((tOrdIdxLattice (Basis.piTensorProduct b)).relIndex
      (tOrdIdxLattice N) : ℝ) = 0 := by
    rw [div_eq_zero_iff, neg_eq_zero] at hzero
    rcases hzero with h | h
    · exact h
    · exact absurd h hpos.ne'
  have hne : (tOrdIdxLattice (Basis.piTensorProduct b)).relIndex (tOrdIdxLattice N) ≠ 0 := by
    intro h0'
    rw [h0', Nat.cast_zero, zero_pow two_ne_zero] at hsq
    exact (zpow_pos (by exact_mod_cast hp.out.pos) _).ne' hsq.symm
  have hone : (tOrdIdxLattice (Basis.piTensorProduct b)).relIndex (tOrdIdxLattice N) = 1 := by
    rcases Real.log_eq_zero.1 hlog with h | h | h
    · exact absurd (by exact_mod_cast h) hne
    · exact_mod_cast h
    · have : (0 : ℝ) ≤ ((tOrdIdxLattice (Basis.piTensorProduct b)).relIndex
          (tOrdIdxLattice N) : ℝ) := Nat.cast_nonneg _
      linarith
  have hge : tOrdManyNormGrp p (PiTensorProduct ℚ_[p] K) ≤ tOrdManyRingGrp p K i₀ := by
    rw [hR, hN]
    exact AddSubgroup.relIndex_eq_one.1 hone
  exact ⟨by rw [hR, hN]; exact hone,
    Set.Subset.antisymm (tdMany_integers_subset p K) fun z hz => hge hz⟩

/-- **The cost is zero**: under the hypotheses of `wPc_index_one`, `μ^log(R_I) = 0` for every
measure on the coordinate space (the two sets are equal). -/
theorem wPc_muLog_integers_zero (b : ∀ i, Module.Basis (κ i) ℚ_[p] (K i))
    (hb : ∀ i, tOrdIdxIntegralBasis p (b i)) (i₀ : ι)
    (h0 : ∀ i, i ≠ i₀ → (Algebra.discr ℚ_[p] (b i)).valuation = 0)
    [MeasurableSpace (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p])]
    (ν : Measure (Fin (Module.finrank ℚ_[p] (PiTensorProduct ℚ_[p] K)) → ℚ_[p])) :
    padicPacketMuLog p (PiTensorProduct ℚ_[p] K) ν
      (packetNormalizationSet p (PiTensorProduct ℚ_[p] K)) (tdManyIntegers p K) = 0 := by
  rw [(wPc_index_one b hb i₀ h0).2]
  exact padicPacketMuLog_self p ν _

/-- **`⊗_{ℤ_p} R_i` is normal when at most one factor has positive different order**: under the
hypotheses of `wPc_index_one` and with the `ℤ_p`-algebra structures of `PacketIdentifications`,
the image of `R_I = ⊗_{ℤ_p} R_i` under `packetIdMap` is `packetNormalizationSet`, and every
element of the packet integral over `R_I` (through `packetIdMap`) lies in that image. With
`packetId_isLocalization` (the packet is the total ring of fractions of `R_I`), `R_I` is its own
normalization `(R_I)^∼` (Proposition 1.4 (i), page 13). -/
theorem wPc_zpTensor_normal [∀ i, Algebra ℤ_[p] (K i)] [∀ i, IsScalarTower ℤ_[p] ℚ_[p] (K i)]
    (b : ∀ i, Module.Basis (κ i) ℚ_[p] (K i)) (hb : ∀ i, tOrdIdxIntegralBasis p (b i)) (i₀ : ι)
    (h0 : ∀ i, i ≠ i₀ → (Algebra.discr ℚ_[p] (b i)).valuation = 0) :
    Set.range (packetIdMap p K) = packetNormalizationSet p (PiTensorProduct ℚ_[p] K) ∧
      ∀ w, (packetIdMap p K).toRingHom.IsIntegralElem w → w ∈ Set.range (packetIdMap p K) := by
  have : Nonempty ι := ⟨i₀⟩
  have hr : Set.range (packetIdMap p K) = packetNormalizationSet p (PiTensorProduct ℚ_[p] K) :=
    (packetId_range_eq p K).trans (wPc_index_one b hb i₀ h0).2
  refine ⟨hr, fun w hw => ?_⟩
  rw [hr]
  exact (packetId_isIntegralElem_iff p K w).1 hw

end Normal

end IUT.PaperIII.Corollary312
