import IUT.Audit.ScholzeStix.LossBudget

/-!
# The loss budget with an additive comparison loss measured relative to `Q`

Sources: S. Mochizuki, *Inter-universal Teichmüller Theory IV*, Theorem 1.10, page 23 (the
displayed `C_Θ`, `|log(q)| = (1/(2l))·log(𝔮)` and the final inequality) and page 29 (the
`q` coefficient `(l+1)/24` of Step (v)), only through `IUT.Audit.ScholzeStix.LossBudget`, whose
module docstring records the pages read and checked against rendered images for those
coefficients. Pages read for this file: none reread. Pages checked against rendered images for
this file: none. Every coefficient used here is a declaration of `LossBudget.lean`.

**No estimate here is proved for objects of the papers.** Every quantity is a free real number;
no operation of the papers is shown to supply the multiplicative loss `c` or the additive loss
`R` below. Every theorem of this file is real algebra or a limit of real functions, recorded as
a model test.

## The setting

As in `LossBudget.lean`, for `l > 0` let `A = (l + 1)/4` (`lossBudgetA`) and
`B = l(l + 1)/12` (`lossBudgetB`), and consider the pair of estimates
`−c·Q/(2l) − R ≤ T ≤ A·D − B·Q/(2l)` (`lossBudgetPair A B l Q D R c`). Here `R` is an additive
comparison loss of the lower estimate. It is not the quantity `E` of IUT IV that sits inside
`D_IV = (1 + 12·d/l)·D + 10·E`. For `Q > 0` the effective multiplicative loss is
`c_eff = c + 2l·R/Q` (`lossRelEff`): it absorbs `R` into the `q` side.

## Proved

1. `lossRel_lower_iff`, `lossRelPair_iff_eff`: for `l ≠ 0`, `Q ≠ 0` the lower estimate
   `−c·Q/(2l) − R ≤ T` is exactly `−c_eff·Q/(2l) ≤ T`, so the pair with `(c, R)` is the pair with
   `(c_eff, 0)`, for any coefficients `A`, `B`.
2. `lossRel_iff`: for `l > 0`, `Q > 0` the pair is satisfiable exactly when
   `(B − c_eff)·Q/(2l) ≤ A·D` (from `lossBudget_iff`).
3. `lossRel_iff_bound`: for `c_eff < B` this is `Q/6 ≤ B/(B − c_eff)·D` (from
   `lossBudget_iff_bound` at additive loss `0`).
4. `lossRel_bound_eps`: for `ε > 0`, `D ≥ 0` and `c_eff ≤ B·ε/(1 + ε)` the pair gives
   `Q/6 ≤ (1 + ε)·D`.
5. Families along real `l → ∞`. The exact identity
   `c_eff/B = c/B + 24·(R/(l·Q))·(l/(l + 1))` (`lossRel_eff_div_B`); so if `c(l)/B(l) → ρ` and
   `R(l)/(l·Q(l)) → η` with `Q(l) > 0` eventually, then `c_eff/B → ρ + 24·η`
   (`lossRel_tendsto_ratio`). If moreover `ρ + 24·η < 1`: eventually `c_eff < B`
   (`lossRel_eventually_lt`), the coefficient `B/(B − c_eff)` tends to `1/(1 − ρ − 24·η)`
   (`lossRel_tendsto_coeff`, from `lossBudget_tendsto_coeff`), and the finite statement behind
   the limit holds: for every `κ > 1/(1 − ρ − 24·η)`, if eventually `D(l) ≥ 0` and the pair
   holds, then eventually `Q(l)/6 ≤ κ·D(l)` (`lossRel_family_bound`). The condition
   `ρ + 24·η < 1` is used for this, not only `ρ + 24·η ≠ 1`.
6. The coefficients of IUT IV, as checked in `LossBudget.lean`. With
   `D_IV = (1 + 12·d/l)·D + 10·E` and `q = Q/(2l)`: the pair at `c = (l + 1)/l` with upper
   coefficient `B` and additive loss `R` holds exactly when `−(1 + 2l·R/Q) ≤ C_Θ`
   (`lossRel_iff_constant`); equivalently, the pair at `c = 1` with upper coefficient
   `B − 1/l` and additive loss `R` (`lossRel_one_iff_constant`). For `R = 0` these are
   `lossBudget_iff_constant` and `lossBudget_one_iff_constant`, the hypothesis `−1 ≤ C_Θ` of
   `IUT.PaperIV.Theorem1_10.final_inequality`. For `R > 0` the condition `−1 − 2l·R/Q ≤ C_Θ` is
   weaker than that hypothesis and does not feed `final_inequality`; for `R ≤ 0` it implies it
   (`lossRel_constant_of_nonpos`).

## Not proved

* No operation of the papers supplies `c` or `R` here: neither the transport between the two
  sides, nor the normalization, the hull, the union over an orbit, the procession average or
  the sum over places is shown to produce a loss of either form.
* No Diophantine statement: the relation between `l`, `Q` and the height, and bounds on `c` and
  `R` uniform in a family, are not addressed.

This file does not settle the dispute and takes no position on it.
-/

namespace IUT.Audit.ScholzeStix

open Filter Topology

/-- The effective multiplicative loss `c_eff = c + 2l·R/Q`: the additive loss `R` of the lower
estimate, rewritten as a loss on the `q` side. A model quantity on free reals. -/
noncomputable def lossRelEff (l Q R c : ℝ) : ℝ := c + 2 * l * R / Q

/-- **Item 1, the lower estimate.** For `l ≠ 0` and `Q ≠ 0`,
`−c·Q/(2l) − R ≤ T` holds exactly when `−c_eff·Q/(2l) ≤ T`. -/
theorem lossRel_lower_iff {l Q R c T : ℝ} (hl : l ≠ 0) (hQ : Q ≠ 0) :
    -c * Q / (2 * l) - R ≤ T ↔ -lossRelEff l Q R c * Q / (2 * l) ≤ T := by
  have e : -lossRelEff l Q R c * Q / (2 * l) = -c * Q / (2 * l) - R := by
    unfold lossRelEff; field_simp; ring
  rw [e]

/-- **Item 1, the pair.** For any coefficients `A`, `B`, `l ≠ 0` and `Q ≠ 0`, the pair with
multiplicative loss `c` and additive loss `R` is the pair with multiplicative loss `c_eff` and
no additive loss. -/
theorem lossRelPair_iff_eff (A B : ℝ) {l Q D R c : ℝ} (hl : l ≠ 0) (hQ : Q ≠ 0) :
    lossBudgetPair A B l Q D R c ↔ lossBudgetPair A B l Q D 0 (lossRelEff l Q R c) := by
  unfold lossBudgetPair
  refine exists_congr fun T => and_congr_left fun _ => ?_
  rw [sub_zero]
  exact lossRel_lower_iff hl hQ

/-- **Item 2.** For `l > 0` and `Q > 0`, with `A = (l+1)/4`, `B = l(l+1)/12`: the pair with
losses `c`, `R` is satisfiable exactly when `(B − c_eff)·Q/(2l) ≤ A·D`. -/
theorem lossRel_iff {l Q D R c : ℝ} (hl : 0 < l) (hQ : 0 < Q) :
    lossBudgetPair (lossBudgetA l) (lossBudgetB l) l Q D R c ↔
      (lossBudgetB l - lossRelEff l Q R c) * Q / (2 * l) ≤ lossBudgetA l * D := by
  rw [lossRelPair_iff_eff _ _ hl.ne' hQ.ne', lossBudget_iff, add_zero]

/-- **Item 3.** For `l > 0`, `Q > 0` and `c_eff < B`, the pair with losses `c`, `R` is
satisfiable exactly when `Q/6 ≤ B/(B − c_eff)·D`. -/
theorem lossRel_iff_bound {l Q D R c : ℝ} (hl : 0 < l) (hQ : 0 < Q)
    (hc : lossRelEff l Q R c < lossBudgetB l) :
    lossBudgetPair (lossBudgetA l) (lossBudgetB l) l Q D R c ↔
      Q / 6 ≤ lossBudgetB l / (lossBudgetB l - lossRelEff l Q R c) * D := by
  rw [lossRelPair_iff_eff _ _ hl.ne' hQ.ne', lossBudget_iff_bound hl hc, mul_zero, add_zero]

/-- **Item 4, an explicit criterion.** For `l > 0`, `Q > 0`, `ε > 0` and `D ≥ 0`: if
`c_eff ≤ B·ε/(1 + ε)`, the pair with losses `c`, `R` gives `Q/6 ≤ (1 + ε)·D`. -/
theorem lossRel_bound_eps {l Q D R c ε : ℝ} (hl : 0 < l) (hQ : 0 < Q) (hε : 0 < ε)
    (hD : 0 ≤ D) (hc : lossRelEff l Q R c ≤ lossBudgetB l * ε / (1 + ε))
    (h : lossBudgetPair (lossBudgetA l) (lossBudgetB l) l Q D R c) :
    Q / 6 ≤ (1 + ε) * D := by
  have hB := lossBudgetB_pos hl
  have h1ε : 0 < 1 + ε := by linarith
  have hc' : lossRelEff l Q R c * (1 + ε) ≤ lossBudgetB l * ε := by
    rwa [le_div_iff₀ h1ε] at hc
  have hlt : lossRelEff l Q R c < lossBudgetB l := by nlinarith
  have hpos : 0 < lossBudgetB l - lossRelEff l Q R c := sub_pos.mpr hlt
  have hcoef : lossBudgetB l / (lossBudgetB l - lossRelEff l Q R c) ≤ 1 + ε := by
    rw [div_le_iff₀ hpos]; nlinarith
  exact ((lossRel_iff_bound hl hQ hlt).mp h).trans (mul_le_mul_of_nonneg_right hcoef hD)

/-! ## Item 5: families along `l → ∞` -/

/-- **Item 5, the exact identity.** For `l > 0` and `Q ≠ 0`,
`c_eff/B = c/B + 24·(R/(l·Q))·(l/(l + 1))`. -/
theorem lossRel_eff_div_B {l Q R c : ℝ} (hl : 0 < l) (hQ : Q ≠ 0) :
    lossRelEff l Q R c / lossBudgetB l =
      c / lossBudgetB l + 24 * (R / (l * Q)) * (l / (l + 1)) := by
  have hl1 : l + 1 ≠ 0 := by linarith
  unfold lossRelEff lossBudgetB
  field_simp
  ring

/-- **Item 5, the effective ratio.** If `c(l)/B(l) → ρ`, `R(l)/(l·Q(l)) → η` and eventually
`Q(l) ≠ 0`, then `c_eff/B → ρ + 24·η`. -/
theorem lossRel_tendsto_ratio {c R Q : ℝ → ℝ} {ρ η : ℝ}
    (hρ : Tendsto (fun l => c l / lossBudgetB l) atTop (𝓝 ρ))
    (hη : Tendsto (fun l => R l / (l * Q l)) atTop (𝓝 η)) (hQ : ∀ᶠ l in atTop, Q l ≠ 0) :
    Tendsto (fun l => lossRelEff l (Q l) (R l) (c l) / lossBudgetB l) atTop
      (𝓝 (ρ + 24 * η)) := by
  have h := hρ.add ((hη.const_mul 24).mul lossBudget_tendsto_frac)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hQ] with l hl hQl
  exact (lossRel_eff_div_B hl hQl).symm

/-- **Item 5, below the threshold eventually.** Under the hypotheses of
`lossRel_tendsto_ratio` and `ρ + 24·η < 1`, eventually `c_eff < B`. -/
theorem lossRel_eventually_lt {c R Q : ℝ → ℝ} {ρ η : ℝ}
    (hρ : Tendsto (fun l => c l / lossBudgetB l) atTop (𝓝 ρ))
    (hη : Tendsto (fun l => R l / (l * Q l)) atTop (𝓝 η)) (hQ : ∀ᶠ l in atTop, Q l ≠ 0)
    (hlt : ρ + 24 * η < 1) :
    ∀ᶠ l in atTop, lossRelEff l (Q l) (R l) (c l) < lossBudgetB l := by
  filter_upwards [(lossRel_tendsto_ratio hρ hη hQ).eventually (gt_mem_nhds hlt),
    eventually_gt_atTop 0] with l h1 hl
  have hB := lossBudgetB_pos hl
  rwa [div_lt_one hB] at h1

/-- **Item 5, the limiting coefficient.** Under the hypotheses of `lossRel_tendsto_ratio` and
`ρ + 24·η < 1`, the coefficient `B/(B − c_eff)` tends to `(1 − ρ − 24·η)⁻¹`. -/
theorem lossRel_tendsto_coeff {c R Q : ℝ → ℝ} {ρ η : ℝ}
    (hρ : Tendsto (fun l => c l / lossBudgetB l) atTop (𝓝 ρ))
    (hη : Tendsto (fun l => R l / (l * Q l)) atTop (𝓝 η)) (hQ : ∀ᶠ l in atTop, Q l ≠ 0)
    (hlt : ρ + 24 * η < 1) :
    Tendsto (fun l => lossBudgetB l / (lossBudgetB l - lossRelEff l (Q l) (R l) (c l))) atTop
      (𝓝 (1 - ρ - 24 * η)⁻¹) := by
  have h := lossBudget_tendsto_coeff (c := fun l => lossRelEff l (Q l) (R l) (c l))
    (ne_of_lt hlt) (lossRel_tendsto_ratio hρ hη hQ)
  rwa [← sub_sub] at h

/-- **Item 5, the finite inequality behind the limit.** Under the hypotheses of
`lossRel_tendsto_ratio`, `ρ + 24·η < 1`, eventually `Q(l) > 0`, `D(l) ≥ 0` and the pair with
losses `c(l)`, `R(l)`: for every `κ > (1 − ρ − 24·η)⁻¹`, eventually `Q(l)/6 ≤ κ·D(l)`. -/
theorem lossRel_family_bound {c R Q D : ℝ → ℝ} {ρ η κ : ℝ}
    (hρ : Tendsto (fun l => c l / lossBudgetB l) atTop (𝓝 ρ))
    (hη : Tendsto (fun l => R l / (l * Q l)) atTop (𝓝 η)) (hQ : ∀ᶠ l in atTop, 0 < Q l)
    (hlt : ρ + 24 * η < 1) (hκ : (1 - ρ - 24 * η)⁻¹ < κ) (hD : ∀ᶠ l in atTop, 0 ≤ D l)
    (hpair : ∀ᶠ l in atTop,
      lossBudgetPair (lossBudgetA l) (lossBudgetB l) l (Q l) (D l) (R l) (c l)) :
    ∀ᶠ l in atTop, Q l / 6 ≤ κ * D l := by
  have hQ0 : ∀ᶠ l in atTop, Q l ≠ 0 := hQ.mono fun l h => h.ne'
  filter_upwards [(lossRel_tendsto_coeff hρ hη hQ0 hlt).eventually (gt_mem_nhds hκ),
    lossRel_eventually_lt hρ hη hQ0 hlt, eventually_gt_atTop 0, hQ, hD, hpair]
    with l hco hc hl hQl hDl hp
  exact ((lossRel_iff_bound hl hQl hc).mp hp).trans (mul_le_mul_of_nonneg_right hco.le hDl)

/-! ## Item 6: the coefficients of IUT IV -/

/-- **Item 6, with the coefficient `B`.** For `l > 0` and `Q > 0`, with `q = Q/(2l)` and
`D_IV = (1 + 12·d/l)·D + 10·E`: the pair at `c = (l + 1)/l` with additive loss `R` holds exactly
when `−(1 + 2l·R/Q) ≤ C_Θ`. At `R = 0` this is `lossBudget_iff_constant`. -/
theorem lossRel_iff_constant {l d D E Q R : ℝ} (hl : 0 < l) (hQ : 0 < Q) :
    lossBudgetPair (lossBudgetA l) (lossBudgetB l) l Q ((1 + 12 * d / l) * D + 10 * E) R
        ((l + 1) / l) ↔
      -(1 + 2 * l * R / Q) ≤ IUT.PaperIV.Theorem1_10.constant l d D E Q (Q / (2 * l)) := by
  rw [lossBudgetPair_iff]
  have hq : 0 < Q / (2 * l) := by positivity
  have hl0 := hl.ne'
  have hQ0 := hQ.ne'
  have key : -(1 + 2 * l * R / Q) ≤ IUT.PaperIV.Theorem1_10.constant l d D E Q (Q / (2 * l)) ↔
      -(1 + 2 * l * R / Q) * (Q / (2 * l)) ≤
        IUT.PaperIV.Theorem1_10.constant l d D E Q (Q / (2 * l)) * (Q / (2 * l)) :=
    (mul_le_mul_iff_left₀ hq).symm
  rw [key, lossBudget_constant_mul_eq hl hQ]
  have e1 : -(1 + 2 * l * R / Q) * (Q / (2 * l)) = -(Q / (2 * l)) - R := by
    field_simp; ring
  have e2 : (lossBudgetB l - (l + 1) / l) * Q / (2 * l) =
      (lossBudgetB l - 1 / l) * Q / (2 * l) - Q / (2 * l) := by
    field_simp; ring
  rw [e1, e2]
  constructor <;> intro h <;> linarith

/-- **Item 6, with the upper coefficient `B − 1/l`.** The pair at `c = 1` with upper coefficient
`B − 1/l`, `D_IV` and additive loss `R` holds exactly when `−(1 + 2l·R/Q) ≤ C_Θ`. -/
theorem lossRel_one_iff_constant {l d D E Q R : ℝ} (hl : 0 < l) (hQ : 0 < Q) :
    lossBudgetPair (lossBudgetA l) (lossBudgetB l - 1 / l) l Q ((1 + 12 * d / l) * D + 10 * E) R
        1 ↔
      -(1 + 2 * l * R / Q) ≤ IUT.PaperIV.Theorem1_10.constant l d D E Q (Q / (2 * l)) := by
  rw [← lossRel_iff_constant hl hQ, lossBudgetPair_iff, lossBudgetPair_iff]
  have hid : (lossBudgetB l - 1 / l - 1) * Q / (2 * l) =
      (lossBudgetB l - (l + 1) / l) * Q / (2 * l) := by
    field_simp; ring
  rw [hid]

/-- **Item 6, a nonpositive additive loss feeds `final_inequality`.** For `l > 0`, `Q > 0` and
`R ≤ 0`, the pair at `c = (l + 1)/l` with additive loss `R` gives the hypothesis `−1 ≤ C_Θ` of
`IUT.PaperIV.Theorem1_10.final_inequality`. For `R > 0` it gives only `−1 − 2l·R/Q ≤ C_Θ`. -/
theorem lossRel_constant_of_nonpos {l d D E Q R : ℝ} (hl : 0 < l) (hQ : 0 < Q) (hR : R ≤ 0)
    (h : lossBudgetPair (lossBudgetA l) (lossBudgetB l) l Q ((1 + 12 * d / l) * D + 10 * E) R
      ((l + 1) / l)) :
    -1 ≤ IUT.PaperIV.Theorem1_10.constant l d D E Q (Q / (2 * l)) := by
  have h1 := (lossRel_iff_constant hl hQ).mp h
  have h2 : 2 * l * R / Q ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hR) hQ.le
  linarith

end IUT.Audit.ScholzeStix
