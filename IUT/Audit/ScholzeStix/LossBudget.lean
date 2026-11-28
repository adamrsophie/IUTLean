import IUT.Audit.ScholzeStix.Blurring
import IUT.PaperIII.Corollary312.Numerical

/-!
# A loss budget for the last step: how much loss the two estimates tolerate

Sources: P. Scholze and J. Stix, *Why abc is still a conjecture*, manuscript dated July 16,
2018, Section 1.3 (page 4, displays (1.5), (1.6) and the line "Substituting this back into
(1.4)") and the end of Section 2.2 (page 10, the sentence on the "blurring"). S. Mochizuki,
*Inter-universal Teichmüller Theory IV*, Theorem 1.10, page 23 (the displayed value of `C_Θ`,
`|log(q)| = (1/(2l))·log(𝔮)`, and the final inequality), page 29 (the procession-normalized
upper bound of Step (v), with `q` coefficient `(l+1)/24`) and page 30 (the estimate of Step
(viii)). IUT III, Corollary 3.12, pages 173 and 174, only through the statement recorded in
`Numerical.lean` (those pages were not reread for this file). Pages read for this file: Scholze
and Stix pages 4 and 10; IUT IV pages 23 and 27 to 30. Pages checked against rendered images:
all of these.

**No estimate here is proved for objects of the papers.** Every quantity is a free real
number, and identifying a loss of the comparison of IUT III, Corollary 3.12, with the
parameter `c` below is an open obligation: nothing in the library produces `c` from a region,
an action or a log-volume. Every theorem of this file is real algebra or a limit of real
functions, recorded as a model test.

## The setting

For `l > 0` let `A = (l + 1)/4` (`lossBudgetA`) and `B = l(l + 1)/12` (`lossBudgetB`). The
pair of estimates (`lossBudgetPair A B l Q D E c`) asks for a real `T` with
`−c·Q/(2l) − E ≤ T ≤ A·D − B·Q/(2l)`. Read `T` as `− |log(Θ)|`, `Q/(2l)` as `|log(q)|`, the
right inequality as the upper estimate of IUT IV (page 29 has the `q` coefficient
`(l+1)/24 = B/(2l)`) and the left inequality as a lower estimate whose loss is `c` (a
multiplicative loss on the `q` side; `c = 1` is the inequality of Corollary 3.12) and `E`
(an additive loss). That reading is the model; it is not derived here.

## Proved

1. `lossBudgetPair_iff`, `lossBudget_iff`: the pair is satisfiable exactly when
   `(B − c)·Q/(2l) ≤ A·D + E`.
2. `lossBudget_iff_bound`: for `c < B`, this is `Q/6 ≤ B/(B − c)·D + l/(3(B − c))·E`.
3. `lossBudget_threshold`: at `c = B` the pair puts no condition on `Q`;
   `lossBudget_feasible_of_le`: for `c ≥ B`, `Q ≥ 0` and `A·D + E ≥ 0` it is satisfiable.
4. `lossBudget_coeff_frac`: `c = ρ·B` with `ρ ≠ 1` gives the coefficient `1/(1 − ρ)`.
5. Limits along `l → ∞` (`l` real): `lossBudget_tendsto_coeff` (if `c(l)/B(l) → ρ ≠ 1` the
   coefficient tends to `(1 − ρ)⁻¹`), `lossBudget_ratio_of_div_sq` (`c/l² → κ` gives
   `c/B → 12κ`), `lossBudget_tendsto_coeff_of_div_sq` (`c/l² → 0` gives the limit `1`), and
   `lossBudget_error_tendsto_iff`: in either regime the error term `l/(3(B − c))·E(l)` tends to
   `0` exactly when `E(l)/l → 0`. It says nothing about the size of the error relative to
   `Q`.
6. The link to the existing declarations:
   * `c = 1`, `E = 0` with `A`, `B` as above gives back Scholze and Stix's computation, not
     IUT IV's: `lossBudget_upper_eq_display_1_5` (the upper estimate is `thetaWithSquares`),
     `lossBudget_one_iff_display_1_4` (the pair is the hypothesis of
     `consequence_with_squares`) and `lossBudget_bound_one_iff` (the bound of item 2 is its
     conclusion); `lossBudget_consequence_with_squares` rederives that theorem through the
     budget.
   * The hypothesis `−1 ≤ C_Θ` of `IUT.PaperIV.Theorem1_10.final_inequality` is the budget at
     `c = (l + 1)/l`, not `c = 1`, with `D` replaced by `(1 + 12·d/l)·D + 10·E` and no additive
     loss (`lossBudget_iff_constant`); equivalently it is `c = 1` for the upper coefficient
     `B − 1/l` (`lossBudget_one_iff_constant`, from `lossBudget_constant_mul_eq`). The
     difference `1/l` is the slack of the estimate `(l+1)/4 · 1/6 · 12/l² ≥ 1/(2l)` of Step
     (viii) (`step_viii_estimate`). The budget at `c = 1` implies the hypothesis
     (`lossBudget_constant_of_one`), and `lossBudget_final_inequality` feeds the budget into
     `final_inequality`.
   * The lower estimate at `c = 1`, `E = 0` is the conclusion of Corollary 3.12 for real
     `− |log(Θ)|` (`lossBudget_lower_iff_conclusion`, through
     `pilotLogVolumes_conclusion_iff_real`).
   * The blurring of `Blurring.lean`: `avgSq ℓ* = B`, so the averaged scalar sits exactly at
     the threshold (`lossBudget_threshold_avgSq`). A scalar `s > 0` multiplying the Θ side of
     the lower estimate enters as `c = 1/s` (`lossBudget_theta_scaled`); a scalar multiplying
     the `q` side enters as `c = s` by definition. `lossBudget_feasible_of_tolerance` takes the
     tolerance `B_t` of `ConsistentUpTo B_t` as `c` by an explicit hypothesis.

## Not proved, and why

* No identification of the blurring with `c` follows from `Blurring.lean`. `ConsistentUpTo B`
  bounds the product of scalars around a cycle of identifications of copies of `ℝ`; it does
  not say which side of the inequality (1.4) a scalar multiplies, or whether it multiplies a
  log-volume at all. The two placements give `c = s` and `c = 1/s`, and the tolerance model
  allows both in `[1/B_t, B_t]`. Choosing `c = B_t` is an added modeling choice (hypothesis of
  `lossBudget_feasible_of_tolerance`), resting on the hypothesis (Lin) of `Diagram.lean`;
  the module docstring of `Blurring.lean` records that Mochizuki's comments, item (C14), deny
  (Lin) at the level of log-volumes.
* No `c` or `E` is computed from the operations between the two sides (transport, tensor
  normalization, hull, union over an orbit, procession average, sum over places).
* No Diophantine statement: passing from the budget to a bound on heights needs bounds on `c`
  and `E` uniform in the family and a relation between `l` and the height; neither is here.

This file does not settle the dispute and takes no position on it.
-/

namespace IUT.Audit.ScholzeStix

open Filter Topology

/-! ## The pair of estimates -/

/-- `A = (l + 1)/4`, the coefficient of `D` in the upper estimate. -/
noncomputable def lossBudgetA (l : ℝ) : ℝ := (l + 1) / 4

/-- `B = l(l + 1)/12`, the coefficient of `Q/(2l)` in the upper estimate. -/
noncomputable def lossBudgetB (l : ℝ) : ℝ := l * (l + 1) / 12

/-- The pair of estimates: a real `T` with `−c·Q/(2l) − E ≤ T ≤ A·D − B·Q/(2l)`. A model of
a lower estimate with multiplicative loss `c` and additive loss `E` against an upper estimate;
not a statement of the papers. -/
def lossBudgetPair (A B l Q D E c : ℝ) : Prop :=
  ∃ T : ℝ, -c * Q / (2 * l) - E ≤ T ∧ T ≤ A * D - B * Q / (2 * l)

/-- `B > 0` for `l > 0`. -/
theorem lossBudgetB_pos {l : ℝ} (hl : 0 < l) : 0 < lossBudgetB l := by
  unfold lossBudgetB; positivity

/-- `2l·A = 6B`. -/
theorem lossBudget_two_mul_A (l : ℝ) : 2 * l * lossBudgetA l = 6 * lossBudgetB l := by
  unfold lossBudgetA lossBudgetB; ring

/-! ## Items 1 to 4 -/

/-- **Item 1, any coefficients.** The pair is satisfiable exactly when
`(B − c)·Q/(2l) ≤ A·D + E`. No sign condition is needed. -/
theorem lossBudgetPair_iff (A B l Q D E c : ℝ) :
    lossBudgetPair A B l Q D E c ↔ (B - c) * Q / (2 * l) ≤ A * D + E := by
  have key : (B - c) * Q / (2 * l) = B * Q / (2 * l) - c * Q / (2 * l) := by ring
  have key2 : -c * Q / (2 * l) = -(c * Q / (2 * l)) := by ring
  constructor
  · rintro ⟨T, h1, h2⟩
    rw [key]; rw [key2] at h1; linarith
  · intro h
    refine ⟨A * D - B * Q / (2 * l), ?_, le_rfl⟩
    rw [key] at h; rw [key2]; linarith

/-- **Item 1.** With `A = (l+1)/4`, `B = l(l+1)/12`: the pair is satisfiable exactly when
`(B − c)·Q/(2l) ≤ A·D + E`. -/
theorem lossBudget_iff (l Q D E c : ℝ) :
    lossBudgetPair (lossBudgetA l) (lossBudgetB l) l Q D E c ↔
      (lossBudgetB l - c) * Q / (2 * l) ≤ lossBudgetA l * D + E :=
  lossBudgetPair_iff _ _ _ _ _ _ _

/-- **Item 2.** For `l > 0` and `c < B`, the pair is satisfiable exactly when
`Q/6 ≤ B/(B − c)·D + l/(3(B − c))·E`. -/
theorem lossBudget_iff_bound {l Q D E c : ℝ} (hl : 0 < l) (hc : c < lossBudgetB l) :
    lossBudgetPair (lossBudgetA l) (lossBudgetB l) l Q D E c ↔
      Q / 6 ≤ lossBudgetB l / (lossBudgetB l - c) * D + l / (3 * (lossBudgetB l - c)) * E := by
  rw [lossBudget_iff]
  have hd : 0 < lossBudgetB l - c := sub_pos.mpr hc
  have hAB := lossBudget_two_mul_A l
  have e : lossBudgetB l / (lossBudgetB l - c) * D + l / (3 * (lossBudgetB l - c)) * E
      = 2 * l * (lossBudgetA l * D + E) / (6 * (lossBudgetB l - c)) := by
    rw [mul_add, ← mul_assoc, hAB]; field_simp; ring
  rw [e, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have e1 : Q / 6 * (6 * (lossBudgetB l - c)) = (lossBudgetB l - c) * Q := by ring
  have e2 : (lossBudgetA l * D + E) * (2 * l) = 2 * l * (lossBudgetA l * D + E) := by ring
  rw [e1, e2]

/-- **Item 3, the threshold.** At `c = B` the pair is satisfiable exactly when
`0 ≤ A·D + E`: it puts no condition on `Q`. -/
theorem lossBudget_threshold (l Q D E : ℝ) :
    lossBudgetPair (lossBudgetA l) (lossBudgetB l) l Q D E (lossBudgetB l) ↔
      0 ≤ lossBudgetA l * D + E := by
  rw [lossBudget_iff]; simp

/-- **Item 3, above the threshold.** For `l > 0`, `c ≥ B`, `Q ≥ 0` and `A·D + E ≥ 0` the pair
is satisfiable. -/
theorem lossBudget_feasible_of_le {l Q D E c : ℝ} (hl : 0 < l) (hc : lossBudgetB l ≤ c)
    (hQ : 0 ≤ Q) (hR : 0 ≤ lossBudgetA l * D + E) :
    lossBudgetPair (lossBudgetA l) (lossBudgetB l) l Q D E c := by
  rw [lossBudget_iff]
  have h : (lossBudgetB l - c) * Q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hQ
  exact (div_nonpos_of_nonpos_of_nonneg h (by positivity)).trans hR

/-- **Item 4.** A fractional loss `c = ρ·B` with `ρ ≠ 1` and `B ≠ 0` gives the coefficient
`B/(B − c) = 1/(1 − ρ)`. -/
theorem lossBudget_coeff_frac {B ρ : ℝ} (hB : B ≠ 0) (hρ : ρ ≠ 1) :
    B / (B - ρ * B) = 1 / (1 - ρ) := by
  have h1 : 1 - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ)
  rw [show B - ρ * B = B * (1 - ρ) by ring, div_mul_cancel_left₀ hB, one_div]

/-! ## Item 5: limits along `l → ∞` -/

/-- `B/(B − c) = (1 − c/B)⁻¹` for `B ≠ 0` (both sides are `0` when `c = B`). -/
theorem lossBudget_coeff_eq_inv {B c : ℝ} (hB : B ≠ 0) : B / (B - c) = (1 - c / B)⁻¹ := by
  rw [show B - c = B * (1 - c / B) by field_simp, div_mul_cancel_left₀ hB]

/-- `l/(l + 1) → 1`. -/
theorem lossBudget_tendsto_frac : Tendsto (fun l : ℝ => l / (l + 1)) atTop (𝓝 1) := by
  have h : Tendsto (fun l : ℝ => (1 + l⁻¹)⁻¹) atTop (𝓝 (1 + 0)⁻¹) :=
    (tendsto_inv_atTop_zero.const_add 1).inv₀ (by norm_num)
  rw [add_zero, inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  field_simp

/-- **Item 5, second regime (any `ρ ≠ 1`).** If `c(l)/B(l) → ρ` with `ρ ≠ 1`, the coefficient
`B/(B − c)` tends to `(1 − ρ)⁻¹`. -/
theorem lossBudget_tendsto_coeff {c : ℝ → ℝ} {ρ : ℝ} (hρ : ρ ≠ 1)
    (h : Tendsto (fun l => c l / lossBudgetB l) atTop (𝓝 ρ)) :
    Tendsto (fun l => lossBudgetB l / (lossBudgetB l - c l)) atTop (𝓝 (1 - ρ)⁻¹) := by
  have h2 : Tendsto (fun l => (1 - c l / lossBudgetB l)⁻¹) atTop (𝓝 (1 - ρ)⁻¹) :=
    (h.const_sub 1).inv₀ (sub_ne_zero.mpr (Ne.symm hρ))
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  exact (lossBudget_coeff_eq_inv (lossBudgetB_pos hl).ne').symm

/-- `c/l² → κ` gives `c/B → 12κ`. -/
theorem lossBudget_ratio_of_div_sq {c : ℝ → ℝ} {κ : ℝ}
    (h : Tendsto (fun l => c l / l ^ 2) atTop (𝓝 κ)) :
    Tendsto (fun l => c l / lossBudgetB l) atTop (𝓝 (12 * κ)) := by
  have h2 : Tendsto (fun l => 12 * (c l / l ^ 2) * (l / (l + 1))) atTop (𝓝 (12 * κ * 1)) :=
    (h.const_mul 12).mul lossBudget_tendsto_frac
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  unfold lossBudgetB; field_simp

/-- **Item 5, first regime.** If `c(l)/l² → 0`, the coefficient `B/(B − c)` tends to `1`. -/
theorem lossBudget_tendsto_coeff_of_div_sq {c : ℝ → ℝ}
    (h : Tendsto (fun l => c l / l ^ 2) atTop (𝓝 0)) :
    Tendsto (fun l => lossBudgetB l / (lossBudgetB l - c l)) atTop (𝓝 1) := by
  have h2 := lossBudget_ratio_of_div_sq h
  rw [mul_zero] at h2
  simpa using lossBudget_tendsto_coeff (by norm_num) h2

/-- **Item 5, the error term.** If `c(l)/B(l) → ρ` with `ρ ≠ 1` (the first regime is `ρ = 0`),
the error term `l/(3(B − c))·E(l)` of item 2 tends to `0` exactly when `E(l)/l → 0`. -/
theorem lossBudget_error_tendsto_iff {c E : ℝ → ℝ} {ρ : ℝ} (hρ : ρ ≠ 1)
    (h : Tendsto (fun l => c l / lossBudgetB l) atTop (𝓝 ρ)) :
    Tendsto (fun l => l / (3 * (lossBudgetB l - c l)) * E l) atTop (𝓝 0) ↔
      Tendsto (fun l => E l / l) atTop (𝓝 0) := by
  have h1ρ : (1 - ρ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ)
  have hg : Tendsto (fun l => 4 * (l / (l + 1)) * (1 - c l / lossBudgetB l)⁻¹) atTop
      (𝓝 (4 * 1 * (1 - ρ)⁻¹)) :=
    (lossBudget_tendsto_frac.const_mul 4).mul ((h.const_sub 1).inv₀ h1ρ)
  have hg0 : (4 : ℝ) * 1 * (1 - ρ)⁻¹ ≠ 0 := by simpa using h1ρ
  have heq : ∀ᶠ l in atTop, l / (3 * (lossBudgetB l - c l)) * E l =
      E l / l * (4 * (l / (l + 1)) * (1 - c l / lossBudgetB l)⁻¹) := by
    filter_upwards [eventually_gt_atTop 0] with l hl
    have hB := (lossBudgetB_pos hl).ne'
    rw [show lossBudgetB l - c l = lossBudgetB l * (1 - c l / lossBudgetB l) by field_simp]
    rcases eq_or_ne (1 - c l / lossBudgetB l) 0 with hr | hr
    · simp [hr]
    · unfold lossBudgetB at hB hr ⊢
      field_simp
      ring
  constructor
  · intro h1
    have h2 := h1.div hg hg0
    rw [zero_div] at h2
    refine h2.congr' ?_
    filter_upwards [heq, hg.eventually_ne hg0] with l h3 h4
    simp only [Pi.div_apply]
    rw [h3, mul_div_assoc, div_self h4, mul_one]
  · intro h1
    have h2 := h1.mul hg
    rw [zero_mul] at h2
    exact h2.congr' (heq.mono fun l h3 => h3.symm)

/-! ## Item 6: the link to the existing declarations -/

/-- With `l = 2ℓ* + 1`, the upper estimate `A·D − B·Q/(2l)` is the average with squares of
display (1.5) of Scholze and Stix, page 4 (`thetaWithSquares`). -/
theorem lossBudget_upper_eq_display_1_5 {lh : ℕ} (hlh : 1 ≤ lh) {l : ℝ} (hl : l = 2 * lh + 1)
    (D Q : ℝ) : lossBudgetA l * D - lossBudgetB l * Q / (2 * l) = thetaWithSquares lh l D Q := by
  rw [display_1_5 hlh hl]
  subst hl
  unfold lossBudgetA lossBudgetB
  field_simp
  ring

/-- **Item 6, Scholze and Stix's computation.** With `l = 2ℓ* + 1`, the pair at `c = 1`,
`E = 0` is exactly the hypothesis `−qE/(2l) ≤ thetaWithSquares` of
`consequence_with_squares` (display (1.4) with (1.5) substituted, page 4). -/
theorem lossBudget_one_iff_display_1_4 {lh : ℕ} (hlh : 1 ≤ lh) {l : ℝ} (hl : l = 2 * lh + 1)
    (D Q : ℝ) :
    lossBudgetPair (lossBudgetA l) (lossBudgetB l) l Q D 0 1 ↔
      -(Q / (2 * l)) ≤ thetaWithSquares lh l D Q := by
  rw [← lossBudget_upper_eq_display_1_5 hlh hl]
  have e : -1 * Q / (2 * l) - 0 = -(Q / (2 * l)) := by ring
  unfold lossBudgetPair
  rw [e]
  constructor
  · rintro ⟨T, h1, h2⟩; exact h1.trans h2
  · intro h; exact ⟨_, h, le_rfl⟩

/-- **Item 6, the conclusions agree.** For `l > 0` and `B > 1`, the bound of item 2 at `c = 1`,
`E = 0` is the conclusion `(1/6)·Q·(1 − 12/(l(l+1))) ≤ D` of `consequence_with_squares`. -/
theorem lossBudget_bound_one_iff {l Q D : ℝ} (hl : 0 < l) (hB : 1 < lossBudgetB l) :
    Q / 6 ≤ lossBudgetB l / (lossBudgetB l - 1) * D + l / (3 * (lossBudgetB l - 1)) * 0 ↔
      1 / 6 * Q * (1 - 12 / (l * (l + 1))) ≤ D := by
  have hB0 : 0 < lossBudgetB l := by linarith
  have hd : 0 < lossBudgetB l - 1 := by linarith
  have e : 1 / 6 * Q * (1 - 12 / (l * (l + 1))) =
      Q / 6 * (lossBudgetB l - 1) / lossBudgetB l := by
    unfold lossBudgetB at hB0 ⊢; field_simp
  rw [mul_zero, add_zero, div_mul_eq_mul_div, le_div_iff₀ hd, e, div_le_iff₀ hB0, mul_comm D]

/-- **Item 6, cross-check.** `consequence_with_squares` rederived through the budget, for
`ℓ* ≥ 2` (so that `B > 1`; at `ℓ* = 1`, `l = 3` and `B = 1` is the threshold). -/
theorem lossBudget_consequence_with_squares {lh : ℕ} (hlh : 2 ≤ lh) {l : ℝ}
    (hl : l = 2 * lh + 1) {D Q : ℝ} (h14 : -(Q / (2 * l)) ≤ thetaWithSquares lh l D Q) :
    1 / 6 * Q * (1 - 12 / (l * (l + 1))) ≤ D := by
  have hlh' : (2 : ℝ) ≤ lh := by exact_mod_cast hlh
  have hl0 : 0 < l := by rw [hl]; positivity
  have hB : 1 < lossBudgetB l := by unfold lossBudgetB; rw [hl]; nlinarith
  have hpair := (lossBudget_one_iff_display_1_4 (by omega) hl D Q).mpr h14
  exact (lossBudget_bound_one_iff hl0 hB).mp ((lossBudget_iff_bound hl0 hB).mp hpair)

/-- The upper estimate of IUT IV, Theorem 1.10, in the coefficients of the budget: with
`q = Q/(2l)` (page 23), `C_Θ·q = A·D_IV − (B − 1/l)·Q/(2l)` where
`D_IV = (1 + 12·d/l)·D + 10·E` and `C_Θ = constant l d D E Q q`. -/
theorem lossBudget_constant_mul_eq {l d D E Q : ℝ} (hl : 0 < l) (hQ : 0 < Q) :
    IUT.PaperIV.Theorem1_10.constant l d D E Q (Q / (2 * l)) * (Q / (2 * l)) =
      lossBudgetA l * ((1 + 12 * d / l) * D + 10 * E) - (lossBudgetB l - 1 / l) * Q / (2 * l) := by
  unfold IUT.PaperIV.Theorem1_10.constant lossBudgetA lossBudgetB
  field_simp
  ring

/-- **Item 6, the hypothesis of `final_inequality` as a budget.** For `l > 0` and `Q > 0`, with
`q = Q/(2l)`: the pair with `D_IV = (1 + 12·d/l)·D + 10·E`, no additive loss and `c = (l+1)/l`
holds exactly when `−1 ≤ C_Θ`. So the hypothesis of `IUT.PaperIV.Theorem1_10.final_inequality`
is the budget at `c = (l + 1)/l`, not at `c = 1`. -/
theorem lossBudget_iff_constant {l d D E Q : ℝ} (hl : 0 < l) (hQ : 0 < Q) :
    lossBudgetPair (lossBudgetA l) (lossBudgetB l) l Q ((1 + 12 * d / l) * D + 10 * E) 0
        ((l + 1) / l) ↔
      -1 ≤ IUT.PaperIV.Theorem1_10.constant l d D E Q (Q / (2 * l)) := by
  rw [lossBudgetPair_iff]
  have hq : 0 < Q / (2 * l) := by positivity
  have key : -1 ≤ IUT.PaperIV.Theorem1_10.constant l d D E Q (Q / (2 * l)) ↔
      -1 * (Q / (2 * l)) ≤
        IUT.PaperIV.Theorem1_10.constant l d D E Q (Q / (2 * l)) * (Q / (2 * l)) :=
    (mul_le_mul_iff_left₀ hq).symm
  rw [key, lossBudget_constant_mul_eq hl hQ]
  have hid : (lossBudgetB l - (l + 1) / l) * Q / (2 * l) =
      (lossBudgetB l - 1 / l) * Q / (2 * l) - Q / (2 * l) := by
    field_simp; ring
  have hm : -1 * (Q / (2 * l)) = -(Q / (2 * l)) := by ring
  rw [hid, hm]
  constructor <;> intro h <;> linarith

/-- **Item 6, the same with the upper coefficient of Theorem 1.10.** The pair with upper
coefficient `B − 1/l`, `D_IV`, no additive loss and `c = 1` holds exactly when `−1 ≤ C_Θ`. -/
theorem lossBudget_one_iff_constant {l d D E Q : ℝ} (hl : 0 < l) (hQ : 0 < Q) :
    lossBudgetPair (lossBudgetA l) (lossBudgetB l - 1 / l) l Q ((1 + 12 * d / l) * D + 10 * E) 0
        1 ↔
      -1 ≤ IUT.PaperIV.Theorem1_10.constant l d D E Q (Q / (2 * l)) := by
  rw [← lossBudget_iff_constant hl hQ, lossBudgetPair_iff, lossBudgetPair_iff]
  have hid : (lossBudgetB l - 1 / l - 1) * Q / (2 * l) =
      (lossBudgetB l - (l + 1) / l) * Q / (2 * l) := by
    field_simp; ring
  rw [hid]

/-- **Item 6, `c = 1` with the coefficient `B` implies the hypothesis.** For `l > 0` and
`Q > 0`, the pair at `c = 1` with `D_IV` and no additive loss gives `−1 ≤ C_Θ`; the converse
fails in general, because `(l + 1)/l > 1`. -/
theorem lossBudget_constant_of_one {l d D E Q : ℝ} (hl : 0 < l) (hQ : 0 < Q)
    (h : lossBudgetPair (lossBudgetA l) (lossBudgetB l) l Q ((1 + 12 * d / l) * D + 10 * E) 0 1) :
    -1 ≤ IUT.PaperIV.Theorem1_10.constant l d D E Q (Q / (2 * l)) := by
  rw [← lossBudget_iff_constant hl hQ, lossBudgetPair_iff]
  rw [lossBudgetPair_iff] at h
  refine le_trans ?_ h
  have hc : 1 ≤ (l + 1) / l := by rw [le_div_iff₀ hl]; linarith
  have h2 : 0 < 2 * l := by positivity
  rw [div_le_div_iff_of_pos_right h2]
  nlinarith

/-- **Item 6, feeding the budget into `final_inequality`.** For `l ≥ 7`, `d ≥ 1`, `D, E ≥ 0`,
`Q > 0`: the budget at `c = (l+1)/l` with `D_IV` and no additive loss gives the final
inequality `(1/6)·Q ≤ (1 + 20·d/l)·D + 20·E` of Theorem 1.10 (page 23), as real arithmetic.

Limits: every argument is a free real number, and the hypothesis `h` is `−1 ≤ C_Θ` in another
form (`lossBudget_iff_constant`), supplied and not derived. -/
theorem lossBudget_final_inequality {l d D E Q : ℝ} (hl : 7 ≤ l) (hd : 1 ≤ d) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hQ : 0 < Q)
    (h : lossBudgetPair (lossBudgetA l) (lossBudgetB l) l Q ((1 + 12 * d / l) * D + 10 * E) 0
      ((l + 1) / l)) :
    1 / 6 * Q ≤ (1 + 20 * d / l) * D + 20 * E := by
  have hl0 : 0 < l := by linarith
  exact IUT.PaperIV.Theorem1_10.final_inequality hl hd hD hE (by positivity)
    ((lossBudget_iff_constant hl0 hQ).mp h)

/-- **Item 6, the lower estimate.** For real `θ`, `l > 0` and `Q > 0`, the conclusion of
Corollary 3.12 for `− |log(Θ)| = θ` and `|log(q)| = Q/(2l)` is the lower estimate at `c = 1`,
`E = 0`. -/
theorem lossBudget_lower_iff_conclusion {l Q θ : ℝ} (hl : 0 < l) (hQ : 0 < Q) :
    IUT.PaperIII.Corollary312.Conclusion
        ⟨(θ : EReal), EReal.coe_ne_bot θ, Q / (2 * l), by positivity⟩ ↔
      -1 * Q / (2 * l) - 0 ≤ θ := by
  rw [IUT.PaperIII.Corollary312.pilotLogVolumes_conclusion_iff_real]
  have e : -1 * Q / (2 * l) - 0 = -(Q / (2 * l)) := by ring
  rw [e]

/-- **Item 6, the averaged scalar of `Blurring.lean` is the threshold.** With `l = 2ℓ* + 1`,
taking `c = avgSq ℓ*` (an identification chosen here, not derived) puts the pair at the
threshold: it holds exactly when `0 ≤ A·D + E`, whatever `Q` is. -/
theorem lossBudget_threshold_avgSq {lh : ℕ} (hlh : 1 ≤ lh) {l : ℝ} (hl : l = 2 * lh + 1)
    (Q D E : ℝ) :
    lossBudgetPair (lossBudgetA l) (lossBudgetB l) l Q D E (avgSq lh) ↔
      0 ≤ lossBudgetA l * D + E := by
  rw [show avgSq lh = lossBudgetB l from avgSq_eq hlh hl]
  exact lossBudget_threshold l Q D E

/-- **Item 6, a scalar on the Θ side.** For `s > 0`, multiplying `− |log(Θ)|` by `s` in the lower
estimate `−Q/(2l) ≤ s·T` is the pair with `c = 1/s` and no additive loss. A scalar on the `q`
side, `−s·Q/(2l) ≤ T`, is the pair with `c = s` by definition. -/
theorem lossBudget_theta_scaled {A B l Q D s : ℝ} (hs : 0 < s) :
    (∃ T : ℝ, -(Q / (2 * l)) ≤ s * T ∧ T ≤ A * D - B * Q / (2 * l)) ↔
      lossBudgetPair A B l Q D 0 s⁻¹ := by
  unfold lossBudgetPair
  refine exists_congr fun T => and_congr_left fun _ => ?_
  have e : -s⁻¹ * Q / (2 * l) - 0 = s⁻¹ * -(Q / (2 * l)) := by ring
  rw [e, inv_mul_le_iff₀ hs]

/-- **Item 6, a model test of the tolerance.** Under (Lin) and the tolerance model of
`Blurring.lean`: if the cycle whose one edge carries the averaged scalar `avgSq ℓ*` closes up
to the factor `B_t`, and the loss `c` is taken to be `B_t` (the hypothesis `hc`, a modeling
choice that `Blurring.lean` does not supply), then `c ≥ B` and the pair holds for every
`Q ≥ 0` with `A·D + E ≥ 0`. This evaluates a model; it is not a statement about IUT. -/
theorem lossBudget_feasible_of_tolerance {lh : ℕ} (hlh : 1 ≤ lh) {l : ℝ} (hl : l = 2 * lh + 1)
    (n : ℕ) (Bt : ℝ) (hpos : 0 < avgSq lh)
    (htol : ConsistentUpTo Bt (⟨avgSq lh, hpos⟩ :: List.replicate n LinIdent.canonical))
    {Q D E c : ℝ} (hc : c = Bt) (hQ : 0 ≤ Q) (hR : 0 ≤ lossBudgetA l * D + E) :
    lossBudgetPair (lossBudgetA l) (lossBudgetB l) l Q D E c := by
  have hB := ((consistentUpTo_avgSq_iff hlh hl n Bt hpos).mp htol).2
  have hl0 : 0 < l := by rw [hl]; positivity
  exact lossBudget_feasible_of_le hl0 (by rw [hc]; exact hB) hQ hR

end IUT.Audit.ScholzeStix
