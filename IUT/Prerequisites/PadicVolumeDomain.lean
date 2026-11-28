import IUT.Prerequisites.PadicVolume

/-!
# The domain of the real normalized `p`-adic log-volume

Source: Mochizuki, *Inter-universal Teichmüller Theory IV*, Proposition 1.4 (i), page 13: the
log-volume `μ^log(−)` is "defined on compact open subsets" of finite extensions of `ℚ_p` and of
their tensor products, "valued in `ℝ`", normalized by `μ^log(R_i) = 0`,
`μ^log(p · R_i) = −log(p)`. Mochizuki, *Inter-universal Teichmüller Theory III*, Proposition
3.9 (i), page 115: the local log-volumes are defined on `𝔐(−)`, the nonempty compact open
subsets. Pages read for this file: IUT IV page 13; IUT III page 115. Pages checked against
rendered images: the same.

## What this file is and is not

**This file is not a formalization of Proposition 1.4.** It adds to
`IUT.Prerequisites.PadicVolume` a type of sets on which the real valued normalized log-volume
`padicMuLog` behaves as a log-volume, and it states, as theorems, how `padicMuLog` and its
`EReal` form `padicMuLogE` behave off that type. No region of the papers is constructed; a set
of the type is an input, and a statement about it is not a statement about a region the papers
produce.

## What is proved

* `PadicPosFiniteSet μ`: a set together with proofs that its measure is neither `0` nor `∞`. It
  serves both for the normalizing set `Λ` and for the regions. `padicPFMuLog p μ Λ A` is
  `padicMuLog` restricted to it: it is monotone under inclusion (`padicPFMuLog_mono`), equals
  `padicMuLogE` (`padicPFMuLog_eq_muLogE`), and vanishes at `Λ` (`padicPFMuLog_self`). For a
  Haar measure the type is stable under multiplication by a nonzero scalar
  (`padicPosFiniteSmul`), where `μ^log(p ^ n • A) = μ^log(A) − n log p`
  (`padicPFMuLog_p_zpow_smul`), and it contains the closed unit ball of a finite extension
  (`padicUnitBallPF`).
* *Failure of monotonicity off the type* (`padicMuLog_not_monotone_padic`): on `ℚ_p`, normalized
  at `ℤ_p`, `∅ ⊆ p ℤ_p` while `padicMuLog ∅ = 0` and `padicMuLog (p ℤ_p) = −log p < 0`; so
  `padicMuLog p μ ℤ_p` is not monotone on all sets.
* *What `padicMuLogE` is on degenerate sets.* The definition is
  `log ((μ A / μ Λ) ^ (1 / d))` with `d = dim V`, and in `ENNReal`
  `x ^ (0 : ℝ) = 1` for every `x` and `0 / 0 = 0`. The truth:
  * in dimension `0`, `padicMuLogE` is `0` on every set (`padicMuLogE_of_finrank_zero`), in
    particular on the null set `∅` (`padicMuLogE_empty_fin_zero`, on `Fin 0 → ℚ_p`); so the
    value `−∞` on null sets needs positive dimension;
  * in positive dimension, `padicMuLogE Λ A = −∞` exactly when `μ A = 0` or `μ Λ = ∞`
    (`padicMuLogE_eq_bot_iff`), so `−∞` on null sets holds (`padicMuLogE_of_null`), and also on
    every set when the normalizing set has infinite measure; and `padicMuLogE Λ A = +∞` exactly
    when `μ A ≠ 0` and `μ Λ = 0`, or `μ A = ∞` and `μ Λ ≠ ∞` (`padicMuLogE_eq_top_iff`).
  The real form is `0` in dimension `0` too (`padicMuLog_of_finrank_zero`).

## Interpretation choices

* Page 13 defines `μ^log` on compact open subsets. For a Haar measure a nonempty compact open
  set has positive finite measure; the type here asks only for positive finite measure, which is
  what the laws of `PadicVolume.lean` use. That a compact open set of a given region is of this
  type is proved where the region is constructed (for the unit ball, `padicUnitBallPF`), not in
  general here.

## Not proved

* No existing declaration is moved to the new type: the declarations of the library that apply
  `padicMuLog` to sets which may fall outside it are unchanged.
* That a nonempty compact open set has positive finite Haar measure in general (only the unit
  ball is given here).
-/

namespace IUT.Prerequisites.PadicVolume

open MeasureTheory Measure Set
open scoped Pointwise

/-- A set of positive finite measure: the domain on which the real normalized log-volume is a
log-volume (IUT IV Proposition 1.4 (i), page 13: compact open sets; IUT III page 115: `𝔐(−)`).
Used both for the normalizing set and for the regions. A set of this type is an input, not a
region the papers produce. -/
structure PadicPosFiniteSet {V : Type*} [MeasurableSpace V] (μ : Measure V) where
  /-- The underlying set. -/
  pfSet : Set V
  /-- Its measure is not `0`. -/
  pfSet_ne_zero : μ pfSet ≠ 0
  /-- Its measure is not `∞`. -/
  pfSet_ne_top : μ pfSet ≠ ⊤

section Restricted

variable (p : ℕ) [hp : Fact p.Prime] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
  [MeasurableSpace V] (μ : Measure V)

/-- `padicMuLog` restricted to sets of positive finite measure, normalized at a set of positive
finite measure. -/
noncomputable def padicPFMuLog (Λ A : PadicPosFiniteSet μ) : ℝ :=
  padicMuLog p μ Λ.pfSet A.pfSet

/-- **Monotonicity on the type.** For sets of positive finite measure, inclusion gives the
inequality of the real normalized log-volumes. -/
theorem padicPFMuLog_mono (Λ : PadicPosFiniteSet μ) {A B : PadicPosFiniteSet μ}
    (h : A.pfSet ⊆ B.pfSet) : padicPFMuLog p μ Λ A ≤ padicPFMuLog p μ Λ B :=
  padicMuLog_mono p μ h Λ.pfSet_ne_zero Λ.pfSet_ne_top A.pfSet_ne_zero B.pfSet_ne_top

/-- **Agreement with the `EReal` form on the type.** -/
theorem padicPFMuLog_eq_muLogE (Λ A : PadicPosFiniteSet μ) :
    (padicPFMuLog p μ Λ A : EReal) = padicMuLogE p μ Λ.pfSet A.pfSet :=
  (padicMuLogE_eq p μ Λ.pfSet_ne_zero Λ.pfSet_ne_top A.pfSet_ne_zero A.pfSet_ne_top).symm

/-- The first normalizing value of IUT IV page 13, `μ^log(Λ) = 0`, with `Λ` of positive finite
measure. -/
theorem padicPFMuLog_self (Λ : PadicPosFiniteSet μ) : padicPFMuLog p μ Λ Λ = 0 :=
  padicMuLog_self p μ _

/-- For a Haar measure, a nonzero scalar multiple of a set of positive finite measure has
positive finite measure (`μ (c • A) = ‖c‖ ^ d · μ A`, `padicVol_measure_smul`). -/
noncomputable def padicPosFiniteSmul [FiniteDimensional ℚ_[p] V] [BorelSpace V]
    [μ.IsAddHaarMeasure] {c : ℚ_[p]} (hc : c ≠ 0) (A : PadicPosFiniteSet μ) :
    PadicPosFiniteSet μ where
  pfSet := c • A.pfSet
  pfSet_ne_zero := by
    rw [padicVol_measure_smul p μ hc]
    exact mul_ne_zero (ENNReal.coe_ne_zero.mpr (pow_ne_zero _ (nnNorm_ne_zero_iff.mpr hc)))
      A.pfSet_ne_zero
  pfSet_ne_top := by
    rw [padicVol_measure_smul p μ hc]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top A.pfSet_ne_top

/-- `μ^log(p ^ n • A) = μ^log(A) − n log p` on the type (the second normalizing value of IUT IV
page 13 for `A = Λ`, `n = 1`), in positive dimension. -/
theorem padicPFMuLog_p_zpow_smul [FiniteDimensional ℚ_[p] V] [BorelSpace V]
    [μ.IsAddHaarMeasure] (hd : 0 < Module.finrank ℚ_[p] V) (Λ A : PadicPosFiniteSet μ) (n : ℤ) :
    padicPFMuLog p μ Λ
        (padicPosFiniteSmul p μ
          (zpow_ne_zero n (show (p : ℚ_[p]) ≠ 0 by exact_mod_cast hp.out.ne_zero)) A) =
      padicPFMuLog p μ Λ A - n * Real.log p :=
  padicMuLog_p_zpow_smul p μ hd Λ.pfSet_ne_zero Λ.pfSet_ne_top A.pfSet_ne_zero A.pfSet_ne_top n

end Restricted

section UnitBall

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [FiniteDimensional ℚ_[p] K] [MeasurableSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]

/-- The closed unit ball `R` of a finite extension `K` of `ℚ_p` (normed-field model, as in
`PadicVolume.lean`) is a set of positive finite Haar measure. -/
noncomputable def padicUnitBallPF : PadicPosFiniteSet μ where
  pfSet := {y : K | ‖y‖ ≤ 1}
  pfSet_ne_zero := padicVol_unitBall_ne_zero p μ
  pfSet_ne_top := padicVol_unitBall_ne_top p μ

end UnitBall

section Degenerate

variable (p : ℕ) [hp : Fact p.Prime] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
  [MeasurableSpace V] (μ : Measure V)

/-- **Dimension `0`, `EReal` form.** If `dim V = 0`, the exponent `1 / d` is `0` and
`padicMuLogE` is `0` on every set, null sets included. -/
theorem padicMuLogE_of_finrank_zero (hd : Module.finrank ℚ_[p] V = 0) (Λ A : Set V) :
    padicMuLogE p μ Λ A = 0 := by
  unfold padicMuLogE
  rw [hd, Nat.cast_zero, inv_zero, ENNReal.rpow_zero, ENNReal.log_one]

/-- **Dimension `0`, real form.** If `dim V = 0`, `padicMuLog` is `0` on every set. -/
theorem padicMuLog_of_finrank_zero (hd : Module.finrank ℚ_[p] V = 0) (Λ A : Set V) :
    padicMuLog p μ Λ A = 0 := by
  unfold padicMuLog
  rw [hd, Nat.cast_zero, div_zero]

/-- **When `padicMuLogE` is `−∞`.** In positive dimension, `padicMuLogE Λ A = −∞` exactly when
`μ A = 0` or `μ Λ = ∞`. -/
theorem padicMuLogE_eq_bot_iff (hd : 0 < Module.finrank ℚ_[p] V) (Λ A : Set V) :
    padicMuLogE p μ Λ A = ⊥ ↔ μ A = 0 ∨ μ Λ = ⊤ := by
  have hpos : (0 : ℝ) < (Module.finrank ℚ_[p] V : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hd)
  unfold padicMuLogE
  rw [ENNReal.log_eq_bot_iff, ENNReal.rpow_eq_zero_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact ENNReal.div_eq_zero_iff.mp h
    · exact absurd h (not_lt.mpr hpos.le)
  · intro h
    exact Or.inl ⟨ENNReal.div_eq_zero_iff.mpr h, hpos⟩

/-- **`−∞` on null sets, in positive dimension.** -/
theorem padicMuLogE_of_null (hd : 0 < Module.finrank ℚ_[p] V) (Λ : Set V) {A : Set V}
    (hA : μ A = 0) : padicMuLogE p μ Λ A = ⊥ :=
  (padicMuLogE_eq_bot_iff p μ hd Λ A).mpr (Or.inl hA)

/-- **When `padicMuLogE` is `+∞`.** In positive dimension, `padicMuLogE Λ A = +∞` exactly when
`μ A ≠ 0` and `μ Λ = 0`, or `μ A = ∞` and `μ Λ ≠ ∞`. -/
theorem padicMuLogE_eq_top_iff (hd : 0 < Module.finrank ℚ_[p] V) (Λ A : Set V) :
    padicMuLogE p μ Λ A = ⊤ ↔ (μ A ≠ 0 ∧ μ Λ = 0) ∨ (μ A = ⊤ ∧ μ Λ ≠ ⊤) := by
  have hpos : (0 : ℝ) < (Module.finrank ℚ_[p] V : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hd)
  unfold padicMuLogE
  rw [ENNReal.log_eq_top_iff, ENNReal.rpow_eq_top_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (not_lt.mpr hpos.le)
    · exact ENNReal.div_eq_top.mp h
  · intro h
    exact Or.inr ⟨ENNReal.div_eq_top.mpr h, hpos⟩

end Degenerate

section Examples

variable (p : ℕ) [hp : Fact p.Prime] [MeasurableSpace ℚ_[p]]

/-- **The claim "`−∞` on null sets" fails in dimension `0`.** On `Fin 0 → ℚ_p` (dimension `0`),
the empty set is null and `padicMuLogE` at it is `0`, whatever the measure and the normalizing
set. -/
theorem padicMuLogE_empty_fin_zero (μ : Measure (Fin 0 → ℚ_[p])) (Λ : Set (Fin 0 → ℚ_[p])) :
    μ ∅ = 0 ∧ padicMuLogE p μ Λ ∅ = 0 :=
  ⟨measure_empty, padicMuLogE_of_finrank_zero p μ (by simp) Λ ∅⟩

variable [BorelSpace ℚ_[p]] (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure]

/-- **Failure of monotonicity off the type.** On `ℚ_p`, normalized at `ℤ_p`: `∅ ⊆ p ℤ_p`, the
real normalized log-volume of `∅` is `0` (Lean's `Real.log 0 = 0`) and that of `p ℤ_p` is
`−log p < 0`; so `padicMuLog p μ ℤ_p` is not monotone on all sets. -/
theorem padicMuLog_not_monotone_padic :
    (∅ : Set ℚ_[p]) ⊆ (p : ℚ_[p]) • {x : ℚ_[p] | ‖x‖ ≤ 1} ∧
      padicMuLog p μ {x : ℚ_[p] | ‖x‖ ≤ 1} ∅ = 0 ∧
      padicMuLog p μ {x : ℚ_[p] | ‖x‖ ≤ 1} ((p : ℚ_[p]) • {x : ℚ_[p] | ‖x‖ ≤ 1}) =
        -Real.log p ∧
      ¬ Monotone (padicMuLog p μ {x : ℚ_[p] | ‖x‖ ≤ 1}) := by
  have h0 : padicMuLog p μ {x : ℚ_[p] | ‖x‖ ≤ 1} ∅ = 0 :=
    padicMuLog_of_degenerate_set p μ _ (Or.inl measure_empty)
  have h1 : padicMuLog p μ {x : ℚ_[p] | ‖x‖ ≤ 1} ((p : ℚ_[p]) • {x : ℚ_[p] | ‖x‖ ≤ 1}) =
      -Real.log p := by
    have h := padicMuLog_padic_p_zpow p μ 1
    rw [zpow_one] at h
    rw [h, Int.cast_one, one_mul]
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.out.one_lt)
  refine ⟨empty_subset _, h0, h1, fun hm => ?_⟩
  have h := hm (empty_subset ((p : ℚ_[p]) • {x : ℚ_[p] | ‖x‖ ≤ 1}))
  rw [h0, h1] at h
  linarith

end Examples

end IUT.Prerequisites.PadicVolume
