import IUT.PaperIII.Corollary312.AdmissiblePlaces
import IUT.Prerequisites.PadicVolumeDomain

/-!
# An arithmetic admissible family: fractional ideals of `ℚ_p` over all primes

Sources: Mochizuki, *Inter-universal Teichmüller Theory III*, Proposition 3.9 (i), page 115
(the `p_v`-adic log-volume on `𝔐(−)`, the nonempty compact open subsets, with the integral
structures of log-volume zero and multiplication by `p_v` adding `−log(p_v)`), and Proposition
3.9 (iii), page 117 (the global log-volume on the elements whose components have zero
log-volume for all but finitely many `v_Q`, obtained by adding the local log-volumes). Mochizuki,
*Inter-universal Teichmüller Theory IV*, Proposition 1.4 (i), page 13 (`μ^log(R_i) = 0`,
`μ^log(p · R_i) = −log(p)`). The sign condition `|log(q)| > 0` is from IUT III, Corollary 3.12,
page 174. Pages read for this file: IUT III pages 115, 117 and 174; IUT IV page 13. Pages
checked against rendered images: the same.

## What this file is and is not

**This file is not a formalization of Proposition 3.9 nor of Corollary 3.12.** It builds a term
of the interface `AdmissiblePlaceFamily` of `AdmissiblePlaces.lean` from arithmetic data instead
of real intervals, and runs it through the theorems of that module. The regions are fractional
ideals of `ℚ_p` chosen here; they are not regions the papers produce (no region is built from
initial Θ-data, Hodge theaters or the multiradial representation), and nothing here bears on
the comparison of Corollary 3.12. The instance is a model test of the interface.

## What is proved

* The places are all primes (`Nat.Primes`); the local field at `p` is `ℚ_p` with its Borel
  structure (`admArField`, `admArMeas`) and the Haar measure normalized by `μ(ℤ_p) = 1`
  (`addHaarMeasure (padicVolZp p)`). The regions are the fractional ideals `p^k ℤ_p`
  (`admArIdeal`), terms of `PadicPosFiniteSet` built by `padicPosFiniteSmul` from
  `padicUnitBallPF`, so the three measure fields of the family come from
  `IUT.Prerequisites.PadicVolumeDomain`. Their log-volume in the normalization of
  `Comparison.lean` (logarithm of the measure) is `−k log p` (`admArIdeal_logVolume`), and it
  agrees with the normalized log-volume `padicPFMuLog` of IUT IV page 13 at `ℤ_p`
  (`admArIdeal_logVolume_eq_pfMuLog`).
* `admArFamily k j`: for finitely supported exponents `k`, `j : Nat.Primes →₀ ℤ`, the hull of
  the possible image at `p` is `p^{k_p} ℤ_p` and the q-pilot region is `p^{j_p} ℤ_p`; the two
  support fields hold because the local log-volume vanishes exactly where the exponent does
  (`admAr_support_eq`). This is the arithmetic form of "all but finitely many of which are
  zero" on page 117: the region is `ℤ_p` at all but finitely many primes.
* Through the first downstream theorem, `AdmissiblePlaceFamily.admThetaLogVolume_eq_real_sum`:
  the global Θ-side log-volume is `−∑_p k_p log p` (`admArFamily_thetaLogVolume`); through
  `AdmissiblePlaceFamily.admQLogVolume_eq_finset_sum`, the q side is `−∑_p j_p log p`
  (`admArFamily_qLogVolume`). Both are real numbers here, the q side included.
* The global comparison is `∑ k_p log p ≤ ∑ j_p log p` (`admArFamily_comparison_iff`); with
  `k_p ≤ j_p` at every prime, `j ≥ 0` and `j ≠ 0`, the sign condition holds and the conditional
  bridge `admConclusion_of_placewiseContainment` applies, its containment hypothesis proved from
  `p^{j_p} ℤ_p ⊆ p^{k_p} ℤ_p` (`admArFamily_conclusion`). For `k = δ_3`, `j = δ_2` the sign
  condition holds and the conclusion fails for every sign argument (`admArExample_fails`): the
  family does not force the comparison.

## Interpretation choices and added data

1. *Places.* `𝕍_Q` on page 117 contains the archimedean place; the family here has only the
   primes. The weights are `1` (page 117 adds the local log-volumes).
2. *Normalization.* Page 115 asks that the integral structure have log-volume zero; with
   `μ(ℤ_p) = 1` the logarithm of the measure (the log-volume of `Comparison.lean`) has this
   property, and in dimension `1` it equals the normalized log-volume of IUT IV page 13.
3. *Hull and images.* One possible image per place (`ι = Unit`), and the hull map is the
   identity on the fractional ideals `p^k ℤ_p`, `k ∈ ℤ`, which are both its domain and its hulls
   (`admArHull`; (P1) to (P3) by `isHullMap_sInter`). So the hull adds nothing here; this is a
   choice of the model, not the hull of Remark 3.9.5.
4. *Measurable structure.* Mathlib has no measurable space on `ℚ_p`; the Borel structure is
   passed explicitly at each place (no instance is declared).

## Not proved

* That the regions of the papers give an admissible family: no constructor from initial Θ-data
  exists, so no central statement of the library about the papers' regions takes this domain.
* Placewise containment for the papers' regions; here it is a hypothesis `k_p ≤ j_p` on the data
  chosen.
* The archimedean places and a nontrivial hull.
* For a separate model with supplied finite extensions over finitely many rational
  primes and weights from the sums of local degrees, see
  `AdmissiblePlacesNumberField.lean`. It does not identify these fields with actual
  completions of a common number field.
-/

namespace IUT.PaperIII.Corollary312

open MeasureTheory Set
open IUT.Prerequisites.PadicVolume
open scoped Pointwise

/-! ## The fractional ideals of `ℚ_p` -/

section Ideals

variable (p : ℕ) [hp : Fact p.Prime]

/-- `p ≠ 0` in `ℚ_p`. -/
theorem admAr_p_ne_zero : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero

/-- The fractional ideals `p^k ℤ_p`, `k ∈ ℤ`, of `ℚ_p`: the domain and the hulls of the hull map
of the model. -/
noncomputable def admArIdeals : Set (Set ℚ_[p]) :=
  Set.range fun k : ℤ => ((p : ℚ_[p]) ^ k) • {x : ℚ_[p] | ‖x‖ ≤ 1}

/-- The hull map of the model: `P ↦ ⋂ {H | H a fractional ideal containing P}`. -/
noncomputable def admArHull (P : Set ℚ_[p]) : Set ℚ_[p] := ⋂₀ {H | H ∈ admArIdeals p ∧ P ⊆ H}

/-- On a fractional ideal the hull map is the identity. -/
theorem admArHull_of_mem {P : Set ℚ_[p]} (hP : P ∈ admArIdeals p) : admArHull p P = P :=
  Set.Subset.antisymm (Set.sInter_subset_of_mem ⟨hP, subset_rfl⟩)
    (Set.subset_sInter fun _ hH => hH.2)

/-- (P1), (P2), (P3) of Remark 3.9.5 (ii) for the hull map of the model, with domain and hulls
the fractional ideals. -/
theorem admArHull_isHullMap :
    IUT.PaperIII.Remark3_9_5.IsHullMap (admArIdeals p) (admArIdeals p) (admArHull p) :=
  IUT.PaperIII.Remark3_9_5.isHullMap_sInter subset_rfl fun P hP => by
    show admArHull p P ∈ admArIdeals p
    rw [admArHull_of_mem p hP]
    exact hP

/-- `p^j ℤ_p ⊆ p^k ℤ_p` for `k ≤ j`. -/
theorem admArIdeal_subset_of_le {k j : ℤ} (hkj : k ≤ j) :
    ((p : ℚ_[p]) ^ j) • {x : ℚ_[p] | ‖x‖ ≤ 1} ⊆ ((p : ℚ_[p]) ^ k) • {x : ℚ_[p] | ‖x‖ ≤ 1} := by
  have hsplit : (p : ℚ_[p]) ^ j = (p : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ (j - k) := by
    rw [← zpow_add₀ (admAr_p_ne_zero p)]
    congr 1
    ring
  rw [hsplit, ← smul_smul]
  apply Set.smul_set_mono
  rintro _ ⟨y, hy, rfl⟩
  have hy' : ‖y‖ ≤ 1 := hy
  have h1 : (p : ℝ) ^ (-(j - k)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.out.one_lt.le) (by linarith)
  show ‖(p : ℚ_[p]) ^ (j - k) * y‖ ≤ 1
  rw [norm_mul, Padic.norm_p_zpow]
  calc (p : ℝ) ^ (-(j - k)) * ‖y‖ ≤ 1 * 1 := mul_le_mul h1 hy' (norm_nonneg y) zero_le_one
    _ = 1 := one_mul 1

end Ideals

/-! ## One place -/

section Local

variable (p : ℕ) [hp : Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- The fractional ideal `p^k ℤ_p` as a set of positive finite measure for the Haar measure
normalized by `μ(ℤ_p) = 1`: `p^k` times the unit ball (`padicPosFiniteSmul`,
`padicUnitBallPF`). -/
noncomputable def admArIdeal (k : ℤ) : PadicPosFiniteSet (Measure.addHaarMeasure (padicVolZp p)) :=
  padicPosFiniteSmul p (Measure.addHaarMeasure (padicVolZp p)) (zpow_ne_zero k (admAr_p_ne_zero p))
    (padicUnitBallPF p (Measure.addHaarMeasure (padicVolZp p)))

/-- The underlying set of `admArIdeal p k` is `p^k ℤ_p`. -/
theorem admArIdeal_pfSet (k : ℤ) :
    (admArIdeal p k).pfSet = ((p : ℚ_[p]) ^ k) • {x : ℚ_[p] | ‖x‖ ≤ 1} := rfl

/-- `log μ(p^k ℤ_p) = −k log p` for the Haar measure normalized on `ℤ_p`. -/
theorem admArIdeal_log_toReal (k : ℤ) :
    Real.log ((Measure.addHaarMeasure (padicVolZp p)) (admArIdeal p k).pfSet).toReal =
      -(k * Real.log p) := by
  rw [admArIdeal_pfSet, padicVol_padic_p_zpow, Real.log_zpow]
  push_cast
  ring

/-- **The local log-volume of `p^k ℤ_p`** in the normalization of `Comparison.lean` (logarithm
of the measure, `μ(ℤ_p) = 1`): `−k log p`. -/
theorem admArIdeal_logVolume (k : ℤ) :
    logVolume (Measure.addHaarMeasure (padicVolZp p)) (admArIdeal p k).pfSet =
      ((-(k * Real.log p) : ℝ) : EReal) := by
  rw [logVolume, ENNReal.log_pos_real (admArIdeal p k).pfSet_ne_zero
    (admArIdeal p k).pfSet_ne_top, admArIdeal_log_toReal]

/-- **The two normalizations agree on `ℚ_p`.** The log-volume of `Comparison.lean` of
`p^k ℤ_p` equals the normalized log-volume `padicPFMuLog` of IUT IV page 13 at `ℤ_p` (dimension
`1`). -/
theorem admArIdeal_logVolume_eq_pfMuLog (k : ℤ) :
    logVolume (Measure.addHaarMeasure (padicVolZp p)) (admArIdeal p k).pfSet =
      (padicPFMuLog p (Measure.addHaarMeasure (padicVolZp p))
        (padicUnitBallPF p (Measure.addHaarMeasure (padicVolZp p))) (admArIdeal p k) : EReal) := by
  have h : padicPFMuLog p (Measure.addHaarMeasure (padicVolZp p))
      (padicUnitBallPF p (Measure.addHaarMeasure (padicVolZp p))) (admArIdeal p k) =
        padicPFMuLog p (Measure.addHaarMeasure (padicVolZp p))
          (padicUnitBallPF p (Measure.addHaarMeasure (padicVolZp p)))
          (padicUnitBallPF p (Measure.addHaarMeasure (padicVolZp p))) - k * Real.log p :=
    padicPFMuLog_p_zpow_smul p _ (by rw [Module.finrank_self]; exact one_pos) _ _ k
  rw [padicPFMuLog_self] at h
  rw [admArIdeal_logVolume, h]
  congr 1
  ring

/-- The comparison setting at `p`: Haar measure normalized on `ℤ_p`, the hull map of the model,
one possible image `p^k ℤ_p`, q-pilot region `p^j ℤ_p`. A model, not a setting of the papers. -/
noncomputable def admArSetting (k j : ℤ) : ComparisonSetting ℚ_[p] Unit where
  μ := Measure.addHaarMeasure (padicVolZp p)
  hullDomain := admArIdeals p
  hulls := admArIdeals p
  hull := admArHull p
  isHullMap := admArHull_isHullMap p
  qPilot := (admArIdeal p j).pfSet
  image := fun _ => (admArIdeal p k).pfSet
  union_mem := by
    rw [Set.iUnion_const]
    exact ⟨k, rfl⟩

/-- The hull of the union of the possible images is `p^k ℤ_p`. -/
theorem admArSetting_hullOfUnion (k j : ℤ) :
    (admArSetting p k j).hullOfUnion = (admArIdeal p k).pfSet := by
  show admArHull p (⋃ _ : Unit, (admArIdeal p k).pfSet) = _
  rw [Set.iUnion_const]
  exact admArHull_of_mem p ⟨k, rfl⟩

/-- For `k ≤ j` the q-pilot region `p^j ℤ_p` lies in the hull `p^k ℤ_p`. -/
theorem admArSetting_containment {k j : ℤ} (hkj : k ≤ j) : (admArSetting p k j).Containment := by
  show (admArIdeal p j).pfSet ⊆ (admArSetting p k j).hullOfUnion
  rw [admArSetting_hullOfUnion]
  exact admArIdeal_subset_of_le p hkj

end Local

/-! ## All primes -/

section Global

/-- A prime of `Nat.Primes` is prime. -/
theorem admAr_fact (v : Nat.Primes) : Fact (v : ℕ).Prime := ⟨v.2⟩

/-- The local field `ℚ_p` at the place `p`. -/
abbrev admArField (v : Nat.Primes) : Type := @Padic (v : ℕ) (admAr_fact v)

/-- The Borel structure on `ℚ_p` at the place `p` (passed explicitly; no instance). -/
noncomputable abbrev admArMeas (v : Nat.Primes) : MeasurableSpace (admArField v) :=
  haveI := admAr_fact v
  borel ℚ_[(v : ℕ)]

/-- `admArMeas` is the Borel structure. -/
theorem admArBorel (v : Nat.Primes) :
    haveI := admAr_fact v
    @BorelSpace ℚ_[(v : ℕ)] _ (admArMeas v) :=
  haveI := admAr_fact v
  @BorelSpace.mk ℚ_[(v : ℕ)] _ (admArMeas v) rfl

/-- The comparison setting at each prime, with exponents `k p` (hull) and `j p` (q-pilot). -/
noncomputable def admArSettings (k j : Nat.Primes →₀ ℤ) (v : Nat.Primes) :
    @ComparisonSetting (admArField v) (admArMeas v) Unit :=
  haveI := admAr_fact v
  letI := admArMeas v
  haveI := admArBorel v
  admArSetting (v : ℕ) (k v) (j v)

/-- The local log-volume of the q-pilot region at `p` is `−j_p log p`. -/
theorem admArSettings_logVolume_q (k j : Nat.Primes →₀ ℤ) (v : Nat.Primes) :
    letI := admArMeas v
    logVolume (admArSettings k j v).μ (admArSettings k j v).qPilot =
      ((-(j v * Real.log (v : ℕ)) : ℝ) : EReal) :=
  haveI := admAr_fact v
  letI := admArMeas v
  haveI := admArBorel v
  admArIdeal_logVolume (v : ℕ) (j v)

/-- The local log-volume of the hull at `p` is `−k_p log p`. -/
theorem admArSettings_logVolume_hull (k j : Nat.Primes →₀ ℤ) (v : Nat.Primes) :
    letI := admArMeas v
    logVolume (admArSettings k j v).μ (admArSettings k j v).hullOfUnion =
      ((-(k v * Real.log (v : ℕ)) : ℝ) : EReal) := by
  have := admAr_fact v
  let _ := admArMeas v
  have := admArBorel v
  show logVolume (Measure.addHaarMeasure (padicVolZp (v : ℕ)))
    (admArSetting (v : ℕ) (k v) (j v)).hullOfUnion = _
  rw [admArSetting_hullOfUnion]
  exact admArIdeal_logVolume (v : ℕ) (k v)

/-- The set of primes where a local log-volume `−f_p log p` is nonzero is the support of `f`. -/
theorem admAr_support_eq (f : Nat.Primes →₀ ℤ) (L : Nat.Primes → EReal)
    (h : ∀ v, L v = ((-(f v * Real.log (v : ℕ)) : ℝ) : EReal)) :
    {v | L v ≠ 0} = ↑f.support := by
  ext v
  have hlog : Real.log (v : ℕ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast v.2.one_lt)).ne'
  show L v ≠ 0 ↔ v ∈ f.support
  rw [h, Finsupp.mem_support_iff, Ne, Ne, EReal.coe_eq_zero,
    neg_eq_zero, mul_eq_zero, Int.cast_eq_zero]
  exact ⟨fun hn h0 => hn (Or.inl h0), fun hn h0 => h0.elim hn hlog⟩

/-- **The arithmetic admissible family.** Places: all primes; at `p`, the field `ℚ_p` with Haar
measure normalized on `ℤ_p`, hull `p^{k_p} ℤ_p`, q-pilot region `p^{j_p} ℤ_p`, unit weights.
The support fields hold because `k` and `j` are finitely supported; the measure fields come
from `PadicPosFiniteSet`. A model test: the regions are not regions the papers produce. -/
noncomputable def admArFamily (k j : Nat.Primes →₀ ℤ) :
    @AdmissiblePlaceFamily Nat.Primes admArField admArMeas (fun _ => Unit) :=
  letI : ∀ v, MeasurableSpace (admArField v) := admArMeas
  { admSettings := admArSettings k j
    admWeights := unitPlaceWeights Nat.Primes
    admQSupport :=
      j.support.finite_toSet.subset (admAr_support_eq j _ (admArSettings_logVolume_q k j)).le
    admHullSupport :=
      k.support.finite_toSet.subset (admAr_support_eq k _ (admArSettings_logVolume_hull k j)).le
    admQPos := fun v =>
      haveI := admAr_fact v
      letI := admArMeas v
      haveI := admArBorel v
      (admArIdeal (v : ℕ) (j v)).pfSet_ne_zero
    admHullPos := fun v => by
      have := admAr_fact v
      let _ := admArMeas v
      have := admArBorel v
      show Measure.addHaarMeasure (padicVolZp (v : ℕ))
        (admArSetting (v : ℕ) (k v) (j v)).hullOfUnion ≠ 0
      rw [admArSetting_hullOfUnion]
      exact (admArIdeal (v : ℕ) (k v)).pfSet_ne_zero
    admHullFinite := fun v => by
      have := admAr_fact v
      let _ := admArMeas v
      have := admArBorel v
      show Measure.addHaarMeasure (padicVolZp (v : ℕ))
        (admArSetting (v : ℕ) (k v) (j v)).hullOfUnion ≠ ⊤
      rw [admArSetting_hullOfUnion]
      exact (admArIdeal (v : ℕ) (k v)).pfSet_ne_top }

/-- **The global Θ-side log-volume is `−∑_p k_p log p`**, computed through
`AdmissiblePlaceFamily.admThetaLogVolume_eq_real_sum`. -/
theorem admArFamily_thetaLogVolume (k j : Nat.Primes →₀ ℤ) :
    letI : ∀ v, MeasurableSpace (admArField v) := admArMeas
    globalThetaLogVolume (admArFamily k j).admSettings (admArFamily k j).admWeights =
      ((-∑ v ∈ k.support, (k v : ℝ) * Real.log (v : ℕ) : ℝ) : EReal) := by
  let _ : ∀ v, MeasurableSpace (admArField v) := admArMeas
  rw [(admArFamily k j).admThetaLogVolume_eq_real_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr (Finset.ext fun v => ?_) fun v _ => ?_
  · exact (Set.Finite.mem_toFinset _).trans
      (Set.ext_iff.mp (admAr_support_eq k _ (admArSettings_logVolume_hull k j)) v)
  · have h := admArSettings_logVolume_hull k j v
    have := admAr_fact v
    let _ := admArMeas v
    have := admArBorel v
    have hpos : (admArSettings k j v).μ (admArSettings k j v).hullOfUnion ≠ 0 :=
      (admArFamily k j).admHullPos v
    have hfin : (admArSettings k j v).μ (admArSettings k j v).hullOfUnion ≠ ⊤ :=
      (admArFamily k j).admHullFinite v
    show (1 : ℝ) * Real.log ((admArSettings k j v).μ (admArSettings k j v).hullOfUnion).toReal = _
    rw [logVolume, ENNReal.log_pos_real hpos hfin, EReal.coe_eq_coe_iff] at h
    rw [one_mul, h]

/-- **The global q-side log-volume is `−∑_p j_p log p`**, computed through
`AdmissiblePlaceFamily.admQLogVolume_eq_finset_sum`; it is a real number here. -/
theorem admArFamily_qLogVolume (k j : Nat.Primes →₀ ℤ) :
    letI : ∀ v, MeasurableSpace (admArField v) := admArMeas
    globalQLogVolume (admArFamily k j).admSettings (admArFamily k j).admWeights =
      ((-∑ v ∈ j.support, (j v : ℝ) * Real.log (v : ℕ) : ℝ) : EReal) := by
  let _ : ∀ v, MeasurableSpace (admArField v) := admArMeas
  rw [(admArFamily k j).admQLogVolume_eq_finset_sum, ← Finset.sum_neg_distrib,
    EReal.coe_finsetSum]
  refine Finset.sum_congr (Finset.ext fun v => ?_) fun v _ => ?_
  · exact (Set.Finite.mem_toFinset _).trans
      (Set.ext_iff.mp (admAr_support_eq j _ (admArSettings_logVolume_q k j)) v)
  · have h := admArSettings_logVolume_q k j v
    show ((1 : ℝ) : EReal) * logVolume (admArSettings k j v).μ (admArSettings k j v).qPilot = _
    rw [h, EReal.coe_one, one_mul]

/-- The global comparison for the arithmetic family is `∑ k_p log p ≤ ∑ j_p log p`. -/
theorem admArFamily_comparison_iff (k j : Nat.Primes →₀ ℤ) :
    letI : ∀ v, MeasurableSpace (admArField v) := admArMeas
    GlobalLogVolumeComparison (admArFamily k j).admSettings (admArFamily k j).admWeights ↔
      ∑ v ∈ k.support, (k v : ℝ) * Real.log (v : ℕ) ≤
        ∑ v ∈ j.support, (j v : ℝ) * Real.log (v : ℕ) := by
  let _ : ∀ v, MeasurableSpace (admArField v) := admArMeas
  rw [GlobalLogVolumeComparison, admArFamily_qLogVolume, admArFamily_thetaLogVolume,
    EReal.coe_le_coe_iff, neg_le_neg_iff]

/-- The sign condition `|log(q)| > 0` (page 174) holds when `j ≥ 0` and `j ≠ 0`. -/
theorem admArFamily_qLogVolume_neg (k j : Nat.Primes →₀ ℤ) (hj : ∀ v, 0 ≤ j v) (hj0 : j ≠ 0) :
    letI : ∀ v, MeasurableSpace (admArField v) := admArMeas
    globalQLogVolume (admArFamily k j).admSettings (admArFamily k j).admWeights < 0 := by
  let _ : ∀ v, MeasurableSpace (admArField v) := admArMeas
  rw [admArFamily_qLogVolume, ← EReal.coe_zero, EReal.coe_lt_coe_iff, neg_lt_zero]
  refine Finset.sum_pos (fun v hv => mul_pos ?_ (Real.log_pos ?_))
    (Finsupp.support_nonempty_iff.mpr hj0)
  · exact_mod_cast lt_of_le_of_ne (hj v) (Ne.symm (Finsupp.mem_support_iff.mp hv))
  · exact_mod_cast v.2.one_lt

/-- **The conditional bridge on the arithmetic family.** If `k_p ≤ j_p` at every prime,
`j ≥ 0` and `j ≠ 0`, the sign condition holds and `admConclusion_of_placewiseContainment` gives
the conclusion of Corollary 3.12 for the global numbers of this family; its containment
hypothesis is proved here from `p^{j_p} ℤ_p ⊆ p^{k_p} ℤ_p`. A model test: the regions are
chosen here. -/
theorem admArFamily_conclusion (k j : Nat.Primes →₀ ℤ) (hkj : ∀ v, k v ≤ j v)
    (hj : ∀ v, 0 ≤ j v) (hj0 : j ≠ 0) :
    letI : ∀ v, MeasurableSpace (admArField v) := admArMeas
    ∃ hneg, Conclusion ((admArFamily k j).admPilotLogVolumes hneg) := by
  let _ : ∀ v, MeasurableSpace (admArField v) := admArMeas
  refine ⟨admArFamily_qLogVolume_neg k j hj hj0,
    (admArFamily k j).admConclusion_of_placewiseContainment (fun v => ?_) _⟩
  have := admAr_fact v
  let _ := admArMeas v
  have := admArBorel v
  exact admArSetting_containment (v : ℕ) (hkj v)

/-- The prime `2`. -/
def admArTwo : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- The prime `3`. -/
def admArThree : Nat.Primes := ⟨3, Nat.prime_three⟩

/-- **The family does not force the comparison.** For `k = δ_3`, `j = δ_2` (hull `3 ℤ_3` at `3`,
q-pilot region `2 ℤ_2` at `2`, `ℤ_p` elsewhere) the sign condition holds, and the conclusion of
Corollary 3.12 for the global numbers fails for every sign argument (`log 3 > log 2`). A model
test. -/
theorem admArExample_fails :
    letI : ∀ v, MeasurableSpace (admArField v) := admArMeas
    globalQLogVolume
        (admArFamily (Finsupp.single admArThree 1) (Finsupp.single admArTwo 1)).admSettings
        (admArFamily (Finsupp.single admArThree 1) (Finsupp.single admArTwo 1)).admWeights < 0 ∧
      ∀ hneg, ¬ Conclusion
        ((admArFamily (Finsupp.single admArThree 1) (Finsupp.single admArTwo 1)).admPilotLogVolumes
          hneg) := by
  let _ : ∀ v, MeasurableSpace (admArField v) := admArMeas
  have hsum : ∀ q : Nat.Primes, ∑ v ∈ (Finsupp.single q (1 : ℤ)).support,
      ((Finsupp.single q (1 : ℤ) v : ℤ) : ℝ) * Real.log (v : ℕ) = Real.log (q : ℕ) := by
    intro q
    rw [Finsupp.support_single q one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same,
      Int.cast_one, one_mul]
  refine ⟨admArFamily_qLogVolume_neg _ _ (fun v => ?_) (Finsupp.single_ne_zero.mpr one_ne_zero),
    fun hneg h => ?_⟩
  · rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  · have hc := ((admArFamily _ _).admConclusion_iff hneg).mp h
    rw [admArFamily_comparison_iff, hsum, hsum] at hc
    change Real.log ((3 : ℕ) : ℝ) ≤ Real.log ((2 : ℕ) : ℝ) at hc
    have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    norm_num at hc
    linarith

end Global

end IUT.PaperIII.Corollary312
