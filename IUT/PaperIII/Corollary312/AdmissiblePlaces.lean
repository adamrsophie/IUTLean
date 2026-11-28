import IUT.PaperIII.Corollary312.Places

/-!
# IUT III, Corollary 3.12: families over the places on which the global sum is honest

Source: Mochizuki, *Inter-universal Teichmüller Theory III*, Proposition 3.9 (i) and (iii),
pages 115 to 117; Corollary 3.12, statement and opening of the proof, page 174. Pages read for
this file: 115, 116, 117, 174. Pages checked against rendered images: 115, 116, 117, 174.

## What this file is and is not

**This file is not a formalization of Proposition 3.9 (iii) nor of Corollary 3.12.** It
changes no object of `Places.lean`; it adds a type, an abstract interface, whose terms carry,
besides the data used there (one `ComparisonSetting` and one positive weight at each place), the
proofs of the conditions under which the global log-volume of page 117 is a finite sum of real
numbers; nothing shows that the regions of the papers form such a family. As in
`Places.lean` and `Comparison.lean`, every region and every measure is an input; no region is
produced from initial Θ-data, Hodge theaters or the multiradial representation, and a statement
about these inputs is not a statement about the regions of the papers. The containment of the
q-pilot regions in the hulls stays an **unproved hypothesis**; nothing here gives evidence for
or against it.

## What the pages say

* Proposition 3.9 (iii), page 117 (rendered): the global log-volume is defined on the elements
  "whose components, indexed by `v_Q ∈ 𝕍_Q`, have zero log-volume" for all but finitely many
  `v_Q`, by adding the local log-volumes ("all but finitely many of which are zero!"), with
  values in `ℝ`.
* Proposition 3.9 (i), pages 115 and 116 (rendered): the local log-volumes are defined on
  `𝔐(−)`, the nonempty compact open subsets (nonarchimedean, page 115) or the compact closures
  of nonempty open subsets (archimedean, page 116), with values in `ℝ`.
* Corollary 3.12, page 174 (rendered): "`|log(q)| > 0` is easily computed"; the conclusion is
  `−|log(Θ)| ∈ ℝ` and `−|log(Θ)| ≥ −|log(q)|`.

## What is typed

* `AdmissiblePlaceFamily P X ι`: the data of `Places.lean` (a `ComparisonSetting` at each place
  and `PlaceWeights`) and exactly five proofs: the support condition of page 117 for the
  q-pilot family and for the family of hulls of unions, positive measure of each q-pilot region
  and of each hull, finite measure of each hull. No field relates the q-pilot regions to the
  hulls, and no field implies the conclusion (`AdmissiblePlacesExample.admExTwoPlace_fails`).
* `admThetaLogVolume_eq_finset_sum`, `admThetaLogVolume_eq_real_sum`: for an admissible family
  the global Θ-side log-volume is a `Finset.sum` over the finite support, and the coercion of a
  finite sum of real numbers `w_v · log μ_v(hull_v)`. The q side is likewise a `Finset.sum`
  (`admQLogVolume_eq_finset_sum`).
* `admArtifact_hypothesis_false`: the hypothesis of
  `conclusion_globalPilotLogVolumes_of_not_almostAllZero` (the hull family violates the support
  condition) is false for every admissible family, so that artifact theorem cannot be applied.
* `admPilotLogVolumes`, `admConclusion_iff`, `admConclusion_of_placewiseContainment`: the two
  numbers of Corollary 3.12, the conclusion as the global comparison alone (finiteness now
  follows from the fields), and the bridge with placewise containment as its one hypothesis.
* Examples (`AdmissiblePlacesExample`): admissible families on `Bool` and on `ℕ`; an admissible
  family on `Bool` for which the conclusion fails; for each of the five fields, a family that
  satisfies the other four and violates it. So the structure is inhabited and no field follows
  from the others.

## Interpretation choices and added hypotheses

1. *The support condition* is the printed condition of page 117, in the form
   `LogVolumeAlmostAllZero` of `Places.lean`.
2. *Positivity and finiteness* are not printed as conditions on a measure: pages 115 and 116
   print the domain `𝔐(−)` and the value set `ℝ`. Here each measure `μ_v` is an arbitrary input,
   so `μ_v(R) ≠ 0` and `μ_v(R) ≠ ∞` are added conditions, a reading of "nonempty compact open"
   and "valued in `ℝ`". For a Haar measure they follow from the printed domain; that inference
   is not formalized. Finiteness of each q-pilot measure is also a reading of the printed domain
   and is not a field; nothing below needs it.
3. *The sign condition* `globalQLogVolume < 0` (`|log(q)| > 0`, page 174) is not a field. It is
   the argument without which `globalPilotLogVolumes` of `Places.lean` cannot be formed, so it
   is an explicit argument of `admPilotLogVolumes`, and the bridge is stated for every such
   argument.

## Not proved

* Placewise containment (`PlacewiseContainment`): the open input. As recorded in
  `Places.lean`, the text asserts only the global numerical inequality (Step (xi-f)).
* That the regions of the papers give an admissible family: the regions are not constructed,
  and the support condition for the hulls is not argued on the pages read for this file (as
  recorded in `Places.lean`, the compactness argument of the proof gives finiteness at each
  place, which is the finiteness field, not the support field).
* The invariance of the global log-volume under `(M_MOD)_α` and its equality with an arithmetic
  degree (page 117).
-/

namespace IUT.PaperIII.Corollary312

open MeasureTheory Set

/-- A family over the places on which the global log-volume of Proposition 3.9 (iii), page
117, is a finite sum of real numbers: the data of `Places.lean` (a `ComparisonSetting` and a
positive weight at each place) and exactly five proofs. The two support fields are the printed
condition of page 117; the three measure fields are added conditions, a reading of the domain
`𝔐(−)` of pages 115 and 116 (see the module docstring).

No field relates the q-pilot regions to the hulls; the comparison and the containment are not
fields. Every region and measure is an input, not a region the papers produce. -/
structure AdmissiblePlaceFamily (P : Type*) (X : P → Type*) [∀ v, MeasurableSpace (X v)]
    (ι : P → Type*) where
  /-- The setting at each place: measure, hull data, q-pilot region and possible images. -/
  admSettings : ∀ v, ComparisonSetting (X v) (ι v)
  /-- The weight at each place. -/
  admWeights : PlaceWeights P
  /-- Page 117: the q-pilot family has zero log-volume at all but finitely many places. -/
  admQSupport : LogVolumeAlmostAllZero (fun v => (admSettings v).μ) fun v => (admSettings v).qPilot
  /-- Page 117: the family of hulls of unions has zero log-volume at all but finitely many
  places. -/
  admHullSupport :
    LogVolumeAlmostAllZero (fun v => (admSettings v).μ) fun v => (admSettings v).hullOfUnion
  /-- Added (reading of `𝔐(−)`, pages 115 and 116): each q-pilot region has positive measure. -/
  admQPos : ∀ v, (admSettings v).μ (admSettings v).qPilot ≠ 0
  /-- Added (reading of `𝔐(−)`, pages 115 and 116): each hull has positive measure. -/
  admHullPos : ∀ v, (admSettings v).μ (admSettings v).hullOfUnion ≠ 0
  /-- Added (reading of `𝔐(−)`, pages 115 and 116): each hull has finite measure. -/
  admHullFinite : ∀ v, (admSettings v).μ (admSettings v).hullOfUnion ≠ ⊤

namespace AdmissiblePlaceFamily

variable {P : Type*} {X : P → Type*} [∀ v, MeasurableSpace (X v)] {ι : P → Type*}
  (A : AdmissiblePlaceFamily P X ι)

/-- **The global Θ-side log-volume is a finite sum.** For an admissible family, the `∑ᶠ` of
`globalThetaLogVolume` is the `Finset.sum` over the finite support of page 117. The regions
and measures are inputs, not regions the papers produce. -/
theorem admThetaLogVolume_eq_finset_sum :
    globalThetaLogVolume A.admSettings A.admWeights =
      ∑ v ∈ A.admHullSupport.toFinset, weightedLocalLogVolume A.admWeights
        (fun v => (A.admSettings v).μ) (fun v => (A.admSettings v).hullOfUnion) v := by
  unfold globalThetaLogVolume globalLogVolume
  refine finsum_eq_sum_of_support_subset _ fun v hv =>
    Finset.mem_coe.mpr (A.admHullSupport.mem_toFinset.mpr ?_)
  exact fun (h0 : logVolume (A.admSettings v).μ (A.admSettings v).hullOfUnion = 0) =>
    hv (by simp only [weightedLocalLogVolume, h0, mul_zero])

/-- **The global q-side log-volume is a finite sum** over the finite support of the q-pilot
family. The regions and measures are inputs, not regions the papers produce. -/
theorem admQLogVolume_eq_finset_sum :
    globalQLogVolume A.admSettings A.admWeights =
      ∑ v ∈ A.admQSupport.toFinset, weightedLocalLogVolume A.admWeights
        (fun v => (A.admSettings v).μ) (fun v => (A.admSettings v).qPilot) v := by
  unfold globalQLogVolume globalLogVolume
  refine finsum_eq_sum_of_support_subset _ fun v hv =>
    Finset.mem_coe.mpr (A.admQSupport.mem_toFinset.mpr ?_)
  exact fun (h0 : logVolume (A.admSettings v).μ (A.admSettings v).qPilot = 0) =>
    hv (by simp only [weightedLocalLogVolume, h0, mul_zero])

/-- **The honest finite sum of real numbers** (Proposition 3.9 (iii), page 117, on the data
here): for an admissible family the global Θ-side log-volume is the real number
`∑_{v ∈ s} w_v · log μ_v(hull_v)`, `s` the finite support. The regions and measures are
inputs, not regions the papers produce. -/
theorem admThetaLogVolume_eq_real_sum :
    globalThetaLogVolume A.admSettings A.admWeights =
      ((∑ v ∈ A.admHullSupport.toFinset, A.admWeights.placeWeight v *
        Real.log ((A.admSettings v).μ (A.admSettings v).hullOfUnion).toReal : ℝ) : EReal) := by
  rw [admThetaLogVolume_eq_finset_sum, EReal.coe_finsetSum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [weightedLocalLogVolume, logVolume, ENNReal.log_pos_real (A.admHullPos v)
    (A.admHullFinite v), EReal.coe_mul]

/-- The global Θ-side log-volume of an admissible family is neither `−∞` nor `+∞`. -/
theorem admThetaLogVolume_ne_bot_ne_top :
    globalThetaLogVolume A.admSettings A.admWeights ≠ ⊥ ∧
      globalThetaLogVolume A.admSettings A.admWeights ≠ ⊤ :=
  globalLogVolume_finite A.admWeights A.admHullPos A.admHullFinite

/-- The global q-side log-volume of an admissible family is not `−∞`. -/
theorem admQLogVolume_ne_bot : globalQLogVolume A.admSettings A.admWeights ≠ ⊥ :=
  globalLogVolume_ne_bot A.admWeights fun v => (logVolume_eq_bot_iff _ _).not.mpr (A.admQPos v)

/-- **The artifact theorem cannot be applied.** The hypothesis of
`conclusion_globalPilotLogVolumes_of_not_almostAllZero`, that the hull family violates the
support condition, is false for every admissible family. -/
theorem admArtifact_hypothesis_false :
    ¬ ¬ LogVolumeAlmostAllZero (fun v => (A.admSettings v).μ)
      fun v => (A.admSettings v).hullOfUnion :=
  fun h => h A.admHullSupport

/-- The two numbers of Corollary 3.12 from an admissible family: `globalPilotLogVolumes` of
`Places.lean` with the positivity fields. The sign condition `hneg` (`|log(q)| > 0`, page 174)
is the argument without which that definition cannot be formed; it is not a field. -/
noncomputable def admPilotLogVolumes (hneg : globalQLogVolume A.admSettings A.admWeights < 0) :
    PilotLogVolumes :=
  globalPilotLogVolumes A.admSettings A.admWeights A.admQPos hneg A.admHullPos

/-- **On an admissible family the conclusion is the global comparison.** Finiteness of
`−|log(Θ)|`, the first conjunct of the conclusion (page 174), follows from the fields; the
conclusion is then exactly `GlobalLogVolumeComparison`, which is not proved here. The regions
are inputs, not regions the papers produce. -/
theorem admConclusion_iff (hneg : globalQLogVolume A.admSettings A.admWeights < 0) :
    Conclusion (A.admPilotLogVolumes hneg) ↔ GlobalLogVolumeComparison A.admSettings A.admWeights :=
  (conclusion_globalPilotLogVolumes_iff _ _ _ _ _).trans
    (and_iff_right A.admThetaLogVolume_ne_bot_ne_top.2)

/-- **Bridge over places on an admissible family (conditional).** Placewise containment of the
q-pilot regions in the hulls of the unions gives the conclusion of Corollary 3.12 for the global
numbers, for every sign argument `hneg`.

Conditional on `hcont`, the open input: the containment is not proved here, and the text
asserts only the global numerical form (Step (xi-f), as recorded in `Places.lean`). Every
other hypothesis of
`conclusion_of_placewiseContainment` is a field of the structure. The regions are inputs, not
regions the papers produce. -/
theorem admConclusion_of_placewiseContainment (hcont : PlacewiseContainment A.admSettings)
    (hneg : globalQLogVolume A.admSettings A.admWeights < 0) :
    Conclusion (A.admPilotLogVolumes hneg) :=
  conclusion_of_placewiseContainment A.admSettings A.admWeights A.admQPos hneg A.admHullPos
    A.admHullFinite A.admQSupport A.admHullSupport hcont

end AdmissiblePlaceFamily

/-! ## Examples: inhabitation and independence of the fields -/

namespace AdmissiblePlacesExample

open IntervalExample

/-- The interval setting of `Comparison.lean` (hull `Icc 0 (1/2)` of the two possible images)
with an arbitrary measure `μ` on `ℝ` and q-pilot region `q`. A model, not a setting of the
papers. -/
noncomputable def admExSetting (μ : Measure ℝ) (q : Set ℝ) : ComparisonSetting ℝ Bool :=
  { setting q with μ := μ }

/-- The hull of the union in `admExSetting` is `[0, 1/2]`, whatever the measure. -/
theorem admExSetting_hullOfUnion (μ : Measure ℝ) (q : Set ℝ) :
    (admExSetting μ q).hullOfUnion = Icc 0 (1 / 2) :=
  hull_union

/-- Lebesgue measure scaled by `2`. -/
noncomputable def admExTwoVol : Measure ℝ := ENNReal.ofReal 2 • volume

/-- `2 · Lebesgue` of `[0, b]` is `2b`. -/
theorem admExTwoVol_Icc (b : ℝ) : admExTwoVol (Icc 0 b) = ENNReal.ofReal (2 * b) := by
  rw [admExTwoVol, smul_apply, smul_eq_mul, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_mul (by norm_num)]

/-- `2 · Lebesgue` of `[0, 1/2]` is `1`. -/
theorem admExTwoVol_half : admExTwoVol (Icc 0 (1 / 2)) = 1 := by
  rw [admExTwoVol_Icc]; norm_num

/-- A constant family on `ℕ` whose local log-volume is `0` everywhere satisfies the support
condition. -/
theorem admEx_support_of_zero {μ : ℕ → Measure ℝ} {R : ℕ → Set ℝ}
    (h : ∀ v, logVolume (μ v) (R v) = 0) : LogVolumeAlmostAllZero μ R :=
  Set.finite_empty.subset fun v hv => hv (h v)

/-- A family on `ℕ` whose local log-volume is nonzero everywhere violates the support
condition. -/
theorem admEx_not_support_of_ne_zero {μ : ℕ → Measure ℝ} {R : ℕ → Set ℝ}
    (h : ∀ v, logVolume (μ v) (R v) ≠ 0) : ¬ LogVolumeAlmostAllZero μ R :=
  fun hfin => Set.infinite_univ (hfin.subset fun v _ => h v)

/-- **Inhabitation on two places.** With q-pilot regions `[0, a]`, `[0, b]` (`a, b > 0`) and
the interval setting of `TwoPlaceExample`, every field holds. A model test. -/
noncomputable def admExTwoPlace (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    AdmissiblePlaceFamily Bool (fun _ => ℝ) (fun _ => Bool) where
  admSettings := TwoPlaceExample.settings (TwoPlaceExample.qPair a b)
  admWeights := unitPlaceWeights Bool
  admQSupport := TwoPlaceExample.almostAllZero _ _
  admHullSupport := TwoPlaceExample.almostAllZero _ _
  admQPos := TwoPlaceExample.qPair_volume_ne_zero ha hb
  admHullPos := TwoPlaceExample.hullOfUnion_volume_ne_zero _
  admHullFinite := TwoPlaceExample.hullOfUnion_volume_ne_top _

/-- **An admissible family where the bridge applies.** With q-pilot region `[0, 1/2]` at both
places, the sign condition and placewise containment hold, so the conclusion holds for the
global numbers. A model test. -/
theorem admExTwoPlace_conclusion :
    ∃ hneg, Conclusion
      ((admExTwoPlace (1 / 2) (1 / 2) (by norm_num) (by norm_num)).admPilotLogVolumes hneg) := by
  refine ⟨TwoPlaceExample.globalQLogVolume_neg _ _ (by norm_num) (by norm_num), ?_⟩
  refine AdmissiblePlaceFamily.admConclusion_of_placewiseContainment _ (fun v => ?_) _
  cases v <;>
  · unfold ComparisonSetting.Containment
    show _ ⊆ (setting _).hullOfUnion
    rw [setting_hullOfUnion]; exact subset_rfl

/-- **No field implies the conclusion.** With q-pilot region `[0, 3/4]` at both places the
family is admissible and the sign condition holds, but the global comparison fails, and with it
the conclusion of Corollary 3.12 for the global numbers, for every sign argument. A model
test. -/
theorem admExTwoPlace_fails :
    globalQLogVolume
        (admExTwoPlace (3 / 4) (3 / 4) (by norm_num) (by norm_num)).admSettings
        (admExTwoPlace (3 / 4) (3 / 4) (by norm_num) (by norm_num)).admWeights < 0 ∧
      ¬ GlobalLogVolumeComparison
        (admExTwoPlace (3 / 4) (3 / 4) (by norm_num) (by norm_num)).admSettings
        (admExTwoPlace (3 / 4) (3 / 4) (by norm_num) (by norm_num)).admWeights ∧
      ∀ hneg, ¬ Conclusion
        ((admExTwoPlace (3 / 4) (3 / 4) (by norm_num) (by norm_num)).admPilotLogVolumes hneg) := by
  have hc : ¬ GlobalLogVolumeComparison
      (admExTwoPlace (3 / 4) (3 / 4) (by norm_num) (by norm_num)).admSettings
      (admExTwoPlace (3 / 4) (3 / 4) (by norm_num) (by norm_num)).admWeights := by
    show ¬ GlobalLogVolumeComparison (TwoPlaceExample.settings (TwoPlaceExample.qPair _ _))
      (unitPlaceWeights Bool)
    rw [TwoPlaceExample.globalComparison_iff _ _ (by norm_num)]; norm_num
  exact ⟨TwoPlaceExample.globalQLogVolume_neg _ _ (by norm_num) (by norm_num), hc,
    fun hneg h => hc ((AdmissiblePlaceFamily.admConclusion_iff _ hneg).mp h)⟩

/-- **Inhabitation on infinitely many places.** On `ℕ`, with Lebesgue measure scaled by `2`,
q-pilot region `[0, 1/2]` and the hull `[0, 1/2]` at every place, every local log-volume is `0`
and every field holds. A model test. -/
noncomputable def admExNat : AdmissiblePlaceFamily ℕ (fun _ => ℝ) (fun _ => Bool) where
  admSettings := fun _ => admExSetting admExTwoVol (Icc 0 (1 / 2))
  admWeights := unitPlaceWeights ℕ
  admQSupport := admEx_support_of_zero fun _ => by
    show ENNReal.log (admExTwoVol (Icc 0 (1 / 2))) = 0
    rw [admExTwoVol_half, ENNReal.log_one]
  admHullSupport := admEx_support_of_zero fun _ => by
    show ENNReal.log (admExTwoVol (admExSetting admExTwoVol (Icc 0 (1 / 2))).hullOfUnion) = 0
    rw [admExSetting_hullOfUnion, admExTwoVol_half, ENNReal.log_one]
  admQPos := fun _ => by
    show admExTwoVol (Icc 0 (1 / 2)) ≠ 0
    rw [admExTwoVol_half]; exact one_ne_zero
  admHullPos := fun _ => by
    show admExTwoVol (admExSetting admExTwoVol (Icc 0 (1 / 2))).hullOfUnion ≠ 0
    rw [admExSetting_hullOfUnion, admExTwoVol_half]; exact one_ne_zero
  admHullFinite := fun _ => by
    show admExTwoVol (admExSetting admExTwoVol (Icc 0 (1 / 2))).hullOfUnion ≠ ⊤
    rw [admExSetting_hullOfUnion, admExTwoVol_half]; exact ENNReal.one_ne_top

/-- **Independence of the q-pilot support field.** On `ℕ`, with Lebesgue measure scaled by `2`
and q-pilot region `[0, 1/4]` at every place, the hull family has log-volume `0` everywhere,
every measure field holds, and the q-pilot family violates the support condition. A model
test. -/
theorem admExIndep_qSupport :
    ¬ LogVolumeAlmostAllZero (fun _ : ℕ => (admExSetting admExTwoVol (Icc 0 (1 / 4))).μ)
        (fun _ => (admExSetting admExTwoVol (Icc 0 (1 / 4))).qPilot) ∧
      LogVolumeAlmostAllZero (fun _ : ℕ => (admExSetting admExTwoVol (Icc 0 (1 / 4))).μ)
        (fun _ => (admExSetting admExTwoVol (Icc 0 (1 / 4))).hullOfUnion) ∧
      (admExSetting admExTwoVol (Icc 0 (1 / 4))).μ
        (admExSetting admExTwoVol (Icc 0 (1 / 4))).qPilot ≠ 0 ∧
      (admExSetting admExTwoVol (Icc 0 (1 / 4))).μ
        (admExSetting admExTwoVol (Icc 0 (1 / 4))).hullOfUnion ≠ 0 ∧
      (admExSetting admExTwoVol (Icc 0 (1 / 4))).μ
        (admExSetting admExTwoVol (Icc 0 (1 / 4))).hullOfUnion ≠ ⊤ := by
  have hq : admExTwoVol (Icc 0 (1 / 4)) = ENNReal.ofReal (1 / 2) := by
    rw [admExTwoVol_Icc]; norm_num
  have hH : (admExSetting admExTwoVol (Icc 0 (1 / 4))).μ
      (admExSetting admExTwoVol (Icc 0 (1 / 4))).hullOfUnion = 1 := by
    rw [admExSetting_hullOfUnion]; exact admExTwoVol_half
  refine ⟨admEx_not_support_of_ne_zero fun _ => ?_, admEx_support_of_zero fun _ => ?_, ?_, ?_, ?_⟩
  · show ENNReal.log (admExTwoVol (Icc 0 (1 / 4))) ≠ 0
    rw [hq, Ne, ENNReal.log_eq_one_iff, ENNReal.ofReal_eq_one]; norm_num
  · rw [logVolume, hH, ENNReal.log_one]
  · show admExTwoVol (Icc 0 (1 / 4)) ≠ 0
    rw [hq]; simp
  · rw [hH]; exact one_ne_zero
  · rw [hH]; exact ENNReal.one_ne_top

/-- **Independence of the hull support field.** On `ℕ`, with Lebesgue measure and q-pilot
region `[0, 1]` at every place, the q-pilot family has log-volume `0` everywhere, every measure
field holds, and the hull family (measure `1/2` at every place) violates the support
condition. A model test. -/
theorem admExIndep_hullSupport :
    LogVolumeAlmostAllZero (fun _ : ℕ => (admExSetting volume (Icc 0 1)).μ)
        (fun _ => (admExSetting volume (Icc 0 1)).qPilot) ∧
      ¬ LogVolumeAlmostAllZero (fun _ : ℕ => (admExSetting volume (Icc 0 1)).μ)
        (fun _ => (admExSetting volume (Icc 0 1)).hullOfUnion) ∧
      (admExSetting volume (Icc 0 1)).μ (admExSetting volume (Icc 0 1)).qPilot ≠ 0 ∧
      (admExSetting volume (Icc 0 1)).μ (admExSetting volume (Icc 0 1)).hullOfUnion ≠ 0 ∧
      (admExSetting volume (Icc 0 1)).μ (admExSetting volume (Icc 0 1)).hullOfUnion ≠ ⊤ := by
  have hq : (admExSetting volume (Icc (0 : ℝ) 1)).μ
      (admExSetting volume (Icc (0 : ℝ) 1)).qPilot = 1 := by
    show volume (Icc (0 : ℝ) 1) = 1
    rw [Real.volume_Icc]; norm_num
  have hH : (admExSetting volume (Icc (0 : ℝ) 1)).μ
      (admExSetting volume (Icc (0 : ℝ) 1)).hullOfUnion = ENNReal.ofReal (1 / 2) := by
    rw [admExSetting_hullOfUnion]
    show volume (Icc (0 : ℝ) (1 / 2)) = _
    rw [Real.volume_Icc, sub_zero]
  refine ⟨admEx_support_of_zero fun _ => ?_, admEx_not_support_of_ne_zero fun _ => ?_, ?_, ?_, ?_⟩
  · rw [logVolume, hq, ENNReal.log_one]
  · rw [logVolume, hH, Ne, ENNReal.log_eq_one_iff, ENNReal.ofReal_eq_one]; norm_num
  · rw [hq]; exact one_ne_zero
  · rw [hH]; simp
  · rw [hH]; exact ENNReal.ofReal_ne_top

/-- **Independence of the q-pilot positivity field.** On `Bool`, with Lebesgue measure and the
empty q-pilot region, both support conditions hold (two places), the hull has positive finite
measure, and the q-pilot region has measure `0`. A model test. -/
theorem admExIndep_qPos :
    LogVolumeAlmostAllZero (fun _ : Bool => (admExSetting volume ∅).μ)
        (fun _ => (admExSetting volume ∅).qPilot) ∧
      LogVolumeAlmostAllZero (fun _ : Bool => (admExSetting volume ∅).μ)
        (fun _ => (admExSetting volume ∅).hullOfUnion) ∧
      (admExSetting volume ∅).μ (admExSetting volume ∅).qPilot = 0 ∧
      (admExSetting volume ∅).μ (admExSetting volume ∅).hullOfUnion ≠ 0 ∧
      (admExSetting volume ∅).μ (admExSetting volume ∅).hullOfUnion ≠ ⊤ := by
  have hH : (admExSetting volume (∅ : Set ℝ)).μ
      (admExSetting volume (∅ : Set ℝ)).hullOfUnion = ENNReal.ofReal (1 / 2) := by
    rw [admExSetting_hullOfUnion]
    show volume (Icc (0 : ℝ) (1 / 2)) = _
    rw [Real.volume_Icc, sub_zero]
  refine ⟨Set.toFinite _, Set.toFinite _, measure_empty, ?_, ?_⟩
  · rw [hH]; simp
  · rw [hH]; exact ENNReal.ofReal_ne_top

/-- **Independence of the hull positivity field.** On `Bool`, with the Dirac measure at `1` and
q-pilot region `[0, 1]`, both support conditions hold, the q-pilot region has measure `1`, the
hull `[0, 1/2]` has finite measure, and the hull has measure `0`. A model test. -/
theorem admExIndep_hullPos :
    LogVolumeAlmostAllZero (fun _ : Bool => (admExSetting (Measure.dirac 1) (Icc 0 1)).μ)
        (fun _ => (admExSetting (Measure.dirac 1) (Icc 0 1)).qPilot) ∧
      LogVolumeAlmostAllZero (fun _ : Bool => (admExSetting (Measure.dirac 1) (Icc 0 1)).μ)
        (fun _ => (admExSetting (Measure.dirac 1) (Icc 0 1)).hullOfUnion) ∧
      (admExSetting (Measure.dirac 1) (Icc 0 1)).μ
        (admExSetting (Measure.dirac 1) (Icc 0 1)).qPilot ≠ 0 ∧
      (admExSetting (Measure.dirac 1) (Icc 0 1)).μ
        (admExSetting (Measure.dirac 1) (Icc 0 1)).hullOfUnion = 0 ∧
      (admExSetting (Measure.dirac 1) (Icc 0 1)).μ
        (admExSetting (Measure.dirac 1) (Icc 0 1)).hullOfUnion ≠ ⊤ := by
  have hq : (admExSetting (Measure.dirac (1 : ℝ)) (Icc 0 1)).μ
      (admExSetting (Measure.dirac (1 : ℝ)) (Icc 0 1)).qPilot = 1 :=
    Measure.dirac_apply_of_mem ⟨zero_le_one, le_rfl⟩
  have hH : (admExSetting (Measure.dirac (1 : ℝ)) (Icc 0 1)).μ
      (admExSetting (Measure.dirac (1 : ℝ)) (Icc 0 1)).hullOfUnion = 0 := by
    rw [admExSetting_hullOfUnion]
    show Measure.dirac (1 : ℝ) (Icc 0 (1 / 2)) = 0
    rw [Measure.dirac_apply, Set.indicator_of_notMem]
    intro h; norm_num at h
  refine ⟨Set.toFinite _, Set.toFinite _, ?_, hH, ?_⟩
  · rw [hq]; exact one_ne_zero
  · rw [hH]; exact ENNReal.zero_ne_top

/-- **Independence of the hull finiteness field.** On `Bool`, with the measure `∞ · δ_0` and
q-pilot region `[0, 1]`, both support conditions hold, the q-pilot region and the hull have
positive measure, and the hull has infinite measure. A model test. -/
theorem admExIndep_hullFinite :
    LogVolumeAlmostAllZero
        (fun _ : Bool => (admExSetting ((⊤ : ENNReal) • Measure.dirac 0) (Icc 0 1)).μ)
        (fun _ => (admExSetting ((⊤ : ENNReal) • Measure.dirac 0) (Icc 0 1)).qPilot) ∧
      LogVolumeAlmostAllZero
        (fun _ : Bool => (admExSetting ((⊤ : ENNReal) • Measure.dirac 0) (Icc 0 1)).μ)
        (fun _ => (admExSetting ((⊤ : ENNReal) • Measure.dirac 0) (Icc 0 1)).hullOfUnion) ∧
      (admExSetting ((⊤ : ENNReal) • Measure.dirac 0) (Icc 0 1)).μ
        (admExSetting ((⊤ : ENNReal) • Measure.dirac 0) (Icc 0 1)).qPilot ≠ 0 ∧
      (admExSetting ((⊤ : ENNReal) • Measure.dirac 0) (Icc 0 1)).μ
        (admExSetting ((⊤ : ENNReal) • Measure.dirac 0) (Icc 0 1)).hullOfUnion ≠ 0 ∧
      (admExSetting ((⊤ : ENNReal) • Measure.dirac 0) (Icc 0 1)).μ
        (admExSetting ((⊤ : ENNReal) • Measure.dirac 0) (Icc 0 1)).hullOfUnion = ⊤ := by
  have hq : (admExSetting ((⊤ : ENNReal) • Measure.dirac (0 : ℝ)) (Icc 0 1)).μ
      (admExSetting ((⊤ : ENNReal) • Measure.dirac (0 : ℝ)) (Icc 0 1)).qPilot = ⊤ := by
    show ((⊤ : ENNReal) • Measure.dirac (0 : ℝ)) (Icc 0 1) = ⊤
    rw [smul_apply,
      Measure.dirac_apply_of_mem (s := Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩, smul_eq_mul,
      mul_one]
  have hH : (admExSetting ((⊤ : ENNReal) • Measure.dirac (0 : ℝ)) (Icc 0 1)).μ
      (admExSetting ((⊤ : ENNReal) • Measure.dirac (0 : ℝ)) (Icc 0 1)).hullOfUnion = ⊤ := by
    rw [admExSetting_hullOfUnion]
    show ((⊤ : ENNReal) • Measure.dirac (0 : ℝ)) (Icc 0 (1 / 2)) = ⊤
    rw [smul_apply,
      Measure.dirac_apply_of_mem (s := Icc (0 : ℝ) (1 / 2)) ⟨le_rfl, by norm_num⟩,
      smul_eq_mul,
      mul_one]
  refine ⟨Set.toFinite _, Set.toFinite _, ?_, ?_, hH⟩
  · rw [hq]; exact ENNReal.top_ne_zero
  · rw [hH]; exact ENNReal.top_ne_zero

end AdmissiblePlacesExample

end IUT.PaperIII.Corollary312
