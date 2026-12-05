import IUT.PaperIII.Corollary312.AdmissiblePlacesArithmetic
import IUT.PaperIV.LocalFields.UnitVolume

/-!
# Admissible places from a finite family of local fields

Sources: Mochizuki, *Inter-universal Teichmüller Theory III*, Remark 3.1.1 (ii), page 94,
Proposition 3.9 (i) and (iii), pages 115 and 117, and Corollary 3.12, page 174. Pages read for
this file and checked against rendered images: 94, 115, 117, 174.

This is a model test, not a formalization of those statements. The regions are powers of
the maximal ideals of supplied finite extensions of `ℚ_p`. No region is constructed from
the objects of the papers. The local degree sum over each selected prime is an added
hypothesis, not an assertion about the supplied fields arising from a common number field.

For one label and the identity intermediate tower in the weight on page 94, the coefficient
on the raw Haar logarithm is the inverse sum of the local degrees over the rational prime.
With the added degree sum hypothesis it is `1/n`. The equivalent coefficient on a logarithm
already divided by the local degree is `[L_v : ℚ_p]/n`. The local raw logarithm is
`−f_v k_v log p` with `f_v` the inertia degree and `k_v` the integer uniformizer exponent.

## Not proved

The identification of these input fields and regions with the finite-place completions of
a number field and the extensions of a global fractional ideal to their integer rings.
The volume bridge assumes `nfIdealLocalMatch` for the supplied fields, all places over each
represented prime, and coverage of the nonzero ideal's support.
For supplied fields with matching arithmetic local data, `AdmissiblePlacesIdealDegree.lean`
relates the weighted volume to the negative normalized log norm of a global fractional
ideal. This leaves the completion and ideal-extension identifications open. No
archimedean contribution or comparison of the regions of the papers is proved here.
-/

namespace IUT.PaperIII.Corollary312

open MeasureTheory Set
open IUT.Prerequisites.PadicVolume IUT.PaperIV.LocalFields
open scoped Pointwise

noncomputable section

section Local

variable (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Algebra ℚ_[p] L]
  [FiniteDimensional ℚ_[p] L] [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]

/-- The local degree is the ramification index times the inertia degree. -/
private theorem admNFLocalDegree :
    haveI := padicBridge_isLocalRing p L
    Module.finrank ℚ_[p] L =
      (IsLocalRing.maximalIdeal (integralClosure ℤ_[p] L)).ramificationIdx ℤ_[p] *
        unitVolResidueDegree p L := by
  have := padicBridge_isLocalRing p L
  have := padicBridge_maximalIdeal_liesOver p L
  exact (unitVol_ramificationIdx_mul_residueDegree p L
    (IsLocalRing.maximalIdeal (integralClosure ℤ_[p] L))).symm

/-- A uniformizer with its norm law in the spectral norm. -/
private theorem admNFUniformizer_exists :
    letI := spectralNorm.normedField ℚ_[p] L
    haveI := padicBridge_isLocalRing p L
    ∃ a : integralClosure ℤ_[p] L,
      IsLocalRing.maximalIdeal (integralClosure ℤ_[p] L) = Ideal.span {a} ∧
      0 < ‖(a : L)‖ ∧ ‖(a : L)‖ < 1 ∧
      ‖(a : L)‖ ^ (IsLocalRing.maximalIdeal (integralClosure ℤ_[p] L)).ramificationIdx ℤ_[p] =
        (p : ℝ)⁻¹ := by
  let _ := spectralNorm.normedField ℚ_[p] L
  have := padicBridge_isLocalRing p L
  have := padicBridge_maximalIdeal_liesOver p L
  obtain ⟨a, _, hspan, _, ha, hlt, hp, _, _⟩ :=
    padicBridge_uniformizer p L (IsLocalRing.maximalIdeal (integralClosure ℤ_[p] L))
  exact ⟨a, hspan, ha, hlt, hp⟩

/-- A uniformizer of the supplied field. -/
def admNFUniformizer : L := (admNFUniformizer_exists p L).choose

/-- The local Borel measurable space formed using the spectral norm. -/
abbrev admNFMeas : MeasurableSpace L :=
  letI := spectralNorm.normedField ℚ_[p] L
  borel L

/-- The ring of integers as a compact set with nonempty interior. -/
private def admNFIntegers :
    letI := spectralNorm.normedField ℚ_[p] L
    TopologicalSpace.PositiveCompacts L :=
  letI := spectralNorm.normedField ℚ_[p] L
  letI := spectralNorm.normedAlgebra ℚ_[p] L
  { carrier := {x | ‖x‖ ≤ 1}
    isCompact' := (padicVol_unitBall_isOpen_isCompact p).2
    interior_nonempty' := by
      rw [(padicVol_unitBall_isOpen_isCompact p (K := L)).1.interior_eq]
      exact ⟨0, by simp⟩ }

/-- Additive Haar measure with mass one on the local integer ring. -/
def admNFHaar : @Measure L (admNFMeas p L) :=
  letI := spectralNorm.normedField ℚ_[p] L
  letI := admNFMeas p L
  letI : BorelSpace L := ⟨rfl⟩
  Measure.addHaarMeasure (admNFIntegers p L)

/-- The local fractional ideal with uniformizer exponent `k`. -/
def admNFRegion (k : ℤ) : Set L := (admNFUniformizer p L ^ k) • (admNFIntegers p L : Set L)

/-- Mass of the local fractional ideal as a power of the uniformizer norm. -/
private theorem admNFRegion_mass_norm (k : ℤ) :
    letI := spectralNorm.normedField ℚ_[p] L
    admNFHaar p L (admNFRegion p L k) =
      ((‖admNFUniformizer p L ^ k‖₊ ^ Module.finrank ℚ_[p] L : NNReal) : ENNReal) := by
  let _ := spectralNorm.normedField ℚ_[p] L
  let _ := spectralNorm.normedAlgebra ℚ_[p] L
  let _ := admNFMeas p L
  have : BorelSpace L := ⟨rfl⟩
  have h0 : admNFUniformizer p L ≠ 0 :=
    norm_pos_iff.mp (admNFUniformizer_exists p L).choose_spec.2.1
  change Measure.addHaarMeasure (admNFIntegers p L)
    ((admNFUniformizer p L ^ k) • (admNFIntegers p L : Set L)) = _
  rw [volBridge_measure_smul p L (zpow_ne_zero k h0) _ (Measure.addHaarMeasure (admNFIntegers p L)),
    Measure.addHaarMeasure_self, mul_one]

/-- Local components have positive finite measure, including for negative exponents. -/
def admNFRegionPF (k : ℤ) :
    letI := admNFMeas p L
    PadicPosFiniteSet (admNFHaar p L) :=
  letI := admNFMeas p L
  { pfSet := admNFRegion p L k
    pfSet_ne_zero := by
      let _ := spectralNorm.normedField ℚ_[p] L
      have h0 : admNFUniformizer p L ≠ 0 :=
        norm_pos_iff.mp (admNFUniformizer_exists p L).choose_spec.2.1
      rw [admNFRegion_mass_norm]
      exact ENNReal.coe_ne_zero.mpr (pow_ne_zero _ (nnNorm_ne_zero_iff.mpr (zpow_ne_zero k h0)))
    pfSet_ne_top := by
      let _ := spectralNorm.normedField ℚ_[p] L
      rw [admNFRegion_mass_norm]
      exact ENNReal.coe_ne_top }

/-- The local region is compact and open in the spectral topology. -/
theorem admNFRegion_compact_open (k : ℤ) :
    letI := spectralNorm.normedField ℚ_[p] L
    IsCompact (admNFRegion p L k) ∧ IsOpen (admNFRegion p L k) := by
  let _ := spectralNorm.normedField ℚ_[p] L
  let _ := spectralNorm.normedAlgebra ℚ_[p] L
  have h0 : admNFUniformizer p L ≠ 0 :=
    norm_pos_iff.mp (admNFUniformizer_exists p L).choose_spec.2.1
  have h := padicVol_unitBall_isOpen_isCompact p (K := L)
  exact ⟨h.2.smul _, h.1.smul₀ (zpow_ne_zero k h0)⟩

/-- With Haar mass one on the integers, the local real logarithm is `−f k log p`. -/
theorem admNFRegion_log (k : ℤ) :
    Real.log (admNFHaar p L (admNFRegion p L k)).toReal =
      -((unitVolResidueDegree p L : ℝ) * (k : ℝ) * Real.log p) := by
  let _ := spectralNorm.normedField ℚ_[p] L
  have := padicBridge_isLocalRing p L
  have hπ := (admNFUniformizer_exists p L).choose_spec.2.2.2
  change ‖admNFUniformizer p L‖ ^
    (IsLocalRing.maximalIdeal (integralClosure ℤ_[p] L)).ramificationIdx ℤ_[p] = _ at hπ
  have hlog := congrArg Real.log hπ
  rw [Real.log_pow, Real.log_inv] at hlog
  rw [admNFRegion_mass_norm, ENNReal.coe_toReal, NNReal.coe_pow, coe_nnNorm,
    norm_zpow, Real.log_pow, Real.log_zpow, admNFLocalDegree p L, Nat.cast_mul]
  trans (unitVolResidueDegree p L : ℝ) * (k : ℝ) *
    ((IsLocalRing.maximalIdeal (integralClosure ℤ_[p] L)).ramificationIdx ℤ_[p] *
      Real.log ‖admNFUniformizer p L‖)
  · ring
  · rw [hlog]
    ring

/-- Local regions are ordered by reverse exponent order. -/
theorem admNFRegion_subset {k j : ℤ} (hkj : k ≤ j) :
    admNFRegion p L j ⊆ admNFRegion p L k := by
  let _ := spectralNorm.normedField ℚ_[p] L
  let a := admNFUniformizer p L
  have ha := (admNFUniformizer_exists p L).choose_spec
  have h0 : a ≠ 0 := norm_pos_iff.mp ha.2.1
  have he : a ^ j = a ^ k * a ^ (j - k) := by
    rw [← zpow_add₀ h0, add_sub_cancel]
  change a ^ j • (admNFIntegers p L : Set L) ⊆ a ^ k • (admNFIntegers p L : Set L)
  rw [he, ← smul_smul]
  apply Set.smul_set_mono
  rintro _ ⟨y, hy, rfl⟩
  change ‖y‖ ≤ 1 at hy
  change ‖a ^ (j - k) * y‖ ≤ 1
  rw [norm_mul, norm_zpow]
  exact (mul_le_mul
    (zpow_le_one₀ ha.2.1 ha.2.2.1.le (sub_nonneg.mpr hkj))
    hy (norm_nonneg _) zero_le_one).trans (one_mul 1).le

/-- At exponent zero the local region is the ring of integers. -/
theorem admNFRegion_zero :
    admNFRegion p L 0 = (integralClosure ℤ_[p] L : Set L) := by
  let _ := spectralNorm.normedField ℚ_[p] L
  rw [admNFRegion, zpow_zero, one_smul, padicBridge_integralClosure_eq_unitBall p L]
  rfl

/-- The comparison setting with one possible image and the identity hull on local ideals. -/
def admNFSetting (k j : ℤ) : @ComparisonSetting L (admNFMeas p L) Unit :=
  letI := admNFMeas p L
  { μ := admNFHaar p L
    hullDomain := Set.range (admNFRegion p L)
    hulls := Set.range (admNFRegion p L)
    hull := id
    isHullMap := ⟨subset_rfl, fun _ h => h, fun _ _ => rfl, fun _ _ => subset_rfl,
      fun _ _ _ _ h => h⟩
    qPilot := admNFRegion p L j
    image := fun _ => admNFRegion p L k
    union_mem := by rw [Set.iUnion_const]; exact ⟨k, rfl⟩ }

/-- The hull of the singleton image is the chosen local fractional ideal. -/
theorem admNFSetting_hull (k j : ℤ) :
    letI := admNFMeas p L
    (admNFSetting p L k j).hullOfUnion = admNFRegion p L k := by
  let _ := admNFMeas p L
  change (⋃ _ : Unit, admNFRegion p L k) = _
  exact Set.iUnion_const _

end Local

section Global

variable {V : Type*} [Fintype V] (prime : V → Nat.Primes)
  (L : V → Type*) [∀ v, Field (L v)] [∀ v, Algebra (admArField (prime v)) (L v)]
  [∀ v, FiniteDimensional (admArField (prime v)) (L v)]
  [∀ v, Algebra (@PadicInt (prime v : ℕ) (admAr_fact (prime v))) (L v)]
  [∀ v, IsScalarTower (@PadicInt (prime v : ℕ) (admAr_fact (prime v)))
    (admArField (prime v)) (L v)]

/-- The sum of the local degrees in the fiber over a rational prime. -/
def admNFFiberDegree (p : Nat.Primes) : ℕ := by
  classical
  exact ∑ v ∈ Finset.univ.filter (fun v => prime v = p),
    Module.finrank (admArField (prime v)) (L v)

/-- Added degree sum hypothesis: every represented rational prime has total degree `n`. -/
def admNFLocalDegreeSum (n : ℕ) : Prop :=
  ∀ p ∈ Set.range prime, admNFFiberDegree prime L p = n

/-- The single-label identity-tower weights on raw Haar logarithms. -/
def admNFWeights : PlaceWeights V where
  placeWeight v := (admNFFiberDegree prime L (prime v) : ℝ)⁻¹
  placeWeight_pos v := by
    classical
    have h : 0 < Module.finrank (admArField (prime v)) (L v) := Module.finrank_pos
    have h' : Module.finrank (admArField (prime v)) (L v) ≤
        admNFFiberDegree prime L (prime v) := by
      exact Finset.single_le_sum (f := fun w => Module.finrank (admArField (prime w)) (L w))
        (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩)
    exact inv_pos.mpr (by exact_mod_cast h.trans_le h')

/-- The local Borel structures used by the admissible family. -/
abbrev admNFMeasFamily (v : V) : MeasurableSpace (L v) :=
  letI := admAr_fact (prime v)
  admNFMeas (prime v : ℕ) (L v)

/-- The admissible model on finitely many places, with normalized local Haar measures. -/
def admNFFamily (k j : V → ℤ) :
    @AdmissiblePlaceFamily V L (admNFMeasFamily prime L) (fun _ => Unit) := by
  letI (v : V) := admAr_fact (prime v)
  letI : ∀ v, MeasurableSpace (L v) := admNFMeasFamily prime L
  let pf (v : V) (t : ℤ) := admNFRegionPF (prime v : ℕ) (L v) t
  exact
    { admSettings := fun v => admNFSetting (prime v : ℕ) (L v) (k v) (j v)
      admWeights := admNFWeights prime L
      admQSupport := Set.toFinite _
      admHullSupport := Set.toFinite _
      admQPos := fun v => (pf v (j v)).pfSet_ne_zero
      admHullPos := fun v => by
        rw [admNFSetting_hull]
        exact (pf v (k v)).pfSet_ne_zero
      admHullFinite := fun v => by
        rw [admNFSetting_hull]
        exact (pf v (k v)).pfSet_ne_top }

/-- Finite local model of the logarithmic ideal norm divided by a global degree `n`. -/
def admNFDegree (n : ℕ) (k : V → ℤ) : ℝ :=
  letI (v : V) := admAr_fact (prime v)
  (n : ℝ)⁻¹ * ∑ v, (unitVolResidueDegree (prime v : ℕ) (L v) : ℝ) *
      (k v : ℝ) * Real.log (prime v : ℕ)

variable {n : ℕ}

/-- The weighted global theta-side log-volume is minus the normalized model degree. -/
theorem admNFFamily_theta (hs : admNFLocalDegreeSum prime L n) (k j : V → ℤ) :
    letI : ∀ v, MeasurableSpace (L v) := admNFMeasFamily prime L
    globalThetaLogVolume (admNFFamily prime L k j).admSettings
        (admNFFamily prime L k j).admWeights =
      ((-admNFDegree prime L n k : ℝ) : EReal) := by
  classical
  let _ (v : V) := admAr_fact (prime v)
  let _ : ∀ v, MeasurableSpace (L v) := admNFMeasFamily prime L
  let A := admNFFamily prime L k j
  rw [A.admThetaLogVolume_eq_real_sum, admNFDegree, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  trans ∑ v, A.admWeights.placeWeight v *
    Real.log ((A.admSettings v).μ (A.admSettings v).hullOfUnion).toReal
  · apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hnot
    have hz : logVolume (A.admSettings v).μ (A.admSettings v).hullOfUnion = 0 := by
      by_contra h
      exact hnot (A.admHullSupport.mem_toFinset.mpr h)
    rw [logVolume, ENNReal.log_pos_real (A.admHullPos v) (A.admHullFinite v),
      EReal.coe_eq_zero] at hz
    rw [hz, mul_zero]
  · apply Finset.sum_congr rfl
    intro v _
    change (admNFFiberDegree prime L (prime v) : ℝ)⁻¹ *
      Real.log ((admNFHaar (prime v : ℕ) (L v))
        (admNFSetting (prime v : ℕ) (L v) (k v) (j v)).hullOfUnion).toReal = _
    rw [hs (prime v) ⟨v, rfl⟩, admNFSetting_hull, admNFRegion_log]
    ring

/-- The q-side analog, obtained by interchanging the two model ideals. -/
theorem admNFFamily_q (hs : admNFLocalDegreeSum prime L n) (k j : V → ℤ) :
    letI : ∀ v, MeasurableSpace (L v) := admNFMeasFamily prime L
    globalQLogVolume (admNFFamily prime L k j).admSettings (admNFFamily prime L k j).admWeights =
      ((-admNFDegree prime L n j : ℝ) : EReal) := by
  let _ (v : V) := admAr_fact (prime v)
  let _ : ∀ v, MeasurableSpace (L v) := admNFMeasFamily prime L
  rw [← admNFFamily_theta prime L hs j k]
  unfold globalQLogVolume globalThetaLogVolume
  congr 1
  funext v
  exact (admNFSetting_hull (prime v : ℕ) (L v) (j v) (k v)).symm

/-- Local divisibility gives the placewise containment consumed by the global interface. -/
theorem admNFFamily_containment (k j : V → ℤ) (hkj : ∀ v, k v ≤ j v) :
    letI : ∀ v, MeasurableSpace (L v) := admNFMeasFamily prime L
    PlacewiseContainment (admNFFamily prime L k j).admSettings := by
  let _ (v : V) := admAr_fact (prime v)
  let _ : ∀ v, MeasurableSpace (L v) := admNFMeasFamily prime L
  intro v
  change admNFRegion (prime v : ℕ) (L v) (j v) ⊆
    (admNFSetting (prime v : ℕ) (L v) (k v) (j v)).hullOfUnion
  rw [admNFSetting_hull]
  exact admNFRegion_subset (prime v : ℕ) (L v) (hkj v)

/-- Divisibility in the local model implies the normalized degree inequality, without a sign
condition. -/
theorem admNFDegree_le (hs : admNFLocalDegreeSum prime L n) (k j : V → ℤ)
    (hkj : ∀ v, k v ≤ j v) :
    admNFDegree prime L n k ≤ admNFDegree prime L n j := by
  let _ (v : V) := admAr_fact (prime v)
  let _ : ∀ v, MeasurableSpace (L v) := admNFMeasFamily prime L
  let A := admNFFamily prime L k j
  have h := globalLogVolumeComparison_of_placewiseContainment (X := L)
    A.admSettings A.admWeights
    A.admQSupport A.admHullSupport (admNFFamily_containment prime L k j hkj)
  change globalQLogVolume A.admSettings A.admWeights ≤
    globalThetaLogVolume A.admSettings A.admWeights at h
  rw [admNFFamily_q prime L hs, admNFFamily_theta prime L hs,
    EReal.coe_le_coe_iff, neg_le_neg_iff] at h
  exact h

/-- With positive q-side degree, local divisibility also runs the sign-dependent consumer. -/
theorem admNFFamily_conclusion (hs : admNFLocalDegreeSum prime L n) (k j : V → ℤ)
    (hkj : ∀ v, k v ≤ j v) (hj : 0 < admNFDegree prime L n j) :
    letI : ∀ v, MeasurableSpace (L v) := admNFMeasFamily prime L
    ∃ hneg, Conclusion ((admNFFamily prime L k j).admPilotLogVolumes hneg) := by
  let _ (v : V) := admAr_fact (prime v)
  let _ : ∀ v, MeasurableSpace (L v) := admNFMeasFamily prime L
  let A := admNFFamily prime L k j
  have hneg : globalQLogVolume A.admSettings A.admWeights < 0 := by
    rw [admNFFamily_q prime L hs, ← EReal.coe_zero, EReal.coe_lt_coe_iff, neg_lt_zero]
    exact hj
  exact ⟨hneg, A.admConclusion_of_placewiseContainment (admNFFamily_containment prime L k j hkj)
    hneg⟩

end Global

end

end IUT.PaperIII.Corollary312
