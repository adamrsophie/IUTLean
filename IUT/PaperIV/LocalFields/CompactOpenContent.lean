import IUT.PaperIV.LocalFields.VolumeBridge
import Mathlib.Topology.Sets.Compacts

/-!
# Compact open content of a finite extension of `ℚ_p`

Sources: Mochizuki, *Topics in Absolute Anabelian Geometry III*, Definition 3.1 (i), pages 66
and 67, Proposition 5.7 (i), pages 137 to 139, and Proposition 5.8 (iii), pages 139 and 140.
*Inter-universal Teichmüller Theory IV*, Propositions 1.1 and 1.2, pages 9 and 10, and
Proposition 1.4 (i) and its proof, pages 13 and 14. These manuscript pages were read and checked
against rendered images.

The additive volume on compact opens is translation invariant and gives the ring of integers
volume one. Proposition 5.7 (i)(a) prints a positive codomain although its domain includes
the empty set. We use real content, which is zero on the empty set by additivity and is
proved positive on every nonempty compact open. Only the latter sets enter the logarithm.
The degree division is from IUT IV, not part of the original volume normalization.

We partition into translates of a common small principal ideal, compare finitely additive
content directly with normalized Haar measure, and identify the resulting logarithm with
the `padicMuLog` used by `volBridge_muLog_integralClosure`. No measure extending the
supplied content is assumed.

## Not proved

* `LogCompactOpenVolume.lean` proves logarithm compatibility on nonempty compact open
  subsets of the units of one field on which the logarithm is injective.
  `UnitTorsionQuotientContent.lean` constructs the quotient content on compact opens
  of the one-field torsion quotient. Unrestricted opens are not treated.
* The packet assertion of IUT IV Proposition 1.4 (i): identification of the source
  log-volume on general compact open tensor packet regions with `padicPacketMuLog`.
* Proposition 5.8 (iii): reconstruction of the compact open domain and the log-volume
  map from the local Galois group, with the indicated Frobenius normalization.
-/

open MeasureTheory Measure Set Finset IUT.Prerequisites.PadicVolume
open scoped Pointwise

namespace IUT.PaperIV.LocalFields

section Content

variable {F : Type*} [NormedAddCommGroup F]

/-- Additive translate of a bundled compact open set. -/
def haarContentTranslate (x : F) (A : TopologicalSpace.CompactOpens F) :
    TopologicalSpace.CompactOpens F :=
  A.map (x + ·) (continuous_const.add continuous_id) (isOpenMap_add_left x)

/-- The three laws of [AbsTopIII], Proposition 5.7 (i)(a), for real content.
For uniqueness these laws are assumed of the supplied content on compact opens only. -/
def haarContentLaws (R : TopologicalSpace.CompactOpens F)
    (c : TopologicalSpace.CompactOpens F → ℝ) : Prop :=
  (∀ A B : TopologicalSpace.CompactOpens F,
    Disjoint (A : Set F) (B : Set F) → c (A ⊔ B) = c A + c B) ∧
    (∀ (x : F) A, c (haarContentTranslate x A) = c A) ∧ c R = 1

/-- Binary disjoint additivity implies finite disjoint additivity, including the empty union. -/
private theorem haarContent_sum {R : TopologicalSpace.CompactOpens F} {c}
    (hc : haarContentLaws R c) (s : Finset (TopologicalSpace.CompactOpens F))
    (hs : (s : Set (TopologicalSpace.CompactOpens F)).PairwiseDisjoint
      (fun B => (B : Set F))) :
    c (s.sup id) = ∑ B ∈ s, c B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := hc.1 ⊥ ⊥ (by simp)
    simp only [sup_idem] at h
    simpa using (show c ⊥ = 0 by linarith)
  | @insert B s hB ih =>
    have hs' : (s : Set (TopologicalSpace.CompactOpens F)).PairwiseDisjoint
        (fun B => (B : Set F)) := hs.subset (by simp)
    have hd : Disjoint (B : Set F) (↑(s.sup id) : Set F) := by
      rw [TopologicalSpace.CompactOpens.coe_finsetSup]
      exact disjoint_iUnion_right.mpr fun C => disjoint_iUnion_right.mpr fun hC =>
        hs (by simp) (by simp [hC]) (ne_of_mem_of_not_mem hC hB).symm
    rw [Finset.sup_insert, id_eq, hc.1 _ _ hd, ih hs', Finset.sum_insert hB]

/-- The compact open closed ball of positive radius in a proper ultrametric space. -/
private def haarContentBall [ProperSpace F] [IsUltrametricDist F]
    (x : F) {r : ℝ} (hr : 0 < r) : TopologicalSpace.CompactOpens F :=
  ⟨⟨Metric.closedBall x r, isCompact_closedBall _ _⟩,
    IsUltrametricDist.isOpen_closedBall _ hr.ne'⟩

/-- Translation of the ball at zero gives the ball at the translated center. -/
private theorem haarContent_translate_ball [ProperSpace F] [IsUltrametricDist F]
    (x : F) {r : ℝ} (hr : 0 < r) :
    haarContentTranslate x (haarContentBall 0 hr) = haarContentBall x hr := by
  apply TopologicalSpace.CompactOpens.ext
  change (x + ·) '' Metric.closedBall (0 : F) r = Metric.closedBall x r
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm, add_comm x z] using hz
  · intro hy
    refine ⟨y - x, ?_, show x + (y - x) = y by rw [add_comm x, sub_add_cancel]⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy

/-- All sufficiently small positive radii give a finite disjoint partition of a compact open
set into closed balls of that radius. -/
private theorem haarContent_ball_partition [ProperSpace F] [IsUltrametricDist F]
    (A : TopologicalSpace.CompactOpens F) :
    ∃ ε > (0 : ℝ), ∀ r, ∀ hr : 0 < r, r < ε →
      ∃ s : Finset (TopologicalSpace.CompactOpens F), A = s.sup id ∧
        (s : Set (TopologicalSpace.CompactOpens F)).PairwiseDisjoint
          (fun B => (B : Set F)) ∧
        ∀ B ∈ s, ∃ x : F, B = haarContentBall x hr := by
  classical
  obtain ⟨ε, hε, hsub⟩ := lebesgue_number_lemma_of_metric
    (c := fun _ : Unit => (A : Set F)) A.isCompact (fun _ => A.isOpen)
    (subset_iUnion (fun _ : Unit => (A : Set F)) ())
  refine ⟨ε, hε, fun r hr hlt => ?_⟩
  let ball : A → TopologicalSpace.CompactOpens F := fun x => haarContentBall x hr
  have hballs (x : A) : (ball x : Set F) ⊆ A := by
    obtain ⟨_, hx⟩ := hsub x x.2
    exact (Metric.closedBall_subset_ball hlt).trans hx
  obtain ⟨t, ht⟩ := A.isCompact.elim_finite_subcover
    (fun x : A => (ball x : Set F)) (fun x => (ball x).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_closedBall_self hr.le⟩)
  let s := t.image ball
  have hs (B) (hB : B ∈ s) : ∃ x ∈ t, ball x = B := Finset.mem_image.mp hB
  refine ⟨s, ?_, ?_, ?_⟩
  · apply TopologicalSpace.CompactOpens.ext
    rw [TopologicalSpace.CompactOpens.coe_finsetSup]
    refine Subset.antisymm ?_ (iUnion₂_subset fun B hB => ?_)
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
      exact mem_iUnion₂.mpr ⟨ball y, Finset.mem_image_of_mem ball hy, hxy⟩
    · obtain ⟨y, -, rfl⟩ := hs B hB
      exact hballs y
  · intro B hB C hC hBC
    obtain ⟨x, -, rfl⟩ := hs B hB
    obtain ⟨y, -, rfl⟩ := hs C hC
    rcases IsUltrametricDist.closedBall_eq_or_disjoint (x : F) (y : F) r with h | h
    · exact (hBC (TopologicalSpace.CompactOpens.ext h)).elim
    · exact h
  · intro B hB
    obtain ⟨x, -, rfl⟩ := hs B hB
    exact ⟨x, rfl⟩

/-- Two contents with the same normalization agree. Equal-radius partitions of the normalizer
and the given compact open fix the common volume of a ball. -/
private theorem haarContent_unique [ProperSpace F] [IsUltrametricDist F]
    (R A : TopologicalSpace.CompactOpens F) (hR : (R : Set F).Nonempty)
    {c d : TopologicalSpace.CompactOpens F → ℝ}
    (hc : haarContentLaws R c) (hd : haarContentLaws R d) : c A = d A := by
  classical
  obtain ⟨εR, hεR, hRpart⟩ := haarContent_ball_partition R
  obtain ⟨εA, hεA, hApart⟩ := haarContent_ball_partition A
  let r := min εR εA / 2
  have hmin : 0 < min εR εA := lt_min hεR hεA
  have hr : 0 < r := by dsimp [r]; positivity
  have hlt : r < min εR εA := by dsimp [r]; linarith
  let B := haarContentBall (0 : F) hr
  have calcContent (f) (hf : haarContentLaws R f) (s : Finset (TopologicalSpace.CompactOpens F))
      (hs : (s : Set (TopologicalSpace.CompactOpens F)).PairwiseDisjoint
        (fun C => (C : Set F)))
      (hballs : ∀ C ∈ s, ∃ x : F, C = haarContentBall x hr) :
      f (s.sup id) = (s.card : ℝ) * f B := by
    rw [haarContent_sum hf s hs]
    calc
      _ = ∑ _C ∈ s, f B := Finset.sum_congr rfl fun C hC => by
        obtain ⟨x, rfl⟩ := hballs C hC
        rw [← haarContent_translate_ball x hr, hf.2.1]
      _ = _ := by simp
  obtain ⟨s, hRs, hs, hsb⟩ := hRpart r hr (hlt.trans_le (min_le_left _ _))
  have hs0 : (s.card : ℝ) ≠ 0 := by
    intro h
    have he : s = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast h)
    rw [hRs, he] at hR
    simp at hR
  have ec := calcContent c hc s hs hsb
  have ed := calcContent d hd s hs hsb
  rw [← hRs, hc.2.2] at ec
  rw [← hRs, hd.2.2] at ed
  have eB : c B = d B := (mul_left_cancel₀ hs0) (ec.symm.trans ed)
  obtain ⟨t, hAt, ht, htb⟩ := hApart r hr (hlt.trans_le (min_le_right _ _))
  rw [hAt, calcContent c hc t ht htb, calcContent d hd t ht htb, eB]

end Content

section Field

variable (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Algebra ℚ_[p] L]
  [FiniteDimensional ℚ_[p] L] [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]

/-- The actual ring of integers, bundled as a compact open for the spectral norm. -/
noncomputable def haarContentIntegers :
    letI := spectralNorm.normedField ℚ_[p] L
    TopologicalSpace.CompactOpens L := by
  letI := spectralNorm.normedField ℚ_[p] L
  letI := spectralNorm.normedAlgebra ℚ_[p] L
  have h : IsOpen (integralClosure ℤ_[p] L : Set L) ∧
      IsCompact (integralClosure ℤ_[p] L : Set L) := by
    rw [padicBridge_integralClosure_eq_unitBall p L]
    exact padicVol_unitBall_isOpen_isCompact p
  exact ⟨⟨integralClosure ℤ_[p] L, h.2⟩, h.1⟩

/-- A compact open subset of a finite extension is a finite disjoint union of cosets of
one principal ideal `ϖ ^ m • R`, for any uniformizer `ϖ` of its ring of integers `R`. -/
theorem haarContent_coset_partition (ϖ : integralClosure ℤ_[p] L) (hϖ : Irreducible ϖ) :
    letI := spectralNorm.normedField ℚ_[p] L
    ∀ A : TopologicalSpace.CompactOpens L,
      ∃ m : ℕ, ∃ s : Finset (TopologicalSpace.CompactOpens L), A = s.sup id ∧
        (s : Set (TopologicalSpace.CompactOpens L)).PairwiseDisjoint
          (fun B => (B : Set L)) ∧
        ∀ B ∈ s, ∃ x : L,
          (B : Set L) = x +ᵥ (((ϖ : L) ^ m) • (integralClosure ℤ_[p] L : Set L)) := by
  let := spectralNorm.normedField ℚ_[p] L
  let := spectralNorm.normedAlgebra ℚ_[p] L
  have : IsUltrametricDist L := extLog_isUltrametricDist p
  have : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  intro A
  have h0 : (ϖ : L) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have h1 : ‖(ϖ : L)‖ < 1 := (padicBridge_mem_nonunits_iff p L ϖ).mp hϖ.not_isUnit
  obtain ⟨ε, hε, hpart⟩ := haarContent_ball_partition A
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε h1
  have hr : 0 < ‖(ϖ : L)‖ ^ m := pow_pos (norm_pos_iff.mpr h0) _
  obtain ⟨s, hA, hs, hb⟩ := hpart _ hr hm
  have hball : (haarContentBall (0 : L) hr : Set L) =
      ((ϖ : L) ^ m) • (integralClosure ℤ_[p] L : Set L) := by
    change Metric.closedBall 0 (‖(ϖ : L)‖ ^ m) = _
    rw [← norm_pow, ← volBridge_range_mul_eq_smul p L,
      ← padicBridge_closedBall_eq_range_mul p L (pow_ne_zero m h0)]
    ext y
    simp [Metric.mem_closedBall, dist_eq_norm]
  refine ⟨m, s, hA, hs, fun B hB => ?_⟩
  obtain ⟨x, rfl⟩ := hb B hB
  refine ⟨x, ?_⟩
  rw [← haarContent_translate_ball x hr, ← hball]
  rfl

/-- Normalized Haar content satisfies the three laws, so they are jointly inhabitable. -/
theorem haarContent_haar_laws :
    letI := spectralNorm.normedField ℚ_[p] L
    letI : MeasurableSpace L := borel L
    ∀ (μ : Measure L) [μ.IsAddHaarMeasure],
      haarContentLaws (haarContentIntegers p L)
        (fun A => (μ (A : Set L)).toReal / (μ (integralClosure ℤ_[p] L : Set L)).toReal) := by
  let := spectralNorm.normedField ℚ_[p] L
  let _ : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  intro μ _
  obtain ⟨h0, htop, -, -⟩ := volBridge_muLog_integralClosure p L μ
  refine ⟨?_, ?_, div_self (ENNReal.toReal_pos h0 htop).ne'⟩
  · intro A B hAB
    simp only [TopologicalSpace.CompactOpens.coe_sup, ← MeasureTheory.measureReal_def]
    rw [measureReal_union hAB B.isOpen.measurableSet A.isCompact.measure_lt_top.ne
      B.isCompact.measure_lt_top.ne, add_div]
  · intro x A
    change (μ (x +ᵥ (A : Set L))).toReal / _ = _
    rw [measure_vadd]

/-- On all compact open subsets, the three defining laws force the supplied content to be
normalized additive Haar content. No extension hypothesis on `c` is needed. -/
theorem haarContent_eq_haar :
    letI := spectralNorm.normedField ℚ_[p] L
    letI : MeasurableSpace L := borel L
    ∀ (μ : Measure L) [μ.IsAddHaarMeasure] (c : TopologicalSpace.CompactOpens L → ℝ),
      haarContentLaws (haarContentIntegers p L) c →
      ∀ A : TopologicalSpace.CompactOpens L,
        c A = (μ (A : Set L)).toReal / (μ (integralClosure ℤ_[p] L : Set L)).toReal := by
  let := spectralNorm.normedField ℚ_[p] L
  let := spectralNorm.normedAlgebra ℚ_[p] L
  let _ : MeasurableSpace L := borel L
  have : IsUltrametricDist L := extLog_isUltrametricDist p
  have : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  intro μ _ c hc A
  have hR : ((haarContentIntegers p L : TopologicalSpace.CompactOpens L) : Set L).Nonempty :=
    ⟨0, (integralClosure ℤ_[p] L).zero_mem⟩
  exact haarContent_unique (haarContentIntegers p L) A hR hc (haarContent_haar_laws p L μ)

/-- On nonempty compact opens, the natural logarithm of content is the logarithm of
normalized Haar content. The division by the field degree is the one-field
normalization in IUT IV, Proposition 1.4 (i). The packet comparison is not proved. -/
theorem haarContent_log_eq_padicMuLog :
    letI := spectralNorm.normedField ℚ_[p] L
    letI := spectralNorm.normedAlgebra ℚ_[p] L
    letI : MeasurableSpace L := borel L
    ∀ (μ : Measure L) [μ.IsAddHaarMeasure] (c : TopologicalSpace.CompactOpens L → ℝ),
      haarContentLaws (haarContentIntegers p L) c →
      ∀ A : TopologicalSpace.CompactOpens L, (A : Set L).Nonempty →
        0 < c A ∧
        Real.log (c A) =
          Real.log ((μ (A : Set L)).toReal / (μ (integralClosure ℤ_[p] L : Set L)).toReal) ∧
        Real.log (c A) / (Module.finrank ℚ_[p] L : ℝ) =
          padicMuLog p μ (integralClosure ℤ_[p] L : Set L) A := by
  let := spectralNorm.normedField ℚ_[p] L
  let := spectralNorm.normedAlgebra ℚ_[p] L
  let _ : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  intro μ _ c hc A hA
  obtain ⟨hR0, hRtop, -, -⟩ := volBridge_muLog_integralClosure p L μ
  rw [haarContent_eq_haar p L μ c hc A]
  exact ⟨div_pos
    (ENNReal.toReal_pos (A.isOpen.measure_ne_zero μ hA) A.isCompact.measure_lt_top.ne)
    (ENNReal.toReal_pos hR0 hRtop), rfl, rfl⟩

end Field

end IUT.PaperIV.LocalFields
