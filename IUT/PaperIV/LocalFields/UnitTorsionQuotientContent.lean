import IUT.PaperIV.LocalFields.LogCompactOpenVolume
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Compact open content on the torsion quotient of the local units

Sources: Mochizuki, *Inter-universal Teichmüller Theory IV*, Proposition 1.4 (i) and
proof of (ii), pages 13 and 14, and *Topics in Absolute Anabelian Geometry III*,
Proposition 5.7 (i)(a), (i)(c) and its proof, pages 137 to 139. These pages were read and
the formulas checked against rendered images.

The objects are the units of the integral closure of ℤₚ in a supplied finite extension
of ℚₚ, their actual torsion subgroup, and the quotient with its quotient topology.
Small translated logarithm balls give injective lifts. Content sums over finite
disjoint partitions of compact opens and equals the additive content of their
logarithm images. Content is zero at the empty set. The natural logarithm and degree
division on the nonempty domain use the one-field normalization of IUT IV.

## Not proved

No extension to unrestricted opens, reconstruction from absolute Galois groups, or
identification with the source content or weights on tensor packets is asserted.
-/

open Set Finset Topology MeasureTheory Measure

namespace IUT.PaperIV.LocalFields

variable (p : ℕ) [hp : Fact p.Prime] (L : Type*) [Field L] [Algebra ℚ_[p] L]
  [FiniteDimensional ℚ_[p] L] [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]

/-- The torsion quotient of the units of the local integer ring. -/
abbrev unitTqQuot :=
  (integralClosure ℤ_[p] L)ˣ ⧸ CommGroup.torsion (integralClosure ℤ_[p] L)ˣ

/-- The projection from the local units to their torsion quotient. -/
noncomputable abbrev unitTqMk : (integralClosure ℤ_[p] L)ˣ → unitTqQuot p L := QuotientGroup.mk

/-- The unit inclusion takes values of spectral norm one. -/
private theorem unitTq_norm (u : (integralClosure ℤ_[p] L)ˣ) :
    letI := spectralNorm.normedField ℚ_[p] L
    ‖unitVolIncl p L u‖ = 1 :=
  (padicBridge_isUnit_iff p L _).1 u.isUnit

/-- The unit inclusion has the usual subspace topology and open image. -/
private theorem unitTq_inclOpen :
    letI := spectralNorm.normedField ℚ_[p] L
    IsOpenEmbedding (unitVolIncl p L) := by
  let := spectralNorm.normedField ℚ_[p] L
  let := spectralNorm.normedAlgebra ℚ_[p] L
  have : IsUltrametricDist L := extLog_isUltrametricDist p
  have h : IsClosedEmbedding ((↑) : integralClosure ℤ_[p] L → L) :=
    ⟨IsEmbedding.subtypeVal, by
      rw [Subtype.range_coe_subtype]
      exact (haarContentIntegers p L).isCompact.isClosed⟩
  have he : IsEmbedding (unitVolIncl p L) :=
    Units.isEmbedding_val₀.comp (h.units_map (f := (algebraMap _ L).toMonoidHom)).isEmbedding
  refine ⟨he, ?_⟩
  change IsOpen (Set.range (fun u : (integralClosure ℤ_[p] L)ˣ =>
    ((u : integralClosure ℤ_[p] L) : L)))
  rw [padicBridge_range_units_eq_unitSphere p L]
  simpa [Metric.sphere, dist_zero_right] using
    (IsUltrametricDist.isOpen_sphere (x := (0 : L)) one_ne_zero)

/-- The unit inclusion also has closed image. -/
private theorem unitTq_inclClosed :
    letI := spectralNorm.normedField ℚ_[p] L
    IsClosedEmbedding (unitVolIncl p L) := by
  let := spectralNorm.normedField ℚ_[p] L
  refine ⟨(unitTq_inclOpen p L).isEmbedding, ?_⟩
  change IsClosed (Set.range (fun u : (integralClosure ℤ_[p] L)ˣ =>
    ((u : integralClosure ℤ_[p] L) : L)))
  rw [padicBridge_range_units_eq_unitSphere p L]
  exact isClosed_eq continuous_norm continuous_const

/-- The logarithm on units, as a multiplicative homomorphism to the additive field. -/
noncomputable def unitTqLog :
    (integralClosure ℤ_[p] L)ˣ →* Multiplicative L := by
  letI := spectralNorm.normedField ℚ_[p] L
  letI := spectralNorm.normedAlgebra ℚ_[p] L
  exact unitVolLogHom p (unitVolIncl p L) (unitTq_norm p L)

/-- Its kernel is exactly the torsion subgroup. -/
private theorem unitTq_ker :
    (unitTqLog p L).ker = CommGroup.torsion (integralClosure ℤ_[p] L)ˣ :=
  Subgroup.ext fun u => unitVol_extLogUnit_eq_zero_iff p L u

/-- Radii strictly inside the isometric disc can be chosen arbitrarily small. -/
private theorem unitTq_small (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ (p : ℝ) * r ^ (p - 1) < 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  let r := min (ε / 2) (1 / (2 * (p : ℝ)))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hhalf : r ≤ 1 / (2 * (p : ℝ)) := min_le_right _ _
  have hr1 : r ≤ 1 := hhalf.trans ((div_le_one (by positivity)).2 (by linarith))
  refine ⟨r, hr, (min_le_left _ _).trans_lt (by linarith), ?_⟩
  calc
    _ ≤ (p : ℝ) * r := mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hr.le hr1 (by have := hp.out.two_le; omega)) hp0.le
    _ ≤ (p : ℝ) * (1 / (2 * (p : ℝ))) := mul_le_mul_of_nonneg_left hhalf hp0.le
    _ = 1 / 2 := by field_simp
    _ < 1 := by norm_num

/-- On sufficiently close pairs, the logarithm preserves distance in the field. -/
private theorem unitTq_dist :
    letI := spectralNorm.normedField ℚ_[p] L
    ∀ {r : ℝ}, (p : ℝ) * r ^ (p - 1) < 1 →
      ∀ a b : (integralClosure ℤ_[p] L)ˣ,
        dist (unitVolIncl p L b) (unitVolIncl p L a) ≤ r →
        dist (Multiplicative.toAdd (unitTqLog p L b))
          (Multiplicative.toAdd (unitTqLog p L a)) =
          dist (unitVolIncl p L b) (unitVolIncl p L a) := by
  let := spectralNorm.normedField ℚ_[p] L
  let := spectralNorm.normedAlgebra ℚ_[p] L
  have : CompleteSpace L := FiniteDimensional.completeSpace ℚ_[p] L
  intro r hr a b hab
  let ι := unitVolIncl p L
  let ℓ := unitTqLog p L
  let x := ι (a⁻¹ * b) - 1
  have hx : ‖x‖ = dist (ι b) (ι a) := by
    rw [dist_eq_norm]
    exact unitVol_norm_inv_mul_sub_one ι (unitTq_norm p L) a b
  have hdisc : (p : ℝ) * ‖x‖ ^ (p - 1) < 1 := by
    apply lt_of_le_of_lt _ hr
    rw [hx]
    gcongr
  have hx1 := extLog_lt_one_of_mul_pow_lt_one hp.out.one_lt.le hdisc
  have hzero : (p : ℝ) * ‖(0 : L)‖ ^ (p - 1) < 1 := by
    have h : p - 1 ≠ 0 := by have := hp.out.two_le; omega
    simp [h]
  have he := extLogOnePlus_norm_sub_eq p hdisc hzero
  rw [extLogOnePlus_zero, sub_zero, sub_zero, hx] at he
  have hf := extLogUnit_one_add p hx1
  have hxadd : 1 + x = ι (a⁻¹ * b) := by dsimp [x]; ring
  rw [hxadd] at hf
  change dist (Multiplicative.toAdd (ℓ b)) (Multiplicative.toAdd (ℓ a)) = _
  rw [dist_eq_norm, ← he, ← hf]
  congr 1
  change Multiplicative.toAdd (ℓ b) - Multiplicative.toAdd (ℓ a) =
    Multiplicative.toAdd (ℓ (a⁻¹ * b))
  rw [map_mul, map_inv, toAdd_mul, toAdd_inv]
  abel

/-- Every sufficiently small closed ball at a unit maps onto the ball at its logarithm. -/
private theorem unitTq_imageBall :
    letI := spectralNorm.normedField ℚ_[p] L
    ∀ {r : ℝ}, 0 ≤ r → (p : ℝ) * r ^ (p - 1) < 1 →
      ∀ a : (integralClosure ℤ_[p] L)ˣ,
      (fun u => Multiplicative.toAdd (unitTqLog p L u)) ''
        (unitVolIncl p L ⁻¹' Metric.closedBall (unitVolIncl p L a) r) =
        Metric.closedBall (Multiplicative.toAdd (unitTqLog p L a)) r := by
  let := spectralNorm.normedField ℚ_[p] L
  let := spectralNorm.normedAlgebra ℚ_[p] L
  have : CompleteSpace L := FiniteDimensional.completeSpace ℚ_[p] L
  have : IsUltrametricDist L := extLog_isUltrametricDist p
  intro r hr0 hr a
  let ι := unitVolIncl p L
  let ℓ := unitTqLog p L
  let f (u : (integralClosure ℤ_[p] L)ˣ) := Multiplicative.toAdd (ℓ u)
  change f '' (ι ⁻¹' Metric.closedBall (ι a) r) = Metric.closedBall (f a) r
  ext z
  constructor
  · rintro ⟨b, hb, rfl⟩
    change dist (ι b) (ι a) ≤ r at hb
    rwa [Metric.mem_closedBall, unitTq_dist p L hr a b hb]
  · intro hz
    have hz' : z - f a ∈ {x : L | ‖x‖ ≤ r} := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    rw [← extLogOnePlus_image_closedBall p hr0 hr] at hz'
    obtain ⟨x, hx, hxz⟩ := hz'
    have hx1 : ‖x‖ < 1 :=
      (show ‖x‖ ≤ r from hx).trans_lt
        (extLog_lt_one_of_mul_pow_lt_one hp.out.one_lt.le hr)
    have hu : 1 + x ∈ Set.range ι := by
      change 1 + x ∈ Set.range (fun u : (integralClosure ℤ_[p] L)ˣ =>
        ((u : integralClosure ℤ_[p] L) : L))
      rw [padicBridge_range_units_eq_unitSphere p L]
      exact extLog_norm_one_add hx1
    obtain ⟨u, hu⟩ := hu
    refine ⟨a * u, ?_, ?_⟩
    · change dist (ι (a * u)) (ι a) ≤ r
      rw [dist_eq_norm, map_mul, hu, show ι a * (1 + x) - ι a = ι a * x by ring,
        norm_mul, unitTq_norm p L a, one_mul]
      exact hx
    · have hf : f u = z - f a := by
        change extLogUnit (ι u) = _
        rw [hu, extLogUnit_one_add p hx1, hxz]
      change Multiplicative.toAdd (ℓ (a * u)) = z
      rw [map_mul, toAdd_mul]
      change f a + f u = z
      rw [hf]
      abel

/-- The unit logarithm is continuous, by its local distance identity. -/
private theorem unitTq_logContinuous :
    letI := spectralNorm.normedField ℚ_[p] L
    Continuous (fun u => Multiplicative.toAdd (unitTqLog p L u)) := by
  let := spectralNorm.normedField ℚ_[p] L
  rw [continuous_iff_continuousAt]
  intro a
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨r, hr, hre, hpr⟩ := unitTq_small p ε hε
  have hopen : IsOpen (unitVolIncl p L ⁻¹' Metric.ball (unitVolIncl p L a) r) :=
    Metric.isOpen_ball.preimage (unitTq_inclOpen p L).continuous
  filter_upwards [hopen.mem_nhds (show dist (unitVolIncl p L a) (unitVolIncl p L a) < r
    by simpa using hr)] with b hb
  change dist (unitVolIncl p L b) (unitVolIncl p L a) < r at hb
  rw [unitTq_dist p L hpr a b hb.le]
  exact hb.trans hre

/-- The unit logarithm sends open sets to open sets in the ambient field. -/
private theorem unitTq_logOpen :
    letI := spectralNorm.normedField ℚ_[p] L
    IsOpenMap (fun u => Multiplicative.toAdd (unitTqLog p L u)) := by
  let := spectralNorm.normedField ℚ_[p] L
  let := spectralNorm.normedAlgebra ℚ_[p] L
  have : IsUltrametricDist L := extLog_isUltrametricDist p
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp
    (((unitTq_inclOpen p L).isOpenMap U hU).mem_nhds (mem_image_of_mem _ ha))
  obtain ⟨r, hr, hre, hpr⟩ := unitTq_small p ε hε
  have h : unitVolIncl p L ⁻¹' Metric.closedBall (unitVolIncl p L a) r ⊆ U := by
    intro b hb
    obtain ⟨c, hc, he⟩ := hsub ((Metric.closedBall_subset_ball hre) hb)
    exact (unitTq_inclOpen p L).injective he ▸ hc
  apply Filter.mem_of_superset
    ((IsUltrametricDist.isOpen_closedBall _ hr.ne').mem_nhds (Metric.mem_closedBall_self hr.le))
  rw [← unitTq_imageBall p L hr.le hpr a]
  exact Set.image_mono h

/-- The underlying first isomorphism theorem with the torsion subgroup as kernel. -/
private noncomputable def unitTqEquiv :
    unitTqQuot p L ≃* (unitTqLog p L).range :=
  (QuotientGroup.quotientMulEquivOfEq (unitTq_ker p L).symm).trans
    (QuotientGroup.quotientKerEquivRange (unitTqLog p L))

/-- The descended logarithm evaluated on a coset is the logarithm of its representative. -/
private theorem unitTqEquiv_mk (u : (integralClosure ℤ_[p] L)ˣ) :
    (unitTqEquiv p L (unitTqMk p L u) : Multiplicative L) = unitTqLog p L u := by
  simp [unitTqEquiv, unitTqMk, QuotientGroup.quotientKerEquivRange]
  rfl

/-- The logarithm descends to a homeomorphism onto its image with the subspace topology. -/
noncomputable def unitTqHomeomorph :
    letI := spectralNorm.normedField ℚ_[p] L
    unitTqQuot p L ≃ₜ (unitTqLog p L).range := by
  letI := spectralNorm.normedField ℚ_[p] L
  have hq : IsOpenQuotientMap (unitTqMk p L) := QuotientGroup.isOpenQuotientMap_mk
  have he : ((unitTqEquiv p L).toEquiv ∘ unitTqMk p L) =
      (unitTqLog p L).rangeRestrict := by
    funext u
    exact Subtype.ext (unitTqEquiv_mk p L u)
  refine (unitTqEquiv p L).toEquiv.toHomeomorphOfContinuousOpen
    (hq.continuous_comp_iff.mp ?_) (hq.isOpenMap_iff.mpr ?_)
  · rw [he]
    exact (unitTq_logContinuous p L).subtype_mk _
  · rw [he]
    have hOpen : IsOpenMap (unitTqLog p L) := unitTq_logOpen p L
    exact hOpen.codRestrict (s := (unitTqLog p L).range) (fun u => ⟨u, rfl⟩)

/-- The homeomorphism is induced by the prescribed unit logarithm. -/
theorem unitTqHomeomorph_mk (u : (integralClosure ℤ_[p] L)ˣ) :
    letI := spectralNorm.normedField ℚ_[p] L
    (unitTqHomeomorph p L (unitTqMk p L u) : Multiplicative L) = unitTqLog p L u :=
  unitTqEquiv_mk p L u

/-- The descended logarithm as a map into the ambient field. -/
noncomputable def unitTqDesc : unitTqQuot p L → L :=
  fun q => Multiplicative.toAdd (unitTqEquiv p L q : Multiplicative L)

/-- The descended logarithm composed with the quotient map is the original logarithm. -/
theorem unitTqDesc_mk (u : (integralClosure ℤ_[p] L)ˣ) :
    unitTqDesc p L (unitTqMk p L u) = Multiplicative.toAdd (unitTqLog p L u) :=
  congrArg Multiplicative.toAdd (unitTqEquiv_mk p L u)

/-- The descended logarithm embeds the quotient in the field. -/
private theorem unitTq_descInjective : Function.Injective (unitTqDesc p L) :=
  fun _ _ h => (unitTqEquiv p L).injective (Subtype.ext (Multiplicative.toAdd.injective h))

/-- The descended logarithm is continuous and open in the field. -/
private theorem unitTq_descMaps :
    letI := spectralNorm.normedField ℚ_[p] L
    Continuous (unitTqDesc p L) ∧ IsOpenMap (unitTqDesc p L) := by
  let := spectralNorm.normedField ℚ_[p] L
  have hq : IsOpenQuotientMap (unitTqMk p L) := QuotientGroup.isOpenQuotientMap_mk
  have h : unitTqDesc p L ∘ unitTqMk p L = _ := funext (unitTqDesc_mk p L)
  exact ⟨hq.continuous_comp_iff.mp (h.symm ▸ unitTq_logContinuous p L),
    hq.isOpenMap_iff.mpr (h.symm ▸ unitTq_logOpen p L)⟩

/-- The image of a compact open of the quotient under the descended logarithm. -/
noncomputable def unitTqLogRegion :
    letI := spectralNorm.normedField ℚ_[p] L
    TopologicalSpace.CompactOpens (unitTqQuot p L) → TopologicalSpace.CompactOpens L := by
  let := spectralNorm.normedField ℚ_[p] L
  exact fun B => B.map (unitTqDesc p L) (unitTq_descMaps p L).1 (unitTq_descMaps p L).2

/-- The projection of a compact open of the units is compact open. -/
noncomputable def unitTqProject :
    letI := spectralNorm.normedField ℚ_[p] L
    TopologicalSpace.CompactOpens (integralClosure ℤ_[p] L)ˣ →
      TopologicalSpace.CompactOpens (unitTqQuot p L) := by
  let := spectralNorm.normedField ℚ_[p] L
  exact fun A => A.map (unitTqMk p L) QuotientGroup.continuous_mk
    QuotientGroup.isOpenQuotientMap_mk.isOpenMap

/-- The projection restricts to a homeomorphism on each injective compact open lift. -/
noncomputable def unitTqLiftHomeomorph :
    letI := spectralNorm.normedField ℚ_[p] L
    ∀ (A : TopologicalSpace.CompactOpens (integralClosure ℤ_[p] L)ˣ),
      Set.InjOn (unitTqMk p L) (A : Set (integralClosure ℤ_[p] L)ˣ) →
      A ≃ₜ unitTqProject p L A := by
  let := spectralNorm.normedField ℚ_[p] L
  intro A hA
  let q := unitTqMk p L
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  have h : IsOpenEmbedding ((A : Set (integralClosure ℤ_[p] L)ˣ).domRestrict q) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hq.continuous.comp continuous_subtype_val) (fun x y e => Subtype.ext (hA x.2 y.2 e))
      (hq.isOpenMap.domRestrict A.isOpen)
  exact h.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (Set.range_domRestrict q _))

/-- A ball in the units, cut out by its image in the field. -/
private noncomputable def unitTqBall :
    letI := spectralNorm.normedField ℚ_[p] L
    ∀ (_ : (integralClosure ℤ_[p] L)ˣ) {r : ℝ}, 0 < r →
      TopologicalSpace.CompactOpens (integralClosure ℤ_[p] L)ˣ := by
  let := spectralNorm.normedField ℚ_[p] L
  let := spectralNorm.normedAlgebra ℚ_[p] L
  have : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  have : IsUltrametricDist L := extLog_isUltrametricDist p
  intro a r hr
  refine ⟨⟨unitVolIncl p L ⁻¹' Metric.closedBall (unitVolIncl p L a) r,
    (unitTq_inclClosed p L).isCompact_preimage (isCompact_closedBall _ _)⟩,
    (IsUltrametricDist.isOpen_closedBall _ hr.ne').preimage (unitTq_inclOpen p L).continuous⟩

/-- A finite disjoint partition of a quotient region with an injective lift of each piece. -/
def unitTqPartition :
    letI := spectralNorm.normedField ℚ_[p] L
    ∀ (_ : TopologicalSpace.CompactOpens (unitTqQuot p L))
      (_ : Finset (TopologicalSpace.CompactOpens (unitTqQuot p L)))
      (_ : TopologicalSpace.CompactOpens (unitTqQuot p L) →
        TopologicalSpace.CompactOpens (integralClosure ℤ_[p] L)ˣ), Prop := by
  let := spectralNorm.normedField ℚ_[p] L
  exact fun B s a => s.sup id = B ∧
    (s : Set (TopologicalSpace.CompactOpens (unitTqQuot p L))).PairwiseDisjoint
      (fun C => (C : Set (unitTqQuot p L))) ∧
    ∀ C ∈ s, Set.InjOn (unitTqMk p L) (a C : Set _) ∧ unitTqProject p L (a C) = C

/-- Every compact open of the quotient has finitely many disjoint compact open pieces
with injective compact open lifts. No section is assumed. -/
theorem unitTq_hasPartition :
    letI := spectralNorm.normedField ℚ_[p] L
    ∀ B : TopologicalSpace.CompactOpens (unitTqQuot p L),
      ∃ s a, unitTqPartition p L B s a := by
  classical
  let := spectralNorm.normedField ℚ_[p] L
  let := spectralNorm.normedAlgebra ℚ_[p] L
  have : IsUltrametricDist L := extLog_isUltrametricDist p
  intro B
  let D := unitTqLogRegion p L B
  let f := unitTqDesc p L
  let q := unitTqMk p L
  have hf := unitTq_descInjective p L
  obtain ⟨ε, hε, hδ⟩ := D.isCompact.exists_thickening_subset_open D.isOpen Subset.rfl
  obtain ⟨r, hr, hre, hpr⟩ := unitTq_small p ε hε
  have hsurj : Function.Surjective q := QuotientGroup.mk_surjective
  let a (b : B) := (hsurj b).choose
  have ha (b : B) : q (a b) = b := (hsurj b).choose_spec
  let U (b : B) := unitTqBall p L (a b) hr
  let C (b : B) := unitTqProject p L (U b)
  have hball (b : B) : f '' (C b : Set (unitTqQuot p L)) = Metric.closedBall (f b) r := by
    change f '' (q '' (unitVolIncl p L ⁻¹' Metric.closedBall (unitVolIncl p L (a b)) r)) = _
    rw [Set.image_image, ← ha b]
    simpa only [f, q, unitTqDesc_mk] using unitTq_imageBall p L hr.le hpr (a b)
  have hsub (b : B) : (C b : Set (unitTqQuot p L)) ⊆ (B : Set (unitTqQuot p L)) := by
    intro x hx
    have hfb : f b ∈ (D : Set L) := mem_image_of_mem f b.2
    have hfx : f x ∈ Metric.closedBall (f b) r := hball b ▸ mem_image_of_mem f hx
    have hyx' : f x ∈ f '' (B : Set (unitTqQuot p L)) := hδ
      (Metric.ball_subset_thickening hfb ε ((Metric.closedBall_subset_ball hre) hfx))
    obtain ⟨y, hy, hyx⟩ := hyx'
    exact hf hyx ▸ hy
  have hcenter (b : B) : (b : unitTqQuot p L) ∈ (C b : Set _) := by
    change (b : unitTqQuot p L) ∈ q '' (U b : Set _)
    exact ⟨a b, Metric.mem_closedBall_self hr.le, ha b⟩
  have hinj (b : B) : Set.InjOn q (U b : Set _) := by
    intro x hx y hy e
    have hxy : dist (unitVolIncl p L x) (unitVolIncl p L y) ≤ r :=
      (IsUltrametricDist.dist_triangle_max _ (unitVolIncl p L (a b)) _).trans
        (max_le hx (by rw [dist_comm]; exact hy))
    have h := unitTq_dist p L hpr y x hxy
    change unitTqMk p L x = unitTqMk p L y at e
    rw [← unitTqDesc_mk p L x, ← unitTqDesc_mk p L y, e, dist_self] at h
    exact (unitTq_inclOpen p L).injective (dist_eq_zero.mp h.symm)
  have hcover : (B : Set (unitTqQuot p L)) ⊆ ⋃ b : B, (C b : Set (unitTqQuot p L)) :=
    fun b hb => mem_iUnion.mpr ⟨⟨b, hb⟩, hcenter ⟨b, hb⟩⟩
  obtain ⟨t, ht⟩ := B.isCompact.elim_finite_subcover
    (fun b : B => (C b : Set (unitTqQuot p L))) (fun b => (C b).isOpen) hcover
  let s := t.image C
  have hs (P : TopologicalSpace.CompactOpens (unitTqQuot p L)) (hP : P ∈ s) :
      ∃ b : B, C b = P := by
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hP
    exact ⟨b, hb⟩
  let lift (P : TopologicalSpace.CompactOpens (unitTqQuot p L)) :=
    if hP : P ∈ s then U (hs P hP).choose else ⊥
  refine ⟨s, lift, ?_, ?_, ?_⟩
  · apply TopologicalSpace.CompactOpens.ext
    rw [TopologicalSpace.CompactOpens.coe_finsetSup]
    simp only [id_eq]
    refine Subset.antisymm (iUnion₂_subset fun P hP => ?_) (fun x hx => ?_)
    · obtain ⟨b, rfl⟩ := hs P hP
      exact hsub b
    · obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp (ht hx)
      exact mem_iUnion₂.mpr ⟨C b, Finset.mem_image_of_mem C hb, hxb⟩
  · intro P hP P' hP' hne
    obtain ⟨b, rfl⟩ := hs P hP
    obtain ⟨b', rfl⟩ := hs P' hP'
    change Disjoint ((C b : Set (unitTqQuot p L))) (C b' : Set _)
    rcases IsUltrametricDist.closedBall_eq_or_disjoint (f b) (f b') r with he | hd
    · exact (hne (TopologicalSpace.CompactOpens.ext
        (hf.image_injective ((hball b).trans (he.trans (hball b').symm))))).elim
    · rw [← hball b, ← hball b'] at hd
      exact Set.disjoint_left.mpr fun x hx hx' =>
        Set.disjoint_left.mp hd (mem_image_of_mem f hx) (mem_image_of_mem f hx')
  · intro P hP
    simp only [lift, dite_eq_left hP]
    exact ⟨hinj (hs P hP).choose, (hs P hP).choose_spec⟩

/-- Regard a compact open of the units as a compact open of the field. -/
noncomputable def unitTqAmbient :
    letI := spectralNorm.normedField ℚ_[p] L
    TopologicalSpace.CompactOpens (integralClosure ℤ_[p] L)ˣ →
      TopologicalSpace.CompactOpens L := by
  let := spectralNorm.normedField ℚ_[p] L
  exact fun A => A.map (unitVolIncl p L) (unitTq_inclOpen p L).continuous
    (unitTq_inclOpen p L).isOpenMap

/-- Additivity forces zero content at the empty set. -/
private theorem unitTq_zero {F : Type*} [NormedAddCommGroup F]
    {R : TopologicalSpace.CompactOpens F} {c} (hc : haarContentLaws R c) :
    c ⊥ = 0 := by
  have h := hc.1 ⊥ ⊥ (by simp)
  rw [sup_idem] at h
  linarith

/-- Binary additivity gives the content of a finite disjoint union. -/
private theorem unitTq_sum {F ι : Type*} [NormedAddCommGroup F]
    {R : TopologicalSpace.CompactOpens F} {c} (hc : haarContentLaws R c)
    (s : Finset ι) (A : ι → TopologicalSpace.CompactOpens F)
    (hd : (s : Set ι).PairwiseDisjoint (fun i => (A i : Set F))) :
    c (s.sup A) = ∑ i ∈ s, c (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using unitTq_zero hc
  | @insert i s hi ih =>
    have hd' : Disjoint (A i : Set F) (↑(s.sup A) : Set F) := by
      rw [TopologicalSpace.CompactOpens.coe_finsetSup]
      exact disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj =>
        hd (by simp) (by simp [hj]) (ne_of_mem_of_not_mem hj hi).symm
    rw [Finset.sup_insert, hc.1 _ _ hd', Finset.sum_insert hi,
      ih (hd.subset (by simp))]

/-- The logarithm comparison holds on a compact open lift of one piece, including the
empty lift. It uses the one-field logarithm compatibility on nonempty lifts. -/
private theorem unitTq_pieceContent :
    letI := spectralNorm.normedField ℚ_[p] L
    ∀ {c} (_ : haarContentLaws (haarContentIntegers p L) c)
      (A : TopologicalSpace.CompactOpens (integralClosure ℤ_[p] L)ˣ),
      Set.InjOn (unitTqMk p L) (A : Set (integralClosure ℤ_[p] L)ˣ) →
      c (unitTqAmbient p L A) = c (unitTqLogRegion p L (unitTqProject p L A)) := by
  let := spectralNorm.normedField ℚ_[p] L
  intro c hc A hA
  let U := unitTqAmbient p L A
  let V := unitTqLogRegion p L (unitTqProject p L A)
  have he : (V : Set L) = extLogUnit '' (U : Set L) := by
    change unitTqDesc p L '' (unitTqMk p L '' (A : Set _)) =
      extLogUnit '' (unitVolIncl p L '' (A : Set _))
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun u _ => unitTqDesc_mk p L u
  by_cases hU : (U : Set L).Nonempty
  · have hnorm : (U : Set L) ⊆ {x : L | ‖x‖ = 1} := by
      rintro _ ⟨u, -, rfl⟩
      exact unitTq_norm p L u
    have hinj : Set.InjOn extLogUnit (U : Set L) := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
      exact congrArg (unitVolIncl p L) (hA hu hv
        (unitTq_descInjective p L ((unitTqDesc_mk p L u).trans
          (h.trans (unitTqDesc_mk p L v).symm))))
    obtain ⟨W, hW, hw⟩ := logContent_eq p L U hU hnorm hinj
    exact (hw c hc).1.trans (congrArg c (TopologicalSpace.CompactOpens.ext (hW.trans he.symm)))
  · have h0 := Set.not_nonempty_iff_eq_empty.mp hU
    have hU0 : U = ⊥ := TopologicalSpace.CompactOpens.ext h0
    have hV0 : V = ⊥ := TopologicalSpace.CompactOpens.ext (by simp [he, h0])
    change c U = c V
    rw [hU0, hV0]

/-- The sum over any disjoint family of compact open lifts is the content of the
descended logarithm image. -/
private theorem unitTq_sum_eq_log :
    letI := spectralNorm.normedField ℚ_[p] L
    ∀ {c} (_ : haarContentLaws (haarContentIntegers p L) c)
      {B s a}, unitTqPartition p L B s a →
      (∑ C ∈ s, c (unitTqAmbient p L (a C))) = c (unitTqLogRegion p L B) := by
  let := spectralNorm.normedField ℚ_[p] L
  intro c hc B s a h
  let f := unitTqDesc p L
  let D := unitTqLogRegion p L
  have hs : s.sup D = D B := by
    apply TopologicalSpace.CompactOpens.ext
    rw [← h.1, TopologicalSpace.CompactOpens.coe_finsetSup]
    change (⋃ C ∈ s, f '' (C : Set (unitTqQuot p L))) =
      f '' (↑(s.sup id) : Set (unitTqQuot p L))
    rw [TopologicalSpace.CompactOpens.coe_finsetSup]
    simp only [id_eq, Set.image_iUnion]
  have hd : (s : Set (TopologicalSpace.CompactOpens (unitTqQuot p L))).PairwiseDisjoint
      (fun C => (D C : Set L)) := by
    intro C hC E hE hne
    exact Set.disjoint_image_of_injective (unitTq_descInjective p L) (h.2.1 hC hE hne)
  calc
    _ = ∑ C ∈ s, c (D C) := Finset.sum_congr rfl fun C hC => by
      rw [unitTq_pieceContent p L hc _ (h.2.2 C hC).1, (h.2.2 C hC).2]
    _ = c (D B) := (unitTq_sum hc s D hd).symm.trans (congrArg c hs)

/-- The quotient content, defined by summing the content of one chosen finite
disjoint family of compact open lifts. -/
noncomputable def unitTqContent :
    letI := spectralNorm.normedField ℚ_[p] L
    (TopologicalSpace.CompactOpens L → ℝ) →
      TopologicalSpace.CompactOpens (unitTqQuot p L) → ℝ := by
  let := spectralNorm.normedField ℚ_[p] L
  intro c B
  let h := unitTq_hasPartition p L B
  exact ∑ C ∈ h.choose, c (unitTqAmbient p L (h.choose_spec.choose C))

/-- Quotient content agrees with content on the descended logarithm image. -/
theorem unitTqContent_eq_log :
    letI := spectralNorm.normedField ℚ_[p] L
    ∀ {c} (_ : haarContentLaws (haarContentIntegers p L) c) B,
      unitTqContent p L c B = c (unitTqLogRegion p L B) := by
  let := spectralNorm.normedField ℚ_[p] L
  intro c hc B
  exact unitTq_sum_eq_log p L hc (unitTq_hasPartition p L B).choose_spec.choose_spec

/-- The quotient sum is independent of both the partition and every choice of lift. -/
theorem unitTqContent_eq_sum :
    letI := spectralNorm.normedField ℚ_[p] L
    ∀ {c} (_ : haarContentLaws (haarContentIntegers p L) c)
      {B s a}, unitTqPartition p L B s a →
      unitTqContent p L c B = ∑ C ∈ s, c (unitTqAmbient p L (a C)) := by
  let := spectralNorm.normedField ℚ_[p] L
  intro c hc B s a h
  exact (unitTqContent_eq_log p L hc B).trans (unitTq_sum_eq_log p L hc h).symm

/-- The quotient content is additive on disjoint compact opens. -/
theorem unitTqContent_add :
    letI := spectralNorm.normedField ℚ_[p] L
    ∀ {c} (_ : haarContentLaws (haarContentIntegers p L) c)
      (B D : TopologicalSpace.CompactOpens (unitTqQuot p L)),
      Disjoint (B : Set (unitTqQuot p L)) (D : Set (unitTqQuot p L)) →
      unitTqContent p L c (B ⊔ D) = unitTqContent p L c B + unitTqContent p L c D := by
  let := spectralNorm.normedField ℚ_[p] L
  intro c hc B D h
  have he : unitTqLogRegion p L (B ⊔ D) = unitTqLogRegion p L B ⊔ unitTqLogRegion p L D :=
    TopologicalSpace.CompactOpens.ext (Set.image_union _ _ _)
  simp only [unitTqContent_eq_log p L hc, he]
  exact hc.1 _ _ (Set.disjoint_image_of_injective (unitTq_descInjective p L) h)

/-- The integer units are compact in their spectral topology. -/
private theorem unitTq_compactUnits :
    letI := spectralNorm.normedField ℚ_[p] L
    CompactSpace (integralClosure ℤ_[p] L)ˣ := by
  let := spectralNorm.normedField ℚ_[p] L
  let := spectralNorm.normedAlgebra ℚ_[p] L
  have : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  have he : unitVolIncl p L ⁻¹' Metric.closedBall (0 : L) 1 = Set.univ := by
    ext u
    simp [Metric.mem_closedBall, unitTq_norm p L]
  exact ⟨he ▸ (unitTq_inclClosed p L).isCompact_preimage (isCompact_closedBall _ _)⟩

/-- The inverse image of a compact open of the quotient is compact open in the units. -/
noncomputable def unitTqPull :
    letI := spectralNorm.normedField ℚ_[p] L
    TopologicalSpace.CompactOpens (unitTqQuot p L) →
      TopologicalSpace.CompactOpens (integralClosure ℤ_[p] L)ˣ := by
  let := spectralNorm.normedField ℚ_[p] L
  have := unitTq_compactUnits p L
  have : T2Space (unitTqQuot p L) := (unitTqHomeomorph p L).isEmbedding.t2Space
  intro B
  exact ⟨⟨unitTqMk p L ⁻¹' (B : Set (unitTqQuot p L)),
    (B.isCompact.isClosed.preimage QuotientGroup.continuous_mk).isCompact⟩,
    B.isOpen.preimage QuotientGroup.continuous_mk⟩

/-- The torsion subgroup is finite, as in the unit logarithm kernel theorem. -/
private theorem unitTq_finiteTorsion :
    Finite (CommGroup.torsion (integralClosure ℤ_[p] L)ˣ) := by
  let := spectralNorm.normedField ℚ_[p] L
  let := spectralNorm.normedAlgebra ℚ_[p] L
  let _ : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  exact (unitVol_measure_logUnit_mul_card p L Measure.addHaar).2.1

/-- The saturated inverse image of a single injective piece consists of disjoint
torsion translates, each of the same content as the original lift. -/
private theorem unitTq_count_piece :
    letI := spectralNorm.normedField ℚ_[p] L
    ∀ {c} (_ : haarContentLaws (haarContentIntegers p L) c)
      (A : TopologicalSpace.CompactOpens (integralClosure ℤ_[p] L)ˣ),
      Set.InjOn (unitTqMk p L) (A : Set (integralClosure ℤ_[p] L)ˣ) →
      c (unitTqAmbient p L (unitTqPull p L (unitTqProject p L A))) =
        (Nat.card (CommGroup.torsion (integralClosure ℤ_[p] L)ˣ) : ℝ) *
          c (unitTqAmbient p L A) := by
  classical
  let := spectralNorm.normedField ℚ_[p] L
  intro c hc A hA
  let G := (integralClosure ℤ_[p] L)ˣ
  let T := CommGroup.torsion G
  let q := unitTqMk p L
  have : Finite T := unitTq_finiteTorsion p L
  let : Fintype T := Fintype.ofFinite T
  let U (t : T) := A.map (Homeomorph.mulLeft (t : G))
    (Homeomorph.mulLeft (t : G)).continuous (Homeomorph.mulLeft (t : G)).isOpenMap
  let V (t : T) := unitTqAmbient p L (U t)
  have hq (t : T) (x : G) : q ((t : G) * x) = q x := by
    change (((t : G) * x : G) : unitTqQuot p L) = _
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (t : G)).mpr t.2, one_mul]
  have hproject (t : T) : unitTqProject p L (U t) = unitTqProject p L A := by
    apply TopologicalSpace.CompactOpens.ext
    change q '' ((fun x : G => (t : G) * x) '' (A : Set G)) = q '' (A : Set G)
    rw [Set.image_image]
    exact Set.image_congr fun x _ => hq t x
  have hU (t : T) : Set.InjOn q (U t : Set G) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    change q ((t : G) * x) = q ((t : G) * y) at e
    rw [hq, hq] at e
    rw [hA hx hy e]
  have hV (t : T) : c (V t) = c (unitTqAmbient p L A) := by
    change c (unitTqAmbient p L (U t)) = _
    rw [unitTq_pieceContent p L hc (U t) (hU t), hproject,
      ← unitTq_pieceContent p L hc A hA]
  have hdisj : ((Finset.univ : Finset T) : Set T).PairwiseDisjoint (fun t => (V t : Set L)) := by
    intro s _ t _ hne
    apply Set.disjoint_image_of_injective (unitTq_inclOpen p L).injective
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, hxs⟩ ⟨y, hy, hyt⟩
    have e : (s : G) * x = (t : G) * y := hxs.trans hyt.symm
    have he := congrArg q e
    rw [hq, hq] at he
    rw [hA hx hy he] at e
    exact hne (Subtype.ext (mul_right_cancel e))
  have hcover : unitTqAmbient p L (unitTqPull p L (unitTqProject p L A)) = Finset.univ.sup V := by
    apply TopologicalSpace.CompactOpens.ext
    rw [TopologicalSpace.CompactOpens.coe_finsetSup]
    change unitVolIncl p L '' (q ⁻¹' (q '' (A : Set G))) =
      ⋃ t ∈ (Finset.univ : Finset T),
        unitVolIncl p L '' ((fun x : G => (t : G) * x) '' (A : Set G))
    ext z
    simp only [Finset.mem_univ, iUnion_true, Set.mem_iUnion]
    constructor
    · rintro ⟨x, ⟨y, hy, e⟩, rfl⟩
      have ht : x / y ∈ T := QuotientGroup.eq_iff_div_mem.mp e.symm
      refine ⟨⟨x / y, ht⟩, x, ⟨y, hy, ?_⟩, rfl⟩
      change x / y * y = x
      exact div_mul_cancel _ _
    · rintro ⟨t, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨(t : G) * y, ⟨y, hy, (hq t y).symm⟩, rfl⟩
  rw [hcover, unitTq_sum hc _ V hdisj]
  simp only [hV, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card]

/-- On every compact open of the quotient the inverse-image content is the quotient
content times the order of the torsion subgroup. -/
theorem unitTqContent_preimage :
    letI := spectralNorm.normedField ℚ_[p] L
    ∀ {c} (_ : haarContentLaws (haarContentIntegers p L) c) B,
      c (unitTqAmbient p L (unitTqPull p L B)) =
        (Nat.card (CommGroup.torsion (integralClosure ℤ_[p] L)ˣ) : ℝ) *
          unitTqContent p L c B := by
  let := spectralNorm.normedField ℚ_[p] L
  intro c hc B
  obtain ⟨s, a, h⟩ := unitTq_hasPartition p L B
  let E C := unitTqAmbient p L (unitTqPull p L C)
  have hcover : s.sup E = E B := by
    apply TopologicalSpace.CompactOpens.ext
    rw [← h.1, TopologicalSpace.CompactOpens.coe_finsetSup]
    change (⋃ C ∈ s, unitVolIncl p L '' (unitTqMk p L ⁻¹' (C : Set (unitTqQuot p L)))) =
      unitVolIncl p L '' (unitTqMk p L ⁻¹' (↑(s.sup id) : Set (unitTqQuot p L)))
    simp only [TopologicalSpace.CompactOpens.coe_finsetSup, id_eq,
      Set.preimage_iUnion, Set.image_iUnion]
  have hd : (s : Set (TopologicalSpace.CompactOpens (unitTqQuot p L))).PairwiseDisjoint
      (fun C => (E C : Set L)) := by
    intro C hC D hD hne
    apply Set.disjoint_image_of_injective (unitTq_inclOpen p L).injective
    exact (h.2.1 hC hD hne).preimage (unitTqMk p L)
  change c (E B) = _
  rw [← hcover, unitTq_sum hc _ E hd, unitTqContent_eq_sum p L hc h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C hC
  calc
    c (E C) = c (E (unitTqProject p L (a C))) := by rw [(h.2.2 C hC).2]
    _ = _ := unitTq_count_piece p L hc (a C) (h.2.2 C hC).1

/-- The full torsion quotient, bundled as a compact open. -/
noncomputable def unitTqFull :
    letI := spectralNorm.normedField ℚ_[p] L
    TopologicalSpace.CompactOpens (unitTqQuot p L) := by
  let := spectralNorm.normedField ℚ_[p] L
  have := unitTq_compactUnits p L
  exact ⊤

/-- On nonempty compact opens, quotient log-volume is the degree-divided additive
Haar log-volume of the descended logarithm image. -/
theorem unitTq_log_eq_padicMuLog :
    letI := spectralNorm.normedField ℚ_[p] L
    letI := spectralNorm.normedAlgebra ℚ_[p] L
    letI : MeasurableSpace L := borel L
    ∀ (μ : Measure L) [μ.IsAddHaarMeasure] {c}
      (_ : haarContentLaws (haarContentIntegers p L) c)
      (B : TopologicalSpace.CompactOpens (unitTqQuot p L)),
      (B : Set (unitTqQuot p L)).Nonempty →
      Real.log (unitTqContent p L c B) / (Module.finrank ℚ_[p] L : ℝ) =
        IUT.Prerequisites.PadicVolume.padicMuLog p μ (integralClosure ℤ_[p] L : Set L)
          (unitTqLogRegion p L B : Set L) := by
  let := spectralNorm.normedField ℚ_[p] L
  let := spectralNorm.normedAlgebra ℚ_[p] L
  let _ : MeasurableSpace L := borel L
  intro μ _ c hc B hB
  rw [unitTqContent_eq_log p L hc B]
  exact (haarContent_log_eq_padicMuLog p L μ c hc _ (hB.image (unitTqDesc p L))).2.2

/-- The normalized log-volume of the full quotient is the normalized log-volume
of the units minus the logarithm of the torsion order divided by the field degree. -/
theorem unitTqFull_log :
    letI := spectralNorm.normedField ℚ_[p] L
    ∀ {c} (_ : haarContentLaws (haarContentIntegers p L) c),
      Real.log (unitTqContent p L c (unitTqFull p L)) / (Module.finrank ℚ_[p] L : ℝ) =
        Real.log (c (unitTqAmbient p L (unitTqPull p L (unitTqFull p L)))) /
          (Module.finrank ℚ_[p] L : ℝ) -
        Real.log (Nat.card (CommGroup.torsion (integralClosure ℤ_[p] L)ˣ)) /
          (Module.finrank ℚ_[p] L : ℝ) := by
  let := spectralNorm.normedField ℚ_[p] L
  let := spectralNorm.normedAlgebra ℚ_[p] L
  let _ : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  have := unitTq_finiteTorsion p L
  intro c hc
  let B := unitTqFull p L
  have hne : (unitTqLogRegion p L B : Set L).Nonempty :=
    ⟨unitTqDesc p L 1, Set.mem_image_of_mem _ (Set.mem_univ _)⟩
  have hpos := (haarContent_log_eq_padicMuLog p L Measure.addHaar c hc _ hne).1
  have hN : (Nat.card (CommGroup.torsion (integralClosure ℤ_[p] L)ˣ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := CommGroup.torsion (integralClosure ℤ_[p] L)ˣ)).ne'
  rw [unitTqContent_preimage p L hc, Real.log_mul hN
    ((unitTqContent_eq_log p L hc B).symm ▸ hpos).ne', add_div, add_sub_cancel_left]

end IUT.PaperIV.LocalFields
