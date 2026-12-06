import IUT.PaperIV.LocalFields.CompactOpenContent
import IUT.PaperIV.LocalFields.UnitVolume

/-!
# Logarithm compatibility on one field

Sources: Mochizuki, *Topics in Absolute Anabelian Geometry III*, Proposition 5.7 (i)(a)
and (i)(c) and its proof, pages 137 to 139, and *Inter-universal Teichmüller Theory IV*,
Proposition 1.4 (i) and the proof of (ii), pages 13 and 14. These pages were read and the
formulas checked against rendered images.

We use the finite extension itself with its spectral norm and the actual image of the
units of its ring of integers. The logarithm on those units is `extLogUnit`.
The hypothesis of bijectivity onto the image is written as injectivity on the subset.
Although Proposition 5.7 (i)(c) says open subset, the log-volume in (i)(a) is defined
on compact opens. We take content on all compact opens, with zero at the empty set,
and take its real logarithm on nonempty compact opens.

For every such injectivity region, the image is compact open and has the same content
and real log-volume. The degree-divided version is in the normalization of IUT IV.
The finite partition is refined to one common radius small enough for the logarithm
to send each ball onto a translate of the same ball at zero.

## Not proved

`UnitTorsionQuotientContent.lean` treats compact opens of the torsion quotient for one
field under the same content laws. Unrestricted open sets and reconstruction from the
local absolute Galois group remain open. There is no comparison on tensor packets.
-/

open MeasureTheory Measure Set Finset IUT.Prerequisites.PadicVolume
open scoped Pointwise

namespace IUT.PaperIV.LocalFields

/-- Equal values on corresponding pieces give equal values on their disjoint unions. -/
private theorem logContent_sup_eq {F ι : Type*} [NormedAddCommGroup F]
    {R : TopologicalSpace.CompactOpens F} {c}
    (hc : haarContentLaws R c) (s : Finset ι) (b d : ι → TopologicalSpace.CompactOpens F)
    (hb : Pairwise (Function.onFun Disjoint (fun i => (b i : Set F))))
    (hd : Pairwise (Function.onFun Disjoint (fun i => (d i : Set F))))
    (he : ∀ i, c (b i) = c (d i)) :
    c (s.sup b) = c (s.sup d) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    have hsep (f : ι → TopologicalSpace.CompactOpens F)
        (hf : Pairwise (Function.onFun Disjoint (fun j => (f j : Set F)))) :
        Disjoint (f i : Set F) (↑(s.sup f) : Set F) := by
      rw [TopologicalSpace.CompactOpens.coe_finsetSup]
      exact disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj =>
        hf (ne_of_mem_of_not_mem hj hi).symm
    rw [Finset.sup_insert, Finset.sup_insert, hc.1 _ _ (hsep b hb), hc.1 _ _ (hsep d hd), he i, ih]

/-- A closed ball of positive radius in a proper ultrametric space is compact open. -/
private def logContent_ball {F : Type*} [NormedAddCommGroup F] [ProperSpace F]
    [IsUltrametricDist F] (x : F) {r : ℝ} (hr : 0 < r) : TopologicalSpace.CompactOpens F :=
  ⟨⟨Metric.closedBall x r, isCompact_closedBall _ _⟩,
    IsUltrametricDist.isOpen_closedBall _ hr.ne'⟩

/-- Additive translation carries the ball at zero to the ball at its new center. -/
private theorem logContent_translate_ball {F : Type*} [NormedAddCommGroup F] {x : F} {r : ℝ} :
    (x + ·) '' {z : F | ‖z‖ ≤ r} = Metric.closedBall x r := by
  have h := Metric.vadd_closedBall x (0 : F) r
  change (x + ·) '' Metric.closedBall (0 : F) r = Metric.closedBall (x + 0) r at h
  simpa only [Metric.closedBall, dist_zero_right, add_zero] using h

section Field

variable (p : ℕ) [hp : Fact p.Prime] (L : Type*) [Field L] [Algebra ℚ_[p] L]
  [FiniteDimensional ℚ_[p] L] [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]

/-- The image of a sufficiently small ball at a unit is the ball at its logarithm
with the same radius. -/
private theorem logContent_image_ball :
    letI := spectralNorm.normedField ℚ_[p] L
    ∀ {x : L} {r : ℝ}, ‖x‖ = 1 → 0 ≤ r → (p : ℝ) * r ^ (p - 1) < 1 →
      extLogUnit '' Metric.closedBall x r = Metric.closedBall (extLogUnit x) r := by
  let := spectralNorm.normedField ℚ_[p] L
  let := spectralNorm.normedAlgebra ℚ_[p] L
  have : IsUltrametricDist L := extLog_isUltrametricDist p
  have : CompleteSpace L := FiniteDimensional.completeSpace ℚ_[p] L
  intro x r hx hr hpr
  have hx0 : x ≠ 0 := by
    intro h
    simp [h] at hx
  have hr1 := extLog_lt_one_of_mul_pow_lt_one hp.out.one_lt.le hpr
  have hmul (a b : L) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
      extLogUnit (a * b) = extLogUnit a + extLogUnit b := by
    have hu (y : L) (hy : ‖y‖ = 1) :
        y ∈ Set.range (unitVolIncl p L) :=
      (padicBridge_range_units_eq_unitSphere p L).symm ▸ hy
    obtain ⟨u, rfl⟩ := hu a ha
    obtain ⟨v, rfl⟩ := hu b hb
    let f := unitVolLogHom p (unitVolIncl p L) (fun u =>
      (padicBridge_isUnit_iff p L _).mp u.isUnit)
    have e := congrArg Multiplicative.toAdd (f.map_mul u v)
    change extLogUnit (unitVolIncl p L (u * v)) =
      extLogUnit (unitVolIncl p L u) + extLogUnit (unitVolIncl p L v) at e
    rwa [map_mul] at e
  have hshift (z : L) : x * (1 + z) - x = x * z := by ring
  have hparam : (fun z : L => x * (1 + z)) '' {z : L | ‖z‖ ≤ r} = Metric.closedBall x r := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [Metric.mem_closedBall, dist_eq_norm, hshift, norm_mul, hx] using hz
    · intro hy
      refine ⟨(y - x) / x, ?_, ?_⟩
      · simpa [Metric.mem_closedBall, dist_eq_norm, norm_div, hx] using hy
      · calc
          x * (1 + (y - x) / x) = x + ((y - x) / x) * x := by ring
          _ = y := by rw [div_mul_cancel₀ _ hx0, add_comm, sub_add_cancel]
  rw [← hparam, ← logContent_translate_ball, Set.image_image]
  have hlog (z : L) (hz : z ∈ {z : L | ‖z‖ ≤ r}) :
      extLogUnit (x * (1 + z)) = extLogUnit x + extLogOnePlus z := by
    have hz1 : ‖z‖ < 1 := (show ‖z‖ ≤ r from hz).trans_lt hr1
    rw [hmul _ _ hx (extLog_norm_one_add hz1), extLogUnit_one_add p hz1]
  rw [Set.image_congr hlog, ← Set.image_image, extLogOnePlus_image_closedBall p hr hpr]

/-- On every nonempty compact open subset of the integer units on which the logarithm is
injective, the image is compact open, and content and its real logarithm are unchanged.
The three supplied content laws are those of [AbsTopIII], Proposition 5.7 (i)(a). -/
theorem logContent_eq :
    letI := spectralNorm.normedField ℚ_[p] L
    ∀ A : TopologicalSpace.CompactOpens L, (A : Set L).Nonempty →
      (A : Set L) ⊆ {x : L | ‖x‖ = 1} → Set.InjOn extLogUnit (A : Set L) →
      ∃ B : TopologicalSpace.CompactOpens L, (B : Set L) = extLogUnit '' (A : Set L) ∧
        ∀ (c : TopologicalSpace.CompactOpens L → ℝ),
          haarContentLaws (haarContentIntegers p L) c →
          c A = c B ∧ Real.log (c A) = Real.log (c B) := by
  classical
  let := spectralNorm.normedField ℚ_[p] L
  let := spectralNorm.normedAlgebra ℚ_[p] L
  have : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  have : IsUltrametricDist L := extLog_isUltrametricDist p
  intro A _ hA hinj
  have := padicBridge_isLocalRing p L
  have := padicBridge_maximalIdeal_liesOver p L
  obtain ⟨π, hπ, -, -, hπ0, hπ1, -, -, -⟩ :=
    padicBridge_uniformizer p L (IsLocalRing.maximalIdeal (integralClosure ℤ_[p] L))
  obtain ⟨m, t, ht, -, hcoarse⟩ := haarContent_coset_partition p L π hπ A
  have hprincipal :
      ((π : L) ^ m) • (integralClosure ℤ_[p] L : Set L) =
        {z : L | ‖z‖ ≤ ‖(π : L)‖ ^ m} := by
    rw [← volBridge_range_mul_eq_smul p L, ← norm_pow,
      padicBridge_closedBall_eq_range_mul p L (pow_ne_zero m (norm_pos_iff.mp hπ0))]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (lt_min (pow_pos hπ0 m) (one_div_pos.mpr hp0)) hπ1
  let r := ‖(π : L)‖ ^ n
  have hr : 0 < r := pow_pos hπ0 n
  have hrm : r ≤ ‖(π : L)‖ ^ m := (lt_min_iff.mp hn).1.le
  have hrp : r < 1 / (p : ℝ) := (lt_min_iff.mp hn).2
  have hr1 : r < 1 := hrp.trans ((div_lt_one hp0).mpr hp1)
  have hpr : (p : ℝ) * r ^ (p - 1) < 1 := calc
    _ ≤ (p : ℝ) * r := mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hr.le hr1.le (by have := hp.out.two_le; omega)) hp0.le
    _ < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hp0).mp hrp
  let ball (x : L) := logContent_ball x hr
  have hsub (x : A) : (ball x : Set L) ⊆ (A : Set L) := by
    rcases x with ⟨x, hx⟩
    change Metric.closedBall x r ⊆ (A : Set L)
    change x ∈ (A : Set L) at hx
    rw [ht, TopologicalSpace.CompactOpens.coe_finsetSup] at hx ⊢
    simp only [id_eq] at hx ⊢
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hx
    obtain ⟨y, hy⟩ := hcoarse C hC
    have hCball : (C : Set L) = Metric.closedBall y (‖(π : L)‖ ^ m) := by
      rw [hy, hprincipal]
      exact logContent_translate_ball
    rw [hCball] at hxC
    intro z hz
    apply mem_iUnion₂.mpr
    refine ⟨C, hC, ?_⟩
    rw [hCball, IsUltrametricDist.closedBall_eq_of_mem hxC]
    exact Metric.closedBall_subset_closedBall hrm hz
  obtain ⟨u, hu⟩ := A.isCompact.elim_finite_subcover
    (fun x : A => (ball x : Set L)) (fun x => (ball x).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_closedBall_self hr.le⟩)
  let s := u.image (fun x : A => ball x)
  have hcent (i : s) : ∃ x : A, ball x = i.1 := by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp i.2
    exact ⟨x, hx⟩
  choose center hcenter using hcent
  let b (i : s) : TopologicalSpace.CompactOpens L := i.1
  let d (i : s) := ball (extLogUnit (center i))
  have hcontain (i : s) : (b i : Set L) ⊆ A := by
    rw [show b i = ball (center i) from (hcenter i).symm]
    exact hsub (center i)
  have himage (i : s) : extLogUnit '' (b i : Set L) = (d i : Set L) := by
    rw [show b i = ball (center i) from (hcenter i).symm]
    exact logContent_image_ball p L (hA (center i).2) hr.le hpr
  have hdisj : Pairwise (Function.onFun Disjoint (fun i : s => (b i : Set L))) := by
    intro i j hij
    change Disjoint (b i : Set L) (b j : Set L)
    rw [show b i = ball (center i) from (hcenter i).symm,
      show b j = ball (center j) from (hcenter j).symm]
    rcases IsUltrametricDist.closedBall_eq_or_disjoint (center i : L) (center j : L) r with h | h
    · exact (hij (Subtype.ext ((hcenter i).symm.trans
        ((TopologicalSpace.CompactOpens.ext h).trans (hcenter j))))).elim
    · exact h
  have hdisj' : Pairwise (Function.onFun Disjoint (fun i : s => (d i : Set L))) := by
    intro i j hij
    change Disjoint (d i : Set L) (d j : Set L)
    rw [← himage i, ← himage j, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have e := hinj (hcontain j hy) (hcontain i hx) hyx
    exact (Set.disjoint_left.mp (hdisj hij)) hx (e ▸ hy)
  have hAs : A = Finset.univ.sup b := by
    apply TopologicalSpace.CompactOpens.ext
    rw [TopologicalSpace.CompactOpens.coe_finsetSup]
    refine Subset.antisymm ?_ (iUnion₂_subset fun i _ => hcontain i)
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hu hx)
    exact mem_iUnion₂.mpr ⟨⟨ball y, Finset.mem_image_of_mem _ hy⟩, Finset.mem_univ _, hxy⟩
  let B := Finset.univ.sup d
  have hB : (B : Set L) = extLogUnit '' (A : Set L) := by
    rw [hAs]
    change (↑(Finset.univ.sup d) : Set L) = extLogUnit '' (↑(Finset.univ.sup b) : Set L)
    simp only [TopologicalSpace.CompactOpens.coe_finsetSup, Set.image_iUnion, himage]
  refine ⟨B, hB, fun c hc => ?_⟩
  have htranslate (x : L) : haarContentTranslate x (ball 0) = ball x := by
    apply TopologicalSpace.CompactOpens.ext
    change (x + ·) '' Metric.closedBall (0 : L) r = Metric.closedBall x r
    simpa only [Metric.closedBall, dist_zero_right] using logContent_translate_ball (x := x)
  have he : c A = c B := by
    rw [hAs, show B = Finset.univ.sup d from rfl]
    apply logContent_sup_eq hc _ b d hdisj hdisj'
    intro i
    rw [show b i = ball (center i) from (hcenter i).symm, ← htranslate (center i),
      hc.2.1, show d i = ball (extLogUnit (center i)) from rfl,
      ← htranslate (extLogUnit (center i)), hc.2.1]
  exact ⟨he, congrArg Real.log he⟩

/-- Degree-divided logarithm compatibility, in the one-field normalization of IUT IV,
Proposition 1.4 (i). No preservation property of the additive Haar measure is assumed. -/
theorem logContent_padicMuLog :
    letI := spectralNorm.normedField ℚ_[p] L
    letI := spectralNorm.normedAlgebra ℚ_[p] L
    letI : MeasurableSpace L := borel L
    ∀ (μ : Measure L) [μ.IsAddHaarMeasure] (A : TopologicalSpace.CompactOpens L),
      (A : Set L).Nonempty → (A : Set L) ⊆ {x : L | ‖x‖ = 1} →
      Set.InjOn extLogUnit (A : Set L) →
      padicMuLog p μ (integralClosure ℤ_[p] L : Set L) A =
        padicMuLog p μ (integralClosure ℤ_[p] L : Set L) (extLogUnit '' (A : Set L)) := by
  let := spectralNorm.normedField ℚ_[p] L
  let := spectralNorm.normedAlgebra ℚ_[p] L
  let _ : MeasurableSpace L := borel L
  intro μ _ A hne hA hinj
  obtain ⟨B, hB, he⟩ := logContent_eq p L A hne hA hinj
  let c (D : TopologicalSpace.CompactOpens L) :=
    (μ (D : Set L)).toReal / (μ (integralClosure ℤ_[p] L : Set L)).toReal
  have hc : haarContentLaws (haarContentIntegers p L) c := haarContent_haar_laws p L μ
  have hneB : (B : Set L).Nonempty := hB ▸ hne.image _
  obtain ⟨-, -, eA⟩ := haarContent_log_eq_padicMuLog p L μ c hc A hne
  obtain ⟨-, -, eB⟩ := haarContent_log_eq_padicMuLog p L μ c hc B hneB
  rw [← hB, ← eA, ← eB, (he c hc).2]

end Field

section Five

variable (h5 : Fact (Nat.Prime 5)) (L : Type*) [Field L] [Algebra (@Padic 5 h5) L]
  [FiniteDimensional (@Padic 5 h5) L] [Algebra (@PadicInt 5 h5) L]
  [IsScalarTower (@PadicInt 5 h5) (@Padic 5 h5) L]

/-- The radius of `25 O_L` lies strictly inside the logarithm's isometric disc at 5. -/
private theorem logContent_five_extension :
    letI := h5
    letI := spectralNorm.normedField ℚ_[5] L
    letI := spectralNorm.normedAlgebra ℚ_[5] L
    letI : MeasurableSpace L := borel L
    ∀ (μ : Measure L) [μ.IsAddHaarMeasure],
      let R := (integralClosure ℤ_[5] L : Set L)
      let D := (25 : L) • R
      let U := (1 : L) +ᵥ D
      extLogUnit '' U = D ∧
        padicMuLog 5 μ R U = -2 * Real.log 5 ∧
        padicMuLog 5 μ R D = -2 * Real.log 5 := by
  let := h5
  let := spectralNorm.normedField ℚ_[5] L
  let := spectralNorm.normedAlgebra ℚ_[5] L
  let _ : MeasurableSpace L := borel L
  have : ProperSpace L := FiniteDimensional.proper ℚ_[5] L
  have : CompleteSpace L := FiniteDimensional.completeSpace ℚ_[5] L
  have : IsUltrametricDist L := extLog_isUltrametricDist 5
  intro μ _ R D U
  have hr : (0 : ℝ) < 1 / 25 := by norm_num
  have hpr : (5 : ℝ) * (1 / 25) ^ (5 - 1 : ℕ) < 1 := by norm_num
  have h25 : ‖(25 : L)‖ = 1 / (25 : ℝ) := by
    change ‖((25 : ℕ) : L)‖ = _
    rw [extLog_norm_natCast 5, show ((25 : ℕ) : ℚ_[5]) = ((5 : ℕ) : ℚ_[5]) ^ 2 by norm_num,
      norm_pow, Padic.norm_p]
    norm_num
  have h250 : (25 : L) ≠ 0 := norm_pos_iff.mp (h25.symm ▸ hr)
  have hD : D = {z : L | ‖z‖ ≤ 1 / 25} := by
    change (25 : L) • (integralClosure ℤ_[5] L : Set L) = _
    rw [← volBridge_range_mul_eq_smul 5 L, ← padicBridge_closedBall_eq_range_mul 5 L h250,
      h25]
  let A : TopologicalSpace.CompactOpens L := logContent_ball (1 : L) hr
  have hU : U = (A : Set L) := by
    change (1 : L) +ᵥ D = Metric.closedBall 1 (1 / 25)
    rw [hD]
    exact logContent_translate_ball
  have hne : (A : Set L).Nonempty := ⟨1, Metric.mem_closedBall_self hr.le⟩
  have hsmall {z : L} (hz : z ∈ D) : ‖z‖ < 1 := by
    rw [hD] at hz
    exact (show ‖z‖ ≤ 1 / 25 from hz).trans_lt (by norm_num)
  have hA : (A : Set L) ⊆ {x : L | ‖x‖ = 1} := by
    rw [← hU]
    change (1 + ·) '' D ⊆ _
    rintro _ ⟨z, hz, rfl⟩
    exact extLog_norm_one_add (hsmall hz)
  have hinj : Set.InjOn extLogUnit (A : Set L) := by
    rw [← hU]
    change Set.InjOn extLogUnit ((1 + ·) '' D)
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
    have hdisc {x : L} (hx : x ∈ D) :
        (5 : ℝ) * ‖x‖ ^ (5 - 1 : ℕ) < 1 := by
      rw [hD] at hx
      exact lt_of_le_of_lt (by gcongr; exact hx) hpr
    rw [extLogUnit_one_add 5 (hsmall hz), extLogUnit_one_add 5 (hsmall hw)] at he
    rw [extLogOnePlus_injOn 5 (hdisc hz) (hdisc hw) he]
  have himage : extLogUnit '' U = D := by
    rw [hU, hD]
    change extLogUnit '' Metric.closedBall (1 : L) (1 / 25) = _
    rw [logContent_image_ball 5 L norm_one hr.le hpr, unitVol_extLogUnit_one 5]
    simp [Metric.closedBall]
  have he := logContent_padicMuLog 5 L μ A hne hA hinj
  rw [← hU, himage] at he
  obtain ⟨hR0, hRtop, hR, -⟩ := volBridge_muLog_integralClosure 5 L μ
  have hDvol : padicMuLog 5 μ R D = -2 * Real.log 5 := by
    change padicMuLog 5 μ _ ((25 : L) • R) = _
    rw [volBridge_muLog_smul 5 L h250 R μ hR0 hRtop, hR, zero_add, h25, one_div,
      Real.log_inv, show (25 : ℝ) = 5 ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  exact ⟨himage, he.trans hDvol, hDvol⟩

end Five

/-- In `ℚ_[5]`, the logarithm maps `1 + 25 ℤ_[5]` onto `25 ℤ_[5]`. Both sets
have degree-divided log-volume `-2 * Real.log 5`. -/
theorem logContent_five :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    letI := spectralNorm.normedField ℚ_[5] ℚ_[5]
    letI := spectralNorm.normedAlgebra ℚ_[5] ℚ_[5]
    letI : MeasurableSpace ℚ_[5] := borel ℚ_[5]
    ∀ (μ : Measure ℚ_[5]) [μ.IsAddHaarMeasure],
      let R := (integralClosure ℤ_[5] ℚ_[5] : Set ℚ_[5])
      let D := (25 : ℚ_[5]) • R
      let U := (1 : ℚ_[5]) +ᵥ D
      extLogUnit '' U = D ∧
        padicMuLog 5 μ R U = -2 * Real.log 5 ∧
        padicMuLog 5 μ R D = -2 * Real.log 5 :=
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  logContent_five_extension inferInstance ℚ_[5]

end IUT.PaperIV.LocalFields
