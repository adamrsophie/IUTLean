import IUT.PaperIV.LocalFields.CompactOpenContent
import IUT.PaperIV.LocalFields.PacketPrincipalVolume
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Compact open content on a split p-adic packet

Sources: Mochizuki, *Inter-universal Teichmüller Theory IV*, Proposition 1.1, page 9, and
Proposition 1.4 (i) and proof, pages 13 and 14; *Topics in Absolute Anabelian Geometry III*,
Proposition 5.7 (i) and proof, pages 137 to 139; *Inter-universal Teichmüller Theory III*,
Remark 3.1.1 (ii) to (iv), pages 94 to 97. These manuscript pages were read and checked
against rendered images.

For a finite product of finite extensions of `ℚ_p`, the products of the ideals `p^n O_j`
give arbitrarily fine coset partitions of compact opens. Extending the one-field content
laws to this product is a hypothesis on a supplied real content, not a source
identification. These laws force equality with ordinary normalized product Haar on every
compact open, including the empty set. Only nonempty sets enter the logarithm.

On a split finite algebra the natural logarithm of content satisfying those laws,
divided by the algebra dimension, gives the packet Haar log-volume. On rectangles
the coefficients on the already degree-divided one-field
log-volumes are the summand dimensions divided by the packet dimension. They are detected
by scaling just one coordinate of the integral box by `p`.

## Not proved

The source packet log-volume is not identified with this content. To make that
identification by uniqueness, its degree-scaled exponential would have to satisfy
disjoint additivity and additive translation invariance on the whole identified compact
open domain, with the same normalizer. The two printed normalizing values alone give
neither the content laws nor the individual rectangle coefficients. The tower-degree
weights and replicated-space construction of IUT III, Remark 3.1.1, are not identified
with the weights or ordinary product measure here. Logarithm compatibility and the
torsion quotient are not addressed here.
-/

open MeasureTheory Measure Set IUT.Prerequisites.PadicVolume
open scoped Pointwise

namespace IUT.PaperIV.LocalFields

/-- A finite product of bundled compact opens, also bundled as a compact open. -/
def packetContentBox {J : Type*} [Fintype J] {F : J → Type*}
    [∀ j, TopologicalSpace (F j)] (S : ∀ j, TopologicalSpace.CompactOpens (F j)) :
    TopologicalSpace.CompactOpens (Π j, F j) :=
  ⟨⟨Set.univ.pi (fun j => (S j : Set (F j))), isCompact_univ_pi fun j => (S j).isCompact⟩,
    isOpen_set_pi Set.finite_univ fun j _ => (S j).isOpen⟩

/-- A compact open saturated by a compact open additive subgroup is a finite union of
distinct fibers of the discrete quotient map. -/
private theorem packetContent_quotient_partition {F : Type*} [NormedAddCommGroup F]
    (H : AddSubgroup F) (hHc : IsCompact (H : Set F)) (hHo : IsOpen (H : Set F))
    (A : TopologicalSpace.CompactOpens F)
    (hA : ∀ x ∈ (A : Set F), x +ᵥ (H : Set F) ⊆ A) :
    ∃ s : Finset (TopologicalSpace.CompactOpens F), A = s.sup id ∧
      (s : Set (TopologicalSpace.CompactOpens F)).PairwiseDisjoint (fun B => (B : Set F)) ∧
      ∀ B ∈ s, ∃ x : F, (B : Set F) = x +ᵥ (H : Set F) := by
  classical
  let := QuotientAddGroup.discreteTopology hHo
  let q : F → F ⧸ H := QuotientAddGroup.mk
  have hq : ∀ x y, q y = q x ↔ y ∈ x +ᵥ (H : Set F) := by
    intro x y
    rw [QuotientAddGroup.eq_iff_sub_mem]
    change y - x ∈ H ↔ y ∈ (x + ·) '' (H : Set F)
    constructor
    · intro h
      refine ⟨y - x, h, ?_⟩
      change x + (y - x) = y
      rw [add_comm, sub_add_cancel]
    · rintro ⟨z, hz, rfl⟩
      simpa using (show z ∈ H from hz)
  choose rep hrep using (QuotientAddGroup.mk'_surjective H)
  let C : F ⧸ H → TopologicalSpace.CompactOpens F := fun i =>
    haarContentTranslate (rep i) ⟨⟨H, hHc⟩, hHo⟩
  have hfiber (i : F ⧸ H) (y : F) : y ∈ (C i : Set F) ↔ q y = i := by
    change y ∈ rep i +ᵥ (H : Set F) ↔ q y = i
    rw [← hq, show q (rep i) = i from hrep i]
  have hfinite : (q '' (A : Set F)).Finite :=
    isCompact_iff_finite.mp (A.isCompact.image QuotientAddGroup.continuous_mk)
  let s := hfinite.toFinset.image C
  refine ⟨s, TopologicalSpace.CompactOpens.ext ?_, ?_, ?_⟩
  · rw [TopologicalSpace.CompactOpens.coe_finsetSup]
    refine Subset.antisymm ?_ ?_
    · intro y hy
      exact Set.mem_iUnion₂.mpr
        ⟨C (q y), Finset.mem_image_of_mem _ (hfinite.mem_toFinset.mpr ⟨y, hy, rfl⟩),
          (hfiber _ _).mpr rfl⟩
    · intro y hy
      obtain ⟨B, hB, hyB⟩ := Set.mem_iUnion₂.mp hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨x, hx, hxi⟩ := hfinite.mem_toFinset.mp hi
      exact hA x hx ((hq x y).mp ((hfiber i y).mp hyB |>.trans hxi.symm))
  · intro B hB D hD hBD
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hD
    exact Set.disjoint_left.mpr fun y hyi hyk =>
      hBD (congrArg C (((hfiber _ _).mp hyi).symm.trans ((hfiber _ _).mp hyk)))
  · intro B hB
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨rep i, rfl⟩

/-- Disjoint translates of a single compact open contribute their common content times
the number of translates. -/
private theorem packetContent_count {F : Type*} [NormedAddCommGroup F]
    {R : TopologicalSpace.CompactOpens F} {c} (hc : haarContentLaws R c)
    (B : TopologicalSpace.CompactOpens F) (s : Finset (TopologicalSpace.CompactOpens F))
    (hd : (s : Set (TopologicalSpace.CompactOpens F)).PairwiseDisjoint (fun U => (U : Set F)))
    (ht : ∀ U ∈ s, ∃ x : F, (U : Set F) = x +ᵥ (B : Set F)) :
    c (s.sup id) = (s.card : ℝ) * c B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := hc.1 ⊥ ⊥ (by simp)
    simp at h ⊢
    linarith
  | @insert U s hU ih =>
    have hsub : (s : Set (TopologicalSpace.CompactOpens F)) ⊆ ↑(insert U s) := by simp
    obtain ⟨x, hx⟩ := ht U (Finset.mem_insert_self _ _)
    have hUx : U = haarContentTranslate x B := TopologicalSpace.CompactOpens.ext hx
    have hdis : Disjoint (U : Set F) (↑(s.sup id) : Set F) := by
      rw [TopologicalSpace.CompactOpens.coe_finsetSup]
      exact disjoint_iUnion_right.mpr fun V => disjoint_iUnion_right.mpr fun hV =>
        hd (Finset.mem_insert_self _ _) (hsub hV) (ne_of_mem_of_not_mem hV hU).symm
    rw [Finset.sup_insert, id_eq, hc.1 _ _ hdis, ih (hd.subset hsub) (fun V hV => ht V (hsub hV)),
      Finset.card_insert_of_notMem hU, hUx, hc.2.1, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm]

section Product

variable (p : ℕ) [hp : Fact p.Prime] {J : Type*} [Fintype J] (L : J → Type*)
  [∀ j, Field (L j)] [∀ j, Algebra ℚ_[p] (L j)] [∀ j, FiniteDimensional ℚ_[p] (L j)]

/-- The product of the rings of integers of the factors, with their spectral topology. -/
noncomputable def packetContentIntegers :
    letI : ∀ j, NormedField (L j) := fun j => spectralNorm.normedField ℚ_[p] (L j)
    TopologicalSpace.CompactOpens (Π j, L j) := by
  let _ : ∀ j, NormedField (L j) := fun j => spectralNorm.normedField ℚ_[p] (L j)
  let _ : ∀ j, NormedAlgebra ℚ_[p] (L j) := fun j => spectralNorm.normedAlgebra ℚ_[p] (L j)
  exact packetContentBox fun j =>
    ⟨⟨{x | ‖x‖ ≤ 1}, (padicVol_unitBall_isOpen_isCompact p (K := L j)).2⟩,
      (padicVol_unitBall_isOpen_isCompact p (K := L j)).1⟩

/-- The bundled normalizer is the box of integral elements in the field factors. -/
theorem packetContent_coe_integers :
    letI : ∀ j, NormedField (L j) := fun j => spectralNorm.normedField ℚ_[p] (L j)
    (packetContentIntegers p L : Set (Π j, L j)) =
      Set.univ.pi (fun j => packetNormalizationSet p (L j)) := by
  let _ : ∀ j, NormedField (L j) := fun j => spectralNorm.normedField ℚ_[p] (L j)
  ext x
  change x ∈ Set.univ.pi (fun j => {y : L j | ‖y‖ ≤ 1}) ↔ _
  simp only [Set.mem_univ_pi]
  exact forall_congr' fun j => (volBridge_padicVolIntegral_iff p (L j) (x j)).symm

/-- The common-level boxes `Π_j p^n O_j` in the chosen splitting. -/
def packetContentIdeal (n : ℕ) : Set (Π j, L j) :=
  Set.univ.pi fun j => ((p : L j) ^ n) • packetNormalizationSet p (L j)

/-- All sufficiently deep common levels partition any compact open into finitely many
pairwise disjoint translates of the same product of principal ideals. -/
theorem packetContent_coset_partition :
    letI : ∀ j, NormedField (L j) := fun j => spectralNorm.normedField ℚ_[p] (L j)
    ∀ A : TopologicalSpace.CompactOpens (Π j, L j),
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∃ s : Finset (TopologicalSpace.CompactOpens (Π j, L j)), A = s.sup id ∧
        (s : Set (TopologicalSpace.CompactOpens (Π j, L j))).PairwiseDisjoint
          (fun B => (B : Set (Π j, L j))) ∧
        ∀ B ∈ s, ∃ x : Π j, L j,
          (B : Set (Π j, L j)) = x +ᵥ packetContentIdeal p L n := by
  let _ : ∀ j, NormedField (L j) := fun j => spectralNorm.normedField ℚ_[p] (L j)
  let _ : ∀ j, NormedAlgebra ℚ_[p] (L j) := fun j => spectralNorm.normedAlgebra ℚ_[p] (L j)
  let _ : ∀ j, Algebra ℤ_[p] (L j) := fun j =>
    ((algebraMap ℚ_[p] (L j)).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  have _ : ∀ j, IsScalarTower ℤ_[p] ℚ_[p] (L j) := fun j =>
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : ∀ j, IsUltrametricDist (L j) := fun j => extLog_isUltrametricDist p
  have _ : ∀ j, ProperSpace (L j) := fun j => FiniteDimensional.proper ℚ_[p] (L j)
  intro A
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨ε, hε, hsmall⟩ := lebesgue_number_lemma_of_metric
    (c := fun _ : Unit => (A : Set (Π j, L j))) A.isCompact (fun _ => A.isOpen)
    (subset_iUnion (fun _ : Unit => (A : Set (Π j, L j))) ())
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨n₀, fun n hn => ?_⟩
  let r := (p : ℝ)⁻¹ ^ n
  have hr : 0 < r := pow_pos (inv_pos.mpr hp0) _
  have hrε : r < ε :=
    (pow_right_anti₀ (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ hp1).le hn).trans_lt hn₀
  let H : AddSubgroup (Π j, L j) :=
    { carrier := Set.univ.pi fun j => Metric.closedBall (0 : L j) r
      zero_mem' := Set.mem_univ_pi.mpr fun _ => Metric.mem_closedBall_self hr.le
      add_mem' := fun hx hy => Set.mem_univ_pi.mpr fun j => by
        have hxj := Set.mem_univ_pi.mp hx j
        have hyj := Set.mem_univ_pi.mp hy j
        simp only [Metric.mem_closedBall, dist_zero_right] at hxj hyj ⊢
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hxj hyj)
      neg_mem' := fun hx => Set.mem_univ_pi.mpr fun j => by
        simpa [Metric.mem_closedBall, dist_zero_right] using Set.mem_univ_pi.mp hx j }
  have hH : (H : Set (Π j, L j)) = Metric.closedBall 0 r := (closedBall_pi _ hr.le).symm
  have hI : (H : Set (Π j, L j)) = packetContentIdeal p L n := by
    refine congrArg (Set.univ.pi) (funext fun j => ?_)
    have : CharZero (L j) := Algebra.charZero_of_charZero ℚ_[p] (L j)
    have hpn : (p : L j) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hR : packetNormalizationSet p (L j) = (integralClosure ℤ_[p] (L j) : Set (L j)) := by
      rw [padicBridge_integralClosure_eq_unitBall p (L j)]
      exact Set.ext (volBridge_padicVolIntegral_iff p (L j))
    rw [hR, ← volBridge_range_mul_eq_smul p (L j),
      ← padicBridge_closedBall_eq_range_mul p (L j) hpn]
    simp only [norm_pow, padicBridge_norm_natCast_p]
    exact Set.ext fun y => by simp [Metric.mem_closedBall, dist_zero_right, r]
  rw [← hI]
  refine packetContent_quotient_partition H ?_ ?_ A fun x hx => ?_
  · exact isCompact_univ_pi fun j => isCompact_closedBall (0 : L j) r
  · exact isOpen_set_pi Set.finite_univ fun j _ =>
      IsUltrametricDist.isOpen_closedBall (0 : L j) hr.ne'
  · obtain ⟨_, h⟩ := hsmall x hx
    rw [hH, Metric.vadd_closedBall, vadd_eq_add, add_zero]
    exact (Metric.closedBall_subset_ball hrε).trans h

/-- Every real content on the finite product with the three product laws is normalized
product Haar on all compact opens. No measure extending the supplied content is needed. -/
theorem packetContent_eq_haar :
    letI : ∀ j, NormedField (L j) := fun j => spectralNorm.normedField ℚ_[p] (L j)
    letI : ∀ j, MeasurableSpace (L j) := fun j => borel (L j)
    ∀ (ν : ∀ j, Measure (L j)) [∀ j, (ν j).IsAddHaarMeasure]
      (c : TopologicalSpace.CompactOpens (Π j, L j) → ℝ),
      haarContentLaws (packetContentIntegers p L) c →
      ∀ A : TopologicalSpace.CompactOpens (Π j, L j),
        c A = ((Measure.pi ν) (A : Set (Π j, L j))).toReal /
          ((Measure.pi ν) (packetContentIntegers p L : Set (Π j, L j))).toReal := by
  let _ : ∀ j, NormedField (L j) := fun j => spectralNorm.normedField ℚ_[p] (L j)
  let _ : ∀ j, NormedAlgebra ℚ_[p] (L j) := fun j => spectralNorm.normedAlgebra ℚ_[p] (L j)
  let _ : ∀ j, MeasurableSpace (L j) := fun j => borel (L j)
  have _ : ∀ j, BorelSpace (L j) := fun j => ⟨rfl⟩
  have _ : ∀ j, ProperSpace (L j) := fun j => FiniteDimensional.proper ℚ_[p] (L j)
  intro ν _ c hc A
  classical
  let R := packetContentIntegers p L
  let d : TopologicalSpace.CompactOpens (Π j, L j) → ℝ := fun U =>
    ((Measure.pi ν) (U : Set (Π j, L j))).toReal / ((Measure.pi ν) (R : Set (Π j, L j))).toReal
  have hR : (R : Set (Π j, L j)).Nonempty := by
    refine ⟨0, ?_⟩
    rw [packetContent_coe_integers p L]
    exact Set.mem_univ_pi.mpr fun j => packet_zero_mem_normalization p (L j)
  have hM := ENNReal.toReal_pos (R.isOpen.measure_ne_zero (Measure.pi ν) hR)
    (R.isCompact.measure_lt_top (μ := Measure.pi ν)).ne
  have hd : haarContentLaws R d := by
    refine ⟨?_, ?_, div_self hM.ne'⟩
    · intro U V hUV
      simp only [d, TopologicalSpace.CompactOpens.coe_sup, ← MeasureTheory.measureReal_def]
      rw [measureReal_union hUV V.isOpen.measurableSet U.isCompact.measure_lt_top.ne
        V.isCompact.measure_lt_top.ne, add_div]
    · intro x U
      change ((Measure.pi ν) (x +ᵥ (U : Set (Π j, L j)))).toReal / _ = _
      rw [measure_vadd]
  obtain ⟨m, hm⟩ := packetContent_coset_partition p L R
  obtain ⟨n, hn⟩ := packetContent_coset_partition p L A
  let k := max m n
  obtain ⟨s, hs, hsd, hst⟩ := hm k (le_max_left _ _)
  obtain ⟨t, ht, htd, htt⟩ := hn k (le_max_right _ _)
  have hs0 : (s.card : ℝ) ≠ 0 := by
    intro hz
    have he : s = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast hz)
    simp [hs, he] at hR
  obtain ⟨U, hU⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (by exact_mod_cast hs0))
  obtain ⟨x, hx⟩ := hst U hU
  let B := haarContentTranslate (-x) U
  have hB : (B : Set (Π j, L j)) = packetContentIdeal p L k := by
    change -x +ᵥ (U : Set (Π j, L j)) = _
    rw [hx, vadd_vadd, neg_add_cancel, zero_vadd]
  simp only [← hB] at hst htt
  have hcB := packetContent_count hc B s hsd hst
  have hdB := packetContent_count hd B s hsd hst
  rw [← hs, hc.2.2] at hcB
  rw [← hs, hd.2.2] at hdB
  have hcd := mul_left_cancel₀ hs0 (hcB.symm.trans hdB)
  show c A = d A
  rw [ht, packetContent_count hc B t htd htt, packetContent_count hd B t htd htt, hcd]

end Product

section Split

variable (p : ℕ) [hp : Fact p.Prime] {J : Type*} [Fintype J] (L : J → Type*)
  [∀ j, Field (L j)] [∀ j, Algebra ℚ_[p] (L j)] [∀ j, FiniteDimensional ℚ_[p] (L j)]
  {W : Type*} [CommRing W] [Algebra ℚ_[p] W] [FiniteDimensional ℚ_[p] W]
  (e : W ≃ₐ[ℚ_[p]] Π j, L j)
  [MeasurableSpace (Fin (Module.finrank ℚ_[p] W) → ℚ_[p])]
  [BorelSpace (Fin (Module.finrank ℚ_[p] W) → ℚ_[p])]
  (μ : Measure (Fin (Module.finrank ℚ_[p] W) → ℚ_[p])) [μ.IsAddHaarMeasure]

/-- Under any splitting, including those supplied by `packet_equiv_pi`, the content of the
bundled image gives the packet Haar log-volume on every nonempty compact open. Compact
openness is stated in the image coordinates of the splitting. -/
theorem packetContent_log_transport :
    letI : ∀ j, NormedField (L j) := fun j => spectralNorm.normedField ℚ_[p] (L j)
    letI : ∀ j, MeasurableSpace (L j) := fun j => borel (L j)
    ∀ (ν : ∀ j, Measure (L j)) [∀ j, (ν j).IsAddHaarMeasure]
      (c : TopologicalSpace.CompactOpens (Π j, L j) → ℝ),
      haarContentLaws (packetContentIntegers p L) c →
      ∀ (A : Set W) (B : TopologicalSpace.CompactOpens (Π j, L j)),
        e '' A = (B : Set (Π j, L j)) → (B : Set (Π j, L j)).Nonempty →
        0 < c B ∧ Real.log (c B) / (Module.finrank ℚ_[p] W : ℝ) =
          padicPacketMuLog p W μ (packetNormalizationSet p W) A := by
  let _ : ∀ j, NormedField (L j) := fun j => spectralNorm.normedField ℚ_[p] (L j)
  let _ : ∀ j, NormedAlgebra ℚ_[p] (L j) := fun j => spectralNorm.normedAlgebra ℚ_[p] (L j)
  let _ : ∀ j, MeasurableSpace (L j) := fun j => borel (L j)
  have _ : ∀ j, BorelSpace (L j) := fun j => ⟨rfl⟩
  have _ : ∀ j, ProperSpace (L j) := fun j => FiniteDimensional.proper ℚ_[p] (L j)
  intro ν _ c hc A B hB hne
  let R := packetContentIntegers p L
  have hR : (R : Set (Π j, L j)).Nonempty := by
    refine ⟨0, ?_⟩
    rw [packetContent_coe_integers p L]
    exact Set.mem_univ_pi.mpr fun j => packet_zero_mem_normalization p (L j)
  rw [packetContent_eq_haar p L ν c hc B]
  refine ⟨div_pos
    (ENNReal.toReal_pos (B.isOpen.measure_ne_zero (Measure.pi ν) hne)
      B.isCompact.measure_lt_top.ne)
    (ENNReal.toReal_pos (R.isOpen.measure_ne_zero (Measure.pi ν) hR)
      R.isCompact.measure_lt_top.ne),
    ?_⟩
  rw [packet_muLog_transport p W μ (Measure.pi ν) e.toLinearEquiv]
  change _ = padicMuLog p (Measure.pi ν) (e '' packetNormalizationSet p W) (e '' A)
  rw [packet_normalization_image p W L e, ← packetContent_coe_integers p L, hB,
    e.toLinearEquiv.finrank_eq]
  rfl

variable [∀ j, MeasurableSpace (Fin (Module.finrank ℚ_[p] (L j)) → ℚ_[p])]
  [∀ j, BorelSpace (Fin (Module.finrank ℚ_[p] (L j)) → ℚ_[p])]
  (η : ∀ j, Measure (Fin (Module.finrank ℚ_[p] (L j)) → ℚ_[p]))
  [∀ j, (η j).IsAddHaarMeasure]

include e μ in
/-- On nonempty compact open rectangles, the degree-divided logarithm of content is
the sum of the field-degree-divided logs with coefficients `[L_j : ℚ_p] / dim W`. -/
theorem packetContent_log_rectangle :
    letI : ∀ j, NormedField (L j) := fun j => spectralNorm.normedField ℚ_[p] (L j)
    letI : ∀ j, MeasurableSpace (L j) := fun j => borel (L j)
    ∀ (ν : ∀ j, Measure (L j)) [∀ j, (ν j).IsAddHaarMeasure]
      (c : TopologicalSpace.CompactOpens (Π j, L j) → ℝ),
      haarContentLaws (packetContentIntegers p L) c →
      ∀ (S : ∀ j, TopologicalSpace.CompactOpens (L j)), (∀ j, (S j : Set (L j)).Nonempty) →
        Real.log (c (packetContentBox S)) / (Module.finrank ℚ_[p] W : ℝ) =
          ∑ j, ((Module.finrank ℚ_[p] (L j) : ℝ) / Module.finrank ℚ_[p] W) *
            padicPacketMuLog p (L j) (η j) (packetNormalizationSet p (L j)) (S j) := by
  let _ : ∀ j, NormedField (L j) := fun j => spectralNorm.normedField ℚ_[p] (L j)
  let _ : ∀ j, NormedAlgebra ℚ_[p] (L j) := fun j => spectralNorm.normedAlgebra ℚ_[p] (L j)
  let _ : ∀ j, MeasurableSpace (L j) := fun j => borel (L j)
  intro ν _ c hc S hS
  let T := Set.univ.pi (fun j => (S j : Set (L j)))
  have hT : T.Nonempty := Set.univ_pi_nonempty_iff.mpr hS
  have himg : e '' (e ⁻¹' T) = (packetContentBox S : Set (Π j, L j)) :=
    Set.image_preimage_eq T e.surjective
  have heq := (packetContent_log_transport p L e μ ν c hc _ _ himg hT).2
  rw [heq]
  refine packet_muLog_pi_region p W μ L e η (fun j => (S j : Set (L j))) ?_ ?_
  · intro j
    let G := (Module.finBasis ℚ_[p] (L j)).equivFun.toContinuousLinearEquiv
    exact (G.isOpenMap _ (S j).isOpen).measure_ne_zero (η j) ((hS j).image G)
  · intro j
    let G := (Module.finBasis ℚ_[p] (L j)).equivFun.toContinuousLinearEquiv
    exact ((S j).isCompact.image G.continuous).measure_lt_top.ne

omit [∀ j, MeasurableSpace (Fin (Module.finrank ℚ_[p] (L j)) → ℚ_[p])]
  [∀ j, BorelSpace (Fin (Module.finrank ℚ_[p] (L j)) → ℚ_[p])] in
/-- Multiplying just coordinate `a` of the integer box by `p` tests exactly coefficient `w`:
its proposed value `−w * log p` agrees with packet Haar exactly at `w = [L_a : ℚ_p] / dim W`. -/
theorem packetContent_coordinate_test [DecidableEq J] (a : J) (w : ℝ) :
    let u := e.symm (fun j => if j = a then (p : L j) else 1)
    padicPacketMuLog p W μ (packetNormalizationSet p W)
      ((fun z => u * z) '' packetNormalizationSet p W) = -(w * Real.log p) ↔
      w = (Module.finrank ℚ_[p] (L a) : ℝ) / Module.finrank ℚ_[p] W := by
  classical
  let v : ∀ j, L j := fun j => if j = a then (p : L j) else 1
  let _ : ∀ j, Algebra ℤ_[p] (L j) := fun j =>
    ((algebraMap ℚ_[p] (L j)).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  have _ : ∀ j, IsScalarTower ℤ_[p] ℚ_[p] (L j) := fun j =>
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hv (j : J) : v j ≠ 0 := by
    have : CharZero (L j) := Algebra.charZero_of_charZero ℚ_[p] (L j)
    by_cases hj : j = a
    · simp [v, hj, hp.out.ne_zero]
    · simp [v, hj]
  change padicPacketMuLog p W μ (packetNormalizationSet p W)
    ((fun z => e.symm v * z) '' packetNormalizationSet p W) = _ ↔ _
  rw [ppv_muLog_principal p L μ e (e.symm v) (by simpa using hv), ppv_sum_finrank p L e]
  have hlog (j : J) :
      Real.log (spectralNorm ℚ_[p] (L j) (e (e.symm v) j)) =
        if j = a then -Real.log p else 0 := by
    let _ : NormedField (L j) := spectralNorm.normedField ℚ_[p] (L j)
    change Real.log ‖e (e.symm v) j‖ = _
    rw [AlgEquiv.apply_symm_apply]
    by_cases hj : j = a
    · simp [v, hj, padicBridge_norm_natCast_p, Real.log_inv]
    · simp [v, hj]
  simp only [hlog, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [show (Module.finrank ℚ_[p] (L a) : ℝ) * -Real.log ↑p / Module.finrank ℚ_[p] W =
    -((Module.finrank ℚ_[p] (L a) : ℝ) / Module.finrank ℚ_[p] W * Real.log ↑p) by ring]
  have hlog0 : Real.log (p : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hp.out.one_lt)).ne'
  rw [neg_inj, mul_left_inj' hlog0, eq_comm]

end Split

end IUT.PaperIV.LocalFields
