import IUT.PaperIII.Corollary312.AdmissiblePlaces
import IUT.PaperIII.Corollary312.Ind1Equivariance

/-!
# Comparison assembly for a split packet

This file is an assembly in the model. No object of the papers is constructed, and the
assembly takes no position on Corollary 3.12.

Source: Mochizuki, *Inter-universal Teichmüller Theory III*, Proposition 3.5 (ii)(a),
Proposition 3.9 (iii), Remark 3.9.5 (i) and (ii), Theorem 3.11 (i) and (ii), and Corollary
3.12 through Step (xi-f). Pages read and checked against renders for this file: 104, 105,
117, 127, 154 to 156, 173 to 175, and 181 to 184.

The model uses products of proper discretely normed fields, principal boxes, and the
logarithm of a common measure at each place. Projection coverage is added geometry.
It permits a different witness in the joint union for each coordinate. No
source coverage premise is used. The split example uses product Haar measure
normalized on the integral box, with no degree division.

## Not proved

No source construction or identification of pilot regions, actions, containers, or
normalized log-volumes is supplied. In particular, no implication from the source
input prime-strip link and simultaneous holomorphic expressibility to projection
coverage after the determinant and log-volume comparison is proved.
-/

namespace IUT.PaperIII.Corollary312

open MeasureTheory Set Pointwise
open IUT.Prerequisites.PadicVolume

/-- An assumed condition on two supplied model regions. Every coordinate value of
`Q` occurs in the corresponding projection of the joint union `U`. Witnesses
may vary with the coordinate. In the name, `Pilot` labels only the model input
`Q`. It does not identify any region of the papers. Page 184 compares numbers,
not coordinate projections. -/
def ModelPilotProjectionCoverage {J : Type*} {L : J → Type*}
    (Q U : Set (∀ j, L j)) : Prop :=
  ∀ j, (fun x => x j) '' Q ⊆ (fun x => x j) '' U

/-- Coordinate coverage implies containment in the least principal hull: each point of
`Q` passes every coordinate bound of that hull. No source identification is used. -/
theorem modelPilot_subset_pktHull {J : Type*} [Fintype J] {L : J → Type*}
    [∀ j, NormedField (L j)] (hd : ∀ j, pktHullDiscrete (L j))
    {Q U : Set (∀ j, L j)} (hU : U ∈ pktHullDomain)
    (hcov : ModelPilotProjectionCoverage Q U) : Q ⊆ pktHull U := by
  have ⟨hsub, c, hc⟩ := (pktHull_isLeast hd hU.1 hU.2).1
  intro x hx
  rw [← hc]
  apply pktHull_mem_principal.mpr
  intro j
  obtain ⟨y, hy, hyj⟩ := hcov j ⟨x, hx, rfl⟩
  change y j = x j at hyj
  rw [← hyj]
  exact pktHull_mem_principal.mp (show y ∈ pktHullPrincipal c by rw [hc]; exact hsub hy) j

section Local

variable {J G M : Type*} [Fintype J] {L : J → Type*} [∀ j, NormedField (L j)]
  [∀ j, ProperSpace (L j)] [Group G] [MulAction G (∀ j, L j)]
  [MeasurableSpace (∀ j, L j)]

/-- The measure comparison setting with one image for each joint action and column,
and with the principal-box hull on the product. -/
noncomputable def modelAssemblySetting (hd : ∀ j, pktHullDiscrete (L j))
    (O : IndeterminacyOrbit (∀ j, L j) G) (F : VerticalRegionFamily (∀ j, L j) M)
    (μ : Measure (∀ j, L j)) (Q : Set (∀ j, L j))
    (hJ : O.jointColumnUnion F ∈ pktHullDomain) :
    ComparisonSetting (∀ j, L j) (O.jointGroup × M) where
  μ := μ
  hullDomain := pktHullDomain
  hulls := pktHullForms
  hull := pktHull
  isHullMap := pktHull_isHullMap hd
  qPilot := Q
  image gm := O.jointColumnImage F gm.1 gm.2
  union_mem := by rwa [Set.iUnion_prod']

/-- The union in the comparison setting is the joint column union. -/
theorem modelAssemblySetting_union (hd : ∀ j, pktHullDiscrete (L j))
    (O : IndeterminacyOrbit (∀ j, L j) G) (F : VerticalRegionFamily (∀ j, L j) M)
    (μ : Measure (∀ j, L j)) (Q : Set (∀ j, L j))
    (hJ : O.jointColumnUnion F ∈ pktHullDomain) :
    (modelAssemblySetting hd O F μ Q hJ).unionImages = O.jointColumnUnion F := by
  exact Set.iUnion_prod' _

end Local

/-- The negative global q-side sign assumed by the admissible-family consumer to form its
numerical interface. It is motivated by page 174 and does not identify the q-region.
It does not constrain the hull log-volume to be nonnegative. -/
def ModelNegativeQLogVolume {P : Type*} {X : P → Type*} [∀ v, MeasurableSpace (X v)]
    {ι : P → Type*} (S : ∀ v, ComparisonSetting (X v) (ι v)) (w : PlaceWeights P) : Prop :=
  globalQLogVolume S w < 0

section Assembly

variable {P : Type*} {J G M : P → Type*} [∀ v, Fintype (J v)]
    {L : ∀ v, J v → Type*} [∀ v j, NormedField (L v j)] [∀ v j, ProperSpace (L v j)]
    [∀ v, Group (G v)] [∀ v, MulAction (G v) (∀ j, L v j)]
    [∀ v, MeasurableSpace (∀ j, L v j)]

/-- Package the two support conditions and the positive, finite hull masses. -/
private noncomputable def modelAssemblyAdmissible
    (hd : ∀ v j, pktHullDiscrete (L v j))
    (O : ∀ v, IndeterminacyOrbit (∀ j, L v j) (G v))
    (F : ∀ v, VerticalRegionFamily (∀ j, L v j) (M v))
    (μ : ∀ v, Measure (∀ j, L v j)) (Q : ∀ v, Set (∀ j, L v j)) (w : PlaceWeights P)
    (hJ : ∀ v, (O v).jointColumnUnion (F v) ∈ pktHullDomain)
    (hqSupp : LogVolumeAlmostAllZero μ Q)
    (hθSupp : LogVolumeAlmostAllZero μ (fun v => pktHull ((O v).jointColumnUnion (F v))))
    (hqPos : ∀ v, μ v (Q v) ≠ 0)
    (hμCompact : ∀ v, IsFiniteMeasureOnCompacts (μ v))
    (hcont : PlacewiseContainment
      (fun v => modelAssemblySetting (hd v) (O v) (F v) (μ v) (Q v) (hJ v))) :
    AdmissiblePlaceFamily P (fun v => ∀ j, L v j) (fun v => (O v).jointGroup × M v) where
  admSettings v := modelAssemblySetting (hd v) (O v) (F v) (μ v) (Q v) (hJ v)
  admWeights := w
  admQSupport := hqSupp
  admHullSupport := by
    have he (v : P) :
        (modelAssemblySetting (hd v) (O v) (F v) (μ v) (Q v) (hJ v)).hullOfUnion =
          pktHull ((O v).jointColumnUnion (F v)) :=
      congrArg pktHull (modelAssemblySetting_union (hd v) (O v) (F v) (μ v) (Q v) (hJ v))
    change LogVolumeAlmostAllZero μ _
    simpa only [he] using hθSupp
  admQPos := hqPos
  admHullPos v := pos_iff_ne_zero.mp
    (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hqPos v)) (measure_mono (hcont v)))
  admHullFinite v := by
    let _ := hμCompact v
    change μ v (pktHull
      (modelAssemblySetting (hd v) (O v) (F v) (μ v) (Q v) (hJ v)).unionImages) ≠ ⊤
    rw [modelAssemblySetting_union]
    obtain ⟨c, hc⟩ := (pktHull_isLeast (hd v) (hJ v).1 (hJ v).2).1.2
    rw [← hc]
    exact (pktHull_isCompact_principal c).measure_lt_top.ne

/-- This is an assembly in the split-packet model. No object of the papers is constructed,
and the assembly takes no position on Corollary 3.12.

Containment uses norm discreteness `hd`, the union domain `hJ`, and projection coverage `hcov`.
The real value uses hull support for the finite sum and positive q-masses and compact
finiteness for real hull terms, in an admissible family that also carries q support.
The global inequality uses containment and both support conditions, with no sign premise.
In particular the hull log-volume is not assumed nonnegative.
The container bound uses `hd`, `hJ`, the principal form `hC`, stability `hs`, and
column containment `hsemi`. -/
theorem modelComparisonAssembly
    (hd : ∀ v j, pktHullDiscrete (L v j))
    (O : ∀ v, IndeterminacyOrbit (∀ j, L v j) (G v))
    (F : ∀ v, VerticalRegionFamily (∀ j, L v j) (M v))
    (μ : ∀ v, Measure (∀ j, L v j)) (Q : ∀ v, Set (∀ j, L v j)) (w : PlaceWeights P)
    (hJ : ∀ v, (O v).jointColumnUnion (F v) ∈ pktHullDomain)
    (hC : ∀ v, (F v).shellContainer ∈ pktHullForms)
    (hs : ∀ v, (O v).ContainerStable (F v))
    (hsemi : ∀ v, (F v).UpperSemiCompatible)
    (hcov : ∀ v, ModelPilotProjectionCoverage (Q v) ((O v).jointColumnUnion (F v)))
    (hqSupp : LogVolumeAlmostAllZero μ Q)
    (hθSupp : LogVolumeAlmostAllZero μ (fun v => pktHull ((O v).jointColumnUnion (F v))))
    (hqPos : ∀ v, μ v (Q v) ≠ 0)
    (hμCompact : ∀ v, IsFiniteMeasureOnCompacts (μ v)) :
    let S := fun v => modelAssemblySetting (hd v) (O v) (F v) (μ v) (Q v) (hJ v)
    PlacewiseContainment S ∧
      (∃ θ : ℝ, globalThetaLogVolume S w = (θ : EReal)) ∧
      GlobalLogVolumeComparison S w ∧
      (∀ v, logVolume (μ v) (pktHull ((O v).jointColumnUnion (F v))) ≤
        logVolume (μ v) (F v).shellContainer) := by
  intro S
  have hcont : PlacewiseContainment S := fun v => by
    change Q v ⊆ pktHull
      (modelAssemblySetting (hd v) (O v) (F v) (μ v) (Q v) (hJ v)).unionImages
    rw [modelAssemblySetting_union]
    exact modelPilot_subset_pktHull (hd v) (hJ v) (hcov v)
  let A := modelAssemblyAdmissible hd O F μ Q w hJ hqSupp hθSupp hqPos hμCompact hcont
  exact ⟨hcont, ⟨_, A.admThetaLogVolume_eq_real_sum⟩,
    globalLogVolumeComparison_of_placewiseContainment S w A.admQSupport A.admHullSupport hcont,
    fun v => (O v).logVol_hull_jointColumnUnion_le_shellContainer (F v)
      (pktHull_isHullMap (hd v)) (logVolume (μ v)) (fun _ _ h _ => logVolume_mono (μ v) h)
      (hJ v) (hC v) (hs v) (hsemi v)⟩

/-- Consume the admissible-family interface for the split-packet comparison.
The additional hypothesis `hneg` supplies the negative global q-side sign required to form
`admPilotLogVolumes`. The container hypotheses are not needed for this interface.
No object or proof step of the papers is identified here. -/
theorem modelComparisonAssembly_admConclusion
    (hd : ∀ v j, pktHullDiscrete (L v j))
    (O : ∀ v, IndeterminacyOrbit (∀ j, L v j) (G v))
    (F : ∀ v, VerticalRegionFamily (∀ j, L v j) (M v))
    (μ : ∀ v, Measure (∀ j, L v j)) (Q : ∀ v, Set (∀ j, L v j)) (w : PlaceWeights P)
    (hJ : ∀ v, (O v).jointColumnUnion (F v) ∈ pktHullDomain)
    (hcov : ∀ v, ModelPilotProjectionCoverage (Q v) ((O v).jointColumnUnion (F v)))
    (hqSupp : LogVolumeAlmostAllZero μ Q)
    (hθSupp : LogVolumeAlmostAllZero μ (fun v => pktHull ((O v).jointColumnUnion (F v))))
    (hqPos : ∀ v, μ v (Q v) ≠ 0)
    (hμCompact : ∀ v, IsFiniteMeasureOnCompacts (μ v))
    (hneg : ModelNegativeQLogVolume (fun v => modelAssemblySetting (hd v) (O v) (F v)
      (μ v) (Q v) (hJ v)) w) :
    let S := fun v => modelAssemblySetting (hd v) (O v) (F v) (μ v) (Q v) (hJ v)
    ∃ hθPos : ∀ v, (S v).μ (S v).hullOfUnion ≠ 0,
      Conclusion (globalPilotLogVolumes S w hqPos hneg hθPos) := by
  intro S
  have hcont : PlacewiseContainment S := fun v => by
    change Q v ⊆ pktHull
      (modelAssemblySetting (hd v) (O v) (F v) (μ v) (Q v) (hJ v)).unionImages
    rw [modelAssemblySetting_union]
    exact modelPilot_subset_pktHull (hd v) (hJ v) (hcov v)
  let A := modelAssemblyAdmissible hd O F μ Q w hJ hqSupp hθSupp hqPos hμCompact hcont
  exact ⟨A.admHullPos, A.admConclusion_of_placewiseContainment hcont hneg⟩

end Assembly

section Split

variable (p : ℕ) [hp : Fact p.Prime]

/-- The principal box with generator `p` in each split coordinate. -/
noncomputable def modelSplitSmall : Set (Fin 2 → ℚ_[p]) :=
  pktHullPrincipal (fun _ => Units.mk0 (p : ℚ_[p]) (by exact_mod_cast hp.out.ne_zero))

/-- The two columns are `O × pO` and `pO × pO`, inside the integral box. -/
noncomputable def modelSplitColumns : VerticalRegionFamily (Fin 2 → ℚ_[p]) Bool :=
  ⟨pktHullIntegers, fun b => if b then modelSplitSmall p else
    pktHullPrincipal (ind1SplitGenerators p)⟩

/-- The split swap model, based at the column `O × pO`. -/
noncomputable def modelSplitOrbit :
    IndeterminacyOrbit (Fin 2 → ℚ_[p]) (Equiv.Perm (Fin 2 → ℚ_[p])) :=
  ind1SplitOrbit p ((modelSplitColumns p).columnRegion false)

/-- The region `(1,1) + pO²`, used to test coordinate coverage. -/
noncomputable def modelSplitQ : Set (Fin 2 → ℚ_[p]) :=
  (1 : Fin 2 → ℚ_[p]) +ᵥ modelSplitSmall p

private theorem modelSplitNormP : ‖(p : ℚ_[p])‖ < 1 := by
  rw [Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

private theorem modelSplitSmallMem (x : Fin 2 → ℚ_[p]) :
    x ∈ modelSplitSmall p ↔ ∀ j, ‖x j‖ ≤ ‖(p : ℚ_[p])‖ :=
  pktHull_mem_principal

private theorem modelSplitWideMem (x : Fin 2 → ℚ_[p]) :
    x ∈ (modelSplitColumns p).columnRegion false ↔
      ‖x 0‖ ≤ 1 ∧ ‖x 1‖ ≤ ‖(p : ℚ_[p])‖ := by
  change x ∈ pktHullPrincipal (ind1SplitGenerators p) ↔ _
  rw [pktHull_mem_principal, Fin.forall_fin_two]
  simp [ind1SplitGenerators]

private theorem modelSplitStable :
    (modelSplitOrbit p).ContainerStable (modelSplitColumns p) :=
  ⟨ind1Split_containerStable p _ _ {x | ‖x‖ ≤ 1} (by
    ext x
    simp [modelSplitColumns, pktHullIntegers]), fun a ha => by
    have h : a = 1 := ha
    simp [h]⟩

private theorem modelSplitSemi : (modelSplitColumns p).UpperSemiCompatible := by
  intro b x hx j
  cases b
  · have h := (modelSplitWideMem p x).mp hx
    fin_cases j
    · exact h.1
    · exact h.2.trans (modelSplitNormP p).le
  · exact ((modelSplitSmallMem p x).mp hx j).trans (modelSplitNormP p).le

private theorem modelSplitUnionEq :
    (modelSplitOrbit p).jointColumnUnion (modelSplitColumns p) =
      (modelSplitOrbit p).orbitUnion := by
  apply Subset.antisymm
  · refine iUnion₂_subset fun g b => ?_
    apply Subset.trans _ (subset_iUnion (modelSplitOrbit p).orbitImage g)
    apply smul_set_mono
    cases b
    · exact Subset.rfl
    · intro x hx
      exact (modelSplitWideMem p x).mpr
        ⟨((modelSplitSmallMem p x).mp hx 0).trans (modelSplitNormP p).le,
          (modelSplitSmallMem p x).mp hx 1⟩
  · exact iUnion_subset fun g =>
      subset_iUnion₂ (s := (modelSplitOrbit p).jointColumnImage (modelSplitColumns p)) g false

/-- The joint union has the integral box as its hull. The narrower column adds no points
to the orbit of the wider column. -/
theorem modelSplitHull :
    pktHull ((modelSplitOrbit p).jointColumnUnion (modelSplitColumns p)) =
      (modelSplitColumns p).shellContainer := by
  rw [modelSplitUnionEq]
  exact (ind1Split_orbitHull p).1

private theorem modelSplitQNorm (x : Fin 2 → ℚ_[p]) (hx : x ∈ modelSplitQ p) (j : Fin 2) :
    ‖x j‖ = 1 := by
  change x ∈ (fun y : Fin 2 → ℚ_[p] => (1 : Fin 2 → ℚ_[p]) + y) '' modelSplitSmall p at hx
  obtain ⟨y, hy, rfl⟩ := hx
  change ‖1 + y j‖ = 1
  have hylt := ((modelSplitSmallMem p y).mp hy j).trans_lt (modelSplitNormP p)
  have hle : ‖1 + y j‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (by simp) hylt.le)
  have hlo : 1 ≤ max ‖1 + y j‖ ‖y j‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (1 + y j) (-(y j))
  exact le_antisymm hle ((le_max_iff.mp hlo).resolve_right hylt.not_ge)

/-- Each projection of the translate is covered, using the unswapped column for the first
coordinate and the swapped column for the second. -/
theorem modelSplitCoverage :
    ModelPilotProjectionCoverage (modelSplitQ p)
      ((modelSplitOrbit p).jointColumnUnion (modelSplitColumns p)) := by
  rw [modelSplitUnionEq]
  rintro j _ ⟨x, hx, rfl⟩
  let y : Fin 2 → ℚ_[p] := ![x j, 0]
  have hy : y ∈ (modelSplitOrbit p).baseRegion :=
    (modelSplitWideMem p y).mpr ⟨by simpa [y] using (modelSplitQNorm p x hx j).le,
      by simp [y]⟩
  fin_cases j
  · exact ⟨y, (modelSplitOrbit p).baseRegion_subset_orbitUnion hy, rfl⟩
  · let g : (modelSplitOrbit p).jointGroup := ⟨ind1SplitSwap p,
        Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_singleton _))⟩
    refine ⟨ind1SplitSwap p y, mem_iUnion.mpr ⟨g, y, hy, rfl⟩, ?_⟩
    simp [ind1SplitSwap, y]

/-- Although its projections are covered, the translate misses the entire joint union.
The swap stabilizes the condition that at least one coordinate lies in `pO`. -/
theorem modelSplitDisjoint :
    Disjoint (modelSplitQ p) ((modelSplitOrbit p).jointColumnUnion (modelSplitColumns p)) := by
  rw [modelSplitUnionEq]
  let O := modelSplitOrbit p
  let W : Set (Fin 2 → ℚ_[p]) :=
    {x | ‖x 0‖ ≤ ‖(p : ℚ_[p])‖ ∨ ‖x 1‖ ≤ ‖(p : ℚ_[p])‖}
  have hle : O.jointGroup ≤ MulAction.stabilizer _ W := by
    change Subgroup.closure {ind1SplitSwap p} ⊔ ⊥ ≤ _
    rw [sup_bot_eq, Subgroup.closure_le, Set.singleton_subset_iff]
    change ind1SplitSwap p ∈ MulAction.stabilizer _ W
    rw [MulAction.mem_stabilizer_iff]
    change ind1SplitSwap p '' W = W
    ext x
    rw [(ind1SplitSwap p).image_eq_preimage_symm, Set.mem_preimage]
    simp [W, ind1SplitSwap, or_comm]
  have hW : O.orbitUnion ⊆ W := by
    refine iUnion_subset fun g => ?_
    have hb : O.baseRegion ⊆ W := fun x hx => Or.inr ((modelSplitWideMem p x).mp hx).2
    exact (smul_set_mono (a := (g : Equiv.Perm (Fin 2 → ℚ_[p]))) hb).trans
      (MulAction.mem_stabilizer_iff.mp (hle g.2)).subset
  exact Set.disjoint_left.mpr fun x hx hU => by
    rcases hW hU with h | h
    · rw [modelSplitQNorm p x hx 0] at h
      exact (modelSplitNormP p).not_ge h
    · rw [modelSplitQNorm p x hx 1] at h
      exact (modelSplitNormP p).not_ge h

private theorem modelSplitDomain :
    (modelSplitOrbit p).jointColumnUnion (modelSplitColumns p) ∈ pktHullDomain := by
  have hsub := (modelSplitOrbit p).jointColumnUnion_subset_containerOrbit _ (modelSplitSemi p)
  rw [(modelSplitOrbit p).orbitUnion_containerOrbit_eq _ (modelSplitStable p)] at hsub
  have hc : IsCompact (modelSplitColumns p).shellContainer := by
    rw [show (modelSplitColumns p).shellContainer = pktHullPrincipal
      (1 : Fin 2 → (ℚ_[p])ˣ) from pktHullPrincipal_one.symm]
    exact pktHull_isCompact_principal _
  refine ⟨hc.of_isClosed_subset isClosed_closure (closure_minimal hsub hc.isClosed),
    fun j => ?_⟩
  have h1 : (1 : Fin 2 → ℚ_[p]) ∈ modelSplitQ p :=
    ⟨0, (modelSplitSmallMem p 0).mpr fun _ => by simp, by simp⟩
  obtain ⟨x, hx, hj⟩ := modelSplitCoverage p j ⟨1, h1, rfl⟩
  change x j = 1 at hj
  exact ⟨x, hx, hj.symm ▸ one_ne_zero⟩

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Product of the two one-dimensional Haar measures normalized on the closed unit ball. -/
noncomputable def modelSplitMeasure : Measure (Fin 2 → ℚ_[p]) :=
  Measure.pi (fun _ : Fin 2 => Measure.addHaarMeasure (padicVolZp p))

/-- The one-place comparison setting, with the actual joint images of both columns. -/
noncomputable def modelSplitSetting :
    ComparisonSetting (Fin 2 → ℚ_[p]) ((modelSplitOrbit p).jointGroup × Bool) :=
  modelAssemblySetting (fun _ => pktHullDiscrete_padic p) (modelSplitOrbit p)
    (modelSplitColumns p) (modelSplitMeasure p) (modelSplitQ p) (modelSplitDomain p)

private theorem modelSplitMeasureBox (c : Fin 2 → (ℚ_[p])ˣ) :
    modelSplitMeasure p (pktHullPrincipal c) =
      ∏ j, (‖(c j : ℚ_[p])‖₊ : ENNReal) := by
  unfold modelSplitMeasure
  rw [pktHull_measure_principal (fun _ => 1) _ (fun _ y hy A => by
    simpa only [Module.finrank_self, pow_one] using
      padicVol_measure_smul p (Measure.addHaarMeasure (padicVolZp p)) hy A)]
  simp only [padicVol_padic_unitBall, pow_one, mul_one]

private theorem modelSplitMeasureContainer :
    modelSplitMeasure p (modelSplitColumns p).shellContainer = 1 := by
  change modelSplitMeasure p pktHullIntegers = 1
  rw [← pktHullPrincipal_one, modelSplitMeasureBox]
  simp

private theorem modelSplitMeasureQ :
    modelSplitMeasure p (modelSplitQ p) = (‖(p : ℚ_[p])‖₊ : ENNReal) ^ 2 := by
  change modelSplitMeasure p ((1 : Fin 2 → ℚ_[p]) +ᵥ modelSplitSmall p) = _
  have : (modelSplitMeasure p).IsAddLeftInvariant := by
    unfold modelSplitMeasure
    infer_instance
  rw [measure_vadd, modelSplitSmall, modelSplitMeasureBox]
  simp [pow_two]

private theorem modelSplitTheta :
    globalThetaLogVolume (fun _ : Unit => modelSplitSetting p) (unitPlaceWeights Unit) = 0 := by
  rw [globalThetaLogVolume, globalLogVolume, finsum_eq_sum_of_fintype]
  have h : (modelSplitSetting p).hullOfUnion = (modelSplitColumns p).shellContainer := by
    unfold modelSplitSetting ComparisonSetting.hullOfUnion
    rw [modelAssemblySetting_union]
    exact modelSplitHull p
  simp only [Finset.univ_unique, Finset.sum_singleton, weightedLocalLogVolume, unitPlaceWeights,
    EReal.coe_one, one_mul]
  change logVolume (modelSplitMeasure p) (modelSplitSetting p).hullOfUnion = 0
  rw [logVolume, h, modelSplitMeasureContainer, ENNReal.log_one]

private theorem modelSplitQValue :
    globalQLogVolume (fun _ : Unit => modelSplitSetting p) (unitPlaceWeights Unit) =
      ((-2 * Real.log p : ℝ) : EReal) := by
  rw [globalQLogVolume, globalLogVolume, finsum_eq_sum_of_fintype]
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hn : (‖(p : ℚ_[p])‖₊ : ENNReal) ≠ 0 := by simp [hp0]
  simp only [Finset.univ_unique, Finset.sum_singleton, weightedLocalLogVolume, unitPlaceWeights,
    EReal.coe_one, one_mul]
  change ENNReal.log (modelSplitMeasure p (modelSplitQ p)) = _
  rw [modelSplitMeasureQ, pow_two, ENNReal.log_mul_add,
    ENNReal.log_pos_real hn ENNReal.coe_ne_top, ← EReal.coe_add]
  simp only [ENNReal.coe_toReal, coe_nnNorm, Padic.norm_p, Real.log_inv]
  congr 1
  ring

/-- The one-place instance uses the general assembly for hull containment.
Projection coverage holds while `Q` is disjoint from the joint union.
Thus coverage does not imply membership in the joint union.
The strict comparison is a negative number, `−2 log p`, below zero.
The example makes no statement about any step of the papers. -/
theorem modelSplitStrict :
    let S := fun _ : Unit => modelSplitSetting p
    let w := unitPlaceWeights Unit
    ModelPilotProjectionCoverage (modelSplitQ p)
        ((modelSplitOrbit p).jointColumnUnion (modelSplitColumns p)) ∧
      Disjoint (modelSplitQ p) ((modelSplitOrbit p).jointColumnUnion (modelSplitColumns p)) ∧
      PlacewiseContainment S ∧
      globalQLogVolume S w = ((-2 * Real.log p : ℝ) : EReal) ∧
      globalThetaLogVolume S w = 0 ∧ globalQLogVolume S w < globalThetaLogVolume S w ∧
      logVolume (modelSplitMeasure p) (modelSplitColumns p).shellContainer = 0 := by
  intro S w
  have hq : globalQLogVolume S w = ((-2 * Real.log p : ℝ) : EReal) := modelSplitQValue p
  have hθ : globalThetaLogVolume S w = 0 := modelSplitTheta p
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hneg : globalQLogVolume S w < 0 := by
    rw [hq, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    exact mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos hp1)
  have hbox : (modelSplitColumns p).shellContainer ∈ pktHullForms :=
    ⟨1, pktHullPrincipal_one⟩
  have h := modelComparisonAssembly (P := Unit)
    (fun _ _ => pktHullDiscrete_padic p) (fun _ => modelSplitOrbit p)
    (fun _ => modelSplitColumns p) (fun _ => modelSplitMeasure p) (fun _ => modelSplitQ p) w
    (fun _ => modelSplitDomain p) (fun _ => hbox) (fun _ => modelSplitStable p)
    (fun _ => modelSplitSemi p) (fun _ => modelSplitCoverage p)
    (Set.toFinite _) (Set.toFinite _) (fun _ => by
      rw [modelSplitMeasureQ]
      have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      simp [hp0]) (fun _ => by unfold modelSplitMeasure; infer_instance)
  refine ⟨modelSplitCoverage p, modelSplitDisjoint p, h.1, hq, hθ, ?_, ?_⟩
  · rw [hθ]
    exact hneg
  · rw [logVolume, modelSplitMeasureContainer, ENNReal.log_one]

end Split

end IUT.PaperIII.Corollary312
