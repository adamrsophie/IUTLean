import IUT.PaperIII.Corollary312.FinitePlaceCompletionBridge
import Mathlib.RingTheory.FractionalIdeal.Extended

/-!
# Fractional ideals in actual finite-place completions

Sources for context: Mochizuki, *Inter-universal Teichmüller Theory III*, Remark 3.1.1 (ii),
page 94, and Proposition 3.9 (i) and (iii), pages 115 and 117. Pages 94, 115, and 117 were
read and checked against rendered images. They concern local weights, local normalization,
and the global finite sum, respectively.

Extension to the valuation subring of the adic completion keeps the exponent at that place
and kills the contributions of the other primes. The exponent is an integer. Assuming
`finitePlaceCompletionIntegerMatch`, the carrier is the region of `admNFRegion` for the
actual completion. Assuming also `nfIdealLocalMatch` and the existing coverage conditions,
the single-label identity-tower theta log-volume is the negative normalized log ideal norm.

## Not proved

The integer-ring identification and the match of completion degrees with global
ramification and inertia are not derived here. The volume calculation uses the spectral
norm and normalized Haar measure of the admissible family. No comparison of the adic
and spectral norms, source arithmetic line bundle, or identification with a pilot or
packet region is proved here.
-/

namespace IUT.PaperIII.Corollary312

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open IUT.PaperIV.LocalFields
open scoped nonZeroDivisors Pointwise

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- Extension of the prime defining the completion gives its local maximal ideal. -/
theorem finitePlaceCompletion_map_self_prime (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.map (algebraMap (𝓞 K) (v.adicCompletionIntegers K)) =
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
  let T := v.adicCompletionIntegers K
  let f := algebraMap (𝓞 K) T
  have hmem (x : 𝓞 K) : f x ∈ IsLocalRing.maximalIdeal T ↔ x ∈ v.asIdeal := by
    refine (Valuation.mem_maximalIdeal_iff _ (Valued.v (R := v.adicCompletion K))).trans ?_
    change Valued.v ((algebraMap (𝓞 K) K x : K) : v.adicCompletion K) < 1 ↔ x ∈ v.asIdeal
    rw [valuedAdicCompletion_eq_valuation', valuation_of_algebraMap]
    exact v.intValuation_lt_one_iff_mem x
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  have hπval : Valued.v (f π : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
    change Valued.v ((algebraMap (𝓞 K) K π : K) : v.adicCompletion K) = _
    rwa [valuedAdicCompletion_eq_valuation', valuation_of_algebraMap]
  have hπgen : (Valued.v (R := v.adicCompletion K)).IsUniformizer (f π) := by
    rw [Valuation.IsUniformizer.iff,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
        (v.valuedAdicCompletion_surjective K)]
    exact hπval
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun x hx => (hmem x).2 hx) ?_
  change IsLocalRing.maximalIdeal T ≤ v.asIdeal.map f
  have hspan : IsLocalRing.maximalIdeal T = Ideal.span {f π} := hπgen.is_generator
  rw [hspan, Ideal.span_singleton_le_iff_mem]
  exact Ideal.mem_map_of_mem f
    ((hmem π).1 ((Valuation.mem_maximalIdeal_iff _ Valued.v).2 hπgen.val_lt_one))

/-- Any other height-one prime contains an element mapping to a unit in the completion. -/
theorem finitePlaceCompletion_map_other_prime (v w : HeightOneSpectrum (𝓞 K)) (hw : w ≠ v) :
    w.asIdeal.map (algebraMap (𝓞 K) (v.adicCompletionIntegers K)) = ⊤ := by
  let T := v.adicCompletionIntegers K
  let f := algebraMap (𝓞 K) T
  have hnle : ¬w.asIdeal ≤ v.asIdeal := by
    intro h
    exact hw (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top h))
  obtain ⟨x, hx, hxv⟩ := IsConcreteLE.not_le_iff_exists.mp hnle
  apply Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f hx)
  apply adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr
  change Valued.v ((algebraMap (𝓞 K) K x : K) : v.adicCompletion K) = 1
  rw [valuedAdicCompletion_eq_valuation', valuation_of_algebraMap]
  exact v.intValuation_eq_one_iff.2 hxv

/-- Extension of a nonzero fractional ideal is the maximal-ideal power at its integer exponent. -/
theorem finitePlaceCompletion_extended_eq_zpow (v : HeightOneSpectrum (𝓞 K))
    (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0) :
    FractionalIdeal.extendedHom (v.adicCompletion K) (v.adicCompletionIntegers K) I =
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) :
        FractionalIdeal (v.adicCompletionIntegers K)⁰ (v.adicCompletion K)) ^
          FractionalIdeal.count K v I := by
  let F := v.adicCompletion K
  let T := v.adicCompletionIntegers K
  let E : FractionalIdeal (𝓞 K)⁰ K →+* FractionalIdeal T⁰ F :=
    FractionalIdeal.extendedHom F T
  let factors (w : HeightOneSpectrum (𝓞 K)) :=
    (w.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ FractionalIdeal.count K w I
  have hfinite : Function.HasFiniteMulSupport factors := by
    refine (FractionalIdeal.finite_factors I).subset fun w hw hw0 => hw ?_
    change FractionalIdeal.count K w I = 0 at hw0
    simp [factors, hw0]
  change E I = _
  calc
    E I = E (∏ᶠ w, factors w) :=
      congrArg E (FractionalIdeal.finprod_heightOneSpectrum_factorization' K hI).symm
    _ = ∏ᶠ w, E (factors w) := map_finprod E hfinite
    _ = E (factors v) := finprod_eq_single _ v fun w hw => by
      change E (_ ^ _) = 1
      rw [map_zpow₀, FractionalIdeal.extendedHom_coeIdeal_eq_map,
        finitePlaceCompletion_map_other_prime v w hw, FractionalIdeal.coeIdeal_top, one_zpow]
    _ = _ := by
      change E (_ ^ _) = _
      rw [map_zpow₀, FractionalIdeal.extendedHom_coeIdeal_eq_map,
        finitePlaceCompletion_map_self_prime]

/-- Assuming `finitePlaceCompletionIntegerMatch`, the carrier of the actual extended
fractional ideal is the admissible region at the same integer exponent. -/
theorem finitePlaceCompletion_extended_carrier (p : Nat.Primes)
    (v : HeightOneSpectrum (𝓞 K)) (hp : nfIdealPrime K v = p)
    (hi : finitePlaceCompletionIntegerMatch p v hp)
    (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0) :
    letI := admAr_fact p
    letI := finitePlaceCompletionAlgebra p v hp
    letI := finitePlaceCompletionIntegerAlgebra p v hp
    letI := finitePlaceCompletionIntegerTower p v hp
    letI := finitePlaceCompletionFinite p v hp
    (FractionalIdeal.extendedHom (v.adicCompletion K) (v.adicCompletionIntegers K) I :
      Set (v.adicCompletion K)) =
        admNFRegion (p : ℕ) (v.adicCompletion K) (FractionalIdeal.count K v I) := by
  let := admAr_fact p
  let := finitePlaceCompletionAlgebra p v hp
  let := finitePlaceCompletionIntegerAlgebra p v hp
  let := finitePlaceCompletionIntegerTower p v hp
  let := finitePlaceCompletionFinite p v hp
  let F := v.adicCompletion K
  let T := v.adicCompletionIntegers K
  let R := integralClosure ℤ_[p] F
  have := padicBridge_isLocalRing (p : ℕ) F
  have he : T.toSubring = R.toSubring := SetLike.coe_injective hi
  let e : T ≃+* R := RingEquiv.subringCongr he
  obtain ⟨a, ha, hcoa⟩ : ∃ a : R, IsLocalRing.maximalIdeal R = Ideal.span {a} ∧
      (a : F) = admNFUniformizer (p : ℕ) F := by
    let := spectralNorm.normedField ℚ_[p] F
    unfold admNFUniformizer
    generalize_proofs
    have hgen : ∃ a : R, IsLocalRing.maximalIdeal R = Ideal.span {a} ∧
        0 < ‖(a : F)‖ ∧ ‖(a : F)‖ < 1 ∧
        ‖(a : F)‖ ^ (IsLocalRing.maximalIdeal R).ramificationIdx ℤ_[p] = (p : ℝ)⁻¹ :=
      by assumption
    exact ⟨hgen.choose, hgen.choose_spec.1, rfl⟩
  have hspan : IsLocalRing.maximalIdeal T = Ideal.span {e.symm a} := by
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal e.symm, ha, Ideal.map_span, Set.image_singleton]
  have hcoe : algebraMap T F (e.symm a) = admNFUniformizer (p : ℕ) F :=
    hcoa
  let k := FractionalIdeal.count K v I
  rw [finitePlaceCompletion_extended_eq_zpow v I hI, hspan,
    FractionalIdeal.coeIdeal_span_singleton, hcoe, ← map_zpow₀]
  have hregion : admNFRegion (p : ℕ) F k =
      (admNFUniformizer (p : ℕ) F ^ k) • (T : Set F) := by
    have h := admNFRegion_zero (p : ℕ) F
    rw [admNFRegion, zpow_zero, one_smul, ← hi] at h
    change _ = (admNFUniformizer (p : ℕ) F ^ k) • _
    rw [admNFRegion, h]
  rw [hregion]
  ext x
  rw [SetLike.mem_coe, FractionalIdeal.mem_spanSingleton]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, y.2, by simp [k, Algebra.smul_def, mul_comm]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, by simp [k, Algebra.smul_def, mul_comm]⟩

/-- Assuming the pointwise `finitePlaceCompletionIntegerMatch` and `nfIdealLocalMatch`,
with full represented fibers and ideal support, the global volume of the actual extension
carriers with the admissible weights and measures is the negative normalized log ideal norm. -/
theorem finitePlaceCompletion_extended_theta {V : Type*} [Fintype V]
    (place : V ↪ HeightOneSpectrum (𝓞 K))
    (hi : ∀ i, finitePlaceCompletionIntegerMatch (nfIdealPrime K (place i)) (place i) rfl)
    (hfull : ∀ p ∈ Set.range (fun i => nfIdealPrime K (place i)),
      ∀ w, nfIdealPrime K w = p → w ∈ Set.range place)
    (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0)
    (hsupp : (↑(nfIdealSupport K I) : Set _) ⊆ Set.range place) (j : V → ℤ) :
    let p (i : V) := nfIdealPrime K (place i)
    let F (i : V) := (place i).adicCompletion K
    letI (i : V) := finitePlaceCompletionAlgebra (p i) (place i) rfl
    letI (i : V) := finitePlaceCompletionIntegerAlgebra (p i) (place i) rfl
    letI (i : V) := finitePlaceCompletionIntegerTower (p i) (place i) rfl
    letI (i : V) := finitePlaceCompletionFinite (p i) (place i) rfl
    ∀ (_ : nfIdealLocalMatch K p F place),
      letI : ∀ i, MeasurableSpace (F i) := admNFMeasFamily p F
      let A := admNFFamily p F (fun i => FractionalIdeal.count K (place i) I) j
      globalLogVolume A.admWeights (fun i => (A.admSettings i).μ)
        (fun i => (FractionalIdeal.extendedHom (F i)
          ((place i).adicCompletionIntegers K) I : Set (F i))) =
        ((-(Real.log (FractionalIdeal.absNorm I : ℝ) /
          (Module.finrank ℚ K : ℝ)) : ℝ) : EReal) := by
  intro p F h
  let (i : V) := admAr_fact (p i)
  let (i : V) := finitePlaceCompletionAlgebra (p i) (place i) rfl
  let (i : V) := finitePlaceCompletionIntegerAlgebra (p i) (place i) rfl
  let (i : V) := finitePlaceCompletionIntegerTower (p i) (place i) rfl
  let (i : V) := finitePlaceCompletionFinite (p i) (place i) rfl
  let _ : ∀ i, MeasurableSpace (F i) := admNFMeasFamily p F
  let A := admNFFamily p F (fun i => FractionalIdeal.count K (place i) I) j
  have hactual : (fun i => (A.admSettings i).hullOfUnion) =
      (fun i => (FractionalIdeal.extendedHom (F i)
        ((place i).adicCompletionIntegers K) I : Set (F i))) := by
    funext i
    change
      (admNFSetting (p i : ℕ) (F i) (FractionalIdeal.count K (place i) I) (j i)).hullOfUnion = _
    rw [admNFSetting_hull, finitePlaceCompletion_extended_carrier (p i) (place i) rfl (hi i) I hI]
  change globalLogVolume A.admWeights (fun i => (A.admSettings i).μ) _ = _
  rw [← hactual]
  exact nfIdeal_admNFFamily_theta K p F place h hfull I hI hsupp j

end

end IUT.PaperIII.Corollary312
