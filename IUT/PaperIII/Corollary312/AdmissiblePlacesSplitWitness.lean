import IUT.PaperIII.Corollary312.AdmissiblePlacesIdealDegree
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# A split finite-place witness at 5

Source context: Mochizuki, *Inter-universal Teichmüller Theory III*, Remark 3.1.1 (ii),
page 94, and Proposition 3.9 (i) and (iii), pages 115 and 117. Pages read and checked
against rendered images: 94, 115 and 117.

This is a model test for the single-label identity-tower weights. The whole fiber of
`ℚ(ζ₄)` over `(5)` has two primes, and both have ramification index and inertia degree one.
We supply `ℚ_5` at both indices, prove the numerical matching and coverage conditions, and
evaluate the theta log-volume for the principal fractional ideal `(5)`. A finite enumeration
of the fiber suffices because the weights and the value do not depend on an ordering.

## Not proved

No supplied field is identified with a completion of the number field, and no supplied
local region is identified with the extension of the ideal to a completion.
`finitePlaceCompletionMatch_splitTheta` in `FinitePlaceCompletionMatch.lean` gives the
separate instance using the two actual completions and their extended ideal carriers.
The packets of page 93 and their integral structures, arithmetic line bundles, and the
archimedean terms are not constructed. No identification of the regions or normalized
Haar log-volume with those of the papers is made.
-/

namespace IUT.PaperIII.Corollary312

open NumberField IsDedekindDomain IUT.PaperIV.LocalFields
open scoped nonZeroDivisors

noncomputable section

/-- The quadratic cyclotomic field for the split witness. -/
abbrev splitWitnessField := CyclotomicField 4 ℚ

/-- The rational prime used at both indices. -/
abbrev splitWitnessPrime : Nat.Primes := ⟨5, by decide⟩

/-- The ideal `(5)` of the rational integers. -/
abbrev splitWitnessBaseIdeal : Ideal ℤ := Ideal.span {(5 : ℤ)}

/-- The entire fiber of prime ideals of the integer ring over `(5)`. -/
abbrev splitWitnessFiber := splitWitnessBaseIdeal.primesOver (𝓞 splitWitnessField)

/-- The cyclotomic field has rational degree two. -/
theorem splitWitness_finrank : Module.finrank ℚ splitWitnessField = 2 := by
  have : IsCyclotomicExtension {4} ℚ splitWitnessField :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [IsCyclotomicExtension.Rat.finrank 4]
  decide

/-- The rational prime ideal used to form the fiber is maximal. -/
private theorem splitWitness_baseMaximal : splitWitnessBaseIdeal.IsMaximal := by
  have : Fact (Nat.Prime 5) := admAr_fact splitWitnessPrime
  exact Int.ideal_span_isMaximal_of_prime 5

/-- Every prime in the fiber over `(5)` has ramification index and inertia degree one. -/
theorem splitWitness_fiber_ef (v : splitWitnessFiber) :
    v.1.ramificationIdx ℤ = 1 ∧ v.1.inertiaDeg ℤ = 1 := by
  have : Fact (Nat.Prime 5) := admAr_fact splitWitnessPrime
  have : IsCyclotomicExtension {4} ℚ splitWitnessField :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have : v.1.IsPrime := v.2.1
  have : v.1.LiesOver (Ideal.span {((5 : ℕ) : ℤ)}) := v.2.2
  have h : ¬ (5 : ℕ) ∣ 4 := by decide
  refine ⟨IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd 5 _ v.1 h, ?_⟩
  rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd 5 splitWitnessField v.1 h,
    show ((5 : ℕ) : ZMod 4) = 1 by decide, orderOf_one]

/-- The full fiber contains exactly two distinct primes. -/
theorem splitWitness_fiber_card : Nat.card splitWitnessFiber = 2 := by
  classical
  have := splitWitness_baseMaximal
  rw [Nat.card_eq_fintype_card]
  calc
    Fintype.card splitWitnessFiber =
        ∑ v : splitWitnessFiber, v.1.ramificationIdx ℤ * v.1.inertiaDeg ℤ := by
      simp [splitWitness_fiber_ef]
    _ = 2 := (nfIdeal_sum_ramification_inertia splitWitnessField splitWitnessPrime).trans
      splitWitness_finrank

/-- An enumeration of the entire fiber, without choosing distinguished generators. -/
private def splitWitness_fiberIndex : Fin 2 ≃ splitWitnessFiber := by
  letI := splitWitness_baseMaximal
  exact (Fintype.equivFinOfCardEq
    ((Nat.card_eq_fintype_card (α := splitWitnessFiber)).symm.trans
      splitWitness_fiber_card)).symm

/-- The two distinct finite places used in the family. -/
def splitWitnessPlace : Fin 2 ↪ HeightOneSpectrum (𝓞 splitWitnessField) where
  toFun i := ⟨(splitWitness_fiberIndex i).1, (splitWitness_fiberIndex i).2.1,
    Ideal.ne_bot_of_mem_primesOver (p := splitWitnessBaseIdeal)
      (by simp [splitWitnessBaseIdeal]) (splitWitness_fiberIndex i).2⟩
  inj' _ _ h := splitWitness_fiberIndex.injective
    (Subtype.ext (congrArg HeightOneSpectrum.asIdeal h))

/-- Both supplied fields are the base p-adic field at 5. -/
abbrev splitWitnessLocal (_ : Fin 2) := admArField splitWitnessPrime

/-- The base field has residue degree one by reduction of the p-adic integers. -/
theorem splitWitness_residueDegree :
    haveI : Fact (Nat.Prime 5) := admAr_fact splitWitnessPrime
    unitVolResidueDegree 5 ℚ_[5] = 1 := by
  have : Fact (Nat.Prime 5) := admAr_fact splitWitnessPrime
  have := padicBridge_isLocalRing 5 ℚ_[5]
  let M := IsLocalRing.maximalIdeal (integralClosure ℤ_[5] ℚ_[5])
  have : M.IsPrime := (IsLocalRing.maximalIdeal.isMaximal _).isPrime
  have : M.LiesOver (IsLocalRing.maximalIdeal ℤ_[5]) :=
    padicBridge_maximalIdeal_liesOver 5 ℚ_[5]
  let e := IsIntegralClosure.equiv ℤ_[5] (integralClosure ℤ_[5] ℚ_[5]) ℚ_[5] ℤ_[5]
  let e' : (integralClosure ℤ_[5] ℚ_[5] ⧸ M) ≃+* ZMod 5 :=
    (IsLocalRing.ResidueField.mapEquiv e.toRingEquiv).trans PadicInt.residueField
  apply (Nat.pow_right_inj (by decide : 1 < 5)).mp
  rw [← unitVol_card_residueField 5 ℚ_[5] M, Nat.card_congr e'.toEquiv, Nat.card_zmod,
    pow_one]

/-- Both supplied fields match the prime, inertia degree and local dimension numerically. -/
theorem splitWitness_localMatch :
    nfIdealLocalMatch splitWitnessField (fun _ => splitWitnessPrime) splitWitnessLocal
      splitWitnessPlace := by
  intro i
  refine ⟨((nfIdealPrime_eq_iff_liesOver _ _ _).mpr (splitWitness_fiberIndex i).2.2).symm,
    splitWitness_residueDegree.trans (splitWitness_fiber_ef (splitWitness_fiberIndex i)).2.symm,
    ?_⟩
  change Module.finrank (admArField splitWitnessPrime) (admArField splitWitnessPrime) =
    (splitWitness_fiberIndex i).1.ramificationIdx ℤ * (splitWitness_fiberIndex i).1.inertiaDeg ℤ
  rw [(splitWitness_fiber_ef (splitWitness_fiberIndex i)).1,
    (splitWitness_fiber_ef (splitWitness_fiberIndex i)).2, one_mul]
  exact Module.finrank_self _

/-- Every prime of the global field over the represented rational prime is indexed. -/
theorem splitWitness_fullFiber :
    ∀ p ∈ Set.range (fun _ : Fin 2 => splitWitnessPrime), ∀ w,
      nfIdealPrime splitWitnessField w = p → w ∈ Set.range splitWitnessPlace := by
  rintro p ⟨i, rfl⟩ w hw
  let v : splitWitnessFiber := ⟨w.asIdeal, w.isPrime,
    (nfIdealPrime_eq_iff_liesOver _ _ _).mp hw⟩
  refine ⟨splitWitness_fiberIndex.symm v, HeightOneSpectrum.ext ?_⟩
  change (splitWitness_fiberIndex (splitWitness_fiberIndex.symm v)).1 = v.1
  rw [Equiv.apply_symm_apply]

/-- The local degree sum for the supplied fields is two. -/
theorem splitWitness_degreeSum :
    admNFLocalDegreeSum (fun _ => splitWitnessPrime) splitWitnessLocal 2 := by
  simpa only [splitWitness_finrank] using
    nfIdeal_admNFLocalDegreeSum _ _ _ _ splitWitness_localMatch splitWitness_fullFiber

/-- The principal fractional ideal generated by 5 in the global field. -/
def splitWitnessIdeal : FractionalIdeal (𝓞 splitWitnessField)⁰ splitWitnessField :=
  FractionalIdeal.spanSingleton _ 5

/-- The fractional ideal used in the witness is nonzero. -/
private theorem splitWitness_ideal_ne_zero : splitWitnessIdeal ≠ 0 := by
  exact fun h => (by norm_num : (5 : splitWitnessField) ≠ 0)
    (FractionalIdeal.spanSingleton_eq_zero_iff.mp h)

/-- Every prime in the support of `(5)` is indexed by the supplied family. -/
theorem splitWitness_support :
    (↑(nfIdealSupport splitWitnessField splitWitnessIdeal) : Set _) ⊆
      Set.range splitWitnessPlace := by
  classical
  intro w hw
  have := splitWitness_baseMaximal
  have hJ : splitWitnessBaseIdeal.map (algebraMap ℤ (𝓞 splitWitnessField)) =
      Ideal.span {(5 : 𝓞 splitWitnessField)} := by
    simp [splitWitnessBaseIdeal, Ideal.map_span]
  let J := splitWitnessBaseIdeal.map (algebraMap ℤ (𝓞 splitWitnessField))
  have hIJ : (J : FractionalIdeal (𝓞 splitWitnessField)⁰ splitWitnessField) =
      splitWitnessIdeal := by
    dsimp only [J]
    rw [hJ, FractionalIdeal.coeIdeal_span_singleton, splitWitnessIdeal, map_ofNat]
  have hJ0 : J ≠ 0 := by
    intro h
    apply splitWitness_ideal_ne_zero
    simpa [h] using hIJ.symm
  have hcount := (nfIdeal_mem_support _ _ w).mp hw
  rw [← hIJ, FractionalIdeal.count_coeIdeal _ _ hJ0, Nat.cast_ne_zero] at hcount
  have hdiv : w.asIdeal ∣ J :=
    (Associates.count_ne_zero_iff_dvd hJ0 w.irreducible).mp hcount
  have hover := (Ideal.liesOver_iff_dvd_map w.isPrime.ne_top).mpr hdiv
  exact splitWitness_fullFiber _ ⟨0, rfl⟩ w
    ((nfIdealPrime_eq_iff_liesOver _ _ _).mpr hover)

/-- The theta log-volume of the supplied two-place family for `(5)` is `−log 5`. -/
theorem splitWitness_theta (j : Fin 2 → ℤ) :
    letI : ∀ i, MeasurableSpace (splitWitnessLocal i) :=
      admNFMeasFamily (fun _ => splitWitnessPrime) splitWitnessLocal
    let A := admNFFamily (fun _ => splitWitnessPrime) splitWitnessLocal
      (fun i => FractionalIdeal.count splitWitnessField (splitWitnessPlace i) splitWitnessIdeal) j
    globalThetaLogVolume A.admSettings A.admWeights = ((-Real.log 5 : ℝ) : EReal) := by
  dsimp only
  rw [nfIdeal_admNFFamily_theta _ _ _ _ splitWitness_localMatch splitWitness_fullFiber _
    splitWitness_ideal_ne_zero splitWitness_support j]
  have hnorm : FractionalIdeal.absNorm splitWitnessIdeal = (5 : ℚ) ^ 2 := by
    rw [splitWitnessIdeal, FractionalIdeal.absNorm_span_singleton,
      show (5 : splitWitnessField) = algebraMap ℚ splitWitnessField 5 by norm_num,
      Algebra.norm_algebraMap, splitWitness_finrank]
    norm_num
  rw [hnorm, splitWitness_finrank]
  push_cast
  rw [Real.log_pow]
  ring_nf

end

end IUT.PaperIII.Corollary312
