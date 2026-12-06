import IUT.PaperIII.Corollary312.FinitePlaceCompletionIntegers
import IUT.PaperIII.Corollary312.FinitePlaceCompletionDegree
import IUT.PaperIII.Corollary312.FinitePlaceCompletionIdealExtension
import IUT.PaperIII.Corollary312.AdmissiblePlacesSplitWitness

/-!
# Arithmetic matching in actual finite-place completions

Context: Mochizuki, *Inter-universal Teichmüller Theory III*, Proposition 3.1 (i) and (ii),
page 93, Remark 3.1.1 (ii), page 94, and Proposition 3.9 (i) and (iii), pages 115 and 117.
Pages 93, 94, 115, and 117 were read on rendered images. No source formula is formalized
here. The calculation uses the single-label identity-tower weights on raw Haar logarithms,
as in `admNFFamily`. The rational prime of each place is fixed by contraction so the
same constructed scalar action serves the integer, degree, and ideal comparisons.

The local regions are the carriers of the actual extended fractional ideals. Over full
represented fibers covering the ideal support, their weighted log-volume is the negative
normalized log ideal norm. The two completions of `ℚ(ζ₄)` over 5 give a concrete example.

## Not proved

The measure is the additive Haar measure of `admNFFamily` on each completion, on the
Borel space for the spectral norm, normalized to give its ring of integers mass one.
There is no comparison with a measure constructed in the papers. The packets of page 93
and their integral structures, the arithmetic line bundles, and the regions of the papers
are not identified with these objects. No completion is identified with a supplied field.
-/

namespace IUT.PaperIII.Corollary312

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open IUT.PaperIV.LocalFields
open scoped nonZeroDivisors

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- The ramification index in the actual completion equals the index at the global prime. -/
theorem finitePlaceCompletionMatch_ramification (p : Nat.Primes)
    (v : HeightOneSpectrum (𝓞 K)) (h : nfIdealPrime K v = p) :
    let := admAr_fact p
    let := finitePlaceCompletionAlgebra p v h
    let := finitePlaceCompletionIntegerAlgebra p v h
    let := finitePlaceCompletionIntegerTower p v h
    let := finitePlaceCompletionFinite p v h
    let := padicBridge_isLocalRing (p : ℕ) (v.adicCompletion K)
    (IsLocalRing.maximalIdeal (integralClosure ℤ_[p] (v.adicCompletion K))).ramificationIdx
      ℤ_[p] = v.asIdeal.ramificationIdx ℤ :=
  finitePlaceCompletionRamification_of_integerMatch p v h
    (finitePlaceCompletionNorm_integerMatch p v h)

/-- The actual completion has p-adic dimension equal to the global ramification and
inertia product. -/
theorem finitePlaceCompletionMatch_degree (p : Nat.Primes)
    (v : HeightOneSpectrum (𝓞 K)) (h : nfIdealPrime K v = p) :
    let := finitePlaceCompletionAlgebra p v h
    Module.finrank (admArField p) (v.adicCompletion K) =
      v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ :=
  finitePlaceCompletionDegree_of_integerMatch p v h
    (finitePlaceCompletionNorm_integerMatch p v h)

/-- The actual completions satisfy the prime, residue degree, and local dimension match. -/
theorem finitePlaceCompletionMatch_local {V : Type*} (place : V ↪ HeightOneSpectrum (𝓞 K)) :
    let p i := nfIdealPrime K (place i)
    let F i := (place i).adicCompletion K
    let := fun i => finitePlaceCompletionAlgebra (p i) (place i) rfl
    let := fun i => finitePlaceCompletionFinite (p i) (place i) rfl
    let := fun i => finitePlaceCompletionIntegerAlgebra (p i) (place i) rfl
    let := fun i => finitePlaceCompletionIntegerTower (p i) (place i) rfl
    nfIdealLocalMatch K p F place :=
  finitePlaceCompletionLocalMatch place
    (fun i => finitePlaceCompletionNorm_integerMatch (nfIdealPrime K (place i)) (place i) rfl)

/-- The local dimensions in each full represented fiber sum to the global degree. -/
theorem finitePlaceCompletionMatch_degreeSum {V : Type*} [Fintype V]
    (place : V ↪ HeightOneSpectrum (𝓞 K))
    (hfull : ∀ p ∈ Set.range (fun i => nfIdealPrime K (place i)),
      ∀ w, nfIdealPrime K w = p → w ∈ Set.range place) :
    let p i := nfIdealPrime K (place i)
    let F i := (place i).adicCompletion K
    let := fun i => finitePlaceCompletionAlgebra (p i) (place i) rfl
    admNFLocalDegreeSum p F (Module.finrank ℚ K) :=
  finitePlaceCompletionLocalDegreeSum place
    (fun i => finitePlaceCompletionNorm_integerMatch (nfIdealPrime K (place i)) (place i) rfl)
    hfull

/-- The extension carrier is the admissible region at the signed ideal exponent. -/
theorem finitePlaceCompletionMatch_carrier (p : Nat.Primes)
    (v : HeightOneSpectrum (𝓞 K)) (h : nfIdealPrime K v = p)
    (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0) :
    letI := admAr_fact p
    letI := finitePlaceCompletionAlgebra p v h
    letI := finitePlaceCompletionIntegerAlgebra p v h
    letI := finitePlaceCompletionIntegerTower p v h
    letI := finitePlaceCompletionFinite p v h
    (FractionalIdeal.extendedHom (v.adicCompletion K) (v.adicCompletionIntegers K) I :
      Set (v.adicCompletion K)) =
        admNFRegion (p : ℕ) (v.adicCompletion K) (FractionalIdeal.count K v I) :=
  finitePlaceCompletion_extended_carrier p v h
    (finitePlaceCompletionNorm_integerMatch p v h) I hI

/-- With full represented fibers and ideal support, the weighted log-volume of the
actual extension carriers is minus the log ideal norm divided by the global degree. -/
theorem finitePlaceCompletionMatch_theta {V : Type*} [Fintype V]
    (place : V ↪ HeightOneSpectrum (𝓞 K))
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
    letI : ∀ i, MeasurableSpace (F i) := admNFMeasFamily p F
    let A := admNFFamily p F (fun i => FractionalIdeal.count K (place i) I) j
    globalLogVolume A.admWeights (fun i => (A.admSettings i).μ)
      (fun i => (FractionalIdeal.extendedHom (F i)
        ((place i).adicCompletionIntegers K) I : Set (F i))) =
      ((-(Real.log (FractionalIdeal.absNorm I : ℝ) /
        (Module.finrank ℚ K : ℝ)) : ℝ) : EReal) :=
  finitePlaceCompletion_extended_theta place
    (fun i => finitePlaceCompletionNorm_integerMatch (nfIdealPrime K (place i)) (place i) rfl)
    hfull I hI hsupp j (finitePlaceCompletionMatch_local place)

/-- The extensions of `(5)` in the two actual completions of `ℚ(ζ₄)` over 5 have
weighted log-volume `−log 5` in the admissible family. -/
theorem finitePlaceCompletionMatch_splitTheta (j : Fin 2 → ℤ) :
    let p i := nfIdealPrime splitWitnessField (splitWitnessPlace i)
    let F i := (splitWitnessPlace i).adicCompletion splitWitnessField
    letI (i : Fin 2) := finitePlaceCompletionAlgebra (p i) (splitWitnessPlace i) rfl
    letI (i : Fin 2) := finitePlaceCompletionIntegerAlgebra (p i) (splitWitnessPlace i) rfl
    letI (i : Fin 2) := finitePlaceCompletionIntegerTower (p i) (splitWitnessPlace i) rfl
    letI (i : Fin 2) := finitePlaceCompletionFinite (p i) (splitWitnessPlace i) rfl
    letI : ∀ i, MeasurableSpace (F i) := admNFMeasFamily p F
    let A := admNFFamily p F (fun i =>
      FractionalIdeal.count splitWitnessField (splitWitnessPlace i) splitWitnessIdeal) j
    globalLogVolume A.admWeights (fun i => (A.admSettings i).μ)
      (fun i => (FractionalIdeal.extendedHom (F i)
        ((splitWitnessPlace i).adicCompletionIntegers splitWitnessField) splitWitnessIdeal :
          Set (F i))) = ((-Real.log 5 : ℝ) : EReal) := by
  have hfull : ∀ p ∈ Set.range (fun i => nfIdealPrime splitWitnessField (splitWitnessPlace i)),
      ∀ w, nfIdealPrime splitWitnessField w = p → w ∈ Set.range splitWitnessPlace := by
    rintro p ⟨i, rfl⟩ w hw
    exact splitWitness_fullFiber _ ⟨i, rfl⟩ w (hw.trans (splitWitness_localMatch i).1.symm)
  have hI : splitWitnessIdeal ≠ 0 := fun h =>
    (by norm_num : (5 : splitWitnessField) ≠ 0) (FractionalIdeal.spanSingleton_eq_zero_iff.mp h)
  have htheta := finitePlaceCompletionMatch_theta splitWitnessPlace hfull splitWitnessIdeal hI
    splitWitness_support j
  have hnorm : FractionalIdeal.absNorm splitWitnessIdeal = (5 : ℚ) ^ 2 := by
    rw [splitWitnessIdeal, FractionalIdeal.absNorm_span_singleton,
      show (5 : splitWitnessField) = algebraMap ℚ splitWitnessField 5 by norm_num,
      Algebra.norm_algebraMap, splitWitness_finrank]
    norm_num
  dsimp only at htheta ⊢
  rw [htheta, hnorm, splitWitness_finrank]
  push_cast
  rw [Real.log_pow]
  ring_nf

end

end IUT.PaperIII.Corollary312
