import IUT.PaperIII.Corollary312.AdmissiblePlacesNumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm

/-!
# Finite-place degrees of number-field fractional ideals

Sources: Mochizuki, *Inter-universal Teichmüller Theory III*, Remark 3.1.1 (ii), page 94,
and Proposition 3.9 (i) and (iii), pages 115 and 117. All three pages were read and their
formulas checked against rendered images.

This is a model test. Page 94 supplies the context for the weights, page 115 for the local
normalization, and page 117 for the finite sum and degree comparison. We use the single-label
identity-tower setting of `admNFFamily`, with weights on raw local Haar logarithms. The
positive degree convention is `log N(I) / [K : ℚ]`; its negative is the theta log-volume of
the supplied family. This is not an identification with the arithmetic line bundle on page 117.

The arithmetic uses no completions. A finite index type can contain an entire fiber over a
rational prime, since its map to rational primes need not be injective. The map to the primes
of `𝓞 K` must be injective to prevent double counting. For the normalized degree it suffices
to cover the ideal support. For the theta-volume weights all represented fibers must be full.

## Not proved

The general comparison still assumes the matches for supplied fields.
`splitWitness_localMatch` proves them for two supplied copies of the base field at 5.
For actual completions, `FinitePlaceCompletionMatch.lean` proves the local data match and
uses the normalized additive Haar measures of `admNFFamily`.
`FinitePlaceCompletionIdealExtension.lean` gives the signed maximal ideal power formula
for extended nonzero fractional ideals. Regions other than powers of maximal ideals,
labels, processions, and archimedean places are not included. The packets of page 93
and their integral structures, arithmetic line bundles, and identification of the regions
and normalized Haar log-volume with those of the papers remain open.
-/

namespace IUT.PaperIII.Corollary312

open IsDedekindDomain NumberField
open IUT.PaperIV.LocalFields
open scoped nonZeroDivisors

noncomputable section

variable (K : Type*) [Field K]

/-- The rational prime below a nonzero prime of the integers of `K`. -/
def nfIdealPrime (v : HeightOneSpectrum (𝓞 K)) : Nat.Primes :=
  ⟨(v.asIdeal.under ℤ).absNorm, by
    rw [Int.prime_absNorm, Ideal.prime_iff_isPrime (Ideal.under_ne_bot ℤ v.ne_bot)]
    exact Ideal.IsPrime.under ℤ v.asIdeal⟩

/-- The rational prime identifies the fiber of the contraction map. -/
theorem nfIdealPrime_eq_iff_liesOver (v : HeightOneSpectrum (𝓞 K)) (p : Nat.Primes) :
    nfIdealPrime K v = p ↔ v.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) := by
  constructor
  · rintro rfl
    exact ⟨Int.ideal_span_absNorm_eq_self _⟩
  · intro h
    apply Subtype.ext
    change (v.asIdeal.under ℤ).absNorm = (p : ℕ)
    rw [← h.over]
    simp

variable [NumberField K]

/-- The fundamental degree identity, summed over the whole fiber above `(p)`. -/
theorem nfIdeal_sum_ramification_inertia (p : Nat.Primes) :
    let P : Ideal ℤ := Ideal.span {((p : ℕ) : ℤ)}
    haveI : P.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp p.2)
    haveI : P.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot P
      (by simpa [P, Ideal.span_singleton_eq_bot] using p.2.ne_zero)
    ∑ v : P.primesOver (𝓞 K), v.1.ramificationIdx ℤ * v.1.inertiaDeg ℤ =
      Module.finrank ℚ K := by
  intro P
  have : P.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp p.2)
  have : P.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot P
    (by simpa [P, Ideal.span_singleton_eq_bot] using p.2.ne_zero)
  rw [Ideal.sum_ramification_inertia_eq_finrank, RingOfIntegers.rank]

/-- The absolute norm of a nonzero prime ideal is its rational prime to its inertia degree. -/
theorem nfIdeal_prime_absNorm (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.absNorm = (nfIdealPrime K v : ℕ) ^ v.asIdeal.inertiaDeg ℤ := by
  have := (nfIdealPrime_eq_iff_liesOver K v _).mp rfl
  exact (Ideal.pow_inertiaDeg (nfIdealPrime K v : ℕ) v.asIdeal).symm

/-- The finite support of the integer exponents of a fractional ideal. -/
def nfIdealSupport (I : FractionalIdeal (𝓞 K)⁰ K) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (FractionalIdeal.finite_factors I).toFinset

/-- Membership in the support means that the prime exponent is nonzero. -/
theorem nfIdeal_mem_support (I : FractionalIdeal (𝓞 K)⁰ K) (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ nfIdealSupport K I ↔ FractionalIdeal.count K v I ≠ 0 :=
  (FractionalIdeal.finite_factors I).mem_toFinset

/-- The real logarithm of the absolute norm, including negative fractional-ideal exponents. -/
theorem nfIdeal_log_absNorm (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0) :
    Real.log (FractionalIdeal.absNorm I : ℝ) =
      ∑ v ∈ nfIdealSupport K I, (v.asIdeal.inertiaDeg ℤ : ℝ) *
        (FractionalIdeal.count K v I : ℝ) * Real.log (nfIdealPrime K v : ℕ) := by
  classical
  have hfac : (∏ v ∈ nfIdealSupport K I,
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ FractionalIdeal.count K v I) = I := by
    conv_rhs => rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hI]
    symm
    apply finprod_eq_finsetProd_of_mulSupport_subset
    intro v hv
    apply (nfIdeal_mem_support K I v).2
    intro h
    exact hv (by simp [h])
  let N := (algebraMap ℚ ℝ).toMonoidWithZeroHom.comp
    (FractionalIdeal.absNorm : FractionalIdeal (𝓞 K)⁰ K →*₀ ℚ)
  have hN (v : HeightOneSpectrum (𝓞 K)) :
      N (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) =
        ((nfIdealPrime K v : ℕ) : ℝ) ^ v.asIdeal.inertiaDeg ℤ := by
    change ((FractionalIdeal.absNorm (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) = _
    rw [FractionalIdeal.coeIdeal_absNorm, nfIdeal_prime_absNorm]
    push_cast
    rfl
  calc
    Real.log (FractionalIdeal.absNorm I : ℝ) = Real.log (N I) := rfl
    _ = Real.log (∏ v ∈ nfIdealSupport K I,
        (((nfIdealPrime K v : ℕ) : ℝ) ^ v.asIdeal.inertiaDeg ℤ) ^
          FractionalIdeal.count K v I) := by
      conv_lhs => rw [← hfac, map_prod]
      congr 1
      exact Finset.prod_congr rfl (fun v _ => by rw [map_zpow₀, hN])
    _ = _ := by
      rw [Real.log_prod (fun v _ => zpow_ne_zero _ (pow_ne_zero _
        (by exact_mod_cast (nfIdealPrime K v).2.ne_zero)))]
      apply Finset.sum_congr rfl
      intro v _
      rw [Real.log_zpow, Real.log_pow]
      ring

/-- Over `ℚ`, the principal fractional ideal `(p)` has log norm `+log p`. -/
theorem nfIdeal_log_absNorm_rat_prime (p : Nat.Primes) :
    Real.log (FractionalIdeal.absNorm
      (FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ ((p : ℕ) : ℚ)) : ℝ) = Real.log (p : ℕ) := by
  rw [FractionalIdeal.absNorm_span_singleton, Algebra.norm_self]
  simp

section LocalFamily

variable {V : Type*} (prime : V → Nat.Primes) (L : V → Type*)
  [∀ v, Field (L v)] [∀ v, Algebra (admArField (prime v)) (L v)]
  [∀ v, FiniteDimensional (admArField (prime v)) (L v)]
  [∀ v, Algebra (@PadicInt (prime v : ℕ) (admAr_fact (prime v))) (L v)]
  [∀ v, IsScalarTower (@PadicInt (prime v : ℕ) (admAr_fact (prime v)))
    (admArField (prime v)) (L v)]
  (place : V ↪ HeightOneSpectrum (𝓞 K))

/-- An assumed match of the supplied fields with finite-place data: residue characteristic,
residue degree and dimension over `ℚ_p`. These are the numerical data of the local fields
in the single-label identity-tower reading of IUT III, page 94.
`finitePlaceCompletionMatch_local` proves this match for the actual completions with the
constructed scalar structures, not for arbitrary supplied fields. -/
def nfIdealLocalMatch : Prop :=
  letI (v : V) := admAr_fact (prime v)
  ∀ v, prime v = nfIdealPrime K (place v) ∧
    unitVolResidueDegree (prime v : ℕ) (L v) = (place v).asIdeal.inertiaDeg ℤ ∧
    Module.finrank (admArField (prime v)) (L v) =
      (place v).asIdeal.ramificationIdx ℤ * (place v).asIdeal.inertiaDeg ℤ

variable [Fintype V]

/-- Matching local dimensions and full represented fibers give the consumer's degree sum. -/
theorem nfIdeal_admNFLocalDegreeSum (h : nfIdealLocalMatch K prime L place)
    (hfull : ∀ p ∈ Set.range prime, ∀ w, nfIdealPrime K w = p → w ∈ Set.range place) :
    admNFLocalDegreeSum prime L (Module.finrank ℚ K) := by
  classical
  intro p hp
  let P : Ideal ℤ := Ideal.span {((p : ℕ) : ℤ)}
  have : P.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp p.2)
  have hP : P ≠ ⊥ := by simpa [P, Ideal.span_singleton_eq_bot] using p.2.ne_zero
  have : P.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot P hP
  change ∑ v ∈ Finset.univ.filter (fun v => prime v = p),
      Module.finrank (admArField (prime v)) (L v) = _
  rw [← nfIdeal_sum_ramification_inertia K p]
  refine Finset.sum_bij (fun v hv => (⟨(place v).asIdeal, (place v).isPrime,
    (nfIdealPrime_eq_iff_liesOver K (place v) p).mp
      ((h v).1.symm.trans (Finset.mem_filter.mp hv).2)⟩ : P.primesOver (𝓞 K))) ?_ ?_ ?_ ?_
  · simp
  · intro v _ w _ hvw
    exact place.injective (HeightOneSpectrum.ext (congrArg Subtype.val hvw))
  · intro q _
    let w : HeightOneSpectrum (𝓞 K) := ⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver hP q.2⟩
    have hw := (nfIdealPrime_eq_iff_liesOver K w p).mpr q.2.2
    obtain ⟨v, hv⟩ := hfull p hp w hw
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h v).1.trans (hv ▸ hw)⟩,
      Subtype.ext (congrArg HeightOneSpectrum.asIdeal hv)⟩
  · intro v _
    exact (h v).2.2

/-- Matching residue degrees and covering the ideal support give the normalized model degree. -/
theorem nfIdeal_admNFDegree (h : nfIdealLocalMatch K prime L place)
    (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0)
    (hsupp : (↑(nfIdealSupport K I) : Set _) ⊆ Set.range place) :
    admNFDegree prime L (Module.finrank ℚ K) (fun v => FractionalIdeal.count K (place v) I) =
      Real.log (FractionalIdeal.absNorm I : ℝ) / (Module.finrank ℚ K : ℝ) := by
  classical
  let _ (v : V) := admAr_fact (prime v)
  rw [admNFDegree, nfIdeal_log_absNorm K I hI, div_eq_mul_inv, mul_comm _ (_⁻¹)]
  congr 1
  calc
    _ = ∑ v ∈ Finset.univ.filter (fun v => place v ∈ nfIdealSupport K I),
        (unitVolResidueDegree (prime v : ℕ) (L v) : ℝ) *
          (FractionalIdeal.count K (place v) I : ℝ) * Real.log (prime v : ℕ) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro v _ hv
      have hzero : FractionalIdeal.count K (place v) I = 0 := by
        simpa [nfIdeal_mem_support] using hv
      simp [hzero]
    _ = _ := by
      refine Finset.sum_bij (fun v _ => place v) (fun _ hv => (Finset.mem_filter.mp hv).2)
        (fun _ _ _ _ hv => place.injective hv) ?_ ?_
      · intro w hw
        obtain ⟨v, rfl⟩ := hsupp hw
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
      · intro v _
        rw [(h v).2.1]
        exact congrArg (fun p : Nat.Primes => _ * Real.log (p : ℕ)) (h v).1

/-- With full represented fibers and ideal support, the theta log-volume is minus the
normalized real log norm in the supplied family. -/
theorem nfIdeal_admNFFamily_theta (h : nfIdealLocalMatch K prime L place)
    (hfull : ∀ p ∈ Set.range prime, ∀ w, nfIdealPrime K w = p → w ∈ Set.range place)
    (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0)
    (hsupp : (↑(nfIdealSupport K I) : Set _) ⊆ Set.range place) (j : V → ℤ) :
    letI : ∀ v, MeasurableSpace (L v) := admNFMeasFamily prime L
    let A := admNFFamily prime L (fun v => FractionalIdeal.count K (place v) I) j
    globalThetaLogVolume A.admSettings A.admWeights =
      ((-(Real.log (FractionalIdeal.absNorm I : ℝ) / (Module.finrank ℚ K : ℝ)) : ℝ) : EReal) := by
  let _ : ∀ v, MeasurableSpace (L v) := admNFMeasFamily prime L
  dsimp only
  rw [admNFFamily_theta prime L (nfIdeal_admNFLocalDegreeSum K prime L place h hfull),
    nfIdeal_admNFDegree K prime L place h I hI hsupp]

end LocalFamily

end

end IUT.PaperIII.Corollary312
