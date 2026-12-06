import IUT.PaperIII.Corollary312.AdmissiblePlacesIdealDegree
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-!
# Scalars and residues of a finite-place completion

Sources for context: Mochizuki, *Inter-universal Teichmüller Theory III*, Remark 3.1.1 (ii),
page 94, and Proposition 3.9 (iii), page 117. Both pages were read and checked against rendered
images. Page 94 uses local degrees at selected places, and page 117 adds local log-volumes with
finite nonzero support. The results here concern the number-field and local-field inputs to
the single-label identity-tower calculation, not the packets or arithmetic line bundles.

For the prime of `𝓞 ℚ` above `p`, use the inverse of Mathlib's equivalence with rational primes
so that the scalar map can use both the adic-completion finiteness theorem and the comparison
with `ℚ_[p]`. The residue map is induced by the integer embedding. Localization preserves
the residue field, and density gives a representative in the localization of each residue
class in the completion.

## Not proved

`FinitePlaceCompletionIntegers.lean` compares the adic and spectral norms and identifies the
valuation subring with the integral closure of `ℤ_[p]` in the actual completion.
`FinitePlaceCompletionMatch.lean` proves the dimension `eᵥ fᵥ` and the local data match.
`FinitePlaceCompletionIdealExtension.lean` proves the signed maximal ideal power formula
for extended nonzero fractional ideals. The packets of page 93 and their integral
structures, arithmetic line bundles, and identification of the regions and normalized
Haar log-volume with those of the papers remain open.
-/

namespace IUT.PaperIII.Corollary312

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

private abbrev completionBasePrime (p : Nat.Primes) : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p

private theorem completionBasePrime_liesOver (p : Nat.Primes) (v : HeightOneSpectrum (𝓞 K))
    (h : nfIdealPrime K v = p) : v.asIdeal.LiesOver (completionBasePrime p).asIdeal := by
  let u := completionBasePrime p
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have he : e.symm.toRingHom = algebraMap ℤ (𝓞 ℚ) := by
    ext z
    simp
  have hu : Rat.HeightOneSpectrum.natGenerator u = (p : ℕ) :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p)
  have hmap : Ideal.span {((p : ℕ) : ℤ)} = u.asIdeal.map e := by
    rw [← hu]
    exact Rat.HeightOneSpectrum.span_natGenerator u
  have hunder : u.asIdeal.under ℤ = Ideal.span {((p : ℕ) : ℤ)} := by
    rw [Ideal.under_def, ← he, hmap]
    exact Ideal.comap_symm e
  have hv := (nfIdealPrime_eq_iff_liesOver K v p).mp h
  constructor
  change u.asIdeal = v.asIdeal.under (𝓞 ℚ)
  apply (Ideal.comap_injective_of_surjective e.symm.toRingHom e.symm.surjective)
  rw [he]
  exact hunder.trans (hv.over.trans (Ideal.under_under (A := ℤ) (B := 𝓞 ℚ) v.asIdeal).symm)

variable (p : Nat.Primes) (v : HeightOneSpectrum (𝓞 K)) (h : nfIdealPrime K v = p)

private def completionOverRatMap :
    (completionBasePrime p).adicCompletion ℚ →+* v.adicCompletion K :=
  letI := completionBasePrime_liesOver p v h
  let u := completionBasePrime p
  let f := algebraMap (WithVal (u.valuation ℚ)) (WithVal (v.valuation K))
  let hf : Continuous f := (uniformContinuous_algebraMap_liesOver ℚ K u v).continuous
  (adicCompletion.equiv K v).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom f hf).comp (adicCompletion.equiv ℚ u).toRingHom)

private theorem completionOverRatMap_continuous : Continuous (completionOverRatMap p v h) := by
  have := completionBasePrime_liesOver p v h
  exact (adicCompletion.continuous_ofCompletion K v).comp
    (UniformSpace.Completion.continuous_map.comp (adicCompletion.continuous_toCompletion ℚ _))

/-- The scalar embedding of the rational p-adic field into the actual completion at `v`. -/
def finitePlaceCompletionScalarMap : admArField p →+* v.adicCompletion K :=
  (completionOverRatMap p v h).comp (Padic.adicCompletionEquiv (𝓞 ℚ) p).toRingHom

/-- The scalar embedding is continuous for the adic topology. -/
theorem finitePlaceCompletionScalarMap_continuous :
    Continuous (finitePlaceCompletionScalarMap p v h) :=
  (completionOverRatMap_continuous p v h).comp (Padic.adicCompletionEquiv (𝓞 ℚ) p).continuous

/-- The scalar embedding extends the canonical rational embedding in the completion. -/
theorem finitePlaceCompletionScalarMap_rat (q : ℚ) :
    finitePlaceCompletionScalarMap p v h (algebraMap ℚ (admArField p) q) =
      algebraMap ℚ (v.adicCompletion K) q :=
  RingHom.map_rat_algebraMap _ q

/-- The algebra on the actual completion furnished by the continuous scalar embedding. -/
abbrev finitePlaceCompletionAlgebra : Algebra (admArField p) (v.adicCompletion K) :=
  (finitePlaceCompletionScalarMap p v h).toAlgebra

/-- The completed scalar action is compatible with the original rational action. -/
theorem finitePlaceCompletionRatTower :
    let := finitePlaceCompletionAlgebra p v h
    IsScalarTower ℚ (admArField p) (v.adicCompletion K) := by
  let := finitePlaceCompletionAlgebra p v h
  exact IsScalarTower.of_algebraMap_eq fun q => (finitePlaceCompletionScalarMap_rat p v h q).symm

/-- The completed scalar action is jointly continuous. -/
theorem finitePlaceCompletionContinuousSMul :
    let := finitePlaceCompletionAlgebra p v h
    ContinuousSMul (admArField p) (v.adicCompletion K) := by
  let := finitePlaceCompletionAlgebra p v h
  exact ⟨((finitePlaceCompletionScalarMap_continuous p v h).comp continuous_fst).mul continuous_snd⟩

/-- The actual completion is finite over the rational p-adic field with this action. -/
theorem finitePlaceCompletionFinite :
    let := finitePlaceCompletionAlgebra p v h
    Module.Finite (admArField p) (v.adicCompletion K) := by
  let := finitePlaceCompletionAlgebra p v h
  let u := completionBasePrime p
  let e := Padic.adicCompletionEquiv (𝓞 ℚ) p
  let : Algebra (u.adicCompletion ℚ) (v.adicCompletion K) :=
    (completionOverRatMap p v h).toAlgebra
  have : ContinuousSMul (u.adicCompletion ℚ) (v.adicCompletion K) :=
    ⟨((completionOverRatMap_continuous p v h).comp continuous_fst).mul continuous_snd⟩
  have : IsScalarTower ℚ (u.adicCompletion ℚ) (v.adicCompletion K) :=
    IsScalarTower.of_algebraMap_eq fun q =>
      (RingHom.map_rat_algebraMap (completionOverRatMap p v h) q).symm
  have : Module.Finite (u.adicCompletion ℚ) (v.adicCompletion K) := inferInstance
  let : Algebra (u.adicCompletion ℚ) (admArField p) := e.symm.toRingHom.toAlgebra
  have : IsScalarTower (u.adicCompletion ℚ) (admArField p) (v.adicCompletion K) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change completionOverRatMap p v h x = completionOverRatMap p v h (e (e.symm x))
      rw [e.apply_symm_apply]
  exact Module.Finite.of_restrictScalars_finite (u.adicCompletion ℚ) _ _

/-- Restriction of the scalar embedding to p-adic integers. -/
abbrev finitePlaceCompletionIntegerAlgebra :
    Algebra (@PadicInt (p : ℕ) (admAr_fact p)) (v.adicCompletion K) :=
  ((finitePlaceCompletionScalarMap p v h).comp
    (algebraMap (@PadicInt (p : ℕ) (admAr_fact p)) (admArField p))).toAlgebra

/-- The p-adic integer action is the restriction of the p-adic field action. -/
theorem finitePlaceCompletionIntegerTower :
    let := finitePlaceCompletionAlgebra p v h
    let := finitePlaceCompletionIntegerAlgebra p v h
    IsScalarTower (@PadicInt (p : ℕ) (admAr_fact p)) (admArField p) (v.adicCompletion K) := by
  let := finitePlaceCompletionAlgebra p v h
  let := finitePlaceCompletionIntegerAlgebra p v h
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The integer-ring identification assumed by
`finitePlaceCompletionResidueDegree_of_integerMatch` and proved by
`finitePlaceCompletionNorm_integerMatch` in `FinitePlaceCompletionIntegers.lean`.
It supplies the residue-degree comparison for `nfIdealLocalMatch` on actual completions.
It is equality inside the actual completion, not merely an isomorphism of fraction fields.
No assertion about the papers' objects is assumed by the scalar or residue results. -/
def finitePlaceCompletionIntegerMatch : Prop :=
  letI := admAr_fact p
  letI := finitePlaceCompletionIntegerAlgebra p v h
  (v.adicCompletionIntegers K : Set (v.adicCompletion K)) =
    (integralClosure ℤ_[p] (v.adicCompletion K) : Set (v.adicCompletion K))

/-- Reduction of the valuation subring of the completion agrees with reduction at the
global prime. The equivalence is induced by the original integer embedding. -/
def finitePlaceCompletionResidueEquiv :
    (𝓞 K ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) := by
  let S := v.valuationSubringAtPrime K
  let T := v.adicCompletionIntegers K
  let j : S →+* T :=
    ((algebraMap K (v.adicCompletion K)).comp S.subtype).codRestrict T fun x => by
      change Valued.v ((x : K) : v.adicCompletion K) ≤ 1
      rw [valuedAdicCompletion_eq_valuation']
      exact v.valuationSubringAtPrime_le_valuation x.2
  let r := (IsLocalRing.residue T).comp j
  have hker : RingHom.ker r = IsLocalRing.maximalIdeal S := by
    have hsrc : ∀ x : v.valuationSubringAtPrime K,
        v.valuation K x < 1 ↔ x ∈ IsLocalRing.maximalIdeal (v.valuationSubringAtPrime K) := by
      rw [v.valuationSubringAtPrime_eq_valuationSubring (K := K)]
      exact fun _ => (Valuation.mem_maximalIdeal_iff K (v.valuation K)).symm
    ext x
    rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]
    refine (Valuation.mem_maximalIdeal_iff _ (adicCompletion.valuation K v)).trans ?_
    change Valued.v ((x : K) : v.adicCompletion K) < 1 ↔ x ∈ IsLocalRing.maximalIdeal S
    rw [valuedAdicCompletion_eq_valuation']
    exact hsrc x
  have hsurj : Function.Surjective r := by
    intro q
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective q
    let B : Set (v.adicCompletion K) := Metric.ball (y : v.adicCompletion K) 1
    obtain ⟨x, hx⟩ := (v.denseRange_algebraMap K).exists_mem_open
      (Metric.isOpen_ball (x := (y : v.adicCompletion K)) (ε := 1))
      (show B.Nonempty from ⟨y, Metric.mem_ball_self zero_lt_one⟩)
    have hxy : Valued.v ((x : v.adicCompletion K) - (y : v.adicCompletion K)) < 1 := by
      apply Valued.toNormedField.norm_lt_one_iff.mp
      simpa [B, Metric.mem_ball, dist_eq_norm, algebraMap_adicCompletion] using hx
    have hxv := (Valued.v (R := v.adicCompletion K)).map_add_le hxy.le y.2
    rw [sub_add_cancel, valuedAdicCompletion_eq_valuation'] at hxv
    have hxS : x ∈ S := by
      change x ∈ v.valuationSubringAtPrime K
      rw [v.valuationSubringAtPrime_eq_valuationSubring (K := K)]
      exact hxv
    refine ⟨⟨x, hxS⟩, ?_⟩
    change IsLocalRing.residue T (j ⟨x, hxS⟩) = IsLocalRing.residue T y
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact (Valuation.mem_maximalIdeal_iff (v.adicCompletion K) Valued.v).mpr hxy
  haveI : v.asIdeal.IsPrime := v.isPrime
  exact (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal S).toRingEquiv.trans
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj))

/-- The residue equivalence sends a global integer class to the class of its image. -/
theorem finitePlaceCompletionResidueEquiv_mk (x : 𝓞 K) :
    finitePlaceCompletionResidueEquiv v (Ideal.Quotient.mk v.asIdeal x) =
      IsLocalRing.residue (v.adicCompletionIntegers K) (algebraMap (𝓞 K) _ x) := rfl

include h in
/-- The residue field of the actual completion has `p ^ fᵥ` elements. -/
theorem finitePlaceCompletionResidueCard :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) =
      (p : ℕ) ^ v.asIdeal.inertiaDeg ℤ := by
  rw [← Nat.card_congr (finitePlaceCompletionResidueEquiv v).toEquiv]
  rw [← Ideal.absNorm_eq_natCard, nfIdeal_prime_absNorm, h]

/-- Assuming the integer-ring identification, the residue-degree component of
`nfIdealLocalMatch` follows from the residue cardinality and injectivity of powers of `p`. -/
theorem finitePlaceCompletionResidueDegree_of_integerMatch
    (hi : finitePlaceCompletionIntegerMatch p v h) :
    let := admAr_fact p
    let := finitePlaceCompletionAlgebra p v h
    let := finitePlaceCompletionIntegerAlgebra p v h
    let := finitePlaceCompletionIntegerTower p v h
    let := finitePlaceCompletionFinite p v h
    IUT.PaperIV.LocalFields.unitVolResidueDegree (p : ℕ) (v.adicCompletion K) =
      v.asIdeal.inertiaDeg ℤ := by
  let := admAr_fact p
  let := finitePlaceCompletionAlgebra p v h
  let := finitePlaceCompletionIntegerAlgebra p v h
  have := finitePlaceCompletionIntegerTower p v h
  have := finitePlaceCompletionFinite p v h
  let T := v.adicCompletionIntegers K
  let R := integralClosure ℤ_[p] (v.adicCompletion K)
  have := IUT.PaperIV.LocalFields.padicBridge_isLocalRing (p : ℕ) (v.adicCompletion K)
  have := IUT.PaperIV.LocalFields.padicBridge_maximalIdeal_liesOver (p : ℕ) (v.adicCompletion K)
  have he : T.toSubring = R.toSubring := SetLike.coe_injective hi
  let e : T ≃+* R := RingEquiv.subringCongr he
  have hR := IUT.PaperIV.LocalFields.unitVol_card_residueField (p : ℕ) (v.adicCompletion K)
    (IsLocalRing.maximalIdeal R)
  exact Nat.pow_right_injective p.2.two_le (hR.symm.trans
    ((Nat.card_congr (IsLocalRing.ResidueField.mapEquiv e).symm.toEquiv).trans
      (finitePlaceCompletionResidueCard p v h)))

end

end IUT.PaperIII.Corollary312
