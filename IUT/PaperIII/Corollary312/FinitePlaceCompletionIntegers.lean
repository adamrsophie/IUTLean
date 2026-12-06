import IUT.PaperIII.Corollary312.FinitePlaceCompletionBridge
import IUT.PaperIV.LocalFields.Bridge

/-!
# The normalized norm and integers of a finite-place completion

Context: Mochizuki, *Inter-universal Teichmüller Theory III*, Remark 3.1.1 (ii), page 94,
and Proposition 3.9 (iii), page 117. Both pages were read on rendered images. They give
the local-degree weights and the finite-support sum of local log-volumes. No formula
from those pages is asserted here.

The native adic norm on the actual completion need not restrict to the usual norm on
`ℚ_[p]`. Raise it to the positive power that sends the norm of `p` to `1/p`. Integer
casts are dense in `ℤ_[p]`, so continuity gives the raw norm bound on its image and
multiplicativity gives equality for units. The decomposition into powers of `p` and
units then proves the restriction identity. Spectral-norm uniqueness identifies the
rescaled norm, and its unit ball gives the integer ring and the residue degree.

## Not proved

The degree over `ℚ_[p]` and the extension of fractional ideals are not computed.
No source packet, arithmetic line bundle or log-volume is identified.
-/

namespace IUT.PaperIII.Corollary312

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

noncomputable section

variable {K : Type*} [Field K] [NumberField K]
variable (p : Nat.Primes) (v : HeightOneSpectrum (𝓞 K)) (h : nfIdealPrime K v = p)

/-- The rational prime remains nonzero under the completion embedding. -/
private theorem completionIntegers_norm_prime_pos :
    0 < ‖((p : ℕ) : v.adicCompletion K)‖ := by
  rw [← map_natCast (algebraMap K (v.adicCompletion K)), norm_pos_iff]
  exact (map_ne_zero (algebraMap K (v.adicCompletion K))).2
    (Nat.cast_ne_zero.mpr p.2.ne_zero)

include h in
/-- A rational prime below the given place has adic norm strictly below one. -/
private theorem completionIntegers_norm_prime_lt_one :
    ‖((p : ℕ) : v.adicCompletion K)‖ < 1 := by
  have hv := (nfIdealPrime_eq_iff_liesOver K v p).mp h
  have hm : ((p : ℕ) : ℤ) ∈ v.asIdeal.under ℤ := by
    rw [← hv.over]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hm' : ((p : ℕ) : 𝓞 K) ∈ v.asIdeal := by
    simpa only [Ideal.under_def, Ideal.mem_comap, map_natCast] using hm
  simpa only [NumberField.FinitePlace.embedding_apply, ← algebraMap_adicCompletion, map_natCast]
    using (NumberField.FinitePlace.norm_lt_one_iff_mem K v _).2 hm'

/-- The exponent sending the raw adic norm of `p` to `1/p` at a place above `p`. -/
def finitePlaceCompletionNormScale : ℝ :=
  -Real.log (p : ℝ) / Real.log ‖((p : ℕ) : v.adicCompletion K)‖

include h in
/-- The rescaling exponent is positive at a place above `p`. -/
theorem finitePlaceCompletionNormScale_pos : 0 < finitePlaceCompletionNormScale p v := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast p.2.one_lt
  have hv := Real.log_neg (completionIntegers_norm_prime_pos p v)
    (completionIntegers_norm_prime_lt_one p v h)
  exact div_pos_of_neg_of_neg (neg_neg_of_pos (Real.log_pos hp)) hv

include h in
/-- The normalized norm sends the rational prime to its reciprocal. -/
private theorem completionIntegers_norm_prime_rpow :
    ‖((p : ℕ) : v.adicCompletion K)‖ ^ finitePlaceCompletionNormScale p v = (p : ℝ)⁻¹ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast p.2.pos
  have hpv := completionIntegers_norm_prime_pos p v
  have hn := Real.log_neg hpv (completionIntegers_norm_prime_lt_one p v h)
  rw [Real.rpow_def_of_pos hpv, ← Real.exp_log (inv_pos.mpr hp), Real.log_inv,
    finitePlaceCompletionNormScale]
  congr 1
  field_simp [hn.ne]

/-- The constructed scalar map sends p-adic integers into the adic unit ball. -/
private theorem completionIntegers_norm_scalar_int_le_one :
    letI := admAr_fact p
    ∀ z : ℤ_[(p : ℕ)], ‖finitePlaceCompletionScalarMap p v h (z : admArField p)‖ ≤ 1 := by
  let := admAr_fact p
  intro z
  refine PadicInt.denseRange_intCast.induction_on z ?_ ?_
  · exact isClosed_le
      ((finitePlaceCompletionScalarMap_continuous p v h).comp continuous_subtype_val).norm
      continuous_const
  · intro n
    simpa only [PadicInt.coe_intCast, map_intCast, NumberField.FinitePlace.embedding_apply,
      ← algebraMap_adicCompletion] using NumberField.FinitePlace.norm_le_one K v (n : 𝓞 K)

/-- The image of a p-adic integer unit has raw adic norm one. -/
private theorem completionIntegers_norm_scalar_unit :
    letI := admAr_fact p
    ∀ u : ℤ_[(p : ℕ)]ˣ, ‖finitePlaceCompletionScalarMap p v h (u : ℤ_[(p : ℕ)])‖ = 1 := by
  let := admAr_fact p
  intro u
  let s := finitePlaceCompletionScalarMap p v h
  have hm : ‖s (u : ℤ_[(p : ℕ)])‖ * ‖s ((u⁻¹ : ℤ_[(p : ℕ)]ˣ) : ℤ_[(p : ℕ)])‖ = 1 := by
    rw [← norm_mul, ← map_mul, ← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one,
      map_one, norm_one]
  exact le_antisymm (completionIntegers_norm_scalar_int_le_one p v h u)
    (hm ▸ mul_le_of_le_one_right (norm_nonneg _)
      (completionIntegers_norm_scalar_int_le_one p v h (u⁻¹ : ℤ_[(p : ℕ)]ˣ)))

/-- The normalized adic norm restricts to the usual norm on the constructed scalar image. -/
theorem finitePlaceCompletionNorm_scalar (x : admArField p) :
    ‖finitePlaceCompletionScalarMap p v h x‖ ^ finitePlaceCompletionNormScale p v = ‖x‖ := by
  let := admAr_fact p
  let s := finitePlaceCompletionScalarMap p v h
  let a := finitePlaceCompletionNormScale p v
  change ‖s x‖ ^ a = ‖x‖
  by_cases hx : x = 0
  · rw [hx, map_zero, norm_zero, norm_zero, Real.zero_rpow
      (finitePlaceCompletionNormScale_pos p v h).ne']
  have hp : (0 : ℝ) < p := by exact_mod_cast p.2.pos
  have hp' : ((p : ℕ) : admArField p) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  have hxnorm := Padic.norm_eq_zpow_neg_valuation hx
  have hu : ‖x * (p : admArField p) ^ (-x.valuation)‖ = 1 := by
    rw [norm_mul, hxnorm, Padic.norm_p_zpow, neg_neg, ← zpow_add₀ hp.ne',
      neg_add_cancel, zpow_zero]
  let z : ℤ_[(p : ℕ)] := ⟨_, hu.le⟩
  obtain ⟨u, huval⟩ := PadicInt.isUnit_iff.mpr (show ‖z‖ = 1 from hu)
  have huz : (u : admArField p) = x * (p : admArField p) ^ (-x.valuation) :=
    congrArg (fun t : ℤ_[(p : ℕ)] => (t : admArField p)) huval
  have hfactor : (u : admArField p) * (p : admArField p) ^ x.valuation = x := by
    rw [huz, mul_assoc, ← zpow_add₀ hp', neg_add_cancel, zpow_zero, mul_one]
  have hraw : ‖s x‖ = ‖((p : ℕ) : v.adicCompletion K)‖ ^ x.valuation := by
    conv_lhs => rw [← hfactor, map_mul, map_zpow₀, map_natCast, norm_mul,
      completionIntegers_norm_scalar_unit p v h u, one_mul, norm_zpow]
  rw [hraw, hxnorm, ← Real.rpow_intCast, ← Real.rpow_mul (norm_nonneg _),
    mul_comm (x.valuation : ℝ) a, Real.rpow_mul (norm_nonneg _),
    completionIntegers_norm_prime_rpow p v h, Real.rpow_intCast, inv_zpow, zpow_neg]

/-- The raw adic norm raised to the normalization exponent, as an absolute value. -/
def finitePlaceCompletionNormalizedAbs : AbsoluteValue (v.adicCompletion K) ℝ where
  toFun x := ‖x‖ ^ finitePlaceCompletionNormScale p v
  map_mul' x y := by rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  nonneg' x := Real.rpow_nonneg (norm_nonneg _) _
  eq_zero' x := by
    rw [Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _), norm_eq_zero]
    exact and_iff_left (finitePlaceCompletionNormScale_pos p v h).ne'
  add_le' x y := by
    have hn := Real.rpow_le_rpow (norm_nonneg (x + y)) (IsUltrametricDist.norm_add_le_max x y)
      (finitePlaceCompletionNormScale_pos p v h).le
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · rw [max_eq_right hxy] at hn
      exact hn.trans (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _))
    · rw [max_eq_left hyx] at hn
      exact hn.trans (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))

/-- On the actual completion the spectral norm is the positively rescaled adic norm. -/
theorem finitePlaceCompletionNorm_spectral (x : v.adicCompletion K) :
    letI := finitePlaceCompletionAlgebra p v h
    spectralNorm (admArField p) (v.adicCompletion K) x =
      ‖x‖ ^ finitePlaceCompletionNormScale p v := by
  let := admAr_fact p
  let := finitePlaceCompletionAlgebra p v h
  have := finitePlaceCompletionFinite p v h
  exact (spectralNorm_unique_field_norm_ext (f := finitePlaceCompletionNormalizedAbs p v h)
    (finitePlaceCompletionNorm_scalar p v h) x).symm

/-- The valuation subring is the integral closure of `ℤ_[p]` inside the actual completion. -/
theorem finitePlaceCompletionNorm_integerMatch : finitePlaceCompletionIntegerMatch p v h := by
  let := admAr_fact p
  let := finitePlaceCompletionAlgebra p v h
  let := finitePlaceCompletionIntegerAlgebra p v h
  have := finitePlaceCompletionIntegerTower p v h
  have := finitePlaceCompletionFinite p v h
  change (v.adicCompletionIntegers K : Set _) =
    (integralClosure ℤ_[(p : ℕ)] (v.adicCompletion K) : Set (v.adicCompletion K))
  have hb := IUT.PaperIV.LocalFields.padicBridge_integralClosure_eq_unitBall
    (p : ℕ) (v.adicCompletion K)
  change _ = {x | spectralNorm (admArField p) (v.adicCompletion K) x ≤ 1} at hb
  rw [hb]
  ext x
  change Valued.v x ≤ 1 ↔ spectralNorm (admArField p) (v.adicCompletion K) x ≤ 1
  rw [← Valued.toNormedField.norm_le_one_iff, finitePlaceCompletionNorm_spectral p v h]
  simpa only [Real.one_rpow] using
    (Real.rpow_le_rpow_iff (norm_nonneg x) zero_le_one
      (finitePlaceCompletionNormScale_pos p v h)).symm

/-- The local residue degree for the constructed scalar actions equals global inertia degree. -/
theorem finitePlaceCompletionNorm_residueDegree :
    letI := admAr_fact p
    letI := finitePlaceCompletionAlgebra p v h
    letI := finitePlaceCompletionIntegerAlgebra p v h
    letI := finitePlaceCompletionIntegerTower p v h
    letI := finitePlaceCompletionFinite p v h
    IUT.PaperIV.LocalFields.unitVolResidueDegree (p : ℕ) (v.adicCompletion K) =
      v.asIdeal.inertiaDeg ℤ :=
  finitePlaceCompletionResidueDegree_of_integerMatch p v h
    (finitePlaceCompletionNorm_integerMatch p v h)

end

end IUT.PaperIII.Corollary312
