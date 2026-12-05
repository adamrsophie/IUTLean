import IUT.PaperII.IsmRigidity
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic

/-!
# Unit norms and logarithmic traces in the finite-level model of `Ism`

In the additive model with base `ℚ_p`, the unit logarithm sends the norm to the trace
for finite Galois extensions.
`ismTraceNormClaim`, the unit norm consequence of local class field theory, is an explicit
hypothesis, not a theorem of this library. It implies the lattice hypothesis of
`IUT.PaperII.IsmRigidity`, and hence the scalar conclusion for its compatible families.

Source: Mochizuki, *Inter-universal Teichmüller Theory II*, Example 1.8 (iv), page 39,
read and checked against a rendered image. The page asks for preservation of the lattice
at each open subgroup. The choice of `ℚ_p`, the passage to the unit logarithm, and the
compatible family of additive maps are the interpretation of `IsmFiniteLevel` and
`IsmRigidity`, not identifications proved from the page. The norm and trace argument is
motivated by Steps 2 and 3 of Proposition 3.3 in *Template Bounds and Recovery Obligations for IUT III,
Corollary 3.12*
by manchichi (pseudonym), version 1.0, a public draft that is not refereed, self-dated
17 November 2026, Section 3.3. The finite Galois identity and the open
pullback are checked in Lean. The existence argument is not checked in Lean.
Neither the norm nor the trace identity is printed on page 39.

## Not proved

Neither form of the local existence theorem is proved. The model is not identified with
`O^{×μ}(G)` and its action is not transported outside these finite levels. The group `G`
is fixed. The converse on the fields and the coordinate candidate's norm group are not
established here.
-/

namespace IUT.PaperII.IsmNormTrace

open IUT.PaperII.IsmFiniteLevel IUT.PaperII.IsmRigidity IUT.PaperIV.LocalFields
  IUT.Prerequisites.PadicLog

variable (p : ℕ) [Fact p.Prime]

/-- The existing unit logarithm evaluated at the spectral norm of a finite level. -/
noncomputable def ismTraceLog (F : Type*) [Field F] [Algebra ℚ_[p] F]
    [FiniteDimensional ℚ_[p] F] (u : F) : F :=
  letI := spectralNorm.normedField ℚ_[p] F
  extLogUnit u

section Embedding

variable {F E : Type*} [Field F] [Field E] [Algebra ℚ_[p] F] [Algebra ℚ_[p] E]
  [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E]

omit [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E] in
/-- An embedding of fields over `ℚ_p` preserves the spectral norm. -/
private theorem ismTrace_spectralNorm_map (σ : F →ₐ[ℚ_[p]] E) (x : F) :
    spectralNorm ℚ_[p] E (σ x) = spectralNorm ℚ_[p] F x := by
  simp only [spectralNorm, minpoly.algHom_eq σ σ.injective]

/-- The unit logarithm commutes with every embedding of finite levels over `ℚ_p`.
For an automorphism use its algebra homomorphism. -/
theorem ismTrace_log_map (σ : F →ₐ[ℚ_[p]] E) (u : F)
    (hu : spectralNorm ℚ_[p] F u = 1) : ismTraceLog p E (σ u) = σ (ismTraceLog p F u) := by
  let := spectralNorm.normedField ℚ_[p] F
  let := spectralNorm.normedField ℚ_[p] E
  let := spectralNorm.normedAlgebra ℚ_[p] F
  let := spectralNorm.normedAlgebra ℚ_[p] E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℚ_[p] F
  have : CompleteSpace E := FiniteDimensional.completeSpace ℚ_[p] E
  have : ProperSpace F := FiniteDimensional.proper ℚ_[p] F
  have hnorm (x : F) : ‖σ x‖ = ‖x‖ := ismTrace_spectralNorm_map p σ x
  have hcont : Continuous σ := (AddMonoidHomClass.isometry_of_norm σ hnorm).continuous
  obtain ⟨n, hn, hnu⟩ := extLog_exists_pow_near_one (show ‖u‖ = 1 from hu)
  have hmap : (σ u) ^ n - 1 = σ (u ^ n - 1) := by rw [map_sub, map_pow, map_one]
  have hnσ : ‖(σ u) ^ n - 1‖ < 1 := by rwa [hmap, hnorm]
  change extLogUnit (σ u) = σ (extLogUnit u)
  rw [extLogUnit_eq p hn hnσ, extLogUnit_eq p hn hnu, map_mul, map_inv₀, map_natCast, hmap]
  congr 1
  unfold extLogOnePlus
  symm
  rw [(extLogSeries_summable p hnu).map_tsum σ hcont]
  simp only [extLogSeries, map_mul, map_div₀, map_pow, map_neg, map_one, map_natCast]

/-- The unit logarithm on a subfield is the restriction of the ambient unit logarithm. -/
theorem ismTrace_log_inclusion {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω]
    {F E : IntermediateField ℚ_[p] Ω} [FiniteDimensional ℚ_[p] F]
    [FiniteDimensional ℚ_[p] E] (h : F ≤ E) (u : F) (hu : spectralNorm ℚ_[p] F u = 1) :
    ismTraceLog p E (IntermediateField.inclusion h u) =
      IntermediateField.inclusion h (ismTraceLog p F u) :=
  ismTrace_log_map p (IntermediateField.inclusion h) u hu

end Embedding

section Units

variable (F : Type*) [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
  [Algebra ℤ_[p] F] [IsScalarTower ℤ_[p] ℚ_[p] F]

/-- The top-level log lattice is the image of the spectral unit sphere. -/
private theorem ismTrace_top_eq : ismLogLattice p ℚ_[p] F ⊤ =
    ismTraceLog p F '' {u : F | spectralNorm ℚ_[p] F u = 1} := by
  let := spectralNorm.normedField ℚ_[p] F
  rw [ismLogLattice]
  change extLogUnit '' ismUnitsIn p ℚ_[p] F ⊤ = extLogUnit '' {u : F | ‖u‖ = 1}
  rw [← padicBridge_range_units_eq_unitSphere p F]
  congr 1
  ext x
  simp [ismUnitsIn]

end Units

section NormTrace

variable (F E : Type*) [Field F] [Field E] [Algebra ℚ_[p] F] [Algebra ℚ_[p] E]
  [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E]
  [Algebra F E] [IsScalarTower ℚ_[p] F E]

/-- The image of the unit group under the field norm, represented as a subset of `F`.
The spectral unit sphere is the image of the units of the ring of integers. -/
noncomputable def ismTraceNormGroup : Set F :=
  Algebra.norm F '' {u : E | spectralNorm ℚ_[p] E u = 1}

variable [IsGalois F E]

omit [FiniteDimensional ℚ_[p] F] in
/-- The field norm of a unit of the ring of integers is a unit of the ring of integers. -/
theorem ismTrace_norm_unit (u : E) (hu : spectralNorm ℚ_[p] E u = 1) :
    spectralNorm ℚ_[p] F (Algebra.norm F u) = 1 := by
  classical
  let : FiniteDimensional F E := FiniteDimensional.right ℚ_[p] F E
  let := spectralNorm.normedField ℚ_[p] E
  let ι := IsScalarTower.toAlgHom ℚ_[p] F E
  rw [← ismTrace_spectralNorm_map p ι]
  change ‖algebraMap F E (Algebra.norm F u)‖ = 1
  rw [Algebra.norm_eq_prod_automorphisms, norm_prod]
  exact Finset.prod_eq_one fun g _ =>
    (ismTrace_spectralNorm_map p (g.restrictScalars ℚ_[p]).toAlgHom u).trans hu

/-- For a finite Galois extension of finite `ℚ_p`-levels, `log N(u) = Tr(log u)` on units. -/
theorem ismTrace_log_norm (u : E) (hu : spectralNorm ℚ_[p] E u = 1) :
    ismTraceLog p F (Algebra.norm F u) = Algebra.trace F E (ismTraceLog p E u) := by
  classical
  let : FiniteDimensional F E := FiniteDimensional.right ℚ_[p] F E
  let := spectralNorm.normedField ℚ_[p] E
  let := spectralNorm.normedAlgebra ℚ_[p] E
  let ι := IsScalarTower.toAlgHom ℚ_[p] F E
  apply ι.injective
  change ι (ismTraceLog p F (Algebra.norm F u)) = ι (Algebra.trace F E (ismTraceLog p E u))
  rw [← ismTrace_log_map p ι _ (ismTrace_norm_unit p F E u hu)]
  change ismTraceLog p E (algebraMap F E (Algebra.norm F u)) =
    algebraMap F E (Algebra.trace F E (ismTraceLog p E u))
  rw [Algebra.norm_eq_prod_automorphisms, trace_eq_sum_automorphisms]
  have hunit (g : E ≃ₐ[F] E) : ‖g u‖ = 1 :=
    (ismTrace_spectralNorm_map p (g.restrictScalars ℚ_[p]).toAlgHom u).trans hu
  have hprod (s : Finset (E ≃ₐ[F] E)) : ‖∏ g ∈ s, g u‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun g _ => hunit g
  generalize (Finset.univ : Finset (E ≃ₐ[F] E)) = s
  induction s using Finset.induction_on with
  | empty => simpa [ismTraceLog] using unitVol_extLogUnit_one p (K := E)
  | insert g s hg ih =>
    rw [Finset.prod_insert hg, Finset.sum_insert hg]
    change extLogUnit (g u * ∏ a ∈ s, a u) = g (ismTraceLog p E u) + _
    rw [unitVol_extLogUnit_mul p (hunit g) (hprod s)]
    exact congrArg₂ (· + ·) (ismTrace_log_map p (g.restrictScalars ℚ_[p]).toAlgHom u hu) ih

variable [Algebra ℤ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] E]

/-- The trace image of the top log lattice is the logarithm of the unit norm group. -/
theorem ismTrace_log_normGroup : ismTraceLog p F '' ismTraceNormGroup p F E =
    Algebra.trace F E '' ismLogLattice p ℚ_[p] E ⊤ := by
  rw [ismTraceNormGroup, ismTrace_top_eq, Set.image_image, Set.image_image]
  exact Set.image_congr fun _ hu => ismTrace_log_norm p F E _ hu

end NormTrace

section Family

variable (Ω : Type*) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra ℤ_[p] Ω]
  [IsScalarTower ℤ_[p] ℚ_[p] Ω]

/-- **Local existence restricted to units, assumed.** For each finite level `F`, every subgroup
`U` of `O_F^×` containing a spectral-norm ball about `1` is the unit norm group from some finite
level `E ⊇ F` Galois over `F`. Equality is tested after embedding the units in `F`.

On paper, in an ambient field containing a separable closure of `ℚ_p`, take a uniformizer `π`
of `F`. The subgroup `π^ℤ U` of `F^×` is open of finite index because `U` is open in the compact
unit group. The usual existence theorem realizes it as `N(E^×)` for a finite abelian `E/F`.
Since `ord_F(N x) = f(E/F) ord_E(x)`, `N(O_E^×) = N(E^×) ∩ O_F^× = U`.
Neither the usual theorem nor this unit consequence is proved in Lean. The ambient field is
kept general in the conditional theorem, so the existence of the levels inside it is assumed. -/
def ismTraceNormClaim : Prop :=
  ∀ (F : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] F]
    (U : Subgroup (integralClosure ℤ_[p] F)ˣ),
    (∃ r : ℝ, 0 < r ∧ ∀ u : (integralClosure ℤ_[p] F)ˣ,
      spectralNorm ℚ_[p] F (unitVolIncl p F u - 1) < r → u ∈ U) →
    ∃ (E : IntermediateField ℚ_[p] Ω) (_ : FiniteDimensional ℚ_[p] E) (h : F ≤ E),
      letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
      IsGalois F E ∧ ismTraceNormGroup p F E = unitVolIncl p F '' (U : Set _)

/-- The preimage of `M` in the unit group contains a ball about `1` and maps onto `M`. -/
private theorem ismTrace_open_pullback (F : IntermediateField ℚ_[p] Ω)
    [FiniteDimensional ℚ_[p] F] (M : Submodule ℤ_[p] F)
    (hM : (M : Set F) ⊆ ismLogLattice p ℚ_[p] F ⊤)
    (hopen : ∃ n : ℕ, ∀ x ∈ ismLogLattice p ℚ_[p] F ⊤, (p : ℤ_[p]) ^ n • x ∈ M) :
    ∃ U : Subgroup (integralClosure ℤ_[p] F)ˣ,
      (∃ r : ℝ, 0 < r ∧ ∀ u : (integralClosure ℤ_[p] F)ˣ,
        spectralNorm ℚ_[p] F (unitVolIncl p F u - 1) < r → u ∈ U) ∧
      ismTraceLog p F '' (unitVolIncl p F '' (U : Set _)) = M := by
  let := spectralNorm.normedField ℚ_[p] F
  let := spectralNorm.normedAlgebra ℚ_[p] F
  have : CompleteSpace F := FiniteDimensional.completeSpace ℚ_[p] F
  let ι := unitVolIncl p F
  have hu (u : (integralClosure ℤ_[p] F)ˣ) : ‖ι u‖ = 1 :=
    (padicBridge_isUnit_iff p F _).1 u.isUnit
  let U := M.toAddSubgroup.toSubgroup.comap (unitVolLogHom p ι hu)
  have hmem (u : (integralClosure ℤ_[p] F)ˣ) : u ∈ U ↔ extLogUnit (ι u) ∈ M := Iff.rfl
  have hΛ : ismLogLattice p ℚ_[p] F ⊤ = extLogUnit '' Set.range ι := by
    rw [ismTrace_top_eq]
    change extLogUnit '' {u : F | ‖u‖ = 1} = extLogUnit '' Set.range ι
    rw [← padicBridge_range_units_eq_unitSphere p F]
    rfl
  obtain ⟨n, hn⟩ := hopen
  let b : ℝ := (p : ℝ) ^ (-IUT.PaperIV.Proposition1_2.a p 1)
  let c : F := algebraMap ℤ_[p] F ((p : ℤ_[p]) ^ n)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hb : 0 < b := Real.rpow_pos_of_pos hp _
  have hc : 0 < ‖c‖ := by
    rw [padicBridge_norm_algebraMap_padicInt, norm_pow, PadicInt.norm_p]
    positivity
  refine ⟨U, ⟨min b (‖c‖ * b), lt_min hb (mul_pos hc hb), ?_⟩, ?_⟩
  · intro u hsmall
    change ‖ι u - 1‖ < min b (‖c‖ * b) at hsmall
    have hdisc : (p : ℝ) * ‖ι u - 1‖ ^ (p - 1) < 1 := by
      calc
        _ ≤ (p : ℝ) * b ^ (p - 1) := by
          gcongr
          exact (hsmall.trans_le (min_le_left _ _)).le
        _ < 1 := extLog_rpow_neg_a_mem_disc p (e := 1) le_rfl
    have hr := extLog_lt_one_of_mul_pow_lt_one (Fact.out : p.Prime).one_lt.le hdisc
    have hnorm : ‖extLogUnit (ι u)‖ = ‖ι u - 1‖ := by
      have hlog := extLogUnit_one_add p (K := F) hr
      rw [show 1 + (ι u - 1) = ι u by ring] at hlog
      rw [hlog, extLogOnePlus_norm_eq p hdisc]
    have hz : ‖c⁻¹ * extLogUnit (ι u)‖ ≤ b := by
      rw [norm_mul, norm_inv, inv_mul_le_iff₀ hc, hnorm]
      exact (hsmall.trans_le (min_le_right _ _)).le
    have hzΛ : c⁻¹ * extLogUnit (ι u) ∈ ismLogLattice p ℚ_[p] F ⊤ := by
      rw [ismTrace_top_eq]
      exact extLogUnit_image_lower p (e := 1) le_rfl hz
    have hm := hn _ hzΛ
    rw [Algebra.smul_def] at hm
    change c * (c⁻¹ * extLogUnit (ι u)) ∈ M at hm
    rw [← mul_assoc, mul_inv_cancel₀ (norm_pos_iff.mp hc), one_mul] at hm
    exact (hmem u).2 hm
  · apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨u, huU, rfl⟩, rfl⟩
      exact (hmem u).1 huU
    · intro x hx
      have hxΛ := hM hx
      rw [hΛ] at hxΛ
      obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hxΛ
      exact ⟨ι u, ⟨u, (hmem u).2 hx, rfl⟩, rfl⟩

/-- Unit norm existence implies the lattice-form hypothesis used by `ismRigid_family_scalar`.
The field `E` need only be Galois over `F`, not over `ℚ_p`. -/
theorem ismTrace_classField_of_norm (hCFT : ismTraceNormClaim p Ω) :
    ismRigidClassFieldClaim p Ω := by
  classical
  intro F _ M hM hopen
  obtain ⟨U, hUopen, hlog⟩ := ismTrace_open_pullback p Ω F M hM hopen
  obtain ⟨E, hE, hFE, hGal, hU⟩ := hCFT F U hUopen
  let ι := IntermediateField.inclusion hFE
  let := ι.toRingHom.toAlgebra
  have := IsScalarTower.of_algHom ι
  let : FiniteDimensional F E := FiniteDimensional.right ℚ_[p] F E
  let j : (E ≃ₐ[F] E) ↪ (E ≃ₐ[ℚ_[p]] E) :=
    ⟨AlgEquiv.restrictScalars ℚ_[p], AlgEquiv.restrictScalars_injective ℚ_[p]⟩
  let T := Finset.univ.map j
  refine ⟨E, hE, hFE, T, fun g => ?_, ?_⟩
  · change g ∈ Finset.univ.map j ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨a, -, rfl⟩ x hx
      exact a.commutes (⟨(x : Ω), hx⟩ : F)
    · intro hg
      let a : E ≃ₐ[F] E :=
        { g.toRingEquiv with
          commutes' := fun x => hg (ι x) x.2 }
      exact ⟨a, Finset.mem_univ _, AlgEquiv.ext fun _ => rfl⟩
  · have hsum (x : E) : (∑ g ∈ T, g x) = ι (Algebra.trace F E x) := by
      change (∑ g ∈ Finset.univ.map j, g x) = algebraMap F E (Algebra.trace F E x)
      rw [Finset.sum_map, trace_eq_sum_automorphisms]
      rfl
    have htrace : Algebra.trace F E '' ismLogLattice p ℚ_[p] E ⊤ = (M : Set F) := by
      rw [← ismTrace_log_normGroup, hU]
      exact hlog
    rw [← htrace, Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => congrArg (fun y : E => (y : Ω)) (hsum x)

/-- Under unit norm existence, a compatible family in the finite-level model acts by one
unit scalar on every level. -/
theorem ismTrace_family_scalar (hCFT : ismTraceNormClaim p Ω) (Φ : Ω → Ω)
    (hΦ : ismRigidFamily p Ω Φ) :
    ∃ c : ℤ_[p]ˣ, ∀ (F : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] F] (x : F),
      Φ x = (c : ℤ_[p]) • (x : Ω) :=
  ismRigid_family_scalar p Ω (ismTrace_classField_of_norm p Ω hCFT) Φ hΦ

end Family

end IUT.PaperII.IsmNormTrace
