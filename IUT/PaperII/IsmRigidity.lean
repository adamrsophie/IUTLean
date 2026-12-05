import IUT.PaperII.IsmWildLevel

/-!
# IUT II: rigidity of `Ism` under every open sublattice, conditional on class field theory

This file proves, for the additive model of `IUT.PaperII.IsmFiniteLevel` with base `ℚ_p`, that
every element of a compatible family over all finite levels acts by one scalar of `ℤ_p^×`,
**under an explicit, named hypothesis**: `ismRigidClassFieldClaim`, the existence theorem of
local class field theory in its lattice form (every open sublattice of `log (O_F^×)` is the trace
of `log (O_E^×)` for a finite extension `E ⊇ F`).
This file assumes the lattice form. The linear algebra and the lattice bounds are proved
without it. `IUT.PaperII.IsmNormTrace` derives it from an explicit unit norm existence
hypothesis on the finite levels, then applies the same scalar theorem.

Sources. Pages read for this file:

* Mochizuki, *Inter-universal Teichmüller Theory II*, Example 1.8 (iv), page 39, checked against a
  rendered image: `Ism(G)` is the compact group of `G`-equivariant automorphisms of `O^{×μ}(G)`
  that, for each open subgroup `H ⊆ G`, preserve the "lattice" in `O^{×μ}(G)^H` determined by the
  image of `O^×(G)^H`; the page names the image of `Ẑ^× ↠ ℤ_p^× ↪ Ism` as a second example of a
  closed subgroup.
* manchichi (pseudonym), *Template Bounds and Recovery Obligations for IUT III, Corollary 3.12*,
  version 1.0, self-dated 17 November 2026, a public draft (repository
  `manchichi777-ux/iut-cor312-template-bounds`, tag `v1.0`), not a refereed paper: Section 3.3
  (the realization (3.5), Proposition 3.3 with its proof, Remark 3.4) and Section 7.4, question 5,
  read in the Markdown source of the tag.

The objects (`ismFiniteLevel`, `ismLogLattice`, `candH`) and the readings of page 39 ("preserve"
as "map onto", `ℤ_p`-linearity for continuity, computation through the logarithm, levels by
restriction) are those of `IUT.PaperII.IsmFiniteLevel`. The base field is `ℚ_p`.

## Relation to the draft's Proposition 3.3

Proposition 3.3 of the draft states: a `G_k`-equivariant additive automorphism `T` of `k̄`,
continuous with its inverse on every finite subextension, with `T(L_F) = L_F` for every finite
`F/k` (`L_F = log (O_F^×)`), is multiplication by a unique `c ∈ ℤ_p^×`; conversely. The paper
argument is the draft's (Steps 1 to 5 there). Here:

* `ismRigid_family_scalar` is the forward direction of Proposition 3.3 for `k = ℚ_p`, in the form:
  a map `Φ` of an ambient field `Ω` that agrees on every finite level `F ⊆ Ω` with an element of
  `ismFiniteLevel p ℚ_[p] F` (`ismRigidFamily`) is one unit scalar on every level. Equivariance
  is required at each level for the `ℚ_p`-automorphisms of that level (for an algebraic closure
  `Ω` this is `G_{ℚ_p}`-equivariance, the Galois levels being among the levels).
* The draft's Step 2 (traces commute with `T`) is `ismWild_finiteLevel_trace_image`; its Step 3
  (every open sublattice is a trace lattice, by the local existence theorem and
  `log ∘ N = Tr ∘ log`) is the hypothesis `ismRigidClassFieldClaim`, which the draft proves on
  paper; its Step 4 is replaced here by `ismRigid_frame_scalar` and `ismRigid_level_scalar`
  (proved; they use the bounds `p* · O_F ⊆ log (O_F^×) ⊆ p^{-b} · O_F` of `Bridge.lean`, not
  primitive vectors); its Step 5 is the last step of `ismRigid_family_scalar` (proved).
* The converse of Proposition 3.3 is proved here only for an abstract module
  (`ismRigid_unit_smul_image`); that a unit scalar maps `log (O_F^×)` onto itself needs
  `ℤ_p`-exponents of principal units, not formalized.
* `ismRigid_scalar` is the linear algebra at one level, for an arbitrary finite free
  `ℤ_p`-module, unconditionally.

## What is proved

1. `ismRigid_scalar`: a `ℤ_p`-linear automorphism `f` of a finite free `ℤ_p`-module mapping every
   open submodule `M` (one containing `p^n Λ` for some `n`) into itself is `c • id` with
   `c ∈ ℤ_p^×` (every rank, rank zero included). `ismRigid_unit_smul_image`: the converse.
   `ismRigid_open_of_index`: a submodule of finite index is open in this sense (the other
   direction is not proved here).
2. `ismRigid_frame_scalar`: the same conclusion on the image of an injective map
   `ι : ℤ_p^d → V`, when only the submodules `M ⊆ Λ` with `p^n Λ ⊆ M` are known to be preserved,
   for a set `Λ` with `ι(ℤ_p^d) ⊆ Λ ⊆ p^{-m} ι(ℤ_p^d)`.
3. `ismRigid_level_scalar`: for a finite extension `E` of `ℚ_p`, a `ℤ_p`-linear `φ : E → E` that
   maps `log (O_E^×) = ismLogLattice p k E ⊤` onto itself and every open sublattice of it into
   itself is multiplication by a unit of `ℤ_p` on all of `E`. No hypothesis beyond these.
4. `ismRigid_level_preserves`, `ismRigid_family_scalar`: under `ismRigidClassFieldClaim`, every
   element of a compatible family over all finite levels (`ismRigidFamily`) is, on every level,
   multiplication by one and the same unit `c ∈ ℤ_p^×`.
5. `ismRigid_candH_not_restriction`, `ismRigid_candH_not_restriction_five`: for `s ∈ Ω` with
   `s ∉ ℚ_p` (for `p = 5`: `s ^ 2 = 2`), the coordinates `(a, b) ↦ a + b s` (`ismRigidCoord`),
   and a level `E` with a finite set `T` of automorphisms and an intermediate field `L` whose
   trace image `∑_{g ∈ T} g (log (O_L^×))` is the image of `ismWildDiagLattice p` (the hypothesis
   `hE`), no element of `ismFiniteLevel p ℚ_[p] E` restricts to `candH` in these coordinates.
   `ismRigidCoord_injective`, `ismRigid_two_not_square` (`2` is not a square in `ℚ_5`) are the
   bridge between the coordinates and the field.

## Arithmetic of the level of item 5 (on paper, not checked in Lean)

For `K = ℚ_5(√2)`, `log (O_K^×) = 5 O_K` and `M = {5(a + b√2) : a + b ≡ 0 mod 5}` (the set
`ismWildDiagLattice 5` in coordinates), the class field `L` of `5^ℤ × μ_24 × exp(M)` is cyclic of
degree 5 over `K`, totally ramified, abelian over `K`, and not Galois over `ℚ_5` (the conjugate
lattice `{a − b ≡ 0}` differs from `M`). Its Galois closure over `ℚ_5` is the class field of
`M ∩ σ(M) = 25 O_K`, of degree 25 over `K` and 50 over `ℚ_5`, with group `C_5 × D_5` (`D_5`
dihedral of order 10). The top trace lattice of the closure is `25 O_K`, which `candH` maps onto
itself (in coordinates: `IUT.PaperII.IsmFiniteLevel.candH_image_box` with radius `5^{-2}`); the
obstruction comes from the intermediate field `L`. The hypothesis `hE` of item 5 holds for this
`L` (with `T = Gal(L/K)`) by the same paper argument; none of this is checked in Lean.

## Conditional product model

`IUT.PaperIII.Corollary312.IsmScalarOrbit` applies `ismRigid_family_scalar` on each
coordinate of a product of finite levels. Under `ismRigidClassFieldClaim`, the hull
and its normalized log-volume are unchanged by the orbit of the modeled slot alone. The action
preserves products of one-factor log-shells. The source transport below is still open.

## Not proved here

* The unit form of local class field theory and the specific hypothesis `hE` of item 5 are
  not proved. `IUT.PaperII.IsmNormTrace` proves equivariance and inclusion compatibility of
  `extLogUnit`, the identity `log ∘ N = Tr ∘ log` on units for finite Galois extensions, and
  `ismTrace_classField_of_norm`, which derives `ismRigidClassFieldClaim` from the named
  `ismTraceNormClaim`. The existence of a finite level with the prescribed unit norm group
  is still assumed, not supplied by the logarithmic identity.
* That `log (O_F^×)` is a `ℤ_p`-module and the converse of Proposition 3.3 on the fields.
* The identification of the additive model with `O^{×μ}(G)` (surjectivity of the logarithm on an
  algebraic closure), the inverse limit over all levels, and compactness.
* The transport of this group to the (Ind2) action of IUT III Theorem 3.11 (page 154): (Ind2) is
  the action of independent copies of `Ism` through IUT III Proposition 1.2 (vi) (page 32) on the
  direct summands of the tensor factors; that this transport yields the scalar action on each
  summand is a separate, open obligation. Nothing here says that (Ind2) is a scalar action.
* The group `G` is fixed throughout; nothing here concerns (Ind1). Nothing here concerns
  Corollary 3.12. A statement about an action is not a statement about IUT until the action is
  shown to be one the papers allow.
-/

namespace IUT.PaperII.IsmRigidity

open IUT.PaperII.IsmFiniteLevel IUT.PaperII.IsmWildLevel IUT.PaperIV.LocalFields
  IUT.Prerequisites.PadicLog

/-! ## 1. Rigidity of a finite free `ℤ_p`-module -/

section Abstract

variable (p : ℕ) [Fact p.Prime]

/-- **Rigidity on a frame.** Let `ι : ℤ_p^d → V` be injective and `Λ ⊆ V` a set with
`ι(ℤ_p^d) ⊆ Λ` and `p^m Λ ⊆ ι(ℤ_p^d)`. If a `ℤ_p`-linear `f : V → V` maps every submodule
`M ⊆ Λ` with `p^n Λ ⊆ M` for some `n` into itself, then `f` acts on `ι(ℤ_p^d)` by a scalar. -/
theorem ismRigid_frame_scalar {V : Type*} [AddCommGroup V] [Module ℤ_[p] V] {d : ℕ}
    (ι : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] V) (hι : Function.Injective ι) (Λ : Set V)
    (hlow : ∀ y, ι y ∈ Λ) (hup : ∃ m : ℕ, ∀ x ∈ Λ, ∃ y, (p : ℤ_[p]) ^ m • x = ι y)
    (f : V →ₗ[ℤ_[p]] V)
    (hf : ∀ M : Submodule ℤ_[p] V, (M : Set V) ⊆ Λ →
      (∃ n : ℕ, ∀ x ∈ Λ, (p : ℤ_[p]) ^ n • x ∈ M) → ∀ x ∈ M, f x ∈ M) :
    ∃ c : ℤ_[p], ∀ y, f (ι y) = c • ι y := by
  obtain ⟨m, hm⟩ := hup
  have key : ∀ (ψ : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p]) (n : ℕ) (y : Fin d → ℤ_[p]),
      ψ y ∈ (Ideal.span {(p : ℤ_[p]) ^ n} : Ideal ℤ_[p]) →
      ∃ y', f (ι y) = ι y' ∧ ψ y' ∈ (Ideal.span {(p : ℤ_[p]) ^ n} : Ideal ℤ_[p]) := by
    intro ψ n y hy
    let M : Submodule ℤ_[p] V :=
      (Submodule.comap ψ (Ideal.span {(p : ℤ_[p]) ^ n} : Ideal ℤ_[p])).map ι
    have hMΛ : (M : Set V) ⊆ Λ := by
      rintro _ ⟨z, -, rfl⟩
      exact hlow z
    have hMo : ∃ n' : ℕ, ∀ x ∈ Λ, (p : ℤ_[p]) ^ n' • x ∈ M := by
      refine ⟨n + m, fun x hx => ?_⟩
      obtain ⟨z, hz⟩ := hm x hx
      refine ⟨(p : ℤ_[p]) ^ n • z, ?_, ?_⟩
      · show ψ ((p : ℤ_[p]) ^ n • z) ∈ (Ideal.span {(p : ℤ_[p]) ^ n} : Ideal ℤ_[p])
        rw [map_smul, smul_eq_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      · rw [map_smul, ← hz, smul_smul, ← pow_add]
    obtain ⟨y', hy', he⟩ := hf M hMΛ hMo (ι y) ⟨y, hy, rfl⟩
    exact ⟨y', he.symm, hy'⟩
  have hrange : ∀ y, (f ∘ₗ ι) y ∈ LinearMap.range ι := fun y => by
    obtain ⟨y', h, -⟩ := key 0 0 y (by simp)
    exact ⟨y', h.symm⟩
  let e := LinearEquiv.ofInjective ι hι
  let g : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p]) :=
    e.symm.toLinearMap ∘ₗ LinearMap.codRestrict (LinearMap.range ι) (f ∘ₗ ι) hrange
  have hg : ∀ y, ι (g y) = f (ι y) := by
    intro y
    have h1 : ((e (g y) : LinearMap.range ι) : V) = ι (g y) := LinearEquiv.ofInjective_apply _ _
    have h2 : e (g y) = ⟨f (ι y), hrange y⟩ := e.apply_symm_apply _
    rw [← h1, h2]
  obtain ⟨c, hc⟩ := ismWild_scalar_of_preimage
    (fun n => (Ideal.span {(p : ℤ_[p]) ^ n} : Ideal ℤ_[p])) (ismWild_padic_inter_eq_zero p) g
    (fun ψ _ n y hy => by
      obtain ⟨y', h1, h2⟩ := key ψ n y hy
      have : g y = y' := hι (by rw [hg, h1])
      rw [this]
      exact h2)
  exact ⟨c, fun y => by rw [← hg, hc, map_smul]⟩

/-- **Rigidity, unconditional.** A `ℤ_p`-linear automorphism `f` of a finite free `ℤ_p`-module
`Λ` that maps every open submodule `M` (one with `p^n Λ ⊆ M` for some `n`) into itself is
multiplication by a unit `c ∈ ℤ_p^×`. Every rank is allowed, rank one included. -/
theorem ismRigid_scalar {Λ : Type*} [AddCommGroup Λ] [Module ℤ_[p] Λ] [Module.Free ℤ_[p] Λ]
    [Module.Finite ℤ_[p] Λ] (f : Λ ≃ₗ[ℤ_[p]] Λ)
    (hf : ∀ M : Submodule ℤ_[p] Λ, (∃ n : ℕ, ∀ x : Λ, (p : ℤ_[p]) ^ n • x ∈ M) →
      ∀ x ∈ M, f x ∈ M) :
    ∃ c : ℤ_[p]ˣ, ∀ x, f x = (c : ℤ_[p]) • x := by
  let b := Module.finBasis ℤ_[p] Λ
  obtain ⟨c, hc⟩ := ismRigid_frame_scalar p b.equivFun.symm.toLinearMap
    b.equivFun.symm.injective Set.univ (fun _ => Set.mem_univ _)
    ⟨0, fun x _ => ⟨b.equivFun x, by simp⟩⟩ f.toLinearMap
    (fun M _ hM x hx => by
      obtain ⟨n, hn⟩ := hM
      exact hf M ⟨n, fun x => hn x (Set.mem_univ _)⟩ x hx)
  have hc' : ∀ x, f x = c • x := fun x => by simpa using hc (b.equivFun x)
  rcases Nat.eq_zero_or_pos (Module.finrank ℤ_[p] Λ) with hd | hd
  · have h0 : ∀ y : Λ, y = 0 := fun y => by
      have h : b.equivFun y = 0 := funext fun i => absurd i.2 (by omega)
      simpa using congrArg b.equivFun.symm h
    exact ⟨1, fun x => by rw [h0 (f x), h0 x, smul_zero]⟩
  · let i0 : Fin (Module.finrank ℤ_[p] Λ) := ⟨0, hd⟩
    have h1 := hc' (f.symm (b i0))
    rw [f.apply_symm_apply] at h1
    have h2 := congrArg (fun z => b.repr z i0) h1
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_eq_same] at h2
    refine ⟨(IsUnit.of_mul_eq_one _ h2.symm).unit, fun x => ?_⟩
    rw [IsUnit.unit_spec]
    exact hc' x

/-- **The converse.** Multiplication by a unit of `ℤ_p` maps every submodule onto itself. -/
theorem ismRigid_unit_smul_image {Λ : Type*} [AddCommGroup Λ] [Module ℤ_[p] Λ] (c : ℤ_[p]ˣ)
    (M : Submodule ℤ_[p] Λ) : (fun x => (c : ℤ_[p]) • x) '' (M : Set Λ) = M := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact M.smul_mem _ hx
  · intro hy
    refine ⟨((c⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • y, M.smul_mem _ hy, ?_⟩
    simp only [smul_smul, Units.mul_inv, one_smul]

/-- **Finite index implies open.** A submodule of finite index contains `p^n Λ` for some `n`. -/
theorem ismRigid_open_of_index {Λ : Type*} [AddCommGroup Λ] [Module ℤ_[p] Λ]
    (M : Submodule ℤ_[p] Λ) (hM : M.toAddSubgroup.index ≠ 0) :
    ∃ n : ℕ, ∀ x : Λ, (p : ℤ_[p]) ^ n • x ∈ M := by
  obtain ⟨n, m, hmp, hnm⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hM p (Fact.out : p.Prime).one_lt.ne'
  have hunit : IsUnit (m : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hmp
  obtain ⟨u, hu⟩ := hunit
  refine ⟨n, fun x => ?_⟩
  have h1 : M.toAddSubgroup.index • x ∈ M.toAddSubgroup := AddSubgroup.nsmul_index_mem _ x
  rw [hnm, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_mul, Nat.cast_pow,
    mul_comm ((p : ℤ_[p]) ^ n), ← smul_smul, ← hu] at h1
  have h2 := M.smul_mem ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) h1
  rwa [smul_smul, Units.inv_mul, one_smul] at h2

end Abstract

/-! ## 2. One finite level: the lattice `log (O_E^×)` -/

section Level

variable (p : ℕ) [Fact p.Prime] (k E : Type*) [Field k] [Field E] [Algebra k E]
  [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] [Algebra ℤ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] E]

/-- **Rigidity at one finite level, unconditional.** For a finite extension `E` of `ℚ_p`, a
`ℤ_p`-linear map `φ : E → E` that maps `log (O_E^×) = ismLogLattice p k E ⊤` onto itself and
every open sublattice `M` of it (a `ℤ_p`-submodule `M ⊆ log (O_E^×)` with
`p^n log (O_E^×) ⊆ M`) into itself is multiplication by a unit of `ℤ_p` on all of `E`. The
frame is `p* · O_E ⊆ log (O_E^×)`, and `log (O_E^×) ⊆ p^{-b} O_E` (`Bridge.lean`). -/
theorem ismRigid_level_scalar (φ : E →ₗ[ℤ_[p]] E)
    (honto : ∀ x ∈ ismLogLattice p k E ⊤, ∃ y ∈ ismLogLattice p k E ⊤, φ y = x)
    (hφ : ∀ M : Submodule ℤ_[p] E, (M : Set E) ⊆ ismLogLattice p k E ⊤ →
      (∃ n : ℕ, ∀ x ∈ ismLogLattice p k E ⊤, (p : ℤ_[p]) ^ n • x ∈ M) → ∀ x ∈ M, φ x ∈ M) :
    ∃ c : ℤ_[p]ˣ, ∀ x, φ x = (c : ℤ_[p]) • x := by
  let := spectralNorm.normedField ℚ_[p] E
  let := spectralNorm.normedAlgebra ℚ_[p] E
  have : CompleteSpace E := FiniteDimensional.completeSpace ℚ_[p] E
  have := padicBridge_isLocalRing p E
  have := padicBridge_maximalIdeal_liesOver p E
  have := unitVol_moduleFinite p E
  have := unitVol_isTorsionFree_field p E
  have : Module.Free ℤ_[p] (integralClosure ℤ_[p] E) :=
    IsIntegralClosure.module_free ℤ_[p] ℚ_[p] E (integralClosure ℤ_[p] E)
  -- the lattice is the image of the unit sphere
  have hΛ : ismLogLattice p k E ⊤ = extLogUnit '' {u : E | ‖u‖ = 1} := by
    rw [ismLogLattice, ← padicBridge_range_units_eq_unitSphere p E]
    congr 1
    ext x
    simp [ismUnitsIn]
  rw [hΛ] at honto hφ
  -- norms
  have hsm : ∀ (c : ℤ_[p]) (x : E), ‖c • x‖ = ‖c‖ * ‖x‖ := fun c x => by
    rw [Algebra.smul_def, norm_mul, padicBridge_norm_algebraMap_padicInt]
  have hpn : ∀ n : ℕ, ‖(p : ℤ_[p]) ^ n‖ = ((p : ℝ)⁻¹) ^ n := fun n => by
    rw [norm_pow, PadicInt.norm_p]
  set s : ℕ := padicLogPStar p with hsdef
  have hspos : (0 : ℝ) < (s : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Fact.out : p.Prime).pos (padicLog_pStar_ge (p := p))
  have hsn : ‖(s : E)‖ = (s : ℝ)⁻¹ := extLog_norm_pStar p
  have hs0 : (s : E) ≠ 0 := norm_ne_zero_iff.1 (by rw [hsn]; positivity)
  have hsE : ∀ z : E, (s : ℤ_[p]) • z = (s : E) * z := fun z => by
    rw [Algebra.smul_def, map_natCast]
  -- the frame `s · O_E`
  let O := integralClosure ℤ_[p] E
  let bO := Module.finBasis ℤ_[p] O
  let ι : (Fin (Module.finrank ℤ_[p] O) → ℤ_[p]) →ₗ[ℤ_[p]] E :=
    (s : ℤ_[p]) • (O.val.toLinearMap ∘ₗ bO.equivFun.symm.toLinearMap)
  have hι : ∀ y, ι y = (s : E) * ((bO.equivFun.symm y : O) : E) := fun y => hsE _
  have hιinj : Function.Injective ι := by
    intro y y' h
    rw [hι, hι] at h
    have h' := mul_left_cancel₀ hs0 h
    exact bO.equivFun.symm.injective (Subtype.ext h')
  have hlow : ∀ y, ι y ∈ extLogUnit '' {u : E | ‖u‖ = 1} := by
    intro y
    have hz : ‖((bO.equivFun.symm y : O) : E)‖ ≤ 1 := padicBridge_norm_le_one p E _
    rw [hι]
    exact (extLogShell_mem_iff p).1 (extLogShell_unitBall_subset p hz)
  have hsmall : ∀ w : E, ‖w‖ ≤ (s : ℝ)⁻¹ → ∃ y, ι y = w := by
    intro w hw
    have hz : ‖(s : E)⁻¹ * w‖ ≤ 1 := by
      rw [norm_mul, norm_inv, hsn, inv_inv]
      calc (s : ℝ) * ‖w‖ ≤ s * (s : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hw hspos.le
        _ = 1 := mul_inv_cancel₀ hspos.ne'
    have hzO : (s : E)⁻¹ * w ∈ O := (padicBridge_mem_integralClosure_iff p E _).2 hz
    refine ⟨bO.equivFun ⟨_, hzO⟩, ?_⟩
    rw [hι, LinearEquiv.symm_apply_apply]
    show (s : E) * ((s : E)⁻¹ * w) = w
    rw [← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hpow : ∀ R : ℝ, ∃ m : ℕ, ((p : ℝ)⁻¹) ^ m * R ≤ (s : ℝ)⁻¹ := by
    intro R
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one
      (div_pos (inv_pos.2 hspos) (by positivity : (0 : ℝ) < |R| + 1)) hp1
    refine ⟨m, ?_⟩
    have h0 : 0 ≤ ((p : ℝ)⁻¹) ^ m := by positivity
    calc ((p : ℝ)⁻¹) ^ m * R ≤ ((p : ℝ)⁻¹) ^ m * (|R| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self R]) h0
      _ ≤ (s : ℝ)⁻¹ / (|R| + 1) * (|R| + 1) :=
          mul_le_mul_of_nonneg_right hm.le (by positivity)
      _ = (s : ℝ)⁻¹ := div_mul_cancel₀ _ (by positivity)
  -- the upper bound `log (O_E^×) ⊆ p^{-b} O_E`
  have hB : ∃ B : ℝ, ∀ x ∈ extLogUnit '' {u : E | ‖u‖ = 1}, ‖x‖ ≤ B := by
    obtain ⟨-, hupb⟩ := padicBridge_extLogUnit_image_bounds p E (IsLocalRing.maximalIdeal O)
    rw [padicBridge_range_units_eq_unitSphere] at hupb
    exact ⟨_, fun x hx => hupb hx⟩
  obtain ⟨B, hB⟩ := hB
  have hup : ∃ m : ℕ, ∀ x ∈ extLogUnit '' {u : E | ‖u‖ = 1}, ∃ y,
      (p : ℤ_[p]) ^ m • x = ι y := by
    obtain ⟨m, hm⟩ := hpow B
    refine ⟨m, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := hsmall ((p : ℤ_[p]) ^ m • x) (by
      rw [hsm, hpn]
      exact (mul_le_mul_of_nonneg_left (hB x hx) (by positivity)).trans hm)
    exact ⟨y, hy.symm⟩
  obtain ⟨c0, hc0⟩ := ismRigid_frame_scalar p ι hιinj _ hlow hup φ hφ
  -- extend from the frame to `E`
  have hall : ∀ v : E, φ v = c0 • v := by
    intro v
    obtain ⟨m, hm⟩ := hpow ‖v‖
    obtain ⟨y, hy⟩ := hsmall ((p : ℤ_[p]) ^ m • v) (by rw [hsm, hpn]; exact hm)
    have h1 : (p : ℤ_[p]) ^ m • φ v = (p : ℤ_[p]) ^ m • (c0 • v) := by
      rw [← map_smul, ← hy, hc0, hy, smul_comm]
    have hne : algebraMap ℤ_[p] E ((p : ℤ_[p]) ^ m) ≠ 0 := by
      rw [← norm_ne_zero_iff, padicBridge_norm_algebraMap_padicInt, hpn]
      exact pow_ne_zero _ (inv_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
    rw [Algebra.smul_def, Algebra.smul_def ((p : ℤ_[p]) ^ m)] at h1
    exact mul_left_cancel₀ hne h1
  -- the scalar is a unit: otherwise `p*` lies in `c0^n log (O_E^×)`, of norm `≤ ‖c0‖^n B`
  have hcu : IsUnit c0 := by
    by_contra hnu
    have hlt : ‖c0‖ < 1 :=
      lt_of_le_of_ne (PadicInt.norm_le_one c0) (fun h => hnu (PadicInt.isUnit_iff.2 h))
    have hw : (s : E) ∈ extLogUnit '' {u : E | ‖u‖ = 1} := by
      have h := (extLogShell_mem_iff p).1
        (extLogShell_unitBall_subset p (show ‖(1 : E)‖ ≤ 1 by rw [norm_one]))
      rwa [mul_one] at h
    have hit : ∀ n : ℕ, ∃ y ∈ extLogUnit '' {u : E | ‖u‖ = 1}, (s : E) = c0 ^ n • y := by
      intro n
      induction n with
      | zero => exact ⟨_, hw, by rw [pow_zero, one_smul]⟩
      | succ n ih =>
        obtain ⟨y, hy, hye⟩ := ih
        obtain ⟨z, hz, hzy⟩ := honto y hy
        refine ⟨z, hz, ?_⟩
        rw [hye, ← hzy, hall, smul_smul, pow_succ]
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
      (div_pos (inv_pos.2 hspos) (by positivity : (0 : ℝ) < |B| + 1)) hlt
    obtain ⟨y, hy, hye⟩ := hit n
    have h1 : ‖(s : E)‖ ≤ ‖c0‖ ^ n * B := by
      rw [hye, hsm, norm_pow]
      exact mul_le_mul_of_nonneg_left (hB y hy) (by positivity)
    have h2 : ‖c0‖ ^ n * B < (s : ℝ)⁻¹ := by
      calc ‖c0‖ ^ n * B ≤ ‖c0‖ ^ n * (|B| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [le_abs_self B]) (by positivity)
        _ < (s : ℝ)⁻¹ / (|B| + 1) * (|B| + 1) := mul_lt_mul_of_pos_right hn (by positivity)
        _ = (s : ℝ)⁻¹ := div_mul_cancel₀ _ (by positivity)
    rw [hsn] at h1
    linarith
  exact ⟨hcu.unit, fun x => by rw [IsUnit.unit_spec]; exact hall x⟩

end Level

/-! ## 3. All finite levels: the theorem conditional on class field theory -/

section Family

variable (p : ℕ) [Fact p.Prime] (Ω : Type*) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra ℤ_[p] Ω]
  [IsScalarTower ℤ_[p] ℚ_[p] Ω]

/-- **A compatible family over all finite levels** (base `ℚ_p`), the least structure that states
it: a map `Φ` of the ambient field `Ω` such that, for every finite level `F` (a finite
dimensional intermediate field `ℚ_p ⊆ F ⊆ Ω`, Galois or not), some element of
`ismFiniteLevel p ℚ_[p] F` agrees with `Φ` on `F`. Compatibility with restriction holds because
one map `Φ` is restricted. `IsmFiniteLevel.lean` defines no family; this is the definition used
here. -/
def ismRigidFamily (Φ : Ω → Ω) : Prop :=
  ∀ (F : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] F],
    ∃ φ ∈ ismFiniteLevel p ℚ_[p] F, ∀ x : F, ((φ x : F) : Ω) = Φ x

/-- **The existence theorem of local class field theory, in lattice form** (a classical theorem
that is not in Mathlib or in this library; it is a named hypothesis of the theorems below,
never proved here). For every finite level `F` and every open sublattice `M` of
`log (O_F^×)` (a `ℤ_p`-submodule `M ⊆ log (O_F^×)` containing `p^n log (O_F^×)` for some `n`)
there is a finite level `E ⊇ F` such that the sum over the `ℚ_p`-automorphisms of `E` that fix
`F` maps `log (O_E^×)` onto `M`, compared inside `Ω`. On paper (the draft's Step 3): take `E` the
class field of `π^ℤ U_M`, `U_M` the preimage of `M` in `O_F^×`; then `N_{E/F}(O_E^×) = U_M` and
`Tr_{E/F} ∘ log = log ∘ N_{E/F}`. -/
def ismRigidClassFieldClaim : Prop :=
  ∀ (F : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] F] (M : Submodule ℤ_[p] F),
    (M : Set F) ⊆ ismLogLattice p ℚ_[p] F ⊤ →
    (∃ n : ℕ, ∀ x ∈ ismLogLattice p ℚ_[p] F ⊤, (p : ℤ_[p]) ^ n • x ∈ M) →
    ∃ (E : IntermediateField ℚ_[p] Ω) (_ : FiniteDimensional ℚ_[p] E), F ≤ E ∧
      ∃ T : Finset (E ≃ₐ[ℚ_[p]] E), (∀ g, g ∈ T ↔ ∀ x : E, (x : Ω) ∈ F → g x = x) ∧
        (fun y : E => (y : Ω)) '' ((fun x => ∑ g ∈ T, g x) '' ismLogLattice p ℚ_[p] E ⊤) =
          (fun y : F => (y : Ω)) '' (M : Set F)

/-- **Every open sublattice is preserved** (the draft's Steps 2 and 3, the second assumed). Under
`ismRigidClassFieldClaim`, if `Φ` is a compatible family and `φ : F → F` agrees with `Φ` on the
level `F`, then `φ` maps every open sublattice of `log (O_F^×)` into itself. -/
theorem ismRigid_level_preserves (hCFT : ismRigidClassFieldClaim p Ω) {Φ : Ω → Ω}
    (hΦ : ismRigidFamily p Ω Φ) (F : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] F]
    (φ : F →ₗ[ℤ_[p]] F) (hφΦ : ∀ x : F, ((φ x : F) : Ω) = Φ x) (M : Submodule ℤ_[p] F)
    (hMΛ : (M : Set F) ⊆ ismLogLattice p ℚ_[p] F ⊤)
    (hMo : ∃ n : ℕ, ∀ x ∈ ismLogLattice p ℚ_[p] F ⊤, (p : ℤ_[p]) ^ n • x ∈ M) :
    ∀ x ∈ M, φ x ∈ M := by
  obtain ⟨E, hE, -, T, -, hT⟩ := hCFT F M hMΛ hMo
  obtain ⟨ψ, hψ, hψΦ⟩ := hΦ E
  intro x hx
  have h1 : (x : Ω) ∈ (fun y : E => (y : Ω)) ''
      ((fun z => ∑ g ∈ T, g z) '' ismLogLattice p ℚ_[p] E ⊤) := by
    rw [hT]
    exact ⟨x, hx, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ := h1
  have h2 := ismWild_finiteLevel_trace_image p ℚ_[p] E hψ T ⊤ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  have h3 : ((φ x : F) : Ω) ∈ (fun y : F => (y : Ω)) '' (M : Set F) := by
    rw [← hT]
    refine ⟨_, h2, ?_⟩
    simp only at hyx ⊢
    rw [hψΦ, hyx, hφΦ]
  obtain ⟨m, hm, hmx⟩ := h3
  rwa [← Subtype.ext hmx]

/-- **The conditional theorem** (the forward direction of the draft's Proposition 3.3 for
`k = ℚ_p`). Under `ismRigidClassFieldClaim`, every compatible family `Φ` over all finite levels
acts on every finite level by one and the same unit scalar `c ∈ ℤ_p^×`. The hypothesis is the
existence theorem of local class field theory on the actual fields; it is not "the map preserves
all sublattices", which is proved from it. -/
theorem ismRigid_family_scalar (hCFT : ismRigidClassFieldClaim p Ω) (Φ : Ω → Ω)
    (hΦ : ismRigidFamily p Ω Φ) :
    ∃ c : ℤ_[p]ˣ, ∀ (F : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] F] (x : F),
      Φ x = (c : ℤ_[p]) • (x : Ω) := by
  have hlev : ∀ (F : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] F],
      ∃ c : ℤ_[p]ˣ, ∀ x : F, Φ x = (c : ℤ_[p]) • (x : Ω) := by
    intro F _
    obtain ⟨φ, hφ, hφΦ⟩ := hΦ F
    obtain ⟨c, hc⟩ := ismRigid_level_scalar p ℚ_[p] F φ.toLinearMap
      (fun x hx => by
        rw [← hφ.2 ⊤] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨y, hy, rfl⟩)
      (fun M h1 h2 => ismRigid_level_preserves p Ω hCFT hΦ F φ.toLinearMap hφΦ M h1 h2)
    exact ⟨c, fun x => by rw [← hφΦ]; exact congrArg Subtype.val (hc x)⟩
  have : FiniteDimensional ℚ_[p] (⊥ : IntermediateField ℚ_[p] Ω) :=
    Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_bot]; norm_num)
  obtain ⟨c, hc⟩ := hlev ⊥
  refine ⟨c, fun F _ x => ?_⟩
  obtain ⟨cF, hcF⟩ := hlev F
  have h1 : (cF : ℤ_[p]) • (1 : Ω) = (c : ℤ_[p]) • (1 : Ω) := by
    have a := hcF 1
    have b := hc 1
    simp only [OneMemClass.coe_one] at a b
    exact a.symm.trans b
  rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] Ω,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] Ω (c : ℤ_[p])] at h1
  have h3 := (algebraMap ℚ_[p] Ω).injective h1
  have h4 : (cF : ℤ_[p]) = c := Subtype.ext (by simpa using h3)
  rw [hcF x, h4]

end Family

/-! ## 4. The candidate at a field level -/

section Candidate

variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω]

/-- The coordinates `(a, b) ↦ a + b s` of the field `ℚ_p(s)` inside `Ω`: the bridge from the
coordinate model of `IUT.PaperII.IsmFiniteLevel` (where `s = √2`) to the field. -/
def ismRigidCoord (s : Ω) (x : ℚ_[p] × ℚ_[p]) : Ω :=
  algebraMap ℚ_[p] Ω x.1 + algebraMap ℚ_[p] Ω x.2 * s

/-- The coordinates are injective when `s ∉ ℚ_p`. -/
theorem ismRigidCoord_injective (s : Ω) (hs : ∀ q : ℚ_[p], algebraMap ℚ_[p] Ω q ≠ s) :
    Function.Injective (ismRigidCoord (p := p) s) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [ismRigidCoord] at h
  by_cases hb : b = b'
  · subst hb
    have h' : algebraMap ℚ_[p] Ω a = algebraMap ℚ_[p] Ω a' := add_right_cancel h
    rw [(algebraMap ℚ_[p] Ω).injective h']
  · exfalso
    have hne : algebraMap ℚ_[p] Ω (b - b') ≠ 0 :=
      (map_ne_zero (algebraMap ℚ_[p] Ω)).2 (sub_ne_zero.2 hb)
    apply hs ((a' - a) / (b - b'))
    rw [map_div₀, div_eq_iff hne, map_sub, map_sub]
    linear_combination -h

/-- **The candidate is not a restriction, at a field level.** Let `s ∈ Ω`, `s ∉ ℚ_p`, and let
`E` be a finite level with a finite set `T` of `ℚ_p`-automorphisms and an intermediate field `L`
such that the trace image `∑_{g ∈ T} g (log (O_L^×))` is the image of `ismWildDiagLattice p`
under `(a, b) ↦ a + b s` (hypothesis `hE`; for `p = 5`, `s = √2`, it is the existence theorem of
local class field theory for the sublattice `{5(a + b√2) : a + b ≡ 0 mod 5}` of
`log (O_K^×) = 5 O_K`, argued on paper). Then no element of `ismFiniteLevel p ℚ_[p] E` acts on
`ℚ_p(s)` as `candH`, `a + b s ↦ a + 2 b s`. -/
theorem ismRigid_candH_not_restriction [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω]
    (s : Ω) (hs : ∀ q : ℚ_[p], algebraMap ℚ_[p] Ω q ≠ s)
    (E : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] E]
    (hE : ∃ (T : Finset (E ≃ₐ[ℚ_[p]] E)) (L : IntermediateField ℚ_[p] E),
      (fun y : E => (y : Ω)) '' ((fun x => ∑ g ∈ T, g x) '' ismLogLattice p ℚ_[p] E L) =
        ismRigidCoord s '' ismWildDiagLattice p) :
    ¬ ∃ φ ∈ ismFiniteLevel p ℚ_[p] E, ∀ (x : ℚ_[p] × ℚ_[p]) (y : E),
      (y : Ω) = ismRigidCoord s x → ((φ y : E) : Ω) = ismRigidCoord s (candH x) := by
  rintro ⟨φ, hφ, hφh⟩
  obtain ⟨T, L, hT⟩ := hE
  have hmem := (ismWild_candH_not_preserve (p := p)).1
  have h1 : ismRigidCoord s ((p : ℚ_[p]), -(p : ℚ_[p])) ∈ (fun y : E => (y : Ω)) ''
      ((fun x => ∑ g ∈ T, g x) '' ismLogLattice p ℚ_[p] E L) := by
    rw [hT]
    exact ⟨_, hmem, rfl⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := h1
  have h2 := ismWild_finiteLevel_trace_image p ℚ_[p] E hφ T L ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have h3 : ((φ (∑ g ∈ T, g z) : E) : Ω) ∈ ismRigidCoord s '' ismWildDiagLattice p := by
    rw [← hT]
    exact ⟨_, h2, rfl⟩
  rw [hφh _ _ hz'] at h3
  obtain ⟨w, hw, hwe⟩ := h3
  rw [ismRigidCoord_injective s hs hwe] at hw
  exact (ismWild_candH_not_preserve (p := p)).2 hw

end Candidate

section Five

/-- `2` is not a square in `ZMod 5`. -/
theorem ismRigid_zmod_five_sq_ne_two : ∀ t : ZMod 5, t ^ 2 ≠ ((2 : ℕ) : ZMod 5) := by
  decide

/-- `2` is not a square in `ℚ_5`: a square root would lie in `ℤ_5` and reduce to a square root
of `2` in `ZMod 5`. -/
theorem ismRigid_two_not_square {p : ℕ} [Fact p.Prime] (hp : p = 5) (q : ℚ_[p]) :
    q ^ 2 ≠ 2 := by
  subst hp
  intro h
  have h2 : ‖(2 : ℚ_[5])‖ = 1 := cand_norm_two (p := 5) (by norm_num)
  have hq : ‖q‖ ≤ 1 := by
    have : ‖q‖ ^ 2 = 1 := by rw [← norm_pow, h, h2]
    nlinarith [norm_nonneg q]
  have hz : (⟨q, hq⟩ : ℤ_[5]) ^ 2 = ((2 : ℕ) : ℤ_[5]) :=
    Subtype.ext (show q ^ 2 = ((2 : ℕ) : ℚ_[5]) by rw [h]; norm_num)
  have h5 : PadicInt.toZMod (⟨q, hq⟩ : ℤ_[5]) ^ 2 = ((2 : ℕ) : ZMod 5) :=
    (map_pow (PadicInt.toZMod (p := 5)) _ 2).symm.trans
      ((congrArg (PadicInt.toZMod (p := 5)) hz).trans (map_natCast _ 2))
  exact ismRigid_zmod_five_sq_ne_two _ h5

/-- **The candidate at `ℚ_5(√2)`.** For `s ∈ Ω` with `s ^ 2 = 2` and a finite level `E` with the
trace hypothesis `hE` of `ismRigid_candH_not_restriction` (`p = 5`), no element of
`ismFiniteLevel 5 ℚ_[5] E` acts on `ℚ_5(s)` as `candH`. -/
theorem ismRigid_candH_not_restriction_five {p : ℕ} [Fact p.Prime] (hp : p = 5) {Ω : Type*}
    [Field Ω] [Algebra ℚ_[p] Ω] [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω] (s : Ω)
    (hs2 : s ^ 2 = 2) (E : IntermediateField ℚ_[p] Ω) [FiniteDimensional ℚ_[p] E]
    (hE : ∃ (T : Finset (E ≃ₐ[ℚ_[p]] E)) (L : IntermediateField ℚ_[p] E),
      (fun y : E => (y : Ω)) '' ((fun x => ∑ g ∈ T, g x) '' ismLogLattice p ℚ_[p] E L) =
        ismRigidCoord s '' ismWildDiagLattice p) :
    ¬ ∃ φ ∈ ismFiniteLevel p ℚ_[p] E, ∀ (x : ℚ_[p] × ℚ_[p]) (y : E),
      (y : Ω) = ismRigidCoord s x → ((φ y : E) : Ω) = ismRigidCoord s (candH x) :=
  ismRigid_candH_not_restriction s
    (fun q hq => ismRigid_two_not_square hp q
      ((algebraMap ℚ_[p] Ω).injective ((map_pow _ q 2).trans ((congrArg (· ^ 2) hq).trans
        (hs2.trans (map_ofNat (algebraMap ℚ_[p] Ω) 2).symm)))))
    E hE

end Five

end IUT.PaperII.IsmRigidity
