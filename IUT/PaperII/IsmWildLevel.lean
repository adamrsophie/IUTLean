import IUT.PaperII.IsmFiniteLevel

/-!
# IUT II: the trace test for `Ism`, and one candidate at a wildly ramified level, in coordinates

Sources. The page of IUT II was read for this file and checked against a rendered image; the
second item says how it was read:

* Mochizuki, *Inter-universal Teichmüller Theory II*, Example 1.8 (iv), page 39: `Ism(G)` is the
  compact topological group of `G`-equivariant automorphisms of the ind-topological module
  `O^{×μ}(G)` that, for each open subgroup `H ⊆ G`, preserve the "lattice" in `O^{×μ}(G)^H`
  determined by the image of `O^×(G)^H`; the same page names, as a second example of a closed
  subgroup, the image of the natural homomorphism from the profinite integers onto `ℤ_p^×`
  followed by the inclusion into `Ism`.
* manchichi (pseudonym), *Template Bounds and Recovery Obligations for IUT III, Corollary 3.12*,
  version 1.0, self-dated 17 November 2026, a public draft (repository
  `manchichi777-ux/iut-cor312-template-bounds`, tag `v1.0`), not a refereed paper: Section 3.3,
  Proposition 3.3 with its proof and Remark 3.4, and Section 7.4, question 5, read in the Markdown
  source of the tag.

The finite levels, the additive model through the logarithm and the readings of page 39 are
those of `IUT.PaperII.IsmFiniteLevel`; this file uses its `ismLevelGroup`, `ismFiniteLevel`,
`ismLogLattice` and `candH`.

## What is proved

1. `ismWild_trace_image`: an element of a level group `ismLevelGroup act Λ` maps the image of
   each lattice `Λ i` under a sum `x ↦ ∑_{g ∈ T} act g x` (a finite set `T` of group elements)
   into itself. `ismWild_finiteLevel_trace_image` is the instance `ismFiniteLevel p k E`. When
   `T` is a set of representatives of `Gal(E/k)` modulo `Gal(E/F)`, the sum restricted to `F` is
   the trace `Tr_{F/k}`, and the image of `log (O_F^×)` is `log N_{F/k}(O_F^×)`; that
   identification is not checked in Lean.
2. `ismWild_scalar_of_preimage`: over a commutative ring `R` with a sequence of ideals `I n` of
   intersection zero, an `R`-linear endomorphism `f` of `R^d` such that `f` maps `ψ⁻¹(I n)`
   into itself for every surjective linear form `ψ` and every `n` is multiplication by a scalar.
   `ismWild_padic_inter_eq_zero` supplies the ideals `p^n ℤ_p` for `R = ℤ_p`.
3. Model test in the coordinates `a + b√2 ↦ (a, b)` of `IUT.PaperII.IsmFiniteLevel`:
   `ismWildDiagLattice p` is the set of `(x₁, x₂)` with `‖x₁‖, ‖x₂‖ ≤ p⁻¹` and
   `‖x₁ + x₂‖ ≤ p⁻²`, the coordinate model of `{5(a + b√2) : a + b ≡ 0 mod 5}` inside
   `5 O_K`, `K = ℚ_5(√2)`. `ismWild_candH_not_preserve`: it contains `(p, −p)` and `candH`
   sends `(p, −p)` outside it. `ismWild_diag_preserve_congr`: a diagonal map `diag(a, b)`,
   `a, b ∈ ℤ_p`, that maps the set into itself has `‖a − b‖ ≤ p⁻¹`.

## What is not proved here

* That `ismWildDiagLattice 5` is `log N_{L/K}(O_L^×)` for the cyclic extension `L/K` of degree
  5 cut out by local class field theory from the norm group `⟨5⟩ × U`, `U` the units whose
  logarithm `5(a + b√2)` has `a + b ≡ 0 mod 5`; that `log (O_K^×) = 5 O_K`; the existence theorem
  of local class field theory; and that the trace of item 1 is the field trace. All of this is
  argued on paper and not checked in Lean.
* Hence no statement here says that `candH` is or is not the restriction of an element of a
  finite level group of the papers' fields. Item 3 is a statement about coordinate sets.
* Not checked in Lean: a paper argument. Under the readings of `IUT.PaperII.IsmFiniteLevel` with
  base `ℚ_p`, the existence theorem of local class field theory makes every open sublattice of the
  lattice of a finite level the image of the lattice of a higher level under a sum as in item 1;
  items 1 and 2, applied at every finite level, then give that an element of the group `Ism` of
  page 39 acts on the lattice of every finite level by one and the same scalar of `ℤ_p^×`.
  Proposition 3.3 of the draft cited above states the same argument for the standard realization of
  `O^{×μ}(G_k)` through the logarithm, `k` a finite extension of `ℚ_p`, with the conclusion
  `Ism(G_k) = ℤ_p^×`; the draft leaves open whether that realization is the one used in IUT III,
  Theorem 3.11. Page 39 names the image of the profinite integers in `ℤ_p^×` as a second example of
  a closed subgroup of `Ism`, and does not say whether `Ism` is larger.
* `IUT.PaperII.IsmRigidity` checks this argument in Lean with the existence theorem of local
  class field theory as an explicit hypothesis (`ismRigidClassFieldClaim`, not proved):
  `ismRigid_scalar` (a finite free `ℤ_p`-module, unconditional), `ismRigid_level_scalar` (one
  level, unconditional), `ismRigid_family_scalar` (all levels, conditional), and
  `ismRigid_candH_not_restriction_five` (the candidate, conditional on the trace lattice).
* A statement about an action is not a statement about IUT until the action is shown to be one
  the papers allow. Nothing here concerns Corollary 3.12.
-/

namespace IUT.PaperII.IsmWildLevel

/-! ## 1. Elements of a level group preserve trace images -/

section Trace

variable {R V G ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- **The trace test.** An element `φ` of the level group `ismLevelGroup act Λ` maps the image
of each lattice `Λ i` under `x ↦ ∑_{g ∈ T} act g x` into itself: `φ` commutes with each
`act g` and maps `Λ i` onto itself. -/
theorem ismWild_trace_image {act : G → V → V} {Λ : ι → Set V} {φ : V ≃ₗ[R] V}
    (hφ : φ ∈ IUT.PaperII.IsmFiniteLevel.ismLevelGroup act Λ) (T : Finset G) (i : ι) :
    φ '' ((fun x => ∑ g ∈ T, act g x) '' Λ i) ⊆ (fun x => ∑ g ∈ T, act g x) '' Λ i := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨φ x, ?_, ?_⟩
  · rw [← hφ.2 i]
    exact ⟨x, hx, rfl⟩
  · simp only [map_sum, hφ.1]

end Trace

section Paper

variable (p : ℕ) [Fact p.Prime] (k E : Type*) [Field k] [Field E] [Algebra k E]
  [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] [Algebra ℤ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] E]

omit [IsScalarTower ℤ_[p] ℚ_[p] E] in
/-- **The trace test at a finite level of `Ism`.** For an element `φ` of
`ismFiniteLevel p k E`, a finite set `T` of `k`-automorphisms of `E` and an intermediate field
`F`, `φ` maps the image of `log (O_F^×)` under `x ↦ ∑_{g ∈ T} g x` into itself. -/
theorem ismWild_finiteLevel_trace_image {φ : E ≃ₗ[ℤ_[p]] E}
    (hφ : φ ∈ IUT.PaperII.IsmFiniteLevel.ismFiniteLevel p k E) (T : Finset (E ≃ₐ[k] E))
    (F : IntermediateField k E) :
    φ '' ((fun x => ∑ g ∈ T, g x) '' IUT.PaperII.IsmFiniteLevel.ismLogLattice p k E F) ⊆
      (fun x => ∑ g ∈ T, g x) '' IUT.PaperII.IsmFiniteLevel.ismLogLattice p k E F :=
  ismWild_trace_image (act := fun (g : E ≃ₐ[k] E) (x : E) => g x) hφ T F

end Paper

/-! ## 2. Preserving all preimages of a separated family of ideals forces a scalar -/

section Scalar

/-- **Scalars from preimages.** Let `R` be a commutative ring and `I n` ideals of `R` whose
intersection is zero. If an `R`-linear endomorphism `f` of `R^d` maps `ψ⁻¹(I n)` into itself
for every surjective linear form `ψ : R^d → R` and every `n`, then `f` is multiplication by a
scalar. Used with `R = ℤ_p`, `I n = p^n ℤ_p`: the sets `ψ⁻¹(p^n ℤ_p)` are subgroups of finite
index of `ℤ_p^d`. -/
theorem ismWild_scalar_of_preimage {R : Type*} [CommRing R] {d : ℕ} (I : ℕ → Ideal R)
    (hI : ∀ r : R, (∀ n, r ∈ I n) → r = 0) (f : (Fin d → R) →ₗ[R] (Fin d → R))
    (hf : ∀ ψ : (Fin d → R) →ₗ[R] R, Function.Surjective ψ →
      ∀ n x, ψ x ∈ I n → ψ (f x) ∈ I n) :
    ∃ c : R, ∀ x, f x = c • x := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, fun x => Subsingleton.elim _ _⟩
  have hproj : ∀ i : Fin d, Function.Surjective (LinearMap.proj i : (Fin d → R) →ₗ[R] R) :=
    fun i r => ⟨Pi.single i r, by simp⟩
  have hoff : ∀ i j : Fin d, i ≠ j → f (Pi.single j 1) i = 0 := by
    intro i j hij
    apply hI
    intro n
    have h0 : (LinearMap.proj i : (Fin d → R) →ₗ[R] R) (Pi.single j 1) ∈ I n := by
      simp [hij]
    simpa using hf _ (hproj i) n _ h0
  have hdiag : ∀ i j : Fin d, f (Pi.single i 1) i = f (Pi.single j 1) j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rfl
    apply sub_eq_zero.1
    apply hI
    intro n
    let ψ : (Fin d → R) →ₗ[R] R :=
      (LinearMap.proj i : (Fin d → R) →ₗ[R] R) - (LinearMap.proj j : (Fin d → R) →ₗ[R] R)
    have hψ : Function.Surjective ψ := fun r =>
      ⟨Pi.single i r, by simp [ψ, Ne.symm hij]⟩
    have h0 : ψ (Pi.single i 1 + Pi.single j 1) ∈ I n := by
      have : ψ (Pi.single i 1 + Pi.single j 1) = 0 := by
        simp [ψ, hij, Ne.symm hij]
      rw [this]
      exact (I n).zero_mem
    have h1 := hf ψ hψ n _ h0
    have e : ψ (f (Pi.single i 1 + Pi.single j 1)) =
        f (Pi.single i 1) i - f (Pi.single j 1) j := by
      simp only [ψ, map_add, LinearMap.sub_apply, LinearMap.proj_apply,
        hoff j i (Ne.symm hij), hoff i j hij]
      ring
    rwa [e] at h1
  set c : R := f (Pi.single ⟨0, hd⟩ 1) ⟨0, hd⟩ with hc
  have hcol : ∀ j : Fin d, f (Pi.single j 1) = c • Pi.single j 1 := by
    intro j
    funext i
    by_cases hij : i = j
    · subst hij
      simp [hc, hdiag i ⟨0, hd⟩]
    · simp [hoff i j hij, hij]
  have key : f = c • LinearMap.id := by
    apply LinearMap.pi_ext
    intro j r
    have hs : (Pi.single j r : Fin d → R) = r • Pi.single j 1 := by
      funext i
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [hs, map_smul, hcol j, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]
  exact ⟨c, fun x => by simp [key]⟩

/-- The ideals `p^n ℤ_p` have intersection zero. -/
theorem ismWild_padic_inter_eq_zero (p : ℕ) [Fact p.Prime] (r : ℤ_[p])
    (hr : ∀ n, r ∈ (Ideal.span {(p : ℤ_[p]) ^ n} : Ideal ℤ_[p])) : r = 0 := by
  by_contra h
  have := (PadicInt.mem_span_pow_iff_le_valuation r h (r.valuation + 1)).1
    (hr (r.valuation + 1))
  omega

end Scalar

/-! ## 3. The candidate and one diagonal sublattice (model test) -/

section Candidate

variable {p : ℕ} [Fact p.Prime]

/-- The coordinate model of the index `p` sublattice `{p(a + b√2) : a + b ≡ 0 mod p}` of
`p O_K`: the pairs with `‖x₁‖ ≤ p⁻¹`, `‖x₂‖ ≤ p⁻¹` and `‖x₁ + x₂‖ ≤ p⁻²`. -/
def ismWildDiagLattice (p : ℕ) [Fact p.Prime] : Set (ℚ_[p] × ℚ_[p]) :=
  {x | ‖x.1‖ ≤ (p : ℝ)⁻¹ ∧ ‖x.2‖ ≤ (p : ℝ)⁻¹ ∧ ‖x.1 + x.2‖ ≤ ((p : ℝ) ^ 2)⁻¹}

theorem ismWild_p_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := by
  have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  positivity

omit [Fact p.Prime] in
theorem ismWild_sq_inv : ((p : ℝ) ^ 2)⁻¹ = (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := by
  rw [sq, mul_inv]

theorem ismWild_sq_inv_lt : ((p : ℝ) ^ 2)⁻¹ < (p : ℝ)⁻¹ := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [ismWild_sq_inv]
  have h2 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  nlinarith [ismWild_p_inv_pos (p := p)]

/-- **Model test.** The set `ismWildDiagLattice p` contains `(p, −p)` (the coordinates of
`p(1 − √2)`), and `candH` sends this point to `(p, −2p)`, which is outside the set. -/
theorem ismWild_candH_not_preserve :
    ((p : ℚ_[p]), -(p : ℚ_[p])) ∈ ismWildDiagLattice p ∧
      IUT.PaperII.IsmFiniteLevel.candH ((p : ℚ_[p]), -(p : ℚ_[p])) ∉ ismWildDiagLattice p := by
  refine ⟨⟨by simp [Padic.norm_p], by simp [Padic.norm_p], ?_⟩, ?_⟩
  · simp only [add_neg_cancel, norm_zero]
    positivity
  · rintro ⟨-, -, h⟩
    have e : (p : ℚ_[p]) + 2 * -(p : ℚ_[p]) = -(p : ℚ_[p]) := by ring
    simp only [IUT.PaperII.IsmFiniteLevel.candH, e, norm_neg, Padic.norm_p] at h
    exact absurd h (not_le.2 ismWild_sq_inv_lt)

/-- **Model test.** A diagonal map `(x₁, x₂) ↦ (a x₁, b x₂)` with `a, b ∈ ℤ_p` that maps
`ismWildDiagLattice p` into itself has `‖a − b‖ ≤ p⁻¹`, that is `a ≡ b mod p`. -/
theorem ismWild_diag_preserve_congr (a b : ℤ_[p])
    (h : ∀ x ∈ ismWildDiagLattice p,
      ((a : ℚ_[p]) * x.1, (b : ℚ_[p]) * x.2) ∈ ismWildDiagLattice p) :
    ‖(a : ℚ_[p]) - b‖ ≤ (p : ℝ)⁻¹ := by
  have hmem : ((p : ℚ_[p]), -(p : ℚ_[p])) ∈ ismWildDiagLattice p :=
    ismWild_candH_not_preserve.1
  obtain ⟨-, -, h3⟩ := h _ hmem
  have e : (a : ℚ_[p]) * (p : ℚ_[p]) + (b : ℚ_[p]) * -(p : ℚ_[p]) =
      ((a : ℚ_[p]) - b) * p := by ring
  simp only [e, norm_mul, Padic.norm_p, ismWild_sq_inv] at h3
  exact le_of_mul_le_mul_right h3 ismWild_p_inv_pos

end Candidate

end IUT.PaperII.IsmWildLevel
