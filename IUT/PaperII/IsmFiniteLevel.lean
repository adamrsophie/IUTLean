import IUT.PaperIV.LocalFields.UnitVolume

/-!
# IUT II: the group `Ism` at a finite Galois level, and a test of one candidate automorphism

Sources. Pages read for this file, all checked against rendered images:

* Mochizuki, *Inter-universal Teichmüller Theory II*, Example 1.8 (ii), (iii), (iv), pages 36
  to 39: `G ↷ O^▷(G)` is isomorphic to the natural action of `G_k` on `O^▷` of an algebraic
  closure of the local field `k` (top of page 37); `O^×(G)` is the subgroup of invertible
  elements, `O^μ(G)` its torsion subgroup, `O^{×μ}(G) = O^×(G) / O^μ(G)` (page 38); and, on page
  39, `Ism(G)` is the compact topological group of `G`-equivariant automorphisms of the
  ind-topological module `O^{×μ}(G)` that, for each open subgroup `H ⊆ G`, preserve the
  "lattice" in `O^{×μ}(G)^H` determined by the image of `O^×(G)^H`; `Ism` is the case where the
  closed subgroup `Γ^{×μ}` is all of `Ism(−)`.
* IUT II, Definition 4.9 (i), pages 153 and 154: a `×μ`-Kummer structure is an `Ism`-orbit of
  isomorphisms `O^{×μ}(G) ≅ O^{×μ}(A)` of ind-topological `G`-modules, determined by and
  determining the collection of submodules indexed by all open subgroups `H`. Definition 4.9
  (vii), page 158: morphisms of prime-strips are collections of isomorphisms of the constituent
  objects.
* *Inter-universal Teichmüller Theory III*, Proposition 1.2 (vi), page 32: an `Ism`-orbit of
  isomorphisms of the ind-topological modules `log(D_v) = {G_v ↷ k^∼(G_v)}`, compatible with the
  Galois actions, the log-shells and the log-volumes. Theorem 3.11, page 154: (Ind2) is the action
  of independent copies of `Ism` on each direct summand of the factors of the tensor packet.

## The objects

The additive model. Over a finite level the paper's module and lattices are replaced by their
images under the `p`-adic logarithm `extLogUnit` of `IUT.PaperIV.LocalFields.Logarithm`: for a
finite extension `E` of `ℚ_[p]` (spectral norm) and a subfield `k ⊆ E`, the lattice attached to
an intermediate field `F` is `log (O_F^×)`, with `O_F^× = O_E^× ∩ F` (`ismUnitsIn`,
`ismLogLattice`). `ismFiniteLevel p k E` is the group of `ℤ_p`-linear automorphisms of `E` that
commute with every `k`-automorphism of `E` and map each `log (O_F^×)` onto itself. It is the
special case of the general `ismLevelGroup` (equivariant automorphisms preserving a family of
subsets).

Readings, each a choice of this file: "preserve" is read as "map onto"; `ℤ_p`-linearity stands
for continuity of an additive map of `ℚ_p`-vector spaces; the transition between levels is
restriction. An element maps every fixed field onto itself
(`ismFiniteLevel_image_fixedField`); that the restriction lies in the level group of the
smaller field is not checked in Lean. No other transition condition is imposed, since page 39
imposes none.

## What is proved

1. `ismLevelGroup` is a subgroup; its elements preserve the fixed points of every set of group
   elements (`ismLevelGroup_image_fixed`); `ismFiniteLevel_image_fixedField` for fixed fields.
2. `ismLogUnit_eq_iff`: on the unit group of `O_E`, `log u = log v` exactly when `u v⁻¹` is a
   torsion element. So the top lattice `log (O_E^×)` is isomorphic to `O_E^× / μ(E)`, which
   stands for the lattice of `O^{×μ}(G)^H` at a finite level, written additively.
3. The unramified tower, group-ring part (`towerUnit_padic`): for an odd prime `p` and every even
   `n ≥ 1`, the element `(3 − σ)/2` of `ℤ_p[ℤ/2]` is the image of a unit of `ℤ_p[ℤ/n]` under the
   map induced by `ℤ/n → ℤ/2`. The unit is `1 + e`, `e = m⁻¹ ∑_{j ∈ ℤ/m} (−1)^j [j]` carried into
   `ℤ/n` by `j ↦ p^a j`, where `n = p^a m` with `p ∤ m` (`towerIdem_mul`: `e² = e`).
4. The candidate in coordinates (model tests): `candH (a, b) = (a, 2b)` (the map
   `a + b√2 ↦ a + 2b√2`) is additive, `ℤ_p`-linear, fixes `1`, commutes with
   `candSigma (a, b) = (a, −b)`, equals `(3 − σ)/2`, and maps every coordinate box onto itself
   (`p ≥ 5`). `candSplit_one_tensor_h`: in any commutative ring with an involution `σ` and `2`
   invertible, the splitting `x ⊗ y ↦ (x y, x σ(y))` turns `y ↦ (3y − σ y)/2` on the second
   factor into the matrix `[[3/2, −1/2], [−1/2, 3/2]]`, of determinant `2` (`cand_matrix_det`).
   `candMat_hull`: both coordinate projections of the image of `O × p^{−N} O` are `p^{−N} O`.
5. The level `E = K(√5)` in coordinates `1, √2, √5, √10` (model test): the diagonal map
   `diag(a, b, 1, 1)` with `a, b` units lies in the level group for the Klein four group and the
   five lattices of the intermediate fields (`ramDiag_extends`), and `diag(1, 2, 1, 2)` restricts
   to `candH` (`ramDiag_extends_candH`).

## What is not proved here

* The identification of `O^{×μ}(G)^H` with the field `k̄^H` through the logarithm (surjectivity of
  `log` from the units of an algebraic closure, and the passage to `H`-invariants) is not
  formalized; only the kernel statement 2 at a finite level is.
* Items 4 and 5 are coordinate models. That `O_K = ℤ_5[√2]`, that `log (O_K^×) = 5 O_K`, that the
  coordinate boxes are the balls of the spectral norm, and that the five lattices of item 5 are
  `log (O_F^×)` of the intermediate fields of `ℚ_5(√2, √5)`, are not formalized.
* That the level module of an unramified level is free of rank one over `ℤ_p[G]` (normal integral
  basis), that its equivariant automorphisms are the units of `ℤ_p[G]`, and that restriction is
  the induced map of unit groups, are not formalized; item 3 is the group-ring statement only.
* No other level is treated in Lean (abelian, tamely ramified or dihedral levels among them).
  The compactness of the level groups and the passage to the inverse limit over all finite
  levels are not formalized either.
* No statement here says that `candH` lies in the image of `Ism`. Items 4 and 5 are statements
  about coordinate models, not about the fields, and the levels treated here do not exclude
  `candH`. `IUT.PaperII.IsmWildLevel` treats a level that does, under the readings of this
  file with base `ℚ_5`:
  * checked in Lean there: `ismWild_trace_image` and `ismWild_finiteLevel_trace_image` (an
    element of a level group maps the image of each lattice under a sum over a finite set of
    group elements into itself); `ismWild_scalar_of_preimage` (a linear endomorphism of `R^d`
    that maps the preimage of each ideal of a family with intersection zero under every
    surjective linear form into itself is a scalar); `ismWild_candH_not_preserve` (`candH`
    does not map the coordinate model of an index `p` sublattice of `p O_K` into itself) and
    `ismWild_diag_preserve_congr` (a diagonal `diag(a, b)` that does has `a ≡ b mod p`);
  * argued on paper, not checked in Lean: the existence theorem of local class field theory,
    by which that sublattice, for `p = 5`, is the logarithm of the unit norm group
    `N_{L/K}(O_L^×)` of an abelian extension `L/K` of degree 5, and the identification of the
    coordinate sets with these logarithms (`log (O_K^×) = 5 O_K` among them);
  * the consequence, a paper argument not checked in Lean: at the abelian extension of
    `K = ℚ_5(√2)` with norm group `5^ℤ × μ_24 × (1 + 25 O_K)`, Galois of degree 50 over `ℚ_5`,
    `candH` is not the restriction of an element of the level group. So, under this reading of
    page 39, the statement that `candH` extends to every finite level does not hold. This
    concerns one reading of one definition and rests on a paper argument.
  * checked in Lean in `IUT.PaperII.IsmRigidity`: at a field level whose trace lattice is the
    sublattice above (the hypothesis `hE`, argued on paper and not proved), no element of the
    level group acts on `ℚ_5(√2)` as `candH` (`ismRigid_candH_not_restriction_five`); and,
    with the existence theorem of local class field theory as a named hypothesis
    (`ismRigidClassFieldClaim`, not proved), every element of a family over all finite levels
    acts on every level by one scalar of `ℤ_p^×` (`ismRigid_family_scalar`).
    The hypothesis `hE` rests on a paper argument that is not checked in Lean; the rigidity
    argument is Proposition 3.3 of the public draft cited in `IUT.PaperII.IsmWildLevel`.
* Three obligations stay apart: whether an action is one the papers allow (the item above
  concerns one candidate under one reading), whether a region is one the papers produce, and
  whether a bound concerns the hull of the union over a whole orbit. A statement about an
  action or a region is not a statement about IUT until the first two are met. Nothing here
  concerns Corollary 3.12.
-/

namespace IUT.PaperII.IsmFiniteLevel

/-! ## 1. The level group of an action with a family of lattices -/

section Abstract

variable {R V G ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- **The level group.** For maps `act g : V → V` (`g ∈ G`) and subsets `Λ i ⊆ V`, the
`R`-linear automorphisms `φ` of `V` with `φ (g x) = g (φ x)` for all `g`, `x`, and
`φ (Λ i) = Λ i` for every `i`. -/
def ismLevelGroup (act : G → V → V) (Λ : ι → Set V) : Subgroup (V ≃ₗ[R] V) where
  carrier := {φ | (∀ g x, φ (act g x) = act g (φ x)) ∧ ∀ i, φ '' Λ i = Λ i}
  one_mem' := ⟨fun _ _ => rfl, fun _ => Set.image_id _⟩
  mul_mem' := by
    rintro φ ψ ⟨hφ, hΛφ⟩ ⟨hψ, hΛψ⟩
    refine ⟨fun g x => ?_, fun i => ?_⟩
    · show φ (ψ (act g x)) = act g (φ (ψ x))
      rw [hψ, hφ]
    · show (fun x => φ (ψ x)) '' Λ i = Λ i
      rw [← Set.image_image, hΛψ, hΛφ]
  inv_mem' := by
    rintro φ ⟨hφ, hΛφ⟩
    refine ⟨fun g x => ?_, fun i => ?_⟩
    · show φ.symm (act g x) = act g (φ.symm x)
      apply φ.injective
      rw [hφ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    · show φ.symm '' Λ i = Λ i
      conv_lhs => rw [← hΛφ i]
      exact φ.symm_image_image _

/-- Every element of the level group maps the set of points fixed by a set `H` of group elements
onto itself: restriction to a fixed subspace is well defined. -/
theorem ismLevelGroup_image_fixed {act : G → V → V} {Λ : ι → Set V}
    {φ : V ≃ₗ[R] V} (hφ : φ ∈ ismLevelGroup act Λ) (H : Set G) :
    φ '' {x | ∀ g ∈ H, act g x = x} = {x | ∀ g ∈ H, act g x = x} := by
  have key : ∀ ψ : V ≃ₗ[R] V, ψ ∈ ismLevelGroup act Λ →
      ψ '' {x | ∀ g ∈ H, act g x = x} ⊆ {x | ∀ g ∈ H, act g x = x} := by
    rintro ψ hψ _ ⟨x, hx, rfl⟩ g hg
    rw [← hψ.1, hx g hg]
  refine Set.Subset.antisymm (key φ hφ) fun x hx => ?_
  exact ⟨φ.symm x, key φ⁻¹ (inv_mem hφ) ⟨x, hx, rfl⟩, φ.apply_symm_apply x⟩

end Abstract

/-! ## 2. The paper's finite level, additive model -/

section Paper

variable (p : ℕ) [Fact p.Prime] (k E : Type*) [Field k] [Field E] [Algebra k E]
  [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] [Algebra ℤ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] E]

/-- The units of the intermediate field `F`: elements of `F` that are units of
`O_E = integralClosure ℤ_[p] E`. This is `O_F^×`, since `O_F = O_E ∩ F`. -/
def ismUnitsIn (F : IntermediateField k E) : Set E :=
  {x | x ∈ F ∧ ∃ u : (integralClosure ℤ_[p] E)ˣ, ((u : integralClosure ℤ_[p] E) : E) = x}

/-- **The lattice of an intermediate field**, additively: `log (O_F^×) ⊆ F ⊆ E`, with the
logarithm `extLogUnit` of the spectral norm of `E`. It stands for the image under `log` of the
lattice of page 39 at the open subgroup fixing `F`; that identification is not checked in
Lean. -/
noncomputable def ismLogLattice (F : IntermediateField k E) : Set E :=
  letI := spectralNorm.normedField ℚ_[p] E
  IUT.PaperIV.LocalFields.extLogUnit '' ismUnitsIn p k E F

/-- **The finite level of `Ism`** (IUT II page 39, additive model): the `ℤ_p`-linear
automorphisms of `E` commuting with every `k`-automorphism of `E` and mapping
`log (O_F^×)` onto itself for every intermediate field `k ⊆ F ⊆ E`. -/
noncomputable def ismFiniteLevel : Subgroup (E ≃ₗ[ℤ_[p]] E) :=
  ismLevelGroup (fun (g : E ≃ₐ[k] E) (x : E) => g x) (ismLogLattice p k E)

omit [IsScalarTower ℤ_[p] ℚ_[p] E] in
/-- **Transition maps are restrictions.** Every element of the finite level maps the fixed field
of each subgroup of `Gal(E/k)` onto itself. -/
theorem ismFiniteLevel_image_fixedField {φ : E ≃ₗ[ℤ_[p]] E} (hφ : φ ∈ ismFiniteLevel p k E)
    (H : Subgroup (E ≃ₐ[k] E)) :
    φ '' (IntermediateField.fixedField H : Set E) = IntermediateField.fixedField H := by
  have h := ismLevelGroup_image_fixed hφ (H : Set (E ≃ₐ[k] E))
  have hset : (IntermediateField.fixedField H : Set E) =
      {x | ∀ g ∈ (H : Set (E ≃ₐ[k] E)), g x = x} := by
    ext x
    exact IntermediateField.mem_fixedField_iff H x
  rw [hset]
  exact h

/-- **Units modulo torsion and the log lattice.** For units `u`, `v` of `O_E`,
`log u = log v` if and only if `u v⁻¹` has finite order. So `log` identifies
`O_E^× / μ(E)` with `log (O_E^×)`. -/
theorem ismLogUnit_eq_iff (u v : (integralClosure ℤ_[p] E)ˣ) :
    letI := spectralNorm.normedField ℚ_[p] E
    IUT.PaperIV.LocalFields.extLogUnit ((u : integralClosure ℤ_[p] E) : E) =
        IUT.PaperIV.LocalFields.extLogUnit ((v : integralClosure ℤ_[p] E) : E) ↔
      u * v⁻¹ ∈ CommGroup.torsion (integralClosure ℤ_[p] E)ˣ := by
  let := spectralNorm.normedField ℚ_[p] E
  let := spectralNorm.normedAlgebra ℚ_[p] E
  rw [← IUT.PaperIV.LocalFields.unitVol_extLogUnit_eq_zero_iff p E]
  have hn : ∀ w : (integralClosure ℤ_[p] E)ˣ, ‖((w : integralClosure ℤ_[p] E) : E)‖ = 1 :=
    fun w => (IUT.PaperIV.LocalFields.padicBridge_isUnit_iff p E _).1 w.isUnit
  have hmul : ((u * v⁻¹ : (integralClosure ℤ_[p] E)ˣ) : integralClosure ℤ_[p] E) =
      ((u : integralClosure ℤ_[p] E) : E) * ((v⁻¹ : (integralClosure ℤ_[p] E)ˣ) :
        integralClosure ℤ_[p] E) := rfl
  have hinv : IUT.PaperIV.LocalFields.extLogUnit
      (((v⁻¹ : (integralClosure ℤ_[p] E)ˣ) : integralClosure ℤ_[p] E) : E) =
      - IUT.PaperIV.LocalFields.extLogUnit ((v : integralClosure ℤ_[p] E) : E) := by
    have h1 := IUT.PaperIV.LocalFields.unitVol_extLogUnit_mul p (hn v) (hn v⁻¹)
    have h2 : ((v : integralClosure ℤ_[p] E) : E) *
        (((v⁻¹ : (integralClosure ℤ_[p] E)ˣ) : integralClosure ℤ_[p] E) : E) = 1 := by
      rw [← MulMemClass.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      rfl
    rw [h2, IUT.PaperIV.LocalFields.unitVol_extLogUnit_one p] at h1
    linear_combination -h1
  rw [hmul, IUT.PaperIV.LocalFields.unitVol_extLogUnit_mul p (hn u) (hn v⁻¹), hinv]
  constructor
  · intro h; rw [h]; ring
  · intro h; linear_combination h

end Paper

/-! ## 3. The unramified tower: lifting `(3 − σ)/2` through `ℤ_p[ℤ/n] → ℤ_p[ℤ/2]` -/

section GroupRing

variable {R : Type*} [CommRing R]

theorem zmod2_one_ne : (1 : ZMod 2) ≠ 0 := by decide

theorem zmod2_one_add : (1 : ZMod 2) + 1 = 0 := by decide

theorem zmod2_cases : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide

/-- Reduction `ℤ/m → ℤ/2` for even `m`. -/
def towerSign (m : ℕ) (hm : 2 ∣ m) : ZMod m →+ ZMod 2 :=
  (ZMod.castHom hm (ZMod 2)).toAddMonoidHom

/-- The character `j ↦ (−1)^j` of `ℤ/m`, `m` even, with values in `R`. -/
def towerChar (m : ℕ) (hm : 2 ∣ m) (j : ZMod m) : R :=
  if towerSign m hm j = 0 then 1 else -1

theorem towerChar_add (m : ℕ) (hm : 2 ∣ m) (a b : ZMod m) :
    (towerChar m hm (a + b) : R) = towerChar m hm a * towerChar m hm b := by
  unfold towerChar
  rw [map_add]
  rcases zmod2_cases (towerSign m hm a) with h | h <;>
    rcases zmod2_cases (towerSign m hm b) with h' | h' <;>
    simp [h, h', zmod2_one_add]

/-- `c ∑_{j ∈ ℤ/m} (−1)^j [j]` in `R[ℤ/m]`; for `c = m⁻¹` it is the idempotent of the
character `(−1)^j`. -/
noncomputable def towerIdem (m : ℕ) [NeZero m] (hm : 2 ∣ m) (c : R) :
    AddMonoidAlgebra R (ZMod m) :=
  ∑ j : ZMod m, AddMonoidAlgebra.single j (c * towerChar m hm j)

/-- `e² = e` when `m c = 1`. -/
theorem towerIdem_mul (m : ℕ) [NeZero m] (hm : 2 ∣ m) (c : R) (hc : (m : R) * c = 1) :
    towerIdem m hm c * towerIdem m hm c = towerIdem m hm c := by
  unfold towerIdem
  rw [Finset.sum_mul_sum]
  simp only [AddMonoidAlgebra.single_mul_single]
  have h1 : ∀ a : ZMod m, ∑ b : ZMod m,
      AddMonoidAlgebra.single (a + b) (c * towerChar m hm a * (c * towerChar m hm b)) =
      ∑ j : ZMod m, AddMonoidAlgebra.single j (c * (c * (towerChar m hm j : R))) := by
    intro a
    refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun b => ?_
    simp only [Equiv.coe_addLeft]
    congr 1
    rw [towerChar_add]
    ring
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_const, Finset.card_univ, ZMod.card]
  rw [← Finset.sum_nsmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [AddMonoidAlgebra.smul_single]
  congr 1
  rw [nsmul_eq_mul, ← mul_assoc, ← mul_assoc, hc, one_mul]

/-- `1 + e` is a unit, with inverse `1 − e/2`. -/
theorem towerIdem_unit (m : ℕ) [NeZero m] (hm : 2 ∣ m) (c c2 : R) (hc : (m : R) * c = 1)
    (hc2 : 2 * c2 = 1) :
    (1 + towerIdem m hm c) * (1 - AddMonoidAlgebra.single 0 c2 * towerIdem m hm c) = 1 := by
  have he := towerIdem_mul m hm c hc
  have hs : AddMonoidAlgebra.single (0 : ZMod m) c2 + AddMonoidAlgebra.single 0 c2 = 1 := by
    rw [← AddMonoidAlgebra.single_add, AddMonoidAlgebra.one_def]
    congr 1
    linear_combination hc2
  linear_combination (-(AddMonoidAlgebra.single (0 : ZMod m) c2)) * he -
    towerIdem m hm c * hs

theorem towerSign_add_one (m : ℕ) (hm : 2 ∣ m) (j : ZMod m) :
    towerSign m hm (j + 1) = towerSign m hm j + 1 := by
  rw [map_add]
  congr 1
  exact map_one (ZMod.castHom hm (ZMod 2))

/-- The image of `e` in `R[ℤ/2]` is `(1 − σ)/2`. -/
theorem towerIdem_image (m : ℕ) [NeZero m] (hm : 2 ∣ m) (c c2 : R) (hc : (m : R) * c = 1)
    (hc2 : 2 * c2 = 1) :
    AddMonoidAlgebra.mapDomainRingHom R (towerSign m hm) (towerIdem m hm c) =
      AddMonoidAlgebra.single 0 c2 - AddMonoidAlgebra.single 1 c2 := by
  classical
  unfold towerIdem
  rw [map_sum]
  simp only [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  set A : Finset (ZMod m) := Finset.univ.filter fun j => towerSign m hm j = 0 with hA
  set B : Finset (ZMod m) := Finset.univ.filter fun j => ¬ towerSign m hm j = 0 with hB
  have hterm : ∀ j : ZMod m, AddMonoidAlgebra.single (towerSign m hm j) (c * towerChar m hm j) =
      if towerSign m hm j = 0 then AddMonoidAlgebra.single 0 c
      else AddMonoidAlgebra.single 1 (-c) := by
    intro j
    unfold towerChar
    rcases zmod2_cases (towerSign m hm j) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const]
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun j _ => j + 1) ?_ ?_ ?_
    · intro j hj
      simp only [hA, hB, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [towerSign_add_one, hj, zero_add]
      exact zmod2_one_ne
    · intro a _ b _ h; simpa using h
    · intro b hb
      refine ⟨b - 1, ?_, by ring⟩
      simp only [hA, hB, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have hb1 : towerSign m hm b = 1 := (zmod2_cases _).resolve_left hb
      have h1 := towerSign_add_one m hm (b - 1)
      rw [sub_add_cancel, hb1] at h1
      have h2 := congrArg (fun t => t + 1) h1
      simp only [add_assoc, zmod2_one_add, add_zero] at h2
      exact h2.symm
  have hsum : A.card + B.card = m := by
    rw [hA, hB, Finset.card_filter_add_card_filter_not, Finset.card_univ, ZMod.card]
  have hN : (A.card : R) * c = c2 := by
    have hm2 : m = 2 * A.card := by omega
    have hm2' : (m : R) = 2 * (A.card : R) := by
      have h := congrArg (fun t : ℕ => (t : R)) hm2
      push_cast at h
      exact h
    have h2 : (2 : R) * ((A.card : R) * c) = 1 := by
      rw [← hc, hm2']; ring
    linear_combination c2 * h2 - ((A.card : R) * c) * hc2
  rw [← hAB, AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single, nsmul_eq_mul,
    nsmul_eq_mul, mul_neg, hN, sub_eq_add_neg, ← AddMonoidAlgebra.single_neg]

/-- The map `ℤ/m → ℤ/(d m)`, `j ↦ d j`. -/
def towerIncl (d m : ℕ) : ZMod m →+ ZMod (d * m) :=
  ZMod.lift m ⟨(Int.castAddHom (ZMod (d * m))).comp (AddMonoidHom.mulLeft (d : ℤ)), by
    show (((d : ℤ) * (m : ℤ) : ℤ) : ZMod (d * m)) = 0
    exact_mod_cast ZMod.natCast_self (d * m)⟩

/-- For odd `d`, reduction mod `2` after `j ↦ d j` is reduction mod `2`. -/
theorem towerSign_comp_incl (d m : ℕ) (hd : Odd d) (hm : 2 ∣ m) :
    (towerSign (d * m) (dvd_mul_of_dvd_right hm d)).comp (towerIncl d m) = towerSign m hm := by
  ext j
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective j
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, towerIncl, ZMod.lift_coe,
    Int.coe_castAddHom, AddMonoidHom.coe_mulLeft]
  simp only [towerSign, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_intCast,
    Int.cast_mul, Int.cast_natCast, map_mul, map_natCast]
  rw [hd.natCast_zmod_two, one_mul]

/-- The lift in `R[ℤ/(d m)]` for odd `d`, even `m`, `m` and `2` invertible in `R`. -/
theorem towerUnit_lift (d m : ℕ) [NeZero m] (hd : Odd d) (hm : 2 ∣ m) (c c2 : R)
    (hc : (m : R) * c = 1) (hc2 : 2 * c2 = 1) :
    ∃ u : (AddMonoidAlgebra R (ZMod (d * m)))ˣ,
      AddMonoidAlgebra.mapDomainRingHom R (towerSign (d * m) (dvd_mul_of_dvd_right hm d))
          (u : AddMonoidAlgebra R (ZMod (d * m))) =
        AddMonoidAlgebra.single 0 (1 + c2) - AddMonoidAlgebra.single 1 c2 := by
  have h1 := towerIdem_unit m hm c c2 hc hc2
  let u0 : (AddMonoidAlgebra R (ZMod m))ˣ :=
    ⟨1 + towerIdem m hm c, 1 - AddMonoidAlgebra.single 0 c2 * towerIdem m hm c, h1,
      by rw [mul_comm]; exact h1⟩
  refine ⟨Units.map (AddMonoidAlgebra.mapDomainRingHom R (towerIncl d m)).toMonoidHom u0, ?_⟩
  rw [Units.coe_map]
  change (AddMonoidAlgebra.mapDomainRingHom R (towerSign (d * m) _))
      ((AddMonoidAlgebra.mapDomainRingHom R (towerIncl d m)) (1 + towerIdem m hm c)) = _
  rw [← RingHom.comp_apply, ← AddMonoidAlgebra.mapDomainRingHom_comp,
    towerSign_comp_incl d m hd hm, map_add, map_one, towerIdem_image m hm c c2 hc hc2,
    AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_add]
  abel

/-- **The unramified tower, group-ring part.** For an odd prime `p` and every even `n ≠ 0`,
the element `(3 − σ)/2 = [0] + ([0] − [1])/2` of `ℤ_p[ℤ/2]` is the image of a unit of `ℤ_p[ℤ/n]`
under the map induced by reduction `ℤ/n → ℤ/2`. A statement about group rings: that the level
group of an unramified level is the unit group of `ℤ_p[ℤ/n]` is not checked in Lean. -/
theorem towerUnit_padic (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) (hn0 : n ≠ 0)
    (hn : 2 ∣ n) (c2 : ℤ_[p]) (hc2 : 2 * c2 = 1) :
    ∃ u : (AddMonoidAlgebra ℤ_[p] (ZMod n))ˣ,
      AddMonoidAlgebra.mapDomainRingHom ℤ_[p] (towerSign n hn)
          (u : AddMonoidAlgebra ℤ_[p] (ZMod n)) =
        AddMonoidAlgebra.single 0 (1 + c2) - AddMonoidAlgebra.single 1 c2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨a, m, hmp, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hp.one_lt.ne'
  have hm0 : m ≠ 0 := by rintro rfl; simp at hn0
  have : NeZero m := ⟨hm0⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hd : Odd (p ^ a) := hodd.pow
  have h2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
  have h2m : 2 ∣ m := (Nat.Coprime.pow_right a h2p).dvd_of_dvd_mul_left hn
  have hunit : IsUnit (m : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hmp
  obtain ⟨c, hc⟩ := hunit.exists_right_inv
  exact towerUnit_lift (p ^ a) m hd h2m c c2 hc hc2

end GroupRing

/-! ## 4. The candidate in coordinates `a + b√2 ↦ (a, b)` (model tests) -/

section Candidate

variable {p : ℕ} [Fact p.Prime]

theorem cand_norm_natCast {n : ℕ} (hn : 0 < n) (hnp : n < p) : ‖(n : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff]
  exact Nat.coprime_of_lt_prime hn.ne' hnp Fact.out

theorem cand_norm_two (hp : 3 < p) : ‖(2 : ℚ_[p])‖ = 1 := by
  simpa using cand_norm_natCast (p := p) (n := 2) (by norm_num) (by omega)

theorem cand_norm_three (hp : 3 < p) : ‖(3 : ℚ_[p])‖ = 1 := by
  simpa using cand_norm_natCast (p := p) (n := 3) (by norm_num) (by omega)

/-- The candidate `a + b√2 ↦ a + 2b√2` in the coordinates `(a, b)`. -/
noncomputable def candH (x : ℚ_[p] × ℚ_[p]) : ℚ_[p] × ℚ_[p] := (x.1, 2 * x.2)

/-- The conjugation `a + b√2 ↦ a − b√2` in coordinates. -/
noncomputable def candSigma (x : ℚ_[p] × ℚ_[p]) : ℚ_[p] × ℚ_[p] := (x.1, -x.2)

/-- The box `{‖a‖ ≤ r, ‖b‖ ≤ r}`; for `r = 1` it is the coordinate model of `O_K`. -/
def candBox (r : ℝ) : Set (ℚ_[p] × ℚ_[p]) := {x | ‖x.1‖ ≤ r ∧ ‖x.2‖ ≤ r}

theorem candH_add (x y : ℚ_[p] × ℚ_[p]) : candH (x + y) = candH x + candH y := by
  ext <;> simp [candH]; ring

theorem candH_smul (c : ℤ_[p]) (x : ℚ_[p] × ℚ_[p]) :
    candH ((c : ℚ_[p]) • x) = (c : ℚ_[p]) • candH x := by
  ext <;> simp [candH]; ring

theorem candH_one : candH ((1, 0) : ℚ_[p] × ℚ_[p]) = (1, 0) := by
  ext <;> simp [candH]

theorem candH_comm (x : ℚ_[p] × ℚ_[p]) : candH (candSigma x) = candSigma (candH x) := by
  ext <;> simp [candH, candSigma]

/-- `h = (3 − σ)/2`. -/
theorem candH_groupRing (x : ℚ_[p] × ℚ_[p]) :
    candH x = (2 : ℚ_[p])⁻¹ • ((3 : ℚ_[p]) • x - candSigma x) := by
  have h2 : (2 : ℚ_[p]) ≠ 0 := two_ne_zero
  ext <;> simp [candH, candSigma] <;> field_simp <;> ring

/-- For `p ≥ 5` the candidate maps every box onto itself; for `r = 1` and `r = p⁻¹` these are the
coordinate models of `O_K` and `p O_K`. -/
theorem candH_image_box (hp : 3 < p) (r : ℝ) : candH '' candBox r = candBox (p := p) r := by
  ext y
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    refine ⟨h1, ?_⟩
    simpa [candH, norm_mul, cand_norm_two hp] using h2
  · rintro ⟨h1, h2⟩
    refine ⟨(y.1, (2 : ℚ_[p])⁻¹ * y.2), ⟨h1, ?_⟩, ?_⟩
    · simpa [norm_mul, norm_inv, cand_norm_two hp] using h2
    · have h2' : (2 : ℚ_[p]) ≠ 0 := two_ne_zero
      ext <;> simp [candH, h2']

end Candidate

section Splitting

variable {K : Type*} [CommRing K]

/-- The splitting `x ⊗ y ↦ (x y, x σ(y))`. -/
def candSplit (σ : K →+* K) (x y : K) : K × K := (x * y, x * σ y)

/-- Under the splitting, `1 ⊗ h` with `h y = (3y − σ y)/2` is the matrix
`[[3/2, −1/2], [−1/2, 3/2]]` acting on the two coordinates. -/
theorem candSplit_one_tensor_h (σ : K →+* K) (hσ : ∀ z, σ (σ z) = z) (c2 : K)
    (hc2 : 2 * c2 = 1) (x y : K) :
    candSplit σ x (c2 * (3 * y - σ y)) =
      (c2 * (3 * (candSplit σ x y).1 - (candSplit σ x y).2),
        c2 * (3 * (candSplit σ x y).2 - (candSplit σ x y).1)) := by
  have h2 : σ c2 = c2 := by
    have h22 : σ 2 = 2 := map_ofNat σ 2
    have : σ 2 * σ c2 = 1 := by rw [← map_mul, hc2, map_one]
    rw [h22] at this
    linear_combination c2 * this - σ c2 * hc2
  simp only [candSplit, map_mul, map_sub, hσ, h2, map_ofNat]
  ext <;> ring

/-- The determinant of `[[3/2, −1/2], [−1/2, 3/2]]` is `2`. -/
theorem cand_matrix_det :
    Matrix.det !![(3 / 2 : ℚ), -1 / 2; -1 / 2, 3 / 2] = 2 := by
  rw [Matrix.det_fin_two_of]; norm_num

end Splitting

section Hull

variable {p : ℕ} [Fact p.Prime]

/-- The matrix `[[3/2, −1/2], [−1/2, 3/2]]` on `K × K`, `K` in coordinates. -/
noncomputable def candMat (z : (ℚ_[p] × ℚ_[p]) × (ℚ_[p] × ℚ_[p])) :
    (ℚ_[p] × ℚ_[p]) × (ℚ_[p] × ℚ_[p]) :=
  ((2 : ℚ_[p])⁻¹ • ((3 : ℚ_[p]) • z.1 - z.2), (2 : ℚ_[p])⁻¹ • ((3 : ℚ_[p]) • z.2 - z.1))

theorem cand_coord_le (hp : 3 < p) {a b : ℚ_[p]} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖(2 : ℚ_[p])⁻¹ * (3 * a - b)‖ ≤ r := by
  rw [norm_mul, norm_inv, cand_norm_two hp, inv_one, one_mul, sub_eq_add_neg]
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, cand_norm_three hp, one_mul]; exact ha
  · rw [norm_neg]; exact hb

/-- **The coordinate hull of the image of `O × r O`** (`r ≥ 1`, `p ≥ 5`): both coordinate
projections of the image under `candMat` are the box of radius `r`. With `r = p^N` this is the
coordinate form of the hull of the image of `O_K × p^{−N} O_K`; the identification of the boxes
with `O_K` and `p^{−N} O_K` is not checked in Lean. -/
theorem candMat_hull (hp : 3 < p) (r : ℝ) (hr : 1 ≤ r) :
    Prod.fst '' (candMat '' (candBox 1 ×ˢ candBox r)) = candBox (p := p) r ∧
      Prod.snd '' (candMat '' (candBox 1 ×ˢ candBox r)) = candBox (p := p) r := by
  have h2 : (2 : ℚ_[p]) ≠ 0 := two_ne_zero
  have h3 : (3 : ℚ_[p]) ≠ 0 := by
    intro h; have := cand_norm_three hp; rw [h, norm_zero] at this; exact zero_ne_one this
  constructor
  · ext y
    constructor
    · rintro ⟨_, ⟨z, ⟨⟨h1, h1'⟩, h4, h4'⟩, rfl⟩, rfl⟩
      exact ⟨cand_coord_le hp (h1.trans hr) h4, cand_coord_le hp (h1'.trans hr) h4'⟩
    · rintro ⟨hy1, hy2⟩
      refine ⟨_, ⟨((0, 0), (-2 * y.1, -2 * y.2)), ⟨⟨by simp, by simp⟩, ?_, ?_⟩, rfl⟩, ?_⟩
      · simpa [norm_mul, cand_norm_two hp] using hy1
      · simpa [norm_mul, cand_norm_two hp] using hy2
      · ext <;> simp [candMat]
  · ext y
    constructor
    · rintro ⟨_, ⟨z, ⟨⟨h1, h1'⟩, h4, h4'⟩, rfl⟩, rfl⟩
      exact ⟨cand_coord_le hp h4 (h1.trans hr), cand_coord_le hp h4' (h1'.trans hr)⟩
    · rintro ⟨hy1, hy2⟩
      refine ⟨_, ⟨((0, 0), (2 / 3 * y.1, 2 / 3 * y.2)), ⟨⟨by simp, by simp⟩, ?_, ?_⟩, rfl⟩, ?_⟩
      · simpa [norm_mul, norm_div, cand_norm_two hp, cand_norm_three hp] using hy1
      · simpa [norm_mul, norm_div, cand_norm_two hp, cand_norm_three hp] using hy2
      · ext <;> simp [candMat] <;> field_simp

end Hull

/-! ## 5. The level `K(√5)` in coordinates `1, √2, √5, √10` (model test) -/

section Ramified

variable {p : ℕ} [Fact p.Prime]

/-- The Klein four group `Gal(ℚ_5(√2, √5)/ℚ_5)`: `(b₁, b₂)` changes the sign of `√2` if `b₁`
and of `√5` if `b₂`; its value on the basis vector `i` of `1, √2, √5, √10`. -/
noncomputable def ramChar (g : Bool × Bool) (i : Fin 4) : ℚ_[p] :=
  (if g.1 = true ∧ (i = 1 ∨ i = 3) then -1 else 1) *
    (if g.2 = true ∧ (i = 2 ∨ i = 3) then -1 else 1)

/-- The Galois action in coordinates. -/
noncomputable def ramAct (g : Bool × Bool) (x : Fin 4 → ℚ_[p]) : Fin 4 → ℚ_[p] :=
  fun i => ramChar g i * x i

/-- Radii of the coordinate lattice that stands for `log (O_E^×) = 𝔭_E` (for `p = 5`): `5 ℤ_5`
on `1`, `√2`; `ℤ_5` on `√5`, `√10`. The identification is not checked in Lean. -/
noncomputable def ramRadius : Fin 4 → ℝ := ![(p : ℝ)⁻¹, (p : ℝ)⁻¹, 1, 1]

/-- Supports of the five intermediate fields `ℚ_5`, `ℚ_5(√2)`, `ℚ_5(√5)`, `ℚ_5(√10)`, `E`. -/
def ramSupport : Fin 5 → Finset (Fin 4) := ![{0}, {0, 1}, {0, 2}, {0, 3}, Finset.univ]

/-- The lattice with support `S`: coordinates in `S` bounded by `ramRadius`, others zero. -/
noncomputable def ramLattice (S : Finset (Fin 4)) : Set (Fin 4 → ℚ_[p]) :=
  {x | ∀ i, (i ∈ S → ‖x i‖ ≤ ramRadius (p := p) i) ∧ (i ∉ S → x i = 0)}

/-- The diagonal automorphism with nonzero entries `d i`. -/
noncomputable def ramDiag (d : Fin 4 → ℚ_[p]) (hd : ∀ i, d i ≠ 0) :
    (Fin 4 → ℚ_[p]) ≃ₗ[ℤ_[p]] (Fin 4 → ℚ_[p]) where
  toFun x i := d i * x i
  invFun x i := (d i)⁻¹ * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [Algebra.smul_def]; ring
  left_inv x := by ext i; simp [← mul_assoc, inv_mul_cancel₀ (hd i)]
  right_inv x := by ext i; simp [← mul_assoc, mul_inv_cancel₀ (hd i)]

/-- A diagonal automorphism with unit entries lies in the coordinate model of the level group
of `K(√5)`. -/
theorem ramDiag_mem (d : Fin 4 → ℚ_[p]) (hd : ∀ i, d i ≠ 0) (hn : ∀ i, ‖d i‖ = 1) :
    ramDiag d hd ∈ ismLevelGroup (R := ℤ_[p]) ramAct (fun j => ramLattice (ramSupport j)) := by
  refine ⟨fun g x => ?_, fun j => ?_⟩
  · ext i; simp only [ramDiag, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, ramAct]
    ring
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      refine ⟨fun hi => ?_, fun hi => ?_⟩
      · simpa [ramDiag, norm_mul, hn i] using (hx i).1 hi
      · simp [ramDiag, (hx i).2 hi]
    · intro hy
      refine ⟨(ramDiag d hd).symm y, fun i => ⟨fun hi => ?_, fun hi => ?_⟩, by simp⟩
      · simpa [ramDiag, norm_mul, norm_inv, hn i] using (hy i).1 hi
      · simp [ramDiag, (hy i).2 hi]

/-- **In the coordinate model, restriction to `K` is onto at this level**: every `diag(a, b)`
with unit entries on the coordinates `1, √2` extends to an element of the coordinate model of
the level group of `K(√5)`. -/
theorem ramDiag_extends (a b : ℚ_[p]) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ φ ∈ ismLevelGroup (R := ℤ_[p]) ramAct (fun j => ramLattice (ramSupport j)),
      ∀ x, φ x 0 = a * x 0 ∧ φ x 1 = b * x 1 := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  let d : Fin 4 → ℚ_[p] := ![a, b, 1, 1]
  have hd : ∀ i, d i ≠ 0 := by intro i; fin_cases i <;> simp [d, ha0, hb0]
  have hn : ∀ i, ‖d i‖ = 1 := by intro i; fin_cases i <;> simp [d, ha, hb]
  exact ⟨ramDiag d hd, ramDiag_mem d hd hn, fun x => ⟨rfl, rfl⟩⟩

/-- **In the coordinate model, the candidate extends to the level `K(√5)`** (`p ≥ 5`): an
element of the coordinate model of the level group restricts to `candH` on the coordinates
`1, √2`. This level does not exclude `candH`; `IUT.PaperII.IsmWildLevel` treats one that does
under the readings of this file, by a paper argument not checked in Lean. -/
theorem ramDiag_extends_candH (hp : 3 < p) :
    ∃ φ ∈ ismLevelGroup (R := ℤ_[p]) (ramAct (p := p)) (fun j => ramLattice (ramSupport j)),
      ∀ x, (φ x 0, φ x 1) = candH (x 0, x 1) := by
  obtain ⟨φ, hφ, h⟩ := ramDiag_extends (p := p) 1 2 (by simp) (cand_norm_two hp)
  exact ⟨φ, hφ, fun x => by rw [(h x).1, (h x).2, one_mul]; rfl⟩

end Ramified

end IUT.PaperII.IsmFiniteLevel
