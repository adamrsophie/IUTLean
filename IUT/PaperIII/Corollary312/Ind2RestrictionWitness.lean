import IUT.PaperIII.Corollary312.Ind2TensorTransport

/-!
# A restriction witness on a split quadratic packet

This finite-level model tests the restriction premise of `ind2Restricts_orbitHull`.
It does not assume the class field premise. Negating one input factor negates the
entire packet. A sign flip on just one split field is not a factorwise action.

Source context: Mochizuki, *Inter-universal Teichmüller Theory III*, Proposition 1.2 (vi),
page 32, Proposition 3.1, pages 92 and 93, and Theorem 3.11 (i), (ii), pages 154 and 155.
Pages read and checked against rendered images: 32, 92, 93, 154 and 155. The input
summand indexing motivates the model. The finite levels, signs, and regions are not
constructed by the reconstruction of the paper.

## Not proved

The realization of the reconstructed summands by these finite levels, the compatible-family
lifts and their pure tensor formula for the reconstructed action, and the class field premise
of the general hull theorem are not checked here. The regions are not reconstructed pilots.
-/

namespace IUT.PaperIII.Corollary312

open Set
open scoped Pointwise

section Range

variable (p : ℕ) [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω]
  [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω]
  {ι : Type*} {S : ι → Type*} (L : ∀ i, S i → IntermediateField ℚ_[p] Ω)
  [∀ i s, FiniteDimensional ℚ_[p] (L i s)]

/-- Agreement on all pure tensors is exactly membership in the range of the packet action. -/
theorem ind2Restricts_iff_subset_range
    (A : Set (ind2Packet p L ≃ₗ[ℚ_[p]] ind2Packet p L)) :
    ind2Restricts p L A ↔ A ⊆ Set.range (ind2PacketAction p L) := by
  constructor
  · intro h a ha
    obtain ⟨g, hg⟩ := h a ha
    refine ⟨g, LinearEquiv.toLinearMap_injective (PiTensorProduct.ext ?_)⟩
    apply MultilinearMap.ext
    intro x
    change ind2PacketAction p L g (PiTensorProduct.tprod ℚ_[p] x) =
      a (PiTensorProduct.tprod ℚ_[p] x)
    simpa only [ind2PacketAction_tprod] using (hg x).symm
  · rintro h a ha
    obtain ⟨g, rfl⟩ := h ha
    exact ⟨g, fun _ => rfl⟩

end Range

/-- At five, identity and a negation in one input factor give distinct packet maps.
Their split orbit leaves every hull unchanged. Adjoining a single-output sign flip
destroys restriction. All statements concern the finite model and need no class field premise. -/
theorem ind2RestrictionWitness_five :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ_[5] E) (_ : Algebra ℤ_[5] E)
      (_ : IsScalarTower ℤ_[5] ℚ_[5] E) (F : IntermediateField ℚ_[5] E)
      (_ : FiniteDimensional ℚ_[5] F),
      let L : Fin 2 → Unit → IntermediateField ℚ_[5] E := fun _ _ => F
      let id := LinearEquiv.refl ℚ_[5] (ind2Packet 5 L)
      let neg := (LinearEquiv.neg ℚ_[5] : ind2Packet 5 L ≃ₗ[ℚ_[5]] ind2Packet 5 L)
      let A : Set (ind2Packet 5 L ≃ₗ[ℚ_[5]] ind2Packet 5 L) := {id, neg}
      Module.finrank ℚ_[5] F = 2 ∧
      ∃ (e : ind2Packet 5 L ≃ₐ[ℚ_[5]] (Fin 2 → F))
        (g : ismScalarFamilyGroup 5 (Ω := E)),
        ind2PacketAction 5 L 1 = id ∧
        ind2PacketAction 5 L (fun i _ => if i = 0 then g else 1) = neg ∧
        ind2PacketAction 5 L 1 ≠ ind2PacketAction 5 L (fun i _ => if i = 0 then g else 1) ∧
        ind2Restricts 5 L A ∧
        (letI : NormedField F := spectralNorm.normedField ℚ_[5] F
         ∀ U : Set (ind2Packet 5 L),
           pktHull (e '' ⋃ a : A, (a.val : ind2Packet 5 L → ind2Packet 5 L) '' U) =
             pktHull (e '' U)) ∧
        ¬ ind2Restricts 5 L (insert (ind2SplitSign 5 L e 0) A) := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨E, _, _, _, _, F, _, hd, e, hflip, g, hg⟩ := ind2Sharpness_five
  let L : Fin 2 → Unit → IntermediateField ℚ_[5] E := fun _ _ => F
  let id := LinearEquiv.refl ℚ_[5] (ind2Packet 5 L)
  let neg := (LinearEquiv.neg ℚ_[5] : ind2Packet 5 L ≃ₗ[ℚ_[5]] ind2Packet 5 L)
  let A : Set (ind2Packet 5 L ≃ₗ[ℚ_[5]] ind2Packet 5 L) := {id, neg}
  let gneg (i : Fin 2) (_ : Unit) := if i = 0 then g 0 else 1
  have hlevel (x : F) : (ismScalarAction 5 (fun _ : Unit => F) (fun _ => g 0)
      (fun _ => x)) () = -x := by
    have h := congrFun (hg (e.symm (fun _ => x))) 0
    rw [ind2SplitSign_apply, e.apply_symm_apply] at h
    change (if (0 : Fin 2) = 0 then -x else x) = ((g 0).property F).choose x at h
    change ((g 0).property F).choose x = -x
    simpa using h.symm
  have hid : ind2PacketAction 5 L 1 = id := by
    apply LinearEquiv.toLinearMap_injective
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change ind2PacketAction 5 L 1 (PiTensorProduct.tprod ℚ_[5] x) =
      PiTensorProduct.tprod ℚ_[5] x
    rw [ind2PacketAction_tprod]
    simp
  have hneg : ind2PacketAction 5 L gneg = neg := by
    apply LinearEquiv.toLinearMap_injective
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change ind2PacketAction 5 L gneg (PiTensorProduct.tprod ℚ_[5] x) =
      -PiTensorProduct.tprod ℚ_[5] x
    rw [ind2PacketAction_tprod]
    have hx : (fun i => ismScalarAction 5 (L i) (gneg i) (x i)) =
        Function.update x 0 (-x 0) := by
      funext i
      by_cases hi : i = 0
      · subst i
        rw [Function.update_self]
        have hx₀ : x 0 = fun _ => x 0 () := by
          funext s
          cases s
          rfl
        rw [hx₀]
        funext s
        cases s
        simpa [gneg] using hlevel (x 0 ())
      · have he : gneg i = 1 := by funext s; simp [gneg, hi]
        rw [he, map_one, Function.update_of_ne hi]
        rfl
    rw [hx]
    simpa only [Function.update_eq_self] using
      (PiTensorProduct.tprod ℚ_[5]).map_update_neg x 0 (x 0)
  have hne : id ≠ neg := by
    intro h
    have h₁ := congrArg (fun a : ind2Packet 5 L ≃ₗ[ℚ_[5]] ind2Packet 5 L =>
      e (a 1) 0) h
    have hbad : (1 : F) = -1 := by
      simpa [id, neg] using h₁
    exact (by norm_num : (-1 : F) ≠ 1) hbad.symm
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, F, inferInstance,
    hd, e, g 0, hid, hneg, ?_, ?_, ?_, ?_⟩
  · rw [hid, hneg]
    exact hne
  · rw [ind2Restricts_iff_subset_range]
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact ⟨1, hid⟩
    · obtain rfl := Set.mem_singleton_iff.mp ha
      exact ⟨gneg, hneg⟩
  · let _ : NormedField F := spectralNorm.normedField ℚ_[5] F
    let _ : NormedAlgebra ℚ_[5] F := spectralNorm.normedAlgebra ℚ_[5] F
    let _ : ProperSpace F := FiniteDimensional.proper ℚ_[5] F
    intro U
    let w (a : A) : (Fin 2 → F)ˣ := if a.val = id then 1 else -1
    have hw (a : A) : w a ∈ scalHullNormOne := by
      rw [scalHull_mem_normOne_iff]
      intro j
      by_cases ha : a.val = id <;> simp [w, ha]
    have hintertwine (a : A) (x : ind2Packet 5 L) : e (a.val x) = w a • e x := by
      obtain ha | ha := Set.mem_insert_iff.mp a.property
      · ext j
        simp [w, ha, id, scalHull_smul_apply]
      · have ha' := Set.mem_singleton_iff.mp ha
        ext j
        simp [w, ha', ne_comm.mp hne, neg, scalHull_smul_apply]
    have himage : (e '' ⋃ a : A, (a.val : ind2Packet 5 L → ind2Packet 5 L) '' U) =
        ⋃ a : A, w a • (e '' U) := by
      rw [Set.image_iUnion]
      apply Set.iUnion_congr
      intro a
      rw [← Set.image_smul, Set.image_image, Set.image_image]
      exact congrArg (fun f => f '' U) (funext (hintertwine a))
    rw [himage]
    exact scalHull_iUnion w hw ⟨⟨id, Set.mem_insert _ _⟩, by simp [w]⟩ (e '' U)
  · rw [ind2Restricts_iff_subset_range]
    intro h
    obtain ⟨f, hf⟩ := h (Set.mem_insert (ind2SplitSign 5 L e 0) A)
    exact hflip f hf.symm

end IUT.PaperIII.Corollary312
