import IUT.PaperIII.Corollary312.WeightedPacketCost

/-!
# Single-slot shifts and the capsule average

Source: Mochizuki, *Inter-universal Teichmüller Theory III*, Remark 3.1.1 (ii), page 94;
Proposition 3.9 (i) to (iii), pages 115 to 117; Remark 3.9.3, pages 119 and 120.
Pages read and checked against rendered images: 94, 95, 101, 102, 115 to 117, 119 to 121,
153, 173, 174, 181, and 183. The average on page 116 is over capsules under consideration.
Positive capsule indices and the slot lists are from pages 102 and 120. Page 121 discusses
Remark 3.9.4, not Remark 3.9.3.

This is a finite calculation, not a formalization of the paper's construction. The summands
are indexed by tuples of places, with local degrees and local logarithms of determinant
norms as data. In a tensor basis, grouping by the basis labels of all other slots gives
identical blocks for the multiplication matrix of the scaled slot. Here the logarithm of
the determinant of that block matrix is computed explicitly. The raw summand log-volumes
are summed and divided by the product of the total slot degrees. This is a separate
normalization from the page 94 weights with nonconstant intermediate tower degrees.

The nested product region uses the same slot data in every capsule containing that slot.
The test compares the single capsule of label zero with the average of the positive
capsules, and also computes the effect of appending the label-zero value to the average.

## Not proved

The model does not prove the slot multiplication and Haar change of variables on
`wPktSummand` for arbitrary nonuniform slot multipliers. The integral baseline and the raw
logarithms are inputs to the finite calculation, not reconstructed mono-analytic regions.
No identification of the paper's diagonal label with a one-capsule log-volume, or with
the constant family of such values, is checked in Lean. The arithmetic degree
normalization of Proposition 3.9 (iii) is not checked in Lean.
-/

namespace IUT.PaperIII.Corollary312

/-- In the basis-index model of one scaled slot, the other basis indices label identical
blocks. Taking the log of the determinant norm multiplies the slot's log by the block count. -/
theorem pNorm_blockLogDet (p r : ℕ) [Fact p.Prime]
    {N : Type} [Fintype N] [DecidableEq N] (D : Matrix N N ℚ_[p]) :
    Real.log ‖(Matrix.blockDiagonal (fun _ : Fin r => D)).det‖ =
      (r : ℝ) * Real.log ‖D.det‖ := by
  rw [Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_pow, Real.log_pow]

section Slot

variable {A : Type} {V : A → Type} [Fintype A] [DecidableEq A] [∀ i, Fintype (V i)]

/-- The log-volume functional with one denominator, the product of the total slot degrees. -/
noncomputable def pNormPacketLog (d : ∀ i, V i → ℕ) (L : (∀ i, V i) → ℝ) : ℝ :=
  (∑ t, L t) / ∏ i, (∑ v, (d i v : ℝ))

/-- Raw shift on one summand: repeat the slot's determinant log once per basis choice in
the other slots. -/
noncomputable def pNormSlotShift (d : ∀ i, V i → ℕ) (a : A) (ell : V a → ℝ)
    (t : ∀ i, V i) : ℝ :=
  (∏ i ∈ Finset.univ.erase a, (d i (t i) : ℝ)) * ell (t a)

/-- The surviving marginal is the sum of the local determinant logs divided by the
total degree of the selected slot. -/
noncomputable def pNormSlotMean {U : Type} [Fintype U] (d : U → ℕ) (ell : U → ℝ) : ℝ :=
  (∑ v, ell v) / ∑ v, (d v : ℝ)

private theorem pNorm_sumSlotShift (d : ∀ i, V i → ℕ) (a : A) (ell : V a → ℝ) :
    ∑ t, pNormSlotShift d a ell t =
      (∏ i ∈ Finset.univ.erase a, ∑ v, (d i v : ℝ)) * ∑ v, ell v := by
  let g : ∀ i, V i → ℝ := Function.update (fun i v => (d i v : ℝ)) a ell
  have ha : g a = ell := Function.update_self _ _ _
  have hi : ∀ i ≠ a, g i = fun v => (d i v : ℝ) := fun _ h => Function.update_of_ne h _ _
  calc
    ∑ t, pNormSlotShift d a ell t = ∑ t : ∀ i, V i, ∏ i, g i (t i) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a), ha, pNormSlotShift]
      congr 1
      exact Finset.prod_congr rfl fun i h => by rw [hi i (Finset.ne_of_mem_erase h)]
    _ = ∏ i, ∑ v, g i v := (Fintype.prod_sum g).symm
    _ = _ := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a), ha]
      congr 1
      exact Finset.prod_congr rfl fun i h => by rw [hi i (Finset.ne_of_mem_erase h)]

/-- Single-slot multiplication in the finite-sum model. Other slots' total degrees cancel. -/
theorem pNorm_packetLog_slotShift (d : ∀ i, V i → ℕ) (a : A) (ell : V a → ℝ)
    (L : (∀ i, V i) → ℝ) (hd : ∀ i, 0 < ∑ v, (d i v : ℝ)) :
    pNormPacketLog d (fun t => L t + pNormSlotShift d a ell t) =
      pNormPacketLog d L + pNormSlotMean (d a) ell := by
  unfold pNormPacketLog pNormSlotMean
  rw [Finset.sum_add_distrib, add_div, pNorm_sumSlotShift]
  congr 1
  have hrest : (∏ i ∈ Finset.univ.erase a, ∑ v, (d i v : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (hd i).ne'
  nth_rw 1 [← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
  field_simp [(hd a).ne', hrest]

end Slot

/-- With a common place set and `d_i(v)=e(v)f(v)`, the whole-packet coefficient is the
coefficient in the finite-sum model. It is not generally the page 94 tuple weight. -/
theorem pNorm_packetLog_eq_haarSum {A V : Type} [Fintype A] [DecidableEq A] [Fintype V]
    (e f : V → ℕ) (L : (A → V) → ℝ) :
    pNormPacketLog (fun (_ : A) v => e v * f v) L =
      ∑ t, wPktHaarCoeff e f A * L t := by
  unfold pNormPacketLog wPktHaarCoeff
  rw [Finset.prod_const, Finset.card_univ, ← Finset.mul_sum]
  push_cast
  rw [div_eq_mul_inv, one_div, mul_comm]

/-- With the page 94 tuple weights instead, the single-slot raw shift is weighted by
the reciprocals of the intermediate degrees before dividing by the sum of base degrees. -/
theorem pNorm_weightedSlotShift {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] [Nonempty V]
    {e f : V → ℕ} (he : ∀ v, 0 < e v) (hf : ∀ v, 0 < f v) (a : A) (ell : V → ℝ) :
    ∑ t : A → V, wPktWeight e f t * pNormSlotShift (fun _ v => e v * f v) a ell t =
      (∑ v, ell v / (e v : ℝ)) / ∑ v, (f v : ℝ) := by
  calc
    _ = ∑ t : A → V, wPktWeight e f t * (wPktDim e f t : ℝ) *
        (ell (t a) / ((e (t a) : ℝ) * (f (t a) : ℝ))) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [pNormSlotShift, wPktDim, Nat.cast_prod, Nat.cast_mul]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
      have he' : (e (t a) : ℝ) ≠ 0 := by exact_mod_cast (he (t a)).ne'
      have hf' : (f (t a) : ℝ) ≠ 0 := by exact_mod_cast (hf (t a)).ne'
      field_simp
    _ = ∑ v, wPcRho f v * (ell v / ((e v : ℝ) * (f v : ℝ))) := by
      rw [wPc_weight_dim_sum_mul he hf]
      exact wPcMean_eval (wPcRho_sum hf) a (fun v => ell v / ((e v : ℝ) * (f v : ℝ)))
    _ = _ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hf' : (f v : ℝ) ≠ 0 := by exact_mod_cast (hf v).ne'
      unfold wPcRho
      field_simp

section Capsules

variable {V : ℕ → Type} [∀ i, Fintype (V i)]

/-- The log-volume of the product-region component in capsule `j`. Start at integral
log-volume zero. Apply the same slot multipliers in every prefix containing those slots. -/
noncomputable def pNormCapsuleLog (d : ∀ i, V i → ℕ) (ell : ∀ i, V i → ℝ) (j : ℕ) : ℝ :=
  pNormPacketLog (fun i : Fin (j + 1) => d i.val)
    (fun t => ∑ a : Fin (j + 1), pNormSlotShift (fun i : Fin (j + 1) => d i.val) a (ell a.val) t)

/-- The capsule value is the sum of the surviving slot marginals in its prefix. -/
theorem pNorm_capsuleLog_eq_prefix (d : ∀ i, V i → ℕ) (ell : ∀ i, V i → ℝ)
    (hd : ∀ i, 0 < ∑ v, (d i v : ℝ)) (j : ℕ) :
    pNormCapsuleLog d ell j = ∑ a : Fin (j + 1), pNormSlotMean (d a.val) (ell a.val) := by
  unfold pNormCapsuleLog pNormPacketLog
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  simpa only [zero_add, pNormPacketLog, Finset.sum_const_zero, zero_div] using
    pNorm_packetLog_slotShift (fun i : Fin (j + 1) => d i.val) a (ell a.val)
      (fun _ => 0) (fun i => hd i.val)

/-- The difference between the positive-capsule average and the label-zero value is
the average of the positive-slot prefix sums. They agree exactly when those sums cancel. -/
theorem pNorm_labelZero_comparison (d : ∀ i, V i → ℕ) (ell : ∀ i, V i → ℝ)
    (hd : ∀ i, 0 < ∑ v, (d i v : ℝ)) (J : ℕ) (hJ : 0 < J) :
    pNormCapsuleLog d ell 0 = pNormSlotMean (d 0) (ell 0) ∧
    wPktProcAvg (fun j : Fin J => pNormCapsuleLog d ell (j.val + 1)) -
        pNormCapsuleLog d ell 0 =
      wPktProcAvg (fun j : Fin J =>
        ∑ i : Fin (j.val + 1), pNormSlotMean (d (i.val + 1)) (ell (i.val + 1))) ∧
    (pNormCapsuleLog d ell 0 = wPktProcAvg (fun j : Fin J => pNormCapsuleLog d ell (j.val + 1)) ↔
      ∑ j : Fin J, ∑ i : Fin (j.val + 1),
        pNormSlotMean (d (i.val + 1)) (ell (i.val + 1)) = 0) := by
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  have h0 : pNormCapsuleLog d ell 0 = pNormSlotMean (d 0) (ell 0) := by
    rw [pNorm_capsuleLog_eq_prefix d ell hd, Fin.sum_univ_one]
    rfl
  have hsub : ∀ j : Fin J, pNormCapsuleLog d ell (j.val + 1) - pNormCapsuleLog d ell 0 =
      ∑ i : Fin (j.val + 1), pNormSlotMean (d (i.val + 1)) (ell (i.val + 1)) := by
    intro j
    calc
      _ = (pNormSlotMean (d 0) (ell 0) + ∑ i : Fin (j.val + 1),
          pNormSlotMean (d (i.val + 1)) (ell (i.val + 1))) -
          pNormSlotMean (d 0) (ell 0) := by
        rw [pNorm_capsuleLog_eq_prefix d ell hd, Fin.sum_univ_succ, h0]
        rfl
      _ = _ := by ring
  refine ⟨h0, ?_, ?_⟩
  · rw [← wPktProcAvg_sub, show _ = _ from funext hsub]
  · rw [eq_comm, ← sub_eq_zero, ← wPktProcAvg_sub, show _ = _ from funext hsub, wPktProcAvg,
      mul_eq_zero]
    simp [hJ.ne']

end Capsules

/-- Adding the zero capsule to the averaging set gives the indicated convex combination.
It leaves the average unchanged exactly when its value already equals that average. -/
theorem pNorm_avg_withZero {J : Type} [Fintype J] [Nonempty J] (c : ℝ) (v : J → ℝ) :
    wPktProcAvg (fun j : Option J => j.elim c v) =
      (c + (Fintype.card J : ℝ) * wPktProcAvg v) / ((Fintype.card J : ℝ) + 1) ∧
    (wPktProcAvg (fun j : Option J => j.elim c v) = wPktProcAvg v ↔ c = wPktProcAvg v) := by
  have hJ : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : wPktProcAvg (fun j : Option J => j.elim c v) =
      (c + (Fintype.card J : ℝ) * wPktProcAvg v) / ((Fintype.card J : ℝ) + 1) := by
    rw [wPktProcAvg, wPktProcAvg, Fintype.card_option, Fintype.sum_option]
    push_cast
    rw [mul_inv_cancel_left₀ hJ, div_eq_inv_mul]
    rfl
  refine ⟨h, ?_⟩
  rw [h, div_eq_iff (by positivity)]
  constructor <;> intro hh <;> linarith

/-- In the finite prefix-capsule model, use one degree-one place over 2 in each slot.
Supply raw slot logarithms `-log 2, -log 2, -2 * log 2`, as for slot multipliers
`2, 2, 4`. The two positive capsule values average to `-3 * log 2`, unlike the
label-zero value in this model. This does not identify or choose a source reading. -/
theorem pNorm_example :
    let d : ℕ → Unit → ℕ := fun _ _ => 1
    let ell : ℕ → Unit → ℝ := fun i _ => -(if i = 2 then 2 else 1) * Real.log 2
    pNormCapsuleLog d ell 0 = -Real.log 2 ∧
    pNormCapsuleLog d ell 1 = -2 * Real.log 2 ∧
    pNormCapsuleLog d ell 2 = -4 * Real.log 2 ∧
    wPktProcAvg (fun j : Fin 2 => pNormCapsuleLog d ell (j.val + 1)) = -3 * Real.log 2 ∧
    pNormCapsuleLog d ell 0 ≠ wPktProcAvg (fun j : Fin 2 => pNormCapsuleLog d ell (j.val + 1)) := by
  dsimp
  let d : ℕ → Unit → ℕ := fun _ _ => 1
  let ell : ℕ → Unit → ℝ := fun i _ => -(if i = 2 then 2 else 1) * Real.log 2
  let C := pNormCapsuleLog d ell
  change C 0 = -Real.log 2 ∧ C 1 = -2 * Real.log 2 ∧ C 2 = -4 * Real.log 2 ∧
    wPktProcAvg (fun j : Fin 2 => C (j.val + 1)) = -3 * Real.log 2 ∧
    C 0 ≠ wPktProcAvg (fun j : Fin 2 => C (j.val + 1))
  have h (j : ℕ) : C j = ∑ a : Fin (j + 1), pNormSlotMean (d a.val) (ell a.val) :=
    pNorm_capsuleLog_eq_prefix d ell (fun _ => by simp [d]) j
  have h0 : C 0 = -Real.log 2 := by
    rw [h 0]
    norm_num [Fin.sum_univ_succ, pNormSlotMean, d, ell]
  have h1 : C 1 = -2 * Real.log 2 := by
    rw [h 1]
    norm_num [Fin.sum_univ_succ, pNormSlotMean, d, ell]
    ring
  have h2 : C 2 = -4 * Real.log 2 := by
    rw [h 2]
    norm_num [Fin.sum_univ_succ, pNormSlotMean, d, ell]
    ring
  have hav : wPktProcAvg (fun j : Fin 2 => C (j.val + 1)) = -3 * Real.log 2 := by
    rw [wPktProcAvg, Fintype.card_fin, Fin.sum_univ_two]
    change (2 : ℝ)⁻¹ * (C 1 + C 2) = _
    rw [h1, h2]
    ring
  refine ⟨h0, h1, h2, hav, ?_⟩
  rw [h0, hav]
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end IUT.PaperIII.Corollary312
