# Loss ledger for the comparison of IUT III, Corollary 3.12

This ledger lists the operations that could lose log-volume between the two sides of the
comparison `− |log(q)| ≤ − |log(Θ)|` of IUT III, Corollary 3.12 (pages 173 and 174), and its
use in IUT IV, Theorem 1.10 (statement on page 23, proof Steps (v) to (viii) on pages 27 to
30). For each operation it records what the library proves and whether IUT IV states an
allowance that pays for it.

It is a list of obligations, not an assessment. Nothing here says that Corollary 3.12 or the
abc conjecture is proved or refuted. A model computation is a model test. A statement about an
action or a region concerns IUT only once the action is shown to be one the papers allow and
the region one the papers produce; no row below makes that identification.

## What a loss means here

`IUT/Audit/ScholzeStix/LossBudget.lean` takes an upper estimate
`T ≤ A·D − B·Q/(2l)` with `A = (l+1)/4`, `B = l(l+1)/12` and a lower estimate
`−c·Q/(2l) − E ≤ T`, where `T` stands for `− |log(Θ)|` and `Q/(2l)` for `|log(q)|`. The
coefficient `(l+1)/24 = B/(2l)` of the `q` term is the one of the procession-normalized bound
of Step (v) of Theorem 1.10 (IUT IV page 29). Corollary 3.12 is the case `c = 1`, `E = 0`. A
multiplicative loss changes `c`; an additive loss (a shift of log-volume) enters `E`. Every
quantity of the file is a free real number, and no loss of the comparison of Corollary 3.12 is
identified with the parameter `c`. The file proves:

* the pair is satisfiable exactly when `(B − c)·Q/(2l) ≤ A·D + E` (`lossBudget_iff`);
* for `c < B` this is `Q/6 ≤ B/(B − c)·D + l/(3(B − c))·E` (`lossBudget_iff_bound`);
* at `c = B` it puts no condition on `Q` (`lossBudget_threshold`), and for `c ≥ B` every
  `Q ≥ 0` is allowed when `A·D + E ≥ 0` (`lossBudget_feasible_of_le`);
* if `c(l)/B(l) → ρ ≠ 1` the coefficient tends to `1/(1 − ρ)` (`lossBudget_tendsto_coeff`),
  and the error term tends to `0` exactly when `E(l)/l → 0` (`lossBudget_error_tendsto_iff`).
* with an additive comparison loss `R` (not the `E` inside `D_IV`) and `Q > 0`, the pair is
  the pair at `c_eff = c + 2l·R/Q` with no additive loss, satisfiable exactly when
  `(B − c_eff)·Q/(2l) ≤ A·D`; for `c_eff < B` it is `Q/6 ≤ B/(B − c_eff)·D`, and
  `c_eff ≤ B·ε/(1 + ε)` gives `Q/6 ≤ (1 + ε)·D` for `D ≥ 0`; if `c/B → ρ`,
  `R/(l·Q) → η` and `ρ + 24·η < 1`, the coefficient tends to `1/(1 − ρ − 24·η)` and
  `Q/6 ≤ κ·D` holds eventually for every `κ > 1/(1 − ρ − 24·η)`; at the coefficients of
  Theorem 1.10 the pair is `−(1 + 2l·R/Q) ≤ C_Θ` (`IUT.Audit.ScholzeStix.LossBudgetRelative`:
  `lossRel_iff`, `lossRel_iff_bound`, `lossRel_bound_eps`, `lossRel_tendsto_coeff`,
  `lossRel_family_bound`, `lossRel_iff_constant`). No operation of the papers is shown to
  supply `c` or `R`.

The hypothesis `C_Θ ≥ −1` of the final step of Theorem 1.10 (IUT IV page 23) is this budget at
`c = (l+1)/l`, with `D` replaced by `(1 + 12·d_mod/l)·D + 10·E` (`lossBudget_iff_constant`):
the upper estimate of Theorem 1.10 has the `q` coefficient `B − 1/l` after the estimate
`(l+1)/4 · 1/6 · 12/l² ≥ 1/(2l)` of Step (viii) (page 30). The case `c = 1`, `E = 0` with
the coefficient `B` is Scholze and Stix's display (1.5) substituted into (1.4)
(`lossBudget_one_iff_display_1_4`).

Which `c` and `E` the operations below produce is open: no row gives a value, and the
identification of any loss with `c` is an obligation that the library does not meet.

## Conventions

* "Open" means: neither a proved statement of the library nor a quoted page settles the cell.
* "Allowance" quotes a page of IUT IV that was read for this ledger (pages 9, 13, 14, 23 and
  27 to 30). A page that is only cited from another page is marked as such. Pages of IUT II
  and IUT III named under "What the library proves" are those of the module docstrings of the
  declarations cited there.
* No row says a loss is small. A loss is bounded here only by a statement that is uniform in
  the family; none of the rows has one.

## Summary

| Operation | Sign of the change of log-volume | Allowance in IUT IV | Status |
|---|---|---|---|
| Change of realization | either sign (a Haar normalization moves by `−log|a|`) | none quoted | open |
| Normalization `R_I ⊆ (R_I)^∼` | `≥ 0` on the Θ side | Prop. 1.1 (page 9), Prop. 1.4 (iii) (page 13) | exact value and a bound by half the allowance for any factors, attained for equal Galois factors; the normalization of the hull step open |
| Hull | `≥ 0` on the Θ side | Step (v) bounds the hull by a container (pages 27, 28) | open; in a coordinate model the hull of a whole base-level orbit is computed for two groups (inflation `N log p / 2` and `0`); on the product of fields, for every region, the union over an orbit of norm-one units (for example unit scalars acting factorwise) leaves the hull unchanged, including for the compatible-family model under `ismRigidClassFieldClaim` |
| Union over an orbit | `≥ 0` on the Θ side | Step (v) (page 27), Step (vi) (page 29), Step (vii) (page 30) | open; one candidate automorphism passes two finite levels in coordinate models, and under one reading of page 39 a paper argument, not checked in Lean, gives a level of degree 50 over `ℚ_5` at which it is not a restriction; checked in Lean: it is not a restriction at a field level with the required trace lattice (a hypothesis, not proved), and, with local class field theory as a named hypothesis, every element of a family over all finite levels is one unit scalar; the argument is that of Proposition 3.3 of the public draft cited in row 4; the hull of a whole orbit computed for two groups in a coordinate model; on the product of fields the hull of the union over a whole orbit of norm-one units is the hull of the region, for every region (including tuples of compatible finite-level families under `ismRigidClassFieldClaim`, with the source action still open) |
| Procession average | exact (an average) | (E1), (E2) (page 23), page 29 | arithmetic proved; normalization of the `q` side open |
| Sum over places with weights | exact on finite support | Step (viii) (page 30) | open |

## The rows

### 1. Change of realization (transport between copies)

* **Sign.** Either sign. Transporting Lebesgue measure on `ℝ` along `x ↦ a·x` shifts the
  log-volume of every set of finite positive measure by `−log |a|`
  (`IUT.Countermodels.Haar.transport_shifts_logVol`); the transport preserves the
  measure exactly when `|a| = 1` (`transport_preserves_iff`). These are models on `ℝ`.
* **Units and normalization.** An additive shift of log-volume, so a contribution to `E` if it
  is uniform; a multiplicative rescaling of one log-volume would be a `c`. A scalar `s > 0` on
  the Θ side of the lower estimate enters as `c = 1/s`, on the `q` side as `c = s`
  (`IUT.Audit.ScholzeStix.lossBudget_theta_scaled`). Which kind of change the papers' change of
  realization is: open.
* **Dependence on `l`, place, ramification, height.** Open.
* **What the library proves.** The two model statements above;
  `IUT.Countermodels.Haar.scaling_law_all_normalizations` (the scaling law does
  not fix the normalization); under the hypothesis (Lin) and the tolerance model,
  `IUT.Audit.ScholzeStix.consistentUpTo_avgSq_iff` and `lossBudget_feasible_of_tolerance`
  (a tolerance taken as `c` lands in `c ≥ B`; the choice `c = tolerance` is a hypothesis).
  `IUT.PaperIII.Corollary312.IndeterminacyOrbit.logVolume_orbitImage_eq` gives invariance when the acting group
  preserves the measure, which it takes as a hypothesis.
* **Allowance in IUT IV.** None quoted. Pages 27 to 30 account for the indeterminacies (row 4)
  and fix the normalization of `B_I` to log-volume `0` "to ensure compatibility with arithmetic
  degrees" (page 30); they state no term for a change of realization between the two sides.
* **Open.** Whether the identifications between the two sides preserve log-volume, and if not,
  the size of the change, uniformly in the family.

### 2. Passage from `R_I = ⊗ R_i` to its normalization `(R_I)^∼`

* **Sign.** `R_I ⊆ (R_I)^∼` and `μ^log((R_I)^∼) = 0` (IUT IV page 13, Proposition 1.4 (i)),
  so `μ^log(R_I) ≤ 0`: passing to the normalization raises the log-volume of the Θ side.
* **Units and normalization.** Multiples of `log p` times orders of differents (`ord(p) = 1`),
  with log-volumes divided by the degree of the extension (Proposition 1.4 (i), page 13).
* **Dependence.** On the number `n = j + 1` of factors, on `p`, and on ramification through the
  order `𝔡` of the different. Dependence on the height: open.
* **What the library proves** (for `n` copies of one finite Galois extension `K/ℚ_p`):
  `IUT.Audit.TensorOrderIndexMany.tOrdMany_index_sq` (the index of `R_I` in `(R_I)^∼`),
  `IUT.Audit.TensorOrderIndexAllowance.tOrdAllow_muLog`
  (`μ^log(R_I) = −((n − 1)/2)·𝔡·log p`), `tOrdAllow_compare` (the two inclusions of
  Proposition 1.1 on these objects, the bound `−(n − 1)·𝔡·log p ≤ μ^log(R_I)`, and the exact
  value as half of it), `tOrdAllow_muLog_avg` (for `n = j + 1`, `j = 1, …, J`, the average
  over `j` is `−((J + 1)/4)·𝔡·log p`).
  For finitely many finite extensions `K_i` of `ℚ_p`, equal or not, Galois or not
  (`IUT.Audit.TensorOrderIndexMixed`), with `δ_i = v_p(disc K_i)/[K_i : ℚ_p]` the order `𝔡_i`
  of the different (`IUT.PaperIV.LocalFields.locDisc_valuation_discr`) and any decomposition
  `⊗_i K_i ≅ Π_α L_α` into fields of degree `d_α`, `D = Π_i [K_i : ℚ_p]`: the exact value
  `μ^log(R_I) = −½·(Σ_i δ_i − Σ_α (d_α/D)·δ_α)·log p` (`tOrdMix_muLog_many`); the bound
  `0 ≤ −μ^log(R_I) ≤ ½·(Σ_i δ_i − δ_{i₀})·log p` for every `i₀` (`tOrdMix_muLog_bound`), hence
  with `max_i δ_i` (`tOrdMix_muLog_bound_max`, and with no decomposition supplied
  `tOrdMix_muLog_bound_packet`); equality in that bound for `n` copies of one Galois field
  (`tOrdMix_bound_eq_galois`). For `K = ℚ_3(∛3)` and two factors, `Σ_α v_3(disc L_α) = 16`
  for every decomposition (`tOrdMix_cubic_sum`); for the decomposition `K ⊗ K ≅ K × L`, `L` of
  degree 6 over `ℚ_3` with `ϖ^6 = −3` (`IUT.PaperIV.LocalFields.locDiscCsEquiv`, with `K` and
  `L` in one universe), the two terms are `5` and `11` (`locDiscCs_split`), and
  `v_3(disc L) = 11` is computed a second way from the power basis of `L`
  (`locDiscCs_cross_check`). These are model tests for one field. The inclusions of
  Proposition 1.1 hold for any
  finite family of factors (`IUT.PaperIV.LocalFields.tdMany_proposition1_1`).
  Under the normalized weights of IUT III page 94
  (`IUT.PaperIII.Corollary312.WeightedPacketCost`): the weights times the dimensions are
  product weights `Π_α ρ(v_α)`, `ρ(v) = [(F_mod)_v : ℚ_p] / Σ_w [(F_mod)_w : ℚ_p]`
  (`wPc_weight_dim`); the weighted log-volume of `Π_t R_t` is minus the
  mean loss, which is at most `½·(n·E δ − E max_i δ)·log p` (`wPc_logVol_integers_bound`), with
  an exact form by levels of `δ` (`wPc_mean_gap_levels`), the bound `δ_*·n(n − 1)·r²·log p/4`
  for two levels `{0, δ_*}` (`wPc_mean_cost_two_levels`) and, averaged over `n = j + 1`,
  `j = 1, …, l^⋇`, with the weights of Step (v), `δ_*·r²·(l^⋇ + 1)(l^⋇ + 2)·log p/12`
  (`wPc_stepsIVProcession_bound`); if at most one factor has positive different order, the
  loss is `0` and `R_I = (R_I)^∼` (`wPc_index_one`, `wPc_zpTensor_normal`). None of these
  bounds is uniform in a family of the papers.
* **Allowance in IUT IV.** Proposition 1.1, page 9: `p^{𝔡_{I*}}·(R_I)^∼ ⊆ R_I ⊆ (R_I)^∼`.
  Proposition 1.4 (iii), page 13: the term `𝔡_I` in the bound
  `(−λ + 𝔡_I + 1)·log(p) + Σ_{i ∈ I*} {3 + log(e_i)}`, used in Step (v), pages 27 and 28. For
  equal Galois factors the exact loss is half of the allowance of Proposition 1.1
  (`tOrdAllow_compare`). For any factors the bound `½·(Σ_i δ_i − δ_{i₀})·log p` is half of
  `𝔡_{I*}·log p` with `* = i₀`; it is a bound on the log-volume, and it gives no inclusion
  `p^c·(R_I)^∼ ⊆ R_I` with a smaller exponent. The passage from Proposition 1.1 to the
  constants `𝔡_I`, `a_I`, `b_I` of Proposition 1.4 (iii) goes through Proposition 1.2 (page 14
  cites it for the inclusions), which was not read for this ledger. The loss itself enters
  page 14 as the term `μ^log(R_I)` in the computation for the first inequality of (iii), on the
  upper-bound side, where it is bounded by `μ^log((R_I)^∼) = 0`; the second inequality, which
  Step (v) uses (page 28), is stated on a multiple of `(R_I)^∼` and contains no such term, so
  adding the loss to the bound of Step (v) would add a term the printed bound does not have.
  Whether the term `𝔡_I` pays for the loss is not established here.
* **Open.** The step from the inclusion of Proposition 1.1 to a bound on `μ^log(R_I)` for
  unequal factors (how Haar measure scales under multiplication by `p^{𝔡_{I*}}` on
  `(R_I)^∼`; for equal Galois factors `tOrdAllow_compare` derives the bound from the exact value instead); which
  normalization the hull step of IUT III, Corollary 3.12 uses (the library uses
  `packetNormalizationSet`, the elements of the packet integral over `ℤ_p`); a bound uniform in
  the family after the sum over places.

### 3. Hull

* **Sign.** The hull contains the region, so its log-volume is at least that of the region
  (`IUT.PaperIII.Corollary312.pktHull_extensive`, `IUT.Countermodels.HullDegree.hullDeg_rigid_le_hull`):
  a gain on the Θ side.
* **Units and normalization.** Log-volume of the packet, `μ^log`, with the value of the hull of
  a relatively compact region given by `IUT.PaperIII.Corollary312.pktHull_muLog_hull`.
* **Dependence.** Open. In the models on `ℚ_p²` the gap between region and hull is `(log p)/2`
  for a measure-preserving shear (`IUT.Countermodels.HullDegree.hullDeg_shear`), and the log-volume of
  the hull is not determined by that of the region (`hullDeg_not_determined`).
* **What the library proves.** The statements above; the hull of a union can be strictly
  larger than the union of the hulls (`pktHull_union_strict_padic`); equivariance under units
  (`pktHull_smul`); in the interval model of `Comparison.lean`, the hull of the union is what
  contains the `q`-pilot region (`IntervalExample.example_union_matters`). In a coordinate
  model of `K × K`, `K = ℚ_p(√2)`, the hull of the union over a whole base-level orbit of the
  region `R_N` (the model of `O_K × p^{−N} O_K`) is computed for two groups
  (`IUT.PaperIII.Corollary312.IsmOrbitHull`, details in row 4): inflation `N log p / 2`
  (`orbHull_muLog`) or `0` (`orbScalar_muLog`).
  On the actual product `Π s, L s` of `PacketHull.lean`, for every region `S` and every unit
  `g` with `‖g_s‖ = 1` for all `s`: `pktHull (g • S) = pktHull S`, and for an orbit whose
  joint group consists of such units the hull of the orbit union is `pktHull S`, with the
  same normalized log-volume (`IUT.PaperIII.Corollary312.scalHull_hull_smul`,
  `scalHull_orbitUnion`, `scalHull_muLog_orbit`). This removes the enlargement of the hull by
  the orbit under that condition; the gap from `S` to `pktHull S` stays.
  Under `ismRigidClassFieldClaim`, `ismScalar_orbitHull` applies this result to the orbit
  of tuples of compatible finite-level families. It does not remove the hull step itself.
  The factorwise tensor model in `Ind2TensorTransport.lean` gives the same hull
  equality through a block-respecting splitting, without removing the hull step itself.
* **Allowance in IUT IV.** Step (v), pages 27 and 28: an upper bound for the log-volume of the
  holomorphic hull is obtained from the log-volume of the right-hand side of the inclusion of
  Proposition 1.4 (iii), the module `p^{⌊λ−𝔡_I−a_I⌋−b_I}·(R_I)^∼`. No separate term is
  added for the hull.
* **Open.** That the hull of the papers lies in that container (the container being a
  hull-type region), as a statement of the library; the size of the gap between the union and
  its hull, uniformly in the family.

### 4. Union over an orbit of the indeterminacies

* **Sign.** The union contains every possible image, so the log-volume of the hull of the
  union is at least that of each image
  (`IUT.PaperIII.Corollary312.IndeterminacyOrbit.logVolume_orbitImage_le`): a gain on the Θ
  side. In a
  model on `ℝ`, a measure-preserving reflection doubles the volume of the union
  (`OrbitExample.example_orbit_enlarges`, volume `1/8` to `1/4`).
* **Units and normalization.** Log-volume of the region on the Θ side.
* **Dependence.** Open.
* **What the library proves.** The statements above; `logVolume_orbitImage_eq` (each image
  keeps the log-volume when the group preserves the measure, taken as a hypothesis);
  `OrbitExample.example_not_equivariant` (the hull need not commute with the action).
  The finite level of `Ism` of IUT II, Example 1.8 (iv) (page 39), whose independent copies act
  on the direct summands of the tensor packets as (Ind2) (IUT III, Theorem 3.11, page 154), is
  typed in an additive model (`IUT.PaperII.IsmFiniteLevel.ismFiniteLevel`). One candidate
  automorphism, `a + b√2 ↦ a + 2b√2` of `ℚ_5(√2)` (`candH`), is tested there: in coordinates it
  maps every coordinate box onto itself (`candH_image_box`); it extends to a coordinate model of
  the level `ℚ_5(√2, √5)` (`ramDiag_extends_candH`); its extension to the unramified levels
  holds in the group ring (`towerUnit_padic`); and on a two-factor packet in coordinates the
  hull of one image is computed (`candMat_hull`). These are statements about coordinate models
  and group rings, not about the fields.

  The trace test of `IUT.PaperII.IsmWildLevel`, checked in Lean: an element of a level group
  maps the image of each lattice under a sum over a finite set of group elements into itself
  (`ismWild_trace_image`, `ismWild_finiteLevel_trace_image`); a linear endomorphism of `R^d`
  that maps the preimage of each ideal of a family with intersection zero under every
  surjective linear form into itself is a scalar (`ismWild_scalar_of_preimage`); `candH` does
  not map the coordinate model of an index `p` sublattice of `p O_K` into itself
  (`ismWild_candH_not_preserve`), and a diagonal map that does has `a ≡ b mod p`
  (`ismWild_diag_preserve_congr`). Not checked in Lean: by the existence theorem of local class
  field theory, that sublattice (for `p = 5`) is the logarithm of the unit norm group
  `N_{L/K}(O_L^×)` of an abelian extension `L/K` of degree 5, and the coordinate sets are these
  logarithms. From these a paper argument, not checked in Lean, gives: under the readings of
  `IsmFiniteLevel.lean` with base `ℚ_5`, at the abelian extension of `K` with norm group
  `5^ℤ × μ_24 × (1 + 25 O_K)`, Galois of degree 50 over `ℚ_5`, `candH` is not the restriction
  of an element of the level group; so under this reading the statement that `candH` extends
  to every finite level does not hold. This concerns one reading of one definition and rests on
  a paper argument; it says nothing about the region or the hull.

  The hull of a whole base-level orbit, side by side for two groups
  (`IUT.PaperIII.Corollary312.IsmOrbitHull`): in the coordinate model of `K × K` (the splitting
  of `K ⊗ K`), `p > 3`, with (Ind1) trivial, independent copies of the group on the two
  factors, and the base region `R_N`, the model of `O_K × p^{−N} O_K`:
  * all transported `diag(a, b) ⊗ diag(c, d)`, `a, b, c, d ∈ ℤ_p^×` (`orbGen`): the least
    product of boxes containing the union is the model of `p^{−N} O_K × p^{−N} O_K`
    (`orbHull_isLeast`, `orbHull_proj`), of normalized log-volume `N log p` against
    `N log p / 2` for `R_N`, an inflation of `N log p / 2` (`orbHull_muLog`); the
    `ℤ_p`-span of the union is the same box (`orbSpan_eq`);
  * the scalars `a ⊗ c`, `a, c ∈ ℤ_p^×` (`orbScalarGen`): the union and its hull are `R_N`
    (`orbScalar_orbitUnion`, `orbScalar_hull_isLeast`), an inflation of `0`
    (`orbScalar_muLog`).

  Log-volumes are normalized at the model of `O_K × O_K` and divided by the dimension `4`, for
  every additive Haar measure. These are model statements: the boxes stand for `O_K` and
  `p^{−N} O_K` (not checked in Lean), neither group is shown to be the action the papers allow
  (the first contains the image of `candH`), and `R_N` is not known to be a region the papers
  produce.

  On the actual product of fields of `PacketHull.lean` (not a coordinate model), for unit
  scalars `c_s ∈ ℤ_p^×` acting factorwise and for every region `S`: `pktHull (c • S) =
  pktHull S` (`IUT.PaperIII.Corollary312.scalHull_scalar_smul`), the hull of the union over
  the whole scalar orbit is `pktHull S` (`scalHull_orbitUnion_scalar`), and its normalized
  log-volume is that of `pktHull S` for finite extensions of `ℚ_p` (`scalHull_muLog_orbit`):
  inflation `0` for every region, not only for boxes. The same holds for every group of units
  of norm one (`scalHull_orbitUnion`), and through any identification of a tensor packet with
  a product of fields for the scalars `u ∈ ℤ_p^×` of the packet (`scalHull_tensor_orbit`).
  The scalar group is not shown to be the papers' (Ind2); this removes one term of the
  ledger under that named condition and proves no comparison.

  Not checked in Lean: a paper argument. Under the readings of `IsmFiniteLevel.lean` with base
  `ℚ_p`, the trace test above and the existence theorem of local class field theory, applied at
  every finite level, give that an element of the group `Ism` of IUT II, page 39 acts on the lattice
  of every finite level by one and the same scalar of `ℤ_p^×`. For the realization through
  the logarithm this is the argument of Proposition 3.3 of *Template Bounds and Recovery
  Obligations for IUT III, Corollary 3.12* by manchichi (pseudonym), version 1.0, a public
  draft that is not refereed, self-dated 17 November 2026. Whether that realization is
  the one used in IUT III, Theorem 3.11, is left open in the draft. Page 39 names the image of the profinite integers in `ℤ_p^×` as
  a second example of a closed subgroup of `Ism`, and does not say whether `Ism` is larger.

  Checked in Lean with one named hypothesis, the existence theorem of local class field theory
  in lattice form (`IUT.PaperII.IsmRigidity.ismRigidClassFieldClaim`, assumed and not
  proved): under the readings of `IsmFiniteLevel.lean` with base `ℚ_p`, every map of an
  ambient field that agrees on every finite level with an element of its level group
  (`ismRigidFamily`) is multiplication by one `c ∈ ℤ_p^×` on every level
  (`ismRigid_family_scalar`). `IUT.PaperII.IsmNormTrace.ismTrace_family_scalar` gives the
  same conclusion under `ismTraceNormClaim`, unit norm existence for open subgroups of
  `O_F^×` at the finite levels. The proof of `log ∘ N = Tr ∘ log` for finite Galois extensions and the open pullback
  under `log` turn this hypothesis into the lattice form. Unit norm existence is still
  assumed. Unconditional: an automorphism of a finite free `ℤ_p`-module
  preserving every open submodule is a unit scalar (`ismRigid_scalar`), and so is a
  `ℤ_p`-linear map of a finite extension of `ℚ_p` that maps `log (O^×)` onto itself and each
  of its open sublattices into itself (`ismRigid_level_scalar`). For `candH`, with a different
  hypothesis: at a field level whose trace lattice is `{5(a + b√2) : a + b ≡ 0 mod 5}`, no
  element of the level group acts on `ℚ_5(√2)` as `candH`
  (`ismRigid_candH_not_restriction_five`). That (Ind2) of IUT III, Theorem 3.11 acts through
  this group on the summands of the tensor factors (the transport through IUT III,
  Proposition 1.2 (vi)) is not shown; nothing here concerns (Ind1).
  The paper argument of this rigidity statement is that of Proposition 3.3 of the draft cited
  above. The existence theorem used in Step 3 remains a named hypothesis and Step 4 is
  replaced by lattice bounds.
  The product model of `IsmScalarOrbit.lean` connects these two results under
  `ismRigidClassFieldClaim`: tuples of compatible families act by coordinate unit
  scalars, the orbit adds no enlargement to the hull, and the hull has the same
  normalized log-volume. The modeled second slot preserves products of coordinate
  submodules, including products of one-factor log-shells. The tensor-packet action
  in the source is not identified with this model.
  In `Ind2TensorTransport.lean`, under `ismRigidClassFieldClaim` and the
  assumed pure tensor restriction `ind2Restricts`, each block inherits one product of
  input units and the modeled orbit leaves the hull and its normalized log-volume unchanged.
  The separate witness `ind2RestrictionWitness_five` proves the restriction for identity
  and global negation, and proves failure for the enlarged set with one split sign flip.
  It does not identify the source action or settle the class field premise.
* **Allowance in IUT IV.** Step (v), page 27: (Ind1) and (Ind2) "are taken into account by the
  arbitrary nature of the automorphism φ" of Proposition 1.4 (iii), and (Ind3) by considering
  upper bounds together with a nonpositive power of `p_{v_ℚ}`. Step (vi), page 29: the
  container is equal to the tensor product of log-shells, with bound `0`. Step (vii), page 30:
  the container `π^{j+1}·B_I`, preserved by the automorphisms of Proposition 1.5 (iii), with
  bound `(j + 1)·log(π)`. Proposition 1.2, to which page 27 refers, was not read for this
  ledger.
* **Open.** That the automorphisms the papers allow are among those for which the library's
  containers are stable; whether `candH` lies in the image of `Ism` (under one reading it does not
  at a field level with the required trace lattice; checked in Lean with that trace lattice
  as a hypothesis that is not proved; other readings are not examined); the transport of
  `Ism` to (Ind2); which
  group of the two orbit computations, if either, is the action the papers allow; the size of
  the enlargement, uniformly in the family.

### 5. Procession average

* **Sign.** An average is exact and linear; upper bounds pass to averages
  (`IUT.PaperIV.Theorem1_10.stepsIVProcession_mono`). Averaging creates the coefficients: the
  `j²` factor on the `q` term averages to `B = l(l+1)/12` (`IUT.Audit.ScholzeStix.avgSq_eq`).
* **Units and normalization.** The factor `1/l*` over `j ∈ {1, …, l*}`, `l* = (l − 1)/2`,
  with (E1), (E2) (page 23).
* **Dependence.** On `l` only, through `A` and `B`. Page 29: the first line of the bound has
  `(l+5)/4` and `(l+1)/24`, and the passage to `(l+1)/4` uses `1/(l+1) ≤ 1/l` and
  `4(l+5)/(l+1) ≤ 20/3`, "consequences of the fact that `l ≥ 5`".
* **What the library proves.** `IUT.PaperIV.Theorem1_10.E1`, `E2`, `procession_average`,
  `step_v_final`, `stepsIVProcession_stepV`, `stepsVII_procession`;
  `IUT.PaperIII.Corollary312.labelAverage_const`, `conclusion_of_labelContainment`
  (conditional on the containment), `wPktProcAvg_eq_labelAverage`;
  `IUT.Audit.ScholzeStix.withSquares_eq_withoutSquares_scaled` (the average with the factor
  `j²` differs from the average without it by the factor `avgSq` on the `q` term).
* **Allowance in IUT IV.** The coefficients `1 + 4/l` and `20/3` of page 29 absorb the passage
  from `(l+5)/4` to `(l+1)/4`. The average itself loses nothing.
* **Open.** Displays (1.5) and (1.6) of Scholze and Stix (their page 4) are both estimates of
  the Θ side; they differ in whether the factor `j²` multiplies the `q` term inside the
  average over `j`, so that after averaging the `q` coefficient is `B` or `1`. Which of the two
  describes the estimate of IUT III is open. With `B`, the case `c = 1` is the budget of
  `lossBudget_one_iff_display_1_4`; with coefficient `1` and `c = 1`, the case is the threshold
  (`consequence_without_squares`). This is the disputed point; the ledger takes no side.

### 6. Sum over places with weights

* **Sign.** Exact when the local log-volumes vanish at all but finitely many places; a deficit
  at one place can be compensated at another
  (`IUT.PaperIII.Corollary312.TwoPlaceExample.example_global_not_placewise`). On an infinite support the sum is
  `0` by the convention of `∑ᶠ` (`globalLogVolume_eq_zero_of_not_almostAllZero`), an artifact
  (`conclusion_globalPilotLogVolumes_of_not_almostAllZero`).
* **Units and normalization.** Positive weights per place (`PlaceWeights`). Page 28 takes the
  weights `λ_e = [(F_mod)_v : ℚ_{v_ℚ}]` in Proposition 1.7. The weighted sum of the page and
  the Haar normalization differ by `Σ_t (w_t − 1/dim W)·L_t` on direct product regions and
  agree exactly when the local degrees over `p` are equal
  (`wPkt_logVol_sub_haar`, `wPkt_weight_eq_haar_iff`, in that module's reading).
* **Dependence.** On the local degrees and the place. Height: open.
* **What the library proves.** The statements above; `globalLogVolume_mono` (placewise
  containment gives the global inequality on finite supports); `wPkt_warning_iff` (a
  product measure in the `ℝ × ℝ` model reproduces the weighted sum only when the
  weights are equal). In a separate classical calculation, `finitePlaceCompletionMatch_theta`
  evaluates the weighted log-volume of extended nonzero fractional ideal carriers in
  actual finite-place completions. With full represented fibers and ideal-support
  coverage the value is minus the logarithm of the absolute ideal norm divided by
  the rational degree of the number field. The local additive Haar measures give the
  rings of integers mass one. `finitePlaceCompletionMatch_splitTheta` gives `−log 5`
  for `(5)` in the fourth cyclotomic field using both actual completions over 5.
* **Allowance in IUT IV.** Step (viii), page 30: the local procession-normalized bounds of Steps
  (v), (vi), (vii) are summed over `v_ℚ ∈ 𝕍_ℚ`. Proposition 1.7, applied on page 28, was not
  read for this ledger.
* **Open.** That the weights of the two sides agree, the finiteness of the supports of the
  papers' regions, and a bound uniform in the family on any discrepancy. The packets
  of page 93 and their integral structures, the arithmetic line bundles, and the
  identification of the extended ideal carriers and normalized Haar log-volume with
  the regions and log-volumes of the papers remain open.

## What would close the ledger

For each row: a value or a bound for the change of log-volume on the objects of the papers,
uniform in the family, expressed as a contribution to `c` or to `E`; then the budget of
`LossBudget.lean` turns the rows into a numerical condition. The library has the budget and
the arithmetic of the last step; it has no row in this form.
