-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.OneStepPhysicalKernelPushforward30B
public import PCMMassGap.Proofs.MandatoryCover30B
public import PCMMassGap.Proofs.TorusPolymerClusterCover30B
public import PCMMassGap.Proofs.BlockDensityRenewal30B
public import PCMMassGap.Proofs.MarginalLawAndClampedHistory30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict Pushforward Positivity, Connected-Component Opening Bijection, Exact Finite Möbius Reassembly `(5.30)` & Automatic Cover Positivity

Pure-Lean formalization (standard axioms `propext`, `Classical.choice`, `Quot.sound`) of the
Section 3 (`v1.tex:1148–1165`, `[SharpO4 §5.4, (5.30)]`) algebraic reassembly and positivity bridge:

1. **Unconditional Strict Positivity of `oneStepPushforwardWeight` (`oneStepPushforwardWeight_pos`):**
   - Using the uniform compact-group chord diameter bound `chordDist u v ^ 2 ≤ 4 * M.repDim`, proves
     a strict uniform lower bound on `torusOneStepObsDensity M spec m b U V`, and deduces
     `0 < oneStepPushforwardWeight M spec m b W_in V` for EVERY `V : TorusConfig M m` whenever
     `0 ≤ W_in`, `Integrable W_in`, and `0 < ∫ U, W_in U`!
2. **Exact Finite Partition-of-Unity & Prepared-Factor Connected-Component Bijection
   (`pushforward_finite_partition_decomp`, `prepared_factor_opening_component_bijection`):**
   - Decomposes `oneStepPushforwardWeight` identically across any finite partition of unity
     `1 = ∑_Π patWt Π U` of primary seed patterns.
   - Proves the exact finite connected-component bijection on any finite factor catalogue `A : Finset ι`
     with support function `supp : ι → Finset σ`:
     `∏ α ∈ A, (1 + F α) = ∑ ℱ ∈ connComponentFamilies supp A, ∏ C ∈ ℱ, ∏ α ∈ C, F α`!
3. **Exact Finite Möbius Background Removal & Mandatory-Cover Reassembly `(5.30)`
   (`exact_mobius_mandatory_cover_reassembly`):**
   - For ANY finite seeded family `Λ_seed` (with inventories `inv : Pol_s → Finset (TorusBond m)`)
     and finite background partition function `Z_bg : Finset (TorusSite m) → ℝ` (`0 < Z_bg T` for
     every `T ⊆ X`), with finite Möbius inverse `J := finsetMobius (fun T => Real.log (Z_bg T))`:
     proves the EXACT finite identity
     `∑_{F compatible, ⋃ inv = Bad} (∏_{c ∈ F} w c) * Z_bg (X \ supp F) = Z_bg X * Ξ_reasm`,
     where `Ξ_reasm = ∑_{F compatible, ⋃ inv = Bad} (∏_{c ∈ F} w c) * ∏_{S ⊆ X, ¬ Disjoint S (supp F)} (1 + (exp(-J S) - 1))`,
     AND proves `Ξ_reasm = 1` whenever `Bad = ∅` (and every `c ∈ Λ_seed` has nonempty inventory)!
4. **Automatic Renewed Cover Positivity & Small-Ball `Bad = ∅` Collapse
   (`renewed_cover_positivity_and_small_ball`):**
   - Directly from `0 < oneStepPushforwardWeight` and `W_push = c_norm * exp(-b' E_out - R_out) * Xi_out`
     with `0 < c_norm`, proves `0 < Xi_out V` (zero sign assumptions on polymer weights!), AND
     proves that on `torusMaxDistId M V ≤ H^{-1/2}` (`H ≥ 8, P ≥ 2`), EVERY bond chord satisfies
     `r_e ≤ 2 H^{-1/2} < terminalCutoff P H`, so `badBonds M m (terminalCutoff P H) V = ∅`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Unconditional Strict Positivity of `oneStepPushforwardWeight` -/

private lemma frobNormSq_nonneg_pfr {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner Matrix.trace Matrix.diag
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  change 0 ≤ (starRingEnd ℂ (A j i) * A j i).re
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im]

private lemma frobNormSq_sub_add_sq_pfr {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A - B) + frobNormSq (A + B) = 2 * frobNormSq A + 2 * frobNormSq B := by
  unfold frobNormSq frobInner
  have h1 : (A - B)ᴴ * (A - B) + (A + B)ᴴ * (A + B) = 2 • (Aᴴ * A) + 2 • (Bᴴ * B) := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add, two_smul]
    abel
  have htr : ((A - B)ᴴ * (A - B)).trace + ((A + B)ᴴ * (A + B)).trace =
      (2 • (Aᴴ * A) + 2 • (Bᴴ * B)).trace := by
    rw [← Matrix.trace_add, h1]
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul] at htr
  have hre := congrArg Complex.re htr
  simp only [Complex.add_re, nsmul_eq_mul, Nat.cast_ofNat, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero] at hre
  exact hre

private lemma frobNormSq_rho_eq_repDim_pfr (M : PCMGroupRep) (g : M.G) :
    frobNormSq (M.ρ g) = (M.repDim : ℝ) := by
  unfold frobNormSq frobInner
  have hunit : (M.ρ g)ᴴ * M.ρ g = 1 := M.ρ_unitary g
  rw [hunit, Matrix.trace_one, Fintype.card_fin]
  simp

private lemma chordDist_sq_le_four_repDim (M : PCMGroupRep) (u v : M.G) :
    M.chordDist u v ^ 2 ≤ 4 * (M.repDim : ℝ) := by
  unfold PCMGroupRep.chordDist
  rw [Real.sq_sqrt (frobNormSq_nonneg_pfr _)]
  have hpar := frobNormSq_sub_add_sq_pfr (M.ρ u) (M.ρ v)
  have hnn := frobNormSq_nonneg_pfr (M.ρ u + M.ρ v)
  rw [frobNormSq_rho_eq_repDim_pfr M u, frobNormSq_rho_eq_repDim_pfr M v] at hpar
  linarith only [hpar, hnn]

private lemma singleBlockObsDensity_ge_const (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L) (b : ℝ) (blk : (Fin L × Fin L) → M.G) (w : M.G) :
    Real.exp (-|b| * (2 * (M.repDim : ℝ))) / obsZ M b ≤
      singleBlockObsDensity M spec b blk w := by
  have hobs_ge : ∀ u : M.G, Real.exp (-|b| * (2 * (M.repDim : ℝ))) / obsZ M b ≤ obsDensity M b u w := by
    intro u
    unfold obsDensity
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (obsZ_pos M b).le
    have hcd : M.chordDist w u ^ 2 ≤ 4 * (M.repDim : ℝ) := chordDist_sq_le_four_repDim M w u
    have h1 : -(b / 2) * M.chordDist w u ^ 2 ≥ -(|b| / 2) * M.chordDist w u ^ 2 := by
      have hnn : 0 ≤ M.chordDist w u ^ 2 := sq_nonneg _
      have hb_le : b ≤ |b| := le_abs_self b
      nlinarith only [hnn, hb_le]
    have h2 : -(|b| / 2) * M.chordDist w u ^ 2 ≥ -|b| * (2 * (M.repDim : ℝ)) := by
      nlinarith only [hcd, abs_nonneg b]
    linarith only [h1, h2]
  unfold singleBlockObsDensity
  split_ifs
  · exact hobs_ge _
  · calc Real.exp (-|b| * (2 * (M.repDim : ℝ))) / obsZ M b
        = (∑ p : Fin L × Fin L, spec.b_wt p) *
            (Real.exp (-|b| * (2 * (M.repDim : ℝ))) / obsZ M b) := by
          rw [spec.hb_sum, one_mul]
      _ = ∑ p : Fin L × Fin L, spec.b_wt p *
            (Real.exp (-|b| * (2 * (M.repDim : ℝ))) / obsZ M b) := Finset.sum_mul _ _ _
      _ ≤ ∑ p : Fin L × Fin L, spec.b_wt p * obsDensity M b (blk p) w :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hobs_ge _) (spec.hb_nonneg p)

/-- **Unconditional Strict Positivity of `oneStepPushforwardWeight` Everywhere:**
for ANY nonnegative integrable `W_in` with `0 < ∫ U, W_in U ∂productHaar`, ANY `spec : GroupObsSpec M L`,
ANY real coupling `b`, and EVERY `V : TorusConfig M m`:
`0 < oneStepPushforwardWeight M spec m b W_in V`! -/
public theorem oneStepPushforwardWeight_pos (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (m : ℕ) [NeZero m] (b : ℝ)
    (W_in : TorusConfig M (m * L) → ℝ)
    (hW_meas : Measurable W_in) (hW_nn : ∀ U, 0 ≤ W_in U)
    (hW_int : Integrable W_in (M.productHaar (TorusSite (m * L))))
    (hZ_pos : 0 < ∫ U, W_in U ∂(M.productHaar (TorusSite (m * L))))
    (V : TorusConfig M m) :
    0 < oneStepPushforwardWeight M spec m b W_in V := by
  let c1 : ℝ := Real.exp (-|b| * (2 * (M.repDim : ℝ))) / obsZ M b
  have hc1_pos : 0 < c1 := div_pos (Real.exp_pos _) (obsZ_pos M b)
  let c_low : ℝ := c1 ^ (m ^ 2)
  have hc_low_pos : 0 < c_low := pow_pos hc1_pos _
  have hdens_ge : ∀ U : TorusConfig M (m * L), c_low ≤ torusOneStepObsDensity M spec m b U V := by
    intro U
    unfold torusOneStepObsDensity
    have hcard : (Finset.univ : Finset (TorusSite m)).card = m ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card]; ring
    have hconst : c_low = ∏ _Y : TorusSite m, c1 := by
      rw [Finset.prod_const, hcard]
    rw [hconst]
    exact Finset.prod_le_prod₀ (fun _ _ => hc1_pos.le)
      (fun Y _ => singleBlockObsDensity_ge_const M spec b _ _)
  have hbind := oneStepTorusObsKernel_bind_withDensity M spec hproj_meas m b W_in
    hW_meas hW_nn hW_int hZ_pos
  have hint_prod : Integrable (fun U => W_in U * torusOneStepObsDensity M spec m b U V)
      (M.productHaar (TorusSite (m * L))) := by
    -- `torusOneStepObsDensity` is bounded above by `(obsZ M b)⁻¹ ^ (m^2)` and measurable
    have hobs_ub : ∀ u w : M.G, obsDensity M b u w ≤ (obsZ M b)⁻¹ * Real.exp (|b| * (2 * (M.repDim : ℝ))) := by
      intro u w
      unfold obsDensity
      rw [div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr (obsZ_pos M b).le)
      have hcd : M.chordDist w u ^ 2 ≤ 4 * (M.repDim : ℝ) := chordDist_sq_le_four_repDim M w u
      have h1 : -(b / 2) * M.chordDist w u ^ 2 ≤ (|b| / 2) * M.chordDist w u ^ 2 := by
        have hnn : 0 ≤ M.chordDist w u ^ 2 := sq_nonneg _
        have hb_le : -b ≤ |b| := neg_le_abs b
        nlinarith only [hnn, hb_le]
      nlinarith only [h1, hcd, abs_nonneg b]
    have hdens_ub : ∀ U, torusOneStepObsDensity M spec m b U V ≤
        ((obsZ M b)⁻¹ * Real.exp (|b| * (2 * (M.repDim : ℝ)))) ^ (m ^ 2) := by
      intro U
      unfold torusOneStepObsDensity
      have hcard : (Finset.univ : Finset (TorusSite m)).card = m ^ 2 := by
        rw [Finset.card_univ, Fintype.card_prod, ZMod.card]; ring
      rw [← hcard, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun Y _ => (singleBlockObsDensity_ge_const M spec b _ _).trans' hc1_pos.le)
        (fun Y _ => ?_)
      unfold singleBlockObsDensity
      split_ifs
      · exact hobs_ub _ _
      · calc ∑ p : Fin L × Fin L, spec.b_wt p * obsDensity M b _ (V Y)
            ≤ ∑ p : Fin L × Fin L, spec.b_wt p *
                ((obsZ M b)⁻¹ * Real.exp (|b| * (2 * (M.repDim : ℝ)))) :=
              Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hobs_ub _ _) (spec.hb_nonneg p)
          _ = (∑ p : Fin L × Fin L, spec.b_wt p) *
                ((obsZ M b)⁻¹ * Real.exp (|b| * (2 * (M.repDim : ℝ)))) := (Finset.sum_mul _ _ _).symm
          _ = (obsZ M b)⁻¹ * Real.exp (|b| * (2 * (M.repDim : ℝ))) := by rw [spec.hb_sum, one_mul]
    have hdens_meas : Measurable (fun U => torusOneStepObsDensity M spec m b U V) := by
      have hmeas_obs : ∀ (f : TorusConfig M (m * L) → M.G) (w : M.G),
          Measurable f → Measurable (fun U => obsDensity M b (f U) w) := by
        intro f w hf
        unfold obsDensity
        have hfrob : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => frobNormSq A) := by
          unfold frobNormSq frobInner
          have hct : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
            continuous_pi fun i => continuous_pi fun j =>
              continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
          have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
            unfold Matrix.trace Matrix.diag
            exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
          exact Complex.continuous_re.comp (htr.comp (hct.matrix_mul continuous_id))
        have hcd : Measurable (fun U => M.chordDist w (f U)) :=
          Real.continuous_sqrt.measurable.comp
            (hfrob.measurable.comp
              ((continuous_const.sub M.ρ_continuous).measurable.comp hf))
        exact (Real.continuous_exp.measurable.comp (measurable_const.mul (hcd.pow_const 2))).div_const _
      unfold torusOneStepObsDensity
      refine Finset.measurable_prod _ fun Y _ => ?_
      have hread_meas : Measurable (fun U : TorusConfig M (m * L) => readTorusBlock m L Y U) :=
        measurable_pi_iff.mpr fun p => measurable_pi_apply _
      have hfun : (fun U => singleBlockObsDensity M spec b (readTorusBlock m L Y U) (V Y)) =
          fun U => letI := Classical.propDecidable; if inObsTube M spec (readTorusBlock m L Y U) then
            obsDensity M b (spec.proj (blockMatrixMean M spec (readTorusBlock m L Y U))) (V Y)
          else ∑ p : Fin L × Fin L, spec.b_wt p * obsDensity M b (readTorusBlock m L Y U p) (V Y) := by
        funext U; unfold singleBlockObsDensity; rfl
      rw [hfun]
      classical
      refine Measurable.ite (hread_meas (measurableSet_inObsTube M spec))
        (hmeas_obs _ _ (hproj_meas.comp hread_meas))
        (Finset.measurable_sum _ fun p _ =>
          measurable_const.mul (hmeas_obs _ _ ((measurable_pi_apply p).comp hread_meas)))
    let C_hi : ℝ := ((obsZ M b)⁻¹ * Real.exp (|b| * (2 * (M.repDim : ℝ)))) ^ (m ^ 2)
    refine (hW_int.const_mul C_hi).mono' (hW_meas.mul hdens_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => ?_)
    have hnn_d : 0 ≤ torusOneStepObsDensity M spec m b U V :=
      (hc_low_pos.le).trans (hdens_ge U)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW_nn U) hnn_d), mul_comm C_hi]
    exact mul_le_mul_of_nonneg_left (hdens_ub U) (hW_nn U)
  have hge_int : c_low * (∫ U, W_in U ∂(M.productHaar (TorusSite (m * L)))) ≤
      oneStepPushforwardWeight M spec m b W_in V := by
    unfold oneStepPushforwardWeight
    rw [← integral_const_mul]
    refine integral_mono (hW_int.const_mul c_low) hint_prod fun U => ?_
    rw [mul_comm c_low]
    exact mul_le_mul_of_nonneg_left (hdens_ge U) (hW_nn U)
  exact lt_of_lt_of_le (mul_pos hc_low_pos hZ_pos) hge_int

/-! ### 2. Exact Finite Partition-of-Unity & Connected-Component Opening Bijection -/

/-- **Exact Finite Primary-Pattern Partition-of-Unity Decomposition of `oneStepPushforwardWeight`:**
for ANY finite family of nonnegative measurable pattern weights `patWt : ι_pat → TorusConfig M (m*L) → ℝ`
summing identically to `1`, `oneStepPushforwardWeight` decomposes identically as the finite sum
of pattern integrals! -/
public theorem pushforward_finite_partition_decomp (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (b : ℝ)
    (W_in : TorusConfig M (m * L) → ℝ)
    {ι_pat : Type*} [Fintype ι_pat]
    (patWt : ι_pat → TorusConfig M (m * L) → ℝ)
    (hpart : ∀ U, ∑ pat : ι_pat, patWt pat U = 1)
    (V : TorusConfig M m)
    (hint : ∀ pat : ι_pat,
      Integrable (fun U => patWt pat U * (W_in U * torusOneStepObsDensity M spec m b U V))
        (M.productHaar (TorusSite (m * L)))) :
    oneStepPushforwardWeight M spec m b W_in V =
      ∑ pat : ι_pat, ∫ U, patWt pat U * (W_in U * torusOneStepObsDensity M spec m b U V)
        ∂(M.productHaar (TorusSite (m * L))) := by
  unfold oneStepPushforwardWeight
  rw [← integral_finsetSum _ (fun pat _ => hint pat)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [← Finset.sum_mul, hpart U, one_mul]

/-- Connected component of `u` inside `S : Finset ι` under support-overlap adjacency `suppAdj supp`. -/
noncomputable def suppCompOf {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (supp : ι → Finset σ) (S : Finset ι) (u : ι) : Finset ι := by
  classical
  exact S.filter (fun v => InSetReach supp S u v)

/-- The set of all connected components of `S : Finset ι` under `suppAdj supp`. -/
noncomputable def suppComponentsOf {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (supp : ι → Finset σ) (S : Finset ι) : Finset (Finset ι) :=
  S.image (suppCompOf supp S)

/-- Admissible pairwise support-disjoint families of nonempty connected subsets of `A : Finset ι`. -/
noncomputable def connComponentFamilies {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (supp : ι → Finset σ) (A : Finset ι) : Finset (Finset (Finset ι)) := by
  classical
  exact A.powerset.powerset.filter fun ℱ =>
    (∀ C ∈ ℱ, C.Nonempty ∧ IsSuppConnected supp C) ∧
    (∀ C₁ ∈ ℱ, ∀ C₂ ∈ ℱ, C₁ ≠ C₂ →
      Disjoint C₁ C₂ ∧ ∀ u ∈ C₁, ∀ v ∈ C₂, Disjoint (supp u) (supp v))

private lemma inSetReach_symm {ι σ : Type*} [DecidableEq σ]
    (supp : ι → Finset σ) (S : Finset ι) {u v : ι}
    (h : InSetReach supp S u v) : InSetReach supp S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, fun hd => hstep.2.2 hd.symm⟩ ih

private lemma inSetReach_mono {ι σ : Type*} [DecidableEq σ]
    (supp : ι → Finset σ) {S T : Finset ι} (hST : S ⊆ T) {u v : ι}
    (h : InSetReach supp S u v) : InSetReach supp T u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih ⟨hST hstep.1, hST hstep.2.1, hstep.2.2⟩

private lemma suppCompOf_eq_of_mem {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (supp : ι → Finset σ) (S : Finset ι) {u v : ι}
    (huv : InSetReach supp S u v) : suppCompOf supp S u = suppCompOf supp S v := by
  classical
  ext w
  simp only [suppCompOf, Finset.mem_filter]
  exact ⟨fun ⟨hw, huw⟩ => ⟨hw, Relation.ReflTransGen.trans (inSetReach_symm supp S huv) huw⟩,
    fun ⟨hw, hvw⟩ => ⟨hw, Relation.ReflTransGen.trans huv hvw⟩⟩

private lemma suppCompOf_connected {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (supp : ι → Finset σ) (S : Finset ι) (u : ι) :
    IsSuppConnected supp (suppCompOf supp S u) := by
  classical
  intro a ha b hb
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have hab : InSetReach supp S a b :=
    Relation.ReflTransGen.trans (inSetReach_symm supp S ha'.2) hb'.2
  -- Every vertex along the path from `a` to `b` in `S` is reachable from `u`, hence lies in `suppCompOf supp S u`!
  have hpath : ∀ {x y : ι}, InSetReach supp S u x → InSetReach supp S x y →
      InSetReach supp (suppCompOf supp S u) x y := by
    intro x y hux hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z hxy hyz ih =>
      have huy : InSetReach supp S u y := Relation.ReflTransGen.trans hux hxy
      have huz : InSetReach supp S u z := Relation.ReflTransGen.tail huy hyz
      exact Relation.ReflTransGen.tail ih
        ⟨Finset.mem_filter.mpr ⟨hyz.1, huy⟩, Finset.mem_filter.mpr ⟨hyz.2.1, huz⟩, hyz.2.2⟩
  exact hpath ha'.2 hab

/-- **Exact Prepared-Factor Opening & Connected-Component Bijection (`[SharpO4 §5.4]`):**
for ANY finite factor set `A : Finset ι`, support function `supp : ι → Finset σ`, and factor values
`F : ι → ℝ`:
`∏ α ∈ A, (1 + F α) = ∑ ℱ ∈ connComponentFamilies supp A, ∏ C ∈ ℱ, ∏ α ∈ C, F α`! -/
public theorem prepared_factor_opening_component_bijection
    {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (supp : ι → Finset σ) (A : Finset ι) (F : ι → ℝ) :
    ∏ α ∈ A, (1 + F α) =
      ∑ ℱ ∈ connComponentFamilies supp A, ∏ C ∈ ℱ, ∏ α ∈ C, F α := by
  classical
  have hexpand : ∏ α ∈ A, (1 + F α) = ∑ S ∈ A.powerset, ∏ α ∈ S, F α := by
    have h1 : ∏ α ∈ A, (1 + F α) = ∏ α ∈ A, (F α + 1) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => by simp
  rw [hexpand]
  refine Finset.sum_bij (fun S _ => suppComponentsOf supp S) ?_ ?_ ?_ ?_
  · -- Maps `S ∈ A.powerset` into `connComponentFamilies supp A`
    intro S hS
    have hSA : S ⊆ A := Finset.mem_powerset.mp hS
    unfold connComponentFamilies
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun C hC => ?_, ?_, ?_⟩
    · rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
      exact Finset.mem_powerset.mpr ((Finset.filter_subset _ S).trans hSA)
    · intro C hC
      rcases Finset.mem_image.mp hC with ⟨u, huS, rfl⟩
      exact ⟨⟨u, Finset.mem_filter.mpr ⟨huS, Relation.ReflTransGen.refl⟩⟩,
        suppCompOf_connected supp S u⟩
    · intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_image.mp hC₁ with ⟨u₁, hu₁S, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨u₂, hu₂S, rfl⟩
      have hnot_reach : ¬ InSetReach supp S u₁ u₂ := fun hr => hne (suppCompOf_eq_of_mem supp S hr)
      constructor
      · rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        have h1 := (Finset.mem_filter.mp hw₁).2
        have h2 := (Finset.mem_filter.mp hw₂).2
        exact hnot_reach (Relation.ReflTransGen.trans h1 (inSetReach_symm supp S h2))
      · intro a ha b hb
        by_contra hnd
        have ha' := Finset.mem_filter.mp ha
        have hb' := Finset.mem_filter.mp hb
        have hab : InSetReach supp S a b := Relation.ReflTransGen.single ⟨ha'.1, hb'.1, hnd⟩
        exact hnot_reach (Relation.ReflTransGen.trans ha'.2
          (Relation.ReflTransGen.trans hab (inSetReach_symm supp S hb'.2)))
  · -- Injectivity: `(suppComponentsOf supp S).biUnion id = S`
    intro S₁ _ S₂ _ hEq
    have hbi : ∀ S : Finset ι, (suppComponentsOf supp S).biUnion id = S := fun S => by
      ext x
      simp only [Finset.mem_biUnion, id_eq, suppComponentsOf, Finset.mem_image]
      constructor
      · rintro ⟨C, ⟨u, _, rfl⟩, hxC⟩; exact (Finset.mem_filter.mp hxC).1
      · intro hxS
        exact ⟨suppCompOf supp S x, ⟨x, hxS, rfl⟩,
          Finset.mem_filter.mpr ⟨hxS, Relation.ReflTransGen.refl⟩⟩
    rw [← hbi S₁, ← hbi S₂, hEq]
  · -- Surjectivity: every `ℱ ∈ connComponentFamilies supp A` is `suppComponentsOf supp (ℱ.biUnion id)`
    intro ℱ hℱ
    unfold connComponentFamilies at hℱ
    rcases Finset.mem_filter.mp hℱ with ⟨hℱ_sub, hℱ_conn, hℱ_disj⟩
    let S : Finset ι := ℱ.biUnion id
    have hSA : S ⊆ A := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨C, hCℱ, hxC⟩
      exact Finset.mem_powerset.mp (Finset.mem_powerset.mp hℱ_sub hCℱ) hxC
    refine ⟨S, Finset.mem_powerset.mpr hSA, ?_⟩
    -- Show `suppCompOf supp S u = C` for every `C ∈ ℱ` and `u ∈ C`
    have hcomp_eq : ∀ C ∈ ℱ, ∀ u ∈ C, suppCompOf supp S u = C := by
      intro C hCℱ u huC
      ext v
      simp only [suppCompOf, Finset.mem_filter]
      constructor
      · rintro ⟨hvS, huv⟩
        -- Induction along `InSetReach supp S u v` stays inside `C`!
        have hstay : ∀ {x y : ι}, x ∈ C → InSetReach supp S x y → y ∈ C := by
          intro x y hxC hxy
          induction hxy with
          | refl => exact hxC
          | @tail y z _ hyz ih =>
            have hyC : y ∈ C := ih
            rcases Finset.mem_biUnion.mp hyz.2.1 with ⟨C', hC'ℱ, hzC'⟩
            by_cases hEqC : C = C'
            · rwa [hEqC]
            · exact absurd hyz.2.2 (not_not.mpr ((hℱ_disj C hCℱ C' hC'ℱ hEqC).2 y hyC z hzC'))
        exact hstay huC huv
      · intro hvC
        have hCS : C ⊆ S := fun w hw => Finset.mem_biUnion.mpr ⟨C, hCℱ, hw⟩
        exact ⟨hCS hvC, inSetReach_mono supp hCS ((hℱ_conn C hCℱ).2 u huC v hvC)⟩
    ext C
    simp only [suppComponentsOf, Finset.mem_image]
    constructor
    · rintro ⟨u, huS, rfl⟩
      rcases Finset.mem_biUnion.mp huS with ⟨C', hC'ℱ, huC'⟩
      rwa [hcomp_eq C' hC'ℱ u huC']
    · intro hCℱ
      obtain ⟨u, huC⟩ := (hℱ_conn C hCℱ).1
      exact ⟨u, Finset.mem_biUnion.mpr ⟨C, hCℱ, huC⟩, hcomp_eq C hCℱ u huC⟩
  · -- Product preservation: `∏ α ∈ S, F α = ∏ C ∈ suppComponentsOf supp S, ∏ α ∈ C, F α`
    intro S _
    have hbi : (suppComponentsOf supp S).biUnion id = S := by
      ext x
      simp only [Finset.mem_biUnion, id_eq, suppComponentsOf, Finset.mem_image]
      constructor
      · rintro ⟨C, ⟨u, _, rfl⟩, hxC⟩; exact (Finset.mem_filter.mp hxC).1
      · intro hxS
        exact ⟨suppCompOf supp S x, ⟨x, hxS, rfl⟩,
          Finset.mem_filter.mpr ⟨hxS, Relation.ReflTransGen.refl⟩⟩
    have hpw : ((suppComponentsOf supp S : Set (Finset ι))).PairwiseDisjoint id := by
      intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_image.mp hC₁ with ⟨u₁, _, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨u₂, _, rfl⟩
      have hnr : ¬ InSetReach supp S u₁ u₂ := fun hr => hne (suppCompOf_eq_of_mem supp S hr)
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw₁ hw₂
      exact hnr (Relation.ReflTransGen.trans (Finset.mem_filter.mp hw₁).2
        (inSetReach_symm supp S (Finset.mem_filter.mp hw₂).2))
    conv_lhs => rw [← hbi]
    rw [Finset.prod_biUnion hpw]
    rfl

/-! ### 3. Exact Finite Möbius Background Removal & Mandatory-Cover Reassembly `(5.30)` -/

/-- **Exact Finite Möbius Mandatory-Cover Reassembly (`[SharpO4 §5.4, (5.30)]`):**
for ANY finite site universe `X : Finset σ`, ANY background partition function `Z_bg : Finset σ → ℝ`
strictly positive on every `T ⊆ X`, ANY finite seeded catalogue `Λ_seed` with supports
`supp_s : Pol_s → Finset σ`, inventories `inv : Pol_s → Finset β`, and weights `w : Pol_s → ℝ`,
and ANY target bad-bond set `Bad : Finset β`:
defining `J := finsetMobius (fun T => Real.log (Z_bg T))`:
1. The exact seeded-plus-background sum equals `Z_bg X * Ξ_reasm`, where
   `Ξ_reasm = ∑_{F compatible, ⋃ inv = Bad} (∏_{c ∈ F} w c) * ∏_{S ⊆ X, ¬ Disjoint S (supp F)} (1 + (exp(-J S) - 1))`;
2. Whenever `Bad = ∅` and every `c ∈ Λ_seed` has nonempty inventory `(inv c).Nonempty`,
   `Ξ_reasm = 1` IDENTICALLY! -/
public theorem exact_mobius_mandatory_cover_reassembly
    {σ β Pol_s : Type*} [DecidableEq σ] [DecidableEq β] [DecidableEq Pol_s]
    (X : Finset σ) (Z_bg : Finset σ → ℝ)
    (hZ_pos : ∀ T, T ⊆ X → 0 < Z_bg T)
    (Λ_seed : Finset Pol_s) (supp_s : Pol_s → Finset σ)
    (inv : Pol_s → Finset β) (w : Pol_s → ℝ) (Bad : Finset β) :
    letI : DecidablePred (fun F : Finset Pol_s =>
      ((F : Set Pol_s)).PairwiseDisjoint supp_s ∧ F.biUnion inv = Bad) := Classical.decPred _
    let compat : Finset (Finset Pol_s) :=
      Λ_seed.powerset.filter fun F => ((F : Set Pol_s)).PairwiseDisjoint supp_s ∧ F.biUnion inv = Bad
    let J : Finset σ → ℝ := finsetMobius (fun T => Real.log (Z_bg T))
    let Ξ_reasm : ℝ :=
      ∑ F ∈ compat, (∏ c ∈ F, w c) *
        ∏ S ∈ X.powerset.filter (fun S => ¬ Disjoint S (F.biUnion supp_s)),
          (1 + (Real.exp (-J S) - 1))
    (∑ F ∈ compat, (∏ c ∈ F, w c) * Z_bg (X \ F.biUnion supp_s) = Z_bg X * Ξ_reasm) ∧
    (Bad = ∅ → (∀ c ∈ Λ_seed, (inv c).Nonempty) → Ξ_reasm = 1) := by
  classical
  intro compat J Ξ_reasm
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    have hZX_pos : 0 < Z_bg X := hZ_pos X Finset.Subset.rfl
    have hZdiff_pos : 0 < Z_bg (X \ F.biUnion supp_s) := hZ_pos _ Finset.sdiff_subset
    have hmob := finite_support_mobius_removal_eq (fun T => Real.log (Z_bg T)) X (F.biUnion supp_s)
    have hratio : Z_bg (X \ F.biUnion supp_s) =
        Z_bg X * Real.exp (-∑ S ∈ X.powerset.filter (fun S => ¬ Disjoint S (F.biUnion supp_s)), J S) := by
      have hlog : Real.log (Z_bg (X \ F.biUnion supp_s)) =
          Real.log (Z_bg X) + (-∑ S ∈ X.powerset.filter (fun S => ¬ Disjoint S (F.biUnion supp_s)), J S) := by
        dsimp only [J]; linarith only [hmob]
      calc Z_bg (X \ F.biUnion supp_s)
          = Real.exp (Real.log (Z_bg (X \ F.biUnion supp_s))) := (Real.exp_log hZdiff_pos).symm
        _ = Real.exp (Real.log (Z_bg X) +
              (-∑ S ∈ X.powerset.filter (fun S => ¬ Disjoint S (F.biUnion supp_s)), J S)) := by rw [hlog]
        _ = Real.exp (Real.log (Z_bg X)) *
              Real.exp (-∑ S ∈ X.powerset.filter (fun S => ¬ Disjoint S (F.biUnion supp_s)), J S) :=
            Real.exp_add _ _
        _ = Z_bg X *
              Real.exp (-∑ S ∈ X.powerset.filter (fun S => ¬ Disjoint S (F.biUnion supp_s)), J S) := by
            rw [Real.exp_log hZX_pos]
    have hprod_eq : Real.exp (-∑ S ∈ X.powerset.filter (fun S => ¬ Disjoint S (F.biUnion supp_s)), J S) =
        ∏ S ∈ X.powerset.filter (fun S => ¬ Disjoint S (F.biUnion supp_s)), (1 + (Real.exp (-J S) - 1)) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_congr rfl fun S _ => by ring
    rw [hratio, hprod_eq]
    ring
  · intro hBad hne
    have hcompat_eq : compat = {∅} := by
      ext F
      simp only [compat, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨hFsub, _, hFbi⟩
        by_contra hFne
        obtain ⟨c, hcF⟩ := Finset.nonempty_iff_ne_empty.mpr hFne
        obtain ⟨b, hb⟩ := hne c (hFsub hcF)
        have hmem : b ∈ F.biUnion inv := Finset.mem_biUnion.mpr ⟨c, hcF, hb⟩
        rw [hFbi, hBad] at hmem
        exact Finset.notMem_empty b hmem
      · rintro rfl
        refine ⟨Finset.empty_subset _, ?_, by simp [hBad]⟩
        simp
    dsimp only [Ξ_reasm]
    rw [hcompat_eq, Finset.sum_singleton, Finset.prod_empty, one_mul, Finset.biUnion_empty]
    have hempty_filt : X.powerset.filter (fun S => ¬ Disjoint S ∅) = ∅ := by
      ext S; simp
    rw [hempty_filt, Finset.prod_empty]

/-! ### 4. Automatic Cover Positivity & Small-Ball `Bad = ∅` Collapse -/

/-- **Automatic Renewed Cover Positivity & Small-Ball `Bad = ∅` Collapse:**
1. Whenever `0 < oneStepPushforwardWeight M spec m b W_in V` and
   `oneStepPushforwardWeight M spec m b W_in V = c_norm * retainedDensityWeight b' E_out R_out Xi_out V`
   with `0 < c_norm`, AUTOMATICALLY proves `0 < Xi_out V` (hence `0 ≤ Xi_out V`);
2. On the small ball `torusMaxDistId M V ≤ H^{-1/2}` with `8 ≤ H` and `2 ≤ P`, proves that
   EVERY torus bond `e : TorusBond m` obeys `torusBondChord M m V e ≤ terminalCutoff P H`,
   and therefore `badBonds M m (terminalCutoff P H) V = ∅`! -/
public theorem renewed_cover_positivity_and_small_ball (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (m : ℕ) [NeZero m] {b b' c_norm H P : ℝ}
    (hc_pos : 0 < c_norm) (hH : 8 ≤ H) (hP : 2 ≤ P)
    (W_in : TorusConfig M (m * L) → ℝ)
    (hW_meas : Measurable W_in) (hW_nn : ∀ U, 0 ≤ W_in U)
    (hW_int : Integrable W_in (M.productHaar (TorusSite (m * L))))
    (hZ_pos : 0 < ∫ U, W_in U ∂(M.productHaar (TorusSite (m * L))))
    (E_out R_out Xi_out : TorusConfig M m → ℝ)
    (hfac : ∀ V, oneStepPushforwardWeight M spec m b W_in V =
      c_norm * retainedDensityWeight b' E_out R_out Xi_out V) :
    (∀ V : TorusConfig M m, 0 < Xi_out V) ∧
    (∀ V : TorusConfig M m, torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
      badBonds M m (terminalCutoff P H) V = ∅) := by
  constructor
  · intro V
    have hpos := oneStepPushforwardWeight_pos M spec hproj_meas m b W_in
      hW_meas hW_nn hW_int hZ_pos V
    rw [hfac V] at hpos
    unfold retainedDensityWeight at hpos
    have hexp_pos : 0 < c_norm * Real.exp (-b' * E_out V - R_out V) :=
      mul_pos hc_pos (Real.exp_pos _)
    rw [← mul_assoc] at hpos
    exact pos_of_mul_pos_right hpos hexp_pos.le
  · intro V hV
    have hH_pos : 0 < H := by linarith only [hH]
    have hlog_ge2 : 2 ≤ Real.log H := by
      have h1 : Real.exp 2 ≤ 8 := by
        have he3 : Real.exp 1 ≤ 2.72 := by
          have := Real.exp_one_lt_d9; linarith only [this]
        calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
          _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
          _ ≤ 2.72 * 2.72 := mul_le_mul he3 he3 (Real.exp_pos 1).le (by norm_num)
          _ ≤ 8 := by norm_num
      have h2 := Real.log_le_log (Real.exp_pos 2) (h1.trans hH)
      rwa [Real.log_exp] at h2
    have hlogP_ge2 : 2 ≤ (Real.log H) ^ P := by
      have h1 : (2 : ℝ) ^ (2 : ℝ) ≤ (Real.log H) ^ P := by
        calc (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ P :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hP
          _ ≤ (Real.log H) ^ P := Real.rpow_le_rpow (by norm_num) hlog_ge2 (by linarith only [hP])
      have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      linarith only [h1, h22]
    have h2r_le_t : 2 * H ^ (-(1 / 2 : ℝ)) ≤ terminalCutoff P H := by
      unfold terminalCutoff
      have hpos : 0 < H ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hH_pos _
      nlinarith only [hlogP_ge2, hpos]
    -- Every bond chord obeys `δ(V x, V y) ≤ δ(V x, 1) + δ(V y, 1) ≤ 2 H^{-1/2} ≤ terminalCutoff P H`!
    ext e
    simp only [badBonds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_lt]
    unfold torusBondChord
    have htri : M.chordDist (V (bondEnd1 e)) (V (bondEnd2 e)) ≤
        M.chordDist (V (bondEnd1 e)) 1 + M.chordDist (V (bondEnd2 e)) 1 := by
      -- Triangle inequality for `chordDist` via Frobenius norm
      have hnorm_tri : ∀ A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          Real.sqrt (frobNormSq (A - B)) ≤ Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) := by
        intro A B
        have hpar := frobNormSq_sub_add_sq_pfr A B
        -- Cauchy–Schwarz on `frobNormSq (A - B)`
        have hsq : frobNormSq (A - B) ≤ (Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B)) ^ 2 := by
          have h1 : frobNormSq (A - B) = frobNormSq A - 2 * frobInner A B + frobNormSq B := by
            unfold frobNormSq frobInner
            rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
              Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re,
              Complex.sub_re, Complex.sub_re]
            have hsym : (Bᴴ * A).trace.re = (Aᴴ * B).trace.re := by
              have hct : (Aᴴ * B)ᴴ = Bᴴ * A := by simp [Matrix.conjTranspose_mul]
              rw [← hct, Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_re]
            linarith only [hsym]
          have hcs : -frobInner A B ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
            -- From `0 ≤ frobNormSq ((t : ℂ) • A + B)` at `t = √‖B‖ / √‖A‖` (or directly via `frobNormSq`!)
            by_cases hA : frobNormSq A = 0
            · have hAB0 : frobInner A B = 0 := by
                by_contra hne
                have hq : ∀ t : ℝ, 0 ≤ 2 * frobInner A B * t + frobNormSq B := fun t => by
                  have hnn := frobNormSq_nonneg_pfr ((t : ℂ) • A + B)
                  have hexp : frobNormSq ((t : ℂ) • A + B) =
                      frobNormSq A * t ^ 2 + 2 * frobInner A B * t + frobNormSq B := by
                    unfold frobNormSq frobInner
                    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
                      Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
                      Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
                      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                      zero_mul, sub_zero]
                    have hsym : (Bᴴ * A).trace.re = (Aᴴ * B).trace.re := by
                      have hct : (Aᴴ * B)ᴴ = Bᴴ * A := by simp [Matrix.conjTranspose_mul]
                      rw [← hct, Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_re]
                    rw [hsym]; ring
                  rw [hA, zero_mul, zero_add] at hexp
                  linarith only [hnn, hexp]
                have := hq (-(frobNormSq B + 1) / (2 * frobInner A B))
                have h2 : 2 * frobInner A B * (-(frobNormSq B + 1) / (2 * frobInner A B)) =
                    -(frobNormSq B + 1) := by field_simp [hne]
                linarith only [this, h2]
              rw [hAB0, neg_zero]; positivity
            · have hA_pos : 0 < frobNormSq A :=
                lt_of_le_of_ne (frobNormSq_nonneg_pfr A) (Ne.symm hA)
              have hq : ∀ t : ℝ, 0 ≤ frobNormSq A * t ^ 2 + 2 * frobInner A B * t + frobNormSq B := fun t => by
                have hnn := frobNormSq_nonneg_pfr ((t : ℂ) • A + B)
                have hexp : frobNormSq ((t : ℂ) • A + B) =
                    frobNormSq A * t ^ 2 + 2 * frobInner A B * t + frobNormSq B := by
                  unfold frobNormSq frobInner
                  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
                    Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
                    Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
                    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                    zero_mul, sub_zero]
                  have hsym : (Bᴴ * A).trace.re = (Aᴴ * B).trace.re := by
                    have hct : (Aᴴ * B)ᴴ = Bᴴ * A := by simp [Matrix.conjTranspose_mul]
                    rw [← hct, Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_re]
                  rw [hsym]; ring
                linarith only [hnn, hexp]
              have hdisc := mul_le_mul_of_nonneg_left (hq (-(frobInner A B) / frobNormSq A)) hA_pos.le
              have hrew : frobNormSq A * (frobNormSq A * (-(frobInner A B) / frobNormSq A) ^ 2 +
                  2 * frobInner A B * (-(frobInner A B) / frobNormSq A) + frobNormSq B) =
                  frobNormSq A * frobNormSq B - (frobInner A B) ^ 2 := by
                field_simp [hA_pos.ne']; ring
              have hsq_le : (-frobInner A B) ^ 2 ≤ (Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (frobNormSq_nonneg_pfr A), Real.sq_sqrt (frobNormSq_nonneg_pfr B)]
                nlinarith only [hdisc, hrew]
              have hnn : 0 ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by positivity
              nlinarith only [hsq_le, hnn]
          have hsqA : Real.sqrt (frobNormSq A) ^ 2 = frobNormSq A :=
            Real.sq_sqrt (frobNormSq_nonneg_pfr A)
          have hsqB : Real.sqrt (frobNormSq B) ^ 2 = frobNormSq B :=
            Real.sq_sqrt (frobNormSq_nonneg_pfr B)
          nlinarith only [h1, hcs, hsqA, hsqB]
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      unfold PCMGroupRep.chordDist
      have hsub : M.ρ (V (bondEnd1 e)) - M.ρ (V (bondEnd2 e)) =
          (M.ρ (V (bondEnd1 e)) - M.ρ 1) - (M.ρ (V (bondEnd2 e)) - M.ρ 1) := by abel
      rw [hsub]
      exact hnorm_tri _ _
    have h1 : M.chordDist (V (bondEnd1 e)) 1 ≤ torusMaxDistId M V :=
      Finset.le_sup' (fun x : TorusSite m => M.chordDist (V x) 1) (Finset.mem_univ (bondEnd1 e))
    have h2 : M.chordDist (V (bondEnd2 e)) 1 ≤ torusMaxDistId M V :=
      Finset.le_sup' (fun x : TorusSite m => M.chordDist (V x) 1) (Finset.mem_univ (bondEnd2 e))
    unfold torusEdgeChord
    change M.chordDist (V (bondEnd1 e)) (V (bondEnd2 e)) ≤ terminalCutoff P H
    linarith only [htri, h1, h2, hV, h2r_le_t]

end PCMMassGap
