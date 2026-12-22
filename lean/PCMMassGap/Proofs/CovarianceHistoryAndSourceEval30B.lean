-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.TorusPeriodizedOperators30B
public import PCMMassGap.Proofs.KineticCompensationAndBulkDrift30B
public import PCMMassGap.Proofs.DihedralPacketAndSchurCov30B
public import PCMMassGap.Proofs.FullCoeffSpace30B
public import PCMMassGap.Proofs.SubstRawTraceAndBulkOrder2_30B
public import PCMMassGap.Proofs.WickContractionWinding30B
public import PCMMassGap.Proofs.Order2BulkSourceAndCommonL30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resolvent Covariance History Difference, Unified Single-`L` Coefficient Identities
& Single-Contraction Quartic Source History Bounds

Formalizes three supporting results for the order-2 bulk-source recursion (`v1.tex §§3–4`):

1. **Exact Resolvent Covariance History Difference (`fam_C_history_resolvent_eq`,
   `fam_C_history_weighted_row_le`, `fam_C_history_entry_le`):**
   - For every `L ≥ 6`, `fam`, and `h, j : ℕ`:
     `fam.C_ker j x y - fam.C_ker h x y = ∑' u, fam.C_ker j x u * ∑' z, (fam.K h u z - fam.K j u z) * fam.C_ker h z y`.
   - For all `h ≤ j` and `0 < λ ≤ min fam.m_op (fam.m_C / 2)`:
     `∑' y, |fam.C_ker j x y - fam.C_ker h x y| * exp(λ * latDist x y) ≤ (covEnvConst fam)² * fam.C_hist * L^{-h}`,
     and pointwise `|fam.C_ker j x y - fam.C_ker h x y| ≤ (covEnvConst fam)² * fam.C_hist * L^{-h} * exp(-λ * latDist x y)`.
2. **Unified Single-`L` Selector with Explicit Coefficient Identities (`exists_single_dyadic_L_full_with_coeff_eq_30B`):**
   - Selects one dyadic `L = 2^q ≥ 16` and one `fam` satisfying coercivity, strict `1/2`
     contractions, exact equality of `fullHigherSubstOp` and `fullQuadSubstOp` to their series
     coefficients `fullHigherSubstCoeff` and `fullQuadSubstCoeff` (excluding the fallback branch),
     vanishing raw affine trace, canonical compensation, and `smoothL5PhysicalKernelForL`.
3. **Single-Contraction Quartic Source Packets & `L^{-h}` History Bounds
   (`singleContrQuadPacket`, `singleContrQuadPacket_norm_le`, `singleContrQuadPacket_hist_diff_le`):**
   - Constructs the `FullQuadCoeffSpace (fam.m_op / 2)` packet
     `(z₁, z₂) ↦ fam.C_ker h x₁ x₂ * fam.P h y₁ (O + z₁) * fam.P h y₂ (O + z₂)` and proves an
     explicit uniform norm bound and an `L^{-h}` history-difference bound for all `h ≤ hbar`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Filter

/-! ### 1. Exact Resolvent Covariance History Difference `C_j - C_h = C_j (K_h - K_j) C_h` -/

private lemma latDist_tri_ch (a b c : LatticeSite) :
    latDist a c ≤ latDist a b + latDist b c := by
  unfold latDist
  have h1 : |a.1 - c.1| ≤ |a.1 - b.1| + |b.1 - c.1| := abs_sub_le a.1 b.1 c.1
  have h2 : |a.2 - c.2| ≤ |a.2 - b.2| + |b.2 - c.2| := abs_sub_le a.2 b.2 c.2
  exact_mod_cast (by omega : _ ≤ _)

private lemma latDist_nn_ch (a b : LatticeSite) : 0 ≤ latDist a b := by
  unfold latDist; positivity

private lemma fam_K_abs_summ_ch {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (x : LatticeSite) :
    Summable (fun y : LatticeSite => |fam.K h x y|) ∧
    ∑' y : LatticeSite, |fam.K h x y| ≤ famKExpConst fam := by
  obtain ⟨hs, hle⟩ := fam_K_exp_tsum fam h x
  have habs : Summable (fun y : LatticeSite => |fam.K h x y|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) hs
    exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg fam.hm_op.le (latDist_nn_ch x y)))
  refine ⟨habs, (habs.tsum_le_tsum (fun y => ?_) hs).trans hle⟩
  exact le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg fam.hm_op.le (latDist_nn_ch x y)))

private lemma fam_C_abs_summ_ch {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (x : LatticeSite) :
    Summable (fun y : LatticeSite => |fam.C_ker h x y|) ∧
    ∑' y : LatticeSite, |fam.C_ker h x y| ≤ covEnvConst fam := by
  have hU := (fam_C_uniform_H_bounds fam h 1 (half_pos fam.hm_C) le_rfl).2.2 x
  have habs : Summable (fun y : LatticeSite => |fam.C_ker h x y|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) hU.1
    exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg (half_pos fam.hm_C).le (latDist_nn_ch x y)))
  refine ⟨habs, (habs.tsum_le_tsum (fun y => ?_) hU.1).trans hU.2⟩
  exact le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg (half_pos fam.hm_C).le (latDist_nn_ch x y)))

private lemma abs_tsum_le_of_abs_summable_ch {ι : Type*} {f : ι → ℝ}
    (hf : Summable (fun i => |f i|)) :
    |∑' i, f i| ≤ ∑' i, |f i| := by
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using hf)

private lemma summable_tsum_fst_of_abs_ch {α β : Type*} {f : α × β → ℝ}
    (hf : Summable (fun p => |f p|)) :
    Summable (fun a => ∑' b, f (a, b)) := by
  have hmp := (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp hf
  refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun a => ?_) hmp.2)
  exact abs_tsum_le_of_abs_summable_ch (hmp.1 a)

private lemma tsum_comm_of_abs_ch {α β : Type*} {f : α × β → ℝ}
    (hf : Summable (fun p => |f p|)) :
    (∑' a, ∑' b, f (a, b)) = ∑' b, ∑' a, f (a, b) := by
  have hmp := (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp hf
  have hmp' := (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp hf.prod_symm
  exact (Summable.tsum_comm' (f := fun a b => f (a, b))
    (Summable.of_abs hf)
    (fun a => Summable.of_abs (hmp.1 a))
    (fun b => Summable.of_abs (hmp'.1 b))).symm

private lemma blockAvgKernel_eq_zero_of_not_mem_ch (prof : SmoothL5Profile1D) (L : ℕ)
    (w x : LatticeSite) (hx : x ∉ fineBlockFinset L w) :
    blockAvgKernel prof L w x = 0 := by
  unfold blockAvgKernel
  split_ifs with h
  · exfalso; apply hx
    simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩
  · rfl

private lemma blockAvgKernel_eq_zero_of_ne_coarse_ch (prof : SmoothL5Profile1D) {L : ℕ} (hL : 0 < L)
    (w x : LatticeSite) (hw : w ≠ coarseOfFine L x) :
    blockAvgKernel prof L w x = 0 := by
  unfold blockAvgKernel
  split_ifs with h
  · exfalso; apply hw
    unfold coarseOfFine
    have hLpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
    have h1 : x.1 / (L : ℤ) = w.1 := by
      have hdiv : (x.1 - (L : ℤ) * w.1) / (L : ℤ) = 0 :=
        Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
      have heq : x.1 = (x.1 - (L : ℤ) * w.1) + (L : ℤ) * w.1 := by ring
      rw [heq, Int.add_mul_ediv_left _ _ hLpos.ne', hdiv, zero_add]
    have h2 : x.2 / (L : ℤ) = w.2 := by
      have hdiv : (x.2 - (L : ℤ) * w.2) / (L : ℤ) = 0 :=
        Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
      have heq : x.2 = (x.2 - (L : ℤ) * w.2) + (L : ℤ) * w.2 := by ring
      rw [heq, Int.add_mul_ediv_left _ _ hLpos.ne', hdiv, zero_add]
    exact Prod.ext h1.symm h2.symm
  · rfl

private lemma tsum_blockAvgKernel_coarse_mul_ch (prof : SmoothL5Profile1D) {L : ℕ} (hL : 0 < L)
    (u : LatticeSite) (g : LatticeSite → ℝ) :
    (∑' w : LatticeSite, blockAvgKernel prof L w u * g w) =
      blockAvgKernel prof L (coarseOfFine L u) u * g (coarseOfFine L u) := by
  rw [tsum_eq_single (coarseOfFine L u)]
  intro w hw
  rw [blockAvgKernel_eq_zero_of_ne_coarse_ch prof hL w u hw, zero_mul]

private lemma blockAvgKernel_sum_fine_eq_one_ch {L : ℕ} (hL : 6 ≤ L) (w : LatticeSite) :
    ∑ x ∈ fineBlockFinset L w, blockAvgKernel smoothL5Profile1D L w x = 1 := by
  let e : Fin L × Fin L ≃ { x : LatticeSite // x ∈ fineBlockFinset L w } :=
    { toFun := fun p => ⟨((L : ℤ) * w.1 + (p.1.val : ℤ), (L : ℤ) * w.2 + (p.2.val : ℤ)), by
        simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico]
        exact ⟨⟨by omega, by have := p.1.isLt; omega⟩, ⟨by omega, by have := p.2.isLt; omega⟩⟩⟩
      invFun := fun x =>
        (⟨Int.toNat (x.1.1 - (L : ℤ) * w.1), by
            have hx := x.2; simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at hx; omega⟩,
         ⟨Int.toNat (x.1.2 - (L : ℤ) * w.2), by
            have hx := x.2; simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at hx; omega⟩)
      left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by
        apply Prod.ext <;> apply Fin.ext <;> simp only [add_sub_cancel_left, Int.toNat_natCast]
      right_inv := fun ⟨⟨x1, x2⟩, hx⟩ => by
        simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at hx
        apply Subtype.ext; apply Prod.ext <;> dsimp only [] <;> omega }
  rw [← Finset.sum_attach (fineBlockFinset L w) (fun x => blockAvgKernel smoothL5Profile1D L w x)]
  change (∑ x : { x : LatticeSite // x ∈ fineBlockFinset L w },
    blockAvgKernel smoothL5Profile1D L w x.1) = 1
  rw [← Fintype.sum_equiv e (fun p => smoothL5BumpWeight L p)
    (fun x => blockAvgKernel smoothL5Profile1D L w x.1)]
  · exact smoothL5BumpWeight_sum L hL
  · intro p
    have hcond : (L : ℤ) * w.1 ≤ (L : ℤ) * w.1 + (p.1.val : ℤ) ∧
        (L : ℤ) * w.1 + (p.1.val : ℤ) < (L : ℤ) * w.1 + (L : ℤ) ∧
        (L : ℤ) * w.2 ≤ (L : ℤ) * w.2 + (p.2.val : ℤ) ∧
        (L : ℤ) * w.2 + (p.2.val : ℤ) < (L : ℤ) * w.2 + (L : ℤ) :=
      ⟨by omega, by have := p.1.isLt; omega, by omega, by have := p.2.isLt; omega⟩
    change smoothL5BumpWeight L p =
      if (L : ℤ) * w.1 ≤ (L : ℤ) * w.1 + (p.1.val : ℤ) ∧
         (L : ℤ) * w.1 + (p.1.val : ℤ) < (L : ℤ) * w.1 + (L : ℤ) ∧
         (L : ℤ) * w.2 ≤ (L : ℤ) * w.2 + (p.2.val : ℤ) ∧
         (L : ℤ) * w.2 + (p.2.val : ℤ) < (L : ℤ) * w.2 + (L : ℤ) then
        blockAvgWeight smoothL5Profile1D L
          (Int.toNat (((L : ℤ) * w.1 + (p.1.val : ℤ)) - (L : ℤ) * w.1))
          (Int.toNat (((L : ℤ) * w.2 + (p.2.val : ℤ)) - (L : ℤ) * w.2))
      else 0
    rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
      add_sub_cancel_left, add_sub_cancel_left, Int.toNat_natCast, Int.toNat_natCast]
    exact (blockAvgWeight_smoothL5Profile1D_eq hL p).symm

private lemma fam_C_left_cancel_ch {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (j : ℕ)
    (f : LatticeSite → ℝ) (B_f : ℝ) (hf : ∀ z, |f z| ≤ B_f)
    (x : LatticeSite) :
    ∑' u : LatticeSite, fam.C_ker j x u *
      ((∑' z : LatticeSite, fam.K j u z * f z) +
       (∑' z : LatticeSite,
         (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w u *
           blockAvgKernel smoothL5Profile1D L w z) * f z)) = f x := by
  have hB_nn : 0 ≤ B_f := le_trans (abs_nonneg _) (hf x)
  have hLpos : 0 < L := by omega
  let QQ : LatticeSite → LatticeSite → ℝ := fun u z =>
    ∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w u * blockAvgKernel smoothL5Profile1D L w z
  have hQQ_eq : ∀ u z, QQ u z =
      blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) u *
        blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) z := fun u z =>
    tsum_blockAvgKernel_coarse_mul_ch smoothL5Profile1D hLpos u _
  have hQQ_sum_le : ∀ u, Summable (fun z => |QQ u z|) ∧ ∑' z, |QQ u z| ≤ 1 := by
    intro u
    have hzero : ∀ z, z ∉ fineBlockFinset L (coarseOfFine L u) → |QQ u z| = 0 := fun z hz => by
      rw [hQQ_eq, blockAvgKernel_eq_zero_of_not_mem_ch _ L _ z hz, mul_zero, abs_zero]
    refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
    rw [tsum_eq_sum hzero]
    have hnn : ∀ z, 0 ≤ blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) z := fun z => by
      unfold blockAvgKernel; split_ifs with hc
      · rw [blockAvgWeight_smoothL5Profile1D_eq hL
            (⟨Int.toNat (z.1 - (L : ℤ) * (coarseOfFine L u).1), by omega⟩,
             ⟨Int.toNat (z.2 - (L : ℤ) * (coarseOfFine L u).2), by omega⟩)]
        exact smoothL5BumpWeight_nonneg L hL _
      · exact le_rfl
    have hu_le1 : blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) u ≤ 1 := by
      by_cases hu : u ∈ fineBlockFinset L (coarseOfFine L u)
      · calc blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) u
            ≤ ∑ z ∈ fineBlockFinset L (coarseOfFine L u),
                blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) z :=
              Finset.single_le_sum (fun z _ => hnn z) hu
          _ = 1 := blockAvgKernel_sum_fine_eq_one_ch hL _
      · rw [blockAvgKernel_eq_zero_of_not_mem_ch _ L _ u hu]; norm_num
    calc ∑ z ∈ fineBlockFinset L (coarseOfFine L u), |QQ u z|
        = ∑ z ∈ fineBlockFinset L (coarseOfFine L u),
            blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) u *
              blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) z :=
          Finset.sum_congr rfl fun z _ => by rw [hQQ_eq, abs_of_nonneg (mul_nonneg (hnn u) (hnn z))]
      _ = blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) u *
            ∑ z ∈ fineBlockFinset L (coarseOfFine L u),
              blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) z := (Finset.mul_sum _ _ _).symm
      _ = blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) u := by
          rw [blockAvgKernel_sum_fine_eq_one_ch hL, mul_one]
      _ ≤ 1 := hu_le1
  have hS1_abs : Summable (fun p : LatticeSite × LatticeSite =>
      |fam.C_ker j x p.1 * (fam.K j p.1 p.2 * f p.2)|) := by
    have hrow : ∀ u : LatticeSite,
        Summable (fun z : LatticeSite => |fam.C_ker j x u * (fam.K j u z * f z)|) ∧
        ∑' z : LatticeSite, |fam.C_ker j x u * (fam.K j u z * f z)| ≤
          |fam.C_ker j x u| * (famKExpConst fam * B_f) := by
      intro u
      have hdom : ∀ z, |fam.C_ker j x u * (fam.K j u z * f z)| ≤
          (|fam.C_ker j x u| * B_f) * |fam.K j u z| := fun z => by
        rw [abs_mul, abs_mul]
        calc |fam.C_ker j x u| * (|fam.K j u z| * |f z|)
            ≤ |fam.C_ker j x u| * (|fam.K j u z| * B_f) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf z) (abs_nonneg _)) (abs_nonneg _)
          _ = (|fam.C_ker j x u| * B_f) * |fam.K j u z| := by ring
      have hs := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hdom
        ((fam_K_abs_summ_ch fam j u).1.mul_left _)
      refine ⟨hs, ?_⟩
      calc ∑' z, |fam.C_ker j x u * (fam.K j u z * f z)|
          ≤ ∑' z, (|fam.C_ker j x u| * B_f) * |fam.K j u z| :=
            hs.tsum_le_tsum hdom ((fam_K_abs_summ_ch fam j u).1.mul_left _)
        _ = (|fam.C_ker j x u| * B_f) * ∑' z, |fam.K j u z| := tsum_mul_left
        _ ≤ (|fam.C_ker j x u| * B_f) * famKExpConst fam :=
            mul_le_mul_of_nonneg_left (fam_K_abs_summ_ch fam j u).2 (by positivity)
        _ = |fam.C_ker j x u| * (famKExpConst fam * B_f) := by ring
    exact (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun u => (hrow u).1,
       Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
        (fun u => (hrow u).2) ((fam_C_abs_summ_ch fam j x).1.mul_right _)⟩
  have hS2_abs : Summable (fun p : LatticeSite × LatticeSite =>
      |fam.C_ker j x p.1 * (QQ p.1 p.2 * f p.2)|) := by
    have hrow : ∀ u : LatticeSite,
        Summable (fun z : LatticeSite => |fam.C_ker j x u * (QQ u z * f z)|) ∧
        ∑' z : LatticeSite, |fam.C_ker j x u * (QQ u z * f z)| ≤ |fam.C_ker j x u| * B_f := by
      intro u
      have hdom : ∀ z, |fam.C_ker j x u * (QQ u z * f z)| ≤ (|fam.C_ker j x u| * B_f) * |QQ u z| := fun z => by
        rw [abs_mul, abs_mul]
        calc |fam.C_ker j x u| * (|QQ u z| * |f z|)
            ≤ |fam.C_ker j x u| * (|QQ u z| * B_f) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf z) (abs_nonneg _)) (abs_nonneg _)
          _ = (|fam.C_ker j x u| * B_f) * |QQ u z| := by ring
      have hs := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hdom ((hQQ_sum_le u).1.mul_left _)
      refine ⟨hs, ?_⟩
      calc ∑' z, |fam.C_ker j x u * (QQ u z * f z)|
          ≤ ∑' z, (|fam.C_ker j x u| * B_f) * |QQ u z| :=
            hs.tsum_le_tsum hdom ((hQQ_sum_le u).1.mul_left _)
        _ = (|fam.C_ker j x u| * B_f) * ∑' z, |QQ u z| := tsum_mul_left
        _ ≤ (|fam.C_ker j x u| * B_f) * 1 := mul_le_mul_of_nonneg_left (hQQ_sum_le u).2 (by positivity)
        _ = |fam.C_ker j x u| * B_f := mul_one _
    exact (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun u => (hrow u).1,
       Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
        (fun u => (hrow u).2) ((fam_C_abs_summ_ch fam j x).1.mul_right _)⟩
  have hsplit : (fun u : LatticeSite => fam.C_ker j x u *
      ((∑' z, fam.K j u z * f z) + (∑' z, QQ u z * f z))) =
      fun u => (∑' z, fam.C_ker j x u * (fam.K j u z * f z)) +
               (∑' z, fam.C_ker j x u * (QQ u z * f z)) := by
    ext u; rw [mul_add, tsum_mul_left, tsum_mul_left]
  change (∑' u, fam.C_ker j x u * ((∑' z, fam.K j u z * f z) + (∑' z, QQ u z * f z))) = f x
  rw [hsplit, Summable.tsum_add (summable_tsum_fst_of_abs_ch hS1_abs) (summable_tsum_fst_of_abs_ch hS2_abs)]
  rw [tsum_comm_of_abs_ch hS1_abs, tsum_comm_of_abs_ch hS2_abs]
  have hsum_z1 : Summable (fun z => ∑' u, fam.C_ker j x u * (fam.K j u z * f z)) :=
    summable_tsum_fst_of_abs_ch hS1_abs.prod_symm
  have hsum_z2 : Summable (fun z => ∑' u, fam.C_ker j x u * (QQ u z * f z)) :=
    summable_tsum_fst_of_abs_ch hS2_abs.prod_symm
  rw [← Summable.tsum_add hsum_z1 hsum_z2]
  have hinner : ∀ z : LatticeSite,
      (∑' u, fam.C_ker j x u * (fam.K j u z * f z)) +
      (∑' u, fam.C_ker j x u * (QQ u z * f z)) = (if z = x then (1 : ℝ) else 0) * f z := by
    intro z
    have h1 : (∑' u, fam.C_ker j x u * (fam.K j u z * f z)) =
        (∑' u, fam.K j z u * fam.C_ker j u x) * f z := by
      rw [← tsum_mul_right]
      exact tsum_congr fun u => by rw [fam.K_symm j z u, fam.C_symm j u x]; ring
    have h2 : (∑' u, fam.C_ker j x u * (QQ u z * f z)) =
        (∑' u, QQ z u * fam.C_ker j u x) * f z := by
      rw [← tsum_mul_right]
      exact tsum_congr fun u => by
        have hQQ_sym : QQ z u = QQ u z := tsum_congr fun w => mul_comm _ _
        rw [hQQ_sym, fam.C_symm j u x]; ring
    rw [h1, h2, ← add_mul, fam.KC_plus_QstarQC_eq_I j z x]
  simp_rw [hinner]
  rw [tsum_eq_single x (fun z hz => by simp [hz])]
  simp

/-- **Exact Resolvent History Identity for `fam.C_ker` (`C_j - C_h = C_j (K_h - K_j) C_h`):**
for EVERY `L ≥ 6`, `fam`, `h, j : ℕ`, and `x, y : LatticeSite`:
`fam.C_ker j x y - fam.C_ker h x y = ∑' u, fam.C_ker j x u * ∑' z, (fam.K h u z - fam.K j u z) * fam.C_ker h z y`! -/
public theorem fam_C_history_resolvent_eq {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h j : ℕ) (x y : LatticeSite) :
    fam.C_ker j x y - fam.C_ker h x y =
      ∑' u : LatticeSite, fam.C_ker j x u *
        ∑' z : LatticeSite, (fam.K h u z - fam.K j u z) * fam.C_ker h z y := by
  have hC_bd : ∀ z : LatticeSite, |fam.C_ker h z y| ≤ fam.C_cov := fun z => by
    have hdec : |fam.C_ker h z y| ≤ fam.C_cov * Real.exp (-fam.m_C * latDist z y) :=
      fam.C_decay h z y
    exact hdec.trans (mul_le_of_le_one_right fam.hC_cov
      (Real.exp_le_one_iff.mpr (by nlinarith [fam.hm_C, latDist_nn_ch z y])))
  have hcan := fam_C_left_cancel_ch hL fam j (fun z => fam.C_ker h z y) fam.C_cov hC_bd x
  have hpt : ∀ u : LatticeSite,
      (∑' z : LatticeSite, fam.K j u z * fam.C_ker h z y) +
      (∑' z : LatticeSite,
        (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w u *
          blockAvgKernel smoothL5Profile1D L w z) * fam.C_ker h z y) =
      (if u = y then (1 : ℝ) else 0) -
        ∑' z : LatticeSite, (fam.K h u z - fam.K j u z) * fam.C_ker h z y := by
    intro u
    have h1 := fam.KC_plus_QstarQC_eq_I h u y
    have hsKh : Summable (fun z : LatticeSite => fam.K h u z * fam.C_ker h z y) :=
      Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC_bd z) (abs_nonneg _))
        ((fam_K_abs_summ_ch fam h u).1.mul_right fam.C_cov))
    have hsKj : Summable (fun z : LatticeSite => fam.K j u z * fam.C_ker h z y) :=
      Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC_bd z) (abs_nonneg _))
        ((fam_K_abs_summ_ch fam j u).1.mul_right fam.C_cov))
    have hdiff : (∑' z : LatticeSite, (fam.K h u z - fam.K j u z) * fam.C_ker h z y) =
        (∑' z : LatticeSite, fam.K h u z * fam.C_ker h z y) -
        (∑' z : LatticeSite, fam.K j u z * fam.C_ker h z y) := by
      rw [← hsKh.tsum_sub hsKj]; exact tsum_congr fun z => sub_mul _ _ _
    linarith
  simp_rw [hpt] at hcan
  have hs_delta : Summable (fun u : LatticeSite => fam.C_ker j x u * (if u = y then (1 : ℝ) else 0)) :=
    summable_of_ne_finset_zero (s := {y}) fun u hu => by
      have hne : u ≠ y := by simpa using hu
      simp [hne]
  have hs_rem : Summable (fun u : LatticeSite => fam.C_ker j x u *
      ∑' z : LatticeSite, (fam.K h u z - fam.K j u z) * fam.C_ker h z y) := by
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => ?_)
      ((fam_C_abs_summ_ch fam j x).1.mul_right (2 * famKExpConst fam * fam.C_cov)))
    rw [abs_mul]
    have hs_z : Summable (fun z : LatticeSite => |(fam.K h u z - fam.K j u z) * fam.C_ker h z y|) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
        (((fam_K_abs_summ_ch fam h u).1.add (fam_K_abs_summ_ch fam j u).1).mul_right fam.C_cov)
      rw [abs_mul]
      exact mul_le_mul (abs_sub _ _) (hC_bd z) (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have hnorm : |∑' z : LatticeSite, (fam.K h u z - fam.K j u z) * fam.C_ker h z y| ≤
        ∑' z : LatticeSite, |(fam.K h u z - fam.K j u z) * fam.C_ker h z y| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (f := fun z => (fam.K h u z - fam.K j u z) * fam.C_ker h z y)
        (by simpa only [Real.norm_eq_abs] using hs_z)
    have hts_z : (∑' z : LatticeSite, |(fam.K h u z - fam.K j u z) * fam.C_ker h z y|) ≤
        2 * famKExpConst fam * fam.C_cov := by
      have h1 := hs_z.tsum_le_tsum (fun z => by
        rw [abs_mul]
        exact mul_le_mul (abs_sub _ _) (hC_bd z) (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
        (((fam_K_abs_summ_ch fam h u).1.add (fam_K_abs_summ_ch fam j u).1).mul_right fam.C_cov)
      rw [tsum_mul_right, (fam_K_abs_summ_ch fam h u).1.tsum_add (fam_K_abs_summ_ch fam j u).1] at h1
      have h2 : (∑' z, |fam.K h u z|) + (∑' z, |fam.K j u z|) ≤ 2 * famKExpConst fam := by
        linarith [(fam_K_abs_summ_ch fam h u).2, (fam_K_abs_summ_ch fam j u).2]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 fam.hC_cov)
    exact mul_le_mul_of_nonneg_left (hnorm.trans hts_z) (abs_nonneg _)
  have hsub_u : (∑' u : LatticeSite, fam.C_ker j x u *
      ((if u = y then (1 : ℝ) else 0) -
        ∑' z : LatticeSite, (fam.K h u z - fam.K j u z) * fam.C_ker h z y)) =
      (∑' u : LatticeSite, fam.C_ker j x u * (if u = y then (1 : ℝ) else 0)) -
      (∑' u : LatticeSite, fam.C_ker j x u *
        ∑' z : LatticeSite, (fam.K h u z - fam.K j u z) * fam.C_ker h z y) := by
    rw [← hs_delta.tsum_sub hs_rem]; exact tsum_congr fun u => mul_sub _ _ _
  rw [hsub_u, tsum_eq_single y (fun u hu => by simp [hu])] at hcan
  simp only [↓reduceIte, mul_one] at hcan
  linarith

/-- **Weighted Row-Sum History-Difference Bound for `fam.C_ker` (`≤ H² * fam.C_hist * L^{-h}`):**
for EVERY `L ≥ 6`, `fam`, `h ≤ j`, `0 < λ ≤ min fam.m_op (fam.m_C / 2)`, and `x : LatticeSite`:
`Summable (fun y => |fam.C_ker j x y - fam.C_ker h x y| * exp(λ * latDist x y))` AND
`∑' y, |fam.C_ker j x y - fam.C_ker h x y| * exp(λ * latDist x y) ≤ (covEnvConst fam)² * fam.C_hist * L^{-h}`! -/
public theorem fam_C_history_weighted_row_le {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h j : ℕ) (hh : h ≤ j)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_op : lam ≤ fam.m_op) (hlam_C : lam ≤ fam.m_C / 2)
    (x : LatticeSite) :
    Summable (fun y : LatticeSite => |fam.C_ker j x y - fam.C_ker h x y| * Real.exp (lam * latDist x y)) ∧
    (∑' y : LatticeSite, |fam.C_ker j x y - fam.C_ker h x y| * Real.exp (lam * latDist x y)) ≤
      (covEnvConst fam) ^ 2 * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := by
  let H : ℝ := covEnvConst fam
  have hH_nn : 0 ≤ H := covEnvConst_nonneg fam
  have hU_j := (fam_C_uniform_H_bounds fam j 1 hlam_pos hlam_C).2.2
  have hU_h := (fam_C_uniform_H_bounds fam h 1 hlam_pos hlam_C).2.2
  -- Weighted `K_h - K_j` row bound `≤ fam.C_hist * L^{-h}`
  have hKdiff_row : ∀ u : LatticeSite,
      Summable (fun z : LatticeSite => |fam.K h u z - fam.K j u z| * Real.exp (lam * latDist u z)) ∧
      (∑' z : LatticeSite, |fam.K h u z - fam.K j u z| * Real.exp (lam * latDist u z)) ≤
        fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := by
    intro u
    have hfin : ∀ S : Finset LatticeSite,
        ∑ z ∈ S, |fam.K h u z - fam.K j u z| * Real.exp (lam * latDist u z) ≤
          fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := fun S => by
      refine (Finset.sum_le_sum fun z _ => ?_).trans ((fam.history_diff_bounds h j hh).2 u S)
      rw [abs_sub_comm]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlam_op (latDist_nn_ch u z))) (abs_nonneg _)
    exact ⟨summable_of_sum_le (fun _ => by positivity) hfin,
      Real.tsum_le_of_sum_le (fun _ => by positivity) hfin⟩
  -- For every finite `S : Finset LatticeSite`, bound `∑ y ∈ S, |C_j x y - C_h x y| * exp(lam * latDist x y)`!
  have hfin_S : ∀ S : Finset LatticeSite,
      (∑ y ∈ S, |fam.C_ker j x y - fam.C_ker h x y| * Real.exp (lam * latDist x y)) ≤
        H ^ 2 * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := by
    intro S
    -- Bound each `y` term via triple nonnegative sum in `(u, z)`
    let wU : LatticeSite → ℝ := fun u => |fam.C_ker j x u| * Real.exp (lam * latDist x u)
    let wK : LatticeSite → LatticeSite → ℝ := fun u z =>
      |fam.K h u z - fam.K j u z| * Real.exp (lam * latDist u z)
    let wCh : LatticeSite → LatticeSite → ℝ := fun z y =>
      |fam.C_ker h z y| * Real.exp (lam * latDist z y)
    have hpt_y : ∀ y : LatticeSite,
        |fam.C_ker j x y - fam.C_ker h x y| * Real.exp (lam * latDist x y) ≤
        ∑' u : LatticeSite, wU u * ∑' z : LatticeSite, wK u z * wCh z y := by
      intro y
      rw [fam_C_history_resolvent_eq hL fam h j x y]
      have hterm_u : ∀ u : LatticeSite,
          |fam.C_ker j x u * ∑' z : LatticeSite, (fam.K h u z - fam.K j u z) * fam.C_ker h z y| *
            Real.exp (lam * latDist x y) ≤
          wU u * ∑' z : LatticeSite, wK u z * wCh z y := by
        intro u
        have hterm_z : ∀ z : LatticeSite,
            |(fam.K h u z - fam.K j u z) * fam.C_ker h z y| *
              Real.exp (lam * latDist x y) ≤
            Real.exp (lam * latDist x u) * (wK u z * wCh z y) := by
          intro z
          have htri : latDist x y ≤ latDist x u + (latDist u z + latDist z y) :=
            (latDist_tri_ch x u y).trans (add_le_add le_rfl (latDist_tri_ch u z y))
          have hexp : Real.exp (lam * latDist x y) ≤
              Real.exp (lam * latDist x u) * (Real.exp (lam * latDist u z) * Real.exp (lam * latDist z y)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by nlinarith [hlam_pos, htri])
          rw [abs_mul]
          calc |fam.K h u z - fam.K j u z| * |fam.C_ker h z y| * Real.exp (lam * latDist x y)
              ≤ |fam.K h u z - fam.K j u z| * |fam.C_ker h z y| *
                  (Real.exp (lam * latDist x u) * (Real.exp (lam * latDist u z) * Real.exp (lam * latDist z y))) :=
                mul_le_mul_of_nonneg_left hexp (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            _ = Real.exp (lam * latDist x u) * (wK u z * wCh z y) := by dsimp only [wK, wCh]; ring
        have hCh_le : ∀ z : LatticeSite, wCh z y ≤ H * Real.exp (lam * latDist x y) := by
          intro z
          have h1 : |fam.C_ker h z y| * Real.exp (lam * latDist z y) ≤ H := by
            have := (hU_h z).2
            have hle := ((hU_h z).1.sum_le_tsum ({y} : Finset LatticeSite) (fun _ _ => by positivity)).trans this
            simpa using hle
          exact h1.trans (le_mul_of_one_le_right hH_nn
            (Real.one_le_exp (mul_nonneg hlam_pos.le (latDist_nn_ch x y))))
        have hs_wKCh : Summable (fun z : LatticeSite => wK u z * wCh z y) := by
          refine Summable.of_nonneg_of_le (fun _ => by dsimp only [wK, wCh]; positivity) (fun z => ?_)
            ((hKdiff_row u).1.mul_right (H * Real.exp (lam * latDist x y)))
          exact mul_le_mul_of_nonneg_left (hCh_le z) (by dsimp only [wK]; positivity)
        have hs_z_abs : Summable (fun z : LatticeSite =>
            |(fam.K h u z - fam.K j u z) * fam.C_ker h z y|) := by
          have hs_e : Summable (fun z : LatticeSite =>
              |(fam.K h u z - fam.K j u z) * fam.C_ker h z y| * Real.exp (lam * latDist x y)) :=
            Summable.of_nonneg_of_le (fun _ => by positivity) hterm_z
              (hs_wKCh.mul_left (Real.exp (lam * latDist x u)))
          have heq : (fun z : LatticeSite => |(fam.K h u z - fam.K j u z) * fam.C_ker h z y|) =
              fun z => (|(fam.K h u z - fam.K j u z) * fam.C_ker h z y| * Real.exp (lam * latDist x y)) *
                (Real.exp (lam * latDist x y))⁻¹ := by
            ext z; field_simp [(Real.exp_pos _).ne']
          rw [heq]; exact hs_e.mul_right _
        have hnorm_z : |∑' z : LatticeSite, (fam.K h u z - fam.K j u z) * fam.C_ker h z y| ≤
            ∑' z : LatticeSite, |(fam.K h u z - fam.K j u z) * fam.C_ker h z y| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
            (f := fun z => (fam.K h u z - fam.K j u z) * fam.C_ker h z y)
            (by simpa only [Real.norm_eq_abs] using hs_z_abs)
        have hmul_z : (∑' z : LatticeSite, |(fam.K h u z - fam.K j u z) * fam.C_ker h z y|) *
              Real.exp (lam * latDist x y) ≤
            Real.exp (lam * latDist x u) * ∑' z : LatticeSite, wK u z * wCh z y := by
          rw [← tsum_mul_right, ← tsum_mul_left]
          exact (hs_z_abs.mul_right _).tsum_le_tsum hterm_z (hs_wKCh.mul_left _)
        rw [abs_mul, mul_assoc]
        calc |fam.C_ker j x u| * (|∑' z, (fam.K h u z - fam.K j u z) * fam.C_ker h z y| * Real.exp (lam * latDist x y))
            ≤ |fam.C_ker j x u| * ((∑' z, |(fam.K h u z - fam.K j u z) * fam.C_ker h z y|) * Real.exp (lam * latDist x y)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm_z (Real.exp_pos _).le) (abs_nonneg _)
          _ ≤ |fam.C_ker j x u| * (Real.exp (lam * latDist x u) * ∑' z, wK u z * wCh z y) :=
              mul_le_mul_of_nonneg_left hmul_z (abs_nonneg _)
          _ = wU u * ∑' z, wK u z * wCh z y := by dsimp only [wU]; ring
      have hbound_u : ∀ u : LatticeSite,
          wU u * ∑' z : LatticeSite, wK u z * wCh z y ≤
          wU u * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * H) := by
        intro u
        have hCh_le1 : ∀ z : LatticeSite, wCh z y ≤ H := fun z => by
          have hle := ((hU_h z).1.sum_le_tsum ({y} : Finset LatticeSite) (fun _ _ => by positivity)).trans (hU_h z).2
          simpa [wCh] using hle
        have hs_wKCh : Summable (fun z : LatticeSite => wK u z * wCh z y) :=
          Summable.of_nonneg_of_le (fun _ => by dsimp only [wK, wCh]; positivity)
            (fun z => mul_le_mul_of_nonneg_left (hCh_le1 z) (by dsimp only [wK]; positivity))
            ((hKdiff_row u).1.mul_right H)
        have hts_z := hs_wKCh.tsum_le_tsum
          (fun z => mul_le_mul_of_nonneg_left (hCh_le1 z) (by dsimp only [wK]; positivity))
          ((hKdiff_row u).1.mul_right H)
        rw [tsum_mul_right] at hts_z
        exact mul_le_mul_of_nonneg_left
          (hts_z.trans (mul_le_mul_of_nonneg_right (hKdiff_row u).2 hH_nn)) (by dsimp only [wU]; positivity)
      have hs_rhs_u : Summable (fun u : LatticeSite => wU u * ∑' z : LatticeSite, wK u z * wCh z y) :=
        Summable.of_nonneg_of_le
          (fun u => mul_nonneg (by dsimp only [wU]; positivity)
            (tsum_nonneg fun z => by dsimp only [wK, wCh]; positivity))
          hbound_u ((hU_j x).1.mul_right _)
      have hs_u_abs : Summable (fun u : LatticeSite =>
          |fam.C_ker j x u * ∑' z : LatticeSite, (fam.K h u z - fam.K j u z) * fam.C_ker h z y|) := by
        have hs_e : Summable (fun u : LatticeSite =>
            |fam.C_ker j x u * ∑' z : LatticeSite, (fam.K h u z - fam.K j u z) * fam.C_ker h z y| *
              Real.exp (lam * latDist x y)) :=
          Summable.of_nonneg_of_le (fun _ => by positivity) hterm_u hs_rhs_u
        have heq : (fun u : LatticeSite =>
              |fam.C_ker j x u * ∑' z : LatticeSite, (fam.K h u z - fam.K j u z) * fam.C_ker h z y|) =
            fun u => (|fam.C_ker j x u * ∑' z : LatticeSite, (fam.K h u z - fam.K j u z) * fam.C_ker h z y| *
              Real.exp (lam * latDist x y)) * (Real.exp (lam * latDist x y))⁻¹ := by
          ext u; field_simp [(Real.exp_pos _).ne']
        rw [heq]; exact hs_e.mul_right _
      have hnorm_u : |∑' u : LatticeSite, fam.C_ker j x u *
            ∑' z : LatticeSite, (fam.K h u z - fam.K j u z) * fam.C_ker h z y| ≤
          ∑' u : LatticeSite, |fam.C_ker j x u *
            ∑' z : LatticeSite, (fam.K h u z - fam.K j u z) * fam.C_ker h z y| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
          (f := fun u => fam.C_ker j x u * ∑' z : LatticeSite, (fam.K h u z - fam.K j u z) * fam.C_ker h z y)
          (by simpa only [Real.norm_eq_abs] using hs_u_abs)
      calc _ ≤ (∑' u, |fam.C_ker j x u * ∑' z, (fam.K h u z - fam.K j u z) * fam.C_ker h z y|) *
              Real.exp (lam * latDist x y) := mul_le_mul_of_nonneg_right hnorm_u (Real.exp_pos _).le
        _ = ∑' u, |fam.C_ker j x u * ∑' z, (fam.K h u z - fam.K j u z) * fam.C_ker h z y| *
              Real.exp (lam * latDist x y) := tsum_mul_right.symm
        _ ≤ ∑' u, wU u * ∑' z, wK u z * wCh z y := (hs_u_abs.mul_right _).tsum_le_tsum hterm_u hs_rhs_u
    -- Now sum `hpt_y` over finite `y ∈ S` and swap finite `∑ y ∈ S` inside `∑' u` and `∑' z`!
    have hs_u_each : ∀ y ∈ S, Summable (fun u : LatticeSite => wU u * ∑' z : LatticeSite, wK u z * wCh z y) := by
      intro y _
      have hCh_le1 : ∀ z : LatticeSite, wCh z y ≤ H := fun z => by
        have hle := ((hU_h z).1.sum_le_tsum ({y} : Finset LatticeSite) (fun _ _ => by positivity)).trans (hU_h z).2
        simpa [wCh] using hle
      refine Summable.of_nonneg_of_le
        (fun u => mul_nonneg (by dsimp only [wU]; positivity)
          (tsum_nonneg fun z => by dsimp only [wK, wCh]; positivity))
        (fun u => ?_) ((hU_j x).1.mul_right (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * H))
      have hs_z : Summable (fun z : LatticeSite => wK u z * wCh z y) :=
        Summable.of_nonneg_of_le (fun _ => by dsimp only [wK, wCh]; positivity)
          (fun z => mul_le_mul_of_nonneg_left (hCh_le1 z) (by dsimp only [wK]; positivity))
          ((hKdiff_row u).1.mul_right H)
      have hts_z := hs_z.tsum_le_tsum
        (fun z => mul_le_mul_of_nonneg_left (hCh_le1 z) (by dsimp only [wK]; positivity))
        ((hKdiff_row u).1.mul_right H)
      rw [tsum_mul_right] at hts_z
      exact mul_le_mul_of_nonneg_left
        (hts_z.trans (mul_le_mul_of_nonneg_right (hKdiff_row u).2 hH_nn)) (by dsimp only [wU]; positivity)
    have hsum_y_le : ∀ u : LatticeSite,
        (∑ y ∈ S, wU u * ∑' z : LatticeSite, wK u z * wCh z y) ≤
        wU u * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * H) := by
      intro u
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [wU]; positivity)
      have hs_z_each : ∀ y ∈ S, Summable (fun z : LatticeSite => wK u z * wCh z y) := fun y _ => by
        have hCh_le1 : ∀ z : LatticeSite, wCh z y ≤ H := fun z => by
          have hle := ((hU_h z).1.sum_le_tsum ({y} : Finset LatticeSite) (fun _ _ => by positivity)).trans (hU_h z).2
          simpa [wCh] using hle
        exact Summable.of_nonneg_of_le (fun _ => by dsimp only [wK, wCh]; positivity)
          (fun z => mul_le_mul_of_nonneg_left (hCh_le1 z) (by dsimp only [wK]; positivity))
          ((hKdiff_row u).1.mul_right H)
      rw [← Summable.tsum_finsetSum hs_z_each]
      have hinner_z : ∀ z : LatticeSite, (∑ y ∈ S, wK u z * wCh z y) ≤ wK u z * H := by
        intro z
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [wK]; positivity)
        exact ((hU_h z).1.sum_le_tsum S (fun _ _ => by positivity)).trans (hU_h z).2
      have hs_sumz : Summable (fun z : LatticeSite => ∑ y ∈ S, wK u z * wCh z y) :=
        summable_sum hs_z_each
      have hts := hs_sumz.tsum_le_tsum hinner_z ((hKdiff_row u).1.mul_right H)
      rw [tsum_mul_right] at hts
      exact hts.trans (mul_le_mul_of_nonneg_right (hKdiff_row u).2 hH_nn)
    calc (∑ y ∈ S, |fam.C_ker j x y - fam.C_ker h x y| * Real.exp (lam * latDist x y))
        ≤ ∑ y ∈ S, ∑' u : LatticeSite, wU u * ∑' z : LatticeSite, wK u z * wCh z y :=
          Finset.sum_le_sum fun y _ => hpt_y y
      _ = ∑' u : LatticeSite, ∑ y ∈ S, wU u * ∑' z : LatticeSite, wK u z * wCh z y :=
          (Summable.tsum_finsetSum hs_u_each).symm
      _ ≤ ∑' u : LatticeSite, wU u * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * H) :=
          (summable_sum hs_u_each).tsum_le_tsum hsum_y_le ((hU_j x).1.mul_right _)
      _ = (∑' u : LatticeSite, wU u) * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * H) := tsum_mul_right
      _ ≤ H * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * H) := by
          have hChist_nn : 0 ≤ fam.C_hist := fam.hC_hist
          exact mul_le_mul_of_nonneg_right (hU_j x).2 (by positivity)
      _ = H ^ 2 * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := by ring
  exact ⟨summable_of_sum_le (fun _ => by positivity) hfin_S,
    Real.tsum_le_of_sum_le (fun _ => by positivity) hfin_S⟩

/-- Pointwise exponentially decaying covariance history difference:
`|fam.C_ker j x y - fam.C_ker h x y| ≤ (covEnvConst fam)² * fam.C_hist * L^{-h} * exp(-λ * latDist x y)`. -/
public theorem fam_C_history_entry_le {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h j : ℕ) (hh : h ≤ j)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_op : lam ≤ fam.m_op) (hlam_C : lam ≤ fam.m_C / 2)
    (x y : LatticeSite) :
    |fam.C_ker j x y - fam.C_ker h x y| ≤
      (covEnvConst fam) ^ 2 * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * Real.exp (-lam * latDist x y) := by
  obtain ⟨hs, hle⟩ := fam_C_history_weighted_row_le hL fam h j hh hlam_pos hlam_op hlam_C x
  have hsingle : |fam.C_ker j x y - fam.C_ker h x y| * Real.exp (lam * latDist x y) ≤
      (covEnvConst fam) ^ 2 * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := by
    have h1 := (hs.sum_le_tsum ({y} : Finset LatticeSite) (fun _ _ => by positivity)).trans hle
    simpa using h1
  have hmul := mul_le_mul_of_nonneg_right hsingle (Real.exp_pos (-lam * latDist x y)).le
  have hcan : Real.exp (lam * latDist x y) * Real.exp (-lam * latDist x y) = 1 := by
    rw [← Real.exp_add]; simp
  calc |fam.C_ker j x y - fam.C_ker h x y|
      = |fam.C_ker j x y - fam.C_ker h x y| * (Real.exp (lam * latDist x y) * Real.exp (-lam * latDist x y)) := by
        rw [hcan, mul_one]
    _ = (|fam.C_ker j x y - fam.C_ker h x y| * Real.exp (lam * latDist x y)) * Real.exp (-lam * latDist x y) := by
        ring
    _ ≤ _ := hmul

/-! ### 2. Unified Single-`L` Selector WITH Explicit Full-Space Coefficient Identities -/

/-- **Unified Single-`L` Selector Carrying Explicit Full-Space Series Coefficient Identities:**
selects ONE dyadic `L = 2^q ≥ 16` and ONE `fam : ScalarBlockOperatorFamily smoothL5Profile1D L`
simultaneously satisfying ALL properties of `exists_single_dyadic_L_full_30B` PLUS explicit
equality of `fullHigherSubstOp` and `fullQuadSubstOp` to their series coefficients
`fullHigherSubstCoeff` and `fullQuadSubstCoeff` (ruling out any zero fallback branch at the
selected `L`!), plus difference linearity, strict `1/2` contractions, zero raw affine trace,
canonical compensation, and `smoothL5PhysicalKernelForL`! -/
public theorem exists_single_dyadic_L_full_with_coeff_eq_30B
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (S4 : SharpO4ClusterBlockInputs)
    {η C_sub C_mask c_seed d0 R_star δ_obs : ℝ}
    (hη : 0 < η) (hCsub : 0 ≤ C_sub) (hCmask : 0 ≤ C_mask) (hcs : 0 < c_seed)
    (hd0 : 0 ≤ d0) (hd0_lt : d0 < 1 / 2) (hR : 0 < R_star)
    (hδ_pos : 0 < δ_obs) (hδ_le : δ_obs ≤ generalTubeMaxRadius M hM)
    (D k_der : ℕ) :
    let P : ℝ := max 2 ((2 * D + 1 : ℕ) : ℝ)
    ∃ (q : ℕ) (hq4 : 4 ≤ q) (C_B : ℝ) (fam : ScalarBlockOperatorFamily smoothL5Profile1D (2 ^ q)),
      0 < C_B ∧
      let L : ℕ := 2 ^ q
      haveI : NeZero L := ⟨pow_ne_zero q (by norm_num)⟩
      fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350 ∧
      C_B / (L : ℝ) ≤ η ∧
      (L : ℝ)⁻¹ ≤ η ∧
      C_sub / (L : ℝ) ≤ 1 / 4 ∧
      C_mask / (L : ℝ) ≤ c_seed / 4 ∧
      -- Full infinite-support HIGHER (`3 ≤ n ≤ 6`) coefficient equality, linearity & strict `1/2` contraction
      (∀ (h n : ℕ), 3 ≤ n → n ≤ 6 →
        ∀ (O : LatticeSite) (c₁ c₂ : LatticeSite → FullPathCoeffSpace n (fam.m_op / 2)) (A_norm : ℝ),
          0 ≤ A_norm →
          (∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ o - c₂ o) ≤ A_norm) →
          (∀ u, (fullHigherSubstOp L n (fam.P h) O c₁).coeff u = fullHigherSubstCoeff L n (fam.P h) O c₁ u) ∧
          (∀ u, (fullHigherSubstOp L n (fam.P h) O c₂).coeff u = fullHigherSubstCoeff L n (fam.P h) O c₂ u) ∧
          fullHigherSubstOp L n (fam.P h) O (fun o => c₁ o - c₂ o) =
            fullHigherSubstOp L n (fam.P h) O c₁ - fullHigherSubstOp L n (fam.P h) O c₂ ∧
          weightedL1Norm (fullHigherSubstOp L n (fam.P h) O c₁ -
            fullHigherSubstOp L n (fam.P h) O c₂) ≤ (1 / 2 : ℝ) * A_norm) ∧
      -- Full infinite-support QUADRATIC (`n = 2`) coefficient equality, linearity & strict `1/2` contraction
      (∀ (h : ℕ) (O : LatticeSite) (c₁ c₂ : LatticeSite → FullQuadCoeffSpace (fam.m_op / 2)) (A2_norm : ℝ),
        0 ≤ A2_norm →
        (∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ o - c₂ o) ≤ A2_norm) →
        (∀ uu, (fullQuadSubstOp L (fam.P h) O c₁).coeff uu = fullQuadSubstCoeff L (fam.P h) O c₁ uu) ∧
        (∀ uu, (fullQuadSubstOp L (fam.P h) O c₂).coeff uu = fullQuadSubstCoeff L (fam.P h) O c₂ uu) ∧
        fullQuadSubstOp L (fam.P h) O (fun o => c₁ o - c₂ o) =
          fullQuadSubstOp L (fam.P h) O c₁ - fullQuadSubstOp L (fam.P h) O c₂ ∧
        weightedL1Norm (fullQuadSubstOp L (fam.P h) O c₁ -
          fullQuadSubstOp L (fam.P h) O c₂) ≤ (1 / 2 : ℝ) * A2_norm) ∧
      -- Vanishing raw affine trace & canonical compensation at this exact `L`, `fam`, `h`
      (∀ (h : ℕ) (O : LatticeSite) (Q_comp : LatticeSite → FullQuadCoeffSpace (fam.m_op / 2)),
        fullQuadRawAffineCoeff (fullQuadSubstOp L (fam.P h) O Q_comp) = 0) ∧
      (∀ (h : ℕ) (O : LatticeSite) (Q_comp : LatticeSite → FullQuadCoeffSpace (fam.m_op / 2))
        (S2_raw c_kin : FullQuadCoeffSpace (fam.m_op / 2)),
        (∀ R : ℕ,
          weightedL1Norm (weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le)
            c_kin (quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam (h + 1) R))) ≤
          kineticCompConst fam.m_op * famKExpConst fam * Real.exp (-(fam.m_op / 4) * (R : ℝ))) →
        let hw_nn : ∀ rs, 0 ≤ quadPacketWeight (fam.m_op / 2) rs :=
          fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le
        let Q_raw := weightedL1Add hw_nn (fullQuadSubstOp L (fam.P h) O Q_comp) S2_raw
        let α := fullQuadRawAffineCoeff Q_raw
        let Q_next := weightedL1Add hw_nn Q_raw (weightedL1Smul α c_kin)
        α = fullQuadRawAffineCoeff S2_raw ∧ fullQuadRawAffineCoeff Q_next = 0) ∧
      -- Physical `smoothL5` kernel attached at this exact `L`
      (let hL6 : 6 ≤ L := by
         have h16 : 16 ≤ 2 ^ q := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hq4)
         dsimp only [L]; omega
       let spec := smoothL5GroupObsSpec M hM L hL6 δ_obs hδ_pos hδ_le
       ∃ _hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
           spec.proj (blockMatrixMean M spec cfg)),
         ∀ p : Fin L × Fin L, spec.b_wt p = blockAvgWeight smoothL5Profile1D L p.1.val p.2.val) ∧
      -- All seven `common_P_and_L_closure_30B` inequalities with the original `C_sub` at this exact `L`
      (∀ {γ C_L C_tail C_hess C_reg C_old C_comp c_comp C_fail c_fail
          C_p C_e c_L B' C_prot C_D c_M C_load : ℝ},
        0 < γ → 0 < C_L → 0 ≤ C_tail → 0 ≤ C_hess →
        0 ≤ C_reg → 0 ≤ C_old → 0 ≤ C_comp → 0 < c_comp →
        0 ≤ C_fail → 0 < c_fail →
        1 ≤ C_p → 0 < C_e → 0 < c_L → 0 ≤ B' →
        0 ≤ C_prot → 0 ≤ C_D → 0 < c_M → 0 ≤ C_load →
        ∃ H₀ : ℝ, max 8 (γ + 8) ≤ H₀ ∧ Real.exp (2 * P) < H₀ ∧
          ∀ H_j b o₁ : ℝ, H₀ ≤ H_j → H_j / 2 ≤ b → b ≤ 2 * H_j → o₁ ≤ 1 / 4 →
            let Hprev : ℝ := H_j - γ
            let M_win : ℝ := (Nat.ceil ((Real.log H_j) ^ 2) : ℝ)
            let p_j : ℝ := (Real.log H_j) ^ P
            let g : ℝ := b ^ (-(1 / 2 : ℝ))
            let t : ℝ := terminalCutoff P H_j
            let T : ℝ := H_j ^ (-(0.49 : ℝ))
            ((C_sub / (L : ℝ) + o₁) * H_j ^ (-(2.05 : ℝ)) + C_tail * g ^ (4.6 : ℝ) ≤
                Hprev ^ (-(2.05 : ℝ)) ∧
              ∀ Δ : ℝ, |Δ| ≤ C_hess * (terminalCutoff P Hprev) ^ (-(2 : ℝ)) * H_j ^ (-(2.05 : ℝ)) →
                |Δ| ≤ C_hess * H_j ^ (-(1.05 : ℝ))) ∧
            Real.exp (-(p_j ^ (3 / 10 : ℝ))) ≤ Real.exp (-(((Real.log Hprev) ^ P) ^ (1 / 4 : ℝ))) ∧
            (let η_reg := C_reg * g * M_win ^ D * p_j ^ D
             let η_old := C_old * M_win ^ D * H_j ^ (-(2.05 : ℝ))
             let compTerm : ℕ → ℝ := fun s =>
               (C_comp * M_win ^ D) ^ (s + 1) * Real.exp (-c_comp * p_j ^ 2 * ((s + 1 : ℕ) : ℝ))
             let η_fail := C_fail * M_win ^ D * Real.exp (-c_fail * p_j ^ 2 / M_win ^ D)
             let pathTerm : ℕ → ℝ := fun r =>
               (C_p * M_win ^ D) ^ (r + 2) * (2 + (r : ℝ)) ^ D * Real.exp (B' * ((r + 1 : ℕ) : ℝ)) *
                 (C_e * Real.exp (-c_L * M_win * ((r + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ)
             Summable compTerm ∧ Summable pathTerm ∧
             C_L * M_win ^ 2 * (η_reg + η_old + (∑' s : ℕ, compTerm s) + η_fail +
               (∑' r : ℕ, pathTerm r)) < 1 / 4) ∧
            (C_prot * (M_win ^ D) ^ k_der * g ^ (-(k_der : ℝ)) *
                Real.exp (-c_fail * p_j ^ 2 / M_win ^ D) ≤
              Real.exp (-(c_fail / 2) * p_j ^ 2 / M_win ^ D)) ∧
            (C_D * M_win ^ D / p_j ^ 2 ≤ 1 / 4) ∧
            (C_L * M_win ^ D * (t ^ 3 + t * T ^ 2 + t * Real.exp (-c_M * M_win)) ≤
              (c_seed / 4) * t ^ 2) ∧
            (∀ (m : ℕ) [NeZero m] (x₀ : TorusSite m),
              let R_pad := maskReadingRadius M t R_star
              let adj : TorusBond m → TorusBond m → Prop := fun a b => endpointMinDist m a b ≤ 2 * R_pad
              letI : DecidablePred (fun C : Finset (TorusBond m) =>
                C.Nonempty ∧ IsConnectedFinset adj C ∧ x₀ ∈ paddedSpinSupp R_pad C) := Classical.decPred _
              (∑ C ∈ Finset.univ.filter (fun C : Finset (TorusBond m) =>
                  C.Nonempty ∧ IsConnectedFinset adj C ∧ x₀ ∈ paddedSpinSupp R_pad C),
                Real.exp (C_load * (C.card : ℝ)) *
                  Real.exp (-((1 / 2 - d0) / 2) * p_j ^ 2 * (C.card : ℝ))) ≤
              Real.exp (-(p_j ^ (1 / 4 : ℝ))))) := by
  intro P
  rcases S4.sharpO4_scalar_operators smoothL5Profile1D with
    ⟨L₀_op, hL₀_op, m_op, C0, C1, C2, C_M, C_hist, hm_op, hC0, hC1, hC2, hC_M, hC_hist, _, _, _, hfam_all⟩
  obtain ⟨L_hi, C_hi, hLhi, hChi, hhi⟩ :=
    fullHigherSubstOp_diff_contraction S4 hm_op hC1 hC2 (half_pos hm_op) le_rfl
  obtain ⟨L_q, C_q, hLq, hCq, hq⟩ :=
    fullQuadSubstOp_diff_contraction S4 hm_op hC1 hC2 (half_pos hm_op) le_rfl
  obtain ⟨L₀_tr, hL0_tr, hTrace_zero⟩ :=
    fullQuadSubstOp_raw_affine_trace_zero S4 hm_op hC1 hC2 (half_pos hm_op) le_rfl
  obtain ⟨L₀_can, hL0_can, hCan_step⟩ :=
    canonical_quad_step_alpha_and_compensation S4 hm_op hC1 hC2
  let C_B : ℝ := max C_hi C_q
  have hCB_pos : 0 < C_B := lt_of_lt_of_le hChi (le_max_left _ _)
  let L_all : ℕ := max (max L₀_op (max L_hi L_q)) (max (max L₀_tr L₀_can) (Nat.ceil (2 * C_B) + 1))
  let R_req : ℝ := max (max (16 : ℝ) (L_all : ℝ))
    (max (max (C_B / η) (1 / η)) (1350 * C_hist / m_op ^ 2))
  let C_sub_star : ℝ := max C_sub (R_req / 4)
  have hCsub_star : 0 ≤ C_sub_star := le_trans hCsub (le_max_left _ _)
  obtain ⟨q, hq4, hL_sub_star, hL_mask, hseven⟩ :=
    common_P_and_L_closure_30B M hCsub_star hCmask hcs hd0 hd0_lt hR D k_der
  let L : ℕ := 2 ^ q
  have hL16 : 16 ≤ L := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hq4)
  have hL6 : 6 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hR_le_L : R_req ≤ (L : ℝ) := by
    have h1 : R_req / 4 ≤ C_sub_star := le_max_right _ _
    have h2 : C_sub_star ≤ (L : ℝ) / 4 := by
      have := (div_le_iff₀ hL_pos).mp hL_sub_star; linarith
    linarith
  have hLall_le : L_all ≤ L := by
    have h1 : (L_all : ℝ) ≤ (L : ℝ) :=
      (le_trans (le_max_right _ _) (le_max_left _ _)).trans hR_le_L
    exact_mod_cast h1
  have hL_op : L₀_op ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLall_le
  have hL_hi : L_hi ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hLall_le
  have hL_q : L_q ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hLall_le
  have hL_tr : L₀_tr ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hLall_le
  have hL_can : L₀_can ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hLall_le
  have h2CB_le : 2 * C_B ≤ (L : ℝ) := by
    have hceil : 2 * C_B ≤ (Nat.ceil (2 * C_B) : ℝ) := Nat.le_ceil _
    have hnat : Nat.ceil (2 * C_B) ≤ L :=
      le_trans (Nat.le_succ _) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLall_le)
    have hr : (Nat.ceil (2 * C_B) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hnat
    linarith
  rcases hfam_all L hL_op ⟨q, rfl⟩ with ⟨fam, hm_eq, _, hC1_eq, hC2_eq, _, hChist_eq, _⟩
  have hhist_le : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350 := by
    rw [hm_eq, hChist_eq]
    have h1 : 1350 * C_hist / m_op ^ 2 ≤ (L : ℝ) :=
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hR_le_L
    have h2 : 1350 * C_hist ≤ m_op ^ 2 * (L : ℝ) := by
      have := (div_le_iff₀ (sq_pos_of_pos hm_op)).mp h1; linarith
    rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hm_op) hL_pos) (by norm_num : (0 : ℝ) < 1350)]
    linarith
  have hCB_div : C_B / (L : ℝ) ≤ η := by
    have h1 : C_B / η ≤ (L : ℝ) :=
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hR_le_L
    rw [div_le_iff₀ hL_pos]
    have := (div_le_iff₀ hη).mp h1; linarith
  have hinv_le : (L : ℝ)⁻¹ ≤ η := by
    have h1 : 1 / η ≤ (L : ℝ) :=
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hR_le_L
    rw [inv_eq_one_div, div_le_iff₀ hL_pos]
    have := (div_le_iff₀ hη).mp h1; linarith
  have hL_sub : C_sub / (L : ℝ) ≤ 1 / 4 :=
    (div_le_div_of_nonneg_right (le_max_left C_sub (R_req / 4)) hL_pos.le).trans hL_sub_star
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hproj_meas, hbwt_eq, _, _⟩ := smoothL5PhysicalKernelForL M hM L hL6 δ_obs hδ_pos hδ_le
  have hB5_fam : ∀ h : ℕ, SatisfiesAppB5 L m_op C1 C2 (fam.P h) := fun h => by
    rw [← hm_eq, ← hC1_eq, ← hC2_eq]; exact fam.P_satisfiesAppB5 h
  refine ⟨q, hq4, C_B, fam, hCB_pos, hhist_le, hCB_div, hinv_le, hL_sub, hL_mask, ?_, ?_, ?_, ?_,
    ⟨hproj_meas, hbwt_eq⟩, ?_⟩
  · intro h n hn3 hn6 O c₁ c₂ A_norm hA_nn hdiff
    have hm_save : fam.m_op = m_op := hm_eq
    cases hm_save
    obtain ⟨hc1, hc2, hsub, hbd⟩ := hhi L hL_hi (fam.P h) (hB5_fam h) n hn3 hn6 O c₁ c₂ A_norm hA_nn hdiff
    refine ⟨hc1, hc2, hsub, hbd.trans ?_⟩
    have hLpow : (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) ≤ (L : ℝ)⁻¹ := by
      have hexp : ((2 : ℤ) - (n : ℤ)) ≤ (-1 : ℤ) := by omega
      calc (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) ≤ (L : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hL_ge1 hexp
        _ = (L : ℝ)⁻¹ := zpow_neg_one (L : ℝ)
    have hrate : C_hi * (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) ≤ 1 / 2 := by
      have h1 : C_hi * (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) ≤ C_hi * (L : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hLpow hChi.le
      have h2 : C_hi / (L : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 2)]
        have : C_hi ≤ C_B := le_max_left _ _; linarith
      rw [← div_eq_mul_inv] at h1; linarith
    exact mul_le_mul_of_nonneg_right hrate hA_nn
  · intro h O c₁ c₂ A2_norm hA_nn hdiff
    have hm_save : fam.m_op = m_op := hm_eq
    cases hm_save
    obtain ⟨hc1, hc2, hsub, hbd⟩ := hq L hL_q (fam.P h) (hB5_fam h) O c₁ c₂ A2_norm hA_nn hdiff
    refine ⟨hc1, hc2, hsub, hbd.trans ?_⟩
    have hrate : C_q / (L : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 2)]
      have : C_q ≤ C_B := le_max_right _ _; linarith
    exact mul_le_mul_of_nonneg_right hrate hA_nn
  · intro h O Q_comp
    have hT := hTrace_zero L hL_tr fam h (hB5_fam h) O
    have hm_save : fam.m_op = m_op := hm_eq
    cases hm_save
    exact hT Q_comp
  · intro h O Q_comp S2_raw c_kin hkin_lim
    exact hCan_step L hL_can fam h hm_eq (hB5_fam h) O Q_comp S2_raw c_kin hkin_lim
  · intro γ C_L C_tail C_hess C_reg C_old C_comp c_comp C_fail c_fail
      C_p C_e c_L B' C_prot C_D c_M C_load
      hγ hCL hCt hCh hCreg hCold hCcomp hccomp hCfail hcfail
      hCp hCe hcL hB' hCprot hCD hcM hCload
    obtain ⟨H₀, hH0_lo, hH0_exp, h7⟩ := hseven hγ hCL hCt hCh hCreg hCold hCcomp hccomp hCfail hcfail
      hCp hCe hcL hB' hCprot hCD hcM hCload
    refine ⟨H₀, hH0_lo, hH0_exp, fun H_j b o₁ hHj hb_lo hb_hi ho₁ => ?_⟩
    obtain ⟨⟨h1a, h1b⟩, h2, h3, h4, h5, h6, h7'⟩ := h7 H_j b o₁ hHj hb_lo hb_hi ho₁
    have hHj_pos : 0 < H_j := lt_of_lt_of_le (by norm_num)
      ((le_max_left 8 (γ + 8)).trans (hH0_lo.trans hHj))
    have hsub_mono : (C_sub / (L : ℝ) + o₁) * H_j ^ (-(2.05 : ℝ)) ≤
        (C_sub_star / (L : ℝ) + o₁) * H_j ^ (-(2.05 : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (add_le_add (div_le_div_of_nonneg_right (le_max_left _ _) hL_pos.le) le_rfl)
        (Real.rpow_nonneg hHj_pos.le _)
    exact ⟨⟨by linarith, h1b⟩, h2, h3, h4, h5, h6, fun m _ x₀ => by
      refine le_trans ?_ (h7' m x₀)
      refine le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)
      ext C; dsimp only [P]; simp⟩

/-! ### 3. Concrete Single-Contraction Quartic Source Packets & `L^{-h}` History Bounds -/

/-- Explicit polynomial-vs-exponential absorption constant for `quadPacketWeight (μ / 2)`. -/
public noncomputable def quadWtExpConst (μ : ℝ) : ℝ :=
  Real.exp (μ / 2) * (8 + 16 / μ ^ 2) + (2 / μ ^ 2) * pathWeight (μ / 2) 3

public lemma quadWtExpConst_nonneg {μ : ℝ} (hμ : 0 < μ) : 0 ≤ quadWtExpConst μ := by
  unfold quadWtExpConst pathWeight; positivity

/-- Elementary domination `quadPacketWeight (μ / 2) (z₁, z₂) ≤ quadWtExpConst μ * exp(μ * (|z₁|₁ + |z₂|₁))`. -/
private lemma quadPacketWeight_le_exp {μ : ℝ} (hμ : 0 < μ) (uu : LatticeSite × LatticeSite) :
    quadPacketWeight (μ / 2) uu ≤
      quadWtExpConst μ * Real.exp (μ * (latDist (0, 0) uu.1 + latDist (0, 0) uu.2)) := by
  let s₁ : ℝ := latDist (0, 0) uu.1
  let s₂ : ℝ := latDist (0, 0) uu.2
  let s : ℝ := s₁ + s₂
  have hs1_nn : 0 ≤ s₁ := latDist_nn_ch _ _
  have hs2_nn : 0 ≤ s₂ := latDist_nn_ch _ _
  have hs_nn : 0 ≤ s := add_nonneg hs1_nn hs2_nn
  have hs_eq : ((|uu.1.1| + |uu.1.2| + |uu.2.1| + |uu.2.2| : ℤ) : ℝ) = s := by
    dsimp only [s, s₁, s₂, latDist]
    simp only [zero_sub, abs_neg]
    push_cast; ring
  have hdot_le : (|(uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ)| : ℝ) ≤ s ^ 2 := by
    have h1 : (|(uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ)| : ℝ) ≤
        ((|uu.1.1| + |uu.1.2| : ℤ) : ℝ) * ((|uu.2.1| + |uu.2.2| : ℤ) : ℝ) := by
      have hz : |uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2| ≤
          (|uu.1.1| + |uu.1.2|) * (|uu.2.1| + |uu.2.2|) := by
        have ht := abs_add_le (uu.1.1 * uu.2.1) (uu.1.2 * uu.2.2)
        rw [abs_mul, abs_mul] at ht
        nlinarith [abs_nonneg uu.1.1, abs_nonneg uu.1.2, abs_nonneg uu.2.1, abs_nonneg uu.2.2]
      exact_mod_cast hz
    have hs1' : ((|uu.1.1| + |uu.1.2| : ℤ) : ℝ) = s₁ := by
      dsimp only [s₁, latDist]; simp only [zero_sub, abs_neg]
    have hs2' : ((|uu.2.1| + |uu.2.2| : ℤ) : ℝ) = s₂ := by
      dsimp only [s₂, latDist]; simp only [zero_sub, abs_neg]
    rw [hs1', hs2'] at h1
    dsimp only [s]; nlinarith
  have hsq_half : s ^ 2 ≤ (8 / μ ^ 2) * Real.exp ((μ / 2) * s) := by
    have hexp := Real.sum_le_exp_of_nonneg (mul_nonneg (half_pos hμ).le hs_nn) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp
    norm_num at hexp
    have h2 : s ^ 2 * μ ^ 2 ≤ 8 * Real.exp ((μ / 2) * s) := by nlinarith [mul_nonneg (half_pos hμ).le hs_nn]
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hμ)]; linarith
  have hsq_full : s ^ 2 ≤ (2 / μ ^ 2) * Real.exp (μ * s) := by
    have hexp := Real.sum_le_exp_of_nonneg (mul_nonneg hμ.le hs_nn) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp
    norm_num at hexp
    have h2 : s ^ 2 * μ ^ 2 ≤ 2 * Real.exp (μ * s) := by nlinarith [mul_nonneg hμ.le hs_nn]
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hμ)]; linarith
  have hpw1 : pathWeight (μ / 2) (1 + s) ≤
      Real.exp (μ / 2) * (8 + 16 / μ ^ 2) * Real.exp (μ * s) := by
    unfold pathWeight
    have hpoly : (1 + (1 + s)) ^ 2 ≤ 8 + 2 * s ^ 2 := by nlinarith [sq_nonneg (s - 2)]
    have h1le : (1 : ℝ) ≤ Real.exp ((μ / 2) * s) := Real.one_le_exp (mul_nonneg (half_pos hμ).le hs_nn)
    have h16 : 2 * ((8 / μ ^ 2) * Real.exp ((μ / 2) * s)) = (16 / μ ^ 2) * Real.exp ((μ / 2) * s) := by ring
    have hpoly_e : (1 + (1 + s)) ^ 2 ≤ (8 + 16 / μ ^ 2) * Real.exp ((μ / 2) * s) := by
      have h8 : 8 + 2 * s ^ 2 ≤ 8 * Real.exp ((μ / 2) * s) + 2 * ((8 / μ ^ 2) * Real.exp ((μ / 2) * s)) := by
        linarith
      rw [h16, ← add_mul] at h8
      linarith
    have hexp_split : Real.exp ((μ / 2) * (1 + s)) = Real.exp (μ / 2) * Real.exp ((μ / 2) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_sq : Real.exp ((μ / 2) * s) * Real.exp ((μ / 2) * s) = Real.exp (μ * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_comm]
    calc (1 + (1 + s)) ^ 2 * Real.exp ((μ / 2) * (1 + s))
        ≤ ((8 + 16 / μ ^ 2) * Real.exp ((μ / 2) * s)) * (Real.exp (μ / 2) * Real.exp ((μ / 2) * s)) := by
          rw [hexp_split]; exact mul_le_mul_of_nonneg_right hpoly_e (by positivity)
      _ = Real.exp (μ / 2) * (8 + 16 / μ ^ 2) * (Real.exp ((μ / 2) * s) * Real.exp ((μ / 2) * s)) := by ring
      _ = Real.exp (μ / 2) * (8 + 16 / μ ^ 2) * Real.exp (μ * s) := by rw [hexp_sq]
  have hpw3_pos : 0 < pathWeight (μ / 2) 3 := by unfold pathWeight; positivity
  unfold quadPacketWeight
  rw [hs_eq]
  have h2 : (|(uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ)| : ℝ) * pathWeight (μ / 2) 3 ≤
      (2 / μ ^ 2) * pathWeight (μ / 2) 3 * Real.exp (μ * s) := by
    have := mul_le_mul_of_nonneg_right (hdot_le.trans hsq_full) hpw3_pos.le
    linarith
  unfold quadWtExpConst
  dsimp only [s, s₁, s₂] at hpw1 h2 ⊢
  linarith

private lemma latDist_origin_le_siteDist_add {L : ℕ} (x O z : LatticeSite) :
    latDist (0, 0) z ≤ siteDistToCoarse L x O + siteDistToCoarse L x (latAdd O z) := by
  unfold latDist siteDistToCoarse latAdd
  simp only [zero_sub, abs_neg]
  push_cast
  have h1 : |(z.1 : ℝ)| ≤ |((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ) - (O.1 : ℝ)| +
      |((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ) - ((O.1 : ℝ) + (z.1 : ℝ))| := by
    have heq : (z.1 : ℝ) = (((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ) - (O.1 : ℝ)) -
        (((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ) - ((O.1 : ℝ) + (z.1 : ℝ))) := by ring
    calc |(z.1 : ℝ)| = |(((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ) - (O.1 : ℝ)) -
            (((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ) - ((O.1 : ℝ) + (z.1 : ℝ)))| := congrArg abs heq
      _ ≤ _ := abs_sub _ _
  have h2 : |(z.2 : ℝ)| ≤ |((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ) - (O.2 : ℝ)| +
      |((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ) - ((O.2 : ℝ) + (z.2 : ℝ))| := by
    have heq : (z.2 : ℝ) = (((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ) - (O.2 : ℝ)) -
        (((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ) - ((O.2 : ℝ) + (z.2 : ℝ))) := by ring
    calc |(z.2 : ℝ)| = |(((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ) - (O.2 : ℝ)) -
            (((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ) - ((O.2 : ℝ) + (z.2 : ℝ)))| := congrArg abs heq
      _ ≤ _ := abs_sub _ _
  have hc1 : ((|z.1| : ℤ) : ℝ) = |(z.1 : ℝ)| := Int.cast_abs
  have hc2 : ((|z.2| : ℤ) : ℝ) = |(z.2 : ℝ)| := Int.cast_abs
  linarith

private lemma tsum_prod_mul_nonneg_le {f g : LatticeSite → ℝ} {A B : ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y)
    (hA : 0 ≤ A) (hfA : ∑' x, f x ≤ A) (hgB : ∑' y, g y ≤ B) :
    Summable (fun p : LatticeSite × LatticeSite => f p.1 * g p.2) ∧
    (∑' p : LatticeSite × LatticeSite, f p.1 * g p.2) ≤ A * B := by
  have hp := hf.mul_of_nonneg hg hf0 hg0
  refine ⟨hp, ?_⟩
  rw [hp.tsum_prod' (fun x => hg.mul_left (f x))]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right]
  exact mul_le_mul hfA hgB (tsum_nonneg hg0) hA

private lemma fam_P_shift_exp_tsum_le {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (x O : LatticeSite) :
    Summable (fun z : LatticeSite => |fam.P h x (latAdd O z)| * Real.exp (fam.m_op * siteDistToCoarse L x (latAdd O z))) ∧
    (∑' z : LatticeSite, |fam.P h x (latAdd O z)| * Real.exp (fam.m_op * siteDistToCoarse L x (latAdd O z))) ≤
      fam.C0 := by
  let eShift : LatticeSite ≃ LatticeSite :=
    { toFun := fun z => latAdd O z
      invFun := fun y => (y.1 - O.1, y.2 - O.2)
      left_inv := fun ⟨a, b⟩ => by simp [latAdd]
      right_inv := fun ⟨a, b⟩ => by simp [latAdd] }
  have hs : Summable (fun y : LatticeSite => |fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y)) :=
    summable_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 x)
  have hle : (∑' y : LatticeSite, |fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y)) ≤ fam.C0 :=
    Real.tsum_le_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 x)
  refine ⟨eShift.summable_iff.mpr hs, ?_⟩
  have heq := eShift.tsum_eq (fun y => |fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y))
  exact heq.le.trans hle

private lemma fam_P_hist_shift_exp_tsum_le {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h hbar : ℕ) (hh : h ≤ hbar)
    (x O : LatticeSite) :
    Summable (fun z : LatticeSite =>
      |fam.P hbar x (latAdd O z) - fam.P h x (latAdd O z)| *
        Real.exp (fam.m_op * siteDistToCoarse L x (latAdd O z))) ∧
    (∑' z : LatticeSite,
      |fam.P hbar x (latAdd O z) - fam.P h x (latAdd O z)| *
        Real.exp (fam.m_op * siteDistToCoarse L x (latAdd O z))) ≤
      fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := by
  let eShift : LatticeSite ≃ LatticeSite :=
    { toFun := fun z => latAdd O z
      invFun := fun y => (y.1 - O.1, y.2 - O.2)
      left_inv := fun ⟨a, b⟩ => by simp [latAdd]
      right_inv := fun ⟨a, b⟩ => by simp [latAdd] }
  have hs : Summable (fun y : LatticeSite =>
      |fam.P hbar x y - fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y)) :=
    summable_of_sum_le (fun _ => by positivity) ((fam.history_diff_bounds h hbar hh).1 x)
  have hle : (∑' y : LatticeSite,
      |fam.P hbar x y - fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y)) ≤
      fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) :=
    Real.tsum_le_of_sum_le (fun _ => by positivity) ((fam.history_diff_bounds h hbar hh).1 x)
  refine ⟨eShift.summable_iff.mpr hs, ?_⟩
  have heq := eShift.tsum_eq (fun y =>
    |fam.P hbar x y - fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y))
  exact heq.le.trans hle

/-- **Concrete Single-Contraction Quartic Source Packet in `FullQuadCoeffSpace (fam.m_op / 2)`:**
for any fine contraction pair `(x₁, x₂)` and two linear prediction sites `(y₁, y₂)` anchored
near coarse origin `O`, forms the exact quadratic coefficient sequence
`(z₁, z₂) ↦ fam.C_ker h x₁ x₂ * fam.P h y₁ (O + z₁) * fam.P h y₂ (O + z₂)`! -/
public noncomputable def singleContrQuadPacket {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (O x₁ x₂ y₁ y₂ : LatticeSite) : FullQuadCoeffSpace (fam.m_op / 2) where
  coeff := fun uu => fam.C_ker h x₁ x₂ * fam.P h y₁ (latAdd O uu.1) * fam.P h y₂ (latAdd O uu.2)
  summable := by
    let r₁ := siteDistToCoarse L y₁ O
    let r₂ := siteDistToCoarse L y₂ O
    let Cpre : ℝ := |fam.C_ker h x₁ x₂| * quadWtExpConst fam.m_op * Real.exp (fam.m_op * (r₁ + r₂))
    have hs1 := (fam_P_shift_exp_tsum_le fam h y₁ O).1
    have hs2 := (fam_P_shift_exp_tsum_le fam h y₂ O).1
    have hprod : Summable (fun uu : LatticeSite × LatticeSite =>
        (|fam.P h y₁ (latAdd O uu.1)| * Real.exp (fam.m_op * siteDistToCoarse L y₁ (latAdd O uu.1))) *
        (|fam.P h y₂ (latAdd O uu.2)| * Real.exp (fam.m_op * siteDistToCoarse L y₂ (latAdd O uu.2)))) :=
      hs1.mul_of_nonneg hs2 (fun _ => by positivity) (fun _ => by positivity)
    refine Summable.of_nonneg_of_le (fun uu => mul_nonneg (abs_nonneg _) (quadPacketWeight_pos _ uu).le)
      (fun uu => ?_) (hprod.mul_left Cpre)
    have hwt := quadPacketWeight_le_exp fam.hm_op uu
    have hd1 := latDist_origin_le_siteDist_add (L := L) y₁ O uu.1
    have hd2 := latDist_origin_le_siteDist_add (L := L) y₂ O uu.2
    have hexp : Real.exp (fam.m_op * (latDist (0, 0) uu.1 + latDist (0, 0) uu.2)) ≤
        Real.exp (fam.m_op * (r₁ + r₂)) *
        (Real.exp (fam.m_op * siteDistToCoarse L y₁ (latAdd O uu.1)) *
         Real.exp (fam.m_op * siteDistToCoarse L y₂ (latAdd O uu.2))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [fam.hm_op, hd1, hd2])
    rw [abs_mul, abs_mul]
    calc |fam.C_ker h x₁ x₂| * |fam.P h y₁ (latAdd O uu.1)| * |fam.P h y₂ (latAdd O uu.2)| *
            quadPacketWeight (fam.m_op / 2) uu
        ≤ |fam.C_ker h x₁ x₂| * |fam.P h y₁ (latAdd O uu.1)| * |fam.P h y₂ (latAdd O uu.2)| *
            (quadWtExpConst fam.m_op * Real.exp (fam.m_op * (latDist (0, 0) uu.1 + latDist (0, 0) uu.2))) :=
          mul_le_mul_of_nonneg_left hwt (by positivity)
      _ ≤ |fam.C_ker h x₁ x₂| * |fam.P h y₁ (latAdd O uu.1)| * |fam.P h y₂ (latAdd O uu.2)| *
            (quadWtExpConst fam.m_op * (Real.exp (fam.m_op * (r₁ + r₂)) *
              (Real.exp (fam.m_op * siteDistToCoarse L y₁ (latAdd O uu.1)) *
               Real.exp (fam.m_op * siteDistToCoarse L y₂ (latAdd O uu.2))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (quadWtExpConst_nonneg fam.hm_op))
            (by positivity)
      _ = Cpre *
            ((|fam.P h y₁ (latAdd O uu.1)| * Real.exp (fam.m_op * siteDistToCoarse L y₁ (latAdd O uu.1))) *
             (|fam.P h y₂ (latAdd O uu.2)| * Real.exp (fam.m_op * siteDistToCoarse L y₂ (latAdd O uu.2)))) := by
          dsimp only [Cpre]; ring

/-- Uniform-in-`h` `FullQuadCoeffSpace (fam.m_op / 2)` norm bound for `singleContrQuadPacket`. -/
public theorem singleContrQuadPacket_norm_le {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (O x₁ x₂ y₁ y₂ : LatticeSite) :
    weightedL1Norm (singleContrQuadPacket fam h O x₁ x₂ y₁ y₂) ≤
      quadWtExpConst fam.m_op * Real.exp (fam.m_op * (siteDistToCoarse L y₁ O + siteDistToCoarse L y₂ O)) *
        covEnvConst fam * fam.C0 ^ 2 := by
  let r₁ := siteDistToCoarse L y₁ O
  let r₂ := siteDistToCoarse L y₂ O
  let H := covEnvConst fam
  have hH_nn : 0 ≤ H := covEnvConst_nonneg fam
  have hC_le : |fam.C_ker h x₁ x₂| ≤ H :=
    (fam_C_uniform_H_bounds fam h 1 (half_pos fam.hm_C) le_rfl).1 x₁ x₂
  let Cpre : ℝ := H * quadWtExpConst fam.m_op * Real.exp (fam.m_op * (r₁ + r₂))
  have hCpre_nn : 0 ≤ Cpre := by
    have := quadWtExpConst_nonneg fam.hm_op; dsimp only [Cpre]; positivity
  obtain ⟨hs1, hle1⟩ := fam_P_shift_exp_tsum_le fam h y₁ O
  obtain ⟨hs2, hle2⟩ := fam_P_shift_exp_tsum_le fam h y₂ O
  obtain ⟨hprod, hprod_le⟩ := tsum_prod_mul_nonneg_le hs1 hs2
    (fun _ => by positivity) (fun _ => by positivity) fam.hC0 hle1 hle2
  have hpt : ∀ uu : LatticeSite × LatticeSite,
      |(singleContrQuadPacket fam h O x₁ x₂ y₁ y₂).coeff uu| * quadPacketWeight (fam.m_op / 2) uu ≤
      Cpre *
        ((|fam.P h y₁ (latAdd O uu.1)| * Real.exp (fam.m_op * siteDistToCoarse L y₁ (latAdd O uu.1))) *
         (|fam.P h y₂ (latAdd O uu.2)| * Real.exp (fam.m_op * siteDistToCoarse L y₂ (latAdd O uu.2)))) := by
    intro uu
    change |fam.C_ker h x₁ x₂ * fam.P h y₁ (latAdd O uu.1) * fam.P h y₂ (latAdd O uu.2)| *
      quadPacketWeight (fam.m_op / 2) uu ≤ _
    have hwt := quadPacketWeight_le_exp fam.hm_op uu
    have hd1 := latDist_origin_le_siteDist_add (L := L) y₁ O uu.1
    have hd2 := latDist_origin_le_siteDist_add (L := L) y₂ O uu.2
    have hexp : Real.exp (fam.m_op * (latDist (0, 0) uu.1 + latDist (0, 0) uu.2)) ≤
        Real.exp (fam.m_op * (r₁ + r₂)) *
        (Real.exp (fam.m_op * siteDistToCoarse L y₁ (latAdd O uu.1)) *
         Real.exp (fam.m_op * siteDistToCoarse L y₂ (latAdd O uu.2))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [fam.hm_op, hd1, hd2])
    rw [abs_mul, abs_mul]
    calc |fam.C_ker h x₁ x₂| * |fam.P h y₁ (latAdd O uu.1)| * |fam.P h y₂ (latAdd O uu.2)| *
            quadPacketWeight (fam.m_op / 2) uu
        ≤ H * |fam.P h y₁ (latAdd O uu.1)| * |fam.P h y₂ (latAdd O uu.2)| *
            (quadWtExpConst fam.m_op * (Real.exp (fam.m_op * (r₁ + r₂)) *
              (Real.exp (fam.m_op * siteDistToCoarse L y₁ (latAdd O uu.1)) *
               Real.exp (fam.m_op * siteDistToCoarse L y₂ (latAdd O uu.2))))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (abs_nonneg _)) (abs_nonneg _))
            (hwt.trans (mul_le_mul_of_nonneg_left hexp (quadWtExpConst_nonneg fam.hm_op)))
            (quadPacketWeight_pos _ uu).le (by positivity)
      _ = _ := by dsimp only [Cpre]; ring
  have hts := (singleContrQuadPacket fam h O x₁ x₂ y₁ y₂).summable.tsum_le_tsum hpt (hprod.mul_left Cpre)
  rw [tsum_mul_left] at hts
  have hsq : fam.C0 * fam.C0 = fam.C0 ^ 2 := (sq fam.C0).symm
  calc weightedL1Norm (singleContrQuadPacket fam h O x₁ x₂ y₁ y₂)
      ≤ Cpre * (fam.C0 * fam.C0) := hts.trans (mul_le_mul_of_nonneg_left hprod_le hCpre_nn)
    _ = _ := by rw [hsq]; dsimp only [Cpre, H, r₁, r₂]; ring

/-- **Exact `L^{-h}` History-Difference Bound for `singleContrQuadPacket` in `FullQuadCoeffSpace (fam.m_op / 2)`:**
for EVERY `L ≥ 6`, `fam`, and `h ≤ hbar`, telescoping `C_hbar P_hbar P_hbar - C_h P_h P_h` via
`fam_C_history_entry_le` and `fam.history_diff_bounds` proves:
`weightedL1Norm (pkt hbar - pkt h) ≤ quadWtExpConst fam.m_op * exp(fam.m_op * (r₁ + r₂)) * (H² * C0² + 2 * H * C0) * C_hist * L^{-h}`! -/
public theorem singleContrQuadPacket_hist_diff_le {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h hbar : ℕ) (hh : h ≤ hbar)
    (O x₁ x₂ y₁ y₂ : LatticeSite) :
    let hw_nn : ∀ rs, 0 ≤ quadPacketWeight (fam.m_op / 2) rs :=
      fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le
    weightedL1Norm (weightedL1Sub hw_nn
      (singleContrQuadPacket fam hbar O x₁ x₂ y₁ y₂)
      (singleContrQuadPacket fam h O x₁ x₂ y₁ y₂)) ≤
      quadWtExpConst fam.m_op *
        Real.exp (fam.m_op * (siteDistToCoarse L y₁ O + siteDistToCoarse L y₂ O)) *
        ((covEnvConst fam) ^ 2 * fam.C0 ^ 2 + 2 * covEnvConst fam * fam.C0) *
        fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := by
  intro hw_nn
  let r₁ := siteDistToCoarse L y₁ O
  let r₂ := siteDistToCoarse L y₂ O
  let H := covEnvConst fam
  have hH_nn : 0 ≤ H := covEnvConst_nonneg fam
  have hChist_nn : 0 ≤ fam.C_hist := fam.hC_hist
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let lam := min fam.m_op (fam.m_C / 2)
  have hlam_pos : 0 < lam := lt_min fam.hm_op (half_pos fam.hm_C)
  have hCdiff_le : |fam.C_ker hbar x₁ x₂ - fam.C_ker h x₁ x₂| ≤
      H ^ 2 * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := by
    have h1 := fam_C_history_entry_le hL fam h hbar hh hlam_pos (min_le_left _ _) (min_le_right _ _) x₁ x₂
    exact h1.trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [hlam_pos, latDist_nn_ch x₁ x₂])))
  have hCh_le : |fam.C_ker h x₁ x₂| ≤ H :=
    (fam_C_uniform_H_bounds fam h 1 (half_pos fam.hm_C) le_rfl).1 x₁ x₂
  let E_pre : ℝ := quadWtExpConst fam.m_op * Real.exp (fam.m_op * (r₁ + r₂))
  have hEpre_nn : 0 ≤ E_pre := mul_nonneg (quadWtExpConst_nonneg fam.hm_op) (Real.exp_pos _).le
  -- Weighted summability of the 3 telescoping products
  let a1 : LatticeSite → ℝ := fun z => |fam.P hbar y₁ (latAdd O z)| * Real.exp (fam.m_op * siteDistToCoarse L y₁ (latAdd O z))
  let a2 : LatticeSite → ℝ := fun z => |fam.P hbar y₂ (latAdd O z)| * Real.exp (fam.m_op * siteDistToCoarse L y₂ (latAdd O z))
  let b1 : LatticeSite → ℝ := fun z => |fam.P h y₁ (latAdd O z)| * Real.exp (fam.m_op * siteDistToCoarse L y₁ (latAdd O z))
  let d1 : LatticeSite → ℝ := fun z => |fam.P hbar y₁ (latAdd O z) - fam.P h y₁ (latAdd O z)| * Real.exp (fam.m_op * siteDistToCoarse L y₁ (latAdd O z))
  let d2 : LatticeSite → ℝ := fun z => |fam.P hbar y₂ (latAdd O z) - fam.P h y₂ (latAdd O z)| * Real.exp (fam.m_op * siteDistToCoarse L y₂ (latAdd O z))
  obtain ⟨ha1_s, ha1_le⟩ := fam_P_shift_exp_tsum_le fam hbar y₁ O
  obtain ⟨ha2_s, ha2_le⟩ := fam_P_shift_exp_tsum_le fam hbar y₂ O
  obtain ⟨hb1_s, hb1_le⟩ := fam_P_shift_exp_tsum_le fam h y₁ O
  obtain ⟨hd1_s, hd1_le⟩ := fam_P_hist_shift_exp_tsum_le fam h hbar hh y₁ O
  obtain ⟨hd2_s, hd2_le⟩ := fam_P_hist_shift_exp_tsum_le fam h hbar hh y₂ O
  obtain ⟨hp1, hts1'⟩ := tsum_prod_mul_nonneg_le ha1_s ha2_s
    (fun _ => by positivity) (fun _ => by positivity) fam.hC0 ha1_le ha2_le
  obtain ⟨hp2, hts2⟩ := tsum_prod_mul_nonneg_le hd1_s ha2_s
    (fun _ => by positivity) (fun _ => by positivity) (by positivity) hd1_le ha2_le
  obtain ⟨hp3, hts3⟩ := tsum_prod_mul_nonneg_le hb1_s hd2_s
    (fun _ => by positivity) (fun _ => by positivity) fam.hC0 hb1_le hd2_le
  have hts1 : (∑' p : LatticeSite × LatticeSite,
      |fam.P hbar y₁ (latAdd O p.1)| * Real.exp (fam.m_op * siteDistToCoarse L y₁ (latAdd O p.1)) *
      (|fam.P hbar y₂ (latAdd O p.2)| * Real.exp (fam.m_op * siteDistToCoarse L y₂ (latAdd O p.2)))) ≤ fam.C0 ^ 2 := by
    simpa only [sq] using hts1'
  let c1 : ℝ := E_pre * (H ^ 2 * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)))
  let c2 : ℝ := E_pre * H
  have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; positivity
  have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; positivity
  have hdom_s : Summable (fun uu : LatticeSite × LatticeSite =>
      c1 * (a1 uu.1 * a2 uu.2) + c2 * (d1 uu.1 * a2 uu.2) + c2 * (b1 uu.1 * d2 uu.2)) :=
    ((hp1.mul_left c1).add (hp2.mul_left c2)).add (hp3.mul_left c2)
  have hpt : ∀ uu : LatticeSite × LatticeSite,
      |(weightedL1Sub hw_nn (singleContrQuadPacket fam hbar O x₁ x₂ y₁ y₂)
          (singleContrQuadPacket fam h O x₁ x₂ y₁ y₂)).coeff uu| * quadPacketWeight (fam.m_op / 2) uu ≤
      c1 * (a1 uu.1 * a2 uu.2) + c2 * (d1 uu.1 * a2 uu.2) + c2 * (b1 uu.1 * d2 uu.2) := by
    intro uu
    have htel : (weightedL1Sub hw_nn (singleContrQuadPacket fam hbar O x₁ x₂ y₁ y₂)
          (singleContrQuadPacket fam h O x₁ x₂ y₁ y₂)).coeff uu =
        (fam.C_ker hbar x₁ x₂ - fam.C_ker h x₁ x₂) * fam.P hbar y₁ (latAdd O uu.1) * fam.P hbar y₂ (latAdd O uu.2) +
        fam.C_ker h x₁ x₂ * (fam.P hbar y₁ (latAdd O uu.1) - fam.P h y₁ (latAdd O uu.1)) * fam.P hbar y₂ (latAdd O uu.2) +
        fam.C_ker h x₁ x₂ * fam.P h y₁ (latAdd O uu.1) * (fam.P hbar y₂ (latAdd O uu.2) - fam.P h y₂ (latAdd O uu.2)) := by
      change fam.C_ker hbar x₁ x₂ * fam.P hbar y₁ (latAdd O uu.1) * fam.P hbar y₂ (latAdd O uu.2) +
        -(fam.C_ker h x₁ x₂ * fam.P h y₁ (latAdd O uu.1) * fam.P h y₂ (latAdd O uu.2)) = _
      ring
    have habs_tel : |(weightedL1Sub hw_nn (singleContrQuadPacket fam hbar O x₁ x₂ y₁ y₂)
          (singleContrQuadPacket fam h O x₁ x₂ y₁ y₂)).coeff uu| ≤
        (H ^ 2 * fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * |fam.P hbar y₁ (latAdd O uu.1)| * |fam.P hbar y₂ (latAdd O uu.2)| +
        H * |fam.P hbar y₁ (latAdd O uu.1) - fam.P h y₁ (latAdd O uu.1)| * |fam.P hbar y₂ (latAdd O uu.2)| +
        H * |fam.P h y₁ (latAdd O uu.1)| * |fam.P hbar y₂ (latAdd O uu.2) - fam.P h y₂ (latAdd O uu.2)| := by
      rw [htel]
      have h1 := abs_add_le
        ((fam.C_ker hbar x₁ x₂ - fam.C_ker h x₁ x₂) * fam.P hbar y₁ (latAdd O uu.1) * fam.P hbar y₂ (latAdd O uu.2) +
          fam.C_ker h x₁ x₂ * (fam.P hbar y₁ (latAdd O uu.1) - fam.P h y₁ (latAdd O uu.1)) * fam.P hbar y₂ (latAdd O uu.2))
        (fam.C_ker h x₁ x₂ * fam.P h y₁ (latAdd O uu.1) * (fam.P hbar y₂ (latAdd O uu.2) - fam.P h y₂ (latAdd O uu.2)))
      have h2 := abs_add_le
        ((fam.C_ker hbar x₁ x₂ - fam.C_ker h x₁ x₂) * fam.P hbar y₁ (latAdd O uu.1) * fam.P hbar y₂ (latAdd O uu.2))
        (fam.C_ker h x₁ x₂ * (fam.P hbar y₁ (latAdd O uu.1) - fam.P h y₁ (latAdd O uu.1)) * fam.P hbar y₂ (latAdd O uu.2))
      have ht1 : |(fam.C_ker hbar x₁ x₂ - fam.C_ker h x₁ x₂) * fam.P hbar y₁ (latAdd O uu.1) * fam.P hbar y₂ (latAdd O uu.2)| ≤
          (H ^ 2 * fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * |fam.P hbar y₁ (latAdd O uu.1)| * |fam.P hbar y₂ (latAdd O uu.2)| := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCdiff_le (abs_nonneg _)) (abs_nonneg _)
      have ht2 : |fam.C_ker h x₁ x₂ * (fam.P hbar y₁ (latAdd O uu.1) - fam.P h y₁ (latAdd O uu.1)) * fam.P hbar y₂ (latAdd O uu.2)| ≤
          H * |fam.P hbar y₁ (latAdd O uu.1) - fam.P h y₁ (latAdd O uu.1)| * |fam.P hbar y₂ (latAdd O uu.2)| := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCh_le (abs_nonneg _)) (abs_nonneg _)
      have ht3 : |fam.C_ker h x₁ x₂ * fam.P h y₁ (latAdd O uu.1) * (fam.P hbar y₂ (latAdd O uu.2) - fam.P h y₂ (latAdd O uu.2))| ≤
          H * |fam.P h y₁ (latAdd O uu.1)| * |fam.P hbar y₂ (latAdd O uu.2) - fam.P h y₂ (latAdd O uu.2)| := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCh_le (abs_nonneg _)) (abs_nonneg _)
      linarith
    have hwt : quadPacketWeight (fam.m_op / 2) uu ≤
        E_pre * (Real.exp (fam.m_op * siteDistToCoarse L y₁ (latAdd O uu.1)) *
                 Real.exp (fam.m_op * siteDistToCoarse L y₂ (latAdd O uu.2))) := by
      have h1 := quadPacketWeight_le_exp fam.hm_op uu
      have hd1 := latDist_origin_le_siteDist_add (L := L) y₁ O uu.1
      have hd2 := latDist_origin_le_siteDist_add (L := L) y₂ O uu.2
      have hexp : Real.exp (fam.m_op * (latDist (0, 0) uu.1 + latDist (0, 0) uu.2)) ≤
          Real.exp (fam.m_op * (r₁ + r₂)) *
          (Real.exp (fam.m_op * siteDistToCoarse L y₁ (latAdd O uu.1)) *
           Real.exp (fam.m_op * siteDistToCoarse L y₂ (latAdd O uu.2))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [fam.hm_op, hd1, hd2])
      calc _ ≤ quadWtExpConst fam.m_op * (Real.exp (fam.m_op * (r₁ + r₂)) *
              (Real.exp (fam.m_op * siteDistToCoarse L y₁ (latAdd O uu.1)) *
               Real.exp (fam.m_op * siteDistToCoarse L y₂ (latAdd O uu.2)))) :=
            h1.trans (mul_le_mul_of_nonneg_left hexp (quadWtExpConst_nonneg fam.hm_op))
        _ = _ := by dsimp only [E_pre]; ring
    calc |(weightedL1Sub hw_nn (singleContrQuadPacket fam hbar O x₁ x₂ y₁ y₂)
            (singleContrQuadPacket fam h O x₁ x₂ y₁ y₂)).coeff uu| * quadPacketWeight (fam.m_op / 2) uu
        ≤ ((H ^ 2 * fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * |fam.P hbar y₁ (latAdd O uu.1)| * |fam.P hbar y₂ (latAdd O uu.2)| +
            H * |fam.P hbar y₁ (latAdd O uu.1) - fam.P h y₁ (latAdd O uu.1)| * |fam.P hbar y₂ (latAdd O uu.2)| +
            H * |fam.P h y₁ (latAdd O uu.1)| * |fam.P hbar y₂ (latAdd O uu.2) - fam.P h y₂ (latAdd O uu.2)|) *
          (E_pre * (Real.exp (fam.m_op * siteDistToCoarse L y₁ (latAdd O uu.1)) *
                    Real.exp (fam.m_op * siteDistToCoarse L y₂ (latAdd O uu.2)))) :=
          mul_le_mul habs_tel hwt (quadPacketWeight_pos _ uu).le (by positivity)
      _ = c1 * (a1 uu.1 * a2 uu.2) + c2 * (d1 uu.1 * a2 uu.2) + c2 * (b1 uu.1 * d2 uu.2) := by
          dsimp only [c1, c2, a1, a2, b1, d1, d2]; ring
  have hts := (weightedL1Sub hw_nn (singleContrQuadPacket fam hbar O x₁ x₂ y₁ y₂)
      (singleContrQuadPacket fam h O x₁ x₂ y₁ y₂)).summable.tsum_le_tsum hpt hdom_s
  rw [((hp1.mul_left c1).add (hp2.mul_left c2)).tsum_add (hp3.mul_left c2),
    (hp1.mul_left c1).tsum_add (hp2.mul_left c2),
    tsum_mul_left, tsum_mul_left, tsum_mul_left] at hts
  have h1 := mul_le_mul_of_nonneg_left hts1 hc1_nn
  have h2 := mul_le_mul_of_nonneg_left hts2 hc2_nn
  have h3 := mul_le_mul_of_nonneg_left hts3 hc2_nn
  have hsum_bd : c1 * fam.C0 ^ 2 + c2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * fam.C0) +
      c2 * (fam.C0 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)))) =
      E_pre * (H ^ 2 * fam.C0 ^ 2 + 2 * H * fam.C0) * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := by
    dsimp only [c1, c2]; ring
  calc weightedL1Norm (weightedL1Sub hw_nn (singleContrQuadPacket fam hbar O x₁ x₂ y₁ y₂)
          (singleContrQuadPacket fam h O x₁ x₂ y₁ y₂))
      ≤ c1 * fam.C0 ^ 2 + c2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * fam.C0) +
          c2 * (fam.C0 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)))) := by
        unfold weightedL1Norm; linarith
    _ = _ := by rw [hsum_bd]

end PCMMassGap
