-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeReserveCtx30B
import Mathlib

/-!
# Section 3, the core reserve: the fine rows

`v1.tex` lines 957-966, `[SharpO4, Appendix C.3]`.

* `rowF_direct_ge`: a direct row is nonnegative, and pays `c t² + c t r` at a seed.
* `failed_mask_loss`: the rows with a failed mask cost at most `(C / L) t` times the sum of the long chords of
  the component.
* `fine_rows_ge`: the sum of the assigned fine rows, with the selected rows compared to given squares.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

set_option linter.unusedSectionVars false

/-- Sum of the chords above `t` over the input bonds of a component. -/
noncomputable def longSum {M : PCMGroupRep} {m L : ℕ} [NeZero m] [NeZero L] (t : ℝ)
    (q : TorusConfig M (m * L)) (Cp : Finset (Seed m L)) : ℝ :=
  ∑ b : TorusBond (m * L), if (.inl b : Seed m L) ∈ Cp ∧ t < torusBondChord M (m * L) q b then
    torusBondChord M (m * L) q b else 0

lemma torusBondChord_nonneg (M : PCMGroupRep) (n : ℕ) [NeZero n] (q : TorusConfig M n) (b : TorusBond n) :
    0 ≤ torusBondChord M n q b := chordDist_nonneg_def M _ _

lemma longSum_nonneg {M : PCMGroupRep} {m L : ℕ} [NeZero m] [NeZero L] (t : ℝ)
    (q : TorusConfig M (m * L)) (Cp : Finset (Seed m L)) : 0 ≤ longSum t q Cp :=
  Finset.sum_nonneg fun b _ => by split_ifs; exacts [torusBondChord_nonneg _ _ _ _, le_rfl]

lemma sum_filter_any {ι : Type*} [Fintype ι] (p : ι → Prop) {i₁ : DecidablePred p}
    {i₂ : ∀ x, Decidable (p x)} (F : ι → ℝ) :
    ∑ x ∈ @Finset.filter ι p i₁ Finset.univ, F x = ∑ x, @ite ℝ (p x) (i₂ x) (F x) 0 := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : p x <;> simp [h]

lemma sum_ite_const_any {ι : Type*} [Fintype ι] (p : ι → Prop) {i₁ : DecidablePred p}
    {i₂ : ∀ x, Decidable (p x)} (c : ℝ) :
    ∑ x, @ite ℝ (p x) (i₂ x) c 0 = c * (@Finset.filter ι p i₁ Finset.univ).card := by
  rw [← sum_filter_any p (i₁ := i₁) (i₂ := i₂) fun _ => c, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Component index of a direct row. -/
def dirIdx (b : Bool) : Fin 4 := if b then 1 else 0

/-- Component index of a row of the second part. -/
def auxIdx (b : Bool) : Fin 4 := if b then 3 else 2

/-- Direction as an element of `Fin 2`. -/
def dirFin (b : Bool) : Fin 2 := if b then 1 else 0

lemma auxIdx_eq (b : Bool) : (⟨(dirFin b).1 + 2, by omega⟩ : Fin 4) = auxIdx b := by
  revert b; decide

lemma sum_bond (n : ℕ) [NeZero n] (F : TorusBond n → ℝ) :
    ∑ e, F e = (∑ x, F (x, false)) + ∑ x, F (x, true) := by
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by simp [add_comm]

lemma sum_dir (n : ℕ) [NeZero n] (F : Fin 2 → TorusSite n → ℝ) :
    ∑ k, ∑ y, F k y = ∑ e : TorusBond n, F (dirFin e.2) e.1 := by
  rw [sum_bond, Fin.sum_univ_two]; rfl

/-- The constant in the loss of the failed masks. -/
noncomputable def maskC (μ C : ℝ) : ℝ :=
  8 * (9 * C ^ 2 * (4 * (8 * (5 + 4 * (8 / μ)) ^ 2) * (2 * C) + C))

lemma maskC_nonneg {μ C : ℝ} (hC : 0 ≤ C) : 0 ≤ maskC μ C := by unfold maskC; positivity

namespace ReserveCtx

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} {𝒮 : StepModel M L σ} {m : ℕ} [NeZero m]
  {W t τ R r : ℝ} {V : TorusConfig M m} {q : TorusConfig M (m * L)} {tag : TorusSite m → Fin L × Fin L}
  {Cp : Finset (Seed m L)} (C : ReserveCtx 𝒮 m W t τ R r V q tag Cp)

include C

/-- The chord read by `rowChord` on a direct row is the chord of the turned bond. -/
lemma rowChord_fine (g : Fin 8) (b : Bool) (x : TorusSite (m * L)) :
    𝒮.rowChord (𝒮.fineStack m q (g, dirIdx b, x)) = torusBondChord M (m * L) q (fBond m L g (x, b)) := by
  have h : 𝒮.rowChord (𝒮.fineStack m q (g, ⟨(dirFin b).1, by omega⟩, x)) =
      torusBondChord M (m * L) (fun y => q (fineTurn m L g y)) (x, b) := by
    rw [𝒮.fineStack_direct m C.cut_one q g (dirFin b) x, 𝒮.rowChord_direct, torusBondChord_eq,
      axisStep_eq, chordDist_symm_def]
    cases b <;> rfl
  rw [fBond_chord, ← h]
  cases b <;> rfl

/-- A direct row is nonnegative and pays at a seed. -/
lemma rowF_direct_ge {d0 : ℝ} (hd0 : 0 < d0) (hd0c : d0 < 𝒮.fam.c0 / 16)
    (hκ : 9 * opC 𝒮.fam ^ 2 / L ≤ d0 / 16) (g : Fin 8) (b : Bool) (x : TorusSite (m * L)) :
    0 ≤ 𝒮.rowF m d0 t τ V q (g, dirIdx b, x) ∧
    (t / 4 ≤ torusBondChord M (m * L) q (fBond m L g (x, b)) →
      d0 / 64 * t ^ 2 + d0 / 32 * t * (if t < torusBondChord M (m * L) q (fBond m L g (x, b)) then
        torusBondChord M (m * L) q (fBond m L g (x, b)) else 0) ≤ 𝒮.rowF m d0 t τ V q (g, dirIdx b, x)) := by
  have ht := C.t_pos
  set X := 𝒮.fineStack m q (g, dirIdx b, x) with hX
  set ν := 𝒮.nuOf m (𝒮.zeta m τ V) (g, dirIdx b, x) with hν
  set ρ := torusBondChord M (m * L) q (fBond m L g (x, b)) with hρ
  have hchord : 𝒮.rowChord X = ρ := C.rowChord_fine g b x
  have hρ0 : 0 ≤ ρ := torusBondChord_nonneg _ _ _ _
  have hdir : ((dirIdx b : Fin 4) : ℕ) < 2 := by cases b <;> decide
  have hrow : 𝒮.rowF m d0 t τ V q (g, dirIdx b, x) =
      (if ρ ≤ t then frobNormSq X / 2 else d0 * t * ρ / 8) - frobInner ν X + frobNormSq ν / 2 := by
    unfold StepModel.rowF StepModel.rowEnergy
    simp only [hdir, ite_true]
    rw [← hX, ← hν, hchord]
  set s := Real.sqrt (𝒮.fam.c0 / 8) with hs
  have hc0 := 𝒮.fam.hc0
  have hc1 := 𝒮.fam.hc0_le_one
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 𝒮.fam.c0 / 8 := Real.sq_sqrt (by positivity)
  have hs1 : s ≤ 1 := 𝒮.sqrt_c0_le_one
  have hsd : 2 * d0 ≤ s := by nlinarith
  have hXn : fnorm X = s * ρ := by rw [𝒮.fnorm_eq_rowChord, hchord]
  have hνn : fnorm ν ≤ d0 / 16 * t := (C.nu_le _).trans (mul_le_mul_of_nonneg_right hκ ht.le)
  have hν0 := fnorm_nonneg ν
  have hin := abs_le.mp (abs_frobInner_le ν X)
  rw [hrow, ← fnorm_sq X, ← fnorm_sq ν]
  split_ifs with h1 h2 h2
  · exact absurd h2 (not_lt.mpr h1)
  · have hsq : (fnorm X - fnorm ν) ^ 2 / 2 ≤ fnorm X ^ 2 / 2 - frobInner ν X + fnorm ν ^ 2 / 2 := by
      nlinarith [hin.2]
    refine ⟨le_trans (by positivity) hsq, fun h4 => le_trans ?_ hsq⟩
    have h5 : 7 / 32 * s * t ≤ fnorm X - fnorm ν := by
      rw [hXn]
      have := mul_le_mul_of_nonneg_left h4 hs0
      nlinarith
    have h6 : (7 / 32 * s * t) ^ 2 ≤ (fnorm X - fnorm ν) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
    have h7 : (7 / 32 * s * t) ^ 2 = 49 / 1024 * (𝒮.fam.c0 / 8) * t ^ 2 := by rw [← hs2]; ring
    have h8 : d0 / 64 * t ^ 2 ≤ 49 / 1024 * (𝒮.fam.c0 / 8) * t ^ 2 / 2 :=
      by nlinarith [sq_nonneg t]
    rw [mul_zero, add_zero]
    linarith
  · have hbound : d0 / 16 * t * ρ ≤ d0 * t * ρ / 8 - frobInner ν X + fnorm ν ^ 2 / 2 := by
      have h3 : fnorm ν * fnorm X ≤ d0 / 16 * t * ρ := by
        rw [hXn]
        have h4 : s * ρ ≤ ρ := mul_le_of_le_one_left hρ0 hs1
        exact mul_le_mul hνn h4 (mul_nonneg hs0 hρ0) (by positivity)
      nlinarith [hin.2, sq_nonneg (fnorm ν)]
    refine ⟨le_trans (by positivity) hbound, fun _ => le_trans ?_ hbound⟩
    have h3 : d0 / 32 * t * t ≤ d0 / 32 * t * ρ := mul_le_mul_of_nonneg_left h2.le (by positivity)
    nlinarith [mul_pos hd0 (mul_pos ht ht)]
  · exact absurd (not_le.mp h1) h2

/-- A row of the second part is nonnegative if its mask is enabled, and costs at most `|ν| |X|` otherwise. -/
lemma rowF_aux_ge (d0 : ℝ) (f : FineRow m L) (hf : ¬(f.2.1 : ℕ) < 2) :
    -(if 𝒮.fineMask m t q f then 0 else 9 * opC 𝒮.fam ^ 2 / L * t * fnorm (𝒮.fineStack m q f)) ≤
      𝒮.rowF m d0 t τ V q f := by
  unfold StepModel.rowF StepModel.rowEnergy
  simp only [hf, ite_false]
  set X := 𝒮.fineStack m q f
  set ν := 𝒮.nuOf m (𝒮.zeta m τ V) f with hν
  have hin := abs_le.mp (abs_frobInner_le ν X)
  have hνn : fnorm ν ≤ 9 * opC 𝒮.fam ^ 2 / L * t := C.nu_le f
  rw [← fnorm_sq X, ← fnorm_sq ν]
  split_ifs with h
  · nlinarith [sq_nonneg (fnorm X - fnorm ν), hin.2]
  · have := mul_le_mul_of_nonneg_right hνn (fnorm_nonneg X)
    nlinarith [hin.2, sq_nonneg (fnorm ν)]

/-- The rows with a failed mask in one turned frame, `v1.tex` lines 963-966. -/
lemma failed_mask_loss_turn (g : Fin 8) :
    ∑ e : TorusBond (m * L), (if NearC Cp (5 * R) (fineTurn m L g e.1) ∧
        ¬𝒮.fineMask m t q (g, auxIdx e.2, e.1) then
      9 * opC 𝒮.fam ^ 2 / L * t * fnorm (𝒮.fineStack m q (g, auxIdx e.2, e.1)) else 0) ≤
      9 * opC 𝒮.fam ^ 2 * (4 * (8 * (5 + 4 * (8 / 𝒮.fam.m_op)) ^ 2) * (2 * opC 𝒮.fam) + opC 𝒮.fam) *
        (t / L) * longSum t q Cp := by
  have ht := C.t_pos
  have hR := C.R_ge
  have hμ := 𝒮.fam.hm_op
  have hCpos := opC_pos 𝒮.fam
  have hCM := 𝒮.fam.hC_M
  have hC5 := four_C_M_le_opC 𝒮.fam
  have hLpos : (0 : ℝ) < L := StepModel.L_pos
  set rg : TorusBond (m * L) → ℝ := torusBondChord M (m * L) (fun y => q (fineTurn m L g y)) with hrg
  have hrg0 : ∀ b, 0 ≤ rg b := fun b => torusBondChord_nonneg _ _ _ _
  set U : Finset (TorusBond (m * L)) :=
    Finset.univ.filter fun b => t < rg b ∧ (.inl (fBond m L g b) : Seed m L) ∈ Cp with hU
  set D : Finset (TorusBond (m * L)) := Finset.univ.filter fun e =>
    NearC Cp (5 * R) (fineTurn m L g e.1) ∧ ¬𝒮.fineMask m t q (g, auxIdx e.2, e.1) with hD
  have hlen : 0 < maskLen 𝒮.fam := by unfold maskLen; positivity
  -- a long bond close to the component is in `U`
  have hmem : ∀ (x : TorusSite (m * L)) (b : TorusBond (m * L)), NearC Cp (5 * R) (fineTurn m L g x) →
      torusL1Dist (m * L) x b.1 ≤ 8 * R → t < rg b → b ∈ U := by
    intro x b hx hd hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, ?_⟩
    refine C.long_mem ?_ ((by linarith : t / 2 < rg b).trans_eq (fBond_chord M g q b).symm)
    have h1 : NearC Cp (13 * R) (fineTurn m L g b.1) :=
      hx.step ((torusL1Dist_fineTurn g x b.1).trans_le hd) (by linarith)
    exact h1.step (fBond_dist g b) (by linarith)
  have hwit : ∀ e ∈ D, ∃ f ∈ U,
      endpointMinDist (m * L) f e ≤ 2 * Nat.ceil (maskLen 𝒮.fam * Real.log (rg f / t)) := by
    intro e he
    obtain ⟨hnear, hmask⟩ := (Finset.mem_filter.mp he).2
    have hidx : decide (auxIdx e.2 = 3) = e.2 := by cases e.2 <;> decide
    unfold StepModel.fineMask printedBondMask at hmask
    simp only [decide_eq_true_eq, not_forall, not_le, hidx] at hmask
    obtain ⟨f, hf⟩ := hmask
    have hf' : t * Real.exp ((symmBondDist (m * L) e f : ℝ) / maskLen 𝒮.fam) < rg f := hf
    have hd := C.mask_witness_near (by linarith : t / 2 ≤ t) _ hf
    have hd2 := torusL1Dist_le_symmBondDist (m * L) e f
    have hone : (1 : ℝ) ≤ Real.exp ((symmBondDist (m * L) e f : ℝ) / maskLen 𝒮.fam) :=
      Real.one_le_exp (by positivity)
    have htf : t < rg f := lt_of_le_of_lt (le_mul_of_one_le_right ht.le hone) hf'
    refine ⟨f, hmem e.1 f hnear ?_ htf, ?_⟩
    · have h1 := C.R_div_le
      have h2 : (symmBondDist (m * L) e f : ℝ) < R / (1000 * L) := hd
      change torusL1Dist (m * L) e.1 f.1 ≤ _
      linarith
    · have h1 : (symmBondDist (m * L) e f : ℝ) ≤ maskLen 𝒮.fam * Real.log (rg f / t) := by
        have h2 : Real.exp ((symmBondDist (m * L) e f : ℝ) / maskLen 𝒮.fam) < rg f / t := by
          rw [lt_div_iff₀ ht, mul_comm]; exact hf'
        have h3 := (Real.lt_log_iff_exp_lt (div_pos (ht.trans htf) ht)).mpr h2
        rw [div_lt_iff₀ hlen] at h3
        exact h3.le.trans (le_of_eq (mul_comm _ _))
      have h2 : symmBondDist (m * L) e f ≤ Nat.ceil (maskLen 𝒮.fam * Real.log (rg f / t)) := by
        exact_mod_cast h1.trans (Nat.le_ceil _)
      have h3 := endpointMinDist_le_symm (m * L) e f
      omega
  set X2 : TorusBond (m * L) → ℝ := fun e => fnorm (𝒮.fineStack m q (g, auxIdx e.2, e.1)) with hX2def
  set el : TorusBond (m * L) → TorusBond (m * L) → ℝ := fun e f =>
    ellT 𝒮.fam (m * L) 𝒮.h (dirFin e.2) (dirFin f.2) (f.1 - e.1) with hel
  have hX2 : ∀ e ∈ D, |X2 e| ≤ 2 * opC 𝒮.fam * t + ∑ f ∈ U, |el e f| * rg f := by
    intro e he
    have hnear := (Finset.mem_filter.mp he).2.1
    rw [abs_of_nonneg (fnorm_nonneg _)]
    have h1 := 𝒮.fnorm_fineStack_aux m C.cut C.r_nonneg q g (dirFin e.2) e.1
    have hi : (⟨(dirFin e.2).1 + 2, by omega⟩ : Fin 4) = auxIdx e.2 := auxIdx_eq e.2
    rw [hi] at h1
    refine h1.trans ?_
    have hdec : ∀ (k : Fin 2), decide (k = 1) = decide (k = 1) := fun _ => rfl
    rw [sum_dir (m * L) fun k y => |ellT 𝒮.fam (m * L) 𝒮.h (dirFin e.2) k (y - e.1)| *
      torusBondChord M (m * L) (fun y => q (fineTurn m L g y)) (y, decide (k = 1))]
    have hterm : ∀ f : TorusBond (m * L),
        |ellT 𝒮.fam (m * L) 𝒮.h (dirFin e.2) (dirFin f.2) (f.1 - e.1)| *
          torusBondChord M (m * L) (fun y => q (fineTurn m L g y)) (f.1, decide (dirFin f.2 = 1)) ≤
        (if f ∈ U then |el e f| * rg f else 0) +
          t * (|ellT 𝒮.fam (m * L) 𝒮.h (dirFin e.2) (dirFin f.2) (f.1 - e.1)| *
            Real.exp (𝒮.fam.m_op * torusL1Dist (m * L) e.1 f.1)) := by
      intro f
      have hf2 : (f.1, decide (dirFin f.2 = 1)) = f := by
        rcases f with ⟨x, b⟩; cases b <;> rfl
      rw [hf2]
      have hnn : 0 ≤ t * (|ellT 𝒮.fam (m * L) 𝒮.h (dirFin e.2) (dirFin f.2) (f.1 - e.1)| *
          Real.exp (𝒮.fam.m_op * torusL1Dist (m * L) e.1 f.1)) := by positivity
      by_cases hfU : f ∈ U
      · rw [ite_eq_left hfU]
        exact le_add_of_nonneg_right hnn
      · rw [ite_eq_right hfU, zero_add, mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hd0 := torusL1Dist_nonneg (m * L) e.1 f.1
        by_cases hdist : torusL1Dist (m * L) e.1 f.1 ≤ 8 * R
        · have h3 : rg f ≤ t := by
            by_contra hc
            exact hfU (hmem e.1 f hnear hdist (not_le.mp hc))
          exact h3.trans (le_mul_of_one_le_right ht.le (Real.one_le_exp (mul_nonneg hμ.le hd0)))
        · have h3 : rg f ≤ 2 * Real.sqrt M.repDim := chordDist_le_two_sqrt_repDim M _ _
          have h4 : R / (1000 * L) ≤ torusL1Dist (m * L) e.1 f.1 := by
            have := C.R_div_le; linarith [not_le.mp hdist]
          refine h3.trans ((C.diam_le' h4).trans ?_)
          refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le ht.le
          unfold maskLen
          rw [div_div_eq_mul_div]
          nlinarith [mul_nonneg hμ.le hd0]
    refine (add_le_add (Finset.sum_le_sum fun f _ => hterm f) le_rfl).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    have h5 : ∑ f : TorusBond (m * L), |ellT 𝒮.fam (m * L) 𝒮.h (dirFin e.2) (dirFin f.2) (f.1 - e.1)| *
        Real.exp (𝒮.fam.m_op * torusL1Dist (m * L) e.1 f.1) ≤ 2 * 𝒮.fam.C_M := by
      rw [← sum_dir (m * L) fun k y => |ellT 𝒮.fam (m * L) 𝒮.h (dirFin e.2) k (y - e.1)| *
        Real.exp (𝒮.fam.m_op * torusL1Dist (m * L) e.1 y)]
      calc _ ≤ ∑ _k : Fin 2, 𝒮.fam.C_M :=
            Finset.sum_le_sum fun k _ => ellT_row_weight 𝒮.fam (m * L) 𝒮.h (dirFin e.2) k e.1
        _ = 2 * 𝒮.fam.C_M := by simp
    have h6 := mul_le_mul_of_nonneg_left h5 ht.le
    have h7 := mul_le_mul_of_nonneg_left C.tail_le hCpos.le
    have h8 : t * (2 * 𝒮.fam.C_M) ≤ opC 𝒮.fam * t := by nlinarith
    linarith
  have hcol : ∀ f ∈ U, ∑ e ∈ D, |el e f| ≤ opC 𝒮.fam := by
    intro f _
    calc ∑ e ∈ D, |el e f| ≤ ∑ e, |el e f| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
      _ = ∑ j : Fin 2, ∑ x, |ellT 𝒮.fam (m * L) 𝒮.h j (dirFin f.2) (f.1 - x)| :=
          (sum_dir (m * L) fun j x => |ellT 𝒮.fam (m * L) 𝒮.h j (dirFin f.2) (f.1 - x)|).symm
      _ ≤ ∑ _j : Fin 2, 𝒮.fam.C_M :=
          Finset.sum_le_sum fun j _ => ellT_col_sum 𝒮.fam (m * L) 𝒮.h j (dirFin f.2) f.1
      _ ≤ opC 𝒮.fam := by simp; linarith
  have hmain := (component_failed_mask_witness_loss_le (m * L) D U rg (A := 9 * opC 𝒮.fam ^ 2) (L := L)
    (B_r := 2 * opC 𝒮.fam) (B_c := opC 𝒮.fam) ht hlen (by positivity) hLpos (by positivity)
    (fun f hf => (Finset.mem_filter.mp hf).2.1) hwit X2 el hX2 hcol).2
  have hsumU : ∑ f ∈ U, rg f ≤ longSum t q Cp := by
    have h1 : ∑ f ∈ U, rg f = ∑ b, if (.inl (fBond m L g b) : Seed m L) ∈ Cp ∧
        t < torusBondChord M (m * L) q (fBond m L g b) then
          torusBondChord M (m * L) q (fBond m L g b) else 0 := by
      have h0 : ∑ f ∈ U, rg f = ∑ b, if b ∈ U then rg b else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h0]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [fBond_chord]
      refine if_congr ?_ rfl rfl
      rw [hU, Finset.mem_filter]
      exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨Finset.mem_univ _, h.2, h.1⟩⟩
    rw [h1]
    exact sum_comp_injective_le (fBond_injective g)
      (F := fun b => if (.inl b : Seed m L) ∈ Cp ∧ t < torusBondChord M (m * L) q b then
        torusBondChord M (m * L) q b else 0) fun b => by
        split_ifs; exacts [torusBondChord_nonneg _ _ _ _, le_rfl]
  rw [← sum_filter_any]
  calc _ = ∑ e ∈ D, 9 * opC 𝒮.fam ^ 2 * t / L * |X2 e| := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [abs_of_nonneg (fnorm_nonneg _)]; ring
    _ ≤ _ := hmain
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left hsumU ?_
        positivity

/-- The rows with a failed mask, all frames together. -/
lemma failed_mask_loss :
    ∑ f : FineRow m L, (if NearC Cp (5 * R) (fineTurn m L f.1 f.2.2) ∧ ¬(f.2.1 : ℕ) < 2 ∧
        ¬𝒮.fineMask m t q f then
      9 * opC 𝒮.fam ^ 2 / L * t * fnorm (𝒮.fineStack m q f) else 0) ≤
      maskC 𝒮.fam.m_op (opC 𝒮.fam) * (t / L) * longSum t q Cp := by
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ _g : Fin 8, 9 * opC 𝒮.fam ^ 2 *
        (4 * (8 * (5 + 4 * (8 / 𝒮.fam.m_op)) ^ 2) * (2 * opC 𝒮.fam) + opC 𝒮.fam) *
        (t / L) * longSum t q Cp := by
        refine Finset.sum_le_sum fun g _ => ?_
        refine (le_of_eq ?_).trans (C.failed_mask_loss_turn g)
        rw [Fintype.sum_prod_type, Fin.sum_univ_four, sum_bond]
        have h0 : ¬¬((0 : Fin 4) : ℕ) < 2 := by decide
        have h1 : ¬¬((1 : Fin 4) : ℕ) < 2 := by decide
        have h2 : ¬((2 : Fin 4) : ℕ) < 2 := by decide
        have h3 : ¬((3 : Fin 4) : ℕ) < 2 := by decide
        simp only [h0, h1, h2, h3, false_and, and_false, ite_false, Finset.sum_const_zero, zero_add,
          not_false_eq_true, true_and]
        rfl
    _ = _ := by unfold maskC; simp; ring

/-- The assigned fine rows. The rows of `sel` are compared with the squares `Sq` up to an error `e`. -/
theorem fine_rows_ge {d0 : ℝ} (hd0 : 0 < d0) (hd0c : d0 < 𝒮.fam.c0 / 16)
    (hκ : 9 * opC 𝒮.fam ^ 2 / L ≤ d0 / 16) (sel : FineRow m L → Prop) (Sq : FineRow m L → ℝ) {e : ℝ}
    (he : 0 ≤ e)
    (hsel : ∀ f, sel f → NearC Cp (5 * R) (fineTurn m L f.1 f.2.2) ∧
      ¬NearC Cp 1 (fineTurn m L f.1 f.2.2) ∧ Sq f - e ≤ 𝒮.rowF m d0 t τ V q f) :
    d0 / 64 * t ^ 2 * ((Finset.univ.filter fun b : TorusBond (m * L) =>
        (.inl b : Seed m L) ∈ Cp).card : ℝ) +
      (d0 / 32 - maskC 𝒮.fam.m_op (opC 𝒮.fam) / L) * (t * longSum t q Cp) -
      32 * (Cp.card * (2 * (5 * R) + 6 * L + 1) ^ 2) * e ≤
    (∑ f : FineRow m L, if NearC Cp (5 * R) (fineTurn m L f.1 f.2.2) then 𝒮.rowF m d0 t τ V q f else 0) -
      ∑ f : FineRow m L, if sel f then Sq f else 0 := by
  have ht := C.t_pos
  have hR := C.R_ge
  set pay : TorusBond (m * L) → ℝ := fun b => if (.inl b : Seed m L) ∈ Cp then
    d0 / 64 * t ^ 2 + d0 / 32 * t * (if t < torusBondChord M (m * L) q b then
      torusBondChord M (m * L) q b else 0) else 0 with hpay
  have hpay0 : ∀ b, 0 ≤ pay b := fun b => by
    simp only [hpay]
    have := torusBondChord_nonneg M (m * L) q b
    split_ifs <;> positivity
  set P : FineRow m L → ℝ := fun f => if f.1 = 0 ∧ (f.2.1 : ℕ) < 2 then pay (f.2.2, decide (f.2.1 = 1)) else 0
    with hP
  set Lo : FineRow m L → ℝ := fun f => if NearC Cp (5 * R) (fineTurn m L f.1 f.2.2) ∧ ¬(f.2.1 : ℕ) < 2 ∧
    ¬𝒮.fineMask m t q f then 9 * opC 𝒮.fam ^ 2 / L * t * fnorm (𝒮.fineStack m q f) else 0 with hLo
  have hLo0 : ∀ f, 0 ≤ Lo f := fun f => by
    simp only [hLo]; have := fnorm_nonneg (𝒮.fineStack m q f); split_ifs <;> positivity
  -- one row
  have hP_near : ∀ f, P f ≠ 0 → NearC Cp 0 (fineTurn m L f.1 f.2.2) := by
    intro f hf
    simp only [hP, hpay, ne_eq, ite_eq_right_iff, not_forall] at hf
    obtain ⟨⟨h1, _⟩, h3, _⟩ := hf
    rw [h1]
    exact nearC_of_mem h3 (z := f.2.2) (by simp [seedSites, bondEnd1]) le_rfl
  have hrow : ∀ f, P f - Lo f - (if NearC Cp (5 * R) (fineTurn m L f.1 f.2.2) then e else 0) ≤
      (if NearC Cp (5 * R) (fineTurn m L f.1 f.2.2) then 𝒮.rowF m d0 t τ V q f else 0) -
        if sel f then Sq f else 0 := by
    intro f
    by_cases hs : sel f
    · obtain ⟨h1, h2, h3⟩ := hsel f hs
      have hP0 : P f = 0 := by
        by_contra hc
        exact h2 ((hP_near f hc).mono (by norm_num))
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left hs, hP0]
      linarith [hLo0 f]
    · rw [ite_eq_right hs, sub_zero]
      by_cases hn : NearC Cp (5 * R) (fineTurn m L f.1 f.2.2)
      · rw [ite_eq_left hn, ite_eq_left hn]
        obtain ⟨g, i, x⟩ := f
        by_cases hi : (i : ℕ) < 2
        · have hi2 : i = dirIdx (decide (i = 1)) := by
            have : i = 0 ∨ i = 1 := by omega
            rcases this with rfl | rfl <;> decide
          have hpr := C.rowF_direct_ge hd0 hd0c hκ g (decide (i = 1)) x
          rw [← hi2] at hpr
          have hPle : P (g, i, x) ≤ 𝒮.rowF m d0 t τ V q (g, i, x) := by
            simp only [hP, hpay]
            split_ifs with h1 h2 h3 h3
            · obtain ⟨rfl, -⟩ := h1
              have := hpr.2 (by rw [fBond_zero]; exact C.tests.1 _ h2)
              rwa [fBond_zero, ite_eq_left h3] at this
            · obtain ⟨rfl, -⟩ := h1
              have := hpr.2 (by rw [fBond_zero]; exact C.tests.1 _ h2)
              rwa [fBond_zero, ite_eq_right h3] at this
            · exact hpr.1
            · exact hpr.1
          linarith [hLo0 (g, i, x)]
        · have hP0 : P (g, i, x) = 0 := by simp only [hP]; rw [ite_eq_right fun h => hi h.2]
          have h1 := C.rowF_aux_ge d0 (g, i, x) hi
          have h2 : Lo (g, i, x) = if 𝒮.fineMask m t q (g, i, x) then 0 else
              9 * opC 𝒮.fam ^ 2 / L * t * fnorm (𝒮.fineStack m q (g, i, x)) := by
            simp only [hLo]
            by_cases hm : 𝒮.fineMask m t q (g, i, x) <;> simp [hn, hi, hm]
          rw [hP0, h2]; linarith
      · have hP0 : P f = 0 := by
          by_contra hc
          exact hn ((hP_near f hc).mono (by linarith))
        rw [ite_eq_right hn, ite_eq_right hn, hP0]
        linarith [hLo0 f]
  have hsum := Finset.sum_le_sum fun f (_ : f ∈ (Finset.univ : Finset (FineRow m L))) => hrow f
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  -- the payments
  have hsumP : ∑ b, pay b ≤ ∑ f, P f := by
    let φ : TorusBond (m * L) → FineRow m L := fun b => (0, dirIdx b.2, b.1)
    have hφ : Function.Injective φ := by
      rintro ⟨x, b⟩ ⟨x', b'⟩ h
      simp only [φ, Prod.mk.injEq, true_and] at h
      obtain ⟨h1, rfl⟩ := h
      cases b <;> cases b' <;> simp_all [dirIdx]
    refine (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)).trans
      (sum_comp_injective_le hφ (F := P) fun f => ?_)
    · rcases b with ⟨x, b⟩
      cases b <;> simp [hP, φ, dirIdx]
    · simp only [hP]; split_ifs; exacts [hpay0 _, le_rfl]
  have hpaysum : ∑ b, pay b = d0 / 64 * t ^ 2 * ((Finset.univ.filter fun b : TorusBond (m * L) =>
        (.inl b : Seed m L) ∈ Cp).card : ℝ) + d0 / 32 * (t * longSum t q Cp) := by
    have h1 : ∀ b, pay b = (if (.inl b : Seed m L) ∈ Cp then d0 / 64 * t ^ 2 else 0) +
        d0 / 32 * t * (if (.inl b : Seed m L) ∈ Cp ∧ t < torusBondChord M (m * L) q b then
          torusBondChord M (m * L) q b else 0) := by
      intro b
      simp only [hpay]
      by_cases h1 : (.inl b : Seed m L) ∈ Cp <;> simp [h1]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hc : (∑ b : TorusBond (m * L), if (.inl b : Seed m L) ∈ Cp then d0 / 64 * t ^ 2 else 0) =
        d0 / 64 * t ^ 2 * ((Finset.univ.filter fun b : TorusBond (m * L) =>
          (.inl b : Seed m L) ∈ Cp).card : ℝ) := sum_ite_const_any _ _
    rw [hc]
    unfold longSum; ring
  have hcount : ∑ f : FineRow m L, (if NearC Cp (5 * R) (fineTurn m L f.1 f.2.2) then e else 0) ≤
      32 * (Cp.card * (2 * (5 * R) + 6 * L + 1) ^ 2) * e := by
    refine (sum_ite_const_any (fun f : FineRow m L => NearC Cp (5 * R) (fineTurn m L f.1 f.2.2))
      (i₁ := fun _ => Classical.propDecidable _) e).trans_le ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (card_fineRow_near_le (by linarith)) he
  have hloss := C.failed_mask_loss
  have hloss' : maskC 𝒮.fam.m_op (opC 𝒮.fam) * (t / L) * longSum t q Cp =
      maskC 𝒮.fam.m_op (opC 𝒮.fam) / L * (t * longSum t q Cp) := by ring
  rw [hloss'] at hloss
  have hLosum : ∑ f, Lo f ≤ maskC 𝒮.fam.m_op (opC 𝒮.fam) / L * (t * longSum t q Cp) := hloss
  calc _ = ∑ b, pay b - maskC 𝒮.fam.m_op (opC 𝒮.fam) / L * (t * longSum t q Cp) -
        32 * (Cp.card * (2 * (5 * R) + 6 * L + 1) ^ 2) * e := by rw [hpaysum]; ring
    _ ≤ _ := by linarith

end ReserveCtx

end PCMMassGap
