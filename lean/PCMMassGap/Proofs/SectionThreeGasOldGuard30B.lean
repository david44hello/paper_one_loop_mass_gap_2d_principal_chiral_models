-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasOldMean30B
public import PCMMassGap.Proofs.SectionThreeGasOldKer30B
import Mathlib

/-!
# Section 3, the gas of one step: an old error at the fine spins, on the Gaussian guard

* `old_chord`: on the guard `|Z| ≤ c p` neighboring fine spins differ by less than any fixed multiple of `t`.
* `old_direct`: the direct composition bound, with a constant independent of `L` and without a power of `R`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

/-! ### 1. Tools -/

lemma old_near_lift {n : ℕ} [NeZero n] {y y' : TorusSite n} (h : torusSiteDist n y y' ≤ 1) :
    ∃ z : LatticeSite, y' = y + projTorus n z ∧ latNorm z ≤ 1 := by
  by_cases h0 : 0 < torusSiteDist n y y'
  · obtain ⟨a', d, h1, h2⟩ := torus_step h0
    have h3 : a' = y' := by
      have h4 : torusSiteDist n a' y' = 0 := by omega
      unfold torusSiteDist at h4
      exact Prod.ext (zmodDist_eq_zero (Nat.eq_zero_of_add_eq_zero_right h4))
        (zmodDist_eq_zero (Nat.eq_zero_of_add_eq_zero_left h4))
    subst h3
    have hstep : ∀ d, projTorus n (if d then (0, 1) else (1, 0)) = bondStep n d := fun d => by
      cases d <;> simp [projTorus, bondStep, stepX, stepY]
    have hstep' : ∀ d, projTorus n (if d then (0, -1) else (-1, 0)) = -bondStep n d := fun d => by
      cases d <;> simp [projTorus, bondStep, stepX, stepY]
    rcases h2 with h2 | h2
    · exact ⟨if d then (0, 1) else (1, 0), by rw [hstep, h2], by cases d <;> simp [latNorm]⟩
    · exact ⟨if d then (0, -1) else (-1, 0), by rw [hstep', h2]; simp, by cases d <;> simp [latNorm]⟩
  · have h4 : torusSiteDist n y y' = 0 := by omega
    unfold torusSiteDist at h4
    have h3 : y = y' := Prod.ext (zmodDist_eq_zero (Nat.eq_zero_of_add_eq_zero_right h4))
      (zmodDist_eq_zero (Nat.eq_zero_of_add_eq_zero_left h4))
    exact ⟨0, by rw [h3]; ext <;> simp [projTorus], by simp [latNorm]⟩

/-- Smaller parameters. -/
lemma old_sm_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ} {h : (Fin r → ℝ) → F} {S β : ℝ}
    (hh : OldSm h 0 S) (hβ : 1 ≤ β) : OldSm (fun θ => h (β • θ)) 0 (β ^ 8 * S) := by
  let J : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := β • ContinuousLinearMap.id ℝ _
  have hJ : ‖J‖ ≤ β := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun θ => ?_
    change ‖β • θ‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  have h0 : J 0 = 0 := map_zero J
  have hc : ContDiffAt ℝ 8 h (J 0) := by rw [h0]; exact hh.1
  refine ⟨hc.comp 0 J.contDiff.contDiffAt, fun i hi => ?_⟩
  refine (spin_comp_linear J hc hi).trans ?_
  rw [h0]
  have h2 : ‖J‖ ^ i ≤ β ^ 8 := (pow_le_pow_left₀ (norm_nonneg _) hJ i).trans (pow_le_pow_right₀ hβ hi)
  calc ‖iteratedFDeriv ℝ i h 0‖ * ‖J‖ ^ i ≤ S * β ^ 8 := mul_le_mul (hh.2 i hi) h2 (by positivity) hh.nonneg
    _ = _ := mul_comm _ _

/-- Constants do not matter for derivatives of positive order. -/
lemma old_deriv_sub_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {x : E} {k : F} {S : ℝ} (h : OldSm (fun θ => f θ - k) x S) {i : ℕ} (hi : 1 ≤ i)
    (hi8 : i ≤ 8) : ‖iteratedFDeriv ℝ i f x‖ ≤ S := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  have h1 := h.2 (n + 1) hi8
  rw [← norm_iteratedFDeriv_fderiv] at h1 ⊢
  have h2 : fderiv ℝ (fun θ => f θ - k) = fderiv ℝ f := by funext y; exact fderiv_sub_const k
  rwa [h2] at h1

lemma old_contDiff_sub_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {x : E} {k : F} {S : ℝ} (h : OldSm (fun θ => f θ - k) x S) : ContDiffAt ℝ 8 f x := by
  have h1 := h.1.add (contDiffAt_const (c := k))
  simpa using h1

lemma old_moveCfg_smul (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {S : Type*} {r : ℕ}
    (v : Fin r → S → Fin M.dim → ℝ) {β : ℝ} (hβ : β ≠ 0) (θ : Fin r → ℝ) (V : S → M.G) :
    moveCfg M T v θ V = moveCfg M T (fun i Y a => β⁻¹ * v i Y a) (β • θ) V := by
  funext Y
  unfold moveCfg
  congr 2
  funext a
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]; field_simp

lemma old_grp {G : Type*} [Group G] (a b c d v : G) : a * b * v = a * b * c⁻¹ * d⁻¹ * (d * c * v) := by group

lemma old_grp' {G : Type*} [Group G] (a b c d v : G) : a * b * c⁻¹ * d⁻¹ = a * b * v * (d * c * v)⁻¹ := by group

/-- Triangle inequality for the logarithm of a ratio of two fine spins. -/
lemma old_log_split {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l a b z a' b' z' P P' : V}
    {e₁ e₂ e₃ e₄ e₅ e₆ : ℝ} (h₁ : ‖l - (a + z + b - (b' + (a' + z')))‖ ≤ e₁) (h₂ : ‖a + b - P‖ ≤ e₂)
    (h₃ : ‖a' + b' - P'‖ ≤ e₃) (h₄ : ‖z‖ ≤ e₄) (h₅ : ‖z'‖ ≤ e₅) (h₆ : ‖P' - P‖ ≤ e₆) :
    ‖l‖ ≤ e₁ + (e₂ + e₃) + (e₄ + e₅) + e₆ := by
  have h : l = (l - (a + z + b - (b' + (a' + z')))) + ((a + b - P) - (a' + b' - P')) + (z - z') - (P' - P) := by abel
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ ((norm_sub_le _ _).trans (add_le_add h₂ h₃))))
    ((norm_sub_le _ _).trans (add_le_add h₄ h₅)))) h₆)

/-- The crude bound through a common size. -/
lemma old_log_crude {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l a b c d : V} {e S : ℝ}
    (h₁ : ‖l - (a + b - (c + d))‖ ≤ e) (ha : ‖a‖ ≤ S) (hb : ‖b‖ ≤ S) (hc : ‖c‖ ≤ S) (hd : ‖d‖ ≤ S) :
    ‖l‖ ≤ e + 4 * S := by
  have h3 := norm_add_le (l - (a + b - (c + d))) (a + b - (c + d))
  rw [sub_add_cancel] at h3
  have h4 : ‖a + b - (c + d)‖ ≤ S + S + (S + S) := (norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) ((norm_add_le _ _).trans (add_le_add hc hd)))
  linarith

/-- The angle of the prediction from the conditional mean. -/
lemma old_ang_split {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b P : V} {e₁ e₂ e₃ : ℝ}
    (h₁ : ‖a + b - P‖ ≤ e₁) (h₂ : ‖P‖ ≤ e₂) (h₃ : ‖b‖ ≤ e₃) : ‖a‖ ≤ e₁ + e₂ + e₃ := by
  have h : a = (a + b - P) + P - b := by abel
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

/-- Arithmetic of `old_chord`. -/
lemma old_chord_num {κ CE C4 CP Cg c₁ A S R t t' L q : ℝ} (hκ : 0 < κ) (hCE : 0 < CE) (hC4 : 1 ≤ C4) (hL : 0 < L)
    (hCP : 0 ≤ CP) (hCg : 0 ≤ Cg) (hA : 0 < A) (hAR : A ≤ R) (ht : 0 < t) (ht' : 0 < t') (ht'2 : t' ≤ 2 * t)
    (hS : S ^ 2 ≤ A⁻¹ * t) (hq : q = (R ^ 1)⁻¹ * t') (hAκ : 64 * CE * (C4 + 2) / κ ≤ A) (hc : CE * c₁ ≤ κ / 32)
    (hLκ : 2 ^ 13 * CE * CP * Cg / κ ≤ L) :
    C4 * S ^ 2 + (q + q) + (2 * c₁ * t + 2 * c₁ * t) + 2 ^ 8 * CP * Cg / L * t' ≤ κ / (2 * CE) * t := by
  have e1 : C4 * S ^ 2 + (q + q) ≤ κ / (8 * CE) * t := by
    have h8 : q ≤ A⁻¹ * (2 * t) := by
      rw [hq, pow_one]
      exact mul_le_mul (inv_anti₀ hA hAR) ht'2 ht'.le (by positivity)
    have h9 : A⁻¹ * (C4 + 4) ≤ κ / (8 * CE) := by
      rw [inv_mul_le_iff₀ hA]
      rw [div_le_iff₀ hκ] at hAκ
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    calc _ ≤ C4 * (A⁻¹ * t) + (A⁻¹ * (2 * t) + A⁻¹ * (2 * t)) :=
          add_le_add (mul_le_mul_of_nonneg_left hS (by linarith)) (add_le_add h8 h8)
      _ = A⁻¹ * (C4 + 4) * t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h9 ht.le
  have e2 : 2 * c₁ * t + 2 * c₁ * t ≤ κ / (8 * CE) * t := by
    have h4 : 4 * c₁ ≤ κ / (8 * CE) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith
  have e3 : 2 ^ 8 * CP * Cg / L * t' ≤ κ / (8 * CE) * t := by
    rw [div_le_iff₀ hκ] at hLκ
    have h5 : 2 ^ 8 * CP * Cg / L * 2 ≤ κ / (8 * CE) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hL (by positivity)]
      have hX : 0 ≤ CE * CP * Cg := by positivity
      linarith
    calc _ ≤ 2 ^ 8 * CP * Cg / L * (2 * t) := mul_le_mul_of_nonneg_left ht'2 (by positivity)
      _ = 2 ^ 8 * CP * Cg / L * 2 * t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 ht.le
  have e4 : κ / (2 * CE) * t = 4 * (κ / (8 * CE) * t) := by field_simp; ring
  have e5 : 0 ≤ κ / (8 * CE) * t := by positivity
  rw [e4]; linarith

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- The field at the base point, in the growth of `old_P_bounds`. -/
lemma old_field_growth {c : TorusSite m} {w₀ : TorusSite m → OldV M} {Cg : ℝ} (hCg : 0 ≤ Cg) (ht : 0 ≤ 𝒟.t')
    (h0 : w₀ c = 0) (hw : ∀ Y Y', torusSiteDist m c Y ≤ 𝒟.R' / 2 → torusSiteDist m c Y' ≤ 𝒟.R' / 2 →
      ‖w₀ Y - w₀ Y'‖ ≤ Cg * 𝒟.t' * torusSiteDist m Y Y') (Y : TorusSite m) :
    ‖(if torusSiteDist m c Y ≤ 𝒟.R' / 2 then w₀ Y else 0 : OldV M)‖ ≤
      Cg * 𝒟.t' * (1 + (torusSiteDist m c Y : ℝ)) ^ 8 := by
  have hd : (0 : ℝ) ≤ torusSiteDist m c Y := Nat.cast_nonneg _
  split_ifs with h
  · have h1 := hw Y c h (by rw [torusSiteDist_self]; exact Nat.zero_le _)
    rw [h0, sub_zero, torusSiteDist_symm] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc (torusSiteDist m c Y : ℝ) ≤ 1 + torusSiteDist m c Y := by linarith
      _ ≤ _ := le_self_pow₀ (by linarith) (by norm_num)
  · rw [norm_zero]; positivity

/-- Conditional means of the field at neighbors. -/
lemma old_neighbor {K : O4Consts} {CP Cg : ℝ} (hCg : 0 ≤ Cg) (ht : 0 ≤ 𝒟.t')
    (hP : ∀ (u : TorusSite m → OldV M) (x : TorusSite (m * 𝒟.L)) (s : ℝ), 0 ≤ s →
      (∀ Y, ‖u Y‖ ≤ s * (1 + (torusSiteDist m (blockOfFine m 𝒟.L x) Y : ℝ)) ^ 8) → ∀ z : LatticeSite,
        ‖∑ Y, (torusP 𝒟.fam 𝒟.h m (x + projTorus (m * 𝒟.L) z) Y - torusP 𝒟.fam 𝒟.h m x Y) • u Y‖ ≤
          CP / 𝒟.L * (s * (1 + latNorm z) ^ 8)) (hCP : 0 ≤ CP) {c : TorusSite m} {w₀ : TorusSite m → OldV M}
    (h0 : w₀ c = 0) (hw : ∀ Y Y', torusSiteDist m c Y ≤ 𝒟.R' / 2 → torusSiteDist m c Y' ≤ 𝒟.R' / 2 →
      ‖w₀ Y - w₀ Y'‖ ≤ Cg * 𝒟.t' * torusSiteDist m Y Y') {x x' : TorusSite (m * 𝒟.L)}
    (hx : torusSiteDist m c (blockOfFine m 𝒟.L x) ≤ 𝒟.R' / 4) (hxx : torusSiteDist (m * 𝒟.L) x x' ≤ 1) :
    ‖∑ Y, (torusP 𝒟.fam 𝒟.h m x' Y - torusP 𝒟.fam 𝒟.h m x Y) •
      (if torusSiteDist m c Y ≤ 𝒟.R' / 2 then w₀ Y else 0 : OldV M)‖ ≤ 2 ^ 8 * CP * Cg / 𝒟.L * 𝒟.t' := by
  obtain ⟨z, rfl, hz⟩ := old_near_lift hxx
  set c' := blockOfFine m 𝒟.L x with hc'
  have hc2 : torusSiteDist m c c' ≤ 𝒟.R' / 2 := hx.trans (by omega)
  have hcz : ‖w₀ c'‖ ≤ Cg * 𝒟.t' * torusSiteDist m c c' := by
    have h1 := hw c' c hc2 (by rw [torusSiteDist_self]; exact Nat.zero_le _)
    rwa [h0, sub_zero, torusSiteDist_symm] at h1
  have hsum : ∑ Y, (torusP 𝒟.fam 𝒟.h m (x + projTorus (m * 𝒟.L) z) Y - torusP 𝒟.fam 𝒟.h m x Y) •
      (if torusSiteDist m c Y ≤ 𝒟.R' / 2 then w₀ Y else 0 : OldV M) =
      ∑ Y, (torusP 𝒟.fam 𝒟.h m (x + projTorus (m * 𝒟.L) z) Y - torusP 𝒟.fam 𝒟.h m x Y) •
        ((if torusSiteDist m c Y ≤ 𝒟.R' / 2 then w₀ Y else 0 : OldV M) - w₀ c') := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [torusP_row_sum_one, torusP_row_sum_one, sub_self, zero_smul, sub_zero]
  rw [hsum]
  refine (hP (fun Y => (if torusSiteDist m c Y ≤ 𝒟.R' / 2 then w₀ Y else 0 : OldV M) - w₀ c') x (Cg * 𝒟.t')
    (by positivity) (fun Y => ?_) z).trans ?_
  · have hd : (0 : ℝ) ≤ torusSiteDist m c' Y := Nat.cast_nonneg _
    have hp : (torusSiteDist m c' Y : ℝ) ≤ (1 + (torusSiteDist m c' Y : ℝ)) ^ 8 := by
      calc (torusSiteDist m c' Y : ℝ) ≤ 1 + torusSiteDist m c' Y := by linarith
        _ ≤ _ := le_self_pow₀ (by linarith) (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity))
    split_ifs with h
    · have h1 := hw Y c' h hc2
      rwa [torusSiteDist_symm] at h1
    · rw [zero_sub, norm_neg]
      refine hcz.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h2 := torusSiteDist_triangle m c c' Y
      exact_mod_cast (by omega : torusSiteDist m c c' ≤ torusSiteDist m c' Y)
  · have h1 : (1 + latNorm z) ^ 8 ≤ 2 ^ 8 := by
      have h2 : 0 ≤ latNorm z := by unfold latNorm; positivity
      exact pow_le_pow_left₀ (by linarith) (by linarith) 8
    calc CP / 𝒟.L * (Cg * 𝒟.t' * (1 + latNorm z) ^ 8) ≤ CP / 𝒟.L * (Cg * 𝒟.t' * 2 ^ 8) := by gcongr
      _ = _ := by ring

end GasData

/-! ### 2. Neighbors on the guard -/

section Main

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) (d0 σ : ℝ)

include hT

set_option maxHeartbeats 800000 in
/-- **Neighboring fine spins on the guard**, and the size of the angles. -/
theorem old_chord {κ : ℝ} (hκ : 0 < κ) : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (V : TorusConfig M m) (y : TorusSite (m * 𝒟.L)), 𝒟.OldBall m V (blockOfFine m 𝒟.L y) →
      ∀ u (Z : GasData.Field M m 𝒟.L), ‖oldZ Z y‖ ≤ c₁ * 𝒟.p →
        ∑ a, 𝒟.ang m ∅ V u Z y a ^ 2 ≤ (𝒟.R * 𝒟.t / 2) ^ 2 ∧
        ∀ y', torusSiteDist (m * 𝒟.L) y y' ≤ 1 → ‖oldZ Z y'‖ ≤ c₁ * 𝒟.p →
          M.chordDist (𝒟.spins m ∅ V u Z y) (𝒟.spins m ∅ V u Z y') ≤ κ * 𝒟.t := by
  obtain ⟨Cg, hCg, hspins⟩ := old_spins M hM T hT ch K d0 σ
  obtain ⟨CP, hCP, hPb⟩ := old_P_bounds K
  obtain ⟨r4, C4, hr4, hr41, hC4, hfour⟩ := old_exp_four hT
  obtain ⟨CE, hCE, hexp⟩ := old_exp_lip hT
  set c₁ : ℝ := min 1 (κ / (32 * CE)) with hc₁
  have hc0 : 0 < c₁ := by positivity
  have hc1 : c₁ ≤ 1 := min_le_left _ _
  have hcκ : CE * c₁ ≤ κ / 32 := by
    calc CE * c₁ ≤ CE * (κ / (32 * CE)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = κ / 32 := by field_simp
  refine ⟨c₁, hc0, hc1, ?_⟩
  set L₀ : ℕ := ⌈2 ^ 13 * CE * CP * Cg / κ⌉₊ with hL₀
  set A₀ : ℝ := 100 + 4 * CP * Cg + 8 / r4 + 64 * CE * (C4 + 2) / κ + 2 * (C4 + 2) + 2 ^ 11 * CP * Cg with hA₀
  have hF0 := old_facts M hM T ch K d0 σ 50 (fun _ _ => A₀) (fun _ _ => 1) (fun _ _ _ => one_pos) (fun _ => L₀)
  refine (hF0.and (hspins 1)).mono ?_
  rintro 𝒟 ⟨hF, hsp⟩ m _ hm V y hV u Z hZ
  obtain rfl : 𝒟.T = T := hF.nums.T_eq
  have hL := hF.nums.six_le
  have hL0 : (0 : ℝ) < 𝒟.L := by exact_mod_cast (by omega : 0 < 𝒟.L)
  set A : ℝ := max 1 A₀ with hAdef
  have hA0A : A₀ ≤ A := le_max_right _ _
  set R : ℝ := (𝒟.R : ℝ) with hRdef
  have hAR : A ≤ R := hF.nums.A_le_R
  have hAR' : A ≤ (𝒟.R' : ℝ) := hF.nums.A_le_R'
  have q1 : 0 ≤ 4 * CP * Cg := by positivity
  have q2 : 0 ≤ 8 / r4 := by positivity
  have q3 : 0 ≤ 64 * CE * (C4 + 2) / κ := by positivity
  have hA100 : 100 ≤ A := by have := hA0A; rw [hA₀] at this; linarith
  have hR1 : 1 ≤ R := by linarith
  have hR'8 : 100 ≤ 𝒟.R' := by exact_mod_cast hA100.trans hAR'
  have ht := hF.nums.t_pos
  have ht' := hF.nums.t'_pos
  have ht'2 := hF.nums.t'_le
  set c := blockOfFine m 𝒟.L y with hc
  -- one frame around the block of `y`, without directions
  obtain ⟨w₀, a, b, hw0, hwL, hx⟩ := hsp m hm c V hV 0 (by norm_num) (fun i => i.elim0) (fun i => i.elim0) u
  have hmove : ∀ θ : Fin 0 → ℝ, moveCfg M 𝒟.T (fun i : Fin 0 => i.elim0) θ V = V := fun θ => by
    rw [Subsingleton.elim θ 0, moveCfg_zero]
  have hfld : ∀ (θ : Fin 0 → ℝ) Y, 𝒟.oldField m c w₀ (fun i : Fin 0 => i.elim0) θ Y =
      if torusSiteDist m c Y ≤ 𝒟.R' / 2 then w₀ Y else 0 := fun θ Y => by
    simp only [GasData.oldField, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  set g : ℝ := Real.sqrt 𝒟.b⁻¹ with hg
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have hgp : g * 𝒟.p ≤ 2 * 𝒟.t := hF.nums.noise
  have hgZ : ∀ {y'}, ‖oldZ Z y'‖ ≤ c₁ * 𝒟.p → ‖g • oldZ Z y'‖ ≤ 2 * c₁ * 𝒟.t := fun {y'} h => by
    rw [norm_smul, Real.norm_of_nonneg hg0]
    calc g * ‖oldZ Z y'‖ ≤ g * (c₁ * 𝒟.p) := mul_le_mul_of_nonneg_left h hg0
      _ = c₁ * (g * 𝒟.p) := by ring
      _ ≤ c₁ * (2 * 𝒟.t) := mul_le_mul_of_nonneg_left hgp hc0.le
      _ = _ := by ring
  have hRinv : (R ^ 1)⁻¹ * 𝒟.t' ≤ R⁻¹ * (2 * 𝒟.t) := by
    rw [pow_one]; exact mul_le_mul_of_nonneg_left ht'2 (by positivity)
  have hfac : ∀ y', torusSiteDist m c (blockOfFine m 𝒟.L y') ≤ 𝒟.R' / 4 →
      ‖a y' 0‖ ≤ R ^ 20 * 𝒟.t' ∧ ‖b y' 0‖ ≤ R ^ 20 * 𝒟.t' ∧
      (∀ j, 𝒟.ang m ∅ V u Z y' j = (a y' 0 + g • oldZ Z y') j) ∧
      𝒟.spins m ∅ V u Z y' = expG M 𝒟.T (a y' 0 + g • oldZ Z y') * expG M 𝒟.T (b y' 0) * V c ∧
      ‖a y' 0 + b y' 0 - ∑ Y, torusP 𝒟.fam 𝒟.h m y' Y •
        (if torusSiteDist m c Y ≤ 𝒟.R' / 2 then w₀ Y else 0 : OldV M)‖ ≤ (R ^ 1)⁻¹ * 𝒟.t' ∧
      ‖b y' 0 - w₀ (blockOfFine m 𝒟.L y')‖ ≤ 𝒟.t' := by
    intro y' hy'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hx y' hy'
    obtain ⟨h6, h7⟩ := h3.self_of_nhds Z
    simp only [hmove] at h6 h7
    have h8 := h4.norm_le
    simp only [hfld] at h8
    exact ⟨h1.norm_le, h2.norm_le, h6, h7, h8, h5⟩
  have hcy : torusSiteDist m c (blockOfFine m 𝒟.L y) ≤ 𝒟.R' / 4 := by
    rw [← hc, torusSiteDist_self]; exact Nat.zero_le _
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hfac y hcy
  have hgrow := 𝒟.old_field_growth m (by linarith) ht'.le hw0 hwL
  have hPu := (hPb hL 𝒟.fam hF.nums.fam_for 𝒟.h m
    (fun Y => (if torusSiteDist m c Y ≤ 𝒟.R' / 2 then w₀ Y else 0 : OldV M)) y (Cg * 𝒟.t') (by positivity) hgrow).1
  constructor
  · -- the size of the angle at `y`
    have h1 : ‖a y 0‖ ≤ (4 * CP * Cg + 8) * 𝒟.t := by
      have hb0 : ‖b y 0‖ ≤ 𝒟.t' := by
        have h2 := a6
        rwa [← hc, hw0, sub_zero] at h2
      refine (old_ang_split a5 hPu hb0).trans ?_
      have h3 : (R ^ 1)⁻¹ * 𝒟.t' ≤ 𝒟.t' := mul_le_of_le_one_left ht'.le (inv_le_one_of_one_le₀ (one_le_pow₀ hR1))
      have h4 : CP * (Cg * 𝒟.t') ≤ CP * (Cg * (2 * 𝒟.t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht'2 (by linarith)) (by linarith)
      have h6 : 0 ≤ CP * Cg * 𝒟.t := by positivity
      linarith
    have h5 : ‖a y 0 + g • oldZ Z y‖ ≤ 𝒟.R * 𝒟.t / 2 := by
      have h6 : 2 * (4 * CP * Cg + 10) ≤ R := by
        have h7 : 2 * (4 * CP * Cg + 10) ≤ A₀ := by
          rw [hA₀]
          have : 4 * CP * Cg ≤ 2 ^ 11 * CP * Cg := by nlinarith [mul_pos (by linarith : 0 < CP) (by linarith : 0 < Cg)]
          have h8 : 0 ≤ C4 := by linarith
          linarith
        linarith
      have h8 := hgZ hZ
      calc _ ≤ (4 * CP * Cg + 8) * 𝒟.t + 2 * c₁ * 𝒟.t := (norm_add_le _ _).trans (add_le_add h1 h8)
        _ ≤ (4 * CP * Cg + 10) * 𝒟.t := by nlinarith
        _ ≤ R * 𝒟.t / 2 := by nlinarith
    have h9 : ∑ j, 𝒟.ang m ∅ V u Z y j ^ 2 = ‖a y 0 + g • oldZ Z y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ => by rw [a3 j]
    rw [h9]
    exact pow_le_pow_left₀ (norm_nonneg _) h5 2
  · intro y' hyy hZ'
    have hcy' : torusSiteDist m c (blockOfFine m 𝒟.L y') ≤ 𝒟.R' / 4 :=
      (spin_block_dist 1 y y' hyy).trans (by omega)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hfac y' hcy'
    -- the logarithm of the ratio
    set S : ℝ := R ^ 21 * 𝒟.t with hSdef
    have hS0 : 0 < S := by positivity
    have hRS : R ^ 20 * 𝒟.t' + 2 * c₁ * 𝒟.t ≤ S := by
      have h1 : (1 : ℝ) ≤ R ^ 20 := one_le_pow₀ hR1
      calc R ^ 20 * 𝒟.t' + 2 * c₁ * 𝒟.t ≤ R ^ 20 * (2 * 𝒟.t) + 2 * 1 * 𝒟.t := by gcongr
        _ ≤ 4 * (R ^ 20 * 𝒟.t) := by nlinarith
        _ ≤ R * (R ^ 20 * 𝒟.t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = S := by rw [hSdef]; ring
    have hAS : ∀ k : ℕ, k ≤ 50 → A * (R ^ k * 𝒟.t) ≤ 1 := fun k hk => by
      refine le_trans ?_ hF.nums.small
      have := pow_le_pow_right₀ hR1 hk
      gcongr
    have hS4 : S ≤ r4 := by
      have h1 := hAS 21 (by norm_num)
      have h2 : 8 / r4 ≤ A := by
        have : 8 / r4 ≤ A₀ := by rw [hA₀]; nlinarith [mul_pos (by linarith : 0 < CP) (by linarith : 0 < Cg)]
        linarith
      rw [div_le_iff₀ hr4] at h2
      by_contra hcon
      push Not at hcon
      have h3 : A * r4 < A * S := mul_lt_mul_of_pos_left hcon (by linarith)
      linarith
    have hk : ∀ (w : OldV M), ‖w‖ ≤ S → OldSm (fun _ : Fin 0 → ℝ => w) 0 S := fun w hw => (old_sm_const w).mono hw
    have hc₁t : 0 ≤ 2 * c₁ * 𝒟.t := by positivity
    have hR20 : 0 ≤ R ^ 20 * 𝒟.t' := by positivity
    obtain ⟨l, hl1, -, hl2⟩ := hfour (0 : Fin 0 → ℝ) _ _ _ _ S hS0 hS4
      (hk (a y 0 + g • oldZ Z y) ((norm_add_le _ _).trans ((add_le_add a1 (hgZ hZ)).trans hRS)))
      (hk (b y 0) (by linarith)) (hk (b y' 0) (by linarith))
      (hk (a y' 0 + g • oldZ Z y') ((norm_add_le _ _).trans ((add_le_add b1 (hgZ hZ')).trans hRS)))
    have hl3 := hl2.self_of_nhds
    have hl4 := hl1.norm_le
    simp only at hl3 hl4
    have hnb := 𝒟.old_neighbor m (K := K) (CP := CP) (Cg := Cg) (by linarith) ht'.le
      (fun u x s hs hu z => by
        obtain ⟨-, A₁, A₂, h⟩ := hPb hL 𝒟.fam hF.nums.fam_for 𝒟.h m u x s hs hu
        exact (h z).1) (by linarith) hw0 hwL hcy hyy
    have hCPg : 0 ≤ CP * Cg := by positivity
    have hC4κ : 0 ≤ 64 * CE * (C4 + 2) / κ := by positivity
    have hS2 : S ^ 2 ≤ A⁻¹ * 𝒟.t := by
      have h6 := hAS 42 (by norm_num)
      have h7 : S ^ 2 = R ^ 42 * 𝒟.t * 𝒟.t := by rw [hSdef]; ring
      rw [h7]
      refine mul_le_mul_of_nonneg_right ?_ ht.le
      rw [← one_div, le_div_iff₀ (by linarith)]
      linarith
    have hAκ : 64 * CE * (C4 + 2) / κ ≤ A := by
      refine le_trans ?_ hA0A
      rw [hA₀]; linarith
    have hLκ : 2 ^ 13 * CE * CP * Cg / κ ≤ 𝒟.L := (Nat.le_ceil _).trans (Nat.cast_le.mpr hF.L_ge)
    have hP21 : ‖∑ Y, torusP 𝒟.fam 𝒟.h m y' Y • (if torusSiteDist m c Y ≤ 𝒟.R' / 2 then w₀ Y else 0 : OldV M) -
        ∑ Y, torusP 𝒟.fam 𝒟.h m y Y • (if torusSiteDist m c Y ≤ 𝒟.R' / 2 then w₀ Y else 0 : OldV M)‖ ≤
        2 ^ 8 * CP * Cg / 𝒟.L * 𝒟.t' := by
      rw [← Finset.sum_sub_distrib]
      simp only [← sub_smul]
      exact hnb
    have hlen : ‖l 0‖ ≤ κ / (2 * CE) * 𝒟.t :=
      (old_log_split hl4 a5 b5 (hgZ hZ) (hgZ hZ') hP21).trans
        (old_chord_num hκ (by linarith) hC4 hL0 (by linarith) (by linarith) (by linarith) hAR ht ht' ht'2 hS2 rfl hAκ hcκ
          hLκ)
    have hl1' : ‖l 0‖ ≤ 1 := by
      have h2 := old_log_crude hl4 ((norm_add_le _ _).trans ((add_le_add a1 (hgZ hZ)).trans hRS)) (by linarith)
        (by linarith) ((norm_add_le _ _).trans ((add_le_add b1 (hgZ hZ')).trans hRS))
      have h5 := hAS 21 (by norm_num)
      have h6 : 2 * (C4 + 2) ≤ A := by
        refine le_trans ?_ hA0A
        rw [hA₀]; linarith
      have h7 : 2 * (C4 + 2) * S ≤ 1 := (mul_le_mul_of_nonneg_right h6 hS0.le).trans h5
      have h8 : S ≤ 1 := (le_mul_of_one_le_left hS0.le (by linarith)).trans h7
      have h9 : C4 * S ^ 2 ≤ C4 * S := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hS0.le h8) (by linarith)
      have h10 : 0 ≤ C4 * S := by positivity
      calc ‖l 0‖ ≤ C4 * S + 4 * S := h2.trans (add_le_add h9 le_rfl)
        _ ≤ 2 * (C4 + 2) * S := by linarith
        _ ≤ 1 := h7
    have hq : 𝒟.spins m ∅ V u Z y = expG M 𝒟.T (l 0) * 𝒟.spins m ∅ V u Z y' := by
      rw [a4, b4, hl3]; exact old_grp _ _ _ _ _
    have hd := hexp (l 0) 0 hl1' (by rw [norm_zero]; exact zero_le_one)
    rw [old_expG_zero, sub_zero] at hd
    have h1 : M.chordDist (𝒟.spins m ∅ V u Z y) (𝒟.spins m ∅ V u Z y') = M.chordDist (expG M 𝒟.T (l 0)) 1 := by
      have h2 := chordDist_mul_right M (expG M 𝒟.T (l 0)) 1 (𝒟.spins m ∅ V u Z y')
      rw [one_mul] at h2
      rw [hq]; exact h2
    rw [h1]
    refine hd.trans ?_
    calc CE * ‖l 0‖ ≤ CE * (κ / (2 * CE) * 𝒟.t) := mul_le_mul_of_nonneg_left hlen (by linarith)
      _ = κ * 𝒟.t / 2 := by field_simp
      _ ≤ κ * 𝒟.t := by have : 0 < κ * 𝒟.t := by positivity
                        linarith

end Main

end PCMMassGap
