-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumTaylor30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexJet30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsAlong30B
import Mathlib

/-!
# Section 3, the vacuum part: Taylor expansion of a function that is smooth near the origin only

`vacx_taylor_unit`: if `f` has eight bounded derivatives on the unit ball, then the remainder of order `N ≤ 8` of `f (g y)` has
eight derivatives in `y` of size `(g ρ)^N`, for `|y| ≤ ρ`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Filter Classical

/-! ### 1. Symmetry of the derivatives of a function with finitely many derivatives -/

section Symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of order `k` does not change if two directions are exchanged. -/
lemma vacx_deriv_swap (k : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E},
    IsOpen U → ContDiffOn ℝ k f U → ∀ y ∈ U, ∀ (i j : Fin k) (v : Fin k → E),
      iteratedFDeriv ℝ k f y (fun t => v (Equiv.swap i j t)) = iteratedFDeriv ℝ k f y v := by
  induction k with
  | zero => intro F _ _ f U _ _ y _ i; exact i.elim0
  | succ k ih =>
    intro F _ _ f U hU hf y hy i j v
    -- exchange of two directions that are not the first one
    have h1 : ∀ (a b : Fin k) (v : Fin (k + 1) → E),
        iteratedFDeriv ℝ (k + 1) f y (fun t => v (Equiv.swap a.succ b.succ t)) = iteratedFDeriv ℝ (k + 1) f y v := by
      intro a b v
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) y :=
        ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k))
      rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
      have h0 : Equiv.swap a.succ b.succ (0 : Fin (k + 1)) = 0 :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm
      have ht : Fin.tail (fun t => v (Equiv.swap a.succ b.succ t)) = fun t => Fin.tail v (Equiv.swap a b t) := by
        funext t
        exact congrArg v ((Fin.succ_injective k).swap_apply a b t)
      rw [h0, ht, ← fderiv_continuousMultilinear_apply_const_apply hd, ← fderiv_continuousMultilinear_apply_const_apply hd]
      have he : (fun z => iteratedFDeriv ℝ k f z fun t => Fin.tail v (Equiv.swap a b t)) =ᶠ[nhds y]
          fun z => iteratedFDeriv ℝ k f z (Fin.tail v) := by
        filter_upwards [hU.mem_nhds hy] with z hz
        exact ih hU (hf.of_le (by exact_mod_cast Nat.le_succ k)) z hz a b _
      rw [he.fderiv_eq]
    -- exchange of two directions that are not the last one
    have h2 : ∀ (a b : Fin k) (v : Fin (k + 1) → E),
        iteratedFDeriv ℝ (k + 1) f y (fun t => v (Equiv.swap a.castSucc b.castSucc t)) =
          iteratedFDeriv ℝ (k + 1) f y v := by
      intro a b v
      rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right]
      have h0 : Equiv.swap a.castSucc b.castSucc (Fin.last k) = Fin.last k :=
        Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last a).ne' (Fin.castSucc_lt_last b).ne'
      have ht : Fin.init (fun t => v (Equiv.swap a.castSucc b.castSucc t)) = fun t => Fin.init v (Equiv.swap a b t) := by
        funext t
        exact congrArg v ((Fin.castSucc_injective k).swap_apply a b t)
      have hf' : ContDiffOn ℝ k (fun z => fderiv ℝ f z) U :=
        ((contDiffOn_succ_iff_fderiv_of_isOpen hU).mp (by exact_mod_cast hf)).2.2
      rw [h0, ht, ih hU hf' y hy a b]
    -- the general case
    by_cases hij : i = j
    · subst hij; simp
    by_cases hi : i = 0 ∨ j = 0
    · -- one of them is the first direction
      wlog hi0 : i = 0 generalizing i j with H
      · have := H j i (Ne.symm hij) hi.symm (hi.resolve_left hi0)
        rwa [Equiv.swap_comm] at this
      subst hi0
      by_cases hjl : j = Fin.last k
      · rcases Nat.lt_or_ge k 2 with hk | hk
        · -- two directions
          obtain rfl : k = 1 := by
            have : k ≠ 0 := by
              rintro rfl; exact hij (Subsingleton.elim (α := Fin 1) _ _)
            omega
          subst hjl
          have hs : IsSymmSndFDerivAt ℝ f y := (hf.contDiffAt (hU.mem_nhds hy)).isSymmSndFDerivAt (by
            rw [minSmoothness_of_isRCLikeNormedField]; norm_num)
          have e1 : ∀ v : Fin 2 → E, iteratedFDeriv ℝ (1 + 1) f y v = fderiv ℝ (fderiv ℝ f) y (v 0) (v 1) := fun v =>
            iteratedFDeriv_two_apply f y v
          rw [e1, e1]
          exact hs.eq _ _
        · -- a third direction
          let c : Fin (k + 1) := ⟨1, by omega⟩
          have hc0 : c = (⟨0, by omega⟩ : Fin k).succ := rfl
          have hc1 : c = (⟨1, by omega⟩ : Fin k).castSucc := rfl
          have hz : (0 : Fin (k + 1)) = (⟨0, by omega⟩ : Fin k).castSucc := rfl
          have hj' : j = (⟨k - 1, by omega⟩ : Fin k).succ := by
            rw [hjl]; ext; simp; omega
          have hcj : c ≠ j := by rw [hjl]; intro h; have := congrArg Fin.val h; simp [c] at this; omega
          have hc0' : c ≠ 0 := by intro h; have := congrArg Fin.val h; simp [c] at this
          have hsw : ∀ t, Equiv.swap 0 j t = Equiv.swap 0 c (Equiv.swap c j (Equiv.swap 0 c t)) := fun t => by
            have h3 : Equiv.swap (0 : Fin (k + 1)) j = Equiv.swap 0 c * Equiv.swap c j * Equiv.swap 0 c := by
              rw [← Equiv.swap_mul_swap_mul_swap (x := j) (y := c) (z := (0 : Fin (k + 1))) hcj.symm (Ne.symm hij),
                Equiv.swap_comm c 0, Equiv.swap_comm j c]
            rw [h3]; rfl
          simp only [hsw]
          have g1 : ∀ w : Fin (k + 1) → E, iteratedFDeriv ℝ (k + 1) f y (fun t => w (Equiv.swap 0 c t)) =
              iteratedFDeriv ℝ (k + 1) f y w := fun w => by rw [hz, hc1]; exact h2 _ _ w
          have g2 : ∀ w : Fin (k + 1) → E, iteratedFDeriv ℝ (k + 1) f y (fun t => w (Equiv.swap c j t)) =
              iteratedFDeriv ℝ (k + 1) f y w := fun w => by rw [hc0, hj']; exact h1 _ _ w
          rw [g1 fun t => v (Equiv.swap 0 c (Equiv.swap c j t)), g2 fun t => v (Equiv.swap 0 c t), g1 v]
      · obtain ⟨b, rfl⟩ : ∃ b : Fin k, b.castSucc = j := Fin.exists_castSucc_eq.mpr hjl
        have hk : 0 < k := by have := b.2; omega
        have hz : (0 : Fin (k + 1)) = (⟨0, hk⟩ : Fin k).castSucc := rfl
        rw [hz]; exact h2 _ _ v
    · push Not at hi
      obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.mpr hi.1
      obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.mpr hi.2
      exact h1 a b v

/-- **Symmetry.** -/
theorem vacx_deriv_perm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 8 f x) {k : ℕ} (hk : k ≤ 8) (v : Fin k → E) (s : Equiv.Perm (Fin k)) :
    iteratedFDeriv ℝ k f x (fun t => v (s t)) = iteratedFDeriv ℝ k f x v := by
  obtain ⟨U, hUo, hU0, hU⟩ := exists_isOpen_contDiffOn hf
  have hU' : ContDiffOn ℝ k f U := hU.of_le (envv_order hk)
  induction s using Equiv.Perm.swap_induction_on generalizing v with
  | one => rfl
  | swap_mul s i j _ ih =>
    exact (ih fun t => v (Equiv.swap i j t)).trans (vacx_deriv_swap k hUo hU' x hU0 i j v)

end Symm

/-! ### 2. The remainder -/

section Ball

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {K : ℝ}

/-- Eight derivatives of `f` are at most `K` on the open ball of radius two. -/
def BallCap (K : ℝ) (f : E → ℝ) : Prop :=
  ∀ z : E, ‖z‖ < 2 → ContDiffAt ℝ 8 f z ∧ ∀ j : ℕ, j ≤ 8 → ‖iteratedFDeriv ℝ j f z‖ ≤ K

lemma BallCap.nonneg (h : BallCap K f) : 0 ≤ K :=
  (norm_nonneg _).trans ((h 0 (by simp)).2 0 (by norm_num))

lemma BallCap.contDiffOn (h : BallCap K f) : ContDiffOn ℝ 8 f (Metric.ball 0 2) := fun z hz =>
  (h z (mem_ball_zero_iff.mp hz)).1.contDiffWithinAt

/-- Derivatives of the Taylor polynomials. -/
lemma vacx_tayl_deriv_le (h : BallCap K f) {k : ℕ} (hk : k ≤ 8) (j : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ j (tayl k f) z‖ ≤ if j ≤ k then K * ‖z‖ ^ (k - j) else 0 := by
  rw [tayl_eq]
  have h1 := (diagL E k).iteratedFDeriv_comp_right
    ((taylM k f).contDiff.of_le (le_top : ((j : ℕ) : WithTop ℕ∞) ≤ ⊤)) z le_rfl
  change ‖iteratedFDeriv ℝ j ((taylM k f) ∘ (diagL E k)) z‖ ≤ _
  rw [h1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const]
  have h2 := (taylM k f).norm_iteratedFDeriv_le j (diagL E k z)
  rw [Fintype.card_fin] at h2
  have h3 : ‖diagL E k‖ ^ (Finset.univ : Finset (Fin j)).card ≤ 1 := pow_le_one₀ (norm_nonneg _) (diagL_norm k)
  have h4 : ‖diagL E k z‖ ≤ ‖z‖ := ((diagL E k).le_opNorm z).trans
    (mul_le_of_le_one_left (norm_nonneg z) (diagL_norm k))
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h5 : ‖taylM k f‖ ≤ ((k.factorial : ℝ))⁻¹ * K := by
    unfold taylM
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((h 0 (by simp)).2 k hk) (by positivity)
  have hK := h.nonneg
  refine (mul_le_of_le_one_right (norm_nonneg _) h3).trans (h2.trans ?_)
  split_ifs with hjk
  · have h6 : ((k.descFactorial j : ℕ) : ℝ) ≤ k.factorial := by
      exact_mod_cast Nat.le_of_dvd k.factorial_pos (Dvd.intro_left _ (Nat.factorial_mul_descFactorial hjk))
    calc (k.descFactorial j : ℝ) * ‖taylM k f‖ * ‖diagL E k z‖ ^ (k - j)
        ≤ k.factorial * (((k.factorial : ℝ))⁻¹ * K) * ‖z‖ ^ (k - j) :=
          mul_le_mul (mul_le_mul h6 h5 (norm_nonneg _) hkf.le) (pow_le_pow_left₀ (norm_nonneg _) h4 _)
            (by positivity) (by positivity)
      _ = K * ‖z‖ ^ (k - j) := by field_simp
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp

lemma vacx_tayl_deriv_self (h : BallCap K f) {k : ℕ} (hk : k ≤ 8) :
    iteratedFDeriv ℝ k (tayl k f) 0 = iteratedFDeriv ℝ k f 0 := by
  ext v
  rw [tayl_eq, ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
  have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h1 : ∀ s : Equiv.Perm (Fin k), taylM k f (fun i => v (s i)) =
      ((k.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ k f 0 v := fun s => by
    unfold taylM
    rw [smul_apply, smul_eq_mul]
    congr 1
    exact vacx_deriv_perm (h 0 (by simp)).1 hk v s
  rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma vacx_taylR_at (h : BallCap K f) (N : ℕ) {z : E} (hz : ‖z‖ < 2) : ContDiffAt ℝ 8 (taylR N f) z :=
  (h z hz).1.sub ((ContDiff.sum fun k _ => contDiff_tayl k f).of_le le_top).contDiffAt

lemma vacx_taylR_deriv (h : BallCap K f) (N : ℕ) {j : ℕ} (hj : j ≤ 8) {z : E} (hz : ‖z‖ < 2) :
    iteratedFDeriv ℝ j (taylR N f) z =
      iteratedFDeriv ℝ j f z - ∑ k ∈ Finset.range N, iteratedFDeriv ℝ j (tayl k f) z := by
  have h1 : iteratedFDeriv ℝ j (taylR N f) z = iteratedFDeriv ℝ j f z -
      iteratedFDeriv ℝ j (fun z => ∑ k ∈ Finset.range N, tayl k f z) z :=
    iteratedFDeriv_sub_apply ((h z hz).1.of_le (envv_order hj))
      (contDiffAt_nat (ContDiff.sum fun k _ => contDiff_tayl k f) j z)
  rw [h1, iteratedFDeriv_fun_sum_apply fun k _ => contDiffAt_nat (contDiff_tayl k f) j z]

lemma vacx_taylR_deriv_zero (h : BallCap K f) {N j : ℕ} (hN : N ≤ 8) (hj : j < N) :
    iteratedFDeriv ℝ j (taylR N f) 0 = 0 := by
  rw [vacx_taylR_deriv h N (by omega) (by simp), Finset.sum_eq_single j, vacx_tayl_deriv_self h (by omega), sub_self]
  · intro k hk hkj
    have h1 := vacx_tayl_deriv_le h (k := k) (by have := Finset.mem_range.mp hk; omega) j 0
    rw [norm_zero] at h1
    refine norm_le_zero_iff.mp (h1.trans (le_of_eq ?_))
    split_ifs with h2
    · rw [zero_pow (by omega), mul_zero]
    · rfl
  · intro h2; exact absurd (Finset.mem_range.mpr hj) h2

lemma vacx_taylR_deriv_le (h : BallCap K f) {N j : ℕ} (hN : N ≤ 8) (hj : j ≤ 8) {z : E} (hz : ‖z‖ ≤ 1) :
    ‖iteratedFDeriv ℝ j (taylR N f) z‖ ≤ 9 * K := by
  have hK := h.nonneg
  have hz2 : ‖z‖ < 2 := by linarith
  rw [vacx_taylR_deriv h N hj hz2]
  have h1 : ∀ k ∈ Finset.range N, ‖iteratedFDeriv ℝ j (tayl k f) z‖ ≤ K := fun k hk => by
    refine (vacx_tayl_deriv_le h (k := k) (by have := Finset.mem_range.mp hk; omega) j z).trans ?_
    split_ifs
    · exact mul_le_of_le_one_right hK (pow_le_one₀ (norm_nonneg _) hz)
    · exact hK
  calc _ ≤ ‖iteratedFDeriv ℝ j f z‖ + ‖∑ k ∈ Finset.range N, iteratedFDeriv ℝ j (tayl k f) z‖ := norm_sub_le _ _
    _ ≤ K + ∑ k ∈ Finset.range N, K := add_le_add ((h z hz2).2 j hj) ((norm_sum_le _ _).trans (Finset.sum_le_sum h1))
    _ = (1 + N) * K := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ 9 * K := by
        refine mul_le_mul_of_nonneg_right ?_ hK
        have : (N : ℝ) ≤ 8 := by exact_mod_cast hN
        linarith

lemma vacx_taylR_deriv_gain (h : BallCap K f) {N : ℕ} (hN : N ≤ 8) : ∀ i j : ℕ, i + j = N → ∀ z : E, ‖z‖ ≤ 1 →
    ‖iteratedFDeriv ℝ j (taylR N f) z‖ ≤ 9 * K * ‖z‖ ^ i := by
  have hK := h.nonneg
  intro i
  induction i with
  | zero =>
    intro j hj z hz
    rw [pow_zero, mul_one]; exact vacx_taylR_deriv_le h hN (by omega) hz
  | succ i ih =>
    intro j hj z hz
    have h1 : ∀ w ∈ Metric.closedBall (0 : E) ‖z‖, ‖fderiv ℝ (iteratedFDeriv ℝ j (taylR N f)) w‖ ≤ 9 * K * ‖z‖ ^ i := by
      intro w hw
      rw [mem_closedBall_zero_iff] at hw
      rw [norm_fderiv_iteratedFDeriv]
      refine (ih (j + 1) (by omega) w (hw.trans hz)).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw i) (by positivity)
    have h2 := (convex_closedBall (0 : E) ‖z‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun w hw => (vacx_taylR_at h N (z := w) (by
        rw [mem_closedBall_zero_iff] at hw; linarith)).differentiableAt_iteratedFDeriv (by exact_mod_cast (by omega : j < 8))) h1
      (Metric.mem_closedBall_self (norm_nonneg z)) (mem_closedBall_zero_iff.mpr le_rfl)
    rw [vacx_taylR_deriv_zero h hN (by omega), sub_zero, sub_zero] at h2
    calc _ ≤ 9 * K * ‖z‖ ^ i * ‖z‖ := h2
      _ = _ := by ring

/-- The remainder on the unit ball. -/
theorem vacx_taylor_unit (h : BallCap K f) {N : ℕ} (hN : N ≤ 8) {g ρ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hρ : 1 ≤ ρ)
    (hgρ : g * ρ ≤ 1) {D : Set E} (hD : ∀ y ∈ D, ‖y‖ ≤ ρ) :
    JetLe D (9 * K * (g ^ N * ρ ^ N)) fun y => f (g • y) - ∑ k ∈ Finset.range N, g ^ k * tayl k f y := by
  have hK := h.nonneg
  have hfun : (fun y => f (g • y) - ∑ k ∈ Finset.range N, g ^ k * tayl k f y) = fun y => taylR N f (g • y) := by
    funext y; unfold taylR; simp only [tayl_smul]
  rw [hfun]
  intro y hy
  have hy1 := hD y hy
  have hgy : ‖g • y‖ ≤ g * ρ := by
    rw [norm_smul, Real.norm_of_nonneg hg.le]; exact mul_le_mul_of_nonneg_left hy1 hg.le
  have hgy2 : ‖g • y‖ < 2 := by linarith
  have hc := vacx_taylR_at h N hgy2
  refine ⟨hc.comp y (contDiff_const_smul g).contDiffAt, fun j hj => ?_⟩
  have hder : ‖iteratedFDeriv ℝ j (fun y => taylR N f (g • y)) y‖ ≤ g ^ j * ‖iteratedFDeriv ℝ j (taylR N f) (g • y)‖ := by
    have h1 := spin_comp_linear (g • ContinuousLinearMap.id ℝ E) (x := y) (g := taylR N f) hc hj
    refine h1.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ j) (norm_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ hg.le fun v => ?_
    change ‖g • v‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hg.le]
  refine hder.trans ?_
  rcases le_or_gt j N with hjN | hjN
  · have h1 := vacx_taylR_deriv_gain h hN (N - j) j (by omega) (g • y) (hgy.trans hgρ)
    have h2 : ρ ^ (N - j) ≤ ρ ^ N := pow_le_pow_right₀ hρ (by omega)
    calc g ^ j * ‖iteratedFDeriv ℝ j (taylR N f) (g • y)‖ ≤ g ^ j * (9 * K * (g * ρ) ^ (N - j)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hgy _) (by positivity))) (by positivity)
      _ = 9 * K * ((g ^ j * g ^ (N - j)) * ρ ^ (N - j)) := by rw [mul_pow]; ring
      _ = 9 * K * (g ^ N * ρ ^ (N - j)) := by rw [← pow_add]; congr 3; omega
      _ ≤ _ := by gcongr
  · have h1 := vacx_taylR_deriv_le h hN hj (z := g • y) (hgy.trans hgρ)
    have h2 : g ^ j ≤ g ^ N := pow_le_pow_of_le_one hg.le hg1 hjN.le
    have h3 : (1 : ℝ) ≤ ρ ^ N := one_le_pow₀ hρ
    calc g ^ j * ‖iteratedFDeriv ℝ j (taylR N f) (g • y)‖ ≤ g ^ N * (9 * K) :=
          mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ ≤ g ^ N * (9 * K) * ρ ^ N := le_mul_of_one_le_right (by positivity) h3
      _ = _ := by ring

end Ball

end PCMMassGap
