-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.TransverseBoundAxis

/-!
# Extraction of one spatial direction at a fixed total frequency

The potentials are `ψ cos (κ · z) / |κ|` and `ψ sin (κ · z) / |κ|` with one frequency `κ = 2π q e_μ`
along the coordinate direction `μ`. The combination `cos κ · d_S η_sin - sin κ · d_S η_cos` is the
endpoint average of `ψ` times the multiplier of the centered difference, in direction `μ` only. This is
the odd part of TeX lines 351 to 361, and one frequency per direction is enough. It gives the
second moment of the field `e_μ ψ² φ_n · A` from those of `d_S η ψ φ_{n ± κ} · A`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- The frequency `q e_μ`. -/
def carr (q : ℕ) (μ : Fin 2) : ℤ × ℤ := if μ = 0 then ((q : ℤ), 0) else (0, (q : ℤ))

lemma norm2Pi_carr (q : ℕ) (μ : Fin 2) : norm2Pi (carr q μ) = 2 * Real.pi * q := by
  unfold norm2Pi carr
  split_ifs <;> simp

lemma tbK_carr (q : ℕ) (μ ν : Fin 2) : tbK (carr q μ) ν = if ν = μ then (q : ℝ) else 0 := by
  unfold tbK carr
  fin_cases μ <;> fin_cases ν <;> simp

/-- The odd part of the gradients of the two potentials. -/
lemma odd_part {S : ℕ} (hS : (S : ℝ) ≠ 0) (m : ℕ) (r : ℝ) (q : ℕ) (μ ν : Fin 2) (x y : ℝ) :
    tbMode false (carr q μ) x y * tbCd S (TBCell.ang m r (carr q μ) true) ν x y -
        tbMode true (carr q μ) x y * tbCd S (TBCell.ang m r (carr q μ) false) ν x y =
      if ν = μ then r * (2 * S * Real.sin (Real.pi * q / S)) * tbAv S (tbPsi m) ν x y else 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := tbArg_half hS (carr q μ) x y
  have hk := tbK_carr q μ
  unfold tbCd tbAv TBCell.ang tbMode
  fin_cases ν
  · simp only [Fin.zero_eta, ite_true, Bool.false_eq_true, ite_false, h1, h2, hk, Real.sin_add,
      Real.sin_sub, Real.cos_add, Real.cos_sub]
    split_ifs with h
    · have := Real.sin_sq_add_cos_sq (tbArg (carr q μ) x y)
      linear_combination (r * S * Real.sin (Real.pi * q / S) *
        (tbPsi m (x + (2 * (S : ℝ))⁻¹) y + tbPsi m (x - (2 * (S : ℝ))⁻¹) y)) * this
    · simp; ring
  · simp only [Fin.mk_one, one_ne_zero, ite_true, Bool.false_eq_true, ite_false, h3, h4, hk, Real.sin_add,
      Real.sin_sub, Real.cos_add, Real.cos_sub]
    split_ifs with h
    · have := Real.sin_sq_add_cos_sq (tbArg (carr q μ) x y)
      linear_combination (r * S * Real.sin (Real.pi * q / S) *
        (tbPsi m x (y + (2 * (S : ℝ))⁻¹) + tbPsi m x (y - (2 * (S : ℝ))⁻¹))) * this
    · simp; ring

/-- Products of the carrier modes with a mode. -/
lemma mode_carrier (n k : ℤ × ℤ) (x y : ℝ) :
    tbMode false k x y * tbMode false n x y = 1 / 2 * (tbMode false (n + k) x y + tbMode false (n + -k) x y) ∧
    tbMode false k x y * tbMode true n x y = 1 / 2 * (tbMode true (n + k) x y + tbMode true (n + -k) x y) ∧
    tbMode true k x y * tbMode false n x y = 1 / 2 * (tbMode true (n + k) x y - tbMode true (n + -k) x y) ∧
    tbMode true k x y * tbMode true n x y = 1 / 2 * (tbMode false (n + -k) x y - tbMode false (n + k) x y) := by
  simp only [tbMode, Bool.false_eq_true, ite_false, ite_true, tbArg_add_left, tbArg_neg_left, Real.cos_add,
    Real.sin_add, Real.cos_neg, Real.sin_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

namespace TBCell

variable {M : PCMGroupRep} (X : TBCell M)

/-- Four term inequality for second moments of currents. -/
lemma J_four_le (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (g₁ g₂ g₃ g₄ : Fin 2 → ℝ → ℝ → ℝ)
    (s₁ s₂ s₃ s₄ : ℝ) (h₁ : s₁ ^ 2 = 1 / 4) (h₂ : s₂ ^ 2 = 1 / 4) (h₃ : s₃ ^ 2 = 1 / 4) (h₄ : s₄ ^ 2 = 1 / 4) :
    ∫ p, X.J A (fun μ x z => s₁ * g₁ μ x z + s₂ * g₂ μ x z + (s₃ * g₃ μ x z + s₄ * g₄ μ x z)) p ^ 2 ∂X.mu ≤
      (∫ p, X.J A g₁ p ^ 2 ∂X.mu) + (∫ p, X.J A g₂ p ^ 2 ∂X.mu) +
        ((∫ p, X.J A g₃ p ^ 2 ∂X.mu) + ∫ p, X.J A g₄ p ^ 2 ∂X.mu) := by
  have i1 := X.int_J_sq A g₁
  have i2 := X.int_J_sq A g₂
  have i3 := X.int_J_sq A g₃
  have i4 := X.int_J_sq A g₄
  have i12 : Integrable (fun p => X.J A g₁ p ^ 2 + X.J A g₂ p ^ 2) X.mu := i1.add i2
  have i34 : Integrable (fun p => X.J A g₃ p ^ 2 + X.J A g₄ p ^ 2) X.mu := i3.add i4
  rw [← integral_add i1 i2, ← integral_add i3 i4, ← integral_add i12 i34]
  refine integral_mono (X.int_J_sq A _) (i12.add i34) fun p => ?_
  change _ ≤ X.J A g₁ p ^ 2 + X.J A g₂ p ^ 2 + (X.J A g₃ p ^ 2 + X.J A g₄ p ^ 2)
  rw [X.J_add A (fun μ x z => s₁ * g₁ μ x z + s₂ * g₂ μ x z) (fun μ x z => s₃ * g₃ μ x z + s₄ * g₄ μ x z),
    X.J_add A (fun μ x z => s₁ * g₁ μ x z) (fun μ x z => s₂ * g₂ μ x z),
    X.J_add A (fun μ x z => s₃ * g₃ μ x z) (fun μ x z => s₄ * g₄ μ x z),
    X.J_smul, X.J_smul, X.J_smul, X.J_smul]
  set a := X.J A g₁ p; set b := X.J A g₂ p; set c := X.J A g₃ p; set d := X.J A g₄ p
  have k1 : (s₁ * a) ^ 2 = 1 / 4 * a ^ 2 := by rw [mul_pow, h₁]
  have k2 : (s₂ * b) ^ 2 = 1 / 4 * b ^ 2 := by rw [mul_pow, h₂]
  have k3 : (s₃ * c) ^ 2 = 1 / 4 * c ^ 2 := by rw [mul_pow, h₃]
  have k4 : (s₄ * d) ^ 2 = 1 / 4 * d ^ 2 := by rw [mul_pow, h₄]
  nlinarith [sq_nonneg (s₁ * a - s₂ * b), sq_nonneg (s₁ * a - s₃ * c), sq_nonneg (s₁ * a - s₄ * d),
    sq_nonneg (s₂ * b - s₃ * c), sq_nonneg (s₂ * b - s₄ * d), sq_nonneg (s₃ * c - s₄ * d)]

/-- The amplitude `1 / |κ|` of the potentials. -/
noncomputable def amp (q : ℕ) (μ : Fin 2) : ℝ := (norm2Pi (carr q μ))⁻¹

/-- The gradient of the potential with phase `σ`. -/
noncomputable def grd (m q : ℕ) (μ : Fin 2) (σ : Bool) : Fin 2 → ℝ → ℝ → ℝ :=
  tbCd X.S (ang m (amp q μ) (carr q μ) σ)

/-- A scalar function placed in the spatial direction `μ`. -/
def inDir (μ : Fin 2) (g : ℝ → ℝ → ℝ) (ν : Fin 2) (x y : ℝ) : ℝ := if ν = μ then g x y else 0

/-- The multiplier of the odd part. -/
noncomputable def mlt (q : ℕ) (μ : Fin 2) : ℝ := amp q μ * (2 * X.S * Real.sin (Real.pi * q / X.S))

lemma half_le_mlt {q : ℕ} (hq : 1 ≤ q) (hqS : 2 * (q : ℝ) ≤ X.S) (μ : Fin 2) : 1 / 2 ≤ X.mlt q μ := by
  have hS := X.S_real_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hpi := Real.pi_pos
  have h1 : 2 / Real.pi * (Real.pi * q / X.S) ≤ Real.sin (Real.pi * q / X.S) := by
    refine Real.mul_le_sin (by positivity) ?_
    rw [div_le_div_iff₀ hS (by norm_num)]
    nlinarith
  have h2 : 2 / Real.pi * (Real.pi * q / X.S) = 2 * q / X.S := by field_simp
  rw [h2] at h1
  unfold mlt amp
  rw [norm2Pi_carr, inv_mul_eq_div, div_le_div_iff₀ (by norm_num) (by positivity)]
  have h3 : 4 * (q : ℝ) ≤ 2 * X.S * Real.sin (Real.pi * q / X.S) := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (X.S : ℝ))
    refine le_trans (le_of_eq ?_) this
    field_simp; norm_num
  have h4 := Real.pi_lt_d2
  nlinarith

/-- The odd part times `ψ` and a mode. -/
lemma pw_odd_le (m q : ℕ) (μ : Fin 2) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (n : ℤ × ℤ) :
    X.pw A (inDir μ fun x z => X.mlt q μ * tbAv X.S (tbPsi m) μ x z * tbPsi m x z) n ≤
      ∑ σ : Bool, (X.pw A (fun ν x z => X.grd m q μ σ ν x z * tbPsi m x z) (n + carr q μ) +
        X.pw A (fun ν x z => X.grd m q μ σ ν x z * tbPsi m x z) (n + -carr q μ)) := by
  set k := carr q μ with hk
  set G : Bool → Fin 2 → ℝ → ℝ → ℝ := fun σ ν x z => X.grd m q μ σ ν x z * tbPsi m x z with hG
  have hodd : ∀ ν x z, inDir μ (fun x z => X.mlt q μ * tbAv X.S (tbPsi m) μ x z * tbPsi m x z) ν x z =
      tbMode false k x z * G true ν x z - tbMode true k x z * G false ν x z := by
    intro ν x z
    have h := odd_part X.S_ne m (amp q μ) q μ ν x z
    have e : tbMode false k x z * G true ν x z - tbMode true k x z * G false ν x z =
        (tbMode false k x z * tbCd X.S (ang m (amp q μ) k true) ν x z -
          tbMode true k x z * tbCd X.S (ang m (amp q μ) k false) ν x z) * tbPsi m x z := by
      rw [hG]; dsimp only [grd]; ring
    rw [e, hk, h]
    unfold inDir mlt
    split_ifs with hν
    · subst hν; rfl
    · ring
  have hc : ∫ p, X.J A (fun ν x z => inDir μ (fun x z => X.mlt q μ * tbAv X.S (tbPsi m) μ x z *
        tbPsi m x z) ν x z * tbMode false n x z) p ^ 2 ∂X.mu ≤
      (∫ p, X.J A (fun ν x z => G true ν x z * tbMode false (n + k) x z) p ^ 2 ∂X.mu) +
      (∫ p, X.J A (fun ν x z => G true ν x z * tbMode false (n + -k) x z) p ^ 2 ∂X.mu) +
      ((∫ p, X.J A (fun ν x z => G false ν x z * tbMode true (n + k) x z) p ^ 2 ∂X.mu) +
        ∫ p, X.J A (fun ν x z => G false ν x z * tbMode true (n + -k) x z) p ^ 2 ∂X.mu) := by
    have h := X.J_four_le A (fun ν x z => G true ν x z * tbMode false (n + k) x z)
      (fun ν x z => G true ν x z * tbMode false (n + -k) x z)
      (fun ν x z => G false ν x z * tbMode true (n + k) x z)
      (fun ν x z => G false ν x z * tbMode true (n + -k) x z) (1 / 2) (1 / 2) (-(1 / 2)) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine le_trans (le_of_eq ?_) h
    congr 1; funext p; congr 2; funext ν x z
    obtain ⟨h1, _, h3, _⟩ := mode_carrier n k x z
    rw [hodd]
    linear_combination (G true ν x z) * h1 - (G false ν x z) * h3
  have hs : ∫ p, X.J A (fun ν x z => inDir μ (fun x z => X.mlt q μ * tbAv X.S (tbPsi m) μ x z *
        tbPsi m x z) ν x z * tbMode true n x z) p ^ 2 ∂X.mu ≤
      (∫ p, X.J A (fun ν x z => G true ν x z * tbMode true (n + k) x z) p ^ 2 ∂X.mu) +
      (∫ p, X.J A (fun ν x z => G true ν x z * tbMode true (n + -k) x z) p ^ 2 ∂X.mu) +
      ((∫ p, X.J A (fun ν x z => G false ν x z * tbMode false (n + k) x z) p ^ 2 ∂X.mu) +
        ∫ p, X.J A (fun ν x z => G false ν x z * tbMode false (n + -k) x z) p ^ 2 ∂X.mu) := by
    have h := X.J_four_le A (fun ν x z => G true ν x z * tbMode true (n + k) x z)
      (fun ν x z => G true ν x z * tbMode true (n + -k) x z)
      (fun ν x z => G false ν x z * tbMode false (n + k) x z)
      (fun ν x z => G false ν x z * tbMode false (n + -k) x z) (1 / 2) (1 / 2) (1 / 2) (-(1 / 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine le_trans (le_of_eq ?_) h
    congr 1; funext p; congr 2; funext ν x z
    obtain ⟨_, h2, _, h4⟩ := mode_carrier n k x z
    rw [hodd]
    linear_combination (G true ν x z) * h2 - (G false ν x z) * h4
  have e : ∀ (g : Fin 2 → ℝ → ℝ → ℝ) (N : ℤ × ℤ), X.pw A g N =
      (∫ p, X.J A (fun ν x z => g ν x z * tbMode true N x z) p ^ 2 ∂X.mu) +
        ∫ p, X.J A (fun ν x z => g ν x z * tbMode false N x z) p ^ 2 ∂X.mu := by
    intro g N; unfold pw; rw [Fintype.sum_bool]
  rw [Fintype.sum_bool]
  change _ ≤ (X.pw A (G true) (n + k) + X.pw A (G true) (n + -k)) +
    (X.pw A (G false) (n + k) + X.pw A (G false) (n + -k))
  simp only [e]
  linarith

/-- The endpoint average of the cutoff is close to the cutoff. -/
lemma abs_avPsi_sub_le {m : ℕ} {Mc : ℝ} (hm : 9 * (m : ℝ) ≤ Mc) (μ : Fin 2) (x y : ℝ) :
    |tbAv X.S (tbPsi m) μ x y - tbPsi m x y| ≤ 4 * (Mc ^ 2 / (X.S : ℝ) ^ 2) := by
  have hS := X.S_real_pos
  have hexp : tbPsi m = fun x y => ∑ j ∈ tbIdx m, tbCoef m j * tbMode false (0 + tbShift m j) x y := by
    funext x y
    have h := tbPsi_mul_tbMode m false 0 x y
    have h0 : tbMode false 0 x y = 1 := by simp [tbMode, tbArg]
    rw [h0, mul_one] at h; exact h
  have h1 : tbAv X.S (tbPsi m) μ x y - tbPsi m x y = ∑ j ∈ tbIdx m,
      tbCoef m j * ((Real.cos (Real.pi * tbK (0 + tbShift m j) μ / X.S) - 1) *
        tbMode false (0 + tbShift m j) x y) := by
    rw [hexp, tbAv_sum]
    dsimp only
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [tbAv_mode X.S_ne]; ring
  rw [h1]
  have h2 : ∀ j ∈ tbIdx m, |tbCoef m j * ((Real.cos (Real.pi * tbK (0 + tbShift m j) μ / X.S) - 1) *
      tbMode false (0 + tbShift m j) x y)| ≤ |tbCoef m j| * (Mc ^ 2 / (X.S : ℝ) ^ 2) := by
    intro j hj
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have a1 := abs_av_mult_le hS (0 + tbShift m j) μ
    have a2 : norm2Pi (0 + tbShift m j) ≤ Mc := by
      rw [zero_add]; exact (norm2Pi_tbShift_le m hj).trans hm
    have a3 := pow_le_pow_left₀ (norm2Pi_nonneg _) a2 2
    calc _ ≤ (norm2Pi (0 + tbShift m j) ^ 2 / (X.S : ℝ) ^ 2) * 1 :=
          mul_le_mul a1 (abs_tbMode_le_one _ _ _ _) (abs_nonneg _) (by positivity)
      _ ≤ _ := by rw [mul_one]; exact div_le_div_of_nonneg_right a3 (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h2).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_abs_tbCoef_le m) (by positivity)

/-- The field `e_μ ψ² φ_n` from the gradients of the potentials at the frequencies `n ± κ`. -/
theorem pw_target_le {m q : ℕ} {Mc : ℝ} (hm : 9 * (m : ℝ) ≤ Mc) (hq : 1 ≤ q)
    (hqS : 2 * (q : ℝ) ≤ X.S) (μ : Fin 2) {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hA : A ∈ X.lie) (n : ℤ × ℤ) :
    X.pw A (inDir μ fun x z => tbPsi m x z ^ 2) n ≤
      8 * ∑ σ : Bool, (X.pw A (fun ν x z => X.grd m q μ σ ν x z * tbPsi m x z) (n + carr q μ) +
        X.pw A (fun ν x z => X.grd m q μ σ ν x z * tbPsi m x z) (n + -carr q μ)) +
      2 * (640 * (X.h + 1) * X.Q ^ 2 * (X.S : ℝ) ^ 2 * (nrm A * (4 * (Mc ^ 2 / (X.S : ℝ) ^ 2))) ^ 2) := by
  have hs0 := X.half_le_mlt hq hqS μ
  set s := X.mlt q μ with hs
  have hspos : 0 < s := by linarith
  set g1 : Fin 2 → ℝ → ℝ → ℝ := inDir μ fun x z => s * tbAv X.S (tbPsi m) μ x z * tbPsi m x z with hg1
  set g2 : Fin 2 → ℝ → ℝ → ℝ := inDir μ fun x z =>
    (tbAv X.S (tbPsi m) μ x z - tbPsi m x z) * tbPsi m x z with hg2
  have h1 : ∀ σ, ∫ p, X.J A (fun ν x z => inDir μ (fun x z => tbPsi m x z ^ 2) ν x z * tbMode σ n x z) p ^ 2
      ∂X.mu ≤ 8 * (∫ p, X.J A (fun ν x z => g1 ν x z * tbMode σ n x z) p ^ 2 ∂X.mu) +
        2 * ∫ p, X.J A (fun ν x z => g2 ν x z * tbMode σ n x z) p ^ 2 ∂X.mu := by
    intro σ
    have i1 := X.int_J_sq A (fun ν x z => g1 ν x z * tbMode σ n x z)
    have i2 := X.int_J_sq A (fun ν x z => g2 ν x z * tbMode σ n x z)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 8) (i2.const_mul 2)]
    refine integral_mono (X.int_J_sq A _) ((i1.const_mul 8).add (i2.const_mul 2)) fun p => ?_
    change _ ≤ 8 * _ + 2 * _
    have e : (fun ν x z => inDir μ (fun x z => tbPsi m x z ^ 2) ν x z * tbMode σ n x z) = fun ν x z =>
        s⁻¹ * (g1 ν x z * tbMode σ n x z) - g2 ν x z * tbMode σ n x z := by
      funext ν x z
      rw [hg1, hg2]; unfold inDir
      split_ifs
      · field_simp; ring
      · ring
    dsimp only
    rw [e, X.J_sub A (fun ν x z => s⁻¹ * (g1 ν x z * tbMode σ n x z)), X.J_smul]
    set a := X.J A (fun ν x z => g1 ν x z * tbMode σ n x z) p
    set b := X.J A (fun ν x z => g2 ν x z * tbMode σ n x z) p
    have hinv : s⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hspos (by norm_num)]; linarith
    have hinv2 : (s⁻¹ * a) ^ 2 ≤ 4 * a ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by
        have := pow_le_pow_left₀ (inv_nonneg.mpr hspos.le) hinv 2; linarith) (sq_nonneg a)
    nlinarith [sq_nonneg (s⁻¹ * a + b)]
  have h2 : X.pw A (inDir μ fun x z => tbPsi m x z ^ 2) n ≤ 8 * X.pw A g1 n + 2 * X.pw A g2 n := by
    unfold pw
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have := h1 true; have := h1 false; linarith
  refine h2.trans (add_le_add (mul_le_mul_of_nonneg_left (X.pw_odd_le m q μ A n) (by norm_num))
    (mul_le_mul_of_nonneg_left (X.pw_crude hA (fun ν x z => ?_) n) (by norm_num)))
  rw [hg2]; unfold inDir
  split_ifs
  · have hp := tbPsi_nonneg_le_one m x z
    rw [abs_mul, abs_of_nonneg hp.1]
    calc _ ≤ 4 * (Mc ^ 2 / (X.S : ℝ) ^ 2) * 1 :=
          mul_le_mul (X.abs_avPsi_sub_le hm μ x z) hp.2 hp.1 (by positivity)
      _ = _ := mul_one _
  · rw [abs_zero]; positivity

/-- The weighted sum over the total frequencies, for one colour and one spatial direction. -/
theorem extract_sum_le {m q : ℕ} {Mc H K κ : ℝ} (P : X.Par m Mc H K κ) (hq : 1 ≤ q)
    (hqS : 2 * (q : ℝ) ≤ X.S) (hq13 : 2 * Real.pi * (q : ℝ) ≤ 13 * Mc) {K₁ : ℝ} (hK₁ : 1 ≤ K₁)
    (hK₁K : K₁ ≤ K) (hK₁H : K₁ + 13 * Mc ≤ H) (μ : Fin 2)
    {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hA : A ∈ X.lie) :
    ∑ n ∈ intFreqDisk2Pi K₁, (Mc + norm2Pi n)⁻¹ ^ 2 * X.pw A (inDir μ fun x z => tbPsi m x z ^ 2) n ≤
      9408 * ∑ σ : Bool, ∑ i : Idx K, ∫ p, X.J A
          (fun ν x z => X.grd m q μ σ ν x z * phi m Mc H K i x z) p ^ 2 ∂X.mu +
        40960 * (X.h + 1) ^ 2 * X.Q ^ 2 * nrm A ^ 2 * Mc ^ 4 / (X.S : ℝ) ^ 2 := by
  have hM := P.hM
  have hH0 := P.H0
  have hK0 : 0 ≤ K := zero_le_one.trans P.K1
  have hK₁0 : 0 ≤ K₁ := by linarith
  have hS := X.S_real_pos
  have hh := X.hh
  have hHK := P.hHK
  have hcar : norm2Pi (carr q μ) ≤ 13 * Mc := by rw [norm2Pi_carr]; exact hq13
  set G : Bool → Fin 2 → ℝ → ℝ → ℝ := fun σ ν x z => X.grd m q μ σ ν x z * tbPsi m x z with hG
  set E : ℝ := 2 * (640 * (X.h + 1) * X.Q ^ 2 * (X.S : ℝ) ^ 2 *
    (nrm A * (4 * (Mc ^ 2 / (X.S : ℝ) ^ 2))) ^ 2) with hE
  have hE0 : 0 ≤ E := by have := X.Q_pos; positivity
  -- the comparison of the weights
  have hw : ∀ (n s : ℤ × ℤ), norm2Pi n ≤ K₁ → norm2Pi s ≤ 13 * Mc →
      (Mc + norm2Pi n)⁻¹ ^ 2 ≤ 588 * tbW Mc H (n + s) ∧ n + s ∈ intFreqDisk2Pi K := by
    intro n s hn hs
    have h0 := norm2Pi_nonneg n
    have h1 := norm2Pi_nonneg (n + s)
    have h2 := norm2Pi_add_le' n s
    have h3 : norm2Pi (n + s) ≤ H := h2.trans (by linarith)
    refine ⟨?_, (mem_disk_iff hK0).mpr (h3.trans hHK)⟩
    have h4 := inv_sq_le_tbW hM hH0 h3
    have h5 : (Mc + norm2Pi n)⁻¹ ≤ 14 * (Mc + norm2Pi (n + s))⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have h6 := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith : 0 ≤ Mc + norm2Pi n)) h5 2
    rw [mul_pow] at h6
    linarith
  have hshift : ∀ (σ : Bool) (s : ℤ × ℤ), norm2Pi s ≤ 13 * Mc →
      ∑ n ∈ intFreqDisk2Pi K₁, (Mc + norm2Pi n)⁻¹ ^ 2 * X.pw A (G σ) (n + s) ≤
        588 * ∑ N ∈ intFreqDisk2Pi K, tbW Mc H N * X.pw A (G σ) N := by
    intro σ s hs
    have h1 : ∀ n ∈ intFreqDisk2Pi K₁, (Mc + norm2Pi n)⁻¹ ^ 2 * X.pw A (G σ) (n + s) ≤
        588 * (tbW Mc H (n + s) * X.pw A (G σ) (n + s)) := fun n hn => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw n s ((mem_disk_iff hK₁0).mp hn) hs).1 (X.pw_nonneg _ _ _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hinj : Set.InjOn (fun N : ℤ × ℤ => N + s) (intFreqDisk2Pi K₁ : Set (ℤ × ℤ)) :=
      fun a _ b _ h => add_right_cancel h
    rw [← Finset.sum_image (f := fun N => tbW Mc H N * X.pw A (G σ) N) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun N _ _ =>
      mul_nonneg (tbW_pos hM N).le (X.pw_nonneg _ _ _)
    intro N hN
    obtain ⟨N', hN', rfl⟩ := Finset.mem_image.mp hN
    exact (hw N' s ((mem_disk_iff hK₁0).mp hN') hs).2
  have hU : ∀ σ, ∑ N ∈ intFreqDisk2Pi K, tbW Mc H N * X.pw A (G σ) N =
      ∑ i : Idx K, ∫ p, X.J A (fun ν x z => X.grd m q μ σ ν x z * phi m Mc H K i x z) p ^ 2 ∂X.mu :=
    fun σ => (X.sum_phi_sq m hM K A (X.grd m q μ σ)).symm
  have hpt : ∀ n ∈ intFreqDisk2Pi K₁,
      (Mc + norm2Pi n)⁻¹ ^ 2 * X.pw A (inDir μ fun x z => tbPsi m x z ^ 2) n ≤
        8 * ∑ σ : Bool, ((Mc + norm2Pi n)⁻¹ ^ 2 * X.pw A (G σ) (n + carr q μ) +
          (Mc + norm2Pi n)⁻¹ ^ 2 * X.pw A (G σ) (n + -carr q μ)) + (Mc + norm2Pi n)⁻¹ ^ 2 * E := by
    intro n _
    have h1 := mul_le_mul_of_nonneg_left (X.pw_target_le P.hm hq hqS μ hA n)
      (sq_nonneg (Mc + norm2Pi n)⁻¹)
    refine h1.trans (le_of_eq ?_)
    rw [Fintype.sum_bool, Fintype.sum_bool]; ring
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, ← Finset.sum_mul]
  have hS1 : ∀ σ : Bool, ∑ n ∈ intFreqDisk2Pi K₁, ((Mc + norm2Pi n)⁻¹ ^ 2 * X.pw A (G σ) (n + carr q μ) +
      (Mc + norm2Pi n)⁻¹ ^ 2 * X.pw A (G σ) (n + -carr q μ)) ≤
      1176 * ∑ i : Idx K, ∫ p, X.J A (fun ν x z => X.grd m q μ σ ν x z * phi m Mc H K i x z) p ^ 2 ∂X.mu := by
    intro σ
    rw [Finset.sum_add_distrib, ← hU σ]
    have a1 := hshift σ (carr q μ) hcar
    have a2 := hshift σ (-carr q μ) (by rw [norm2Pi_neg']; exact hcar)
    linarith
  have hS2 : (∑ n ∈ intFreqDisk2Pi K₁, (Mc + norm2Pi n)⁻¹ ^ 2) * E ≤ 2 * (X.h + 1) * E := by
    refine mul_le_mul_of_nonneg_right ?_ hE0
    have b1 := sum_inv_sq_disk_le hM hK₁
    have b2 := P.hlog
    have b3 := Real.log_le_log (by linarith) hK₁K
    linarith
  have hE2 : 2 * (X.h + 1) * E = 40960 * (X.h + 1) ^ 2 * X.Q ^ 2 * nrm A ^ 2 * Mc ^ 4 / (X.S : ℝ) ^ 2 := by
    rw [hE]; field_simp; ring
  have hS3 := Finset.sum_le_sum fun σ (_ : σ ∈ (Finset.univ : Finset Bool)) => hS1 σ
  rw [← Finset.mul_sum] at hS3
  rw [← hE2]
  linarith

end TBCell

end PCMMassGap
