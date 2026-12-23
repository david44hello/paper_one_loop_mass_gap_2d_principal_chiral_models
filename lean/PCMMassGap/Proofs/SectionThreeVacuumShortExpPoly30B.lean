-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumPoly30B
import Mathlib

/-!
# Section 3, the vacuum part: derivatives of small polynomials, with constants that do not depend on the dimension

* `vacx_poly_grow`: a polynomial of degree at most `N` that is at most `η` on the unit cube is at most `C s ^ N η` on the
  cube of side `s`.
* `vacx_poly_jet`: its eight derivatives on the ball of radius `ρ` are at most `C ρ ^ N η`. The constant `C` depends on the
  degree only.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Classical

variable {S : Type} [Fintype S] {d : ℕ}

/-- An affine combination of variables has degree at most one. -/
lemma vacx_affine_degree {κ J : Type} (J' : Finset J) (c : ℝ) (a : J → ℝ) (v : J → κ) :
    (MvPolynomial.C c + ∑ j ∈ J', MvPolynomial.C (a j) * MvPolynomial.X (v j) : MvPolynomial κ ℝ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by rw [MvPolynomial.totalDegree_C]; norm_num) ?_)
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ => (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_X _).le

/-- **Growth.** -/
theorem vacx_poly_grow (N : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ), p.totalDegree ≤ N →
    ∀ η s : ℝ, 0 ≤ η → 1 ≤ s → (∀ x : ι → ℝ, (∀ i, |x i| ≤ 1) → |p.eval x| ≤ η) →
      ∀ x : ι → ℝ, (∀ i, |x i| ≤ s) → |p.eval x| ≤ C * s ^ N * η := by
  obtain ⟨C, hC, h1⟩ := exists_coeff_bound Unit N
  refine ⟨1 + (lowMono Unit N).card * C, le_add_of_nonneg_right (by positivity), fun p hp η s hη hs h x hx => ?_⟩
  have hs0 : 0 < s := by linarith
  let q : MvPolynomial Unit ℝ := MvPolynomial.aeval
    (fun i => MvPolynomial.C 0 + ∑ j ∈ (Finset.univ : Finset Unit), MvPolynomial.C (x i / s) * MvPolynomial.X j) p
  have hq : ∀ t : Unit → ℝ, q.eval t = p.eval fun i => x i / s * t () := fun t => by
    simp only [q]
    rw [eval_aeval_sub]
    refine congrArg (fun z => MvPolynomial.eval z p) (funext fun i => ?_)
    simp
  have hdeg : q.totalDegree ≤ N := (totalDegree_aeval_le (fun i =>
    vacx_affine_degree (κ := Unit) (J := Unit) Finset.univ 0 (fun _ => x i / s) fun j => j) p).trans hp
  have hb : ∀ t : Unit → ℝ, (∀ i, |t i| ≤ 1) → |q.eval t| ≤ η := fun t ht => by
    rw [hq]
    refine h _ fun i => ?_
    rw [abs_mul, abs_div, abs_of_pos hs0]
    exact mul_le_one₀ ((div_le_one hs0).mpr (hx i)) (abs_nonneg _) (ht ())
  have hco := h1 q hdeg η hη hb
  have he : p.eval x = q.eval fun _ => s := by
    rw [hq]
    refine congrArg (fun z => MvPolynomial.eval z p) (funext fun i => ?_)
    field_simp
  rw [he, MvPolynomial.eval_eq]
  have hterm : ∀ m ∈ q.support, |q.coeff m * ∏ i ∈ m.support, s ^ m i| ≤ C * η * s ^ N := fun m hm => by
    have h2 : ∏ i ∈ m.support, s ^ m i ≤ s ^ N := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ hs ((MvPolynomial.le_totalDegree hm).trans hdeg)
    have h3 : 0 ≤ ∏ i ∈ m.support, s ^ m i := Finset.prod_nonneg fun _ _ => by positivity
    rw [abs_mul, abs_of_nonneg h3]
    exact mul_le_mul (hco m) h2 h3 (by positivity)
  calc _ ≤ ∑ m ∈ q.support, |q.coeff m * ∏ i ∈ m.support, s ^ m i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ q.support, C * η * s ^ N := Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ lowMono Unit N, C * η * s ^ N := Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm => mem_lowMono hdeg hm) fun _ _ _ => by positivity
    _ = (lowMono Unit N).card * C * s ^ N * η := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by
        have h4 : 0 ≤ s ^ N * η := by positivity
        nlinarith

/-- Polynomials are smooth functions of the fields. -/
lemma vacx_poly_contDiff (p : MvPolynomial (S × Fin d) ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n fun y : S → Fin d → ℝ => p.eval fun i => y i.1 i.2 := by
  have h3 : (fun y : S → Fin d → ℝ => p.eval fun i => y i.1 i.2) =
      fun y => ∑ m ∈ p.support, p.coeff m * ∏ i ∈ m.support, y i.1 i.2 ^ m i := by
    funext y
    rw [MvPolynomial.eval_eq]
  rw [h3]
  exact ContDiff.sum fun m _ => contDiff_const.mul (contDiff_prod fun i _ => ((contDiff_apply_apply ℝ i.1 i.2).pow (m i)))

/-- A polynomial along finitely many directions. -/
lemma vacx_poly_sub {κ : Type} (p : MvPolynomial κ ℝ) (x : κ → ℝ) {k : ℕ} (w : Fin k → κ → ℝ) :
    ∃ q : MvPolynomial (Unit × Fin k) ℝ, q.totalDegree ≤ p.totalDegree ∧
      ∀ t : Unit × Fin k → ℝ, q.eval t = p.eval fun i => x i + ∑ j, w j i * t ((), j) := by
  let s : κ → MvPolynomial (Unit × Fin k) ℝ := fun i =>
    MvPolynomial.C (x i) + ∑ j ∈ (Finset.univ : Finset (Fin k)), MvPolynomial.C (w j i) * MvPolynomial.X ((), j)
  have hs : ∀ i, (s i).totalDegree ≤ 1 := fun i =>
    vacx_affine_degree (Finset.univ : Finset (Fin k)) (x i) (fun j => w j i) fun j => ((), j)
  refine ⟨MvPolynomial.aeval s p, totalDegree_aeval_le hs p, fun t => ?_⟩
  rw [eval_aeval_sub]
  refine congrArg (fun z => MvPolynomial.eval z p) (funext fun i => ?_)
  simp only [s, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

/-- **Small polynomials have small derivatives.** The constant depends on the degree only. -/
theorem vacx_poly_jet (N : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {S : Type} [Fintype S] {d : ℕ} (p : MvPolynomial (S × Fin d) ℝ),
    p.totalDegree ≤ N → ∀ η ρ : ℝ, 0 ≤ η → 1 ≤ ρ →
      (∀ y : S → Fin d → ℝ, (∀ x a, |y x a| ≤ 1) → |p.eval fun i => y i.1 i.2| ≤ η) →
      JetLe (Metric.ball 0 ρ) (C * ρ ^ N * η) fun y : S → Fin d → ℝ => p.eval fun i => y i.1 i.2 := by
  obtain ⟨C₁, hC₁, hgrow⟩ := vacx_poly_grow N
  choose K hK0 hK using fun k : ℕ => poly_jet Unit k N 1
  have hK' : ∀ k ≤ 8, K k ≤ ∑ k ∈ Finset.range 9, K k := fun k hk =>
    Finset.single_le_sum (f := K) (fun k _ => hK0 k) (Finset.mem_range.mpr (by omega))
  have hKs : 0 ≤ ∑ k ∈ Finset.range 9, K k := Finset.sum_nonneg fun k _ => hK0 k
  refine ⟨1 + (∑ k ∈ Finset.range 9, K k) * (C₁ * 9 ^ N), le_add_of_nonneg_right (by positivity),
    fun {S _ d} p hp η ρ hη hρ h => ?_⟩
  set f : (S → Fin d → ℝ) → ℝ := fun y => p.eval fun i => y i.1 i.2 with hf
  have hfc : ∀ n : WithTop ℕ∞, ContDiff ℝ n f := fun n => vacx_poly_contDiff p n
  -- one mixed derivative in unit directions
  have key : ∀ k ≤ 8, ∀ x : S → Fin d → ℝ, ‖x‖ < ρ → ∀ w : Fin k → S → Fin d → ℝ, (∀ i, ‖w i‖ ≤ 1) →
      ‖iteratedFDeriv ℝ k f x w‖ ≤ K k * (C₁ * (9 * ρ) ^ N * η) := by
    intro k hk x hx w hw
    let Λ : (Unit → Fin k → ℝ) →L[ℝ] (S → Fin d → ℝ) := ∑ i, ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin k => ℝ) i).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => Fin k → ℝ) ())).smulRight (w i)
    have hΛ : ∀ t, Λ t = ∑ i, t () i • w i := fun t => by simp [Λ]
    obtain ⟨q, hq0, hq1⟩ := vacx_poly_sub p (fun i => x i.1 i.2) fun j i => w j i.1 i.2
    have hdeg : q.totalDegree ≤ N := hq0.trans hp
    have hq : ∀ t : Unit → Fin k → ℝ, (q.eval fun i => t i.1 i.2) = f (x + Λ t) := fun t => by
      rw [hq1]
      refine congrArg (fun z => MvPolynomial.eval z p) (funext fun i => ?_)
      rw [hΛ, Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hqb : ∀ t : Unit → Fin k → ℝ, (∀ u a, |t u a| ≤ 1) → |q.eval fun i => t i.1 i.2| ≤ C₁ * (9 * ρ) ^ N * η := by
      intro t ht
      rw [hq]
      refine hgrow p hp η (9 * ρ) hη (by linarith) (fun z hz => h (fun a b => z (a, b)) fun a b => hz (a, b)) _ fun i => ?_
      have h1 : |x i.1 i.2| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (x i.1) i.2).trans (norm_le_pi_norm x i.1)
      have h2 : |(Λ t) i.1 i.2| ≤ 8 := by
        rw [hΛ, Finset.sum_apply, Finset.sum_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j, |(t () j • w j) i.1 i.2| ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
              change |t () j * w j i.1 i.2| ≤ 1
              rw [abs_mul]
              refine mul_le_one₀ (ht () j) (abs_nonneg _) (le_trans ?_ (hw j))
              rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (w j i.1) i.2).trans (norm_le_pi_norm (w j) i.1)
          _ ≤ 8 := by simpa using (by exact_mod_cast hk : (k : ℝ) ≤ 8)
      change |x i.1 i.2 + (Λ t) i.1 i.2| ≤ 9 * ρ
      refine (abs_add_le _ _).trans ?_
      linarith
    have hjet := hK k q hdeg (C₁ * (9 * ρ) ^ N * η) (by positivity) hqb
    have h0 := (hjet 0 (Metric.mem_ball_self one_pos)).2 k hk
    have hcomp : (fun t : Unit → Fin k → ℝ => q.eval fun i => t i.1 i.2) = (fun z => f (x + z)) ∘ Λ := funext hq
    have hc : ContDiff ℝ k fun z => f (x + z) := (hfc k).comp (contDiff_const.add contDiff_id)
    rw [hcomp, Λ.iteratedFDeriv_comp_right hc 0 le_rfl, map_zero, iteratedFDeriv_comp_add_left, add_zero] at h0
    let e : Fin k → Unit → Fin k → ℝ := fun i _ => Pi.single i 1
    have he : ∀ i, ‖e i‖ ≤ 1 := fun i => (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by
      simp only [e]; rw [Pi.norm_single, norm_one]
    have hΛe : ∀ i, Λ (e i) = w i := fun i => by
      rw [hΛ, Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hj; simp [e, Pi.single_eq_of_ne hj]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    have h2 := ((iteratedFDeriv ℝ k f x).compContinuousLinearMap fun _ => Λ).le_opNorm e
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply] at h2
    simp only [hΛe] at h2
    refine h2.trans ?_
    have h3 : ∏ i, ‖e i‖ ≤ 1 := le_of_eq (Finset.prod_eq_one fun i _ => by
      change ‖fun _ : Unit => (Pi.single i 1 : Fin k → ℝ)‖ = 1
      rw [pi_norm_const, Pi.norm_single, norm_one])
    exact (mul_le_of_le_one_right (norm_nonneg _) h3).trans h0
  intro x hx
  refine ⟨(hfc 8).contDiffAt, fun k hk => ?_⟩
  rw [mem_ball_zero_iff] at hx
  set Kt := (1 + (∑ k ∈ Finset.range 9, K k) * (C₁ * 9 ^ N)) * ρ ^ N * η with hKt
  have hKt0 : 0 ≤ Kt := by positivity
  have hle : K k * (C₁ * (9 * ρ) ^ N * η) ≤ Kt := by
    have h1 := mul_le_mul_of_nonneg_right (hK' k hk) (by positivity : 0 ≤ C₁ * (9 * ρ) ^ N * η)
    refine h1.trans ?_
    rw [hKt, mul_pow]
    have h2 : 0 ≤ ρ ^ N * η := by positivity
    nlinarith
  refine ContinuousMultilinearMap.opNorm_le_bound hKt0 fun v => ?_
  by_cases hv : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := hv
    rw [ContinuousMultilinearMap.map_coord_zero _ i hi, norm_zero]
    positivity
  · push Not at hv
    have h1 := key k hk x hx (fun i => ‖v i‖⁻¹ • v i) fun i => by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv i))]
    rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, Finset.prod_inv_distrib, norm_inv,
      Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg (v i))] at h1
    have h2 : 0 < ∏ i, ‖v i‖ := Finset.prod_pos fun i _ => norm_pos_iff.mpr (hv i)
    rw [inv_mul_le_iff₀ h2, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hle h2.le)

end PCMMassGap
