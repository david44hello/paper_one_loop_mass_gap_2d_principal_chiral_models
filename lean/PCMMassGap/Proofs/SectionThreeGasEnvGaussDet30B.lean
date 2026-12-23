-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvGaussMoeb30B
import Mathlib

/-!
# Section 3, the gas of one step: the determinant letter

`v1.tex` lines 1036-1042. The integrand of `detRest` is at most a constant times `(1 + u)⁻²`, so the integral over
`u` converges for every restriction, and `moeb` may be taken under the integral.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-! ### 1. Measurable matrices and the integral of `(1 + u)⁻²` -/

section Meas

variable {A : Type*} [Fintype A] [DecidableEq A] {F : ℝ → Matrix A A ℝ}

lemma envq_measurable_det (hF : ∀ i j, Measurable fun u => F u i j) : Measurable fun u => (F u).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun s _ => (Finset.measurable_prod _ fun i _ => hF _ _).const_mul _

/-- The entries of the inverse are measurable, also where the matrix is singular. -/
lemma envq_measurable_inv (hF : ∀ i j, Measurable fun u => F u i j) (i j : A) :
    Measurable fun u => (F u)⁻¹ i j := by
  have h1 : (fun u => (F u)⁻¹ i j) = fun u => ((F u).det)⁻¹ * ((F u).updateRow j (Pi.single i 1)).det := by
    funext u
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [h1]
  refine (envq_measurable_det hF).inv.mul (envq_measurable_det fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact measurable_const
  · exact hF a b

omit [DecidableEq A] in
lemma envq_measurable_mul {G : ℝ → Matrix A A ℝ} (hF : ∀ i j, Measurable fun u => F u i j)
    (hG : ∀ i j, Measurable fun u => G u i j) (i j : A) : Measurable fun u => (F u * G u) i j := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (hF i k).mul (hG k j)

end Meas

lemma envq_deriv_inv {u : ℝ} (hu : 0 ≤ u) : HasDerivAt (fun s : ℝ => -(1 + s)⁻¹) (((1 + u) ^ 2)⁻¹) u := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 u := (hasDerivAt_id u).const_add 1
  have h2 := (h1.fun_inv (by linarith : (1 : ℝ) + u ≠ 0)).fun_neg
  refine h2.congr_deriv ?_
  rw [neg_div, neg_neg, one_div]

lemma envq_tendsto_inv : Filter.Tendsto (fun s : ℝ => -(1 + s)⁻¹) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun s : ℝ => (1 + s)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_left _ 1 Filter.tendsto_id)
  simpa using h1.neg

lemma envq_integrable_inv_sq : IntegrableOn (fun u : ℝ => ((1 + u) ^ 2)⁻¹) (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun _ hu => envq_deriv_inv hu) (fun _ _ => by positivity) envq_tendsto_inv

lemma envq_integral_inv_sq : ∫ u in Set.Ioi (0 : ℝ), ((1 + u) ^ 2)⁻¹ = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun _ hu => envq_deriv_inv hu) envq_integrable_inv_sq
    envq_tendsto_inv]
  norm_num

/-! ### 2. The pieces of `detRest` -/

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- The integrand of `detRest`. -/
noncomputable def envqT (Pt : Finset (Seed m 𝒟.L)) (u : ℝ) (I : Finset (TorusSite (m * 𝒟.L))) : ℝ :=
  (cutMat I (𝒟.resWin m Pt u) * ((1 + cutMat I (𝒟.envqF m Pt u))⁻¹ - 1)).trace

lemma envq_detRest_eq (Pt : Finset (Seed m 𝒟.L)) (I : Finset (TorusSite (m * 𝒟.L))) :
    𝒟.detRest m Pt I = -∫ u in Set.Ioi (0 : ℝ), 𝒟.envqT m Pt u I := rfl

lemma envq_measurable_resWin (Pt : Finset (Seed m 𝒟.L)) (x y : TorusSite (m * 𝒟.L)) :
    Measurable fun u => 𝒟.resWin m Pt u x y := by
  unfold resWin extend
  simp only [Matrix.of_apply]
  split_ifs with hx hy
  · unfold principalWindowInvMat
    split_ifs with h1 h2
    · refine envq_measurable_inv (fun i j => ?_) _ _
      simp only [Matrix.of_apply]
      split_ifs
      · exact measurable_const.add measurable_id
      · exact measurable_const.add measurable_const
    all_goals exact measurable_const
  all_goals exact measurable_const

omit [NeZero m] in
lemma envq_measurable_cut {F : ℝ → Matrix (TorusSite (m * 𝒟.L)) (TorusSite (m * 𝒟.L)) ℝ}
    (hF : ∀ i j, Measurable fun u => F u i j) (I : Finset (TorusSite (m * 𝒟.L))) (x y : TorusSite (m * 𝒟.L)) :
    Measurable fun u => cutMat I (F u) x y := by
  unfold cutMat
  simp only [Matrix.of_apply]
  split_ifs
  · exact hF x y
  · exact measurable_const

lemma envq_measurable_T (Pt : Finset (Seed m 𝒟.L)) (I : Finset (TorusSite (m * 𝒟.L))) :
    Measurable fun u => 𝒟.envqT m Pt u I := by
  have hF : ∀ i j, Measurable fun u => 𝒟.envqF m Pt u i j := fun i j => by
    unfold envqF
    simp only [Matrix.sub_apply]
    refine (envq_measurable_mul (fun a b => ?_) (𝒟.envq_measurable_resWin m Pt) i j).sub measurable_const
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact measurable_const.add (measurable_id.mul_const _)
  unfold envqT
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.measurable_sum _ fun x _ => ?_
  refine envq_measurable_mul (𝒟.envq_measurable_cut m (𝒟.envq_measurable_resWin m Pt) I) (fun a b => ?_) x x
  simp only [Matrix.sub_apply]
  refine (envq_measurable_inv (fun c d => ?_) a b).sub measurable_const
  simp only [Matrix.add_apply]
  exact measurable_const.add (𝒟.envq_measurable_cut m hF I c d)

/-- **One piece of `detRest`.** -/
theorem envq_det_piece {Pt : Finset (Seed m 𝒟.L)} {K ε w : ℝ} (h : 𝒟.envqMat m Pt K ε) (hε : 0 ≤ ε)
    (hw : 1 ≤ w) (hwε : w ^ 2 * ε ≤ 1 / 2) (J : Finset (TorusSite (m * 𝒟.L))) :
    |moeb (𝒟.detRest m Pt) J| ≤ J.card * (2 * w ^ 4 * ε * K * (w ^ J.card)⁻¹) ∧
      (moeb (𝒟.detRest m Pt) J ≠ 0 → 𝒟.hopConn m J) := by
  have hrsym : ∀ {x y : TorusSite (m * 𝒟.L)}, torusSiteDist (m * 𝒟.L) x y ≤ 2 * 𝒟.R →
      torusSiteDist (m * 𝒟.L) x y ≤ 2 * 𝒟.R ∧ torusSiteDist (m * 𝒟.L) y x ≤ 2 * 𝒟.R := fun hxy =>
    ⟨hxy, by rwa [torusSiteDist_symm]⟩
  have key : ∀ u, 0 < u → ∀ S : Finset (TorusSite (m * 𝒟.L)),
      |moeb (𝒟.envqT m Pt u) S| ≤ S.card * (2 * w ^ 4 * ε * K * (w ^ S.card)⁻¹) * ((1 + u) ^ 2)⁻¹ ∧
        (moeb (𝒟.envqT m Pt u) S ≠ 0 → 𝒟.hopConn m S) := fun u hu S => by
    have h1u : 0 < (1 + u)⁻¹ := by positivity
    have h1u' : (1 + u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hwa : w ^ 2 * (ε * (1 + u)⁻¹) ≤ 1 / 2 := by
      rw [← mul_assoc]
      exact (mul_le_of_le_one_right (by positivity) h1u').trans hwε
    obtain ⟨h1, h2⟩ := envq_trace_piece (fun x y => torusSiteDist (m * 𝒟.L) x y ≤ 2 * 𝒟.R) (𝒟.envqF m Pt u)
      (𝒟.resWin m Pt u) hw (a := ε * (1 + u)⁻¹) (b := K * (1 + u)⁻¹) (by positivity) (h.F_row u hu) (h.P_row u hu)
      (fun x y hxy => hrsym (h.F_rng u hu x y hxy)) (fun x y hxy => hrsym (h.P_rng u hu x y hxy)) hwa S
    refine ⟨h1.trans (le_of_eq ?_), h2⟩
    have h3 : ((1 + u) ^ 2)⁻¹ = (1 + u)⁻¹ * (1 + u)⁻¹ := by rw [sq, mul_inv]
    rw [h3]; ring
  have hint : ∀ I, IntegrableOn (fun u => 𝒟.envqT m Pt u I) (Set.Ioi 0) := fun I => by
    refine Integrable.mono' (g := fun u => (∑ S ∈ I.powerset, (S.card : ℝ) *
      (2 * w ^ 4 * ε * K * (w ^ S.card)⁻¹)) * ((1 + u) ^ 2)⁻¹) (envq_integrable_inv_sq.const_mul _)
      (𝒟.envq_measurable_T m Pt I).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu => ?_)
    rw [← secw_moeb_inv (𝒟.envqT m Pt u) I, Real.norm_eq_abs, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => (key u hu S).1)
  have hswap : moeb (𝒟.detRest m Pt) J = -∫ u in Set.Ioi (0 : ℝ), moeb (𝒟.envqT m Pt u) J := by
    unfold moeb
    rw [integral_finsetSum _ fun I _ => (hint I).const_mul _, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [𝒟.envq_detRest_eq m, integral_const_mul]; ring
  rw [hswap]
  constructor
  · rw [abs_neg, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (g := fun u => (J.card : ℝ) * (2 * w ^ 4 * ε * K * (w ^ J.card)⁻¹) *
      ((1 + u) ^ 2)⁻¹) (envq_integrable_inv_sq.const_mul _) ?_).trans (le_of_eq ?_)
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu => (key u hu J).1)
    · rw [integral_const_mul, envq_integral_inv_sq, mul_one]
  · intro hne
    by_contra hcon
    refine hne ?_
    rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Ioi fun u hu =>
      by_contra fun h0 => hcon ((key u hu J).2 h0)]
    simp

end GasData

end PCMMassGap
