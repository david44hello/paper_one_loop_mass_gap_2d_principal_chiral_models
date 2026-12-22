-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitCovModel30B
public import PCMMassGap.Proofs.SectionThreeGasEnvGaussRows30B
import Mathlib

/-!
# Section 3, the vacuum part: the window covariance against the complete covariance

`vacq_window_cov`: for a large range `R` the window covariance is the inverse of a precision matrix, its entries are
bounded, and it differs from the complete covariance by at most `K exp(-c R)`. The constants do not depend on the
depth and on the period.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-! ### 1. Precision matrices -/

/-- A positive matrix with bounded rows is the inverse of a precision matrix. -/
lemma vacq_isPrec_inv {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.IsHermitian) {a K : ℝ}
    (ha : 0 < a) (hK : 0 < K) (hlo : ∀ v : ι → ℝ, a * ∑ i, v i ^ 2 ≤ dotProduct v (S *ᵥ v))
    (hrow : ∀ i, ∑ j, |S i j| ≤ K) : IsPrec S S⁻¹ K⁻¹ := by
  have hsym : ∀ i j, S i j = S j i := fun i j => by simpa using hS.apply j i
  have hcol : ∀ j, ∑ i, |S i j| ≤ K := fun j =>
    (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [hsym i j])).trans (hrow j)
  have hhi : ∀ v : ι → ℝ, dotProduct v (S *ᵥ v) ≤ K * ∑ i, v i ^ 2 := fun v =>
    (le_abs_self _).trans (schur_l2_quad_bound S K hrow hcol v)
  have h := pd_shift_invertible_and_bounds S hS a K 0 ha le_rfl hlo hhi
  simp only [zero_smul, add_zero] at h
  obtain ⟨-, -, h3, h4, -, -, h7⟩ := h
  exact ⟨h4, inv_pos.mpr hK, fun v => h7 v hK, h3⟩

/-- Independent colors. -/
lemma vacq_isPrec_color {ι : Type} [Fintype ι] [DecidableEq ι] {S Q : Matrix ι ι ℝ} {c : ℝ} (h : IsPrec S Q c) (d : ℕ) :
    IsPrec (Matrix.of fun p p' : ι × Fin d => if p.2 = p'.2 then S p.1 p'.1 else 0)
      (Matrix.of fun p p' : ι × Fin d => if p.2 = p'.2 then Q p.1 p'.1 else 0) c where
  herm := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext p p'
    have h1 : Q p'.1 p.1 = Q p.1 p'.1 := by simpa using h.herm.apply p.1 p'.1
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [h1]
    simp only [eq_comm]
  pos := h.pos
  lower v := by
    have h1 : ∀ a : Fin d, c * ∑ x, v (x, a) ^ 2 ≤ dotProduct (fun x => v (x, a)) (Q *ᵥ fun x => v (x, a)) := fun a =>
      h.lower fun x => v (x, a)
    have h2 : dotProduct v ((Matrix.of fun p p' : ι × Fin d => if p.2 = p'.2 then Q p.1 p'.1 else 0) *ᵥ v) =
        ∑ a, dotProduct (fun x => v (x, a)) (Q *ᵥ fun x => v (x, a)) := by
      unfold dotProduct Matrix.mulVec dotProduct
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp
    rw [h2, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => h1 a
  inv := by
    ext p p'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h1 := congrFun (congrFun h.inv p.1) p'.1
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    have h2 : ∀ x : ι, ∑ a : Fin d, (Matrix.of fun p p' : ι × Fin d => if p.2 = p'.2 then Q p.1 p'.1 else 0) p (x, a) *
        (Matrix.of fun p p' : ι × Fin d => if p.2 = p'.2 then S p.1 p'.1 else 0) (x, a) p' =
          if p.2 = p'.2 then Q p.1 x * S x p'.1 else 0 := fun x => by
      simp only [Matrix.of_apply]
      rw [Finset.sum_eq_single p.2]
      · by_cases h3 : p.2 = p'.2 <;> simp [h3]
      · intro b _ hb; rw [ite_eq_right (Ne.symm hb), zero_mul]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    simp only [h2]
    by_cases h3 : p.2 = p'.2
    · simp only [h3, ite_true]
      rw [h1, Matrix.one_apply]
      simp only [Prod.ext_iff, h3, and_true]
    · simp only [h3, ite_false, Finset.sum_const_zero]
      rw [Matrix.one_apply, ite_eq_right fun h4 => h3 (congrArg Prod.snd h4)]

/-! ### 2. The window covariance -/

/-- **The window covariance.** -/
theorem vacq_window_cov {L : ℕ} [NeZero L] (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350) :
    ∃ K c r₀ : ℝ, 1 ≤ K ∧ 0 < c ∧ ∀ (h m R : ℕ) [NeZero m], r₀ ≤ R →
      (∃ (Q : Matrix (TorusSite (m * L)) (TorusSite (m * L)) ℝ) (c' : ℝ),
        IsPrec (Matrix.of (windowCov fam h m R)) Q c') ∧
      (∀ x y, |windowCov fam h m R x y| ≤ K) ∧ (∀ x y, |torusC fam h m x y| ≤ K) ∧
      ∀ x y, |windowCov fam h m R x y - torusC fam h m x y| ≤ K * Real.exp (-(c * R)) := by
  have hc1 := envq_C1_pos hL
  have hK1 := envq_K1_pos fam
  have hμ1 := holeCTRate_pos hL fam
  have hR1 := envq_R1_pos fam hL
  have hS1 := envq_S1_pos fam hL
  have hK2 := envq_K2_pos fam hL
  have hfK := envq_famK_nonneg fam
  have hm := fam.hm_op
  have hhp := holePrecLowerConst_pos hL
  set KT : ℝ := 2 / holePrecLowerConst L * envqS (holeCTRate fam) with hKT
  have hKT0 : 0 < KT := mul_pos (by positivity) (envq_S_pos hμ1)
  set D : ℝ := 2 / envqC1 L * envqK1 fam * envqS1 fam * Real.exp (envqR1 fam / 2) with hD
  have hD0 : 0 < D := by positivity
  set F : ℝ := famKExpConst fam * Real.exp fam.m_op with hF
  have hF0 : 0 ≤ F := by positivity
  set c : ℝ := min (envqR1 fam / 2000) (fam.m_op / 1000) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  set K₀ : ℝ := 1 + D * (2 * envqK1 fam / envqC1 L) + F * (2 / holePrecLowerConst L) with hK₀
  have hK₀1 : 1 ≤ K₀ := by
    have h1 : 0 ≤ D * (2 * envqK1 fam / envqC1 L) := by positivity
    have h2 : 0 ≤ F * (2 / holePrecLowerConst L) := by positivity
    linarith
  set Kd : ℝ := KT * (D * (1 + envqK1 fam * envqK2 fam) + F * envqK2 fam) with hKd
  have hKd0 : 0 ≤ Kd := by positivity
  refine ⟨1 + envqK2 fam + KT + Kd, c, Real.log K₀ / c, by linarith, hc0, fun h m R _ hR => ?_⟩
  set E : ℝ := Real.exp (-(c * R)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hKE : K₀ * E ≤ 1 := by
    rw [div_le_iff₀ hc0] at hR
    have h1 : E ≤ K₀⁻¹ := by
      rw [← Real.exp_log (inv_pos.mpr (by linarith : 0 < K₀)), Real.log_inv]
      exact Real.exp_le_exp.mpr (by linarith)
    calc K₀ * E ≤ K₀ * K₀⁻¹ := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 1 := mul_inv_cancel₀ (by linarith)
  -- the two small numbers
  set δ : ℝ := envqDelta (envqC1 L) (envqK1 fam) (holeCTRate fam) (envqS1 fam) (kernelRange R) with hδdef
  have hδ0 : 0 ≤ δ := by rw [hδdef]; unfold envqDelta; positivity
  have hδE : δ ≤ D * E := by
    have h1 := envq_tail_range (a := envqR1 fam / 2) (c := c) (by positivity)
      ((min_le_left _ _).trans (by linarith)) R
    rw [hδdef]
    unfold envqDelta
    change 2 / envqC1 L * envqK1 fam * (envqS1 fam * Real.exp (-(envqR1 fam / 2) * _)) ≤ _
    rw [neg_mul]
    calc _ ≤ 2 / envqC1 L * envqK1 fam * (envqS1 fam * (Real.exp (envqR1 fam / 2) * E)) := by gcongr
      _ = _ := by rw [hD]; ring
  have hcutE : cutPrecErr fam R ≤ F * E := by
    have h1 := envq_tail_range (a := fam.m_op) (c := c) hm.le (min_le_right _ _) R
    unfold cutPrecErr
    rw [hF, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr ?_) h1) hfK
    have h2 : 0 ≤ fam.m_op * (kernelRange R : ℝ) := by positivity
    linarith
  have hδ : δ ≤ envqC1 L / (2 * envqK1 fam) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : D * (2 * envqK1 fam / envqC1 L) * E ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hE0.le) hKE
      have h2 : 0 ≤ F * (2 / holePrecLowerConst L) := by positivity
      linarith
    calc δ * (2 * envqK1 fam) ≤ D * E * (2 * envqK1 fam) := mul_le_mul_of_nonneg_right hδE (by positivity)
      _ = D * (2 * envqK1 fam / envqC1 L) * E * envqC1 L := by field_simp
      _ ≤ 1 * envqC1 L := mul_le_mul_of_nonneg_right h1 hc1.le
      _ = _ := one_mul _
  have hprec : cutPrecErr fam R ≤ holePrecLowerConst L / 2 := by
    have h1 : F * (2 / holePrecLowerConst L) * E ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hE0.le) hKE
      have h2 : 0 ≤ D * (2 * envqK1 fam / envqC1 L) := by positivity
      linarith
    refine hcutE.trans ?_
    calc F * E = F * (2 / holePrecLowerConst L) * E * (holePrecLowerConst L / 2) := by field_simp
      _ ≤ 1 * (holePrecLowerConst L / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := one_mul _
  -- the window inverse on the sites, written as a subtype
  let A := {z // z ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L)))}
  have hmem : ∀ z : TorusSite (m * L), z ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L))) := fun z => by
    simp [holeExteriorSites]
  let e : TorusSite (m * L) ≃ A := ⟨fun z => ⟨z, hmem z⟩, fun a => a.1, fun _ => rfl, fun _ => rfl⟩
  have hsum : ∀ f : TorusSite (m * L) → ℝ, ∑ a : A, f a.1 = ∑ y, f y := fun f => (e.sum_comp fun a => f a.1).symm
  let d : A → A → ℝ := fun a b => torusL1Dist (m * L) a.1 b.1
  have d_self : ∀ x, d x x = 0 := fun x => torusL1Dist_self _ _
  have d_symm : ∀ x y, d x y = d y x := fun x y => torusL1Dist_symm _ _ _
  have d_tri : ∀ x y z, d x z ≤ d x y + d y z := fun x y z => torusL1Dist_triangle _ _ _ _
  have d_nonneg : ∀ x y, 0 ≤ d x y := fun x y => torusL1Dist_nonneg _ _ _
  let P : Matrix A A ℝ := fun a b => cutPrec fam h m R a.1 b.1
  have hP : P.IsHermitian := by
    ext a b
    exact cutPrec_symm fam h m R hL b.1 a.1
  have hlo : ∀ v : A → ℝ, envqC1 L * ∑ x, v x ^ 2 ≤ dotProduct v (P *ᵥ v) := fun v => by
    refine ((cutPrec_coercive fam h m R hL hhist hprec).submatrix
      (Subtype.val_injective (p := fun z => z ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L))))) v).trans
        (le_of_eq ?_)
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
  have hmom : ∀ y, ∑ z, |P y z| * Real.exp (holeCTRate fam * d y z) ≤ envqK1 fam := fun y =>
    (le_of_eq (hsum fun z => |cutPrec fam h m R y.1 z| * Real.exp (holeCTRate fam * torusL1Dist (m * L) y.1 z))).trans
      (envq_prec_moment hL fam h m R y.1)
  let C : Matrix A A ℝ := (1 / 2 : ℝ) •
    (principalWindowInvMat P (fun x => Finset.univ.filter fun y => d x y ≤ (kernelRange R : ℝ)) +
      (principalWindowInvMat P (fun x => Finset.univ.filter fun y => d x y ≤ (kernelRange R : ℝ)))ᵀ)
  have hwin : ∀ x y, windowCov fam h m R x y = C (e x) (e y) := fun x y => rfl
  have hvol : ∀ x : A, ∑ y, Real.exp (-(envqR1 fam / 2) * d x y) ≤ envqS1 fam := fun x =>
    (le_of_eq (hsum fun y => Real.exp (-(envqR1 fam / 2) * torusL1Dist (m * L) x.1 y))).trans
      (envq_exp_sum (m * L) (half_pos hR1) x.1)
  obtain ⟨hCh, -, hCrow, hres, hpos⟩ := envq_abs_cov d d_self d_symm d_tri d_nonneg P hP hc1 hK1 hμ1 hlo hmom
    hS1.le hvol (Nat.cast_nonneg (kernelRange R)) C rfl
  have hCpos := hpos hδ
  -- back to the sites
  set S : Matrix (TorusSite (m * L)) (TorusSite (m * L)) ℝ := Matrix.of (windowCov fam h m R) with hSdef
  have hSe : ∀ x y, S x y = C (e x) (e y) := hwin
  have hSrow : ∀ x, ∑ y, |S x y| ≤ envqK2 fam := fun x =>
    (e.sum_comp fun b => |C (e x) b|).le.trans (hCrow (e x))
  have hSh : S.IsHermitian := by
    ext x y
    have h1 := hCh.apply (e x) (e y)
    simpa [hSe] using h1
  have hSlo : ∀ v : TorusSite (m * L) → ℝ, 1 / (2 * envqK1 fam) * ∑ x, v x ^ 2 ≤ dotProduct v (S *ᵥ v) := fun v => by
    have h1 := hCpos fun a => v a.1
    rw [hsum fun x => v x ^ 2] at h1
    refine h1.trans (le_of_eq ?_)
    simp only [dotProduct, Matrix.mulVec]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← e.sum_comp]
    rfl
  have hprecS := vacq_isPrec_inv hSh (by positivity) hK2 hSlo hSrow
  -- the complete covariance
  set T : Matrix (TorusSite (m * L)) (TorusSite (m * L)) ℝ := Matrix.of (torusC fam h m) with hTdef
  have hTrow : ∀ x, ∑ y, |T x y| ≤ KT := fun x => by
    refine (Finset.sum_le_sum fun y _ => torusC_combes_thomas_decay hL fam hhist h m x y).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (envq_exp_sum (m * L) hμ1 x) (by positivity)
  have hT1 : T * torusCondPrec fam h m = 1 := by
    have h1 := torusCondPrec_inv_eq_torusC hL fam hhist h m
    have h2 : torusCondPrec fam h m * T = 1 := by
      ext x y
      rw [Matrix.mul_apply, Matrix.one_apply, ← torus_KC_plus_QstarQC_eq_I hL fam h m x y]
      simp only [torusCondPrec, torusQstarQ, hTdef, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    exact mul_eq_one_comm.mp h2
  -- the difference
  let P' : Matrix (TorusSite (m * L)) (TorusSite (m * L)) ℝ := Matrix.of (cutPrec fam h m R)
  have hP' : ∀ x, ∑ y, |(P' * S - 1) x y| ≤ δ * (1 + envqK1 fam * envqK2 fam) := fun x => by
    refine le_trans (le_of_eq ?_) (hres (e x))
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp, Matrix.one_apply,
      Matrix.one_apply]
    simp only [e.injective.eq_iff]
    rfl
  have hdiffP : ∀ x, ∑ y, |(torusCondPrec fam h m - P') x y| ≤ cutPrecErr fam R := fun x => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) (cutPrec_sub_row fam h m R x)
    rw [Matrix.sub_apply, abs_sub_comm]; rfl
  have hcut0 : 0 ≤ cutPrecErr fam R := by unfold cutPrecErr; positivity
  have hid : S - T = T * ((P' * S - 1) + (torusCondPrec fam h m - P') * S) := by
    have h1 : (P' * S - 1) + (torusCondPrec fam h m - P') * S = torusCondPrec fam h m * S - 1 := by
      rw [Matrix.sub_mul]; abel
    rw [h1, Matrix.mul_sub, ← Matrix.mul_assoc, hT1, Matrix.one_mul, Matrix.mul_one]
  have hrowd := envq_row_mul (by positivity) hTrow (envq_row_add hP' (envq_row_mul hK2.le hdiffP hSrow))
  have entry : ∀ (B : Matrix (TorusSite (m * L)) (TorusSite (m * L)) ℝ) (b : ℝ), (∀ x, ∑ y, |B x y| ≤ b) →
      ∀ x y, |B x y| ≤ b := fun B b hB x y =>
    (Finset.single_le_sum (f := fun y => |B x y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)).trans (hB x)
  refine ⟨⟨_, _, hprecS⟩, fun x y => (entry S _ hSrow x y).trans (by linarith),
    fun x y => (entry T _ hTrow x y).trans (by linarith), fun x y => ?_⟩
  have h1 := entry (S - T) _ (fun x => by rw [hid]; exact hrowd x) x y
  refine le_trans h1 ?_
  calc KT * (δ * (1 + envqK1 fam * envqK2 fam) + cutPrecErr fam R * envqK2 fam)
      ≤ KT * (D * E * (1 + envqK1 fam * envqK2 fam) + F * E * envqK2 fam) := by gcongr
    _ = Kd * E := by rw [hKd]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hE0.le

end PCMMassGap
