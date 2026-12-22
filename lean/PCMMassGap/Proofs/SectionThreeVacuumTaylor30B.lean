-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumPoly30B
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib

/-!
# Section 3, the vacuum part: Taylor expansion with bounds that do not depend on the dimension

* `tayl k f`: the homogeneous part of degree `k` of the Taylor polynomial of `f` at zero.
* `JetCap K f`: eight derivatives of the analytic function `f` are at most `K` on the unit ball.
* `tayl_jet`: derivatives of the Taylor polynomials.
* `taylor_jet`: eight derivatives in `y` of the remainder of `f (g y)` are of the order `g ^ N`.
* `tayl_poly`: on a space of fields `tayl k f` is a polynomial of degree at most `k`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Filter Classical

section Taylor

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The homogeneous part of degree `k` of the Taylor polynomial at zero. -/
noncomputable def tayl (k : ℕ) (f : E → ℝ) (y : E) : ℝ :=
  ((k.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ k f 0 fun _ => y

/-- Eight derivatives of the analytic function `f` are at most `K` on the unit ball. -/
def JetCap (K : ℝ) (f : E → ℝ) : Prop :=
  ContDiff ℝ ⊤ f ∧ ∀ j : ℕ, j ≤ 8 → ∀ z, ‖z‖ ≤ 1 → ‖iteratedFDeriv ℝ j f z‖ ≤ K

variable {f f' : E → ℝ} {K K' : ℝ}

lemma JetCap.nonneg (h : JetCap K f) : 0 ≤ K :=
  (norm_nonneg _).trans (h.2 0 (by norm_num) 0 (by simp))

/-! ### 1. Rules -/

lemma tayl_smul (k : ℕ) (f : E → ℝ) (g : ℝ) (y : E) : tayl k f (g • y) = g ^ k * tayl k f y := by
  unfold tayl
  rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

lemma tayl_zero (f : E → ℝ) (y : E) : tayl 0 f y = f 0 := by simp [tayl]

lemma tayl_one (hf : f 0 = 0) (y : E) : tayl 1 f y = fderiv ℝ f 0 y := by
  simp [tayl, iteratedFDeriv_one_apply]

lemma contDiffAt_nat (hf : ContDiff ℝ ⊤ f) (k : ℕ) (z : E) : ContDiffAt ℝ k f z :=
  (hf.of_le le_top).contDiffAt

lemma JetCap.mono (h : JetCap K f) (hK : K ≤ K') : JetCap K' f := ⟨h.1, fun j hj z hz => (h.2 j hj z hz).trans hK⟩

lemma JetCap.add (h : JetCap K f) (h' : JetCap K' f') : JetCap (K + K') fun z => f z + f' z := by
  refine ⟨h.1.add h'.1, fun j hj z hz => ?_⟩
  have h1 : iteratedFDeriv ℝ j (fun z => f z + f' z) z = iteratedFDeriv ℝ j f z + iteratedFDeriv ℝ j f' z :=
    iteratedFDeriv_add_apply (contDiffAt_nat h.1 j z) (contDiffAt_nat h'.1 j z)
  rw [h1]
  exact (norm_add_le _ _).trans (add_le_add (h.2 j hj z hz) (h'.2 j hj z hz))

lemma tayl_add (hf : ContDiff ℝ ⊤ f) (hf' : ContDiff ℝ ⊤ f') (k : ℕ) (y : E) :
    tayl k (fun z => f z + f' z) y = tayl k f y + tayl k f' y := by
  have h1 : iteratedFDeriv ℝ k (fun z => f z + f' z) 0 = iteratedFDeriv ℝ k f 0 + iteratedFDeriv ℝ k f' 0 :=
    iteratedFDeriv_add_apply (contDiffAt_nat hf k 0) (contDiffAt_nat hf' k 0)
  unfold tayl
  rw [h1, ContinuousMultilinearMap.add_apply]; ring

lemma iteratedFDeriv_const_mul' (hf : ContDiff ℝ ⊤ f) (c : ℝ) (k : ℕ) (z : E) :
    iteratedFDeriv ℝ k (fun z => c * f z) z = c • iteratedFDeriv ℝ k f z := by
  have h1 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := c) (contDiffAt_nat hf k z)
  exact h1

lemma JetCap.const_mul (h : JetCap K f) (c : ℝ) : JetCap (|c| * K) fun z => c * f z := by
  refine ⟨contDiff_const.mul h.1, fun j hj z hz => ?_⟩
  rw [iteratedFDeriv_const_mul' h.1, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h.2 j hj z hz) (abs_nonneg c)

lemma tayl_const_mul (hf : ContDiff ℝ ⊤ f) (c : ℝ) (k : ℕ) (y : E) :
    tayl k (fun z => c * f z) y = c * tayl k f y := by
  unfold tayl
  rw [iteratedFDeriv_const_mul' hf, smul_apply, smul_eq_mul]; ring

lemma iteratedFDeriv_zero_eq (k : ℕ) (z : E) : iteratedFDeriv ℝ k (fun _ : E => (0 : ℝ)) z = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · ext v; simp [iteratedFDeriv_zero_apply]
  · rw [iteratedFDeriv_const_of_ne hk.ne']; rfl

lemma JetCap.zero : JetCap 0 fun _ : E => 0 := by
  refine ⟨contDiff_const, fun j _ z _ => ?_⟩
  rw [iteratedFDeriv_zero_eq]; simp

lemma tayl_zero_fun (k : ℕ) (y : E) : tayl k (fun _ : E => 0) y = 0 := by
  unfold tayl
  rw [iteratedFDeriv_zero_eq]; simp

lemma JetCap.sum {ι : Type*} (s : Finset ι) {φ : ι → E → ℝ} {κ : ι → ℝ} (h : ∀ i ∈ s, JetCap (κ i) (φ i)) :
    JetCap (∑ i ∈ s, κ i) fun z => ∑ i ∈ s, φ i z := by
  induction s using Finset.induction_on with
  | empty => simpa using JetCap.zero (E := E)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma tayl_sum {ι : Type*} (s : Finset ι) {φ : ι → E → ℝ} (h : ∀ i ∈ s, ContDiff ℝ ⊤ (φ i)) (k : ℕ) (y : E) :
    tayl k (fun z => ∑ i ∈ s, φ i z) y = ∑ i ∈ s, tayl k (φ i) y := by
  induction s using Finset.induction_on with
  | empty => simpa using tayl_zero_fun k y
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [tayl_add (h a (Finset.mem_insert_self _ _)) (ContDiff.sum fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

lemma JetCap.comp (h : JetCap K f) (L : E' →L[ℝ] E) (hL : ‖L‖ ≤ 1) : JetCap K fun z => f (L z) := by
  refine ⟨h.1.comp L.contDiff, fun j hj z hz => ?_⟩
  have h1 := L.iteratedFDeriv_comp_right (h.1.of_le (le_top : ((j : ℕ) : WithTop ℕ∞) ≤ ⊤)) z le_rfl
  change ‖iteratedFDeriv ℝ j (f ∘ L) z‖ ≤ K
  rw [h1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const]
  have h2 : ‖L z‖ ≤ 1 := (L.le_opNorm z).trans (by nlinarith [norm_nonneg z, norm_nonneg L])
  calc _ ≤ K * 1 := mul_le_mul (h.2 j hj _ h2) (pow_le_one₀ (norm_nonneg _) hL) (by positivity) h.nonneg
    _ = K := mul_one K

lemma tayl_comp (hf : ContDiff ℝ ⊤ f) (L : E' →L[ℝ] E) (k : ℕ) (y : E') :
    tayl k (fun z => f (L z)) y = tayl k f (L y) := by
  have h1 := L.iteratedFDeriv_comp_right (hf.of_le (le_top : ((k : ℕ) : WithTop ℕ∞) ≤ ⊤)) 0 le_rfl
  unfold tayl
  change _ * iteratedFDeriv ℝ k (f ∘ L) 0 _ = _
  rw [h1, map_zero]; rfl

/-- A smooth function on a finite-dimensional space has some bound. -/
lemma exists_jetCap [FiniteDimensional ℝ E] (hf : ContDiff ℝ ⊤ f) : ∃ K : ℝ, JetCap K f := by
  have h1 : ∀ j : ℕ, ∃ C : ℝ, ∀ z ∈ Metric.closedBall (0 : E) 1, ‖iteratedFDeriv ℝ j f z‖ ≤ C := fun j =>
    (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (m := j) le_top).continuousOn
  choose C hC using h1
  refine ⟨∑ j ∈ Finset.range 9, |C j|, hf, fun j hj z hz => ?_⟩
  refine (hC j z (by simpa using hz)).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))

/-! ### 2. The Taylor polynomials -/

/-- The multilinear map of the degree `k`. -/
noncomputable def taylM (k : ℕ) (f : E → ℝ) : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ :=
  ((k.factorial : ℝ))⁻¹ • iteratedFDeriv ℝ k f 0

lemma tayl_eq (k : ℕ) (f : E → ℝ) : tayl k f = fun y => taylM k f fun _ => y := by
  funext y; simp [tayl, taylM]

/-- The diagonal. -/
noncomputable def diagL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) : E →L[ℝ] (Fin k → E) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E

lemma diagL_norm (k : ℕ) : ‖diagL E k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun _ => le_rfl

lemma contDiff_tayl (k : ℕ) (f : E → ℝ) : ContDiff ℝ ⊤ (tayl k f) := by
  rw [tayl_eq]
  exact (taylM k f).contDiff.comp (diagL E k).contDiff

/-- Derivatives of the Taylor polynomial. -/
lemma tayl_deriv_le (h : JetCap K f) {k : ℕ} (hk : k ≤ 8) (j : ℕ) (z : E) :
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
    exact mul_le_mul_of_nonneg_left (h.2 k hk 0 (by simp)) (by positivity)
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

lemma tayl_deriv_self (hf : ContDiff ℝ ⊤ f) (k : ℕ) : iteratedFDeriv ℝ k (tayl k f) 0 = iteratedFDeriv ℝ k f 0 := by
  ext v
  rw [tayl_eq, ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
  have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h1 : ∀ s : Equiv.Perm (Fin k), taylM k f (fun i => v (s i)) =
      ((k.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ k f 0 v := fun s => by
    unfold taylM
    rw [smul_apply, smul_eq_mul]
    congr 1
    exact (hf.contDiffAt (x := (0 : E))).iteratedFDeriv_comp_perm v s
  rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-! ### 3. The remainder -/

/-- The Taylor remainder. -/
noncomputable def taylR (N : ℕ) (f : E → ℝ) (z : E) : ℝ := f z - ∑ k ∈ Finset.range N, tayl k f z

lemma contDiff_taylR (hf : ContDiff ℝ ⊤ f) (N : ℕ) : ContDiff ℝ ⊤ (taylR N f) :=
  hf.sub (ContDiff.sum fun k _ => contDiff_tayl k f)

lemma taylR_deriv (hf : ContDiff ℝ ⊤ f) (N j : ℕ) (z : E) : iteratedFDeriv ℝ j (taylR N f) z =
    iteratedFDeriv ℝ j f z - ∑ k ∈ Finset.range N, iteratedFDeriv ℝ j (tayl k f) z := by
  have h1 : iteratedFDeriv ℝ j (taylR N f) z = iteratedFDeriv ℝ j f z -
      iteratedFDeriv ℝ j (fun z => ∑ k ∈ Finset.range N, tayl k f z) z :=
    iteratedFDeriv_sub_apply (contDiffAt_nat hf j z)
      (contDiffAt_nat (ContDiff.sum fun k _ => contDiff_tayl k f) j z)
  rw [h1, iteratedFDeriv_fun_sum_apply fun k _ => contDiffAt_nat (contDiff_tayl k f) j z]

lemma taylR_deriv_zero (h : JetCap K f) {N j : ℕ} (hN : N ≤ 8) (hj : j < N) :
    iteratedFDeriv ℝ j (taylR N f) 0 = 0 := by
  rw [taylR_deriv h.1, Finset.sum_eq_single j, tayl_deriv_self h.1, sub_self]
  · intro k hk hkj
    have h1 := tayl_deriv_le h (k := k) (by have := Finset.mem_range.mp hk; omega) j 0
    rw [norm_zero] at h1
    refine norm_le_zero_iff.mp (h1.trans (le_of_eq ?_))
    split_ifs with h2
    · rw [zero_pow (by omega), mul_zero]
    · rfl
  · intro h2; exact absurd (Finset.mem_range.mpr hj) h2

/-- The derivatives of the remainder, without gain. -/
lemma taylR_deriv_le (h : JetCap K f) {N j : ℕ} (hN : N ≤ 8) (hj : j ≤ 8) {z : E} (hz : ‖z‖ ≤ 1) :
    ‖iteratedFDeriv ℝ j (taylR N f) z‖ ≤ 9 * K := by
  have hK := h.nonneg
  rw [taylR_deriv h.1]
  have h1 : ∀ k ∈ Finset.range N, ‖iteratedFDeriv ℝ j (tayl k f) z‖ ≤ K := fun k hk => by
    refine (tayl_deriv_le h (k := k) (by have := Finset.mem_range.mp hk; omega) j z).trans ?_
    split_ifs
    · exact mul_le_of_le_one_right hK (pow_le_one₀ (norm_nonneg _) hz)
    · exact hK
  calc _ ≤ ‖iteratedFDeriv ℝ j f z‖ + ‖∑ k ∈ Finset.range N, iteratedFDeriv ℝ j (tayl k f) z‖ := norm_sub_le _ _
    _ ≤ K + ∑ k ∈ Finset.range N, K := add_le_add (h.2 j hj z hz) ((norm_sum_le _ _).trans (Finset.sum_le_sum h1))
    _ = (1 + N) * K := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ 9 * K := by
        refine mul_le_mul_of_nonneg_right ?_ hK
        have : (N : ℝ) ≤ 8 := by exact_mod_cast hN
        linarith

/-- The derivatives of the remainder below the order `N`. -/
lemma taylR_deriv_gain (h : JetCap K f) {N : ℕ} (hN : N ≤ 8) : ∀ i j : ℕ, i + j = N → ∀ z : E, ‖z‖ ≤ 1 →
    ‖iteratedFDeriv ℝ j (taylR N f) z‖ ≤ 9 * K * ‖z‖ ^ i := by
  have hK := h.nonneg
  intro i
  induction i with
  | zero =>
    intro j hj z hz
    rw [pow_zero, mul_one]; exact taylR_deriv_le h hN (by omega) hz
  | succ i ih =>
    intro j hj z hz
    have hc := contDiff_taylR h.1 N
    have h1 : ∀ w ∈ Metric.closedBall (0 : E) ‖z‖, ‖fderiv ℝ (iteratedFDeriv ℝ j (taylR N f)) w‖ ≤ 9 * K * ‖z‖ ^ i := by
      intro w hw
      rw [mem_closedBall_zero_iff] at hw
      rw [norm_fderiv_iteratedFDeriv]
      refine (ih (j + 1) (by omega) w (hw.trans hz)).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw i) (by positivity)
    have h2 := (convex_closedBall (0 : E) ‖z‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun w _ => (hc.differentiable_iteratedFDeriv (m := j) (WithTop.coe_lt_top _)) w) h1
      (Metric.mem_closedBall_self (norm_nonneg z)) (mem_closedBall_zero_iff.mpr le_rfl)
    rw [taylR_deriv_zero h hN (by omega), sub_zero, sub_zero] at h2
    calc _ ≤ 9 * K * ‖z‖ ^ i * ‖z‖ := h2
      _ = _ := by ring

/-- **Taylor expansion of `f (g y)`.** Eight derivatives in `y` of the remainder are of the order `g ^ N`. -/
theorem taylor_jet (h : JetCap K f) {N : ℕ} (hN : N ≤ 8) {g ρ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hρ : 1 ≤ ρ)
    (hgρ : g * ρ ≤ 1) {D : Set E} (hD : ∀ y ∈ D, ‖y‖ ≤ ρ) :
    JetLe D (9 * K * (g ^ N * ρ ^ N)) fun y => f (g • y) - ∑ k ∈ Finset.range N, g ^ k * tayl k f y := by
  have hK := h.nonneg
  have hfun : (fun y => f (g • y) - ∑ k ∈ Finset.range N, g ^ k * tayl k f y) = fun y => taylR N f (g • y) := by
    funext y; unfold taylR; simp only [tayl_smul]
  have hc := contDiff_taylR h.1 N
  rw [hfun]
  intro y hy
  have hy1 := hD y hy
  have hgy : ‖g • y‖ ≤ g * ρ := by
    rw [norm_smul, Real.norm_of_nonneg hg.le]; exact mul_le_mul_of_nonneg_left hy1 hg.le
  refine ⟨((hc.comp (contDiff_const_smul g)).of_le le_top).contDiffAt, fun j hj => ?_⟩
  rw [iteratedFDeriv_comp_const_smul g (hc.of_le (le_top : ((j : ℕ) : WithTop ℕ∞) ≤ ⊤))]
  dsimp only
  rw [norm_smul, norm_pow, Real.norm_of_nonneg hg.le]
  rcases le_or_gt j N with hjN | hjN
  · have h1 := taylR_deriv_gain h hN (N - j) j (by omega) (g • y) (hgy.trans hgρ)
    have h2 : ρ ^ (N - j) ≤ ρ ^ N := pow_le_pow_right₀ hρ (by omega)
    calc g ^ j * ‖iteratedFDeriv ℝ j (taylR N f) (g • y)‖ ≤ g ^ j * (9 * K * (g * ρ) ^ (N - j)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hgy _) (by positivity))) (by positivity)
      _ = 9 * K * ((g ^ j * g ^ (N - j)) * ρ ^ (N - j)) := by rw [mul_pow]; ring
      _ = 9 * K * (g ^ N * ρ ^ (N - j)) := by rw [← pow_add]; congr 3; omega
      _ ≤ _ := by gcongr
  · have h1 := taylR_deriv_le h hN hj (z := g • y) (hgy.trans hgρ)
    have h2 : g ^ j ≤ g ^ N := pow_le_pow_of_le_one hg.le hg1 hjN.le
    have h3 : (1 : ℝ) ≤ ρ ^ N := one_le_pow₀ hρ
    calc g ^ j * ‖iteratedFDeriv ℝ j (taylR N f) (g • y)‖ ≤ g ^ N * (9 * K) :=
          mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ ≤ g ^ N * (9 * K) * ρ ^ N := le_mul_of_one_le_right (by positivity) h3
      _ = _ := by ring

/-- Derivatives of the Taylor polynomials on a ball. -/
theorem tayl_jet (h : JetCap K f) {k : ℕ} (hk : k ≤ 8) {ρ : ℝ} (hρ : 1 ≤ ρ) {D : Set E} (hD : ∀ y ∈ D, ‖y‖ ≤ ρ) :
    JetLe D (K * ρ ^ k) (tayl k f) := by
  have hK := h.nonneg
  refine fun y hy => ⟨((contDiff_tayl k f).of_le le_top).contDiffAt, fun j _ => ?_⟩
  refine (tayl_deriv_le h hk j y).trans ?_
  split_ifs
  · refine mul_le_mul_of_nonneg_left ?_ hK
    exact (pow_le_pow_left₀ (norm_nonneg _) (hD y hy) _).trans (pow_le_pow_right₀ hρ (by omega))
  · positivity

/-- The expansion at one field. -/
theorem taylor_isBigO (h : JetCap K f) {N : ℕ} (hN : N ≤ 8) (y : E) :
    (fun g : ℝ => f (g • y) - ∑ k ∈ Finset.range N, g ^ k * tayl k f y) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun g : ℝ => g ^ N := by
  set ρ : ℝ := 1 + ‖y‖ with hρ
  have hρ1 : 1 ≤ ρ := by have := norm_nonneg y; linarith
  refine Asymptotics.IsBigO.of_bound (9 * K * ρ ^ N) ?_
  have h1 : ∀ᶠ g : ℝ in nhdsWithin 0 (Set.Ioi 0), g < ρ⁻¹ :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (gt_mem_nhds (by positivity))
  filter_upwards [eventually_mem_nhdsWithin, h1] with g hg hg1
  have hg0 : 0 < g := hg
  have hgρ : g * ρ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hg1.le (by linarith : 0 ≤ ρ)
    rwa [inv_mul_cancel₀ (by linarith)] at this
  have hg2 : g ≤ 1 := by nlinarith
  have h2 := ((taylor_jet h hN hg0 hg2 hρ1 hgρ (D := {y}) fun z hz => by
    rw [Set.mem_singleton_iff.mp hz]; linarith) y rfl).2 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero] at h2
  refine h2.trans (le_of_eq ?_)
  rw [Real.norm_of_nonneg (by positivity)]; ring

end Taylor

/-! ### 4. Polynomials in the fields -/

/-- On a space of fields the Taylor polynomials are polynomials in the coordinates. -/
theorem tayl_poly {S : Type} [Fintype S] {d : ℕ} (k : ℕ) (f : (S → Fin d → ℝ) → ℝ) :
    ∃ p : MvPolynomial (S × Fin d) ℝ, p.totalDegree ≤ k ∧
      ∀ Y : S → Fin d → ℝ, p.eval (fun q => Y q.1 q.2) = tayl k f Y := by
  let e : S × Fin d → S → Fin d → ℝ := fun q => Pi.single q.1 (Pi.single q.2 1)
  have he : ∀ Y : S → Fin d → ℝ, Y = ∑ q : S × Fin d, Y q.1 q.2 • e q := by
    intro Y
    funext x a
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single (x, a)]
    · simp [e]
    · rintro ⟨x', a'⟩ - hne
      simp only [e, Pi.smul_apply, smul_eq_mul]
      by_cases hx : x = x'
      · subst hx
        have ha : a ≠ a' := fun h => hne (by rw [h])
        rw [Pi.single_eq_same, Pi.single_eq_of_ne ha, mul_zero]
      · rw [Pi.single_eq_of_ne hx, Pi.zero_apply, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨∑ r : Fin k → S × Fin d, MvPolynomial.C (taylM k f fun i => e (r i)) * ∏ i, MvPolynomial.X (r i), ?_,
    fun Y => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun r _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_X (R := ℝ) (r i)).le).trans ?_
    simp
  · rw [tayl_eq]
    dsimp only
    conv_rhs => rw [he Y]
    have h1 := (taylM k f).toMultilinearMap.map_sum (fun (_ : Fin k) (q : S × Fin d) => Y q.1 q.2 • e q)
    refine Eq.trans ?_ h1.symm
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, MvPolynomial.eval_C, map_prod]
    simp only [MvPolynomial.eval_X]
    have h2 := (taylM k f).toMultilinearMap.map_smul_univ (fun i => Y (r i).1 (r i).2) fun i => e (r i)
    refine Eq.trans ?_ h2.symm
    rw [smul_eq_mul, mul_comm]; rfl

end PCMMassGap
