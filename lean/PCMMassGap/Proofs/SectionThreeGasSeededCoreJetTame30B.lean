-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededExc30B
public import PCMMassGap.Proofs.SectionThreeReserveExp30B
import Mathlib

/-!
# Section 3, families with seeds: functions with polynomial derivatives

`SeejTame Λ n f`: the function `f` and its derivatives through order eight at `0` have size and rate at most `Λ ^ n`. Sums and products
of such functions are again of this kind, with a larger power. So the exponent of the core factor needs no sharp numbers: its derivatives
cost a power of one large number `Λ`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology Matrix.Norms.Frobenius
open Classical

/-- Images under a linear map that is given without a topology. -/
lemma SeeJet.lin {r : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : (Fin r → ℝ) → F} {a D c : ℝ} (h : SeeJet f a D) (L : F →ₗ[ℝ] G) (hc : 0 ≤ c) (hL : ∀ x, ‖L x‖ ≤ c * ‖x‖) :
    SeeJet (fun θ => L (f θ)) (c * a) D :=
  SeeJet.clm (L.mkContinuous c hL) h (L.mkContinuous_norm_le hc hL)

/-- Smooth functions of a linear image, for linear maps that are given without a topology. -/
lemma seej_contDiff_lin {F G E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup E] [NormedSpace ℝ E] {g : G → E} (hg : ContDiff ℝ 8 g) (L : F →ₗ[ℝ] G) :
    ContDiff ℝ 8 fun x => g (L x) := hg.comp (LinearMap.toContinuousLinearMap L).contDiff

/-- Size and rate at most `Λ ^ n`. -/
def SeejTame {r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (Λ : ℝ) (n : ℕ) (f : (Fin r → ℝ) → F) : Prop :=
  SeeJet f (Λ ^ n) (Λ ^ n)

namespace SeejTame

variable {r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Λ : ℝ} {n k : ℕ}

lemma of_jet {f : (Fin r → ℝ) → F} {a D : ℝ} (h : SeeJet f a D) (ha0 : 0 ≤ a) (hD0 : 0 ≤ D) (ha : a ≤ Λ ^ n)
    (hD : D ≤ Λ ^ n) : SeejTame Λ n f := SeeJet.mono h ha0 ha hD0 hD

lemma mono (hΛ : 1 ≤ Λ) {f : (Fin r → ℝ) → F} (h : SeejTame Λ n f) (hnk : n ≤ k) : SeejTame Λ k f :=
  SeeJet.mono h (by positivity) (pow_le_pow_right₀ hΛ hnk) (by positivity) (pow_le_pow_right₀ hΛ hnk)

lemma congr {f g : (Fin r → ℝ) → F} (h : SeejTame Λ n f) (hfg : g =ᶠ[𝓝 0] f) : SeejTame Λ n g := SeeJet.congr h hfg

lemma const (hΛ : 0 ≤ Λ) (c : F) (hc : ‖c‖ ≤ Λ ^ n) : SeejTame Λ n (fun _ : Fin r → ℝ => c) :=
  SeeJet.const c (pow_nonneg hΛ n) hc

lemma add (hΛ : 2 ≤ Λ) {f g : (Fin r → ℝ) → F} (hf : SeejTame Λ n f) (hg : SeejTame Λ n g) :
    SeejTame Λ (n + 1) fun θ => f θ + g θ := by
  have h0 : 0 ≤ Λ ^ n := by positivity
  refine of_jet (SeeJet.add hf hg) (by positivity) h0 ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_succ n))
  rw [pow_succ]; nlinarith

lemma neg {f : (Fin r → ℝ) → F} (hf : SeejTame Λ n f) : SeejTame Λ n fun θ => -f θ := SeeJet.neg hf

lemma sub (hΛ : 2 ≤ Λ) {f g : (Fin r → ℝ) → F} (hf : SeejTame Λ n f) (hg : SeejTame Λ n g) :
    SeejTame Λ (n + 1) fun θ => f θ - g θ := by
  have h := hf.add hΛ hg.neg
  simpa [sub_eq_add_neg] using h

lemma clm (hΛ : 1 ≤ Λ) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) (hL : ‖L‖ ≤ Λ ^ k)
    {f : (Fin r → ℝ) → F} (hf : SeejTame Λ n f) : SeejTame Λ (n + k) fun θ => L (f θ) := by
  refine of_jet (SeeJet.clm L hf hL) (by positivity) (by positivity) (le_of_eq (by ring)) ?_
  exact pow_le_pow_right₀ hΛ (Nat.le_add_right n k)

lemma smul_const (hΛ : 1 ≤ Λ) (c : ℝ) (hc : |c| ≤ Λ ^ k) {f : (Fin r → ℝ) → F} (hf : SeejTame Λ n f) :
    SeejTame Λ (n + k) fun θ => c • f θ := by
  have h := clm hΛ (c • ContinuousLinearMap.id ℝ F) (k := k) (by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg c) ContinuousLinearMap.norm_id_le).trans hc) hf
  simpa using h

lemma bilin (hΛ : 2 ≤ Λ) {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F) (hB : ‖B‖ ≤ 1) {f : (Fin r → ℝ) → F₁} {g : (Fin r → ℝ) → F₂} (hf : SeejTame Λ n f)
    (hg : SeejTame Λ k g) : SeejTame Λ (n + k + 1) fun θ => B (f θ) (g θ) := by
  have h1 : (1 : ℝ) ≤ Λ := by linarith
  refine of_jet (SeeJet.bilin B hf hg (by positivity) (by positivity) hB) (by positivity) (by positivity) ?_ ?_
  · rw [one_mul, ← pow_add]; exact pow_le_pow_right₀ h1 (by omega)
  · have h2 : Λ ^ n ≤ Λ ^ (n + k) := pow_le_pow_right₀ h1 (by omega)
    have h3 : Λ ^ k ≤ Λ ^ (n + k) := pow_le_pow_right₀ h1 (by omega)
    have h4 : 0 ≤ Λ ^ (n + k) := by positivity
    rw [pow_succ]; nlinarith

/-- Images under a bilinear map that is given without a topology. -/
lemma bilinear (hΛ : 2 ≤ Λ) {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] (B : F₁ →ₗ[ℝ] F₂ →ₗ[ℝ] F) (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) {f : (Fin r → ℝ) → F₁}
    {g : (Fin r → ℝ) → F₂} (hf : SeejTame Λ n f) (hg : SeejTame Λ k g) :
    SeejTame Λ (n + k + 1) fun θ => B (f θ) (g θ) :=
  bilin hΛ (B.mkContinuous₂ 1 fun x y => by rw [one_mul]; exact hB x y)
    (LinearMap.mkContinuous₂_norm_le _ zero_le_one _) hf hg

lemma mul (hΛ : 2 ≤ Λ) {f g : (Fin r → ℝ) → ℝ} (hf : SeejTame Λ n f) (hg : SeejTame Λ k g) :
    SeejTame Λ (n + k + 1) fun θ => f θ * g θ := by
  have h := bilin hΛ (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) ContinuousLinearMap.opNorm_lsmul_le hf hg
  simpa using h

lemma sq (hΛ : 2 ≤ Λ) {f : (Fin r → ℝ) → ℝ} (hf : SeejTame Λ n f) : SeejTame Λ (n + n + 1) fun θ => f θ ^ 2 := by
  have h := mul hΛ hf hf
  simpa [pow_two] using h

/-- Combinations with small total weight. -/
lemma sum_weight (hΛ : 1 ≤ Λ) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∑ i ∈ s, |c i| ≤ Λ ^ k)
    {f : ι → (Fin r → ℝ) → F} (hf : ∀ i ∈ s, c i ≠ 0 → SeejTame Λ n (f i)) :
    SeejTame Λ (n + k) fun θ => ∑ i ∈ s, c i • f i θ := by
  have h0 : 0 ≤ Λ ^ n := by positivity
  have h1 : ∀ i ∈ s, SeeJet (fun θ => c i • f i θ) (|c i| * Λ ^ n) (Λ ^ n) := by
    intro i hi
    by_cases hci : c i = 0
    · simp only [hci, zero_smul, abs_zero, zero_mul]
      exact SeeJet.const 0 h0 (by simp)
    · have h2 := SeeJet.clm (c i • ContinuousLinearMap.id ℝ F) (c := |c i|) (f := f i) (hf i hi hci) (by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le)
      simpa using h2
  refine of_jet (SeeJet.sum s h1) (Finset.sum_nonneg fun i _ => by positivity) h0 ?_
    (pow_le_pow_right₀ hΛ (Nat.le_add_right n k))
  rw [← Finset.sum_mul, pow_add, mul_comm (Λ ^ n)]
  exact mul_le_mul_of_nonneg_right hc h0

/-- Sums with few terms. -/
lemma sum_card (hΛ : 1 ≤ Λ) {ι : Type*} (s : Finset ι) (hs : (s.card : ℝ) ≤ Λ ^ k) {f : ι → (Fin r → ℝ) → F}
    (hf : ∀ i ∈ s, SeejTame Λ n (f i)) : SeejTame Λ (n + k) fun θ => ∑ i ∈ s, f i θ := by
  have h := sum_weight hΛ s (fun _ => 1) (k := k) (by simpa using hs) fun i hi _ => hf i hi
  simpa using h

/-- Sums over a finite type with few terms that are not zero. -/
lemma sum_ite (hΛ : 1 ≤ Λ) {ι : Type*} [Fintype ι] (P : ι → Prop) (hs : ((Finset.univ.filter P).card : ℝ) ≤ Λ ^ k)
    {f : ι → (Fin r → ℝ) → F} (hf : ∀ i, P i → SeejTame Λ n (f i)) :
    SeejTame Λ (n + k) fun θ => ∑ i, if P i then f i θ else 0 := by
  have h := sum_card hΛ (Finset.univ.filter P) hs (f := f) fun i hi => hf i (Finset.mem_filter.mp hi).2
  refine h.congr (Filter.Eventually.of_forall fun θ => ?_)
  exact (Finset.sum_filter _ _).symm

/-- Coordinates of a vector. -/
lemma apply {ι : Type*} [Fintype ι] {f : (Fin r → ℝ) → ι → ℝ} (h : SeejTame Λ n f) (i : ι) :
    SeejTame Λ n fun θ => f θ i := SeeJet.apply h i

end SeejTame

/-! ### Matrices -/

section Mat

variable {r N : ℕ} {Λ : ℝ} {n k : ℕ}

lemma seej_norm (A : Matrix (Fin N) (Fin N) ℂ) : ‖A‖ = fnorm A := by
  rw [Matrix.frobenius_norm_def]
  unfold fnorm
  rw [frobNormSq_eq_sum_normSq, Finset.sum_comm, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_eq_norm_sq]; norm_cast

/-- The inner product as a bilinear map. -/
noncomputable def seejInner (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun A B : Matrix (Fin N) (Fin N) ℂ => frobInner A B)
    (fun A A' B => by simp [frobInner, Matrix.add_mul])
    (fun c A B => by simp [frobInner])
    (fun A B B' => by simp [frobInner, Matrix.mul_add])
    (fun c A B => by simp [frobInner])

lemma SeejTame.inner (hΛ : 2 ≤ Λ) {f g : (Fin r → ℝ) → Matrix (Fin N) (Fin N) ℂ} (hf : SeejTame Λ n f)
    (hg : SeejTame Λ k g) : SeejTame Λ (n + k + 1) fun θ => frobInner (f θ) (g θ) :=
  SeejTame.bilinear hΛ (seejInner N) (fun A B => by
    rw [seej_norm, seej_norm]; exact abs_frobInner_le A B) hf hg

lemma SeejTame.normSq (hΛ : 2 ≤ Λ) {f : (Fin r → ℝ) → Matrix (Fin N) (Fin N) ℂ} (hf : SeejTame Λ n f) :
    SeejTame Λ (n + n + 1) fun θ => frobNormSq (f θ) := hf.inner hΛ hf

/-- Combinations with real weights that are written as complex numbers. -/
lemma SeejTame.sum_mat (hΛ : 1 ≤ Λ) {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc : ∑ i, |c i| ≤ Λ ^ k)
    {f : ι → (Fin r → ℝ) → Matrix (Fin N) (Fin N) ℂ} (hf : ∀ i, c i ≠ 0 → SeejTame Λ n (f i)) :
    SeejTame Λ (n + k) fun θ => ∑ i, (c i : ℂ) • f i θ := by
  have h := SeejTame.sum_weight hΛ Finset.univ c hc fun i _ => hf i
  refine h.congr (Filter.Eventually.of_forall fun θ => Finset.sum_congr rfl fun i _ => ?_)
  ext a b; simp

lemma SeejTame.smul_mat (hΛ : 1 ≤ Λ) (c : ℝ) (hc : |c| ≤ 1) {f : (Fin r → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hf : SeejTame Λ n f) : SeejTame Λ n fun θ => (c : ℂ) • f θ := by
  have h := SeejTame.smul_const hΛ c (k := 0) (by simpa using hc) hf
  refine h.congr (Filter.Eventually.of_forall fun θ => ?_)
  ext a b; simp

end Mat

/-! ### Moved spins and smooth steps -/

/-- **A moved output spin**, with a constant that depends on the frame only. -/
theorem seej_rho_jet {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℕ) (w : Fin r → Fin M.dim → ℝ) (s : ℝ) (g : M.G), 0 ≤ s →
      (∀ k, ∑ a, w k a ^ 2 ≤ s ^ 2) →
      SeeJet (fun θ : Fin r → ℝ => M.ρ (expG M T (fun a => ∑ k, θ k * w k a) * g)) C (C * s) := by
  let Lt : (Fin M.dim → ℝ) →ₗ[ℝ] Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    { toFun := fun y => ∑ a, (y a : ℂ) • T a
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by rw [Pi.add_apply, Complex.ofReal_add, add_smul]
      map_smul' := fun c x => by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun a _ => by
          rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul]; rfl }
  let G : (Fin M.dim → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun y => NormedSpace.exp (Lt y)
  have hG : ContDiff ℝ 8 G := by
    have h1 : ContDiff ℝ 8 (fun X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => NormedSpace.exp X) :=
      AnalyticOnNhd.contDiff fun x _ => NormedSpace.exp_analytic x
    exact seej_contDiff_lin h1 Lt
  have hGρ : ∀ y, M.ρ (expG M T y) = G y := fun y => hT.rho_expG y
  obtain ⟨C, hC0, hC⟩ := see_comp_compact isOpen_univ hG.contDiffOn
    (isCompact_closedBall (0 : Fin M.dim → ℝ) 1) (Set.subset_univ _)
  have hs0 : 0 ≤ Real.sqrt M.repDim := Real.sqrt_nonneg _
  refine ⟨1 + C * Real.sqrt M.repDim + 40320 * 2 * 8, by nlinarith [mul_nonneg hC0 hs0], fun r w s g hs hw => ?_⟩
  set C' := 1 + C * Real.sqrt M.repDim + 40320 * 2 * 8 with hC'
  let Rg : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ] Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    LinearMap.mulRight ℝ (M.ρ g)
  have hRg : ∀ A, ‖Rg A‖ ≤ Real.sqrt M.repDim * ‖A‖ := fun A => by
    rw [seej_norm, seej_norm, mul_comm]
    exact (fnorm_mul_le _ _).trans (by rw [fnorm_rho])
  have hform : (fun θ : Fin r → ℝ => M.ρ (expG M T (fun a => ∑ k, θ k * w k a) * g)) =
      fun θ => Rg (G (seeLin w θ)) := by
    funext θ
    have h1 : (fun a => ∑ k, θ k * w k a) = seeLin w θ := by funext a; rw [seeLin_apply]
    rw [h1, map_mul, hGρ]; rfl
  rw [hform]
  by_cases hr : r ≤ 8
  swap
  · exact ⟨((seej_contDiff_lin (contDiff_id (𝕜 := ℝ) (n := 8)) Rg).comp (hG.comp (seeLin w).contDiff)).contDiffAt, fun h => absurd h hr⟩
  have hj : SeeJet (fun θ => seeLin w θ) 1 (8 * s) := by
    refine SeeJet.linear (seeLin_norm hs hw) zero_le_one (by positivity) ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hs
  have h4 := (hC hj zero_le_one (by positivity) (by simp)).lin Rg hs0 hRg
  refine h4.mono (by positivity) (by rw [hC']; nlinarith) (by positivity) ?_
  have h5 : 40320 * 2 * 8 ≤ C' := by rw [hC']; nlinarith [mul_nonneg hC0 hs0]
  nlinarith

/-- The derivatives of the smooth step are bounded on the whole line. -/
theorem seej_step_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : ℝ), ∀ j ≤ 8, ‖iteratedFDeriv ℝ j Real.smoothTransition w‖ ≤ C := by
  have hsm : ContDiff ℝ 8 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C, hC0, hC⟩ := see_compact_bound isOpen_univ hsm.contDiffOn (isCompact_Icc (a := (-1 : ℝ)) (b := 2))
    (Set.subset_univ _)
  refine ⟨1 + C, by linarith, fun w j hj => ?_⟩
  by_cases hw : w ∈ Set.Icc (-1 : ℝ) 2
  · exact (hC w hw j hj).trans (by linarith)
  · have hloc : ∃ c : ℝ, |c| ≤ 1 ∧ Real.smoothTransition =ᶠ[𝓝 w] fun _ => c := by
      rcases lt_or_ge w (-1) with h | h
      · refine ⟨0, by norm_num, ?_⟩
        filter_upwards [Iio_mem_nhds h] with x hx
        exact Real.smoothTransition.zero_of_nonpos (by have : x < -1 := hx; linarith)
      · have h2 : 2 < w := by by_contra h3; exact hw ⟨h, not_lt.mp h3⟩
        refine ⟨1, by norm_num, ?_⟩
        filter_upwards [Ioi_mem_nhds h2] with x hx
        exact Real.smoothTransition.one_of_one_le (by have : 2 < x := hx; linarith)
    obtain ⟨c, hc, he⟩ := hloc
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; linarith
    · rw [iteratedFDeriv_const_of_ne hj0.ne']; simp; linarith

/-- **A smooth step** of a function with polynomial derivatives has size one. -/
theorem seej_step : ∃ C : ℝ, 1 ≤ C ∧ ∀ {r : ℕ} {f : (Fin r → ℝ) → ℝ} {a D : ℝ}, SeeJet f a D → 0 ≤ a → 0 ≤ D →
    SeeJet (fun θ => Real.smoothTransition (f θ)) 1 (C * ((1 + a) * D)) := by
  obtain ⟨C, hC1, hC⟩ := seej_step_bound
  refine ⟨C * 40320, by linarith, fun {r f a D} hf ha hD => ?_⟩
  have h1 := hf.comp_at ha hD (G := Real.smoothTransition) Real.smoothTransition.contDiff.contDiffAt (by linarith) fun j hj => hC _ j hj
  have h2 : 0 ≤ (1 + a) * D := mul_nonneg (by linarith) hD
  refine h1.resize ?_ (by linarith) (by positivity) (by nlinarith) (by nlinarith)
  rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

end PCMMassGap
