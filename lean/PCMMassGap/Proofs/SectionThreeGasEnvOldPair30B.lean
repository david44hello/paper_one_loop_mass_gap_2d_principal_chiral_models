-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvOldWind30B
public import PCMMassGap.Proofs.SectionThreeGasEnvOldKer30B
import Mathlib

/-!
# Section 3, the gas of one step: the quadratic of a tail along curves, and the mask of a coarse row

* `envo_pairPart_le`, `envo_pairPart_D`: size and derivatives of `GasData.pairPart`;
* `envo_linear_curve`: output spins moved along straight directions;
* `envo_mask_true`: the mask of a coarse row is locally constant on the domain of an output tail;
* `envo_tail_fin`: the arithmetic of both tails.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

/-! ### 1. The quadratic of a tail -/

section Pair

variable {M : PCMGroupRep} {n n' : ℕ} [NeZero n] (k₁ k₂ : TorusSite n → ℝ) (site : TorusSite n → TorusSite n')

lemma envoCoef_card {J : Finset (TorusSite n')} (h : envoCoef k₁ k₂ site J ≠ 0) : J.card ≤ 2 := by
  by_contra hJ
  refine h ?_
  unfold envoCoef
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ite_eq_right fun hyz => hJ ?_
  rw [← hyz]; exact Finset.card_le_two

lemma envo_pairPart_le {A : TorusSite n → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {N : ℝ}
    (hA : ∀ y z, |frobInner (A y) (A z)| ≤ N) (J : Finset (TorusSite n')) :
    |GasData.pairPart (M := M) k₁ k₂ site A J| ≤ envoCoef k₁ k₂ site J * N := by
  unfold GasData.pairPart envoCoef
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  split_ifs
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA y z) (abs_nonneg _)
  · rw [abs_zero, zero_mul]

/-- The quadratic of a tail along curves of spins. -/
lemma envo_pairPart_D {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n n' : ℕ} [NeZero n] (k₁ k₂ : TorusSite n → ℝ) (site : TorusSite n → TorusSite n')
      (J : Finset (TorusSite n')) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ₀ : E)
      (Q : E → TorusSite n' → M.G) (q : TorusSite n' → M.G) (y : TorusSite n' → E → EuclideanSpace ℝ (Fin M.dim))
      (D t c : ℝ), 0 ≤ D → 0 < t → t ≤ 1 →
      (∀ w ∈ J, EnvoY (y w) θ₀ D t ∧ ∀ᶠ θ in 𝓝 θ₀, Q θ w = expG M T (y w θ) * q w) →
      EnvoD (fun θ => c * GasData.pairPart (M := M) k₁ k₂ site (fun y => M.ρ (Q θ (site y))) J) θ₀
        (|c| * (envoCoef k₁ k₂ site J * C)) D := by
  obtain ⟨C, hC1, hC⟩ := envo_trace hT
  refine ⟨C, hC1, fun {n n'} _ k₁ k₂ site J {E} _ _ θ₀ Q q y D t c hD ht ht1 hy => ?_⟩
  refine EnvoD.const_mul ?_ c
  unfold GasData.pairPart envoCoef
  rw [Finset.sum_mul]
  refine envo_D_sum Finset.univ hD fun a _ => ?_
  rw [Finset.sum_mul]
  refine envo_D_sum Finset.univ hD fun b _ => ?_
  by_cases h : ({site a, site b} : Finset (TorusSite n')) = J
  · have ha : site a ∈ J := by rw [← h]; exact Finset.mem_insert_self _ _
    have hb : site b ∈ J := by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have h1 := (hC θ₀ (y (site a)) (y (site b)) D t hD ht ht1 (hy _ ha).1 (hy _ hb).1 (q (site a)) (q (site b)))
    have h2 : EnvoD (fun θ => frobInner (M.ρ (Q θ (site a))) (M.ρ (Q θ (site b)))) θ₀ C D := by
      refine h1.congr ?_
      filter_upwards [(hy _ ha).2, (hy _ hb).2] with θ h3 h4
      rw [h3, h4]
    simp only [h, ite_true]
    exact h2.const_mul _
  · simp only [h, ite_false, zero_mul]
    exact envo_D_const 0 (by simp) hD

end Pair

/-! ### 2. Straight directions -/

/-- Output spins moved along straight directions, as a curve in the chart. -/
lemma envo_linear_curve {d r : ℕ} (v : Fin r → Fin d → ℝ) {s t D : ℝ} (hs : 0 ≤ s) (hv : ∀ i, ∑ a, v i a ^ 2 ≤ s ^ 2)
    (ht : 0 ≤ t) (hD : 1 ≤ D) (h : r * s ≤ D * t) :
    EnvoY (fun θ : Fin r → ℝ => (WithLp.toLp 2 (envoDir v θ) : EuclideanSpace ℝ (Fin d))) 0 D t := by
  let P : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((EuclideanSpace.equiv (Fin d) ℝ).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))
  let J : (Fin r → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) := P.comp (envoDir v)
  have hvn : ∀ i, ‖P (v i)‖ ≤ s := fun i => by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨hs, ?_⟩
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) (hv i)
    rw [Real.norm_eq_abs, sq_abs]; rfl
  have hJ : ‖J‖ ≤ D * t := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun θ => ?_).trans h
    have h1 : J θ = ∑ i, θ i • P (v i) := by
      change P (envoDir v θ) = _
      have h2 : envoDir v θ = ∑ i, θ i • v i := by
        rw [envoDir_apply]; funext a; simp [Finset.sum_apply]
      rw [h2, map_sum]
      exact Finset.sum_congr rfl fun i _ => P.map_smul _ _
    rw [h1]
    calc ‖∑ i, θ i • P (v i)‖ ≤ ∑ i, ‖θ i • P (v i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin r, ‖θ‖ * s := Finset.sum_le_sum fun i _ => by
          rw [norm_smul]
          exact mul_le_mul (norm_le_pi_norm θ i) (hvn i) (norm_nonneg _) (norm_nonneg _)
      _ = r * s * ‖θ‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine ⟨J.contDiff.contDiffAt, map_zero J, fun j hj1 _ => ?_⟩
  exact (envo_linear_deriv J 0 hj1).trans (hJ.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hD (by omega)) ht))

/-! ### 3. The mask of a coarse row -/

/-- Both ends of a bond are close to the first end of another bond. -/
lemma envo_bond_ends (m : ℕ) [NeZero m] (e f : TorusBond m) :
    torusSiteDist m (bondEnd1 e) (bondEnd1 f) ≤ symmBondDist m e f + 1 ∧
      torusSiteDist m (bondEnd1 e) (bondEnd2 f) ≤ symmBondDist m e f + 1 := by
  have h1 := torusSiteDist_bondEnds_le_one m e
  have h2 := torusSiteDist_bondEnds_le_one m f
  have h2' := h2
  rw [torusSiteDist_symm] at h2'
  unfold symmBondDist
  split_ifs with hef
  · subst hef
    rw [torusSiteDist_self]
    exact ⟨Nat.zero_le _, by omega⟩
  · have t1 := torusSiteDist_triangle m (bondEnd1 e) (bondEnd2 f) (bondEnd1 f)
    have t2 := torusSiteDist_triangle m (bondEnd1 e) (bondEnd2 e) (bondEnd1 f)
    have t3 := torusSiteDist_triangle m (bondEnd2 e) (bondEnd2 f) (bondEnd1 f)
    have t4 := torusSiteDist_triangle m (bondEnd1 e) (bondEnd1 f) (bondEnd2 f)
    have t5 := torusSiteDist_triangle m (bondEnd1 e) (bondEnd2 e) (bondEnd2 f)
    have t6 := torusSiteDist_triangle m (bondEnd2 e) (bondEnd1 f) (bondEnd2 f)
    unfold endpointMinDist
    constructor <;> omega

/-- The ends of a turned bond are the turned ends. -/
lemma envo_bondTurn_ends {n : ℕ} (κ : ZMod n) (g : Fin 8) (e : TorusBond n) :
    (bondEnd1 (bondTurn κ g e) = squareAct κ g (bondEnd1 e) ∧ bondEnd2 (bondTurn κ g e) = squareAct κ g (bondEnd2 e)) ∨
    (bondEnd1 (bondTurn κ g e) = squareAct κ g (bondEnd2 e) ∧
      bondEnd2 (bondTurn κ g e) = squareAct κ g (bondEnd1 e)) := by
  have h := squareAct_add κ g e.1 (bondStep n e.2)
  rw [squareAct_step] at h
  rw [bondEnd2_eq, bondEnd2_eq]
  unfold bondTurn bondEnd1
  split_ifs at h ⊢ with hn
  · right
    refine ⟨rfl, ?_⟩
    simp only
    rw [h, neg_add_cancel_right]
  · left
    refine ⟨rfl, ?_⟩
    simp only
    rw [h]

/-- The mask of a coarse row stays true near a configuration that is small on the support of an output tail. -/
lemma envo_mask_true {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (hE : Continuous (expG M 𝒟.T))
    (ht' : 0 < 𝒟.t')
    (hmask : 2 * Real.sqrt M.repDim ≤ 4 * 𝒟.t' * Real.exp ((𝒟.R' / 2 : ℝ) / maskLen 𝒟.fam)) (E : CoarseRow m)
    (X : Finset (TorusSite m)) (hX : ∀ Y, torusSiteDist m (coarseTurn m E.1 E.2.2) Y ≤ 𝒟.R' → Y ∈ X)
    {V : TorusConfig M m} (hV : SmallOnTorus M m (4 * 𝒟.t') X V) {r : ℕ} (v : Fin r → TorusSite m → Fin M.dim → ℝ) :
    ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), 𝒟.model.coarseMask m (4 * 𝒟.t') (moveCfg M 𝒟.T v θ V) E := by
  have hℓ : 0 < maskLen 𝒟.fam := div_pos (by norm_num) 𝒟.fam.hm_op
  set e : TorusBond m := (E.2.2, decide (E.2.1 = 3)) with he
  have key : ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), ∀ f : TorusBond m,
      torusBondChord M m (fun y => moveCfg M 𝒟.T v θ V (coarseTurn m E.1 y)) f ≤
        4 * 𝒟.t' * Real.exp ((symmBondDist m e f : ℝ) / maskLen 𝒟.fam) := by
    refine Filter.eventually_all.mpr fun f => ?_
    by_cases hd : (symmBondDist m e f : ℝ) < 𝒟.R' / 2
    · -- a bond near the row
      have hd' : symmBondDist m e f + 1 ≤ 𝒟.R' := by
        have h1 : 2 * (symmBondDist m e f : ℝ) < 𝒟.R' := by linarith
        have h2 : 2 * symmBondDist m e f < 𝒟.R' := by exact_mod_cast h1
        omega
      obtain ⟨d1, d2⟩ := envo_bond_ends m e f
      have hp : ∀ y, torusSiteDist m (bondEnd1 e) y ≤ symmBondDist m e f + 1 → coarseTurn m E.1 y ∈ X := fun y hy => by
        refine hX _ ?_
        have h1 : torusSiteDist m (coarseTurn m E.1 E.2.2) (coarseTurn m E.1 y) = torusSiteDist m E.2.2 y :=
          torusSiteDist_squareAct _ _ _ _
        rw [h1]; exact hy.trans hd'
      have hp1 := hp _ d1
      have hp2 := hp _ d2
      have hchord : M.chordDist (V (coarseTurn m E.1 (bondEnd1 f))) (V (coarseTurn m E.1 (bondEnd2 f))) < 4 * 𝒟.t' := by
        have h1 := bondTurn_chord M m 0 E.1 V f
        have h2 : torusBondChord M m V (bondTurn 0 E.1 f) < 4 * 𝒟.t' := by
          rcases envo_bondTurn_ends 0 E.1 f with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact hV _ (by rw [h3]; exact hp1) (by rw [h4]; exact hp2)
          · exact hV _ (by rw [h3]; exact hp2) (by rw [h4]; exact hp1)
        rw [h1] at h2
        exact h2
      have hc := (envo_chord_cont hE v V (coarseTurn m E.1 (bondEnd1 f)) (coarseTurn m E.1 (bondEnd2 f))).continuousAt
        (x := (0 : Fin r → ℝ))
      have h0 : M.chordDist (moveCfg M 𝒟.T v 0 V (coarseTurn m E.1 (bondEnd1 f)))
          (moveCfg M 𝒟.T v 0 V (coarseTurn m E.1 (bondEnd2 f))) < 4 * 𝒟.t' := by
        rw [moveCfg_zero]; exact hchord
      filter_upwards [hc.eventually (gt_mem_nhds h0)] with θ hθ
      have h5 : (1 : ℝ) ≤ Real.exp ((symmBondDist m e f : ℝ) / maskLen 𝒟.fam) := Real.one_le_exp (by positivity)
      exact hθ.le.trans (le_mul_of_one_le_right (by positivity) h5)
    · -- a bond far from the row
      push Not at hd
      refine Filter.Eventually.of_forall fun θ => ?_
      refine (chordDist_le_two_sqrt_repDim M _ _).trans (hmask.trans ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      exact div_le_div_of_nonneg_right hd hℓ.le
  filter_upwards [key] with θ hθ
  exact decide_eq_true hθ

/-! ### 4. Arithmetic -/

/-- Constant of the tails: `N` the size of a pair of spins, `C` the constant of its derivatives, `C₂` the constant of the
attached profile. -/
noncomputable def envoTailK (N C C₂ : ℝ) : ℝ := 4 * N + 2 * (envoE * (C * (12 * C₂) ^ 8)) + C

lemma envo_tail_fin {N C C₂ R B w τ P : ℝ} {r : ℕ} (hN : 0 ≤ N) (hC : 1 ≤ C) (hC₂ : 1 ≤ C₂) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (hw : 0 ≤ w) (hτ1 : τ ≤ 1) (h : envoTailK N C C₂ * R ^ 120 * w ≤ τ) (hr : r ≤ 8) (hP1 : 1 ≤ P)
    (hP : P ≤ 12 * C₂ * R ^ 2 * (R ^ 13 * B)) :
    w * N ≤ 1 ∧ 2 * (w * N) ≤ τ / 2 ∧ w * C ≤ 1 ∧ envoE * (w * C) * P ^ r ≤ B ^ 8 * (τ / 2) := by
  have hE := envo_one_le_E
  set a : ℝ := envoE * (C * (12 * C₂) ^ 8) with ha
  have ha0 : 0 ≤ a := by positivity
  have hR120 : (1 : ℝ) ≤ R ^ 120 := one_le_pow₀ hR
  set w' := R ^ 120 * w with hw'
  have h1 : w ≤ w' := le_mul_of_one_le_left hw hR120
  have hw'0 : 0 ≤ w' := hw.trans h1
  have hs : 4 * N * w' + 2 * (a * w') + C * w' ≤ τ := by
    have : envoTailK N C C₂ * R ^ 120 * w = 4 * N * w' + 2 * (a * w') + C * w' := by
      unfold envoTailK; rw [ha, hw']; ring
    linarith
  have p1 : 0 ≤ 4 * N * w' := by positivity
  have p2 : 0 ≤ a * w' := mul_nonneg ha0 hw'0
  have p3 : 0 ≤ C * w' := by positivity
  have q1 : w * N ≤ w' * N := mul_le_mul_of_nonneg_right h1 hN
  have q2 : w * C ≤ w' * C := mul_le_mul_of_nonneg_right h1 (by linarith)
  have q3 : 0 ≤ w * N := mul_nonneg hw hN
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have hP8 : P ^ r ≤ (12 * C₂ * R ^ 2 * (R ^ 13 * B)) ^ 8 :=
    (pow_le_pow_right₀ hP1 hr).trans (pow_le_pow_left₀ (by linarith) hP 8)
  have hwC : 0 ≤ envoE * (w * C) := by positivity
  calc envoE * (w * C) * P ^ r ≤ envoE * (w * C) * (12 * C₂ * R ^ 2 * (R ^ 13 * B)) ^ 8 :=
        mul_le_mul_of_nonneg_left hP8 hwC
    _ = B ^ 8 * (a * w') := by rw [ha, hw']; ring
    _ ≤ B ^ 8 * (τ / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end PCMMassGap
