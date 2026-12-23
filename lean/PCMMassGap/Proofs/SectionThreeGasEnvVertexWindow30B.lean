-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexGeom30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexChart30B
import Mathlib

/-!
# Section 3, the gas of one step: the window of the actual spins

`envv_win`: moved output spins, fine spins and angles near a block form a window `EnvWin`. A general pattern of seeds is
the case of no directions. `envv_ang`: the angles of the empty pattern along moved output spins and a moved field.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- An affine function of the parameters. -/
lemma envw_affine_jet {r d : ℕ} (c : Fin d → ℝ) (w : Fin r → Fin d → ℝ) {s D ω : ℝ} (hc : ‖c‖ ≤ s)
    (hw : ∀ i, ‖w i‖ ≤ ω) (hD : 0 ≤ D) (hs : (r : ℝ) * ω ≤ D * s) :
    EnvJet (fun θ : Fin r → ℝ => c + ∑ i, θ i • w i) 0 D s := by
  have hs0 : 0 ≤ s := (norm_nonneg c).trans hc
  let Λ : (Fin r → ℝ) →L[ℝ] (Fin d → ℝ) := ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i).smulRight (w i)
  have hΛ : ∀ θ, Λ θ = ∑ i, θ i • w i := fun θ => by
    simp only [Λ, sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  have hf : (fun θ : Fin r → ℝ => c + ∑ i, θ i • w i) = fun θ => c + Λ θ := funext fun θ => by rw [hΛ]
  have hnorm : ‖Λ‖ ≤ r * ω := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i).smulRight (w i)‖ ≤ ∑ _i : Fin r, ω := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [ContinuousLinearMap.norm_smulRight_apply]
          refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hw i)
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun θ => by
            rw [one_mul]; exact norm_le_pi_norm θ i
      _ = r * ω := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfd : fderiv ℝ (fun θ => c + Λ θ) = fun _ => Λ := by
    funext θ; rw [fderiv_const_add]; exact Λ.fderiv
  rw [hf]
  refine ⟨(contDiff_const.add Λ.contDiff).contDiffAt, fun j _ => ?_⟩
  rcases j with _ | j
  · rw [norm_iteratedFDeriv_zero, map_zero, add_zero, pow_zero, one_mul]; exact hc
  · rw [← norm_iteratedFDeriv_fderiv, hfd]
    rcases j with _ | j
    · rw [norm_iteratedFDeriv_zero, zero_add, pow_one]; exact hnorm.trans hs
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j), Pi.zero_apply, norm_zero]; positivity

/-- **The window.** -/
theorem envv_win (hT : IsLieFrame M T) (ch : LieChart M T) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {σ : ℝ} (𝒟 : GasData M σ) {B A c : ℝ} {n : ℕ}, 𝒟.EnvNums T B A c n → C₀ ≤ A → 10 ≤ n →
    ∀ (m : ℕ) [NeZero m] {Pt : Finset (Seed m 𝒟.L)} {Y₀ : TorusSite m}, 𝒟.EnvFar m Pt Y₀ →
    ∀ (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
      (Z : (Fin r → ℝ) → GasData.Field M m 𝒟.L) {B' D : ℝ}, 0 ≤ B' →
      (∀ Y d, 𝒟.L * torusSiteDist m Y Y₀ ≤ 𝒟.R + 100 * 𝒟.L → torusBondChord M m V (Y, d) ≤ 4 * 𝒟.t') →
      (∀ i Y a, 𝒟.L * torusSiteDist m Y Y₀ ≤ 𝒟.R + 100 * 𝒟.L → |v i Y a| ≤ 𝒟.t' * B') → C₀ * (r * B') ≤ D →
      (∀ x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R), EnvJet (fun θ => 𝒟.ang m Pt (moveCfg M T v θ V) u (Z θ) x) 0 D 𝒟.envSize) →
      ∃ y, EnvWin T (fun θ => moveCfg M T v θ V) (fun θ => 𝒟.spins m Pt (moveCfg M T v θ V) u (Z θ))
        (fun θ => 𝒟.ang m Pt (moveCfg M T v θ V) u (Z θ)) y Y₀ 𝒟.envRad 0 D 𝒟.envSize := by
  obtain ⟨r₁, C, hr₁, hC, hch⟩ := envv_chart hT ch
  refine ⟨8 * C + 8 / r₁, by have := div_pos (by norm_num : (0 : ℝ) < 8) hr₁; linarith, ?_⟩
  intro σ 𝒟 B A c n hN hA hn m _ Pt Y₀ hfar r v V u Z B' D hB' hV hv hD hang
  have hq : 0 < 8 / r₁ := div_pos (by norm_num) hr₁
  have hA8 : 8 * C ≤ A := by linarith
  have hAr : 8 / r₁ ≤ A := by linarith
  have ht := hN.t_pos
  have ht' := hN.t'_pos
  have htt := hN.t'_le
  have hRA := hN.A_le_R
  have hR1 : (1 : ℝ) ≤ 𝒟.R := hN.one_le_A.trans hRA
  have hR0 : (0 : ℝ) < 𝒟.R := by linarith
  have hRL := 𝒟.envv_L_le_R hN.rng
  have hL : 6 ≤ 𝒟.L := hN.six_le
  have hRt : 𝒟.R * 𝒟.t ≤ 𝒟.R ^ n * 𝒟.t :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hR1 (by omega)) ht.le
  have hsm : A * (𝒟.R * 𝒟.t) ≤ 1 := (mul_le_mul_of_nonneg_left hRt (by linarith [hN.one_le_A])).trans hN.small
  have hRt0 : 0 < 𝒟.R * 𝒟.t := mul_pos hR0 ht
  have hRt1 : 𝒟.R * 𝒟.t ≤ 1 := (le_mul_of_one_le_left hRt0.le hN.one_le_A).trans hsm
  have hsize : 𝒟.envSize = (𝒟.R : ℝ) ^ 10 * 𝒟.t := rfl
  have hs0 : 0 < 𝒟.envSize := by rw [hsize]; positivity
  -- the coarse radius
  obtain ⟨k, hk⟩ : ∃ k, k = 𝒟.envRad / 𝒟.L := ⟨_, rfl⟩
  have hkL : 𝒟.L * k ≤ 𝒟.R + 4 * 𝒟.L := by rw [hk]; exact Nat.mul_div_le _ _
  have hkiff : ∀ d : ℕ, 𝒟.L * d ≤ 𝒟.envRad → d ≤ k := fun d hd => by
    rw [hk, Nat.le_div_iff_mul_le (by omega), mul_comm]; exact hd
  have hkR : k + 1 ≤ 𝒟.R := by
    have h1 : 6 * k ≤ 𝒟.L * k := Nat.mul_le_mul_right k hL
    omega
  have hkR' : (k : ℝ) + 1 ≤ 𝒟.R := by exact_mod_cast hkR
  have hnear : ∀ d : ℕ, d ≤ k → 𝒟.L * d ≤ 𝒟.R + 100 * 𝒟.L := fun d hd =>
    ((Nat.mul_le_mul_left _ hd).trans hkL).trans (by omega)
  have hkt : (k + 1) * (4 * 𝒟.t') ≤ 8 * (𝒟.R * 𝒟.t) := by
    calc (k + 1) * (4 * 𝒟.t') ≤ 𝒟.R * (4 * (2 * 𝒟.t)) :=
          mul_le_mul hkR' (by linarith) (by positivity) hR0.le
      _ = _ := by ring
  have hkr : (k + 1) * (4 * 𝒟.t') ≤ r₁ := by
    refine hkt.trans ?_
    have h1 : 8 / r₁ * (𝒟.R * 𝒟.t) ≤ 1 := (mul_le_mul_of_nonneg_right hAr hRt0.le).trans hsm
    calc 8 * (𝒟.R * 𝒟.t) = r₁ * (8 / r₁ * (𝒟.R * 𝒟.t)) := by field_simp
      _ ≤ r₁ * 1 := mul_le_mul_of_nonneg_left h1 hr₁.le
      _ = r₁ := mul_one _
  obtain ⟨y, hy, hyV⟩ := hch Y₀ k (4 * 𝒟.t') (𝒟.t' * B') (by linarith) (mul_nonneg ht'.le hB') r v V
    (fun z d hz => hV z d (hnear _ hz)) (fun i Y a hY => hv i Y a (hnear _ hY)) hkr
  have hrB : 0 ≤ (r : ℝ) * B' := mul_nonneg (Nat.cast_nonneg _) hB'
  have hCD : C * (r * B') ≤ D := (mul_le_mul_of_nonneg_right (by linarith) hrB).trans hD
  have hD0 : 0 ≤ D := (mul_nonneg (by linarith) hrB).trans hCD
  have ht's : 𝒟.t' ≤ 𝒟.envSize := by
    have h1 : 𝒟.R * 𝒟.t ≤ 𝒟.envSize := by
      rw [hsize]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hR1 (by norm_num)) ht.le
    have h2 : 2 * 𝒟.t ≤ 𝒟.R * 𝒟.t := mul_le_mul_of_nonneg_right (by linarith) ht.le
    linarith
  have ht'1 : 𝒟.t' ≤ 1 := by
    have h2 : 2 * 𝒟.t ≤ 𝒟.R * 𝒟.t := mul_le_mul_of_nonneg_right (by linarith) ht.le
    linarith
  refine ⟨y, hD0, hs0, fun Y => ⟨(hy Y).1, fun j hj => ?_⟩, fun Y hY => hyV Y (hkiff _ hY), ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [norm_iteratedFDeriv_zero, pow_zero, one_mul]
      refine (hy Y).2.1.trans ?_
      calc C * ((k + 1) * (4 * 𝒟.t')) ≤ C * (8 * (𝒟.R * 𝒟.t)) := mul_le_mul_of_nonneg_left hkt (by linarith)
        _ = 8 * C * (𝒟.R * 𝒟.t) := by ring
        _ ≤ 𝒟.R * (𝒟.R * 𝒟.t) := mul_le_mul_of_nonneg_right (hA8.trans hRA) hRt0.le
        _ = (𝒟.R : ℝ) ^ 2 * 𝒟.t := by ring
        _ ≤ (𝒟.R : ℝ) ^ 10 * 𝒟.t := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR1 (by norm_num)) ht.le
    · refine ((hy Y).2.2 j hj0 hj).trans ?_
      calc (C * (r * (𝒟.t' * B'))) ^ j = (C * (r * B')) ^ j * 𝒟.t' ^ j := by rw [← mul_pow]; congr 1; ring
        _ ≤ D ^ j * 𝒟.t' ^ j := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (mul_nonneg (by linarith) hrB) hCD j) (pow_nonneg ht'.le j)
        _ ≤ D ^ j * 𝒟.envSize := mul_le_mul_of_nonneg_left
            ((pow_le_of_le_one ht'.le ht'1 (by omega)).trans ht's) (pow_nonneg hD0 j)
  · intro x z hz hx
    refine hang x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, hx.trans ?_⟩)
    unfold GasData.envRad; omega
  · intro x z hz hx
    have hhole : x ∉ 𝒟.hole m Pt := 𝒟.envv_not_hole_rad m hfar hz hx
    refine Eventually.of_forall fun θ => ?_
    unfold GasData.spins
    rw [ite_eq_right hhole, hN.T_eq]

/-- The conclusion of `mean_along` for the data of one step. -/
def GasData.MeanAlong {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] : Prop :=
  ∀ (x : TorusSite (m * 𝒟.L)) (X : Finset (TorusSite m)),
    (∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 4 → Y ∈ X) →
    ∀ B : ℝ, 1 ≤ B → ∀ (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ),
      (∀ k, ∀ Y ∈ X, ∑ a, v k Y a ^ 2 ≤ (𝒟.t' * B) ^ 2) →
      ∀ V : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.t') X V → ∀ u,
        ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => 𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x) 0 ∧
        (r ≤ 8 → ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun θ : Fin r → ℝ =>
          𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x) 0‖ ≤ (𝒟.R * B) ^ j * (𝒟.R ^ 9 * 𝒟.t))

/-- **Angles of the empty pattern.** They are continuous. Below the cutoff they have the size of the window, and at
most eight directions cost a factor `R B` for each derivative. -/
theorem envv_ang {σ : ℝ} (𝒟 : GasData M σ) {B A c C₀ : ℝ} {n : ℕ} (hN : 𝒟.EnvNums T B A c n) (hA : 100 * C₀ ≤ A)
    (hC₀ : 1 ≤ C₀) (m : ℕ) [NeZero m] (hmean : 𝒟.MeanAlong m) {Y₀ : TorusSite m} {X : Finset (TorusSite m)}
    (hX : ∀ Y, Y ∈ X ↔ torusSiteDist m Y₀ Y ≤ 𝒟.R') {B' : ℝ} (hB' : 1 ≤ B') (r : ℕ)
    (v : Fin r → TorusSite m → Fin M.dim → ℝ) (z : Fin r → GasData.Field M m 𝒟.L)
    (hv : ∀ i, ∀ Y ∈ X, ∑ a, v i Y a ^ 2 ≤ (𝒟.t' * B') ^ 2)
    (hz : ∀ i x, blockOfFine m 𝒟.L x ∈ X → ∑ a, z i (x, a) ^ 2 ≤ (𝒟.p * B') ^ 2)
    (V : TorusConfig M m) (hV : SmallOnTorus M m (4 * 𝒟.t') X V) (u : TorusConfig M (m * 𝒟.L))
    (Z : GasData.Field M m 𝒟.L) :
    ∃ D : ℝ, 0 ≤ D ∧ C₀ * (r * B') ≤ D ∧ (r ≤ 8 → D ≤ 𝒟.R * B') ∧
      (∀ x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R), ContinuousAt
        (fun θ => 𝒟.ang m ∅ (moveCfg M T v θ V) u (Z + ∑ i, θ i • z i) x) 0) ∧
      ((∀ x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R), ∑ a, 𝒟.ang m ∅ V u Z x a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2) →
        ∀ x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R),
          EnvJet (fun θ => 𝒟.ang m ∅ (moveCfg M T v θ V) u (Z + ∑ i, θ i • z i) x) 0 D 𝒟.envSize) := by
  have hT := hN.T_eq
  subst hT
  have ht := hN.t_pos
  have hRA := hN.A_le_R
  have hR1 : (1 : ℝ) ≤ 𝒟.R := hN.one_le_A.trans hRA
  have hR100 : 100 * C₀ ≤ 𝒟.R := hA.trans hRA
  have hR2 : (100 : ℝ) ≤ 𝒟.R := by linarith
  have hR0 : (0 : ℝ) < 𝒟.R := by linarith
  have hRL := 𝒟.envv_L_le_R hN.rng
  have hL : 6 ≤ 𝒟.L := hN.six_le
  have hB0 : 0 ≤ B' := by linarith
  have hsize : 𝒟.envSize = (𝒟.R : ℝ) ^ 10 * 𝒟.t := rfl
  have hs0 : 0 < 𝒟.envSize := by rw [hsize]; positivity
  -- the prediction reads output spins of `X` only
  have hball : ∀ x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R), ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 4 → Y ∈ X := by
    intro x hx Y hY
    obtain ⟨w, hw, hd⟩ := (Finset.mem_filter.mp hx).2
    have h1 := envv_block_dist (m := m) (L := 𝒟.L) w x
    rw [hw] at h1
    have h2 := torusSiteDist_triangle m Y₀ (blockOfFine m 𝒟.L x) Y
    have h3 : torusSiteDist m Y₀ (blockOfFine m 𝒟.L x) ≤ 2 ∨
        6 * (torusSiteDist m Y₀ (blockOfFine m 𝒟.L x) - 2) ≤ 2 * 𝒟.R := by
      rcases Nat.le_total (torusSiteDist m Y₀ (blockOfFine m 𝒟.L x)) 2 with h | h
      · exact Or.inl h
      · right
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
        rw [he] at h1 ⊢
        have h4 : 6 * e ≤ 𝒟.L * e := Nat.mul_le_mul_right e hL
        have h5 : 𝒟.L * (2 + e) = 2 * 𝒟.L + 𝒟.L * e := by ring
        omega
    have h6 := hN.R_le
    rw [hX]
    omega
  have hform : ∀ x, (fun θ : Fin r → ℝ => 𝒟.ang m ∅ (moveCfg M 𝒟.T v θ V) u (Z + ∑ i, θ i • z i) x) =
      fun θ => 𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x +
        ((Real.sqrt 𝒟.b⁻¹ • fun a => Z (x, a)) + ∑ i, θ i • (Real.sqrt 𝒟.b⁻¹ • fun a => z i (x, a))) := by
    intro x
    funext θ
    rw [𝒟.spin_ang_empty_eq m]
    congr 1
    funext a
    simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply,
      WithLp.ofLp_sum, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hzero : ∀ x, 𝒟.ang m ∅ (moveCfg M 𝒟.T v 0 V) u (Z + ∑ i, (0 : Fin r → ℝ) i • z i) x = 𝒟.ang m ∅ V u Z x := by
    intro x
    rw [moveCfg_zero, show Z + ∑ i, (0 : Fin r → ℝ) i • z i = Z by simp]
  have hdir : ∀ x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R), ∀ i, ‖Real.sqrt 𝒟.b⁻¹ • fun a => z i (x, a)‖ ≤ 2 * 𝒟.t * B' := by
    intro x hx i
    have hxX : blockOfFine m 𝒟.L x ∈ X := hball x hx _ (by rw [torusSiteDist_self]; exact Nat.zero_le _)
    have h1 : ‖fun a => z i (x, a)‖ ≤ 𝒟.p * B' := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hN.p_pos.le hB0)).mpr fun a => ?_
      rw [Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq ?_ (mul_nonneg hN.p_pos.le hB0)
      exact (Finset.single_le_sum (f := fun a => z i (x, a) ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a)).trans
        (hz i x hxX)
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc _ ≤ Real.sqrt 𝒟.b⁻¹ * (𝒟.p * B') := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = Real.sqrt 𝒟.b⁻¹ * 𝒟.p * B' := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hN.noise hB0
  have hdiff : ∀ x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R), ContDiffAt ℝ 8
      (fun θ => 𝒟.ang m ∅ (moveCfg M 𝒟.T v θ V) u (Z + ∑ i, θ i • z i) x) 0 := by
    intro x hx
    rw [hform x]
    refine (hmean x X (hball x hx) B' hB' r v hv V hV u).1.add (contDiffAt_const.add ?_)
    refine ContDiffAt.sum fun i _ => ?_
    exact ContDiffAt.fun_smul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i).contDiff.contDiffAt contDiffAt_const
  have hsz : (∀ x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R), ∑ a, 𝒟.ang m ∅ V u Z x a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2) →
      ∀ x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R), ‖𝒟.ang m ∅ V u Z x‖ ≤ 2 * (𝒟.R * 𝒟.t) := by
    intro hall x hx
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h2 := Finset.single_le_sum (f := fun a => 𝒟.ang m ∅ V u Z x a ^ 2) (fun a _ => sq_nonneg _)
      (Finset.mem_univ a)
    nlinarith [hall x hx, sq_nonneg (𝒟.R * 𝒟.t)]
  have h2Rt : 2 * (𝒟.R * 𝒟.t) ≤ (𝒟.R : ℝ) ^ 9 * 𝒟.t := by
    calc 2 * (𝒟.R * 𝒟.t) ≤ 𝒟.R * (𝒟.R * 𝒟.t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (𝒟.R : ℝ) ^ 2 * 𝒟.t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR1 (by norm_num)) ht.le
  have h9 : 3 * ((𝒟.R : ℝ) ^ 9 * 𝒟.t) ≤ 𝒟.envSize := by
    calc 3 * ((𝒟.R : ℝ) ^ 9 * 𝒟.t) ≤ 𝒟.R * ((𝒟.R : ℝ) ^ 9 * 𝒟.t) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [hsize]; ring
  by_cases hr : r ≤ 8
  · have hr8 : (r : ℝ) ≤ 8 := by exact_mod_cast hr
    refine ⟨𝒟.R * B', by positivity, ?_, fun _ => le_rfl, fun x hx => (hdiff x hx).continuousAt, fun hall x hx => ?_⟩
    · calc C₀ * (r * B') ≤ C₀ * (8 * B') := by gcongr
        _ = 8 * C₀ * B' := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hB0
    · obtain ⟨hm1, hm2⟩ := hmean x X (hball x hx) B' hB' r v hv V hV u
      have hm : EnvJet (fun θ : Fin r → ℝ => 𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x) 0 (𝒟.R * B') ((𝒟.R : ℝ) ^ 9 * 𝒟.t) :=
        ⟨hm1, hm2 hr⟩
      have hm0 := envv_jet_size hm
      rw [moveCfg_zero] at hm0
      have hc : ‖Real.sqrt 𝒟.b⁻¹ • fun a => Z (x, a)‖ ≤ 2 * ((𝒟.R : ℝ) ^ 9 * 𝒟.t) := by
        have h1 : (Real.sqrt 𝒟.b⁻¹ • fun a => Z (x, a)) = 𝒟.ang m ∅ V u Z x - 𝒟.mean m ∅ V u x := by
          rw [𝒟.spin_ang_empty_eq m, add_sub_cancel_left]
        rw [h1]
        have h2 := norm_sub_le (𝒟.ang m ∅ V u Z x) (𝒟.mean m ∅ V u x)
        have h3 := hsz hall x hx
        linarith
      have hw := envw_affine_jet (r := r) (Real.sqrt 𝒟.b⁻¹ • fun a => Z (x, a))
        (fun i => Real.sqrt 𝒟.b⁻¹ • fun a => z i (x, a)) (D := 𝒟.R * B') hc (hdir x hx) (by positivity) (by
          have h1 : 𝒟.t ≤ (𝒟.R : ℝ) ^ 9 * 𝒟.t := le_mul_of_one_le_left ht.le (one_le_pow₀ hR1)
          calc (r : ℝ) * (2 * 𝒟.t * B') ≤ 8 * (2 * 𝒟.t * B') := by gcongr
            _ = 16 * B' * 𝒟.t := by ring
            _ ≤ 𝒟.R * B' * 𝒟.t := by gcongr; linarith
            _ ≤ 𝒟.R * B' * (2 * ((𝒟.R : ℝ) ^ 9 * 𝒟.t)) := by gcongr; linarith)
      rw [hform x]
      exact envv_jet_mono (by positivity) le_rfl (by linarith) (envv_jet_add hm hw)
  · -- many directions: any finite cost is allowed
    let F : TorusSite (m * 𝒟.L) → (Fin r → ℝ) → Fin M.dim → ℝ := fun x θ =>
      𝒟.ang m ∅ (moveCfg M 𝒟.T v θ V) u (Z + ∑ i, θ i • z i) x
    let Q : ℝ := ∑ x, ∑ j ∈ Finset.range 9, ‖iteratedFDeriv ℝ j (F x) 0‖ / 𝒟.envSize
    have hQ : ∀ x, ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (F x) 0‖ / 𝒟.envSize ≤ Q := by
      intro x j hj
      have h0 : ∀ x j, 0 ≤ ‖iteratedFDeriv ℝ j (F x) 0‖ / 𝒟.envSize := fun x j => by positivity
      exact (Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j (F x) 0‖ / 𝒟.envSize) (fun j _ => h0 x j)
        (Finset.mem_range.mpr (by omega))).trans
        (Finset.single_le_sum (f := fun x => ∑ j ∈ Finset.range 9, ‖iteratedFDeriv ℝ j (F x) 0‖ / 𝒟.envSize)
          (fun x _ => Finset.sum_nonneg fun j _ => h0 x j) (Finset.mem_univ x))
    have hrB : 0 ≤ C₀ * (r * B') := by positivity
    have hQ0 : 0 ≤ Q := by positivity
    refine ⟨C₀ * (r * B') + (1 + Q), by positivity, by linarith, fun h => absurd h hr,
      fun x hx => (hdiff x hx).continuousAt, fun hall x hx => ⟨hdiff x hx, fun j hj => ?_⟩⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [norm_iteratedFDeriv_zero, pow_zero, one_mul, hzero x]
      exact (hsz hall x hx).trans (by linarith)
    · have h1 := hQ x j hj
      rw [div_le_iff₀ hs0] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hs0.le)
      exact (by linarith : Q ≤ C₀ * (r * B') + (1 + Q)).trans (le_self_pow₀ (by linarith) (by omega))

end PCMMassGap
