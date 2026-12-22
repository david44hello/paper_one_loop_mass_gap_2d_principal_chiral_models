-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumChart30B
import Mathlib

/-!
# Section 3, the vacuum part: from normalized angles to spins

`chart_jet`: eight derivatives in the normalized angles on the ball give eight normalized derivatives in the
spins, with a loss that is a fixed power of `R'` and of `(log H')^P`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ContDiff
open MeasureTheory Classical Filter
open Extract (path latNorm_nonneg)

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-! ### 1. Preparation -/

lemma vac_continuous_expG (hT : IsLieFrame M T) : Continuous (expG M T) := by
  obtain ⟨r₀, hr₀, W₀, hW₀, h1W, ψ, expMap, c₀, hc₀, -, -, hexpc, -, -, hρ, -⟩ :=
    exists_local_exp_haar_chart M T hT.skew hT.orth hT.exp_mem hT.mem_span hT.closed
  have hE : expMap = expG M T := by
    funext y; apply M.ρ_faithful; rw [hρ, hT.rho_expG]
  exact hE ▸ hexpc

lemma continuous_moveCfg (hT : IsLieFrame M T) {S : Type*} {r : ℕ} (v : Fin r → S → Fin M.dim → ℝ) (q : S → M.G)
    (x : S) : Continuous fun θ : Fin r → ℝ => moveCfg M T v θ q x := by
  unfold moveCfg
  refine ((vac_continuous_expG hT).comp (continuous_pi fun a => ?_)).mul continuous_const
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

lemma chord_ratio (M : PCMGroupRep) (u v : M.G) : M.chordDist (u * v⁻¹) 1 = M.chordDist u v := by
  have h := chordDist_mul_right M u v v⁻¹
  rwa [mul_inv_cancel] at h

/-- Fields on a finite set of sites, extended by zero. -/
noncomputable def extSet (X : Finset LatticeSite) {d : ℕ} (y : {x // x ∈ X} → Fin d → ℝ) :
    LatticeSite → Fin d → ℝ := fun x => if h : x ∈ X then y ⟨x, h⟩ else 0

/-! ### 2. The change of variables with explicit constants -/

/-- Eight derivatives in the angles `y`, where the spins are `exp(g y)`, give derivatives along moves of the spins.
All sizes are explicit. -/
theorem exists_chart_change (hT : IsLieFrame M T) : ∃ (r₁ K : ℝ), 0 < r₁ ∧ 1 ≤ K ∧
    ∀ (X : Finset LatticeSite) (f : (LatticeSite → M.G) → ℝ), ((0, 0) : LatticeSite) ∈ X → DependsOnSites X f →
    (∀ (u v : M.G) q, f (fun x => u * q x * v) = f q) → ∀ (g : ℝ), 0 < g → g ≤ 1 →
    ∀ (D : Set ({x // x ∈ X} → Fin M.dim → ℝ)) (B : ℝ),
    JetLe D B (fun y : {x // x ∈ X} → Fin M.dim → ℝ => f fun x => expG M T fun a => g * extSet X y x a) →
    ∀ (q : LatticeSite → M.G) (c : ℝ), 0 ≤ c → c < r₁ → (∀ x ∈ X, M.chordDist (q x) (q (0, 0)) ≤ c) →
    (∀ y : {x // x ∈ X} → Fin M.dim → ℝ, (∀ x, g * ‖y x‖ ≤ K * c) →
      (∀ x x', g * ‖y x - y x'‖ ≤ K * M.chordDist (q x.1) (q x'.1)) → y ∈ D) →
    ∀ (r : ℕ) (v : Fin r → LatticeSite → Fin M.dim → ℝ) (S : ℝ), g ≤ S → (∀ i, ∀ x ∈ X, ∀ a, |v i x a| ≤ S) →
      ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => f (moveCfg M T v θ q)) 0 ∧
      (r ≤ 8 → ‖iteratedFDeriv ℝ r (fun θ : Fin r → ℝ => f (moveCfg M T v θ q)) 0‖ ≤ K * B * (K * (S / g)) ^ r) := by
  obtain ⟨Lg, r₁, C₁, hr₁, hC₁, hLg, hLd, hLn, hLe⟩ := exists_logChart hT
  obtain ⟨C, hC, hrel⟩ := exists_relVec_bound hT
  have hfac : ∀ i : ℕ, i ≤ 8 → ((i.factorial : ℕ) : ℝ) ≤ 40320 := fun i hi => by
    exact_mod_cast (Nat.factorial_le hi).trans (le_of_eq (by decide))
  refine ⟨r₁, 40320 * C₁ * (C * 8), hr₁, ?_, ?_⟩
  · nlinarith [mul_le_mul hC₁ hC zero_le_one (by linarith : (0 : ℝ) ≤ C₁)]
  intro X f h0 hloc hspin g hg hg1 D B hJ q c hc hcr hq hKc r v S hgS hv
  have hS0 : 0 ≤ S := hg.le.trans hgS
  set K := 40320 * C₁ * (C * 8) with hK
  have hCC : 1 ≤ C₁ * C := one_le_mul_of_one_le_of_one_le hC₁ hC
  have hK1 : C₁ ≤ K := by nlinarith
  -- the angles as functions of the parameters
  let Y : (Fin r → ℝ) → {x // x ∈ X} → Fin M.dim → ℝ := fun θ x => g⁻¹ • Lg (relVec T x.1 v q θ)
  have hrel0 : ∀ x ∈ X, relVec T x v q 0 ∈ Metric.ball (0 : Fin M.dim → ℝ) r₁ ∧ ‖relVec T x v q 0‖ ≤ c ∧
      M.chordDist (q x * (q (0, 0))⁻¹) 1 < r₁ := fun x hx => by
    have h1 : relVec T x v q 0 = tanCoord T (q x * (q (0, 0))⁻¹) := by
      unfold relVec; rw [moveCfg_zero v q]
    have h2 : M.chordDist (q x * (q (0, 0))⁻¹) 1 ≤ c := by rw [chord_ratio]; exact hq x hx
    refine ⟨h1 ▸ (hLe _ (h2.trans_lt hcr)).1, ?_, h2.trans_lt hcr⟩
    rw [h1]
    exact (norm_tanCoord_le hT _).trans h2
  have hrelx := fun x (hx : x ∈ X) => hrel r v q x S hS0 (fun i a => hv i x hx a) (fun i a => hv i (0, 0) h0 a)
  -- derivatives of the angles
  have hLc : ∀ x ∈ X, ContDiffAt ℝ 8 (Lg ∘ relVec T x v q) 0 := fun x hx =>
    (hLg.contDiffAt (Metric.isOpen_ball.mem_nhds (hrel0 x hx).1)).comp 0 (hrelx x hx).1.contDiffAt
  have hYx : ∀ x : {x // x ∈ X}, ContDiffAt ℝ 8 (fun θ => Y θ x) 0 := fun x =>
    (hLc x.1 x.2).const_smul g⁻¹
  have hYc : ContDiffAt ℝ 8 Y 0 := contDiffAt_pi.mpr hYx
  have hgi : 1 ≤ g⁻¹ := (one_le_inv₀ hg).mpr hg1
  have hYd : ∀ i : ℕ, 1 ≤ i → i ≤ 8 → r ≤ 8 → ‖iteratedFDeriv ℝ i Y 0‖ ≤ (K * (S / g)) ^ i := by
    intro i hi1 hi hr
    have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hi
    refine norm_iteratedFDeriv_pi_le hYc hi (by positivity) fun x => ?_
    have h1 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := i) (a := g⁻¹) (x := (0 : Fin r → ℝ))
      ((hLc x.1 x.2).of_le hi')
    change ‖iteratedFDeriv ℝ i (g⁻¹ • (Lg ∘ relVec T x.1 v q)) 0‖ ≤ _
    rw [h1, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 := norm_iteratedFDeriv_comp_at (n := i) hi
      (hLg.contDiffAt (Metric.isOpen_ball.mem_nhds (hrel0 x.1 x.2).1)) (hrelx x.1 x.2).1.contDiffAt
      (C := C₁) (D := C * (r * S)) (fun j hj => hLd _ (hrel0 x.1 x.2).1 j (hj.trans hi))
      (fun j hj1 hj => (hrelx x.1 x.2).2 j hj1 (hj.trans hi))
    have h3 : C * (r * S) ≤ C * 8 * S := by
      have h4 : (r : ℝ) ≤ 8 := by exact_mod_cast hr
      calc C * (r * S) = C * S * r := by ring
        _ ≤ C * S * 8 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    calc g⁻¹ * ‖iteratedFDeriv ℝ i (Lg ∘ relVec T x.1 v q) 0‖
        ≤ g⁻¹ * (40320 * C₁ * (C * 8 * S) ^ i) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hfac i hi) (by linarith))
            (pow_le_pow_left₀ (by positivity) h3 i) (by positivity) (by positivity)
      _ ≤ g⁻¹ ^ i * ((40320 * C₁) ^ i * (C * 8 * S) ^ i) := by
          refine mul_le_mul (le_self_pow₀ hgi (by omega)) (mul_le_mul_of_nonneg_right
            (le_self_pow₀ (by linarith) (by omega)) (by positivity)) (by positivity) (by positivity)
      _ = _ := by rw [← mul_pow, ← mul_pow, hK]; congr 1; rw [div_eq_mul_inv]; ring
  -- the starting point
  have hY0 : Y 0 ∈ D := by
    refine hKc (Y 0) (fun x => ?_) fun x x' => ?_
    · change g * ‖g⁻¹ • Lg (relVec T x.1 v q 0)‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc, mul_inv_cancel₀ hg.ne', one_mul]
      exact (hLn _ (hrel0 x.1 x.2).1).trans (mul_le_mul hK1 (hrel0 x.1 x.2).2.1 (norm_nonneg _) (by linarith))
    · change g * ‖g⁻¹ • Lg (relVec T x.1 v q 0) - g⁻¹ • Lg (relVec T x'.1 v q 0)‖ ≤ _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc, mul_inv_cancel₀ hg.ne', one_mul]
      have h1 := (convex_ball (0 : Fin M.dim → ℝ) r₁).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Lg)
        (C := C₁) (fun w hw => (hLg.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num))
        (fun w hw => by rw [← norm_iteratedFDeriv_one]; exact hLd w hw 1 (by norm_num))
        (hrel0 x'.1 x'.2).1 (hrel0 x.1 x.2).1
      refine h1.trans (mul_le_mul hK1 ?_ (norm_nonneg _) (by linarith))
      refine (pi_norm_le_iff_of_nonneg (Extract.chord_nonneg M _ _)).mpr fun a => ?_
      have h2 : relVec T x.1 v q 0 a - relVec T x'.1 v q 0 a =
          frobInner (T a) ((M.ρ (q x.1) - M.ρ (q x'.1)) * M.ρ (q (0, 0))⁻¹) := by
        unfold relVec tanCoord
        rw [moveCfg_zero v q]
        have h6 := (Extract.pairL (T a)).map_sub (M.ρ (q x.1 * (q (0, 0))⁻¹) - 1) (M.ρ (q x'.1 * (q (0, 0))⁻¹) - 1)
        refine h6.symm.trans (congrArg (frobInner (T a)) ?_)
        rw [map_mul, map_mul, sub_mul]; abel
      have h3 := abs_frobInner_le_sqrt_mul (T a) ((M.ρ (q x.1) - M.ρ (q x'.1)) * M.ρ (q (0, 0))⁻¹)
      have h4 : frobNormSq (T a) = 1 := by unfold frobNormSq; rw [hT.orth, ite_eq_left rfl]
      have h5 : frobNormSq ((M.ρ (q x.1) - M.ρ (q x'.1)) * M.ρ (q (0, 0))⁻¹) =
          frobNormSq (M.ρ (q x.1) - M.ρ (q x'.1)) :=
        by
          have h6 := frobNormSq_unitary 1 (M.ρ (q x.1) - M.ρ (q x'.1)) (M.ρ (q (0, 0))⁻¹) (by simp)
            (rho_mul_conjTranspose M _)
          rwa [one_mul] at h6
      rw [h4, Real.sqrt_one, one_mul, h5] at h3
      rw [Pi.sub_apply, Real.norm_eq_abs, h2]
      exact h3
  -- the function in the angles
  set Ψ : ({x // x ∈ X} → Fin M.dim → ℝ) → ℝ := fun y => f fun x => expG M T fun a => g * extSet X y x a with hΨ
  have heq : (fun θ : Fin r → ℝ => f (moveCfg M T v θ q)) =ᶠ[nhds 0] Ψ ∘ Y := by
    have h1 : ∀ x ∈ X, ∀ᶠ θ : Fin r → ℝ in nhds 0,
        M.chordDist (moveCfg M T v θ q x * (moveCfg M T v θ q (0, 0))⁻¹) 1 < r₁ := fun x hx => by
      have h2 : Continuous fun θ : Fin r → ℝ =>
          M.chordDist (moveCfg M T v θ q x * (moveCfg M T v θ q (0, 0))⁻¹) 1 :=
        (continuous_chord_one M).comp ((continuous_moveCfg hT v q x).mul (continuous_moveCfg hT v q (0, 0)).inv)
      refine h2.continuousAt.eventually_lt continuousAt_const ?_
      rw [moveCfg_zero v q]
      exact (hrel0 x hx).2.2
    filter_upwards [(eventually_all_finset X).mpr h1] with θ hθ
    have h3 : f (moveCfg M T v θ q) = f fun x => 1 * moveCfg M T v θ q x * (moveCfg M T v θ q (0, 0))⁻¹ :=
      (hspin 1 _ _).symm
    rw [h3]
    refine hloc _ _ fun x hx => ?_
    have h4 := (hLe _ (hθ x hx)).2
    change 1 * _ * _ = expG M T fun a => g * extSet X (Y θ) x a
    rw [one_mul, ← h4]
    congr 1
    funext a
    unfold extSet
    rw [dite_eq_left hx]
    change Lg _ a = g * (g⁻¹ * Lg (relVec T x v q θ) a)
    rw [← mul_assoc, mul_inv_cancel₀ hg.ne', one_mul]
    rfl
  obtain ⟨hJc, hJb⟩ := hJ (Y 0) hY0
  refine ⟨(hJc.comp 0 hYc).congr_of_eventuallyEq heq, fun hr => ?_⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (hJb 0 (by norm_num))
  rw [(heq.iteratedFDeriv ℝ r).eq_of_nhds]
  refine (norm_iteratedFDeriv_comp_at hr hJc hYc (C := B) (D := K * (S / g))
    (fun i hi => hJb i (hi.trans hr)) fun i hi1 hi => hYd i hi1 (hi.trans hr) hr).trans ?_
  have hK2 : 40320 ≤ K := by nlinarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((hfac r hr).trans hK2) hB) (by positivity)

/-! ### 3. The statement for the data of the step -/

/-- **From angles to spins.** Eight derivatives in the normalized angles on the ball give eight normalized
derivatives in the spins. -/
theorem chart_jet (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    VacRegime M hM T K d0 σ fun 𝒟 _ => ∀ (f : (LatticeSite → M.G) → ℝ) (B : ℝ),
      DependsOnSites 𝒟.ball f → (∀ (u v : M.G) q, f (fun x => u * q x * v) = f q) →
      JetLe 𝒟.jetDom B (fun y => f (𝒟.expCfg 𝒟.g (𝒟.extBall y))) →
      C8Bound M 𝒟.T latNorm 𝒟.t' {q | SmallOn M (4 * 𝒟.t') 𝒟.ball q} f (𝒟.loss * B) := by
  obtain ⟨r₁, K₁, hr₁, hK₁, hchart⟩ := exists_chart_change hT
  refine VacRegime.of_frame 0 fun fr hfr B₀ hB₀ => ⟨0, 0, fun Cadm P hCadm hP ε hε => ?_⟩
  have e1 := eventually_polylog_mul_le (512 / r₁) 1 P (show (-(1 / 2 : ℝ)) < 0 by norm_num)
  filter_upwards [nums_of_frame (σ := σ) hfr hB₀ Cadm hP, e1, eventually_le_levelRad (1024 * K₁),
    eventually_le_levelRad (K₁ * (K₁ * 2 * 65 ^ 8) ^ 8), eventually_le_levelRad ((16 * K₁) ^ 2)] with
    H' hnum e1 e2 e3 e4 h b lists lists' al ka hD f B hloc hspin hJ
  have hN := hnum h b lists lists' al ka hD
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka
  have hTe : 𝒟.T = T := hfr.T_eq
  have hR := hN.one_le_R'
  have hR1 : (1 : ℝ) ≤ 𝒟.R' := by exact_mod_cast hR
  have hpn := hN.one_le_pn
  have hH0 : 0 < 𝒟.H' := by linarith [hN.one_le_H']
  have ht0 := hN.t'_pos
  have e2' : 1024 * K₁ ≤ (𝒟.R' : ℝ) := e2
  have e3' : K₁ * (K₁ * 2 * 65 ^ 8) ^ 8 ≤ (𝒟.R' : ℝ) := e3
  have e4' : 16 * K₁ ≤ Real.sqrt 𝒟.R' := Real.le_sqrt_of_sq_le e4
  -- the coupling
  have hb0 : 0 < 𝒟.b := by linarith [hN.b_one]
  have hg0 : 0 < 𝒟.g := Real.sqrt_pos.mpr (by positivity)
  have hg1 : 𝒟.g ≤ 1 := Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ hN.b_one)
  have hgt : 𝒟.t' ≤ 2 * 𝒟.pn * 𝒟.g := by
    have h1 : 𝒟.t' ^ 2 ≤ (2 * 𝒟.pn * 𝒟.g) ^ 2 := by
      rw [hN.t'_sq, mul_pow, show 𝒟.g ^ 2 = 𝒟.b⁻¹ from Real.sq_sqrt (by positivity)]
      have h2 : 𝒟.H'⁻¹ ≤ 4 * 𝒟.b⁻¹ := by
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hH0 hb0]; linarith [hN.b_le]
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 𝒟.pn ^ 2)]
    exact (pow_le_pow_iff_left₀ ht0.le (by positivity) two_ne_zero).mp h1
  -- the chords on the ball
  have ht1 : 512 * ((𝒟.R' : ℝ) * 𝒟.t') ≤ r₁ := by
    have h1 : 512 / r₁ * ((𝒟.R' : ℝ) ^ 1 * 𝒟.pn ^ 1) * 𝒟.H' ^ (-(1 / 2 : ℝ)) ≤ 𝒟.H' ^ (0 : ℝ) := e1
    rw [Real.rpow_zero, pow_one, pow_one] at h1
    have h2 : 𝒟.t' = 𝒟.H' ^ (-(1 / 2 : ℝ)) * 𝒟.pn := rfl
    rw [h2]
    have h3 : 512 / r₁ * ((𝒟.R' : ℝ) * 𝒟.pn) * 𝒟.H' ^ (-(1 / 2 : ℝ)) =
        512 * ((𝒟.R' : ℝ) * (𝒟.H' ^ (-(1 / 2 : ℝ)) * 𝒟.pn)) / r₁ := by ring
    rw [h3, div_le_one hr₁] at h1
    exact h1
  have hnormle : ∀ x ∈ 𝒟.ball, latNorm x ≤ 64 * 𝒟.R' := fun x hx => by
    have h1 := (Extract.mem_ball _ x).mp hx
    rw [Extract.latNorm_eq_len]
    have h2 : ((Extract.len x : ℕ) : ℝ) ≤ ((64 * 𝒟.R' : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2; exact h2
  set c := 256 * ((𝒟.R' : ℝ) * 𝒟.t') with hc
  have hcpos : 0 < c := by positivity
  intro r v hv q hq
  have hqc : ∀ x ∈ 𝒟.ball, M.chordDist (q x) (q (0, 0)) ≤ c := fun x hx => by
    have h1 := Extract.chord_le_of_path (r := 4 * 𝒟.t') (Extract.path_subset_of_mem_ball hx) (q := q)
      fun e h2 h3 => (hq e h2 h3).le
    refine h1.trans ?_
    calc 4 * 𝒟.t' * latNorm x ≤ 4 * 𝒟.t' * (64 * 𝒟.R') := mul_le_mul_of_nonneg_left (hnormle x hx) (by positivity)
      _ = c := by rw [hc]; ring
  have hKc : K₁ * c < 𝒟.g * 𝒟.jetRad := by
    have h1 : K₁ * c ≤ K₁ * (256 * (𝒟.R' * (2 * 𝒟.pn * 𝒟.g))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgt (by positivity)) (by norm_num)
    have h2 : 𝒟.g * 𝒟.jetRad = 𝒟.R' * (𝒟.R' * (𝒟.pn * 𝒟.g)) := by unfold VacData.jetRad; ring
    have h3 : 0 < 𝒟.R' * (𝒟.pn * 𝒟.g) := by positivity
    have h4 : 1024 * K₁ * (𝒟.R' * (𝒟.pn * 𝒟.g)) ≤ 𝒟.R' * (𝒟.R' * (𝒟.pn * 𝒟.g)) :=
      mul_le_mul_of_nonneg_right e2' h3.le
    rw [h2]
    nlinarith [mul_pos (by linarith : 0 < K₁) h3]
  -- the directions
  set S := 2 * 𝒟.pn * 𝒟.g * (65 * 𝒟.R') ^ 8 with hS
  have hpow1 : (1 : ℝ) ≤ (65 * 𝒟.R') ^ 8 := one_le_pow₀ (by linarith)
  have hgS : 𝒟.g ≤ S := by
    rw [hS]
    have h1 : 𝒟.g ≤ 2 * 𝒟.pn * 𝒟.g := by nlinarith
    exact h1.trans (le_mul_of_one_le_right (by positivity) hpow1)
  have hvS : ∀ i, ∀ x ∈ 𝒟.ball, ∀ a, |v i x a| ≤ S := fun i x hx a => by
    have h1 := hv i x
    have h2 : v i x a ^ 2 ≤ ∑ a, v i x a ^ 2 :=
      Finset.single_le_sum (f := fun a => v i x a ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a)
    have h3 := abs_le_of_sq_le_sq (h2.trans h1) (by have := latNorm_nonneg x; positivity)
    refine h3.trans ?_
    rw [hS]
    refine mul_le_mul hgt (pow_le_pow_left₀ (by linarith [latNorm_nonneg x]) ?_ 8)
      (by have := latNorm_nonneg x; positivity) (by positivity)
    linarith [hnormle x hx]
  have hdom : ∀ y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ, (∀ x, 𝒟.g * ‖y x‖ ≤ K₁ * c) →
      (∀ x x', 𝒟.g * ‖y x - y x'‖ ≤ K₁ * M.chordDist (q x.1) (q x'.1)) → y ∈ 𝒟.jetDom := by
    intro y hy1 hy2
    refine ⟨?_, fun e h1 h2 => ?_⟩
    · have hrad : 0 < 𝒟.jetRad := by unfold VacData.jetRad; positivity
      refine (pi_norm_lt_iff hrad).mpr fun x => ?_
      exact lt_of_mul_lt_mul_left ((hy1 x).trans_lt hKc) hg0.le
    · have h3 := hy2 ⟨e.1, h1⟩ ⟨latBondTip e, h2⟩
      have h4 : M.chordDist (q e.1) (q (latBondTip e)) < 4 * 𝒟.t' := hq e h1 h2
      refine lt_of_mul_lt_mul_left (h3.trans_lt ?_) hg0.le
      have h5 : K₁ * M.chordDist (q e.1) (q (latBondTip e)) < K₁ * (4 * 𝒟.t') :=
        mul_lt_mul_of_pos_left h4 (by linarith)
      refine h5.trans_le ?_
      calc K₁ * (4 * 𝒟.t') ≤ K₁ * (4 * (2 * 𝒟.pn * 𝒟.g)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgt (by norm_num)) (by linarith)
        _ = 𝒟.g * ((8 * K₁) * 𝒟.pn) := by ring
        _ ≤ 𝒟.g * (Real.sqrt 𝒟.R' * 𝒟.pn) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by linarith)) hg0.le
            linarith
  have hJ' : JetLe 𝒟.jetDom B (fun y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ =>
      f fun x => expG M T fun a => 𝒟.g * extSet 𝒟.ball y x a) := by
    rw [← hTe]; exact hJ
  obtain ⟨h1, h2⟩ := hchart 𝒟.ball f (Extract.zero_mem_ball _) hloc hspin 𝒟.g hg0 hg1 𝒟.jetDom B hJ' q c
    hcpos.le (by linarith) hqc hdom r v S hgS hvS
  rw [hTe]
  refine ⟨h1, fun hr => ?_⟩
  have h3 := (iteratedFDeriv ℝ r (fun θ : Fin r → ℝ => f (moveCfg M T v θ q)) 0).le_opNorm
    fun i => Pi.single i 1
  rw [Real.norm_eq_abs] at h3
  have h4 : ∏ i : Fin r, ‖(Pi.single i (1 : ℝ) : Fin r → ℝ)‖ = 1 :=
    Finset.prod_eq_one fun i _ => by rw [Pi.norm_single, norm_one]
  rw [h4, mul_one] at h3
  have hB : 0 ≤ B := by
    have h5 := (hJ 0 ⟨by rw [norm_zero]; unfold VacData.jetRad; positivity, fun e h1 h2 => by
      rw [Pi.zero_apply, Pi.zero_apply, sub_zero, norm_zero]
      exact mul_pos (by linarith) (by linarith)⟩).2 0 (by norm_num)
    exact (norm_nonneg _).trans h5
  refine h3.trans ((h2 hr).trans ?_)
  have h6 : S / 𝒟.g = 2 * 𝒟.pn * (65 * 𝒟.R') ^ 8 := by rw [hS]; field_simp
  have h7 : 1 ≤ K₁ * (S / 𝒟.g) := by
    rw [h6]
    have : (1 : ℝ) ≤ 2 * 𝒟.pn := by linarith
    exact one_le_mul_of_one_le_of_one_le hK₁ (one_le_mul_of_one_le_of_one_le this hpow1)
  calc K₁ * B * (K₁ * (S / 𝒟.g)) ^ r ≤ K₁ * B * (K₁ * (S / 𝒟.g)) ^ 8 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h7 hr) (by positivity)
    _ = K₁ * (K₁ * 2 * 65 ^ 8) ^ 8 * ((𝒟.R' : ℝ) ^ 64 * 𝒟.pn ^ 8) * B := by rw [h6]; ring
    _ ≤ 𝒟.R' * ((𝒟.R' : ℝ) ^ 64 * 𝒟.pn ^ 8) * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e3' (by positivity)) hB
    _ ≤ 𝒟.loss * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        unfold VacData.loss
        calc (𝒟.R' : ℝ) * ((𝒟.R' : ℝ) ^ 64 * 𝒟.pn ^ 8) = (𝒟.R' : ℝ) ^ 65 * 𝒟.pn ^ 8 := by ring
          _ ≤ (𝒟.R' : ℝ) ^ 100 * 𝒟.pn ^ 10 :=
              mul_le_mul (pow_le_pow_right₀ hR1 (by norm_num)) (pow_le_pow_right₀ hpn (by norm_num))
                (by positivity) (by positivity)
          _ = _ := by ring

end PCMMassGap
