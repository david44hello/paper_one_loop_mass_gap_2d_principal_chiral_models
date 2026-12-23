-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExpCut30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpLoc30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpJetVWin30B
public import PCMMassGap.Proofs.SectionThreeVacuumLawPolCum30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexCut30B
import Mathlib

/-!
# Section 3, the vacuum part: size of a vertex with its cutoffs, at one period

`vacu_cutV_of`: on `jetDom` a vertex with its cutoffs has eight derivatives in the normalized angles, with an explicit
bound, for every fluctuation. All spins are `exp(g y)` with `|g y| ≤ g R'^2 (log H')^P`. Where the cutoffs do not vanish
the angles at their sites are at most `2 R t`, so the vertex sees a window of size `R^8 t`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical Filter

variable {M : PCMGroupRep} {σ : ℝ}

/-! ### 1. The embedding of the field and of the scale -/

section Embed

variable (𝒟 : VacData M σ) (m : ℕ) [NeZero m]

/-- The field on the ball as a field on the torus with the extra site, as a linear map. -/
noncomputable def VacData.vacuL : ({x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) →L[ℝ] WinE M m :=
  ContinuousLinearMap.pi fun o => match o with
    | some x => if h : cellLift x ∈ 𝒟.ball then
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {x // x ∈ 𝒟.ball} => Fin M.dim → ℝ) ⟨cellLift x, h⟩ else 0
    | none => 0

/-- The constant `p` at the extra site. -/
def vacuC (M : PCMGroupRep) (m : ℕ) (p : ℝ) : WinE M m := fun o => match o with
  | some _ => 0
  | none => fun _ => p

variable {𝒟 m}

omit [NeZero m] in
lemma vacu_L_some (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) (x : TorusSite m) :
    𝒟.vacuL m y (some x) = 𝒟.torY m y x := by
  funext a
  change ((if h : cellLift x ∈ 𝒟.ball then ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : {x // x ∈ 𝒟.ball} => Fin M.dim → ℝ) ⟨cellLift x, h⟩ else 0) y) a = 𝒟.extBall y (cellLift x) a
  unfold VacData.extBall
  by_cases h : cellLift x ∈ 𝒟.ball
  · rw [dite_eq_left h, dite_eq_left h]; rfl
  · rw [dite_eq_right h, dite_eq_right h]; rfl

omit [NeZero m] in
lemma vacu_L_none (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) : 𝒟.vacuL m y none = 0 := rfl

lemma vacu_L_norm : ‖𝒟.vacuL m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun o => ?_
  rcases o with _ | x
  · rw [vacu_L_none, norm_zero]; exact norm_nonneg y
  · rw [vacu_L_some]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun a => ?_
    change ‖𝒟.extBall y (cellLift x) a‖ ≤ ‖y‖
    unfold VacData.extBall
    split_ifs with h
    · exact (norm_le_pi_norm (y ⟨_, h⟩) a).trans (norm_le_pi_norm y _)
    · rw [Pi.zero_apply, norm_zero]; exact norm_nonneg y

lemma vacu_C_norm {p : ℝ} (hp : 0 ≤ p) : ‖vacuC M m p‖ ≤ p := by
  refine (pi_norm_le_iff_of_nonneg hp).mpr fun o => ?_
  rcases o with _ | x
  · refine (pi_norm_le_iff_of_nonneg hp).mpr fun _ => ?_
    change ‖p‖ ≤ p
    rw [Real.norm_of_nonneg hp]
  · change ‖(0 : Fin M.dim → ℝ)‖ ≤ p
    rw [norm_zero]; exact hp

omit [NeZero m] in
/-- The spins of the window at a scaled field. -/
lemma vacu_cfg_eq (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) (p : ℝ) :
    cfgE 𝒟.T (𝒟.g • 𝒟.vacuL m y + vacuC M m p) = 𝒟.torV m y := by
  funext x
  unfold cfgE VacData.torV
  refine congrArg (expG M 𝒟.T) (funext fun a => ?_)
  change 𝒟.g * (𝒟.vacuL m y (some x) a) + 0 = 𝒟.g * 𝒟.torY m y x a
  rw [add_zero, vacu_L_some]

omit [NeZero m] in
lemma vacu_scale_eq (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) (p : ℝ) :
    scaleE (𝒟.g • 𝒟.vacuL m y + vacuC M m p) = p := by
  change 𝒟.g * (0 : ℝ) + p = p
  ring

end Embed

/-- Composition with an affine map of norm at most `g`. Every derivative gains a factor `g`. -/
lemma vacu_jet_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : F → ℝ} {D g K G : ℝ} (hD : 0 ≤ D) (hG : 1 ≤ G) (hDG : D * g ≤ G) (hg : 0 ≤ g) (Λ : E →L[ℝ] F)
    (hΛ : ‖Λ‖ ≤ g) (c : F) {y : E} (hh : EnvJet h (Λ y + c) D K) : EnvJet (fun y => h (Λ y + c)) y 1 (G ^ 8 * K) := by
  have hK := envv_jet_nonneg hh
  have hsh : ContDiffAt ℝ 8 (fun z => h (z + c)) (Λ y) := ContDiffAt.comp (Λ y) hh.1 (contDiffAt_id.add contDiffAt_const)
  refine ⟨hsh.comp y Λ.contDiff.contDiffAt, fun k hk => ?_⟩
  have h2 := spin_comp_linear Λ (x := y) hsh hk
  refine h2.trans ?_
  rw [iteratedFDeriv_comp_add_right, one_pow, one_mul]
  calc _ ≤ (D ^ k * K) * g ^ k := mul_le_mul (hh.2 k hk) (pow_le_pow_left₀ (norm_nonneg _) hΛ k) (by positivity)
        (by positivity)
    _ = (D * g) ^ k * K := by rw [mul_pow]; ring
    _ ≤ G ^ 8 * K := mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (mul_nonneg hD hg) hDG k).trans (pow_le_pow_right₀ hG hk)) hK

/-- Number of sites with a cutoff. -/
lemma vacu_card_reach {m L : ℕ} [NeZero m] [NeZero L] {R : ℕ} (hL : 4 * L + 1 ≤ R) (i : StepModel.VacIdx m L) :
    ((reachS (L := L) m R i).card : ℝ) ≤ 25 * (R : ℝ) ^ 2 := by
  have h1 : reachS (L := L) m R i ⊆ Finset.univ.filter fun x : TorusSite (m * L) =>
      torusSiteDist (m * L) (StepModel.vacSite m i) x ≤ 2 * R + 2 * L := fun x hx => by
    obtain ⟨z, hz, hd⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h2 : torusSiteDist (m * L) (StepModel.vacSite m i) z ≤ 2 * L := envv_same_block hz.symm
    have h3 := torusSiteDist_triangle (m * L) (StepModel.vacSite m i) z x
    omega
  have h2 := (Finset.card_le_card h1).trans (torusSiteDist_ball_card_le (m * L) (StepModel.vacSite m i) (2 * R + 2 * L))
  have h3 : (2 * (2 * R + 2 * L) + 1) ^ 2 ≤ (5 * R) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h4 : ((reachS (L := L) m R i).card : ℝ) ≤ ((5 * R) ^ 2 : ℕ) := by exact_mod_cast h2.trans h3
  refine h4.trans (le_of_eq ?_)
  push_cast; ring

/-! ### 2. One period -/

/-- The numbers used at one period: `s₀` is the size of the window for the predictions, `s` for the vertices, `lam` for the
fluctuation. -/
structure VacData.JetNums (𝒟 : VacData M σ) (C Kc s₀ s lam G E : ℝ) : Prop where
  g_pos : 0 < 𝒟.g
  sq : Real.sqrt 𝒟.b * 𝒟.g = 1
  Rt_pos : 0 < (𝒟.R : ℝ) * 𝒟.t
  C_nonneg : 0 ≤ C
  Kc_one : 1 ≤ Kc
  s_pos : 0 < s
  coarse : 𝒟.g * 𝒟.jetRad ≤ s₀
  lam_ge : 2 * (𝒟.R * 𝒟.t) + C * (𝒟.R : ℝ) ^ 4 * s₀ ≤ lam
  fine : 𝒟.g * 𝒟.jetRad + lam ≤ s
  ratio : 1 ≤ C * (𝒟.R : ℝ) ^ 4 * s / (𝒟.R * 𝒟.t)
  block : 4 * 𝒟.L + 1 ≤ 𝒟.R
  G_one : 1 ≤ G
  rate : (25 * (𝒟.R : ℝ) ^ 2 + 1) * (Kc * (C * (𝒟.R : ℝ) ^ 4 * s / (𝒟.R * 𝒟.t)) ^ 8 * s⁻¹) * 𝒟.g ≤ G
  final : G ^ 8 * (256 * (1 * (C * (𝒟.R : ℝ) ^ 12 * (𝒟.b * s ^ 3)))) ≤ E

/-- **A vertex with its cutoffs, at one period.** -/
theorem vacu_cutV_of {𝒟 : VacData M σ} {C Kc s₀ s lam G E : ℝ} (hN : 𝒟.JetNums C Kc s₀ s lam G E) {m : ℕ} [NeZero m]
    (hcut : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ξ : E → Fin M.dim → ℝ} {θ₀ : E} {D S ρ : ℝ}, 0 ≤ D →
      1 ≤ S → 0 < ρ → EnvJet ξ θ₀ D (S * ρ) → ∑ a, ξ θ₀ a ^ 2 ≤ 2 * ρ ^ 2 →
        EnvJet (fun θ => StepModel.angleCut ρ (ξ θ)) θ₀ (Kc * S ^ 8 * D) 1)
    (i : StepModel.VacIdx m 𝒟.L)
    (hwin₀ : ∀ w : WinE M m, ‖w‖ < s₀ → ∀ x ∈ reachS (L := 𝒟.L) m 𝒟.R i,
      EnvJet (fun w => 𝒟.model.angle m 𝒟.b (cfgE 𝒟.T w) (𝒟.fldE m 0 w) x) w s₀⁻¹ (C * (𝒟.R : ℝ) ^ 4 * s₀))
    (hwin : ∀ z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim),
      (∀ x ∈ reachS (L := 𝒟.L) m 𝒟.R i, ∀ a, |z (x, a)| ≤ 1) → ∀ w : WinE M m, ‖w‖ < s →
        (∀ x ∈ reachS (L := 𝒟.L) m 𝒟.R i,
          EnvJet (fun w => 𝒟.model.angle m 𝒟.b (cfgE 𝒟.T w) (𝒟.fldE m z w) x) w s⁻¹ (C * (𝒟.R : ℝ) ^ 4 * s)) ∧
        EnvJet (fun w => 𝒟.model.vertex m 𝒟.b (cfgE 𝒟.T w) (𝒟.fldE m z w) i) w s⁻¹
          (C * (𝒟.R : ℝ) ^ 12 * (𝒟.b * s ^ 3)))
    (Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)) :
    JetLe 𝒟.jetDom E fun y => 𝒟.cutV m (𝒟.torV m y) i Z := by
  have hg := hN.g_pos
  have hs := hN.s_pos
  have hC := hN.C_nonneg
  have hRt := hN.Rt_pos
  have hgeq : Real.sqrt 𝒟.b⁻¹ = 𝒟.g := rfl
  have hb0 : 0 < 𝒟.b := by
    by_contra h
    have h1 := hN.sq
    rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp h), zero_mul] at h1
    exact zero_ne_one h1
  have hE0 : 0 ≤ E := le_trans (by have := hN.G_one; positivity) hN.final
  -- the field in the window
  have hsmall : ∀ y ∈ 𝒟.jetDom, ‖𝒟.g • 𝒟.vacuL m y‖ < 𝒟.g * 𝒟.jetRad := fun y hy => by
    rw [norm_smul, Real.norm_of_nonneg hg.le]
    refine mul_lt_mul_of_pos_left ?_ hg
    exact (((𝒟.vacuL m).le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) vacu_L_norm)).trans_lt hy.1
  -- the predictions
  have hpred : ∀ y ∈ 𝒟.jetDom, ∀ x ∈ reachS (L := 𝒟.L) m 𝒟.R i,
      ContinuousAt (fun y => 𝒟.model.predMean m (𝒟.torV m y) x) y ∧
        ‖𝒟.model.predMean m (𝒟.torV m y) x‖ ≤ C * (𝒟.R : ℝ) ^ 4 * s₀ := fun y hy x hx => by
    have h0 : ∀ y, 𝒟.model.angle m 𝒟.b (cfgE 𝒟.T (𝒟.g • 𝒟.vacuL m y)) (𝒟.fldE m 0 (𝒟.g • 𝒟.vacuL m y)) x =
        𝒟.model.predMean m (𝒟.torV m y) x := fun y => by
      have e1 := vacu_cfg_eq (𝒟 := 𝒟) (m := m) y 0
      have e2 : vacuC M m 0 = 0 := by
        funext o
        rcases o with _ | x <;> rfl
      rw [e2, add_zero] at e1
      funext a
      rw [e1]
      change 𝒟.model.predMean m (𝒟.torV m y) x a + Real.sqrt 𝒟.b⁻¹ * ((Real.sqrt 𝒟.b * _) * (0 : ℝ)) = _
      ring
    have h1 := hwin₀ (𝒟.g • 𝒟.vacuL m y) ((hsmall y hy).trans_le hN.coarse) x hx
    refine ⟨?_, ?_⟩
    · have h2 : ContinuousAt (fun y => 𝒟.g • 𝒟.vacuL m y) y :=
        ((𝒟.vacuL m).continuous.const_smul 𝒟.g).continuousAt
      have h3 := ContinuousAt.comp (f := fun y => 𝒟.g • 𝒟.vacuL m y) (x := y) h1.1.continuousAt h2
      exact h3.congr (Eventually.of_forall h0)
    · have h2 := envv_jet_size h1
      rwa [h0] at h2
  refine vacx_jet_iff.mpr fun y₀ hy₀ => ?_
  by_cases hbig : ∃ x ∈ reachS (L := 𝒟.L) m 𝒟.R i,
      2 * (𝒟.R * 𝒟.t) ^ 2 < ∑ a, 𝒟.model.angle m 𝒟.b (𝒟.torV m y₀) Z x a ^ 2
  · -- a cutoff vanishes near `y₀`
    obtain ⟨x, hx, hbig⟩ := hbig
    have h1 : ContinuousAt (fun y => ∑ a, 𝒟.model.angle m 𝒟.b (𝒟.torV m y) Z x a ^ 2) y₀ :=
      tendsto_finsetSum _ fun a _ =>
        ((continuousAt_pi.mp (hpred y₀ hy₀ x hx).1 a).add continuousAt_const).pow 2
    refine envv_jet_congr (envv_jet_const zero_le_one (0 : ℝ) (by rwa [norm_zero])) ?_
    filter_upwards [h1.eventually (lt_mem_nhds hbig)] with y hy
    change (∏ x ∈ reachS (L := 𝒟.L) m 𝒟.R i, StepModel.angleCut (𝒟.R * 𝒟.t) (𝒟.model.angle m 𝒟.b (𝒟.torV m y) Z x)) *
      𝒟.model.vertex m 𝒟.b (𝒟.torV m y) Z i = 0
    rw [Finset.prod_eq_zero hx, zero_mul]
    unfold StepModel.angleCut
    refine Real.smoothTransition.zero_of_nonpos ?_
    have h3 : 2 ≤ (∑ a, 𝒟.model.angle m 𝒟.b (𝒟.torV m y) Z x a ^ 2) / (𝒟.R * 𝒟.t) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; exact hy.le
    linarith
  · push Not at hbig
    -- the fluctuation is small where the vertex reads it
    have hs₀ : 0 ≤ s₀ := by
      have h1 : 0 ≤ 𝒟.jetRad := (norm_nonneg y₀).trans hy₀.1.le
      exact (mul_nonneg hg.le h1).trans hN.coarse
    have hlam0 : 0 < lam := lt_of_lt_of_le (by positivity) hN.lam_ge
    have hZ : ∀ x ∈ reachS (L := 𝒟.L) m 𝒟.R i, ∀ a, |𝒟.g * Z (x, a)| ≤ lam := fun x hx a => by
      have h1 : |𝒟.model.angle m 𝒟.b (𝒟.torV m y₀) Z x a| ≤ 2 * (𝒟.R * 𝒟.t) := by
        have h5 := Finset.single_le_sum (f := fun a => 𝒟.model.angle m 𝒟.b (𝒟.torV m y₀) Z x a ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
        have h6 := hbig x hx
        exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (𝒟.R * 𝒟.t : ℝ)]) (by positivity)
      have h2 : |𝒟.model.predMean m (𝒟.torV m y₀) x a| ≤ C * (𝒟.R : ℝ) ^ 4 * s₀ :=
        (norm_le_pi_norm (𝒟.model.predMean m (𝒟.torV m y₀) x) a).trans (hpred y₀ hy₀ x hx).2
      have h3 : 𝒟.g * Z (x, a) = 𝒟.model.angle m 𝒟.b (𝒟.torV m y₀) Z x a - 𝒟.model.predMean m (𝒟.torV m y₀) x a := by
        change _ = 𝒟.model.predMean m (𝒟.torV m y₀) x a + 𝒟.g * Z (x, a) - _
        ring
      rw [h3]
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans hN.lam_ge)
    set z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) := (𝒟.g / lam) • Z with hz
    have hz1 : ∀ x ∈ reachS (L := 𝒟.L) m 𝒟.R i, ∀ a, |z (x, a)| ≤ 1 := fun x hx a => by
      change |𝒟.g / lam * Z (x, a)| ≤ 1
      rw [div_mul_eq_mul_div, abs_div, abs_of_pos hlam0]
      exact (div_le_one hlam0).mpr (hZ x hx a)
    have hfld : ∀ y, 𝒟.fldE m z (𝒟.g • 𝒟.vacuL m y + vacuC M m lam) = Z := fun y => by
      unfold VacData.fldE
      rw [vacu_scale_eq, hz, smul_smul]
      have h1 : Real.sqrt 𝒟.b * lam * (𝒟.g / lam) = 1 := by
        calc _ = Real.sqrt 𝒟.b * 𝒟.g * (lam / lam) := by ring
          _ = 1 := by rw [hN.sq, div_self hlam0.ne', one_mul]
      rw [h1, one_smul]
    set w₀ : WinE M m := 𝒟.g • 𝒟.vacuL m y₀ + vacuC M m lam with hw₀
    have hw : ‖w₀‖ < s := lt_of_lt_of_le
      ((norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le (hsmall y₀ hy₀) (vacu_C_norm hlam0.le))) hN.fine
    obtain ⟨hang, hver⟩ := hwin z hz1 w₀ hw
    -- the product of the cutoffs
    set S : ℝ := C * (𝒟.R : ℝ) ^ 4 * s / (𝒟.R * 𝒟.t) with hS
    have hS1 : 1 ≤ S := hN.ratio
    have hD : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
    have hKc : 0 ≤ Kc := zero_le_one.trans hN.Kc_one
    have hcuts : EnvJet (fun w => ∏ x ∈ reachS (L := 𝒟.L) m 𝒟.R i,
        StepModel.angleCut (𝒟.R * 𝒟.t) (𝒟.model.angle m 𝒟.b (cfgE 𝒟.T w) (𝒟.fldE m z w) x)) w₀
          ((reachS (L := 𝒟.L) m 𝒟.R i).card * (Kc * S ^ 8 * s⁻¹)) 1 := by
      refine envv_jet_prod _ fun x hx => hcut hD hS1 hRt ?_ ?_
      · have h1 : S * (𝒟.R * 𝒟.t) = C * (𝒟.R : ℝ) ^ 4 * s := div_mul_cancel₀ _ hRt.ne'
        rw [h1]; exact hang x hx
      · have h1 := hbig x hx
        rw [← vacu_cfg_eq (𝒟 := 𝒟) (m := m) y₀ lam] at h1
        nth_rewrite 1 [← hfld y₀] at h1
        exact h1
    set D' : ℝ := (25 * (𝒟.R : ℝ) ^ 2 + 1) * (Kc * S ^ 8 * s⁻¹) with hD'
    have hrate0 : 0 ≤ Kc * S ^ 8 * s⁻¹ := by positivity
    have hD'0 : 0 ≤ D' := by positivity
    have hcuts' := envv_jet_mono (by positivity) (D' := D') (mul_le_mul_of_nonneg_right
      ((vacu_card_reach hN.block i).trans (le_add_of_nonneg_right zero_le_one)) hrate0) le_rfl hcuts
    have hsD' : s⁻¹ ≤ D' := by
      have h1 : 1 ≤ (25 * (𝒟.R : ℝ) ^ 2 + 1) * (Kc * S ^ 8) := one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_left (by positivity)) (one_le_mul_of_one_le_of_one_le hN.Kc_one (one_le_pow₀ hS1))
      calc s⁻¹ = 1 * s⁻¹ := (one_mul _).symm
        _ ≤ (25 * (𝒟.R : ℝ) ^ 2 + 1) * (Kc * S ^ 8) * s⁻¹ := mul_le_mul_of_nonneg_right h1 hD
        _ = D' := by rw [hD']; ring
    have hprod := envv_jet_mul hD'0 hcuts' (envv_jet_mono hD hsD' le_rfl hver)
    have hΛ : ‖𝒟.g • 𝒟.vacuL m‖ ≤ 𝒟.g := by
      rw [norm_smul, Real.norm_of_nonneg hg.le]
      exact mul_le_of_le_one_right hg.le vacu_L_norm
    have hfin := vacu_jet_affine hD'0 hN.G_one hN.rate hg.le (𝒟.g • 𝒟.vacuL m) hΛ (vacuC M m lam) (y := y₀) hprod
    refine envv_jet_mono zero_le_one le_rfl hN.final (envv_jet_congr hfin (Eventually.of_forall fun y => ?_))
    change (∏ x ∈ reachS (L := 𝒟.L) m 𝒟.R i, StepModel.angleCut (𝒟.R * 𝒟.t) (𝒟.model.angle m 𝒟.b (𝒟.torV m y) Z x)) *
      𝒟.model.vertex m 𝒟.b (𝒟.torV m y) Z i = _
    have e1 : (𝒟.g • 𝒟.vacuL m) y = 𝒟.g • 𝒟.vacuL m y := rfl
    simp only [e1, vacu_cfg_eq, hfld]

end PCMMassGap
