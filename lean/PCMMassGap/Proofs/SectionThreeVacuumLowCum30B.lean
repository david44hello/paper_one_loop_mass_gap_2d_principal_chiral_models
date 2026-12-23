-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumLowCumIndep30B
public import PCMMassGap.Proofs.SectionThreeVacuumLowCumTorus30B
public import PCMMassGap.Proofs.SectionThreeVacuumLowCumJets30B
public import PCMMassGap.Proofs.SectionThreeVacuumLowCumAngle30B
public import PCMMassGap.Proofs.SectionThreeVacuumLowCumNums30B
public import PCMMassGap.Proofs.SectionThreeVacuumLetters30B
import Mathlib

/-!
# Section 3, the vacuum part: from clusters to connected expectations

`vacl_cutV_jet`: the vertices with their cutoffs have eight derivatives of size `H'^(-19/40)` in the normalized angles.

`vacx_low_cum_proof`: at one anchor the connected sums with at most four letters are minus the connected expectations of
the vertices with their cutoffs, up to terms with five vertices, with eight derivatives in the normalized angles.

1. For a fixed field both sides, with every vertex multiplied by `lam`, agree up to `C lam^5` (`vacl_torus_order`). `C`
   may depend on everything, so the crude convergence of the clusters on one torus is enough.
2. The clusters are means of explicit functions of at most four vertices. Their Taylor polynomials of degree four cancel
   the connected expectations by 1., for every field (`vacl_jets`).
3. The Taylor remainders have eight derivatives of the size of five vertices, and the number of terms is a power of `R'`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical Filter

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : VacData M σ}

/-- The spins `exp(g y)` at a site of the ball. -/
lemma vacl_torV_site {m : ℕ} [NeZero m] (hm : 2 ^ 20 * (𝒟.R' + 1) ≤ m) (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ)
    (x : {x // x ∈ 𝒟.ball}) : 𝒟.torV m y (torMap 0 x.1) = expG M 𝒟.T fun a => 𝒟.g * y x a := by
  have h1 : cellLift (torMap (0 : TorusSite m) x.1) = x.1 := (VacData.ball_fits (𝒟 := 𝒟) hm).cell x.2
  have h2 : 𝒟.extBall y (cellLift (torMap (0 : TorusSite m) x.1)) = y x := by
    rw [h1]
    unfold VacData.extBall
    simp only [x.2, dite_true]
  change expG M 𝒟.T (fun a => 𝒟.g * 𝒟.extBall y (cellLift (torMap (0 : TorusSite m) x.1)) a) = _
  rw [h2]

/-- **The vertices in the normalized angles.** -/
theorem vacl_letter_angle {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hTe : 𝒟.T = T)
    (hloc : ∀ (m : ℕ) [NeZero m], 2 ^ 12 * (𝒟.R' + 1) ≤ m → ∀ (i : StepModel.VacIdx m 𝒟.L) Z,
      DependsOnSites (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' i) fun V => 𝒟.cutV m V i Z)
    {r C Cl K : ℝ} (hC : 1 ≤ C) (hS : VaclScale 𝒟 r C Cl K)
    (hlip : ∀ a b : Fin M.dim → ℝ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → M.chordDist (expG M T a) (expG M T b) ≤ Cl * ‖a - b‖)
    (hCl : 0 ≤ Cl)
    (hangle : ∀ {S X : Type} [Fintype X] (site : X → S), Function.Injective site → ∀ (A : Finset S),
      (∀ s ∈ A, ∃ x, site x = s) → ∀ (f : (S → M.G) → ℝ), DependsOnSites A f → ∀ {g t κ : ℝ}, 0 < g → g ≤ 1 → g ≤ t →
      0 ≤ κ → ∀ (cfg : (X → Fin M.dim → ℝ) → S → M.G), (∀ y x, cfg y (site x) = expG M T fun a => g * y x a) →
      ∀ y₀ : X → Fin M.dim → ℝ, g * ‖y₀‖ < r →
      (∀ (k : ℕ) (v : Fin k → S → Fin M.dim → ℝ), (∀ j, ∀ s ∈ A, ∑ a, v j s a ^ 2 ≤ t ^ 2) →
        ContDiffAt ℝ 8 (fun θ : Fin k → ℝ => f (moveCfg M T v θ (cfg y₀))) 0 ∧
        (k ≤ 8 → ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun θ : Fin k → ℝ => f (moveCfg M T v θ (cfg y₀))) 0‖ ≤ κ)) →
      ContDiffAt ℝ 8 (fun y => f (cfg y)) y₀ ∧ ∀ k ≤ 8, ‖iteratedFDeriv ℝ k (fun y => f (cfg y)) y₀‖ ≤
        40320 * C ^ 8 * (((Fintype.card X * M.dim : ℕ) : ℝ) + 1) ^ 8 * κ)
    (hwide : ∀ (m : ℕ) [NeZero m] (i : StepModel.VacIdx m 𝒟.L) (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ),
      (∀ j, ∀ Y ∈ StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' i, ∑ a, v j Y a ^ 2 ≤ 𝒟.tWide ^ 2) →
      ∀ V : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.tWide) (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' i) V → ∀ Z,
        ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => 𝒟.cutV m (moveCfg M 𝒟.T v θ V) i Z) 0 ∧
        (r ≤ 8 → ∀ j ≤ 8, vaclLoss M C * (𝒟.R' : ℝ) ^ 16 *
          ‖iteratedFDeriv ℝ j (fun θ : Fin r → ℝ => 𝒟.cutV m (moveCfg M 𝒟.T v θ V) i Z) 0‖ ≤
            𝒟.H' ^ (-(19 / 40 : ℝ))))
    {m : ℕ} [NeZero m] (hm : 2 ^ 20 * (𝒟.R' + 1) ≤ m) {i : StepModel.VacIdx m 𝒟.L}
    (hi : StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' i ⊆ vaclBall 𝒟 m) (Z) :
    JetLe 𝒟.jetDom (𝒟.H' ^ (-(19 / 40 : ℝ))) fun y => 𝒟.cutV m (𝒟.torV m y) i Z := by
  subst hTe
  have hfit := VacData.ball_fits (𝒟 := 𝒟) hm
  intro y₀ hy₀
  have htW : 0 < 𝒟.tWide := lt_of_lt_of_le hS.g_pos hS.g_wide
  have hloss : 0 < vaclLoss M C * (𝒟.R' : ℝ) ^ 16 := by
    have h1 : (0 : ℝ) < 𝒟.R' := by exact_mod_cast hS.R'_pos
    unfold vaclLoss; positivity
  have hgy : 𝒟.g * ‖y₀‖ ≤ 𝒟.g * 𝒟.jetRad := mul_le_mul_of_nonneg_left hy₀.1.le hS.g_pos.le
  -- the chords along the bonds
  have hgood : GoodOnTorus M m 𝒟.tWide (𝒟.ball.image (torMap (0 : TorusSite m))) (𝒟.torV m y₀) := by
    rw [goodOn_iff_torus (by omega) _ _ _ hfit.smallX]
    intro e h1 h2
    unfold latBondChord
    change M.chordDist (𝒟.torV m y₀ (torMap 0 e.1)) (𝒟.torV m y₀ (torMap 0 (latBondTip e))) ≤ _
    rw [vacl_torV_site hm y₀ ⟨e.1, h1⟩, vacl_torV_site hm y₀ ⟨latBondTip e, h2⟩]
    have hn : ∀ x, ‖(fun a => 𝒟.g * y₀ x a : Fin M.dim → ℝ)‖ ≤ 1 := fun x => by
      change ‖𝒟.g • y₀ x‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg hS.g_pos.le]
      exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm y₀ x) hS.g_pos.le).trans (hgy.trans hS.rad_one)
    refine (hlip _ _ (hn _) (hn _)).trans (le_trans (mul_le_mul_of_nonneg_left ?_ hCl) hS.bond)
    have h3 : (fun a => 𝒟.g * y₀ ⟨e.1, h1⟩ a) - (fun a => 𝒟.g * y₀ ⟨latBondTip e, h2⟩ a) =
        𝒟.g • (y₀ ⟨e.1, h1⟩ - y₀ ⟨latBondTip e, h2⟩) := by
      funext a; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h3, norm_smul, Real.norm_of_nonneg hS.g_pos.le]
    exact mul_le_mul_of_nonneg_left (hy₀.2 e h1 h2).le hS.g_pos.le
  have hsmall : SmallOnTorus M m (4 * 𝒟.tWide) (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' i) (𝒟.torV m y₀) :=
    fun e h1 h2 => (hgood e (hi h1) (hi h2)).trans_lt (by linarith)
  have hinj : Function.Injective fun x : {x // x ∈ 𝒟.ball} => torMap (0 : TorusSite m) x.1 := fun x x' h =>
    Subtype.ext (hfit.smallX.injOn 0 x.2 x'.2 h)
  have h := hangle (fun x : {x // x ∈ 𝒟.ball} => torMap (0 : TorusSite m) x.1) hinj
    (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' i) (fun s hs => by
      have h1 := hi hs
      obtain ⟨x, hx, hxs⟩ := Finset.mem_image.mp h1
      exact ⟨⟨x, hx⟩, hxs⟩)
    (fun V => 𝒟.cutV m V i Z) (hloc m (by omega) i Z) hS.g_pos hS.g_le hS.g_wide
    (κ := (vaclLoss M C * (𝒟.R' : ℝ) ^ 16)⁻¹ * 𝒟.H' ^ (-(19 / 40 : ℝ)))
    (mul_nonneg (inv_nonneg.mpr hloss.le) (Real.rpow_nonneg hS.H'_pos.le _)) (𝒟.torV m)
    (fun y x => vacl_torV_site hm y x) y₀ (hgy.trans_lt hS.rad) fun k v hv => ?_
  · refine ⟨h.1, fun k hk => (h.2 k hk).trans ?_⟩
    refine (mul_le_mul_of_nonneg_right hS.coord (mul_nonneg (inv_nonneg.mpr hloss.le)
      (Real.rpow_nonneg hS.H'_pos.le _))).trans (le_of_eq ?_)
    rw [mul_inv_cancel_left₀ hloss.ne']
  · obtain ⟨h1, h2⟩ := hwide m i k v hv _ hsmall Z
    refine ⟨h1, fun hk j hj => ?_⟩
    rw [le_inv_mul_iff₀ hloss]
    exact h2 hk j hj

/-- **The vertices in the normalized angles, in the regime.** For every vertex whose support lies in the ball, and
uniformly in the field. -/
theorem vacl_cutV_jet (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    VacRegime M hM T K d0 σ fun 𝒟 _ => ∀ (m : ℕ) [NeZero m], 2 ^ 20 * (𝒟.R' + 1) ≤ m →
      ∀ i : StepModel.VacIdx m 𝒟.L, StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' i ⊆ vaclBall 𝒟 m → ∀ Z,
        JetLe 𝒟.jetDom (𝒟.H' ^ (-(19 / 40 : ℝ))) fun y => 𝒟.cutV m (𝒟.torV m y) i Z := by
  obtain ⟨r, C, hr, hC, hangle⟩ := vacl_angle_jet hT
  obtain ⟨Cl, hCl, hlip⟩ := vacl_exp_lip hT
  refine ((letter_loc M hM T hT K d0 hσ).and ((vacl_letter_wide (vaclLoss M C) (by unfold vaclLoss; positivity)
    M hM T hT K d0 hσ).and (vacl_low_nums (C := C) (Cl := Cl) (K := 0) hr))).mono ?_
  rintro 𝒟 ε - ⟨hloc, hwide, hS, hTe⟩ m _ hm i hi Z
  exact vacl_letter_angle hTe hloc hC hS hlip (by linarith) hangle hwide hm hi Z

/-- **From clusters to connected expectations.** At one anchor the connected sums with at most four letters are minus the
connected expectations of the vertices with their cutoffs. The difference has five vertices. -/
theorem vacx_low_cum_proof (G_kp : KoteckyPreissFacts) (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    VacRegime M hM T K d0 σ fun 𝒟 _ => ∃ m₁ : ℕ, ∀ (m : ℕ) [NeZero m], m₁ ≤ m →
      JetLe 𝒟.jetDom 𝒟.quarter fun y =>
        𝒟.lowAnchor (𝒟.expCfg 𝒟.g (𝒟.extBall y)) + 𝒟.cumAt m (𝒟.model.law m) (𝒟.cutAt m y) := by
  obtain ⟨Ks, hKs0, hKs⟩ := vacl_sym_cap
  refine ((letter_facts M hM T hT K d0 hσ).and ((VacData.gas_scales (hM := hM) (T := T) (K := K) (d0 := d0)).and
    ((regime_loc M hM T hT K d0).and ((law_psd M hM T hT K d0).and ((vacl_cutV_jet M hM T hT K d0 hσ).and
      (vacl_low_nums (r := 1) (C := 0) (Cl := 0) (K := Ks) one_pos)))))).mono ?_
  rintro 𝒟 ε - ⟨hF, hsc, ⟨hTf, hinv, hwt, hR⟩, hpsd, hcut, hS, -⟩
  obtain ⟨ch⟩ := exists_lieChart hTf
  have hN : VaclNums 𝒟 ch := ⟨hsc ch, hinv, hwt, hR, hpsd⟩
  refine ⟨2 ^ 20 * (𝒟.R' + 1), fun m _ hm => ?_⟩
  have hprob : IsProbabilityMeasure (𝒟.model.law m) := by unfold StepModel.law; infer_instance
  have hκ0 : 0 < 𝒟.H' ^ (-(19 / 40 : ℝ)) := Real.rpow_pos_of_pos hS.H'_pos _
  have hκ1 : 𝒟.H' ^ (-(19 / 40 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS.one_le_H' (by norm_num)
  have hmeas := VacData.cutV_meas hF m
  have hbdd := hF.bdd m
  obtain ⟨Tu, hT1, hT2, hT3⟩ := vacl_tuples_fin (μ := 𝒟.model.law m) (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R')
    (vaclUnions 𝒟 m)
  let c : ({x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) → ℕ → ℝ := fun y n => (-1) ^ n / ((n + 1).factorial : ℝ) *
    ∑ O ∈ Fintype.piFinset fun _ : Fin n => 𝒟.nearTor m,
      cexp (𝒟.model.law m) (Fin.cons (vaclAt 𝒟 m (𝒟.torV m y) 0) fun t => vaclAt 𝒟 m (𝒟.torV m y) (O t))
  have hmain := vacl_jets (μ := 𝒟.model.law m) hKs0 hKs (vacl_open 𝒟)
    (w := fun y i Z => 𝒟.cutV m (𝒟.torV m y) i Z) (fun y _ i => hmeas _ i) (fun y _ i => hbdd _ i) hκ0 hκ1
    (fun i => StepModel.vacAnchor m i = 0) Tu (fun τ => logCoef τ.2.2.1 (meetRel fun i => (τ.2.2.2.1 i).1))
    (fun τ => τ.2.2.1) (fun τ => τ.2.2.2.2) (fun τ hτ => (hT1 τ hτ).1)
    (fun τ hτ k i hi Z => hcut m hm i
      (((hT1 τ hτ).2.2 k i hi).trans (Finset.mem_filter.mp (hT1 τ hτ).2.1).2.2) Z)
    c (fun y _ => by
      obtain ⟨C₀, δ, hδ, h⟩ := vacl_torus_order G_kp hN hF (m := m) (by omega) (𝒟.torV m y) 0 (N := 𝒟.nearTor m)
        fun O hO => vacl_mem_near (by omega)
      refine ⟨C₀, δ, hδ, fun lam hl hl' => ?_⟩
      have h1 := h lam hl hl'
      rw [vacl_mark_sum (by omega), hT3 _ (fun i => (hmeas _ i).const_mul lam) (fun i => by
        obtain ⟨b, hb⟩ := hbdd (𝒟.torV m y) i
        exact ⟨|lam| * b, fun Z => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb Z) (abs_nonneg _)⟩)] at h1
      exact h1)
  refine (hmain.mono ?_).congr fun y => ?_
  · rw [hT2]
    refine le_trans (mul_le_mul_of_nonneg_right (vacl_count G_kp hS.R'_pos) (by positivity)) hS.rest
  · rw [vacl_lowAnchor hF hm y, hT3 _ (hmeas _) (hbdd _)]
    rfl

end PCMMassGap
