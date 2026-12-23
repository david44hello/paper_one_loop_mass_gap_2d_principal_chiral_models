-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumBall30B
public import PCMMassGap.Proofs.SectionThreeVacuumFrame30B
import Mathlib

/-!
# Section 3, the vacuum part: the masks of the new lists

* `exists_mask_color`, `exists_mask_quad`: with their masks the lists are of the order of the powers of `t` that
  they contain.
* `list_split`: the masked lists are the lists on the anchors with a good ball, up to a correction.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter
open VacData (ballLoad)
open Extract (path latNorm_nonneg)

/-! ### 1. Size of the masked lists -/

section Size

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- The chart on a good path. -/
lemma abs_relCoord_le (hT : IsLieFrame M T) {t : ℝ} {X : Finset LatticeSite} {q : LatticeSite → M.G}
    (hq : GoodOn M t X q) {y : LatticeSite} (hy : path y ⊆ X) (a : Fin M.dim) :
    |relCoord M T q y a| ≤ t * latNorm y := by
  have h1 := Extract.abs_rel_le_chord (T a) y q
  have h2 : frobNormSq (T a) = 1 := by unfold frobNormSq; rw [hT.orth, ite_eq_left rfl]
  rw [h2, Real.sqrt_one, one_mul] at h1
  exact h1.trans (Extract.chord_le_of_path hy hq)

lemma maskRad_ge (R : ℕ) (u : ℝ) : R ≤ listMaskRad R u := by unfold listMaskRad; omega

theorem exists_mask_color (hT : IsLieFrame M T) (n : ℕ) {σ : ℝ} (hσ : 0 < σ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (c : ColorList M n σ) (t : ℝ), 0 < t → ∀ (R : ℕ) (q : LatticeSite → M.G),
      |evalColor T c (ballMask M t R q) q| ≤ C * weightedL1Norm c * t ^ n := by
  obtain ⟨C₂, hC₂, h2⟩ := Extract.exists_pow_le_exp n hσ
  refine ⟨C₂, hC₂, fun c t ht R q => ?_⟩
  have hw : ∀ p : (Fin n → Fin M.dim) × (Fin n → LatticeSite), 0 ≤ pathWeight σ (pathParam p.2) := fun p => by
    unfold pathWeight; positivity
  rw [Extract.evalColor_eq_sum (Extract.goodMask_ball t R) c q]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ Extract.colIdx M.dim n R, |c.coeff p * if ballMask M t R q (pathParam p.2) then
          ∏ i, relCoord M T q (p.2 i) (p.1 i) else 0|
      ≤ ∑ p ∈ Extract.colIdx M.dim n R, t ^ n * C₂ * (|c.coeff p| * pathWeight σ (pathParam p.2)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [abs_mul]
        have hu : 1 ≤ pathParam p.2 := Extract.one_le_pathParam p.2
        have h4 : |if ballMask M t R q (pathParam p.2) then ∏ i, relCoord M T q (p.2 i) (p.1 i) else 0| ≤
            t ^ n * (C₂ * pathWeight σ (pathParam p.2)) := by
          split_ifs with hm
          · rw [Finset.abs_prod]
            calc ∏ i, |relCoord M T q (p.2 i) (p.1 i)| ≤ ∏ _i : Fin n, t * pathParam p.2 := by
                  refine prod_le_prod_nonneg _ (fun i _ => abs_nonneg _) fun i _ => ?_
                  have h5 := Extract.le_pathParam p.2 i
                  have h6 : p.2 i ∈ latticeBall R := Extract.mem_ball_of_le h5 hm.1
                  refine (abs_relCoord_le hT hm.2 ((Extract.path_subset_of_mem_ball h6).trans
                    (Extract.ball_mono (maskRad_ge R _))) _).trans ?_
                  exact mul_le_mul_of_nonneg_left (by linarith) ht.le
              _ = t ^ n * pathParam p.2 ^ n := by
                  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
              _ ≤ _ := mul_le_mul_of_nonneg_left ((h2 _ (by linarith)).trans (mul_le_mul_of_nonneg_left
                  (Extract.exp_le_pathWeight σ (by linarith)) (by linarith))) (by positivity)
          · rw [abs_zero]; have := hw p; positivity
        calc |c.coeff p| * _ ≤ |c.coeff p| * (t ^ n * (C₂ * pathWeight σ (pathParam p.2))) :=
              mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
          _ = _ := by ring
    _ ≤ t ^ n * C₂ * weightedL1Norm c := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Extract.sum_coeff_le hw c _) (by positivity)
    _ = _ := by ring

lemma compS_le_of_good (hT : IsLieFrame M T) {t : ℝ} (ht : 0 < t) {X : Finset LatticeSite} {q : LatticeSite → M.G}
    (hq : GoodOn M t X q) (hX : latticeBall 1 ⊆ X) : |compS M T q| ≤ M.dim * t ^ 2 := by
  unfold compS
  have h1 : ∀ e ∈ unitSteps2D, ∑ a, relCoord M T q e a ^ 2 ≤ M.dim * t ^ 2 := by
    intro e he
    obtain ⟨h2, h3⟩ := Extract.unitSteps_path he
    calc ∑ a, relCoord M T q e a ^ 2 ≤ ∑ _a : Fin M.dim, t ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h4 := abs_relCoord_le hT hq (h2.trans hX) a
          rw [h3, mul_one] at h4
          exact sq_le_sq' (by linarith [neg_abs_le (relCoord M T q e a)]) ((le_abs_self _).trans h4)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h5 : unitSteps2D.card = 4 := by decide
  have h6 : (∑ e ∈ unitSteps2D, ∑ a, relCoord M T q e a ^ 2) ≤ 4 * (M.dim * t ^ 2) := by
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, h5, nsmul_eq_mul]; norm_num
  have h7 : 0 ≤ ∑ e ∈ unitSteps2D, ∑ a, relCoord M T q e a ^ 2 := by positivity
  rw [abs_of_nonneg (by positivity)]
  linarith

lemma quadPacket_le_of_good (hT : IsLieFrame M T) {t : ℝ} (ht : 0 < t) {R : ℕ} (hR : 1 ≤ R)
    {q : LatticeSite → M.G} (hq : GoodOn M t (latticeBall R) q) {p : LatticeSite × LatticeSite}
    (hp : p.1 ∈ latticeBall R ∧ p.2 ∈ latticeBall R) :
    |quadPacket M T q p| ≤ 2 * M.dim * t ^ 2 * Extract.pairPar p ^ 2 := by
  have n1 := latNorm_nonneg p.1
  have n2 := latNorm_nonneg p.2
  have hu : (1 + latNorm p.1) * (1 + latNorm p.2) ≤ Extract.pairPar p ^ 2 := by
    rw [Extract.pairPar_eq]; nlinarith
  have hc : ∀ (g : Fin 8) {x : LatticeSite}, x ∈ latticeBall R → ∀ a,
      |relCoord M T q (squareSym g x) a| ≤ t * latNorm x := fun g x hx a => by
    have h1 := abs_relCoord_le hT hq (Extract.path_subset_of_mem_ball
      (Extract.ball_image_sym R g ▸ Finset.mem_image_of_mem _ hx)) a
    rwa [Extract.latNorm_sym] at h1
  have h1 : |(1 / 8 : ℝ) * ∑ g : Fin 8, ∑ a, relCoord M T q (squareSym g p.1) a *
      relCoord M T q (squareSym g p.2) a| ≤ M.dim * t ^ 2 * (latNorm p.1 * latNorm p.2) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have h2 : |∑ g : Fin 8, ∑ a, relCoord M T q (squareSym g p.1) a * relCoord M T q (squareSym g p.2) a| ≤
        ∑ _g : Fin 8, ∑ _a : Fin M.dim, t ^ 2 * (latNorm p.1 * latNorm p.2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_))
      rw [abs_mul]
      calc _ ≤ (t * latNorm p.1) * (t * latNorm p.2) :=
            mul_le_mul (hc g hp.1 a) (hc g hp.2 a) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    push_cast at h2
    linarith
  have h3 : |((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ) * compS M T q| ≤
      (1 + latNorm p.1) * (1 + latNorm p.2) * (M.dim * t ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul (Extract.abs_dot_le p) (compS_le_of_good hT ht hq (Extract.ball_mono hR)) (abs_nonneg _)
      (by positivity)
  have h4 : 0 ≤ (M.dim : ℝ) * t ^ 2 := by positivity
  unfold quadPacket
  refine (abs_sub _ _).trans ((add_le_add h1 h3).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hu h4, mul_nonneg h4 (add_nonneg n1 n2)]

theorem exists_mask_quad (hT : IsLieFrame M T) {σ : ℝ} (hσ : 0 < σ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (c : FullQuadCoeffSpace σ) (t : ℝ), 0 < t → ∀ (R : ℕ), 1 ≤ R → ∀ (q : LatticeSite → M.G),
      |evalQuad T c (ballMask M t R q) q| ≤ C * weightedL1Norm c * t ^ 2 := by
  obtain ⟨C₂, hC₂, h2⟩ := Extract.exists_pow_le_exp 2 hσ
  have hw : ∀ p : LatticeSite × LatticeSite, 0 ≤ quadPacketWeight σ p := fun p => (quadPacketWeight_pos σ p).le
  refine ⟨(2 * M.dim + 1) * C₂, one_le_mul_of_one_le_of_one_le (by linarith [(Nat.cast_nonneg M.dim : (0 : ℝ) ≤ _)])
    hC₂, fun c t ht R hR q => ?_⟩
  have hc : 0 ≤ weightedL1Norm c := weightedL1Norm_nonneg hw c
  rw [Extract.evalQuad_eq_sum (Extract.goodMask_ball t R) c q]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ Extract.quadIdx R, |c.coeff p * if ballMask M t R q (Extract.pairPar p) then quadPacket M T q p else 0|
      ≤ ∑ p ∈ Extract.quadIdx R, 2 * M.dim * t ^ 2 * C₂ * (|c.coeff p| * quadPacketWeight σ p) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [abs_mul]
        have hu : 0 ≤ Extract.pairPar p := by
          rw [Extract.pairPar_eq]; linarith [latNorm_nonneg p.1, latNorm_nonneg p.2]
        have h4 : |if ballMask M t R q (Extract.pairPar p) then quadPacket M T q p else 0| ≤
            2 * M.dim * t ^ 2 * (C₂ * quadPacketWeight σ p) := by
          split_ifs with hm
          · refine (quadPacket_le_of_good hT ht hR (fun e h5 h6 => hm.2 e
              (Extract.ball_mono (maskRad_ge R _) h5) (Extract.ball_mono (maskRad_ge R _) h6))
              (Finset.mem_product.mp hp)).trans ?_
            refine mul_le_mul_of_nonneg_left ((h2 _ hu).trans (mul_le_mul_of_nonneg_left ?_ (by linarith)))
              (by positivity)
            exact (Extract.exp_le_pathWeight σ hu).trans (Extract.pathWeight_le_quad p)
          · rw [abs_zero]; have := hw p; positivity
        calc |c.coeff p| * _ ≤ |c.coeff p| * (2 * M.dim * t ^ 2 * (C₂ * quadPacketWeight σ p)) :=
              mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
          _ = _ := by ring
    _ ≤ 2 * M.dim * t ^ 2 * C₂ * weightedL1Norm c := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Extract.sum_coeff_le hw c _) (by positivity)
    _ ≤ (2 * M.dim + 1) * C₂ * weightedL1Norm c * t ^ 2 := by
        have : 0 ≤ C₂ * weightedL1Norm c * t ^ 2 := by positivity
        linarith

/-- With their masks the seven lists have the size `|b| t⁴ + t²`. -/
theorem exists_mask_lists (hT : IsLieFrame M T) {σ : ℝ} (hσ : 0 < σ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (P : CanonLists M σ) (B : ℝ), P.CapLe B → ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ b : ℝ, 1 ≤ b → ∀ R : ℕ, 1 ≤ R →
      ∀ q : LatticeSite → M.G, |listsAt T P b (ballMask M t R q) q| ≤ C * B * (b * t ^ 4 + t ^ 2) := by
  obtain ⟨C4, h4, k4⟩ := exists_mask_color hT 4 hσ
  obtain ⟨C5, h5, k5⟩ := exists_mask_color hT 5 hσ
  obtain ⟨C3, h3, k3⟩ := exists_mask_color hT 3 hσ
  obtain ⟨C6, h6, k6⟩ := exists_mask_color hT 6 hσ
  obtain ⟨C2, h2, k2⟩ := exists_mask_quad hT hσ
  refine ⟨2 * C4 + 2 * C2 + C5 + C3 + C6, by linarith, fun P B hP t ht ht1 b hb R hR q => ?_⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hP
  have hB : 0 ≤ B := (weightedL1Norm_nonneg (fun p => by unfold pathWeight; positivity) P.P4).trans p1
  have t3 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have t42 : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have t5 : t ^ 5 ≤ t ^ 4 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have t6 : t ^ 6 ≤ t ^ 4 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have hb0 : 0 < b := by linarith
  have hbi : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have hbi0 : 0 ≤ b⁻¹ := by positivity
  have key : ∀ {x c w p e : ℝ}, |x| ≤ c * w * p → 1 ≤ c → w ≤ B → p ≤ e → 0 ≤ p → |x| ≤ c * B * e := by
    intro x c w p e h hc hw hp hp0
    refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hw (by linarith)) hp hp0 (by positivity))
  have e1 := key (k4 P.P4 t ht R q) h4 p1 le_rfl (by positivity)
  have e2 := key (k2 P.I2 t ht R hR q) h2 p2 le_rfl (by positivity)
  have e3 := key (k5 P.P5 t ht R q) h5 p3 t5 (by positivity)
  have e4 := key (k3 P.I3 t ht R q) h3 p4 t3 (by positivity)
  have e5 := key (k6 P.P6 t ht R q) h6 p5 t6 (by positivity)
  have e6 := key (k4 P.I4 t ht R q) h4 p6 t42 (by positivity)
  have e7 := key (k2 P.J2 t ht R hR q) h2 p7 le_rfl (by positivity)
  have hmul : ∀ {x k : ℝ}, |x| ≤ k → |b * x| ≤ b * k := fun h => by
    rw [abs_mul, abs_of_pos hb0]; exact mul_le_mul_of_nonneg_left h hb0.le
  have hmul' : ∀ {x k : ℝ}, |x| ≤ k → |b⁻¹ * x| ≤ k := fun {x k} h => by
    rw [abs_mul, abs_of_nonneg hbi0]
    exact (mul_le_of_le_one_left (abs_nonneg x) hbi).trans h
  unfold listsAt
  have f1 := hmul e1
  have f3 := hmul e3
  have f5 := hmul e5
  have f7 := hmul' e7
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add f1 e2)) f3)) e4)) f5)) e6)) f7).trans ?_)
  have g0 : 0 ≤ B * t ^ 2 := by positivity
  have g1 : 0 ≤ B * (b * t ^ 4) := by positivity
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C4) g0, mul_nonneg (by linarith : (0 : ℝ) ≤ C4) g1,
    mul_nonneg (by linarith : (0 : ℝ) ≤ C5) g0, mul_nonneg (by linarith : (0 : ℝ) ≤ C6) g0,
    mul_nonneg (by linarith : (0 : ℝ) ≤ C3) g1, mul_nonneg (by linarith : (0 : ℝ) ≤ C2) g1]

end Size

/-! ### 2. The masks -/

/-- The masked lists are the lists on the anchors with a good ball, up to a correction. -/
theorem list_split (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    VacRegime M hM T K d0 σ fun 𝒟 _ => ∃ C : ErrFamily M,
      C.IsCorrection 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (1 / 8 * 𝒟.H' ^ (-(1 / 4 : ℝ))) ∧
      ∀ (m : ℕ) [NeZero m], 𝒟.Per m → ∀ V : TorusConfig M m,
        listsSum 𝒟.T 𝒟.lists' 𝒟.P 𝒟.H' 𝒟.b' m V =
          (∑ o : TorusSite m, if GoodOn M 𝒟.t' 𝒟.ball (anchoredCfg V o) then
            𝒟.listBall (anchoredCfg V o) else 0) + C.bareSum 𝒟.R' m V := by
  obtain ⟨C, hC, hlist⟩ := exists_mask_lists hT hσ
  refine VacRegime.of_frame 0 fun fr hfr B hB => ⟨2 ^ 22, 0, fun Cadm P hCadm hP ε hε => ?_⟩
  have e1 := eventually_polylog_mul_le (Real.exp (gasExponent * (ballLoad : ℕ)) * (C * B * 6) * 8) 4 P
    (show (-1 : ℝ) < -(1 / 4 : ℝ) by norm_num)
  have e2 := eventually_polylog_mul_le 1 2 P (show (-1 : ℝ) < 0 by norm_num)
  filter_upwards [nums_of_frame (σ := σ) hfr hB Cadm hP, e1, e2, eventually_period σ hfr P hCadm] with
    H' hnum e1 e2 hper h b lists lists' al ka hD
  have hN := hnum h b lists lists' al ka hD
  have hp := fun m => hper h b lists lists' al ka m
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka
  have hTe : 𝒟.T = T := hfr.T_eq
  have hR := hN.one_le_R'
  have hH0 : 0 < 𝒟.H' := by linarith [hN.one_le_H']
  have hpn := hN.one_le_pn
  have hR1 : (1 : ℝ) ≤ 𝒟.R' := by exact_mod_cast hR
  have hinv : 𝒟.H' ^ (-1 : ℝ) = 𝒟.H'⁻¹ := Real.rpow_neg_one _
  have e1' : Real.exp (gasExponent * (ballLoad : ℕ)) * (C * B * 6) * 8 * ((𝒟.R' : ℝ) ^ 4 * 𝒟.pn ^ 4) * 𝒟.H'⁻¹ ≤
      𝒟.H' ^ (-(1 / 4 : ℝ)) := hinv ▸ e1
  have e2' : 1 * ((𝒟.R' : ℝ) ^ 2 * 𝒟.pn ^ 2) * 𝒟.H'⁻¹ ≤ 1 := by
    have h1 : 1 * ((𝒟.R' : ℝ) ^ 2 * 𝒟.pn ^ 2) * 𝒟.H' ^ (-1 : ℝ) ≤ 𝒟.H' ^ (0 : ℝ) := e2
    rwa [hinv, Real.rpow_zero] at h1
  have ht1 : 𝒟.t' ≤ 1 := by
    have h1 : 𝒟.t' ^ 2 ≤ 1 := by
      rw [hN.t'_sq]
      refine le_trans ?_ e2'
      have h2 : (1 : ℝ) ≤ (𝒟.R' : ℝ) ^ 2 := one_le_pow₀ hR1
      have h3 : 0 ≤ 𝒟.H'⁻¹ * 𝒟.pn ^ 2 := by positivity
      nlinarith
    exact (sq_le_one_iff₀ hN.t'_pos.le).mp h1
  let g : (LatticeSite → M.G) → ℝ := fun q => listsAt 𝒟.T 𝒟.lists' 𝒟.b' (ballMask M 𝒟.t' 𝒟.R' q) q
  let f : (LatticeSite → M.G) → ℝ := fun q => if GoodOn M 𝒟.t' 𝒟.ball q then 0 else g q
  obtain ⟨x1, x2, x3, x4⟩ := listsAt_exact (hTe ▸ hT) hD.inv' hR 𝒟.b'
    (Extract.goodMask_ball (M := M) 𝒟.t' 𝒟.R')
  have hgood : ∀ q, GoodOn M 𝒟.t' 𝒟.ball q → g q = 𝒟.listBall q := by
    intro q hq
    have h1 : ballMask M 𝒟.t' 𝒟.R' q = fun u : ℝ => u ≤ (𝒟.R' : ℝ) := by
      funext u
      refine propext ⟨fun h => h.1, fun h => ⟨h, hq.mono ?_⟩⟩
      exact (Extract.ball_mono (Extract.listMaskRad_le h)).trans ball8_subset
    change listsAt 𝒟.T 𝒟.lists' 𝒟.b' (ballMask M 𝒟.t' 𝒟.R' q) q = _
    rw [h1]; rfl
  have hgoodsq : ∀ (s : Fin 8) q, GoodOn M 𝒟.t' 𝒟.ball (fun x => q (squareSym s x)) ↔ GoodOn M 𝒟.t' 𝒟.ball q :=
    fun s q => by rw [← goodOn_square]; unfold VacData.ball; rw [vac_ball_square]
  have hstr : (ErrFamily.single 𝒟.ball ballLoad f).Str 𝒟.R' 𝒟.Per := by
    refine single_str _ _ (vac_ball_shape hR) (fun q q' h1 => ?_) ?_ (fun u v q => ?_) (fun s q => ?_)
      fun s => vac_ball_square _ s
    · have h2 : g q = g q' := x1 q q' fun x hx => h1 x (ball8_subset hx)
      simp only [f, goodOn_local 𝒟.t' 𝒟.ball h1, h2]
    · exact Measurable.ite (measurableSet_goodOn _ _) measurable_const x2
    · have h2 : g (fun x => u * q x * v) = g q := x3 u v q
      simp only [f, goodOn_mul, h2]
    · have h2 : g (fun x => q (squareSym s x)) = g q := x4 s q
      simp only [f, hgoodsq, h2]
  have hf : ∀ q, |f q| ≤ C * B * (𝒟.b' * 𝒟.t' ^ 4 + 𝒟.t' ^ 2) := by
    intro q
    have h1 := hlist 𝒟.lists' B hD.cap' 𝒟.t' hN.t'_pos ht1 𝒟.b' hN.b'_one 𝒟.R' hR q
    simp only [f]
    split_ifs
    · rw [abs_zero]; exact (abs_nonneg _).trans h1
    · have h2 : g q = listsAt T 𝒟.lists' 𝒟.b' (ballMask M 𝒟.t' 𝒟.R' q) q := by rw [← hTe]
      rw [h2]; exact h1
  refine ⟨ErrFamily.single 𝒟.ball ballLoad f, (single_isCorrection ((abs_nonneg _).trans (hf fun _ => 1)) hstr hf
    fun q hq => ite_eq_left hq).mono ?_, fun m _ hm V => ?_⟩
  · have h1 : 𝒟.b' * 𝒟.t' ^ 4 + 𝒟.t' ^ 2 ≤ 6 * (𝒟.pn ^ 4 * 𝒟.H'⁻¹) := by
      have h2 : 𝒟.t' ^ 4 = 𝒟.H'⁻¹ * 𝒟.H'⁻¹ * 𝒟.pn ^ 4 := by
        rw [show 𝒟.t' ^ 4 = (𝒟.t' ^ 2) ^ 2 by ring, hN.t'_sq]; ring
      have h3 : 𝒟.b' * 𝒟.t' ^ 4 ≤ 5 * 𝒟.H' * 𝒟.t' ^ 4 :=
        mul_le_mul_of_nonneg_right hN.b'_le (by have := hN.t'_pos; positivity)
      have h4 : 5 * 𝒟.H' * 𝒟.t' ^ 4 = 5 * (𝒟.pn ^ 4 * 𝒟.H'⁻¹) := by rw [h2]; field_simp
      have h5 : 𝒟.t' ^ 2 ≤ 𝒟.pn ^ 4 * 𝒟.H'⁻¹ := by
        rw [hN.t'_sq, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hpn (by norm_num)) (by positivity)
      linarith
    have h6 : 𝒟.pn ^ 4 * 𝒟.H'⁻¹ ≤ (𝒟.R' : ℝ) ^ 4 * 𝒟.pn ^ 4 * 𝒟.H'⁻¹ :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hR1)) (by positivity)
    have hCB : 0 ≤ C * B := by positivity
    calc Real.exp (gasExponent * (ballLoad : ℕ)) * (C * B * (𝒟.b' * 𝒟.t' ^ 4 + 𝒟.t' ^ 2))
        ≤ Real.exp (gasExponent * (ballLoad : ℕ)) * (C * B * (6 * ((𝒟.R' : ℝ) ^ 4 * 𝒟.pn ^ 4 * 𝒟.H'⁻¹))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCB) (Real.exp_pos _).le
          linarith
      _ = 1 / 8 * (Real.exp (gasExponent * (ballLoad : ℕ)) * (C * B * 6) * 8 *
          ((𝒟.R' : ℝ) ^ 4 * 𝒟.pn ^ 4) * 𝒟.H'⁻¹) := by ring
      _ ≤ 1 / 8 * 𝒟.H' ^ (-(1 / 4 : ℝ)) := by linarith
  · rw [single_bareSum (short_of_period (hp m hm).2), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    change g (anchoredCfg V o) = _
    simp only [f]
    split_ifs with h1
    · rw [hgood _ h1, add_zero]
    · rw [zero_add]

end PCMMassGap
