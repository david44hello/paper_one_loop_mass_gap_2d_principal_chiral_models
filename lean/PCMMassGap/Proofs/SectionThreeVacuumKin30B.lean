-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumNear30B
public import PCMMassGap.Proofs.SectionThreeVacuumFrame30B
import Mathlib

/-!
# Section 3, the vacuum part: the masked kinetic energy, anchor by anchor

`kin_split`: the shift of the kinetic energy is the sum of `kinBall` over the anchors with a good ball, up to a regular
family, which collects the distant pairs, and a correction, which collects the masks.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter
open VacData (ballLoad)

/-! ### 1. Exponentials of the radius -/

/-- An exponential of the radius beats every power of `H`. -/
lemma eventually_exp_rad_le (K : ℝ) {c : ℝ} (hc : 0 < c) (p : ℝ) :
    ∀ᶠ H : ℝ in atTop, K * Real.exp (-(c * levelRad H)) ≤ H ^ (-p) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 ((|K| + |p|) / c)),
    eventually_gt_atTop 0] with H hH hH0
  have h1 : 1 ≤ Real.log H := (le_max_left _ _).trans hH
  have h2 : (|K| + |p|) / c ≤ Real.log H := (le_max_right _ _).trans hH
  rw [div_le_iff₀ hc] at h2
  have h3 : Real.log H ^ 2 ≤ levelRad H := by unfold levelRad; exact Nat.le_ceil _
  have h4 : (|K| + |p|) * Real.log H ≤ c * levelRad H := by nlinarith [mul_le_mul_of_nonneg_left h3 hc.le]
  have h5 : K ≤ Real.exp (|K| * Real.log H) := by
    have h6 := Real.add_one_le_exp (|K| * Real.log H)
    have h7 : |K| ≤ |K| * Real.log H := le_mul_of_one_le_right (abs_nonneg K) h1
    linarith [le_abs_self K]
  calc K * Real.exp (-(c * levelRad H)) ≤ Real.exp (|K| * Real.log H) * Real.exp (-(c * levelRad H)) :=
        mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    _ = Real.exp (|K| * Real.log H - c * levelRad H) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-p * Real.log H) := by
        refine Real.exp_le_exp.mpr ?_
        have h8 : -|p| * Real.log H ≤ -p * Real.log H :=
          mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self p)) (by linarith)
        nlinarith
    _ = H ^ (-p) := VacData.exp_log_mul hH0 _

/-! ### 2. The split -/

section Split

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

lemma nearSum_local {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) {R : ℕ} (hR : 1 ≤ R) (h : ℕ)
    (d0 t : ℝ) {q q' : LatticeSite → M.G} (hq : ∀ x ∈ latticeBall (8 * R), q x = q' x) :
    nearSum fam M h R d0 t q = nearSum fam M h R d0 t q' := by
  unfold nearSum Extract.pairEnergy
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2⟩ := mem_nearSet.mp hp
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  exact Extract.pairOne_local fam hR h d0 t p subset_rfl (Extract.ball_mono (by omega) h1)
    (Extract.ball_mono (by omega) h2) fun x hx => hq _ (mem_ball_sym hx g)

lemma nearSum_meas {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h R : ℕ) (d0 t : ℝ) :
    Measurable (nearSum fam M h R d0 t) := by
  unfold nearSum Extract.pairEnergy
  exact Finset.measurable_sum _ fun p _ => measurable_const.mul (Finset.measurable_sum _ fun s _ =>
    (Extract.pairOne_meas fam h R d0 t p).comp (Extract.measurable_turn s))

lemma nearSum_spin {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h R : ℕ) (d0 t : ℝ) (u v : M.G)
    (q : LatticeSite → M.G) : nearSum fam M h R d0 t (fun x => u * q x * v) = nearSum fam M h R d0 t q := by
  unfold nearSum Extract.pairEnergy
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun s _ => Extract.pairOne_spin fam h R d0 t p u v fun x => q (squareSym s x)

lemma nearSum_sym {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h R : ℕ) (d0 t : ℝ) (s : Fin 8)
    (q : LatticeSite → M.G) : nearSum fam M h R d0 t (fun x => q (squareSym s x)) = nearSum fam M h R d0 t q := by
  unfold nearSum Extract.pairEnergy
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  exact Extract.sum_turn s fun φ => Extract.pairOne fam M h R d0 t p fun x => q (φ x)

/-- The affine coefficient of the distant pairs is exponentially small. -/
lemma far_coeff_le {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h R : ℕ) {K : ℝ}
    (hK : ∀ S : Finset (LatticeSite × LatticeSite),
      ∑ p ∈ S, (farMaj fam h R p * Extract.pairWt p) ≤ K) :
    (Summable fun p => if nearPair R p then 0 else Extract.kinCoeff fam h p * Extract.dot p) ∧
      |∑' p, if nearPair R p then 0 else Extract.kinCoeff fam h p * Extract.dot p| ≤ K := by
  have h0 : ∀ p, 0 ≤ farMaj fam h R p * Extract.pairWt p := fun p =>
    mul_nonneg (farMaj_nonneg fam h R p) (zero_le_one.trans (Extract.one_le_pairWt p))
  have h1 : ∀ p : LatticeSite × LatticeSite, ‖if nearPair R p then 0 else Extract.kinCoeff fam h p * Extract.dot p‖ ≤
      farMaj fam h R p * Extract.pairWt p := fun p => by
    unfold farMaj
    split_ifs
    · simp
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (Extract.abs_kinCoeff_le fam h p) (Extract.abs_dot_le_pairWt p) (abs_nonneg _)
        (Extract.kinMaj_nonneg fam h p)
  have hs : Summable fun p => farMaj fam h R p * Extract.pairWt p := summable_of_sum_le h0 hK
  refine ⟨Summable.of_norm_bounded hs h1, ?_⟩
  rw [← Real.norm_eq_abs]
  exact (tsum_of_norm_bounded hs.hasSum h1).trans (hs.tsum_le_of_sum_le hK)

/-- Sorting the pairs at one anchor. -/
lemma pair_split {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h R : ℕ) (d0 t lam : ℝ)
    (hs : Summable fun p => if nearPair R p then 0 else Extract.kinCoeff fam h p * Extract.dot p)
    (q : LatticeSite → M.G) :
    ∑' p, (if nearPair R p then 0 else -lam * (Extract.pairEnergy fam M h R d0 t p q -
        Extract.kinCoeff fam h p * Extract.dot p * Extract.maskS M T t q)) =
      -lam * (∑' p, Extract.pairEnergy fam M h R d0 t p q) + lam * nearSum fam M h R d0 t q +
        lam * (∑' p, if nearPair R p then 0 else Extract.kinCoeff fam h p * Extract.dot p) *
          Extract.maskS M T t q := by
  obtain ⟨h1, -⟩ := Extract.summable_pairEnergy (M := M) fam h R d0 t q
  have h2 : Summable fun p => if nearPair R p then Extract.pairEnergy fam M h R d0 t p q else 0 :=
    summable_of_ne_finset_zero (s := nearSet R) fun p hp => ite_eq_right fun h3 => hp (mem_nearSet.mpr h3)
  have h3 : ∑' p, (if nearPair R p then Extract.pairEnergy fam M h R d0 t p q else 0) =
      nearSum fam M h R d0 t q := by
    rw [tsum_eq_sum (s := nearSet R) fun p hp => ite_eq_right fun h3 => hp (mem_nearSet.mpr h3)]
    exact Finset.sum_congr rfl fun p hp => ite_eq_left (mem_nearSet.mp hp)
  have h4 : ∀ p, (if nearPair R p then 0 else -lam * (Extract.pairEnergy fam M h R d0 t p q -
      Extract.kinCoeff fam h p * Extract.dot p * Extract.maskS M T t q)) =
      -lam * Extract.pairEnergy fam M h R d0 t p q +
        lam * (if nearPair R p then Extract.pairEnergy fam M h R d0 t p q else 0) +
        lam * Extract.maskS M T t q * (if nearPair R p then 0 else Extract.kinCoeff fam h p * Extract.dot p) :=
    fun p => by split_ifs <;> ring
  rw [tsum_congr h4, ((h1.mul_left (-lam)).add (h2.mul_left lam)).tsum_add (hs.mul_left _),
    (h1.mul_left (-lam)).tsum_add (h2.mul_left lam), tsum_mul_left, tsum_mul_left, tsum_mul_left, h3]
  ring

end Split

/-- The shift of the kinetic energy is the sum of `kinBall` over the anchors with a good ball, up to a
regular family, which collects the tails of the kernel, and a correction, which collects the masks. -/
theorem kin_split (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    VacRegime M hM T K d0 σ fun 𝒟 ε => ∃ F C : ErrFamily M,
      F.Reg 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (ε * errCap 𝒟.H') ∧
      C.IsCorrection 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (1 / 8 * 𝒟.H' ^ (-(1 / 4 : ℝ))) ∧
      ∀ (m : ℕ) [NeZero m], 𝒟.Per m → ∀ V : TorusConfig M m,
        (𝒟.al + 𝒟.ka / 𝒟.b) * kinEnergy 𝒟.fam 𝒟.d0 (𝒟.h + 1) m 𝒟.t' V =
          (∑ o : TorusSite m, if GoodOn M 𝒟.t' 𝒟.ball (anchoredCfg V o) then
            (𝒟.al + 𝒟.ka / 𝒟.b) * 𝒟.kinBall (anchoredCfg V o) else 0) +
          F.torusSum 𝒟.R' m 𝒟.t' V + C.bareSum 𝒟.R' m V := by
  have hG : (0 : ℝ) ≤ gasExponent := by unfold gasExponent; positivity
  have hm := K.m_op_pos
  obtain ⟨C₁, R₁, hC₁, hfar⟩ := exists_farTerms (CM := K.C_M) hT hm hG
  obtain ⟨W, R₂, hW, hcoef⟩ := exists_far_sum (C := K.C_M) hm (le_refl (0 : ℝ))
  obtain ⟨C₂, hC₂, hnear⟩ := exists_near_le M (CM := K.C_M) hm
  obtain ⟨C₃, hC₃, hcS⟩ := Extract.exists_c8_compS hT
  obtain ⟨C₄, hC₄, hcSb⟩ := Extract.exists_compS_le T
  refine VacRegime.of_frame 0 fun fr hfr B hB => ⟨2 ^ 22, 0, fun Cadm P hCadm hP ε hε => ?_⟩
  set c₀ := K.m_op / 8 with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  set EB := Real.exp (gasExponent * (ballLoad : ℕ)) with hEB
  have e1 := eventually_exp_rad_le (ε⁻¹ * (C₁ * (2 * B) + EB * (2 * B * W * C₃))) hc₀pos 3
  have e2 := eventually_exp_rad_le (32 * (C₁ * (2 * B) + EB * (2 * B * W * C₄))) hc₀pos 1
  have e3 := eventually_polylog_mul_le (32 * (EB * (2 * B * C₂))) 1 P (show (-(1 / 2 : ℝ)) < -(1 / 4 : ℝ) by norm_num)
  have e4 := eventually_exp_rad_le (2 * Real.sqrt M.repDim * Real.exp (3 * c₀)) hc₀pos (1 / 2)
  have e5 := eventually_polylog_mul_le 1 2 P (show (-1 : ℝ) < 0 by norm_num)
  filter_upwards [nums_of_frame (σ := σ) hfr hB Cadm hP, eventually_period σ hfr P hCadm, e1, e2, e3, e4, e5,
    eventually_le_levelRad R₁, eventually_le_levelRad R₂] with
    H' hnum hper e1 e2 e3 e4 e5 hR₁ hR₂ h b lists lists' al ka hD
  have hN := hnum h b lists lists' al ka hD
  have hp := fun m => hper h b lists lists' al ka m
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka
  have hTe : 𝒟.T = T := hfr.T_eq
  have hfam : K.For 𝒟.fam := hfr.consts
  have hfm : 𝒟.fam.m_op = K.m_op := hfam.1
  have hfC : 𝒟.fam.C_M = K.C_M := hfam.2.2.2.2.1
  have hd0e : 𝒟.d0 = d0 := hfr.d0_eq
  have hR := hN.one_le_R'
  have hR1 : (1 : ℝ) ≤ 𝒟.R' := by exact_mod_cast hR
  have hR₁' : R₁ ≤ 𝒟.R' := by exact_mod_cast hR₁
  have hR₂' : R₂ ≤ 𝒟.R' := by exact_mod_cast hR₂
  have hpn := hN.one_le_pn
  have hH0 : 0 < 𝒟.H' := by linarith [hN.one_le_H']
  have ht0 := hN.t'_pos
  have ht1 : 𝒟.t' ≤ 1 := by
    have h1 : 1 * ((𝒟.R' : ℝ) ^ 2 * 𝒟.pn ^ 2) * 𝒟.H' ^ (-1 : ℝ) ≤ 𝒟.H' ^ (0 : ℝ) := e5
    rw [Real.rpow_neg_one, Real.rpow_zero] at h1
    have h2 : 𝒟.t' ^ 2 ≤ 1 := by
      rw [hN.t'_sq]
      have h3 : (1 : ℝ) ≤ (𝒟.R' : ℝ) ^ 2 := one_le_pow₀ hR1
      have h4 : 0 ≤ 𝒟.H'⁻¹ * 𝒟.pn ^ 2 := by positivity
      nlinarith
    exact (sq_le_one_iff₀ ht0.le).mp h2
  have e1' : ε⁻¹ * (C₁ * (2 * B) + EB * (2 * B * W * C₃)) * Real.exp (-(c₀ * 𝒟.R')) ≤ 𝒟.H' ^ (-(3 : ℝ)) := e1
  have e2' : 32 * (C₁ * (2 * B) + EB * (2 * B * W * C₄)) * Real.exp (-(c₀ * 𝒟.R')) ≤ 𝒟.H' ^ (-(1 : ℝ)) := e2
  have e3' : 32 * (EB * (2 * B * C₂)) * ((𝒟.R' : ℝ) ^ 1 * 𝒟.pn ^ 1) * 𝒟.H' ^ (-(1 / 2 : ℝ)) ≤
      𝒟.H' ^ (-(1 / 4 : ℝ)) := e3
  have e4' : 2 * Real.sqrt M.repDim * Real.exp (3 * c₀) * Real.exp (-(c₀ * 𝒟.R')) ≤ 𝒟.H' ^ (-(1 / 2 : ℝ)) := e4
  clear e1 e2 e3 e4 e5 hnum hper hR₁ hR₂
  clear_value 𝒟
  clear hfr
  have hd0' : 0 ≤ 𝒟.d0 := by rw [hd0e]; exact hd0.le
  have hd1' : 𝒟.d0 ≤ 1 := by rw [hd0e]; linarith [K.c0_le_one]
  -- the number in front of the energy
  set lam := 𝒟.al + 𝒟.ka / 𝒟.b with hlam
  have hlamB : |lam| ≤ 2 * B := by
    have h1 : |𝒟.ka / 𝒟.b| ≤ B := by
      rw [abs_div, abs_of_pos (by linarith [hN.b_one] : 0 < 𝒟.b)]
      exact (div_le_self (abs_nonneg _) hN.b_one).trans hD.ka_le
    exact (abs_add_le _ _).trans (by linarith [hD.al_le])
  set δ := Real.exp (-(c₀ * 𝒟.R')) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  -- the mask condition
  have hmask : 2 * Real.sqrt M.repDim ≤ 𝒟.t' * Real.exp ((8 * 𝒟.R' - 3 : ℝ) / maskLen 𝒟.fam) := by
    have h1 : 𝒟.H' ^ (-(1 / 2 : ℝ)) ≤ 𝒟.t' :=
      le_mul_of_one_le_right (Real.rpow_nonneg hH0.le _) hpn
    have h2 : (8 * 𝒟.R' - 3 : ℝ) / maskLen 𝒟.fam = K.m_op * 𝒟.R' - 3 * c₀ := by
      unfold maskLen; rw [hfm, hc₀]; field_simp
    have h3 : Real.exp (3 * c₀) * δ * Real.exp ((8 * 𝒟.R' - 3 : ℝ) / maskLen 𝒟.fam) ≥ 1 := by
      rw [h2, hδ, ← Real.exp_add, ← Real.exp_add]
      refine Real.one_le_exp ?_
      rw [hc₀]
      nlinarith
    calc 2 * Real.sqrt M.repDim ≤ 2 * Real.sqrt M.repDim *
          (Real.exp (3 * c₀) * δ * Real.exp ((8 * 𝒟.R' - 3 : ℝ) / maskLen 𝒟.fam)) :=
          le_mul_of_one_le_right (by positivity) h3
      _ = 2 * Real.sqrt M.repDim * Real.exp (3 * c₀) * δ *
          Real.exp ((8 * 𝒟.R' - 3 : ℝ) / maskLen 𝒟.fam) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (e4'.trans h1) (Real.exp_pos _).le
  -- the distant pairs
  obtain ⟨𝒯, h𝒯⟩ := hfar 𝒟.fam hfm hfC 𝒟.d0 𝒟.t' hd0' hd1' ht0 ht1 𝒟.R' hR₁' hR (𝒟.h + 1) lam
  have hcoefS : ∀ S : Finset (LatticeSite × LatticeSite),
      ∑ p ∈ S, (farMaj 𝒟.fam (𝒟.h + 1) 𝒟.R' p * Extract.pairWt p) ≤ W * δ := fun S => by
    have h1 := hcoef 𝒟.fam hfm hfC (𝒟.h + 1) 𝒟.R' hR₂' hR S
    simpa only [zero_mul, Real.exp_zero, one_mul] using h1
  obtain ⟨hsum, hθ⟩ := far_coeff_le 𝒟.fam (𝒟.h + 1) 𝒟.R' hcoefS
  set θ := ∑' p, if nearPair 𝒟.R' p then 0 else
    Extract.kinCoeff 𝒟.fam (𝒟.h + 1) p * Extract.dot p with hθdef
  -- the two single labels
  let f₁ : (LatticeSite → M.G) → ℝ := fun q => lam * θ * compS M T q
  let f₂ : (LatticeSite → M.G) → ℝ := fun q => if GoodOn M 𝒟.t' 𝒟.ball q then 0 else
    lam * nearSum 𝒟.fam M (𝒟.h + 1) 𝒟.R' 𝒟.d0 𝒟.t' q + lam * θ * Extract.maskS M T 𝒟.t' q
  have hb1 : latticeBall 1 ⊆ 𝒟.ball := Extract.ball_mono (by unfold VacData.ballRad; omega)
  have hlt : |lam * θ| ≤ 2 * B * (W * δ) := by
    rw [abs_mul]; exact mul_le_mul hlamB hθ (abs_nonneg _) (by linarith)
  have hstr₁ : (ErrFamily.single 𝒟.ball ballLoad f₁).Str 𝒟.R' 𝒟.Per := by
    refine single_str _ _ (vac_ball_shape hR) (fun q q' h1 => ?_) ((Extract.measurable_compS T).const_mul _)
      (fun u v q => ?_) (fun g q => ?_) fun g => vac_ball_square _ g
    · simp only [f₁, Extract.compS_local T fun x hx => h1 x (hb1 hx)]
    · simp only [f₁, Extract.compS_spin hT]
    · simp only [f₁, vac_compS_sym]
  have hgoodsq : ∀ (s : Fin 8) q, GoodOn M 𝒟.t' 𝒟.ball (fun x => q (squareSym s x)) ↔ GoodOn M 𝒟.t' 𝒟.ball q :=
    fun s q => by rw [← goodOn_square]; unfold VacData.ball; rw [vac_ball_square]
  have hstr₂ : (ErrFamily.single 𝒟.ball ballLoad f₂).Str 𝒟.R' 𝒟.Per := by
    refine single_str _ _ (vac_ball_shape hR) (fun q q' h1 => ?_) ?_
      (fun u v q => ?_) (fun g q => ?_) fun g => vac_ball_square _ g
    · simp only [f₂, goodOn_local 𝒟.t' 𝒟.ball h1, Extract.maskS_local fun x hx => h1 x (hb1 hx),
        nearSum_local 𝒟.fam hR (𝒟.h + 1) 𝒟.d0 𝒟.t' fun x hx => h1 x (ball8_subset hx)]
    · exact Measurable.ite (measurableSet_goodOn _ _) measurable_const
        (((nearSum_meas 𝒟.fam (𝒟.h + 1) 𝒟.R' 𝒟.d0 𝒟.t').const_mul _).add
          ((Extract.measurable_maskS 𝒟.t').const_mul _))
    · simp only [f₂, goodOn_mul, nearSum_spin, Extract.maskS_spin hT]
    · simp only [f₂, hgoodsq, nearSum_sym, Extract.maskS_sym]
  have hf₁ : C8Bound M 𝒟.T latNorm (terminalCutoff 𝒟.P 𝒟.H') {q | SmallOn M (4 * terminalCutoff 𝒟.P 𝒟.H') 𝒟.ball q} f₁
      (2 * B * (W * δ) * (C₃ * 1)) := by
    rw [hTe]
    refine ((hcS 𝒟.t' ht0 ht1 𝒟.ball hb1).const_mul (lam * θ)).weaken subset_rfl ?_
    refine mul_le_mul hlt (mul_le_mul_of_nonneg_left (pow_le_one₀ ht0.le ht1) (by linarith)) (by positivity)
      (by positivity)
  have hf₂ : ∀ q, |f₂ q| ≤ 2 * B * (C₂ * 𝒟.t') + 2 * B * (W * δ) * C₄ := by
    intro q
    simp only [f₂]
    split_ifs
    · rw [abs_zero]; positivity
    · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul hlamB (hnear 𝒟.fam hfm hfC 𝒟.d0 𝒟.t' hd0' hd1' ht0 ht1 (𝒟.h + 1) 𝒟.R' hR q)
          (abs_nonneg _) (by linarith)
      · rw [abs_mul]
        refine mul_le_mul hlt ?_ (abs_nonneg _) (by positivity)
        unfold Extract.maskS
        split_ifs
        · exact hcSb q
        · rw [abs_zero]; exact hC₄
  have hF1 : 𝒯.err.neg.Reg 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (C₁ * |lam| * Real.exp (-(c₀ * 𝒟.R'))) := by
    rw [hTe]; exact (𝒯.err_reg ht0 𝒟.L 𝒟.Cadm).neg
  have hF2 := single_reg (A := gasExponent) (by positivity) hstr₁ hf₁
  have hC1 := (𝒯.corr_isCorrection ht0 𝒟.L 𝒟.Cadm).neg
  have hC2 := single_isCorrection (H := 𝒟.H') (P := 𝒟.P) (L := 𝒟.L) (Cadm := 𝒟.Cadm) (A := gasExponent)
    ((abs_nonneg _).trans (hf₂ fun _ => 1)) hstr₂ hf₂ fun q hq => ite_eq_left hq
  refine ⟨𝒯.err.neg.add (ErrFamily.single 𝒟.ball ballLoad f₁), 𝒯.corr.neg.add (ErrFamily.single 𝒟.ball ballLoad f₂),
    (hF1.add hF2).mono ?_, (hC1.add hC2).mono ?_, fun m _ hm V => ?_⟩
  · -- the norm of the regular part
    have h1 : 𝒟.H' ^ (-(3 : ℝ)) ≤ errCap 𝒟.H' :=
      Real.rpow_le_rpow_of_exponent_le hN.one_le_H' (by norm_num)
    have h2 : C₁ * |lam| * δ ≤ C₁ * (2 * B) * δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlamB (by linarith)) hδ0.le
    have h3 : (C₁ * (2 * B) + EB * (2 * B * W * C₃)) * δ ≤ ε * errCap 𝒟.H' := by
      have h4 := mul_le_mul_of_nonneg_left (e1'.trans h1) hε.le
      calc _ = ε * (ε⁻¹ * (C₁ * (2 * B) + EB * (2 * B * W * C₃)) * δ) := by field_simp
        _ ≤ _ := h4
    refine le_trans ?_ h3
    calc _ ≤ C₁ * (2 * B) * δ + EB * (2 * B * (W * δ) * (C₃ * 1)) := add_le_add h2 le_rfl
      _ = _ := by ring
  · -- the norm of the correction
    have h1 : 𝒟.H' ^ (-(1 : ℝ)) ≤ 𝒟.H' ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN.one_le_H' (by norm_num)
    have h2 : C₁ * |lam| * δ ≤ C₁ * (2 * B) * δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlamB (by linarith)) hδ0.le
    have h3 := e3'
    have h4 : EB * (2 * B * (C₂ * 𝒟.t')) ≤ EB * (2 * B * C₂) * ((𝒟.R' : ℝ) ^ 1 * 𝒟.pn ^ 1) * 𝒟.H' ^ (-(1 / 2 : ℝ)) := by
      have h5 : 𝒟.t' = 𝒟.H' ^ (-(1 / 2 : ℝ)) * 𝒟.pn := rfl
      rw [h5, pow_one, pow_one]
      have h6 : 0 ≤ EB * (2 * B * C₂) * 𝒟.pn * 𝒟.H' ^ (-(1 / 2 : ℝ)) := by
        have := Real.rpow_nonneg hH0.le (-(1 / 2 : ℝ)); positivity
      calc _ = 1 * (EB * (2 * B * C₂) * 𝒟.pn * 𝒟.H' ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ 𝒟.R' * (EB * (2 * B * C₂) * 𝒟.pn * 𝒟.H' ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_right hR1 h6
        _ = _ := by ring
    have h7 : (C₁ * (2 * B) + EB * (2 * B * W * C₄)) * δ ≤ 1 / 32 * 𝒟.H' ^ (-(1 / 4 : ℝ)) := by
      linarith [e2'.trans h1]
    have h8 : 0 ≤ 𝒟.H' ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hH0.le _
    calc _ ≤ C₁ * (2 * B) * δ + EB * (2 * B * (C₂ * 𝒟.t') + 2 * B * (W * δ) * C₄) := add_le_add h2 le_rfl
      _ = (C₁ * (2 * B) + EB * (2 * B * W * C₄)) * δ + EB * (2 * B * (C₂ * 𝒟.t')) := by ring
      _ ≤ _ := by linarith
  · -- the identity
    have hshort : IsShort m 𝒟.R' ballLoad := short_of_period (hp m hm).2
    have s1 : (𝒯.err.neg.add (ErrFamily.single 𝒟.ball ballLoad f₁)).torusSum 𝒟.R' m 𝒟.t' V =
        𝒯.err.neg.torusSum 𝒟.R' m 𝒟.t' V + (ErrFamily.single 𝒟.ball ballLoad f₁).torusSum 𝒟.R' m 𝒟.t' V :=
      hF1.torusSum_add hF2 hG ht0 hm V
    have s2 : (𝒯.corr.neg.add (ErrFamily.single 𝒟.ball ballLoad f₂)).bareSum 𝒟.R' m V =
        𝒯.corr.neg.bareSum 𝒟.R' m V + (ErrFamily.single 𝒟.ball ballLoad f₂).bareSum 𝒟.R' m V :=
      hC1.bdd.bareSum_add hC2.bdd hG hm V
    have s3 : 𝒯.err.neg.torusSum 𝒟.R' m 𝒟.t' V = -𝒯.err.torusSum 𝒟.R' m 𝒟.t' V := ErrFamily.neg_torusSum _ _ m _ V
    have s4 : 𝒯.corr.neg.bareSum 𝒟.R' m V = -𝒯.corr.bareSum 𝒟.R' m V := ErrFamily.neg_bareSum _ _ m V
    have s5 : ∑ o, ∑' p, 𝒯.g (some m) p (anchoredCfg V o) =
        𝒯.err.torusSum 𝒟.R' m 𝒟.t' V + 𝒯.corr.bareSum 𝒟.R' m V := 𝒯.sum_split ht0 hG hG m V
    have s6 : ∀ o : TorusSite m, ∑' p, 𝒯.g (some m) p (anchoredCfg V o) =
        -lam * (∑' p, Extract.pairEnergy 𝒟.fam M (𝒟.h + 1) 𝒟.R' 𝒟.d0 𝒟.t' p (anchoredCfg V o)) +
          lam * nearSum 𝒟.fam M (𝒟.h + 1) 𝒟.R' 𝒟.d0 𝒟.t' (anchoredCfg V o) +
          lam * θ * Extract.maskS M T 𝒟.t' (anchoredCfg V o) := fun o => by
      rw [tsum_congr fun p => h𝒯 (some m) p (anchoredCfg V o)]
      exact pair_split 𝒟.fam (𝒟.h + 1) 𝒟.R' 𝒟.d0 𝒟.t' lam hsum _
    have s7 := Extract.kinEnergy_eq_sum 𝒟.fam (n := m) (R := 𝒟.R') ht0 hmask 𝒟.d0 (𝒟.h + 1) V
    have s8 := single_torusSum (B := 𝒟.ball) (f := f₁) hshort 𝒟.t' V
    have s9 := single_bareSum (B := 𝒟.ball) (f := f₂) hshort V
    rw [s1, s2, s3, s4, s8, s9, s7, Finset.mul_sum]
    have s10 : 𝒯.err.torusSum 𝒟.R' m 𝒟.t' V + 𝒯.corr.bareSum 𝒟.R' m V =
        ∑ o : TorusSite m, (-lam * (∑' p, Extract.pairEnergy 𝒟.fam M (𝒟.h + 1) 𝒟.R' 𝒟.d0 𝒟.t' p (anchoredCfg V o)) +
          lam * nearSum 𝒟.fam M (𝒟.h + 1) 𝒟.R' 𝒟.d0 𝒟.t' (anchoredCfg V o) +
          lam * θ * Extract.maskS M T 𝒟.t' (anchoredCfg V o)) := by
      rw [← s5]; exact Finset.sum_congr rfl fun o _ => s6 o
    have s11 : ∀ o : TorusSite m,
        lam * (∑' p, Extract.pairEnergy 𝒟.fam M (𝒟.h + 1) 𝒟.R' 𝒟.d0 𝒟.t' p (anchoredCfg V o)) =
        (if GoodOn M 𝒟.t' 𝒟.ball (anchoredCfg V o) then lam * 𝒟.kinBall (anchoredCfg V o) else 0) -
          (-lam * (∑' p, Extract.pairEnergy 𝒟.fam M (𝒟.h + 1) 𝒟.R' 𝒟.d0 𝒟.t' p (anchoredCfg V o)) +
            lam * nearSum 𝒟.fam M (𝒟.h + 1) 𝒟.R' 𝒟.d0 𝒟.t' (anchoredCfg V o) +
            lam * θ * Extract.maskS M T 𝒟.t' (anchoredCfg V o)) +
          (if GoodOn M 𝒟.t' 𝒟.ball (anchoredCfg V o) then f₁ (anchoredCfg V o) else 0) +
          f₂ (anchoredCfg V o) := fun o => by
      simp only [f₁, f₂]
      split_ifs with hg
      · have h1 := nearSum_good 𝒟 hR 𝒟.d0 ht0 (hg.mono ball8_subset)
        have h2 : Extract.maskS M T 𝒟.t' (anchoredCfg V o) = compS M T (anchoredCfg V o) :=
          ite_eq_left (hg.mono hb1)
        rw [h1, h2]; ring
      · ring
    rw [Finset.sum_congr rfl fun o _ => s11 o]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at s10 ⊢
    linarith

end PCMMassGap
