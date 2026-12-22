-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExpFullV30B
public import PCMMassGap.Proofs.SectionThreeVacuumLawPolCov30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpLoc30B
import Mathlib

/-!
# Section 3, the vacuum part: the conditions of the comparison hold for a large range

* `vacx_cov_row`: the rows of the window covariance and of the complete covariance are close.
* `vacx_cmpV_ok`: the conditions `VacData.CmpV` hold with `A = exp(c R)`, `a = E R²`, `r = ρ / (E R²)`.
* `vacx_win_ok`: the conditions of `vacx_window` hold for all windows between `g` and `H'^(-1/40)`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology Matrix.Norms.Operator
open Classical Filter

variable {M : PCMGroupRep} {σ : ℝ}

/-! ### 1. Rows of the covariances -/

/-- The window covariance has finite range. -/
lemma vacx_windowCov_supp {L : ℕ} [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m R : ℕ) [NeZero m]
    {x y : TorusSite (m * L)} (hne : windowCov fam h m R x y ≠ 0) : torusSiteDist (m * L) x y ≤ kernelRange R := by
  by_contra hcon
  have hcon' : ¬ torusL1Dist (m * L) x y ≤ (kernelRange R : ℝ) := by
    rw [torusL1Dist_eq_cast]; exact_mod_cast hcon
  refine hne ?_
  have key : ∀ (hx : x ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L))))
      (hy : y ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L)))),
      (1 / 2 : ℝ) * (principalWindowInvMat
        (fun x y : {z // z ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L)))} => cutPrec fam h m R x.1 y.1)
        (holeExtWindow m L ∅ (kernelRange R : ℝ)) ⟨x, hx⟩ ⟨y, hy⟩ + principalWindowInvMat
        (fun x y : {z // z ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L)))} => cutPrec fam h m R x.1 y.1)
        (holeExtWindow m L ∅ (kernelRange R : ℝ)) ⟨y, hy⟩ ⟨x, hx⟩) = 0 := fun hx hy => by
    have hx' : (⟨x, hx⟩ : {z // z ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L)))}) ∉
        holeExtWindow m L ∅ (kernelRange R : ℝ) ⟨y, hy⟩ := by
      simp only [holeExtWindow, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [torusL1Dist_eq_cast, torusSiteDist_symm, ← torusL1Dist_eq_cast]
    have hy' : (⟨y, hy⟩ : {z // z ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L)))}) ∉
        holeExtWindow m L ∅ (kernelRange R : ℝ) ⟨x, hx⟩ := by
      simp only [holeExtWindow, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcon'
    simp only [principalWindowInvMat]
    rw [dite_eq_right hx', dite_eq_right hy']
    simp
  exact key _ _

/-- **Rows of the two covariances.** -/
theorem vacx_cov_row {L : ℕ} [NeZero L] (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350) {τ : ℝ} (hτ : 0 < τ)
    (htor : ∃ K : ℝ, 1 ≤ K ∧ ∀ (h m : ℕ) [NeZero m] (x y : TorusSite (m * L)),
      |torusC fam h m x y| ≤ K * Real.exp (-(8 * τ) * (torusL1Dist (m * L) x y / L))) :
    ∃ E c r₀ : ℝ, 1 ≤ E ∧ 0 < c ∧ ∀ (h m R : ℕ) [NeZero m], r₀ ≤ R → 1 ≤ R → ∀ A : ℝ, 0 < A → A ≤ Real.exp (c * R) →
      ∀ x : TorusSite (m * L), KB A (E * (R : ℝ) ^ 2) (windowCov fam h m R x) (torusC fam h m x) := by
  obtain ⟨K, c, r₀, hK, hc, hw⟩ := vacq_window_cov hL fam hhist
  obtain ⟨K₂, hK₂, ht⟩ := htor
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  set α : ℝ := 4 * τ / L with hα
  have hα0 : 0 < α := by positivity
  set S : ℝ := envqS α with hS
  have hS0 : 0 < S := envq_S_pos hα0
  have hK₂0 : 0 < K₂ := by linarith
  have hK0 : 0 < K := by linarith
  set E : ℝ := 9 * K + K₂ * S * Real.exp α with hE
  have hE1 : 0 ≤ K₂ * S * Real.exp α := by positivity
  have hE2 : K₂ * S ≤ K₂ * S * Real.exp α := le_mul_of_one_le_right (by positivity) (Real.one_le_exp hα0.le)
  refine ⟨E, min c (α / 1000), r₀, by linarith, lt_min hc (by positivity), fun h m R _ hR hR1 A hA hAR x => ?_⟩
  obtain ⟨-, hw1, -, hw2⟩ := hw h m R hR
  have hR1' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hR2 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := one_le_pow₀ hR1'
  have hkR : kernelRange R ≤ R := Nat.div_le_self _ _
  have hkR' : (kernelRange R : ℝ) ≤ R := by exact_mod_cast hkR
  have hkR0 : (0 : ℝ) ≤ kernelRange R := Nat.cast_nonneg _
  -- the count
  have hcount : ∀ B : ℝ, 0 ≤ B → ∑ y, (if torusSiteDist (m * L) x y ≤ kernelRange R then B else 0) ≤ 9 * (R : ℝ) ^ 2 * B :=
    fun B hB => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hB
      have h1 : ((Finset.univ.filter fun y => torusSiteDist (m * L) x y ≤ kernelRange R).card : ℝ) ≤
          (2 * (kernelRange R : ℝ) + 1) ^ 2 := by exact_mod_cast torusSiteDist_ball_card_le (m * L) x (kernelRange R)
      refine h1.trans ?_
      calc (2 * (kernelRange R : ℝ) + 1) ^ 2 ≤ (3 * (R : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = _ := by ring
  -- the decay
  have hdec : ∀ y, |torusC fam h m x y| ≤ K₂ * (Real.exp (-α * torusL1Dist (m * L) x y) *
      Real.exp (-α * torusL1Dist (m * L) x y)) := fun y => by
    refine (ht h m x y).trans (mul_le_mul_of_nonneg_left ?_ hK₂0.le)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr (le_of_eq ?_)
    rw [hα]; field_simp; ring
  have hd0 : ∀ y, 0 ≤ torusL1Dist (m * L) x y := fun y => by rw [torusL1Dist_eq_cast]; exact Nat.cast_nonneg _
  have hle1 : ∀ y, Real.exp (-α * torusL1Dist (m * L) x y) ≤ 1 := fun y =>
    Real.exp_le_one_iff.mpr (by have := mul_nonneg hα0.le (hd0 y); linarith)
  have hsumS := envq_exp_sum (m * L) hα0 x
  refine ⟨?_, ?_, ?_⟩
  · calc ∑ y, |windowCov fam h m R x y| ≤ ∑ y, (if torusSiteDist (m * L) x y ≤ kernelRange R then K else 0) := by
          refine Finset.sum_le_sum fun y _ => ?_
          split_ifs with h1
          · exact hw1 x y
          · by_contra h2
            exact h1 (vacx_windowCov_supp fam h m R fun h3 => h2 (by rw [h3, abs_zero]))
      _ ≤ 9 * (R : ℝ) ^ 2 * K := hcount K hK0.le
      _ = 9 * K * (R : ℝ) ^ 2 := by ring
      _ ≤ E * (R : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · calc ∑ y, |torusC fam h m x y| ≤ ∑ y, K₂ * Real.exp (-α * torusL1Dist (m * L) x y) := by
          refine Finset.sum_le_sum fun y _ => (hdec y).trans (mul_le_mul_of_nonneg_left ?_ hK₂0.le)
          exact mul_le_of_le_one_right (Real.exp_pos _).le (hle1 y)
      _ ≤ K₂ * S := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsumS hK₂0.le
      _ ≤ E * 1 := by rw [mul_one]; linarith
      _ ≤ E * (R : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hR2 (by linarith)
  · -- the difference
    have hpt : ∀ y, |windowCov fam h m R x y - torusC fam h m x y| ≤
        (if torusSiteDist (m * L) x y ≤ kernelRange R then K * Real.exp (-(c * R)) else 0) +
          K₂ * Real.exp (-(α * kernelRange R)) * Real.exp (-α * torusL1Dist (m * L) x y) := fun y => by
      split_ifs with h1
      · exact (hw2 x y).trans (le_add_of_nonneg_right (by positivity))
      · have h2 : windowCov fam h m R x y = 0 := by
          by_contra h3; exact h1 (vacx_windowCov_supp fam h m R h3)
        rw [h2, zero_sub, abs_neg, zero_add, mul_assoc]
        refine (hdec y).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hK₂0.le)
        refine Real.exp_le_exp.mpr ?_
        have h3 : (kernelRange R : ℝ) ≤ torusL1Dist (m * L) x y := by
          rw [torusL1Dist_eq_cast]; exact_mod_cast (not_le.mp h1).le
        have := mul_le_mul_of_nonneg_left h3 hα0.le
        linarith
    have hA1 : A * Real.exp (-(c * R)) ≤ 1 := by
      calc A * Real.exp (-(c * R)) ≤ Real.exp (min c (α / 1000) * R) * Real.exp (-(c * R)) :=
            mul_le_mul_of_nonneg_right hAR (Real.exp_pos _).le
        _ ≤ 1 := by
            rw [← Real.exp_add]
            refine Real.exp_le_one_iff.mpr ?_
            have := mul_le_mul_of_nonneg_right (min_le_left c (α / 1000)) (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
            linarith
    have hA2 : A * Real.exp (-(α * kernelRange R)) ≤ Real.exp α := by
      calc A * Real.exp (-(α * kernelRange R)) ≤ Real.exp (min c (α / 1000) * R) * Real.exp (-(α * kernelRange R)) :=
            mul_le_mul_of_nonneg_right hAR (Real.exp_pos _).le
        _ ≤ Real.exp α := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have h1 := mul_le_mul_of_nonneg_right (min_le_right c (α / 1000)) (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
            have h2 : (R : ℝ) ≤ 1000 * ((kernelRange R : ℝ) + 1) := by
              have h3 : R ≤ 1000 * (kernelRange R + 1) := by unfold kernelRange; omega
              exact_mod_cast h3
            have h3 := mul_le_mul_of_nonneg_left h2 hα0.le
            linarith
    have hsum : ∑ y, |windowCov fam h m R x y - torusC fam h m x y| ≤
        9 * (R : ℝ) ^ 2 * (K * Real.exp (-(c * R))) + K₂ * Real.exp (-(α * kernelRange R)) * S := by
      refine (Finset.sum_le_sum fun y _ => hpt y).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (hcount _ (by positivity)) (mul_le_mul_of_nonneg_left hsumS (by positivity))
    calc A * ∑ y, |windowCov fam h m R x y - torusC fam h m x y|
        ≤ A * (9 * (R : ℝ) ^ 2 * (K * Real.exp (-(c * R))) + K₂ * Real.exp (-(α * kernelRange R)) * S) :=
          mul_le_mul_of_nonneg_left hsum hA.le
      _ = 9 * K * (R : ℝ) ^ 2 * (A * Real.exp (-(c * R))) + K₂ * S * (A * Real.exp (-(α * kernelRange R))) := by ring
      _ ≤ 9 * K * (R : ℝ) ^ 2 * 1 + K₂ * S * Real.exp α :=
          add_le_add (mul_le_mul_of_nonneg_left hA1 (by positivity)) (mul_le_mul_of_nonneg_left hA2 (by positivity))
      _ ≤ 9 * K * (R : ℝ) ^ 2 + K₂ * S * Real.exp α * (R : ℝ) ^ 2 := by
          rw [mul_one]; exact add_le_add_right (le_mul_of_one_le_right hE1 hR2) _
      _ = E * (R : ℝ) ^ 2 := by rw [hE]; ring

/-! ### 2. The constants of the group -/

/-- The matrices of the group are bounded. -/
lemma vacx_rho_bound (M : PCMGroupRep) : ∃ C : ℝ, 1 ≤ C ∧ ∀ g : M.G, ‖(M.ρ g : EMat M.repDim)‖ ≤ C := by
  have hC0 : (0 : ℝ) ≤ 1 + M.repDim * (1 + M.repDim) := by positivity
  refine ⟨1 + M.repDim * (1 + M.repDim), le_add_of_nonneg_right (by positivity), fun g => ?_⟩
  have h0 : ∀ i j, ‖M.ρ g i j‖ ≤ 1 + M.repDim := fun i j => by
    have h1 := frobNormSq_rho_eq_repDim M g
    rw [frobNormSq_eq_sum_normSq] at h1
    have h2 : Complex.normSq (M.ρ g i j) ≤ M.repDim := by
      rw [← h1]
      exact (Finset.single_le_sum (f := fun i => Complex.normSq (M.ρ g i j)) (fun _ _ => Complex.normSq_nonneg _)
        (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun j => ∑ i, Complex.normSq (M.ρ g i j))
        (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j))
    rw [Complex.normSq_eq_norm_sq] at h2
    nlinarith [norm_nonneg (M.ρ g i j), sq_nonneg (‖M.ρ g i j‖ - 1)]
  rw [Matrix.linfty_opNorm_def, ← Real.coe_toNNReal _ hC0, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hC0, NNReal.coe_sum]
  simp only [coe_nnnorm]
  refine (Finset.sum_le_sum fun j _ => h0 i j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- **The conditions of the comparison hold for a large range.** -/
theorem vacx_cmpV_ok {fr : VacFrame M} (hσ : 0 < σ) {τ : ℝ} (H : TorCtx M fr.T fr.L fr.fam fr.spec τ) {β : ℝ}
    (hβ : 1 ≤ β) : ∃ E c ρ R₀ : ℝ, 1 ≤ E ∧ 0 < c ∧ 0 < ρ ∧ ∀ (Cadm P H' : ℝ) (h : ℕ) (b : ℝ) (lists lists' : CanonLists M σ)
      (al ka : ℝ), lists.CapLe β → 1 ≤ b → R₀ ≤ (fr.data Cadm P H' h b lists lists' al ka).R → ∀ (m : ℕ) [NeZero m],
        (fr.data Cadm P H' h b lists lists' al ka).CmpV m
          (Real.exp (c * (fr.data Cadm P H' h b lists lists' al ka).R))
          (E * ((fr.data Cadm P H' h b lists lists' al ka).R : ℝ) ^ 2)
          (ρ / (E * ((fr.data Cadm P H' h b lists lists' al ka).R : ℝ) ^ 2)) := by
  have hT := H.frame
  have hL6 := H.six
  have hL0 : (0 : ℝ) < fr.L := Nat.cast_pos.mpr (NeZero.pos fr.L)
  have hmop := fr.fam.hm_op
  obtain ⟨Ec, cc, rc, hEc, hcc, hcov⟩ := vacx_cov_row hL6 fr.fam H.hhist H.τ_pos H.tor
  obtain ⟨Cr, hCr, hrho⟩ := vacx_rho_bound M
  obtain ⟨Cf, hCf, hfrob⟩ := vacx_frob_bound M.repDim
  obtain ⟨re, Ce, hre, hCe, hexp⟩ := vacx_exists_lip (f := fun u : Fin M.dim → ℝ => expMat fr.T u - 1)
    (((expMat_contDiff8 (T := fr.T)).of_le (by norm_num)).contDiffAt.sub contDiffAt_const)
  obtain ⟨rp, Cp, hrp, hCp, hproj⟩ := vacx_proj_lip hT fr.spec
  obtain ⟨rh, Ch, hrh, hCh, hhaar⟩ := vacx_exists_lip (f := logHaar M fr.T)
    ((contDiffAt_logHaar M fr.T).of_le (by exact_mod_cast le_top))
  obtain ⟨Cq, hCq, hquad⟩ := exists_quadC_sum M hσ
  have hop := (opC_pos fr.fam).le
  set Cn : ℝ := ∑ i, ‖(fr.T i : EMat M.repDim)‖ with hCn
  have hCn0 : 0 ≤ Cn := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set C1 : ℝ := ‖(1 : EMat M.repDim)‖ with hC1
  have hC10 : 0 ≤ C1 := norm_nonneg _
  have hdim : (0 : ℝ) ≤ M.dim := Nat.cast_nonneg _
  have hqβ : 0 ≤ Cq * β := by positivity
  set E : ℝ := 2 + (opC fr.fam + 1) + Cr + C1 + Cf + Cn + M.dim + Ce + Cp + Ch + β + Cq * β + Ec with hE
  set ρ : ℝ := min (min re rp) (min rh (min (fr.spec.δ / 2) 1)) with hρ
  have hδ := fr.spec.hδ_pos
  have hρ0 : 0 < ρ := lt_min (lt_min hre hrp) (lt_min hrh (lt_min (by positivity) one_pos))
  set c : ℝ := min cc (min (σ / 2) (fr.fam.m_op / (2000 * fr.L))) with hc
  have hc0 : 0 < c := lt_min hcc (lt_min (by positivity) (by positivity))
  refine ⟨E, c, ρ, max rc 2000, by linarith, hc0, hρ0, fun Cadm P H' h b lists lists' al ka hcap hb hR m _ => ?_⟩
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka with h𝒟
  have hR1 : rc ≤ 𝒟.R := (le_max_left _ _).trans hR
  have hR2 : (2000 : ℝ) ≤ 𝒟.R := (le_max_right _ _).trans hR
  have hR2' : 2000 ≤ 𝒟.R := by exact_mod_cast hR2
  have hRsq : (1 : ℝ) ≤ (𝒟.R : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  have hE1 : 1 ≤ E := by linarith
  have hEa : E ≤ E * (𝒟.R : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith) hRsq
  have hcR : ∀ c' : ℝ, c ≤ c' → c * (𝒟.R : ℝ) ≤ c' * 𝒟.R := fun c' h1 => mul_le_mul_of_nonneg_right h1 (by linarith)
  set a : ℝ := E * (𝒟.R : ℝ) ^ 2 with ha
  have ha1 : 1 ≤ a := hE1.trans hEa
  have ha0 : 0 < a := by linarith
  have hr0 : 0 < ρ / a := div_pos hρ0 ha0
  have hrρ : ρ / a ≤ ρ := div_le_self hρ0.le ha1
  have hr1 : ρ / a ≤ re := hrρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : ρ / a ≤ rp := hrρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr3 : ρ / a ≤ rh := hrρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρδ : ρ ≤ fr.spec.δ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbase : 𝒟.Cmp m (Real.exp (c * 𝒟.R)) a (ρ / a) :=
    { A_pos := Real.exp_pos _
      two_le := by linarith
      six_le := hL6
      op_le := by change opC fr.fam + 1 ≤ a; linarith
      tail := by
        unfold cutTail
        rw [← Real.exp_add]
        refine Real.exp_le_one_iff.mpr ?_
        have h1 := hcR _ ((min_le_right _ _).trans (min_le_right _ _) : c ≤ fr.fam.m_op / (2000 * fr.L))
        have h2 : (𝒟.R : ℝ) ≤ 2000 * (kernelRange 𝒟.R : ℝ) := by
          have h3 : 𝒟.R ≤ 2000 * kernelRange 𝒟.R := by unfold kernelRange; omega
          exact_mod_cast h3
        have h4 : fr.fam.m_op / (2000 * fr.L) * (𝒟.R : ℝ) ≤ fr.fam.m_op * ((kernelRange 𝒟.R : ℝ) / fr.L) := by
          calc fr.fam.m_op / (2000 * fr.L) * (𝒟.R : ℝ) ≤ fr.fam.m_op / (2000 * fr.L) * (2000 * (kernelRange 𝒟.R : ℝ)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = _ := by field_simp
        change c * (𝒟.R : ℝ) + -(fr.fam.m_op * ((kernelRange 𝒟.R : ℝ) / fr.L)) ≤ 0
        linarith
      cov := fun x => by
        have h1 := hcov h m 𝒟.R hR1 (by omega) (Real.exp (c * 𝒟.R)) (Real.exp_pos _)
          (Real.exp_le_exp.mpr (hcR _ (min_le_left _ _))) x
        have e1 : 𝒟.model.cov m x = windowCov fr.fam h m 𝒟.R x := by
          funext y
          change (if hm : m = 0 then 0 else _) = _
          rw [dite_eq_right (NeZero.ne m)]; rfl
        have e2 : 𝒟.full.cov m x = torusC fr.fam h m x := by
          funext y
          change (if hm : m = 0 then 0 else _) = _
          rw [dite_eq_right (NeZero.ne m)]; rfl
        rw [e1, e2]
        have h2 : Ec * (𝒟.R : ℝ) ^ 2 ≤ a := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        exact ⟨h1.left.trans h2, h1.right.trans h2, h1.dist.trans h2⟩
      rho := fun g => (hrho g).trans (by linarith)
      one := by change C1 ≤ a; linarith
      frob := fun X Y => (hfrob X Y).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      frame := fun i => by
        have h1 := Finset.single_le_sum (f := fun i => ‖(fr.T i : EMat M.repDim)‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ i)
        change ‖(fr.T i : EMat M.repDim)‖ ≤ a
        linarith
      dim := by linarith
      exp_lip := fun u v hu hv => (hexp u v (hu.trans hr1) (hv.trans hr1)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      proj_lip := fun X Y hX hY => (hproj X Y (hX.trans hr2) (hY.trans hr2)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) }
  refine ⟨hbase, hσ, hT, hr0, ?_, fun u v hu hv => ?_, ?_, ?_, ?_, hb⟩
  · change a * (ρ / a * (ρ / a)) < fr.spec.δ ^ 2
    have h1 : a * (ρ / a * (ρ / a)) = ρ * (ρ / a) := by field_simp
    rw [h1]
    calc ρ * (ρ / a) ≤ fr.spec.δ / 2 * (fr.spec.δ / 2) :=
          mul_le_mul hρδ (hrρ.trans hρδ) hr0.le (by positivity)
      _ < fr.spec.δ ^ 2 := by nlinarith
  · exact (hhaar u v (hu.trans hr3) (hv.trans hr3)).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · exact CanonLists.CapLe.mono hcap (by linarith)
  · intro q hq mask r hr
    refine (hquad q mask r hr).2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have h1 : weightedL1Norm q ≤ β := by
      rcases hq with rfl | rfl
      · exact hcap.2.1
      · exact hcap.2.2.2.2.2.2
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ Cq)
    linarith
  · rw [← Real.exp_add]
    refine Real.exp_le_one_iff.mpr ?_
    have h1 := hcR _ ((min_le_right _ _).trans (min_le_left _ _) : c ≤ σ / 2)
    linarith

/-! ### 3. Windows -/

/-- Powers against exponentials. -/
lemma vacx_pow_exp (C : ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c) : ∃ r₀ : ℝ, ∀ x : ℝ, r₀ ≤ x → C * x ^ k ≤ Real.exp (c * x) := by
  have h1 := (isLittleO_pow_exp_pos_mul_atTop k hc).bound (show (0 : ℝ) < (|C| + 1)⁻¹ by positivity)
  obtain ⟨r₀, h2⟩ := eventually_atTop.mp h1
  refine ⟨r₀, fun x hx => ?_⟩
  have h3 := h2 x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h3
  calc C * x ^ k ≤ |C * x ^ k| := le_abs_self _
    _ = |x ^ k| * |C| := by rw [abs_mul, mul_comm]
    _ ≤ |x ^ k| * (|C| + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ ≤ _ := h3

/-- The range is at least the square of the logarithm. -/
lemma vacx_log_sq_le {𝒟 : VacData M σ} (hN : 𝒟.Nums) : Real.log 𝒟.H' ^ 2 ≤ 𝒟.R := by
  have h1 : Real.log 𝒟.H' ^ 2 ≤ 𝒟.R' := Nat.le_ceil _
  exact h1.trans (by exact_mod_cast hN.R'_le)

/-- Powers of `H'` are small against `exp(c R)`. -/
lemma vacx_H_exp (n : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ H : ℝ in atTop, ∀ R : ℝ, Real.log H ^ 2 ≤ R →
    H ^ n ≤ Real.exp (c * R) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (|n| / c)), eventually_gt_atTop 0] with H hH hH0 R hR
  have h1 : 1 ≤ Real.log H := (le_max_left _ _).trans hH
  have h2 : |n| ≤ Real.log H * c := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hH)
  rw [Real.rpow_def_of_pos hH0]
  refine Real.exp_le_exp.mpr ?_
  calc Real.log H * n ≤ Real.log H * |n| := mul_le_mul_of_nonneg_left (le_abs_self n) (by linarith)
    _ ≤ Real.log H * (Real.log H * c) := mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = c * Real.log H ^ 2 := by ring
    _ ≤ c * R := mul_le_mul_of_nonneg_left hR hc.le

/-- **The conditions of a window** hold for all sizes between `g` and `H'^(-1/40)`. -/
theorem vacx_win_ok {hM : IsSimpleNonAbelianModel M} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hT : IsLieFrame M T) {K : O4Consts} {d0 : ℝ} {fr : VacFrame M} (hfr : fr.Ok hM T K d0 9600) {τ : ℝ}
    (H : TorCtx M fr.T fr.L fr.fam fr.spec τ) {β : ℝ} (hβ : 1 ≤ β)
    {r₁ c C : ℝ} (hr₁ : 0 < r₁) (hc : 0 < c) (Cadm : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    ∀ᶠ H' : ℝ in atTop, ∀ (h : ℕ) (b : ℝ) (lists lists' : CanonLists M σ) (al ka : ℝ),
      (fr.data Cadm P H' h b lists lists' al ka).Depth β → ∀ s : ℝ, (fr.data Cadm P H' h b lists lists' al ka).g ≤ s →
        s ≤ H' ^ (-(1 / 40 : ℝ)) → (fr.data Cadm P H' h b lists lists' al ka).WinOK β r₁ c C s := by
  have hmop := fr.fam.hm_op
  have hhp := holePrecLowerConst_pos H.six
  have hL0 : 0 < fr.L := NeZero.pos fr.L
  -- the precision
  obtain ⟨r₂, hr₂⟩ := vacx_pow_exp (famKExpConst fr.fam * (holePrecLowerConst fr.L / 2)⁻¹) 0
    (show 0 < fr.fam.m_op * 4 by positivity)
  filter_upwards [vacx_frame_ok (σ := σ) hT hfr hβ Cadm hP, eventually_le_levelRad (2000000 * fr.L + 2000 * |r₂| + 2000),
    eventually_polylog_le 8 4 0 (show (0 : ℝ) < 1 / 2 by norm_num),
    vacx_H_exp 2 (show (0 : ℝ) < c / 2000 by positivity), eventually_ge_atTop 16,
    eventually_polylog_mul_le (16 * |C| * r₁⁻¹) 4 0 (show (-(1 / 40 : ℝ)) < 0 by norm_num)]
    with H' hF hR hpoly hexp hH4 hsmall h b lists lists' al ka hD s hgs hs
  have hF := hF h b lists lists' al ka hD
  have hN := hF.nums
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka with h𝒟
  have eH : 𝒟.H' = H' := rfl
  have hH0 : 0 < H' := by linarith
  have hb1 := hN.b_one
  have hb0 : 0 < 𝒟.b := by linarith
  have hg0 : 0 < 𝒟.g := Real.sqrt_pos.mpr (inv_pos.mpr hb0)
  have hg2 : 𝒟.g ^ 2 = 𝒟.b⁻¹ := Real.sq_sqrt (inv_pos.mpr hb0).le
  have hs0 : 0 < s := hg0.trans_le hgs
  have hgs2 : 𝒟.b⁻¹ ≤ s ^ 2 := by rw [← hg2]; exact pow_le_pow_left₀ hg0.le hgs 2
  have hR'R : (𝒟.R' : ℝ) ≤ 𝒟.R := by exact_mod_cast hN.R'_le
  have hRR' : (𝒟.R : ℝ) ≤ 2 * 𝒟.R' := by exact_mod_cast hN.R_le
  have hR'def : (𝒟.R' : ℝ) = levelRad H' := rfl
  have hR0 : (0 : ℝ) ≤ 𝒟.R' := Nat.cast_nonneg _
  have hRbig : (2000000 * fr.L + 2000 * |r₂| + 2000 : ℝ) ≤ 𝒟.R := by rw [← hR'def] at hR; exact hR.trans hR'R
  have hL0' : (0 : ℝ) < fr.L := by exact_mod_cast hL0
  have hR2000 : (2000 : ℝ) ≤ 𝒟.R := by have := abs_nonneg r₂; linarith
  have hR2000' : 2000 ≤ 𝒟.R := by exact_mod_cast hR2000
  have hkR : (𝒟.R : ℝ) ≤ 2000 * (kernelRange 𝒟.R : ℝ) := by
    have h3 : 𝒟.R ≤ 2000 * kernelRange 𝒟.R := by unfold kernelRange; omega
    exact_mod_cast h3
  simp only [Real.rpow_zero, one_pow, mul_one] at hpoly hsmall
  rw [← hR'def] at hpoly hsmall
  refine ⟨H.six, H.hhist, ?_, hF.weights, hF.cap, ?_, hb0, hs0, ?_, ?_, ?_, ?_⟩
  · -- the precision
    change famKExpConst fr.fam * Real.exp (-(fr.fam.m_op * (4 * (kernelRange 𝒟.R : ℝ)))) ≤ holePrecLowerConst fr.L / 2
    have h1 := hr₂ (kernelRange 𝒟.R : ℝ) (by have := le_abs_self r₂; linarith)
    rw [pow_zero, mul_one, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h1
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc famKExpConst fr.fam ≤ _ := h1
      _ = _ := by rw [mul_comm]; congr 2; ring
  · -- the range
    have h2 : (1000 * fr.L : ℝ) ≤ kernelRange 𝒟.R := by have := abs_nonneg r₂; linarith
    exact_mod_cast h2
  · calc (1 : ℝ) = 𝒟.b * 𝒟.b⁻¹ := (mul_inv_cancel₀ hb0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hgs2 hb0.le
  · -- `R² ≤ b g`
    have h1 : ((𝒟.R : ℝ) ^ 2) ^ 2 ≤ 𝒟.b := by
      have h2 : ((𝒟.R : ℝ) ^ 2) ^ 2 ≤ 16 * (𝒟.R' : ℝ) ^ 4 := by
        calc ((𝒟.R : ℝ) ^ 2) ^ 2 ≤ ((2 * (𝒟.R' : ℝ)) ^ 2) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) hRR' 2) 2
          _ = _ := by ring
      have h3 : H' ^ (1 / 2 : ℝ) ≤ H' / 4 := by
        have h4 : (4 : ℝ) ≤ H' ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by linarith)
        have h5 : H' ^ (1 / 2 : ℝ) * H' ^ (1 / 2 : ℝ) = H' := by rw [← Real.rpow_add hH0]; norm_num
        nlinarith
      have h4 := hN.b_ge
      rw [eH] at h4
      linarith
    have h2 : (𝒟.R : ℝ) ^ 2 ≤ Real.sqrt 𝒟.b := Real.le_sqrt_of_sq_le h1
    have h3 : Real.sqrt 𝒟.b = 𝒟.b * 𝒟.g := by
      unfold VacData.g
      rw [Real.sqrt_inv]
      have h4 := Real.sqrt_pos.mpr hb0
      field_simp
      rw [Real.sq_sqrt hb0.le]
    rw [h3] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hgs hb0.le)
  · -- the tail
    refine le_trans ?_ hgs2
    have h1 := hexp 𝒟.R (vacx_log_sq_le hN)
    rw [Real.exp_neg]
    refine inv_anti₀ hb0 ?_
    have h2 : 𝒟.b ≤ H' ^ (2 : ℝ) := by
      have h3 := hN.b_le
      rw [eH] at h3
      rw [Real.rpow_two]; nlinarith
    refine h2.trans (h1.trans (Real.exp_le_exp.mpr ?_))
    calc c / 2000 * (𝒟.R : ℝ) ≤ c / 2000 * (2000 * (kernelRange 𝒟.R : ℝ)) := mul_le_mul_of_nonneg_left hkR (by positivity)
      _ = _ := by ring
  · -- the size
    calc C * (𝒟.R : ℝ) ^ 4 * s ≤ |C| * (𝒟.R : ℝ) ^ 4 * s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) hs0.le
      _ ≤ |C| * (2 * (𝒟.R' : ℝ)) ^ 4 * H' ^ (-(1 / 40 : ℝ)) := by gcongr
      _ = r₁ * (16 * |C| * r₁⁻¹ * (𝒟.R' : ℝ) ^ 4 * H' ^ (-(1 / 40 : ℝ))) := by field_simp; ring
      _ ≤ r₁ * 1 := mul_le_mul_of_nonneg_left hsmall hr₁.le
      _ = r₁ := mul_one _

end PCMMassGap
