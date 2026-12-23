-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvGaussAff30B
import Mathlib

/-!
# Section 3, the gas of one step: size and derivatives of the gradient at angle zero

`v1.tex` lines 1050-1060. The gradient at a site is a sum over the rows near this site. A selected row sees only
output bonds that are not seeds, so for every pattern it is a short range combination of spins with small chords.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-- A component of a vector function with geometric derivative bounds. -/
lemma envq_jet_apply {r d : ℕ} {F : (Fin r → ℝ) → Fin d → ℝ} {C κ : ℝ} (hF : ContDiffAt ℝ 8 F 0)
    (hb : r ≤ 8 → ∀ j ≤ 8, ‖iteratedFDeriv ℝ j F 0‖ ≤ κ ^ j * C) (a : Fin d) :
    envqJet (fun θ => F θ a) C κ := by
  let g : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj a
  refine ⟨g.contDiff.contDiffAt.comp _ hF, fun hr j hj => ?_⟩
  have h1 := g.iteratedFDeriv_comp_left hF (i := j) (envq_order hj)
  change ‖iteratedFDeriv ℝ j (g ∘ F) 0‖ ≤ _
  rw [h1]
  refine ContinuousMultilinearMap.opNorm_le_bound ((norm_nonneg _).trans ((hb hr j hj).trans_eq (mul_comm _ _)))
    fun v => ?_
  calc ‖(iteratedFDeriv ℝ j F 0 v) a‖ ≤ ‖iteratedFDeriv ℝ j F 0 v‖ := norm_le_pi_norm _ a
    _ ≤ ‖iteratedFDeriv ℝ j F 0‖ * ∏ i, ‖v i‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ C * κ ^ j * ∏ i, ‖v i‖ := mul_le_mul_of_nonneg_right ((hb hr j hj).trans_eq (mul_comm _ _))
        (Finset.prod_nonneg fun i _ => norm_nonneg _)

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- The absolute sum of a row. -/
lemma envq_row_abs (hL : 6 ≤ 𝒟.L) (i : Row m 𝒟.L) : ∑ y, |𝒟.rowMat m i y| ≤ opC 𝒟.fam := by
  have hw0 := StepModel.rowWeight_pos.le
  have hw1 := StepModel.rowWeight_le_one
  rcases i with f | o
  · calc ∑ y, |𝒟.rowMat m (.inl f) y| ≤ ∑ y, ∑ y' : TorusSite (m * 𝒟.L),
          (if fineTurn m 𝒟.L f.1 y' = y then |𝒟.model.kerX m f.2 y'| else 0) := by
          refine Finset.sum_le_sum fun y _ => ?_
          change |StepModel.rowWeight * ∑ y' : TorusSite (m * 𝒟.L),
            if fineTurn m 𝒟.L f.1 y' = y then 𝒟.model.kerX m f.2 y' else 0| ≤ _
          rw [abs_mul, abs_of_nonneg hw0]
          refine (mul_le_of_le_one_left (abs_nonneg _) hw1).trans ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun y' _ => ?_))
          split_ifs <;> simp
      _ = ∑ y', |𝒟.model.kerX m f.2 y'| := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y' _ => by simp
      _ ≤ _ := 𝒟.model.kerX_row m f.2
  · refine le_trans ?_ (one_le_opC 𝒟.fam)
    calc ∑ y, |𝒟.rowMat m (.inr o) y| ≤ ∑ y, ∑ p : Fin 𝒟.L × Fin 𝒟.L, smoothL5BumpWeight 𝒟.L p *
          (if blockPt m 𝒟.L (coarseTurn m o.1 o.2) p = y then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun y _ => ?_
          change |-(StepModel.rowWeight * torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) y)| ≤ _
          have h0 : 0 ≤ torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) y := by
            rw [torusQ_eq_sum hL]
            refine Finset.sum_nonneg fun p _ => mul_nonneg (smoothL5BumpWeight_nonneg 𝒟.L hL p) ?_
            split_ifs <;> norm_num
          rw [abs_neg, abs_mul, abs_of_nonneg hw0, abs_of_nonneg h0, ← torusQ_eq_sum hL]
          exact mul_le_of_le_one_left h0 hw1
      _ = ∑ p, smoothL5BumpWeight 𝒟.L p := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => by simp
      _ ≤ 1 := (smoothL5BumpWeight_sum 𝒟.L hL).le

end GasData

/-- **Size of the gradient for every pattern.** -/
theorem envq_grad_size (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) (d0 σ : ℝ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L))
      (z : TorusSite (m * 𝒟.L)) (X : Finset (TorusSite m)),
      (∀ Y, torusSiteDist m (blockOfFine m 𝒟.L z) Y ≤ 𝒟.R' / 8 → Y ∈ X) →
      ∀ V : TorusConfig M m, (∀ e : TorusBond m, bondEnd1 e ∈ X → bondEnd2 e ∈ X →
        (.inr (.inr e) : Seed m 𝒟.L) ∉ Pt → torusBondChord M m V e ≤ 4 * 𝒟.t') →
      ∀ u a, |𝒟.envqGrad m Pt V u z a| ≤ 𝒟.R ^ 6 * 𝒟.t := by
  obtain ⟨C₁, hC₁, halong⟩ := ShortRow.exists_along hT
  refine (gas_nums M hM T ch K d0 σ 0 fun L fam => 100000 * (L : ℝ) +
    (opC fam + opC fam * opC fam) * (100 + 2 * Real.sqrt M.repDim)).mono ?_
  intro 𝒟 hn m _ Pt z X hX V hV u a
  have hL := hn.six_le
  have ht := hn.t_pos
  have ht' := hn.t'_pos
  have hop := one_le_opC 𝒟.fam
  have hCop := 𝒟.one_le_Cop
  have hsq := Real.sqrt_nonneg (M.repDim : ℝ)
  have hA : 100000 * (𝒟.L : ℝ) + 𝒟.Cop * (100 + 2 * Real.sqrt M.repDim) ≤ 𝒟.R :=
    (le_max_right _ _).trans hn.A_le_R
  have hA' : 100000 * (𝒟.L : ℝ) + 𝒟.Cop * (100 + 2 * Real.sqrt M.repDim) ≤ 𝒟.R' :=
    (le_max_right _ _).trans hn.A_le_R'
  have hL6 : (6 : ℝ) ≤ 𝒟.L := by exact_mod_cast hL
  have hCp : 0 ≤ 𝒟.Cop * (100 + 2 * Real.sqrt M.repDim) := by positivity
  have hR1 : (600000 : ℝ) ≤ 𝒟.R := by linarith
  have hR0 : (0 : ℝ) < 𝒟.R := by linarith
  have hopC : opC 𝒟.fam ≤ 𝒟.Cop := le_add_of_nonneg_right (by positivity)
  have hCopR : 𝒟.Cop * (100 + 2 * Real.sqrt M.repDim) ≤ 𝒟.R := by linarith
  have h100 : 100 * 𝒟.Cop ≤ 𝒟.R := by nlinarith
  have hr' : 𝒟.R' / 8 ≥ 3 * kernelRange 𝒟.R + 4 := by
    have h1 : (600000 : ℝ) ≤ 𝒟.R' := by linarith
    have h2 : 600000 ≤ 𝒟.R' := by exact_mod_cast h1
    have h3 := hn.R_le
    unfold kernelRange
    omega
  have hk : kernelRange 𝒟.R / 𝒟.L ≤ kernelRange 𝒟.R := Nat.div_le_self _ _
  have hrup : (kernelRange 𝒟.R : ℝ) ≤ 𝒟.R / 1000 := by
    have : 𝒟.R / 1000 * 1000 ≤ 𝒟.R := Nat.div_mul_le_self _ _
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast this
  -- one row
  have hrow : ∀ i : GasData.Row m 𝒟.L, 𝒟.rowMat m i z ≠ 0 →
      |if 𝒟.selRow m Pt i then 𝒟.affRow m V i a + 𝒟.linRow m (𝒟.holeAngle m Pt V u) i a else 0| ≤
        2 * (𝒟.R ^ 2 * 𝒟.t) := by
    intro i hi
    split_ifs with hs
    swap
    · rw [abs_zero]; positivity
    have hnear := 𝒟.envq_row_near m hL hi
    have hshort := 𝒟.affRow_short m i
    rw [hn.T_eq] at hshort
    have h1 := (halong hshort (4 * 𝒟.t') 0 (by positivity) le_rfl 0 (fun k => k.elim0) V (fun Y d hY => by
      have hYz : torusSiteDist m (blockOfFine m 𝒟.L z) Y ≤ 3 * kernelRange 𝒟.R + 3 := by
        have h2 := torusSiteDist_triangle m (blockOfFine m 𝒟.L z) (GasData.refRow i) Y
        rw [torusSiteDist_symm m (GasData.refRow i) Y] at h2
        omega
      refine hV (Y, d) (hX Y (by omega)) (hX _ ?_) (𝒟.envq_sel_bond m hs (by linarith) d hY)
      have h3 := torusSiteDist_triangle m (blockOfFine m 𝒟.L z) Y (bondEnd2 (Y, d))
      have h4 : torusSiteDist m Y (bondEnd2 (Y, d)) ≤ 1 := by rw [bondEnd2_eq]; exact spin_dist_step m Y d
      omega) (fun k => k.elim0)).2.1
    have haff : |𝒟.affRow m V i a| ≤ 𝒟.R ^ 2 * 𝒟.t := by
      refine (norm_le_pi_norm (𝒟.affRow m V i) a).trans (h1.trans ?_)
      have h2 : cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L ≤ 𝒟.t' :=
        (le_mul_of_one_le_left (cutTail_pos _ _ _).le hn.one_le_A).trans hn.tail
      have h3 : ((2 * (kernelRange 𝒟.R / 𝒟.L) + 3 : ℕ) : ℝ) ≤ 𝒟.R := by
        have : 2 * (kernelRange 𝒟.R / 𝒟.L) + 3 ≤ 𝒟.R := by
          have h5 : 600000 ≤ 𝒟.R := by exact_mod_cast hR1
          unfold kernelRange at hk ⊢; omega
        exact_mod_cast this
      have h4 := hn.t'_le
      calc 𝒟.Cop * (((2 * (kernelRange 𝒟.R / 𝒟.L) + 3 : ℕ) : ℝ) * (4 * 𝒟.t')) +
            𝒟.Cop * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L * Real.sqrt M.repDim
          ≤ 𝒟.Cop * (𝒟.R * (4 * (2 * 𝒟.t))) + 𝒟.Cop * (2 * 𝒟.t) * Real.sqrt M.repDim := by
            have h6 := h2.trans h4
            gcongr
        _ ≤ 𝒟.Cop * (𝒟.R * (4 * (2 * 𝒟.t))) + 𝒟.R * (𝒟.Cop * (2 * 𝒟.t) * Real.sqrt M.repDim) :=
            add_le_add le_rfl (le_mul_of_one_le_left (by positivity) (by linarith))
        _ = (𝒟.Cop * (8 + 2 * Real.sqrt M.repDim)) * (𝒟.R * 𝒟.t) := by ring
        _ ≤ 𝒟.R * (𝒟.R * 𝒟.t) := by
            refine mul_le_mul_of_nonneg_right (le_trans ?_ hCopR) (by positivity)
            exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = _ := by ring
    have hlin : |𝒟.linRow m (𝒟.holeAngle m Pt V u) i a| ≤ 𝒟.R ^ 2 * 𝒟.t := by
      rw [𝒟.envq_linRow_eq m]
      calc |∑ y, 𝒟.rowMat m i y * 𝒟.holeAngle m Pt V u y a| ≤ ∑ y, |𝒟.rowMat m i y| * (𝒟.R * 𝒟.t) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (𝒟.envq_holeAngle_le m hR0 ht Pt V u y a) (abs_nonneg _)
        _ ≤ opC 𝒟.fam * (𝒟.R * 𝒟.t) := by
            rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (𝒟.envq_row_abs m hL i) (by positivity)
        _ ≤ 𝒟.R * (𝒟.R * 𝒟.t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    linarith [abs_add_le (𝒟.affRow m V i a) (𝒟.linRow m (𝒟.holeAngle m Pt V u) i a)]
  have hsum : ∑ i, |𝒟.rowMat m i z| ≤ 𝒟.R ^ 3 := by
    refine (𝒟.rowMat_sum m hL z).trans ?_
    have h1 : 2 * (kernelRange 𝒟.R : ℝ) + 1 ≤ 𝒟.R / 100 := by linarith
    have h2 : (2 * (kernelRange 𝒟.R : ℝ) + 1) ^ 2 ≤ (𝒟.R / 100) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    calc 32 * (2 * (kernelRange 𝒟.R : ℝ) + 1) ^ 2 * opC 𝒟.fam + 8
        ≤ 32 * (𝒟.R / 100) ^ 2 * (𝒟.R / 100) + 8 := by
          have : opC 𝒟.fam ≤ 𝒟.R / 100 := by linarith
          gcongr
      _ ≤ _ := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 600000) hR1 3]
  unfold GasData.envqGrad GasData.gradRow
  calc _ ≤ ∑ i, |𝒟.rowMat m i z| * (2 * (𝒟.R ^ 2 * 𝒟.t)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        by_cases hi : 𝒟.rowMat m i z = 0
        · rw [hi, abs_zero, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hrow i hi) (abs_nonneg _)
    _ ≤ 𝒟.R ^ 3 * (2 * (𝒟.R ^ 2 * 𝒟.t)) := by
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = 2 * (𝒟.R ^ 5 * 𝒟.t) := by ring
    _ ≤ 𝒟.R * (𝒟.R ^ 5 * 𝒟.t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- **Derivatives of the gradient without seeds.** -/
theorem envq_grad_along (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (z : TorusSite (m * 𝒟.L)) (X : Finset (TorusSite m)),
      (∀ Y, torusSiteDist m (blockOfFine m 𝒟.L z) Y ≤ 𝒟.R' / 4 → Y ∈ X) →
      ∀ B : ℝ, 1 ≤ B → ∀ (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ),
        (∀ k, ∀ Y ∈ X, ∑ a, v k Y a ^ 2 ≤ (𝒟.t' * B) ^ 2) →
        ∀ V : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.t') X V → ∀ u a,
          envqJet (fun θ : Fin r → ℝ => 𝒟.envqGrad m ∅ (moveCfg M 𝒟.T v θ V) u z a)
            (𝒟.R ^ 6 * 𝒟.t) (𝒟.R * B) := by
  refine ((gas_nums M hM T ch K d0 σ 0 fun L fam => 100000 * (L : ℝ) + 100 * opC fam).and
    (aff_along M hM T hT ch K hd0 hd0_lt hσ)).mono ?_
  rintro 𝒟 ⟨hn, haff⟩ m _ hm z X hX B hB r v hv V hV u a
  have hL := hn.six_le
  have ht := hn.t_pos
  have ht' := hn.t'_pos
  have hop := one_le_opC 𝒟.fam
  have hA : 100000 * (𝒟.L : ℝ) + 100 * opC 𝒟.fam ≤ 𝒟.R := (le_max_right _ _).trans hn.A_le_R
  have hA' : 100000 * (𝒟.L : ℝ) + 100 * opC 𝒟.fam ≤ 𝒟.R' := (le_max_right _ _).trans hn.A_le_R'
  have hL6 : (6 : ℝ) ≤ 𝒟.L := by exact_mod_cast hL
  have hR1 : (600000 : ℝ) ≤ 𝒟.R := by linarith
  have hrup : (kernelRange 𝒟.R : ℝ) ≤ 𝒟.R / 1000 := by
    have : 𝒟.R / 1000 * 1000 ≤ 𝒟.R := Nat.div_mul_le_self _ _
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast this
  have hr' : kernelRange 𝒟.R + 𝒟.R' / 8 ≤ 𝒟.R' / 4 := by
    have h1 : (600000 : ℝ) ≤ 𝒟.R' := by linarith
    have h2 : 600000 ≤ 𝒟.R' := by exact_mod_cast h1
    have h3 := hn.R_le
    unfold kernelRange
    omega
  have hform : (fun θ : Fin r → ℝ => 𝒟.envqGrad m ∅ (moveCfg M 𝒟.T v θ V) u z a) =
      fun θ => ∑ i, 𝒟.rowMat m i z * 𝒟.affRow m (moveCfg M 𝒟.T v θ V) i a := by
    funext θ
    unfold GasData.envqGrad GasData.gradRow
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : 𝒟.selRow m ∅ i := fun s hs => absurd hs (Finset.notMem_empty s)
    beta_reduce
    rw [ite_eq_left hs, 𝒟.holeAngle_empty m, 𝒟.linRow_zero m, add_zero]
  have hterm : ∀ i ∈ (Finset.univ : Finset (GasData.Row m 𝒟.L)),
      envqJet (fun θ : Fin r → ℝ => 𝒟.rowMat m i z * 𝒟.affRow m (moveCfg M 𝒟.T v θ V) i a)
        (|𝒟.rowMat m i z| * (𝒟.R ^ 2 * 𝒟.t')) (𝒟.R * B) := by
    intro i _
    by_cases hi : 𝒟.rowMat m i z = 0
    · refine ⟨by simp only [hi, zero_mul]; exact contDiffAt_const, fun _ j hj => ?_⟩
      simp only [hi, zero_mul, abs_zero]
      have h1 : iteratedFDeriv ℝ j (fun _ : Fin r → ℝ => (0 : ℝ)) 0 = 0 := by
        rcases j with _ | j
        · ext v; simp
        · rw [iteratedFDeriv_succ_const]; rfl
      rw [h1, norm_zero]
    refine envq_jet_const_mul ?_ _
    have hnear := 𝒟.envq_row_near m hL hi
    obtain ⟨h1, h2⟩ := haff m hm i X (fun x hx Y hY => hX Y (by
      rw [𝒟.block_rowCell m hx] at hY
      have h3 := torusSiteDist_triangle m (blockOfFine m 𝒟.L z) (GasData.refRow i) Y
      omega)) B hB r v hv V hV
    exact envq_jet_apply h1 h2 a
  have hjet := envq_jet_sum Finset.univ hterm
  rw [hform]
  refine envq_jet_mono hjet (Finset.sum_nonneg fun i _ => by positivity) ?_ (by positivity) le_rfl
  have hsum : ∑ i, |𝒟.rowMat m i z| ≤ 𝒟.R ^ 3 := by
    refine (𝒟.rowMat_sum m hL z).trans ?_
    have h1 : 2 * (kernelRange 𝒟.R : ℝ) + 1 ≤ 𝒟.R / 100 := by linarith
    have h2 : (2 * (kernelRange 𝒟.R : ℝ) + 1) ^ 2 ≤ (𝒟.R / 100) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    calc 32 * (2 * (kernelRange 𝒟.R : ℝ) + 1) ^ 2 * opC 𝒟.fam + 8
        ≤ 32 * (𝒟.R / 100) ^ 2 * (𝒟.R / 100) + 8 := by
          have : opC 𝒟.fam ≤ 𝒟.R / 100 := by linarith
          gcongr
      _ ≤ _ := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 600000) hR1 3]
  rw [← Finset.sum_mul]
  have h4 := hn.t'_le
  calc _ ≤ 𝒟.R ^ 3 * (𝒟.R ^ 2 * (2 * 𝒟.t)) := by gcongr
    _ = 2 * (𝒟.R ^ 5 * 𝒟.t) := by ring
    _ ≤ 𝒟.R * (𝒟.R ^ 5 * 𝒟.t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end PCMMassGap
