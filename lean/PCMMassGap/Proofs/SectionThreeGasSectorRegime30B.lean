-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorBase30B
public import PCMMassGap.Proofs.SectionThreeGasData30B
public import PCMMassGap.Proofs.SectionThreeGasSectorRegimeChart30B
public import PCMMassGap.Proofs.MarginalLawAndClampedHistory30B
public import PCMMassGap.Proofs.GroupBlockGeometry30B
import Mathlib

/-!
# Sector identity: the constants

The conditions `SecOK` hold in the regime of the constants.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

lemma secg_gamma_pos (M : PCMGroupRep) {L : ℕ} (hL : 2 ≤ L) : 0 < blockGamma M L := by
  unfold blockGamma
  have h1 : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast hL)
  have h2 := M.cG_pos
  positivity

open Filter in
/-- The scales of one step for large `H'`: with `t`, `t'` the two cutoffs and `R` the input radius, every fixed
number `A` satisfies `A R t ≤ 1`, `A t ≤ 1`, `A ≤ R` and `A exp(-c R) ≤ min t t'`. -/
lemma secg_level {P c A γ : ℝ} (hP : 0 ≤ P) (hc : 0 < c) (hA : 0 ≤ A) (hγ : 0 ≤ γ) :
    ∀ᶠ H' : ℝ in atTop, 1 < H' ∧ 0 < terminalCutoff P (H' + γ) ∧ 0 < terminalCutoff P H' ∧
      A * (levelRad (H' + γ) * terminalCutoff P (H' + γ)) ≤ 1 ∧ A * terminalCutoff P (H' + γ) ≤ 1 ∧
      A ≤ levelRad (H' + γ) ∧
      A * Real.exp (-(c * levelRad (H' + γ))) ≤ min (terminalCutoff P (H' + γ)) (terminalCutoff P H') := by
  have hlog : Tendsto (fun H' : ℝ => Real.log (H' + γ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  filter_upwards [hlog.eventually (secg_scales hP hc (by positivity : 0 ≤ 2 * A)),
    eventually_cutoff_ratio hP hγ, eventually_gt_atTop 1] with H' ⟨h1, h2, h3, h4⟩ ⟨h5, _⟩ h6
  have hH' : 0 < H' := by linarith
  have hH : 0 < H' + γ := by linarith
  have ht : terminalCutoff P (H' + γ) = cutX P (Real.log (H' + γ)) := terminalCutoff_eq hH
  have ht0 : 0 < terminalCutoff P (H' + γ) := by rw [ht]; exact cutX_pos (Real.log_pos (by linarith))
  have ht'0 : 0 < terminalCutoff P H' := by rw [terminalCutoff_eq hH']; exact cutX_pos (Real.log_pos h6)
  rw [← ht, ← levelRad_eq] at h1
  rw [← ht] at h2
  rw [← levelRad_eq] at h3
  rw [← ht, ← levelRad_eq] at h4
  have hRt : 0 ≤ A * ((levelRad (H' + γ) : ℝ) * terminalCutoff P (H' + γ)) :=
    mul_nonneg hA (mul_nonneg (Nat.cast_nonneg _) ht0.le)
  have hAt : 0 ≤ A * terminalCutoff P (H' + γ) := mul_nonneg hA ht0.le
  have hAe : 0 ≤ A * Real.exp (-(c * (levelRad (H' + γ) : ℝ))) := mul_nonneg hA (Real.exp_pos _).le
  exact ⟨h6, ht0, ht'0, by linarith, by linarith, by linarith, le_min (by linarith) (by linarith)⟩

/-- The constants of one step satisfy `SecOK`. -/
theorem sec_regime_ok (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) (d0 σ : ℝ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => 𝒟.SecOK := by
  obtain ⟨η, hη, hchart⟩ := secg_chart hT ch
  have hr₀ := ch.r₀_pos
  refine ⟨1, 0, one_pos, fun W D hW _ δ hδ hδ_le => ⟨16, le_rfl, fun L hL neL _ hdy fam _ _ B =>
    ⟨1, 0, fun Cadm P hCadm hP => ?_⟩⟩⟩
  have hW0 : 0 < W := by linarith
  have hL1 : (6 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hγ := secg_gamma_pos M (by omega : 2 ≤ L)
  have hμ := fam.hm_op
  obtain ⟨B₀, hB₀⟩ : ∃ a : ℝ, a = 4 * (L : ℝ) + 2 * W + 2 := ⟨_, rfl⟩
  have hB₀0 : 0 < B₀ := by rw [hB₀]; positivity
  obtain ⟨A₁, hA₁⟩ : ∃ a : ℝ, a = (4 * (L : ℝ) + 2) * 4 / δ := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ a : ℝ, a = B₀ / η := ⟨_, rfl⟩
  obtain ⟨A₃, hA₃⟩ : ∃ a : ℝ, a = 4 * B₀ / ch.r₀ := ⟨_, rfl⟩
  obtain ⟨A₄, hA₄⟩ : ∃ a : ℝ, a = 2 / ch.r₀ := ⟨_, rfl⟩
  obtain ⟨A₅, hA₅⟩ : ∃ a : ℝ, a = 4 * B₀ := ⟨_, rfl⟩
  obtain ⟨A₆, hA₆⟩ : ∃ a : ℝ, a = 10000 * L := ⟨_, rfl⟩
  obtain ⟨A₇, hA₇⟩ : ∃ a : ℝ, a = 2 * Real.sqrt M.repDim := ⟨_, rfl⟩
  have p1 : 0 < A₁ := by rw [hA₁]; positivity
  have p2 : 0 < A₂ := by rw [hA₂]; positivity
  have p3 : 0 < A₃ := by rw [hA₃]; positivity
  have p4 : 0 < A₄ := by rw [hA₄]; positivity
  have p5 : 0 < A₅ := by rw [hA₅]; positivity
  have p6 : 0 < A₆ := by rw [hA₆]; positivity
  have p7 : 0 ≤ A₇ := by rw [hA₇]; positivity
  obtain ⟨A, hA⟩ : ∃ a : ℝ, a = A₁ + A₂ + A₃ + A₄ + A₅ + A₆ + A₇ := ⟨_, rfl⟩
  have hc : 0 < 1 / (1000 * (L : ℝ)) / maskLen fam := by unfold maskLen; positivity
  obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.1 ((secg_level (A := A) hP hc (by rw [hA]; positivity) hγ.le).and
    ((Filter.eventually_ge_atTop (8 : ℝ)).and (Filter.eventually_ge_atTop (blockGamma M L))))
  refine ⟨H₀, fun H' hH' h lists _ _ b hb1 _ S hS N hN => ?_⟩
  obtain ⟨⟨h1, ht, ht', hRt, hAt, hR, hexp⟩, h8, hγ'⟩ := hH₀ H' hH'
  have hRn : (0 : ℝ) ≤ levelRad (H' + blockGamma M L) := Nat.cast_nonneg _
  set t : ℝ := terminalCutoff P (H' + blockGamma M L) with ht_def
  set R : ℕ := levelRad (H' + blockGamma M L) with hR_def
  have hRt0 : 0 ≤ (R : ℝ) * t := mul_nonneg hRn ht.le
  -- one term of `A` at a time
  have cut : ∀ a : ℝ, a ≤ A → a * t ≤ 1 := fun a ha => (mul_le_mul_of_nonneg_right ha ht.le).trans hAt
  have c1 : (4 * (L : ℝ) + 2) * t ≤ δ / 4 := by
    have h := cut A₁ (by linarith)
    rw [hA₁, div_mul_eq_mul_div, div_le_one hδ] at h; linarith
  have c2 : B₀ * t ≤ η := by
    have h := cut A₂ (by linarith)
    rwa [hA₂, div_mul_eq_mul_div, div_le_one hη] at h
  have c3 : 4 * B₀ * t ≤ ch.r₀ := by
    have h := cut A₃ (by linarith)
    rwa [hA₃, div_mul_eq_mul_div, div_le_one hr₀] at h
  have c4 : 2 * ((R : ℝ) * t) ≤ ch.r₀ := by
    have h := (mul_le_mul_of_nonneg_right (by linarith : A₄ ≤ A) hRt0).trans hRt
    rwa [hA₄, div_mul_eq_mul_div, div_le_one hr₀] at h
  have c5 : 4 * B₀ * t ≤ R * t := mul_le_mul_of_nonneg_right (by linarith) ht.le
  have c6 : 10 * (L : ℝ) ≤ (kernelRange R : ℝ) := by
    have h : 10000 * L ≤ R := by
      have : (10000 : ℝ) * L ≤ R := by linarith
      exact_mod_cast this
    have h2 : 10 * L ≤ kernelRange R := by unfold kernelRange; omega
    exact_mod_cast h2
  have c7 : 2 * Real.sqrt M.repDim ≤
      min t (terminalCutoff P H') * Real.exp ((R : ℝ) / (1000 * L) / maskLen fam) := by
    have h2 := (mul_le_mul_of_nonneg_right (by linarith : A₇ ≤ A) (Real.exp_pos _).le).trans hexp
    have h3 : (R : ℝ) / (1000 * L) / maskLen fam = 1 / (1000 * (L : ℝ)) / maskLen fam * R := by ring
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h2
    rw [h3, ← hA₇]; exact h2
  exact
    { frame := hT
      hL := hL
      weights := fun _ => rfl
      proj_meas := smoothL5GroupObsSpec_proj_meas M hM L hL δ hδ
        (hδ_le.trans (by linarith [generalTubeMaxRadius_pos M hM]))
      b_pos := by change 0 < b; linarith
      W_pos := hW0
      t_pos := ht
      t'_pos := ht'
      rng := c6
      mask := c7
      tube := c1
      angle := fun g hg => by
        obtain ⟨h2, h3⟩ := hchart g (hg.trans (by rw [hB₀] at c2; exact c2))
        refine ⟨h2, h3.trans (pow_le_pow_left₀ (mul_nonneg two_pos.le (chordDist_nonneg_def M _ _)) ?_ 2)⟩
        have h4 : M.chordDist g 1 ≤ B₀ * t := by rw [hB₀]; exact hg
        have h5 : 4 * B₀ * t ≤ min ((R : ℝ) * t) ch.r₀ := le_min c5 c3
        change 2 * M.chordDist g 1 ≤ min ((R : ℝ) * t) ch.r₀ / 2
        linarith
      ball := c4
      state := hS
      norms := hN
      period := fun m hm => by
        have hq : ∃ q : ℕ, 1 ≤ q ∧ L = 2 ^ q := by
          obtain ⟨k, hk⟩ := hdy
          exact ⟨k, Nat.pos_of_ne_zero fun h => by subst h; norm_num at hk; omega, hk⟩
        have hS8 : 8 ≤ H' + blockGamma M L := by linarith
        have hSγ : blockGamma M L ≤ H' + blockGamma M L := by linarith
        exact isAdmittedPeriodAt_step_transfer (by linarith) hγ hS8 hSγ hL hq hm }

end PCMMassGap
