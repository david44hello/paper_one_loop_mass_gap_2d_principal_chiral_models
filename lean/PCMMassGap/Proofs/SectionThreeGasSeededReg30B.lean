-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededScaleDefs30B
public import PCMMassGap.Proofs.MarginalLawAndClampedHistory30B
import Mathlib

/-!
# Section 3, families with seeds: proof of the relations between the scales
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

/-- Every power of a power of `x` is below a small exponential of `x`. -/
lemma see_pow_exp (P : ℝ) : ∀ᶠ x : ℝ in atTop, (x ^ P) ^ 100 ≤ Real.exp (x / 100) := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop (P * 100) (by norm_num : (0 : ℝ) < 1 / 100)).def one_pos
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _), Real.norm_of_nonneg (Real.exp_pos _).le] at hx
  calc (x ^ P) ^ 100 = x ^ (P * 100) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
    _ ≤ Real.exp (1 / 100 * x) := hx
    _ = _ := by congr 1; ring

/-- **The scales**, for large `H'`. -/
theorem see_reg {M : PCMGroupRep} {hM : IsSimpleNonAbelianModel M}
    {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {ch : LieChart M T} {K : O4Consts}
    {d0 σ : ℝ} (hT : IsLieFrame M T) : GasRegime M hM T ch K d0 σ fun 𝒟 => SeeReg K 𝒟 := by
  refine ⟨1, 0, one_pos, fun W D hW _ δ hδ hδ_le => ⟨1000, by norm_num, fun L hL neL hLL hdy fam hfam hr B => ?_⟩⟩
  refine ⟨1000, 100, fun Cadm P hC hP => ?_⟩
  have hγ : 0 ≤ blockGamma M L := gas_blockGamma_nonneg M L
  have hP0 : 0 ≤ P := by linarith
  have hlog : Tendsto (fun H' : ℝ => Real.log (H' + blockGamma M L)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hev := ((hlog.eventually ((eventually_ge_atTop (10 ^ 6 : ℝ)).and ((eventually_ge_atTop W).and
    ((eventually_ge_atTop (L : ℝ)).and ((eventually_ge_atTop B).and ((see_pow_exp P).and
      (eventually_ge_atTop ch.r₀⁻¹))))))).and
    ((eventually_cutoff_ratio hP0 hγ).and ((radX_shift hγ).and (eventually_gt_atTop (0 : ℝ)))))
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 hev
  refine ⟨H₀, fun H' hH' h lists hcap _ b hb1 hb2 S hS N hN => ?_⟩
  obtain ⟨⟨e1, e2, e3, e4, e5, e9⟩, ⟨e6, e6'⟩, ⟨e7, e7'⟩, e8⟩ := hH₀ H' hH'
  have hHpos : 0 < H' + blockGamma M L := by linarith
  have hx1 : (1 : ℝ) ≤ Real.log (H' + blockGamma M L) := by linarith
  have hlift : ∀ {ι : Type} (c : ℝ), c ≤ B → c ≤ Real.log (H' + blockGamma M L) := fun c hc => hc.trans e4
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcap
  have hp : Real.log (H' + blockGamma M L) ^ 100 ≤ Real.log (H' + blockGamma M L) ^ P := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by simpa using hP)
  exact
    { frame := hT
      L_ge := hLL
      consts := hfam
      rates := hr
      norms := hN
      state := hS
      weights := fun p => rfl
      proj_meas := smoothL5GroupObsSpec_proj_meas M hM L hL δ hδ
        (hδ_le.trans (by linarith [generalTubeMaxRadius_pos M hM]))
      lists := ⟨c1.trans e4, c2.trans e4, c3.trans e4, c4.trans e4, c5.trans e4, c6.trans e4, c7.trans e4⟩
      b_lo := hb1
      b_hi := hb2
      W_ge := hW
      W_le := e2
      L_le := e3
      ell_ge := le_trans (by norm_num) e1
      ell_big := e1
      H_eq := (Real.exp_log hHpos).symm
      R_lo := Nat.le_ceil _
      R_hi := radX_le hx1
      R'_lo := by exact_mod_cast e7'
      R'_hi := e7
      p_lo := hp
      p_hi := e5
      chart_rad := e9
      t_eq := terminalCutoff_eq hHpos
      t_le := e6
      t'_le := e6'
      period := fun m hm => by
        have h1 : Cadm * (Nat.ceil (Real.log (H' + blockGamma M L) ^ 2) : ℝ) ≤ (m : ℝ) := hm.2
        have h2 : (1000 * (levelRad H' : ℕ) : ℝ) ≤ m := by
          calc (1000 * (levelRad H' : ℕ) : ℝ) ≤ Cadm * (levelRad (H' + blockGamma M L) : ℕ) :=
                mul_le_mul hC (by exact_mod_cast e7) (Nat.cast_nonneg _) (by linarith)
            _ ≤ m := h1
        exact_mod_cast h2
      level := fun m _ hm => by
        obtain ⟨k, hk⟩ := hdy
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => by subst hk0; norm_num at hk; omega
        have hH8 : 8 ≤ H' + blockGamma M L := by linarith [Real.log_le_self hHpos.le]
        have hg0 : 0 < blockGamma M L := by
          have h1 := M.cG_pos
          have h2 : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
          unfold blockGamma; positivity
        have hC0 : 0 < Cadm := by linarith
        have hg1 : blockGamma M L ≤ H' + blockGamma M L := by linarith
        exact isAdmittedPeriodAt_step_transfer (L := L) hC0 hg0 hH8 hg1 hL ⟨k, hk1, hk⟩ hm }

end PCMMassGap
