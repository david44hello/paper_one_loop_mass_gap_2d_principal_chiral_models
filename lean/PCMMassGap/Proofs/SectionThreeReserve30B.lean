-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeRows30B
import PCMMassGap.Proofs.SectionThreeReserveSum30B
import PCMMassGap.Proofs.SectionThreeReserveScale30B
import Mathlib

/-!
# Section 3, the core reserve: the reserve of a primary component

`v1.tex` lines 941-1011, `[SharpO4, (5.14)-(5.17), Appendix C.3]`. The rows are defined in
`SectionThreeRows30B`. The parts of the proof:

* `SectionThreeReserveGeom30B`, `SectionThreeReserveCtx30B`: turns, blocks, neighborhoods of a component.
* `SectionThreeReserveFold30B`, `SectionThreeReserveKernel30B`, `SectionThreeReserveTorus30B`,
  `SectionThreeReserveIdent30B`: the operators and their identities on the torus.
* `SectionThreeReserveStack30B`: the bounds of the clipped stack.
* `SectionThreeReserveFine30B`, `SectionThreeReserveCoarse30B`, `SectionThreeReserveMean30B`,
  `SectionThreeReserveGram30B`: the rows `F`; `B` and `C`; `U`; `N + Z`.
* `SectionThreeReserveExp30B`, `SectionThreeReserveSel30B`: the selected rows against their affine rows.
* `SectionThreeReserveSum30B`, `SectionThreeReserveScale30B`: the sum over a component and the scales.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-- Core reserve. Let `Cp` be a part of a primary pattern `Pat`, farther than `100 R` from the
rest. On the sector tests around `Cp` the assigned rows, minus the affine squares of the selected
rows, are at least `c t² |Cp|`. The angles `ξ` are the principal ones near the selected rows.

The threshold `τ` of the output bonds, in the clipping, the masks, the row energy and the tests, is any
number in `[t', 4 t']`. The value `t'` is the actual step. Without output seeds, `τ = 4 t'` gives the smooth
extension without output flags (`v1.tex` lines 1009-1011).

The number `c` and the lower bound `W₀` of the noise threshold `W` come first, then the tube radius `δ`, then `L` (`v1.tex` lines 850-855): a
block mean outside the tube costs `C / (δ L)`. Only the fourth test uses the upper bound of the default
profiles, so the estimate holds on the supports of their derivatives as well.

TeX: 941-1011. O4: (5.14)-(5.17), Lemma C.1, Appendix C.3. Existing tools: `stack_energy_identity_5_15`,
`F_row_bad_edge_printed_reserve`, `C_row_good_zero_and_bad_reserve`, `B_row_noise_seed_reserve`,
`affine_sq_diff_cost_le`, `core_reserve_lemma_5_2`, `component_failed_mask_witness_loss_le`,
`component_long_chord_reserve_before_seed_count`, `block_mean_linear_chord_bound`,
`block_mean_quadratic_normal_bound`.
Uses from O4 Lemma 4.2: `X_direct`, `X_aux`, `ell_moment`, `N_col_moment`, `M_translation`,
`N_translation`, and `c0` before `L`. -/
theorem core_reserve (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T)
    (K : O4Consts) {d0 : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) :
    ∃ c W₀ : ℝ, 0 < c ∧ 0 < W₀ ∧ ∀ W : ℝ, W₀ ≤ W →
      ∀ (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ generalTubeMaxRadius M hM / 2),
      ∃ L₀ : ℕ, 16 ≤ L₀ ∧
      ∀ (L : ℕ) (hL : 6 ≤ L) [NeZero L], L₀ ≤ L → (∃ k : ℕ, L = 2 ^ k) →
      ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam → SectionFourRates fam →
      ∃ P₀ : ℝ, ∀ P : ℝ, P₀ ≤ P → ∃ H₀ : ℝ, ∀ H' : ℝ, H₀ ≤ H' →
        let H := H' + blockGamma M L
        let t := terminalCutoff P H
        let t' := terminalCutoff P H'
        let R := levelRad H
        ∀ τ : ℝ, t' ≤ τ → τ ≤ 4 * t' →
        ∀ (h : ℕ) {σ : ℝ} (lists : CanonLists M σ) (m : ℕ) [NeZero m] (V : TorusConfig M m)
          (q : TorusConfig M (m * L)) (tag : TorusSite m → Fin L × Fin L)
          (Pat Cp : Finset (Seed m L)) (ξ : TorusSite (m * L) → Fin M.dim → ℝ),
          let 𝒮 := shortModel T fam (groupSpec M hM L hL δ hδ hδ_le) h lists R
          Cp ⊆ Pat →
          (∀ s ∈ Cp, ∀ s' ∈ Pat, s' ∉ Cp → ¬SeedWithin m L (100 * R) (seedSites m L s) s') →
          𝒮.SectorTests m W t τ R V q tag Cp →
          (∀ x, (∃ s ∈ Cp, SeedWithin m L (6 * R) {x} s) →
            (∀ s ∈ Cp, ¬SeedWithin m L (2 * R) {x} s) →
            q x = expG M T (ξ x) * V (blockOfFine m L x) ∧
              ∑ a, ξ x a ^ 2 ≤ (16 * (L + W) * t) ^ 2) →
          c * t ^ 2 * (Cp.card : ℝ) ≤
            𝒮.assignedRows m d0 t τ R V q tag Cp - 𝒮.selectedSquares m R V ξ Pat Cp := by
  obtain ⟨CE, hCE0, hCE⟩ := exists_expG_remainder hT
  -- constants that do not depend on `L`
  set co : ℝ := 8 * (Real.exp K.m_op + 1) * (K.C_M + 1) with hco
  have hco1 : 1 ≤ co := by
    have h1 := Real.exp_pos K.m_op
    have h2 := K.C_M_nonneg
    nlinarith [mul_nonneg h1.le h2]
  have hco0 : 0 < co := by linarith
  refine ⟨d0 / 128, 27 * co ^ 2 + 6, by positivity, by positivity, fun W hW δ hδ hδ_le => ?_⟩
  have hW0 : 0 ≤ W := le_trans (by positivity) hW
  set mC : ℝ := max 1 (2 * Real.sqrt (M.repDim : ℝ) / δ) * 225 ^ 2 with hmC
  have hmC0 : 0 ≤ mC := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (by positivity)
  have hmask0 : 0 ≤ maskC K.m_op co := maskC_nonneg hco0.le
  set A : ℝ := (144 * co ^ 2 + 32 * (maskC K.m_op co + 144 * co ^ 2 * mC)) / d0 with hA
  refine ⟨max 16 ⌈A⌉₊, le_max_left _ _, fun L hL _ hL₀ _ fam hK _ => ?_⟩
  obtain ⟨hKm, -, -, -, hKC, -, hKc⟩ := hK
  have hop : opC fam = co := by unfold opC; rw [hKm, hKC]
  have hLpos : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hAL : A * d0 ≤ L * d0 := by
    refine mul_le_mul_of_nonneg_right ((Nat.le_ceil A).trans ?_) hd0.le
    exact_mod_cast (le_max_right _ _).trans hL₀
  have hAd : A * d0 = 144 * co ^ 2 + 32 * (maskC K.m_op co + 144 * co ^ 2 * mC) := by
    rw [hA]; field_simp
  rw [hAd] at hAL
  have hmc : 0 ≤ 144 * co ^ 2 * mC := by positivity
  set spec := groupSpec M hM L hL δ hδ hδ_le with hspec
  obtain ⟨CQ, hCQ, hQ⟩ := block_mean_quadratic_normal_bound M hM (NeZero.one_le : 1 ≤ L) spec
  -- constants that depend on `L`
  set κ : ℝ := 16 * (L + W) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hang : 0 ≤ angC CE κ := by unfold angC; positivity
  have hμ := K.m_op_pos
  set cx : ℝ := K.m_op / (8000 * L) with hcx
  have hcx0 : 0 < cx := by positivity
  set sN := Real.sqrt (M.repDim : ℝ) with hsN
  have hsN0 : 0 ≤ sN := Real.sqrt_nonneg _
  set B₁ : ℝ := co * (angC CE κ * (2 + 2 * angC CE κ)) + CQ with hB₁
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hγ : 0 ≤ blockGamma M L := by
    unfold blockGamma
    have h1 := M.cG_pos
    have h2 := Real.log_nonneg hL1
    positivity
  refine ⟨1, fun P hP => ?_⟩
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hlog : Filter.Tendsto (fun H' : ℝ => Real.log (H' + blockGamma M L)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id)
  have hev := (eventually_cutoff_ratio hP0 hγ).and ((Filter.eventually_gt_atTop (0 : ℝ)).and
    (hlog.eventually ((Filter.eventually_ge_atTop (1 : ℝ)).and ((eventually_rad_ge (2000 * L)).and
      ((eventually_rad_cut P 1 zero_le_one).and
      ((eventually_rad_cut P ((angC CE κ + 1) / δ) (by positivity)).and
      ((eventually_rad_cut P (40 * 121 * (M.dim * (2 * (11 * co ^ 2 + 2 * W) * B₁ + B₁ ^ 2) / 2) * (512 / d0))
        (by positivity)).and
      ((eventually_rad_mid P (9 * co * (8 * co * (169 * CQ)) * (512 / d0)) hP0 (by positivity)).and
      ((eventually_rad_tail P (4 * sN) hP0 (by positivity) hcx0).and
      ((eventually_rad_tail P (9 * co * (32 * 121 * (5 * co ^ 2 * L * sN)) * (512 / d0)) hP0
        (by positivity) hcx0).and
      ((eventually_rad_tail P (32 * 121 * (5 * crudeB co M.repDim ^ 2 * co ^ 2) * (512 / d0)) hP0
        (by positivity) hcx0).and
      ((eventually_cut_mid P 1).and (eventually_cut_mid P (2 * (L : ℝ) ^ 2))))))))))))))
  obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨H₀, fun H' hH' => ?_⟩
  obtain ⟨⟨r1, r2⟩, hHpos, hx1, hRL, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := hH₀ H' hH'
  intro H t t' R τ hτ1 hτ2 h σ lists m _ V q tag Pat Cp ξ 𝒮 hsub _ htests hξ
  set x := Real.log (H' + blockGamma M L) with hx
  have ht_eq : t = cutX P x := terminalCutoff_eq (by linarith only [hHpos, hγ])
  have hR_eq : (R : ℝ) = radX x := rfl
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  rw [← ht_eq] at f1 f2 f3 f4 f5 f6 f7 f8 f9
  rw [← hR_eq] at hRL f1 f2 f3 f4 f5 f6 f7
  have ht : 0 < t := by rw [ht_eq]; exact cutX_pos hx0
  have r1' : t ≤ 2 * t' := r1
  have r2' : t' ≤ 2 * t := r2
  have hR1 : (1 : ℝ) ≤ R := by linarith only [hRL, hL1]
  have hR4 : (1 : ℝ) ≤ (R : ℝ) ^ 4 := one_le_pow₀ hR1
  have hR2 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := one_le_pow₀ hR1
  have htR : t ≤ (R : ℝ) ^ 4 * t := le_mul_of_one_le_left ht.le hR4
  have ht1 : t ≤ 1 := by linarith only [f1, htR]
  have htsq : t ^ 2 ≤ t := by rw [sq]; exact mul_le_of_le_one_left ht.le ht1
  set T := midX x with hT'
  have hTpos : 0 < T := Real.exp_pos _
  set η := Real.exp (-(cx * x ^ 2)) with hη
  have hη0 : 0 < η := Real.exp_pos _
  have hRx : x ^ 2 ≤ R := le_radX x
  -- the range of the kernels
  have hr1 : 1000 * ((kernelRange R : ℕ) : ℝ) ≤ R := by
    have : 1000 * kernelRange R ≤ R := Nat.mul_div_le R 1000
    exact_mod_cast this
  have hr2 : (R : ℝ) ≤ 2000 * ((kernelRange R : ℕ) : ℝ) := by
    have h1 : R < 1000 * kernelRange R + 1000 := by unfold kernelRange; omega
    have h2 : (R : ℝ) < 1000 * ((kernelRange R : ℕ) : ℝ) + 1000 := by exact_mod_cast h1
    linarith only [h2, hRL, hL1]
  have hεη : cutTail fam.m_op (kernelRange R : ℕ) L ≤ η := by
    unfold cutTail
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [hKm, hcx]
    calc K.m_op / (8000 * L) * x ^ 2 ≤ K.m_op / (8000 * L) * (2000 * ((kernelRange R : ℕ) : ℝ)) := by
          gcongr; exact hRx.trans hr2
      _ = K.m_op * (((kernelRange R : ℕ) : ℝ) / L) / 4 := by field_simp; ring
      _ ≤ _ := div_le_self (by positivity) (by norm_num)
  have h4sN : 4 * sN * η ≤ t ^ 2 := by
    refine le_trans ?_ f5
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_mul_of_one_le_left hη0.le hR2
  have hsmodel : 𝒮.fam = fam := rfl
  have hctx : ReserveCtx 𝒮 m W t τ R (kernelRange R : ℕ) V q tag Cp :=
    { hL := hL
      weights := fun p => rfl
      cut := fun d => Iff.rfl
      r_nonneg := Nat.cast_nonneg _
      r_le := hr1
      L_le := by linarith only [hRL, hLpos]
      L_le_r := by linarith only [hRL, hr2]
      t_pos := ht
      t_le_one := ht1
      tau_ge := by linarith only [r1', hτ1]
      tau_le := by linarith only [r2', hτ2]
      tail_le := by
        change cutTail fam.m_op (kernelRange R : ℕ) L * sN ≤ t
        have h1 := mul_le_mul_of_nonneg_right hεη hsN0
        have h2 : 0 ≤ sN * η := by positivity
        linarith only [h1, h2, h4sN, htsq]
      diam_le := by
        change 2 * sN ≤ t / 2 * Real.exp ((R : ℝ) / (1000 * L) / (8 / fam.m_op))
        have h1 : Real.exp (-(((R : ℝ) / (1000 * L)) / (8 / fam.m_op))) ≤ η := by
          refine Real.exp_le_exp.mpr (neg_le_neg ?_)
          rw [hKm, hcx]
          have h2 : (R : ℝ) / (1000 * L) / (8 / K.m_op) = K.m_op / (8000 * L) * R := by field_simp; ring
          rw [h2]
          gcongr
        rw [Real.exp_neg] at h1
        set e := Real.exp ((R : ℝ) / (1000 * L) / (8 / fam.m_op)) with he
        have he0 : 0 < e := Real.exp_pos _
        have h2 : 1 ≤ η * e := by
          have := mul_le_mul_of_nonneg_right h1 he0.le
          rwa [inv_mul_cancel₀ he0.ne'] at this
        have h3 : 4 * sN * (η * e) ≤ t * e := by
          calc 4 * sN * (η * e) = 4 * sN * η * e := by ring
            _ ≤ t * e := mul_le_mul_of_nonneg_right (h4sN.trans htsq) he0.le
        have h4 : 4 * sN * 1 ≤ 4 * sN * (η * e) := mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith only [h3, h4]
      tests := htests }
  have hmean : 𝒮.meanC = mC := rfl
  have hd512 : ∀ B y z : ℝ, B * (512 / d0) * y ≤ z → B * y ≤ d0 / 512 * z := by
    intro B y z hz
    have h1 := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ d0 / 512)
    refine le_trans (le_of_eq ?_) h1
    field_simp
  refine hctx.reserve_ge (T := T) (CE := CE) (κ := κ) (CQ := CQ) hT hCE0 hCE hκ0 hCQ.le
    (fun cfg T' hT'' h1 h2 => hQ cfg T' hT'' h1 h2) ?_ ?_ hd0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ hsub
  · rw [hsmodel, hop]; exact hW
  · intro y h6 h2
    exact hξ y h6 fun s hs hd => h2 ⟨s, hs, hd⟩
  · rw [hsmodel, hKc]; exact hd0_lt
  · rw [hsmodel, hop, div_le_div_iff₀ hLpos (by norm_num)]
    linarith only [hAL, hmask0, hmc]
  · rw [hsmodel, hop, hKm, hmean, div_le_div_iff₀ hLpos (by norm_num)]
    have : 0 ≤ 144 * co ^ 2 := by positivity
    linarith only [hAL, this]
  · linarith only [f8]
  · rw [← mul_div_assoc, div_le_one hTpos]; exact f9
  · change angC CE κ * t < δ
    have h1 : (angC CE κ + 1) / δ * t ≤ 1 :=
      (mul_le_mul_of_nonneg_left htR (by positivity)).trans f2
    rw [div_mul_eq_mul_div, div_le_one hδ] at h1
    linarith only [h1, ht]
  · rw [hsmodel, hop]
    refine reserveErr_le (η := η) (sN := sN) (B₁ := B₁) hR1 hLpos.le ?_ ht.le ht1 hco0.le hCE0 hκ0 hCQ.le hW0
      hη0.le hsN0 (𝒮.tailB_nonneg _) ?_ (cutTail_pos _ _ _).le hεη hB₁ ?_ ?_ ?_ ?_
    · linarith only [hRL, hL1]
    · change cutTail fam.m_op (kernelRange R : ℕ) L * sN ≤ sN * η
      rw [mul_comm sN]; exact mul_le_mul_of_nonneg_right hεη hsN0
    · have := hd512 _ _ _ f3; rwa [mul_one] at this
    · exact hd512 _ _ _ f6
    · exact hd512 _ _ _ f4
    · exact hd512 _ _ _ f7

end PCMMassGap
