-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCommon30B
public import PCMMassGap.Proofs.SectionThreeCover30B
public import PCMMassGap.Proofs.SectionThreeExtractJoin30B
import Mathlib

/-!
# Section 3, the vacuum part: extraction of the constant and of the affine coefficient

`v1.tex` lines 1262-1287, `[SharpO4, Section 5.7, (5.40)-(5.42)]`.

The change of the exponent is a sum of three collections of local terms (`Extract.Terms`): the bulk labels minus
their values and `h S_0` (`exists_labelTerms`), the energy minus the compensators (`exists_pairTerms`), and the
lists at two couplings (`exists_listTerms`). The smooth values of the terms are the new regular errors. What is
left is supported on configurations with a bad bond and goes to the cover by `cover_absorb`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

open Extract in
/-- A density with coupling `bm`, the lists of the next depth, regular errors `F₂` of size `ε₁`
times the cap and the cover `G₂` is, up to a constant, a density of the class. The coupling changes by the
affine coefficient `Δ` of the bulk errors, which does not depend on the period.

Any further change `η` of the coupling with `|η| ≤ H'⁻²` is allowed. It is compensated by the number
`theta = -η` of the new state. This freedom replaces the comparison of two inputs in the paper: `η` will
be used to make the map from `b` to the next coupling injective.

The number `ε₁` is chosen before `L`.

TeX: 1262-1277, 1286-1287. O4: (5.40)-(5.42), p. 54-55. Existing tools: `compensator_So_c8_norm_bound`,
`raw_hessian_budget_and_delta_extraction`, `mask_complement_site_hit_sum_le`,
`delta_deficit_sign_and_path_c8_bound`, `ad_invariant_spatial_quad_isotropic`, `cover_absorb`,
`kineticCompList_limit_in_FullQuadCoeffSpace` (the kinetic energy has unit affine Hessian).
Uses from O4 Lemma 4.2: `X_direct`, `X_aux`, `ell_moment`, and `c0` before `L`. -/
theorem extraction (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ L₀ : ℕ, 16 ≤ L₀ ∧
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → (∃ k : ℕ, L = 2 ^ k) →
      ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam → SectionFourRates fam →
      ∀ B : ℝ, ∃ Cadm₀ P₀ : ℝ, ∀ Cadm P : ℝ, Cadm₀ ≤ Cadm → P₀ ≤ P → ∃ H₀ : ℝ, ∀ H' : ℝ, H₀ ≤ H' →
      ∀ (h' : ℕ) (lists' : CanonLists M σ), lists'.CapLe B → lists'.IsInvariant T →
      ∀ bm : ℝ, H' / 4 ≤ bm → bm ≤ 4 * H' →
      ∀ (F₂ : ErrFamily M) (G₂ : CovFamily M),
        F₂.Reg T L Cadm P H' rawExponent (ε₁ * errCap H') → F₂.SquareShape →
        G₂.Reg L Cadm H' rawExponent (rawCovCap P H') →
        ∃ Δ : ℝ, |Δ| ≤ H' ^ (-(1.05 : ℝ)) ∧ ∀ η : ℝ, |η| ≤ H' ^ (-(2 : ℝ)) →
          ∃ S : ClassState M, InClass T L Cadm P H' S ∧
            ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H' m → ∃ c : ℝ, 0 < c ∧
              ∀ V : TorusConfig M m,
                Real.exp (-bm * kinEnergy fam d0 h' m (terminalCutoff P H') V -
                    listsSum T lists' P H' bm m V -
                    F₂.torusSum (levelRad H') m (terminalCutoff P H') V) *
                  mandatorySum (G₂.torusWeight (levelRad H') m V)
                    (badBonds M m (terminalCutoff P H') V) =
                  c * classWeight T fam d0 lists' P h' H' (bm + Δ + η) S m V := by
  obtain ⟨CS, hCS, hS8⟩ := exists_c8_compS hT
  obtain ⟨CE, R₁, hCE, hpair⟩ := exists_pairTerms (CM := K.C_M) hT K.m_op_pos
    (by norm_num : (0 : ℝ) ≤ 64) (by norm_num : (0 : ℝ) ≤ 4 * 64)
  obtain ⟨CL, hCL, hlist⟩ := exists_listTerms hT hσ
  set ε₁ : ℝ := 1 / (2 * (3 + 4 * CS + 4 * CE)) with hε
  have hden : 0 < 2 * (3 + 4 * CS + 4 * CE) := by linarith
  have hε0 : 0 < ε₁ := by positivity
  have hεmul : (3 + 4 * CS + 4 * CE) * ε₁ = 1 / 2 := by rw [hε]; field_simp
  have hε4 : 4 * ε₁ ≤ 1 := by nlinarith
  refine ⟨ε₁, hε0, 16, le_rfl, fun L _ hL _ fam hfam _ B => ?_⟩
  obtain ⟨Cadm₀, P₀, hcov⟩ := cover_absorb M L (by omega) (by norm_num : (1 : ℝ) ≤ 64)
  refine ⟨Cadm₀, max P₀ 10, fun Cadm P hCadm hP => ?_⟩
  obtain ⟨H₁, hcov⟩ := hcov Cadm P hCadm ((le_max_left _ _).trans hP)
  have hP10 : 10 ≤ P := (le_max_right _ _).trans hP
  set B' := max B 0 with hB'
  have hB0 : 0 ≤ B' := le_max_right _ _
  have hRs : 0 < 8 / K.m_op := by have := K.m_op_pos; positivity
  obtain ⟨H₂, hscale⟩ := Filter.eventually_atTop.mp (eventually_scale hP10 hRs (2 * Real.sqrt M.repDim) CE
    (6 * (Real.exp 64 * (CL * B'))) (2 * (2 + 4 * CS) + 2 * CE + 8 * (Real.exp (4 * 64) * (2 * (CL * B')))) R₁)
  refine ⟨max H₁ H₂, fun H' hH' h' lists' hcap hinv bm hbm _ F₂ G₂ hF₂ hF₂sq hG₂ => ?_⟩
  have sc := hscale H' ((le_max_right _ _).trans hH')
  have hcov := hcov H' ((le_max_left _ _).trans hH')
  have hH0 : 0 < H' := by linarith [sc.H_ge]
  have ht : 0 < terminalCutoff P H' := cutoff_pos hH0 (by linarith [sc.log_ge])
  have hδ0 : 0 < errCap H' := Real.rpow_pos_of_pos hH0 _
  have r1 : (0 : ℝ) ≤ rawExponent := by unfold rawExponent; norm_num
  have r2 : 2 * (4 * 64 : ℝ) ≤ rawExponent := by unfold rawExponent; norm_num
  -- the bulk labels
  obtain ⟨I, 𝒜, Δ, v, hΔ, hsumA⟩ := exists_labelTerms (A := 64) (A' := 4 * 64) hT ht hCS
    (fun X hX => hS8 _ ht sc.t_le X hX) sc.rad_one hF₂ hF₂sq (by norm_num) (by norm_num)
    (by linarith) r2
  have hcoup := fun η hη => coupling_bounds (η := η) (by linarith) sc.H_ge sc.log_ge ht hε4 hΔ hη hbm sc.eta'
  refine ⟨Δ, (hcoup 0 (by rw [abs_zero]; exact Real.rpow_nonneg hH0.le _)).1, fun η hη => ?_⟩
  obtain ⟨-, k1, k2, k3, k4⟩ := hcoup η hη
  have hcap' : lists'.CapLe B' := by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcap
    have hle : B ≤ B' := le_max_left _ _
    exact ⟨c1.trans hle, c2.trans hle, c3.trans hle, c4.trans hle, c5.trans hle, c6.trans hle, c7.trans hle⟩
  -- the energy and the lists
  obtain ⟨hfm, -, -, -, hfC, -, hfc0⟩ := hfam
  have hmask : 2 * Real.sqrt M.repDim ≤ terminalCutoff P H' * Real.exp ((8 * levelRad H' - 3 : ℝ) / maskLen fam) := by
    have : maskLen fam = 8 / K.m_op := by unfold maskLen; rw [hfm]
    rw [this]; exact sc.chord
  obtain ⟨ℬ, hsumB⟩ := hpair fam (by omega) hfm hfC d0 _ hd0.le (by linarith [K.c0_le_one]) ht sc.t_le (levelRad H')
    sc.rad_ge sc.rad_one hmask h' (Δ + η)
  obtain ⟨𝒞, hsumC⟩ := hlist _ ht sc.t_le (levelRad H') sc.rad_one 64 (4 * 64) B' hB0 lists' hcap' hinv bm
    (bm + Δ + η)
  have hdiff : |bm - (bm + Δ + η)| = |Δ + η| := by
    rw [show bm - (bm + Δ + η) = -(Δ + η) by ring, abs_neg]
  have hCLB : 0 ≤ CL * B' := mul_nonneg (by linarith) hB0
  have hcapE := capE_le (CS := CS) (by linarith : 0 ≤ CE) (mul_nonneg (Real.exp_pos 64).le hCLB) hδ0 ht hH0
    hεmul k1 k2 k4 sc.eta sc.small_t sc.small_H
  have hδX : errCap H' ≤ H' ^ (-(1.05 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [sc.H_ge]) (by norm_num)
  have hcapC := capC_le (ε := ε₁) (by linarith : 0 ≤ CS) (by linarith : 0 ≤ CE)
    (mul_nonneg (Real.exp_pos (4 * 64)).le (mul_nonneg zero_le_two hCLB)) sc.H_ge (by linarith) hδ0 hδX k3 k4 sc.corr
  have hreg := ((𝒜.add ℬ).add 𝒞).err_reg ht L Cadm
  have hcorr := ((𝒜.add ℬ).add 𝒞).corr_isCorrection ht L Cadm
  obtain ⟨G', hG', hid⟩ := hcov G₂ ((𝒜.add ℬ).add 𝒞).corr (rawCovCap P H') (H' ^ (-(1 / 2 : ℝ))) (Real.exp_pos _).le
    sc.cov_rad (Real.rpow_nonneg hH0.le _) sc.corr_rad (cov_mono hG₂ (by linarith) le_rfl)
    (corr_cap hcorr (le_trans (le_of_eq (by rw [hdiff]; ring)) hcapC))
  refine ⟨⟨-η, addWind ((𝒜.add ℬ).add 𝒞).err F₂, G'⟩, ⟨?_, ?_, ((𝒜.add ℬ).add 𝒞).err_square,
    ((𝒜.add ℬ).add 𝒞).err_normalized, cov_mono hG' le_rfl sc.cov⟩, fun m _ hm => ?_⟩
  · change |-η| ≤ _
    rw [abs_neg]; exact hη
  · exact err_cap (addWind_reg (by unfold classExponent; linarith) hreg hF₂ (by positivity))
      (le_trans (le_of_eq (by rw [hdiff]; ring)) hcapE)
  refine ⟨Real.exp (-∑ _o : TorusSite m, v m), Real.exp_pos _, fun V => ?_⟩
  have hexp := exponent_identity (G' := G') (by norm_num) (by norm_num) r1 ht 𝒜 ℬ 𝒞 hF₂ hsumA hsumB
    hsumC m hm V
  rw [hexp, Real.exp_add, Real.exp_add]
  unfold classWeight retainedDensityWeight ClassState.coverPart
  simp only
  rw [← hid m hm V]
  ring

end PCMMassGap
