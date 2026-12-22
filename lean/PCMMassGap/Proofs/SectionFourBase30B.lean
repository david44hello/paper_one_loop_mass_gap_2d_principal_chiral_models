-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.SharpO4Defs
public import PCMMassGap.Proofs.PhysicalOrder2FullClosure30B
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 4: common decay rate and the fresh quadratic list

* `ScalarBlockOperatorFamily.withRate`: the same operators, with all exponential bounds stated at a
  smaller decay rate. The quartic list and the quadratic list of Section 4 can then be built from the
  same kernels in the same coefficient norm.
* `FullQuadCoeffSpace.relax`: the same quadratic list, read in the norm of a smaller rate.
* `S2_fresh_coeff`: the quadratic list produced by one integration step (`v1.tex` lines 1217-1228 and
  1488-1500), with every packet kept at its original anchor.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- Lowering the rate of an exponential weight lowers a finite weighted sum. -/
lemma sum_exp_rate_mono {ι : Type*} (S : Finset ι) (g d : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hd : ∀ i, 0 ≤ d i) {a μ B : ℝ} (hle : a ≤ μ)
    (hB : ∑ i ∈ S, g i * Real.exp (μ * d i) ≤ B) : ∑ i ∈ S, g i * Real.exp (a * d i) ≤ B :=
  (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (hd i))) (hg i)).trans hB

lemma siteDistToCoarse_nonneg_sfb (L : ℕ) (x y : LatticeSite) : 0 ≤ siteDistToCoarse L x y :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma intDist_nonneg_sfb (a b : ℤ) : (0 : ℝ) ≤ ((|a| + |b| : ℤ) : ℝ) := by
  exact_mod_cast add_nonneg (abs_nonneg a) (abs_nonneg b)

/-- The same operator family with its decay rate `m_op` lowered to `a`. All kernels, and all other
constants, are unchanged. -/
def ScalarBlockOperatorFamily.withRate {prof : SmoothL5Profile1D} {L : ℕ}
    (fam : ScalarBlockOperatorFamily prof L) (a : ℝ) (ha : 0 < a) (hle : a ≤ fam.m_op) :
    ScalarBlockOperatorFamily prof L :=
  { fam with
    m_op := a
    hm_op := ha
    P_row_bounds := fun h =>
      ⟨fun x S => sum_exp_rate_mono S _ _ (fun _ => abs_nonneg _)
          (fun _ => siteDistToCoarse_nonneg_sfb L _ _) hle ((fam.P_row_bounds h).1 x S),
        fun x δ hδ S => sum_exp_rate_mono S _ _ (fun _ => abs_nonneg _)
          (fun _ => siteDistToCoarse_nonneg_sfb L _ _) hle ((fam.P_row_bounds h).2.1 x δ hδ S),
        fun x δ₁ h₁ δ₂ h₂ S => sum_exp_rate_mono S _ _ (fun _ => abs_nonneg _)
          (fun _ => siteDistToCoarse_nonneg_sfb L _ _) hle ((fam.P_row_bounds h).2.2 x δ₁ h₁ δ₂ h₂ S)⟩
    M_asym_bounds := fun h => by
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := fam.M_asym_bounds h
      exact ⟨fun e x S => sum_exp_rate_mono S _ _ (fun _ => abs_nonneg _)
          (fun _ => siteDistToCoarse_nonneg_sfb L _ _) hle (b1 e x S),
        fun e y S => sum_exp_rate_mono S _ _ (fun _ => abs_nonneg _)
          (fun _ => siteDistToCoarse_nonneg_sfb L _ _) hle (b2 e y S),
        fun e x δ hδ S => sum_exp_rate_mono S _ _ (fun _ => abs_nonneg _)
          (fun _ => siteDistToCoarse_nonneg_sfb L _ _) hle (b3 e x δ hδ S),
        fun e x δ₁ h₁ δ₂ h₂ S => sum_exp_rate_mono S _ _ (fun _ => abs_nonneg _)
          (fun _ => siteDistToCoarse_nonneg_sfb L _ _) hle (b4 e x δ₁ h₁ δ₂ h₂ S),
        fun w S => sum_exp_rate_mono S _ _ (fun _ => abs_nonneg _)
          (fun _ => intDist_nonneg_sfb _ _) hle (b5 w S),
        fun ez S => sum_exp_rate_mono S _ _ (fun _ => abs_nonneg _)
          (fun _ => intDist_nonneg_sfb _ _) hle (b6 ez S),
        fun sy S => sum_exp_rate_mono S _ _ (fun _ => abs_nonneg _)
          (fun _ => intDist_nonneg_sfb _ _) hle (b7 sy S)⟩
    history_diff_bounds := fun h hbar hh =>
      ⟨fun x S => sum_exp_rate_mono S _ _ (fun _ => abs_nonneg _)
          (fun _ => siteDistToCoarse_nonneg_sfb L _ _) hle ((fam.history_diff_bounds h hbar hh).1 x S),
        fun x S => sum_exp_rate_mono S _ _ (fun _ => abs_nonneg _)
          (fun _ => intDist_nonneg_sfb _ _) hle ((fam.history_diff_bounds h hbar hh).2 x S)⟩
    ell_moment := fun h j k S => sum_exp_rate_mono S _ _ (fun _ => abs_nonneg _)
      (fun _ => intDist_nonneg_sfb _ _) hle (fam.ell_moment h j k S)
    ell_history := fun h hbar hh j k S => sum_exp_rate_mono S _ _ (fun _ => abs_nonneg _)
      (fun _ => intDist_nonneg_sfb _ _) hle (fam.ell_history h hbar hh j k S)
    N_col_moment := fun h ez S => sum_exp_rate_mono S _ _ (fun _ => abs_nonneg _)
      (fun _ => intDist_nonneg_sfb _ _) hle (fam.N_col_moment h ez S)
    MN_history := fun h hbar hh => by
      obtain ⟨b1, b2, b3, b4⟩ := fam.MN_history h hbar hh
      exact ⟨fun e x S => sum_exp_rate_mono S _ _ (fun _ => abs_nonneg _)
          (fun _ => siteDistToCoarse_nonneg_sfb L _ _) hle (b1 e x S),
        fun e y S => sum_exp_rate_mono S _ _ (fun _ => abs_nonneg _)
          (fun _ => siteDistToCoarse_nonneg_sfb L _ _) hle (b2 e y S),
        fun sy S => sum_exp_rate_mono S _ _ (fun _ => abs_nonneg _)
          (fun _ => intDist_nonneg_sfb _ _) hle (b3 sy S),
        fun ez S => sum_exp_rate_mono S _ _ (fun _ => abs_nonneg _)
          (fun _ => intDist_nonneg_sfb _ _) hle (b4 ez S)⟩ }

/-- Quadratic packet weights increase with the rate. -/
lemma quadPacketWeight_mono_rate {σ τ : ℝ} (hle : σ ≤ τ) (rs : LatticeSite × LatticeSite) :
    quadPacketWeight σ rs ≤ quadPacketWeight τ rs := by
  have hpath : ∀ u : ℝ, 0 ≤ u → pathWeight σ u ≤ pathWeight τ u := fun u hu => by
    unfold pathWeight
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle hu)) (sq_nonneg _)
  have hlen : (0 : ℝ) ≤ 1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) := by
    have h0 : (0 : ℝ) ≤ ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) := by
      exact_mod_cast add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
        (abs_nonneg _)
    linarith
  unfold quadPacketWeight
  exact add_le_add (hpath _ hlen)
    (mul_le_mul_of_nonneg_left (hpath 3 (by norm_num)) (by positivity))

/-- The same quadratic list, read in the weighted norm of a smaller rate. -/
def FullQuadCoeffSpace.relax {σ τ : ℝ} (hle : σ ≤ τ) (c : FullQuadCoeffSpace τ) :
    FullQuadCoeffSpace σ where
  coeff := c.coeff
  summable := Summable.of_nonneg_of_le
    (fun rs => mul_nonneg (abs_nonneg _) (quadPacketWeight_pos σ rs).le)
    (fun rs => mul_le_mul_of_nonneg_left (quadPacketWeight_mono_rate hle rs) (abs_nonneg _)) c.summable

lemma FullQuadCoeffSpace.relax_norm_le {σ τ : ℝ} (hle : σ ≤ τ) (c : FullQuadCoeffSpace τ) :
    weightedL1Norm (c.relax hle) ≤ weightedL1Norm c :=
  (c.relax hle).summable.tsum_le_tsum
    (fun rs => mul_le_mul_of_nonneg_left (quadPacketWeight_mono_rate hle rs) (abs_nonneg _)) c.summable

/-- Scalar quadratic coefficients produced by integrating out one layer at history `h`, per color, with
all packets at the original anchor. With `I` the fine block over `0`, `q_i = Q(0, i)`, `p_i = P(i, 0)`,
`t = ∑ q_i C_ii`, `u = ∑ q_i p_i`, `a_i = ∑_j K_ij C_jj + q_i t`, `D_i = P_i ⊗ P_i - diag P_i`,
`r = -∑ q_i P_i`, `l_i = P_i + r` and `S_0 = ∑ q_i l_i ⊗ l_i`, the list is
`J/(4d) [∑ a_i D_i + (t - u) r ⊗ r + (2u - t) S_0]
  - W/(16d) [∑_{i, j} K_ij C_ij (P_i - P_j) ⊗ (P_i - P_j) + 2 ∑ q_i p_i (l_i ⊗ l_i + 2 r ⊗ l_i)]`. -/
noncomputable def S2_fresh_coeff (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (uu : LatticeSite × LatticeSite) : ℝ :=
  let I := blockAnchorSites L (0, 0)
  let q : LatticeSite → ℝ := fun i => blockAvgKernel smoothL5Profile1D L (0, 0) i
  let p : LatticeSite → ℝ := fun i => fam.P h i (0, 0)
  let t : ℝ := ∑ i ∈ I, q i * fam.C_ker h i i
  let u : ℝ := ∑ i ∈ I, q i * p i
  let a : LatticeSite → ℝ := fun i => (∑' j : LatticeSite, fam.K h i j * fam.C_ker h j j) + q i * t
  (lieCasimirSqNorm T / (4 * (M.dim : ℝ))) *
      ((∑ i ∈ I, a i * freshKD fam h i uu.1 uu.2) +
        (t - u) * (freshKr fam h uu.1 * freshKr fam h uu.2) +
        (2 * u - t) * freshKS fam h uu.1 uu.2) -
    (lieAnticommSqSum T / (16 * (M.dim : ℝ))) *
      ((∑ i ∈ I, ∑' j : LatticeSite, fam.K h i j * fam.C_ker h i j *
          ((fam.P h i uu.1 - fam.P h j uu.1) * (fam.P h i uu.2 - fam.P h j uu.2))) +
        2 * ∑ i ∈ I, q i * p i *
          (freshKrel fam h i uu.1 * freshKrel fam h i uu.2 +
            2 * (freshKr fam h uu.1 * freshKrel fam h i uu.2)))

/-- The facts about one operator family at one `L` that Section 4 uses: the history constant is small
at half the rate, and the linear substitutions act by their defining series and contract by `1/2`, on
quartic lists at a quarter of the rate `m_op` and on quadratic lists at a quarter of `m_op` (the half
rate of `fam.withRate (m_op / 2)`). -/
structure SectionFourRates {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : Prop where
  hist_small : fam.C_hist / ((fam.m_op / 2) ^ 2 * (L : ℝ)) ≤ 1 / 1350
  quartic_step : ∀ (h : ℕ) (O : LatticeSite)
    (c₁ c₂ : LatticeSite → FullPathCoeffSpace 4 (fam.m_op / 4)) (A_norm : ℝ),
    0 ≤ A_norm →
    (∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ o - c₂ o) ≤ A_norm) →
    (∀ u, (fullHigherSubstOp L 4 (fam.P h) O c₁).coeff u = fullHigherSubstCoeff L 4 (fam.P h) O c₁ u) ∧
    (∀ u, (fullHigherSubstOp L 4 (fam.P h) O c₂).coeff u = fullHigherSubstCoeff L 4 (fam.P h) O c₂ u) ∧
    weightedL1Norm (fullHigherSubstOp L 4 (fam.P h) O c₁ -
      fullHigherSubstOp L 4 (fam.P h) O c₂) ≤ (1 / 2 : ℝ) * A_norm
  quadratic_step : ∀ (h : ℕ) (O : LatticeSite)
    (c₁ c₂ : LatticeSite → FullQuadCoeffSpace (fam.m_op / 2 / 2)) (A2_norm : ℝ),
    0 ≤ A2_norm →
    (∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ o - c₂ o) ≤ A2_norm) →
    (∀ uu, (fullQuadSubstOp L (fam.P h) O c₁).coeff uu = fullQuadSubstCoeff L (fam.P h) O c₁ uu) ∧
    (∀ uu, (fullQuadSubstOp L (fam.P h) O c₂).coeff uu = fullQuadSubstCoeff L (fam.P h) O c₂ uu) ∧
    weightedL1Norm (fullQuadSubstOp L (fam.P h) O c₁ -
      fullQuadSubstOp L (fam.P h) O c₂) ≤ (1 / 2 : ℝ) * A2_norm
  affine_trace_zero : ∀ (h : ℕ) (O : LatticeSite)
    (c : LatticeSite → FullQuadCoeffSpace (fam.m_op / 2 / 2)),
    fullQuadRawAffineCoeff (fullQuadSubstOp L (fam.P h) O c) = 0

end PCMMassGap
