-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SimpleModelBasis
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.PhysicalProjTaylorAndKernel30B
public import PCMMassGap.Proofs.TorusPeriodizedOperators30B
public import PCMMassGap.Proofs.FullCoeffSpace30B
public import PCMMassGap.Proofs.SubstRawTraceAndBulkOrder2_30B
public import PCMMassGap.Proofs.WickContractionWinding30B
public import PCMMassGap.Proofs.Order2BulkSourceAndCommonL30B
public import PCMMassGap.Proofs.PhysicalOrder2DriftBridge30B
public import PCMMassGap.Proofs.CovarianceHistoryAndSourceEval30B
public import PCMMassGap.Proofs.FixedTagPartitionIdentity30B
public import PCMMassGap.Proofs.CalibrationDrift30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anchored Relative-Quartic Contraction Operator, Matrix-Square Schur Identity,
Haar–Casimir Anticommutator Cancellation & Direct Multi-Layer Gaussian Calibration Bridge

Formalizes four core Section 3–4 bridges (`v1.tex §§3–4`):

1. **Anchored Relative-Quartic Contraction Packet (`covDoubleDiff`, `anchoredQuarticPacket`,
   `fullQuadRawAffineCoeff_anchoredQuarticPacket`, `anchoredQuarticPacket_norm_le`,
   `anchoredQuarticPacket_hist_diff_le`):**
   - For an old relative quartic at fine anchor `o ∈ blockAnchorSites L O` with offsets
     `r₁, r₂, r₃, r₄`, builds the 16-term signed contraction packet
     `(z, w) ↦ D_h * substKerDiff (fam.P h) o r₃ (O + z) * substKerDiff (fam.P h) o r₄ (O + w)`
     in `FullQuadCoeffSpace (fam.m_op / 2)` where `D_h = C_h(o+r₁, o+r₂) - C_h(o, o+r₂) - C_h(o+r₁, o) + C_h(o, o)`.
   - Proves exact vanishing if any `r_i = (0, 0)`, exact raw affine readout
     `fullQuadRawAffineCoeff = D_h * (r₃ · r₄) / L²`, uniform bound
     `≤ 16 * quadWtExpConst fam.m_op * exp(2 * fam.m_op) * H * C₀² * pathWeight (fam.m_op / 2) (pathParam r)`,
     and exact `L^{-h}` history-difference bound for all `h ≤ hbar`.
2. **Exact Finite-Volume Matrix-Square Schur Physical Quartic Identity (`physical_quartic_schur_square_identity`):**
   - For arbitrary finite index sets `ι_f, ι_c`, symmetric `K`, `A = K + Qᵀ Q`, `A P = Qᵀ`,
     `K' = I - Q P`, `Q 1 = 1`, `P 1 = 1`, `K 1 = 0`, and skew-Hermitian matrix fields `X, V`
     (with `X = P V + Z`, `μ = Q X`, `R = V - μ`, `D = X² - P(V²)`, `S = Q(X²) - μ²`):
     `F_kin(X) + F_obs(V, X) - F_kin'(V) = (⟨D, A D⟩ + 2 ⟨R², S⟩ - ‖S‖²) / 8 + ⟨A Z, X³ - P(V³)⟩ / 6`
     (with NO commutativity assumption on the matrices!).
3. **Exact Pointwise & Summed Haar–Casimir Anticommutator Cancellation
   (`casimir_cubic_haar_anticomm_identity`, `haar_cubic_quad_anticomm_diff_identity`):**
   - Proves `frobInner T (T U² + U T U + U² T) / 6 + frobNormSq (matAd U T) / 24 = -(1 / 8) * frobNormSq (U T + T U)`
     for all skew-Hermitian `U, T`, and combines the diagonal Casimir+Haar term with the
     symmetric `A_ij C_ij` cross term (`∑_j A_ij C_ij = 1`) into the purely difference-based
     anticommutator quadratic `-(1 / 16) ∑_{i, j, a} A_ij C_ij ‖{Y_i - Y_j, T_a}‖²`.
4. **Direct Multi-Layer Gaussian Calibration Bridge (`drift_of_direct_multilayer_gauss_winding`):**
   - Combines `FixedTagPartitionIdentity30B.doubled_pinnedTorus_A_val_eq_multilayer_gauss`,
     `PhysicalOrder2DriftBridge30B.double_exp_winding_series_summable_and_le`, and
     `CalibrationDrift30B.driftExternalInputs_of_sublinearCalibration` to deduce
     `B.alpha_lim = -blockGamma M B.L` and `DriftExternalInputs M B PT` directly from the
     doubled multi-layer Gaussian expectation comparison without a second `log Z` expansion.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Anchored Relative-Quartic Contraction Packet (`D_h * p₃ * p₄`) -/

/-- Double difference of residual covariance at anchor `o` and offsets `r₁, r₂`. -/
public noncomputable def covDoubleDiff {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (o r₁ r₂ : LatticeSite) : ℝ :=
  fam.C_ker h (latAdd o r₁) (latAdd o r₂) - fam.C_ker h o (latAdd o r₂) -
    fam.C_ker h (latAdd o r₁) o + fam.C_ker h o o

private lemma weightedL1_ext_pms {ι : Type*} {w : ι → ℝ} {a b : WeightedL1 ι w}
    (h : ∀ r, a.coeff r = b.coeff r) : a = b := by
  cases a; cases b; congr 1; exact funext h

/-- Signed 16-term anchored relative-quartic contraction packet in `FullQuadCoeffSpace (fam.m_op / 2)`:
its coefficient at `(z, w)` is
`covDoubleDiff fam h o r₁ r₂ * substKerDiff (fam.P h) o r₃ (O + z) * substKerDiff (fam.P h) o r₄ (O + w)`. -/
public noncomputable def anchoredQuarticPacket {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (O o r₁ r₂ r₃ r₄ : LatticeSite) : FullQuadCoeffSpace (fam.m_op / 2) :=
  let hw_nn : ∀ rs, 0 ≤ quadPacketWeight (fam.m_op / 2) rs :=
    fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le
  let pkt : LatticeSite → LatticeSite → LatticeSite → LatticeSite → FullQuadCoeffSpace (fam.m_op / 2) :=
    fun x₁ x₂ y₁ y₂ => singleContrQuadPacket fam h O x₁ x₂ y₁ y₂
  let add := weightedL1Add hw_nn
  let sub := weightedL1Sub hw_nn
  let pair34 : LatticeSite → LatticeSite → FullQuadCoeffSpace (fam.m_op / 2) := fun x₁ x₂ =>
    add (sub (sub (pkt x₁ x₂ (latAdd o r₃) (latAdd o r₄)) (pkt x₁ x₂ o (latAdd o r₄)))
             (pkt x₁ x₂ (latAdd o r₃) o))
        (pkt x₁ x₂ o o)
  add (sub (sub (pair34 (latAdd o r₁) (latAdd o r₂)) (pair34 o (latAdd o r₂)))
           (pair34 (latAdd o r₁) o))
      (pair34 o o)

/-- Exact coefficient formula for `anchoredQuarticPacket`. -/
public lemma anchoredQuarticPacket_coeff {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (O o r₁ r₂ r₃ r₄ : LatticeSite) (uu : LatticeSite × LatticeSite) :
    (anchoredQuarticPacket fam h O o r₁ r₂ r₃ r₄).coeff uu =
      covDoubleDiff fam h o r₁ r₂ *
        substKerDiff (fam.P h) o r₃ (latAdd O uu.1) *
        substKerDiff (fam.P h) o r₄ (latAdd O uu.2) := by
  unfold anchoredQuarticPacket covDoubleDiff substKerDiff
  simp only [weightedL1Add, weightedL1Sub, weightedL1Neg, singleContrQuadPacket, latAdd]
  ring

/-- Exact vanishing of `anchoredQuarticPacket` whenever any offset `r_i = (0, 0)`. -/
public lemma anchoredQuarticPacket_zero_offset {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (O o r₁ r₂ r₃ r₄ : LatticeSite)
    (h0 : r₁ = (0, 0) ∨ r₂ = (0, 0) ∨ r₃ = (0, 0) ∨ r₄ = (0, 0)) :
    anchoredQuarticPacket fam h O o r₁ r₂ r₃ r₄ = weightedL1Zero := by
  apply weightedL1_ext_pms
  intro uu
  rw [anchoredQuarticPacket_coeff]
  change _ = (0 : ℝ)
  rcases h0 with rfl | rfl | rfl | rfl <;>
    simp [covDoubleDiff, substKerDiff, latAdd]

private lemma tsum_prod_mul_eq_pms {f g : LatticeSite → ℝ}
    (hf : Summable (fun u => |f u|)) (hg : Summable (fun v => |g v|)) :
    Summable (fun uv : LatticeSite × LatticeSite => f uv.1 * g uv.2) ∧
    (∑' uv : LatticeSite × LatticeSite, f uv.1 * g uv.2) = (∑' u, f u) * (∑' v, g v) := by
  have habs : Summable (fun uv : LatticeSite × LatticeSite => |f uv.1 * g uv.2|) :=
    (hf.mul_of_nonneg hg (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).congr
      fun uv => (abs_mul _ _).symm
  have hs : Summable (fun uv : LatticeSite × LatticeSite => f uv.1 * g uv.2) := Summable.of_abs habs
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod' (fun u => (Summable.of_abs hg).mul_left (f u))]
  simp_rw [tsum_mul_left]
  exact tsum_mul_right

/-- **Exact Raw Affine Readout of `anchoredQuarticPacket`:**
`fullQuadRawAffineCoeff (anchoredQuarticPacket fam h O o r₁ r₂ r₃ r₄) = covDoubleDiff fam h o r₁ r₂ * (r₃ · r₄) / L²`
(the two `P` rows collapse completely by `substKerDiff_first_moment`!). -/
public theorem fullQuadRawAffineCoeff_anchoredQuarticPacket {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (O o r₁ r₂ r₃ r₄ : LatticeSite) :
    fullQuadRawAffineCoeff (anchoredQuarticPacket fam h O o r₁ r₂ r₃ r₄) =
      covDoubleDiff fam h o r₁ r₂ * ((r₃.1 * r₄.1 + r₃.2 * r₄.2 : ℤ) : ℝ) / (L : ℝ) ^ 2 := by
  have hm3 := substKerDiff_first_moment hL fam h o r₃ O
  have hm4 := substKerDiff_first_moment hL fam h o r₄ O
  obtain ⟨h1_s, h1_eq'⟩ := tsum_prod_mul_eq_pms hm3.1.2.1 hm4.1.2.1
  obtain ⟨h2_s, h2_eq'⟩ := tsum_prod_mul_eq_pms hm3.1.2.2 hm4.1.2.2
  rw [hm3.2.2.1, hm4.2.2.1] at h1_eq'
  rw [hm3.2.2.2, hm4.2.2.2] at h2_eq'
  unfold fullQuadRawAffineCoeff
  have hrew : (fun uu : LatticeSite × LatticeSite =>
      (anchoredQuarticPacket fam h O o r₁ r₂ r₃ r₄).coeff uu *
        ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ)) =
      fun uu => covDoubleDiff fam h o r₁ r₂ *
        ((substKerDiff (fam.P h) o r₃ (latAdd O uu.1) * (uu.1.1 : ℝ)) *
         (substKerDiff (fam.P h) o r₄ (latAdd O uu.2) * (uu.2.1 : ℝ)) +
         (substKerDiff (fam.P h) o r₃ (latAdd O uu.1) * (uu.1.2 : ℝ)) *
         (substKerDiff (fam.P h) o r₄ (latAdd O uu.2) * (uu.2.2 : ℝ))) := by
    ext uu
    rw [anchoredQuarticPacket_coeff]
    push_cast
    ring
  rw [hrew, tsum_mul_left, h1_s.tsum_add h2_s, h1_eq', h2_eq']
  push_cast
  ring

/-- Coarse-distance bound for `o ∈ blockAnchorSites L O` and arbitrary offset `r`:
`siteDistToCoarse L (latAdd o r) O ≤ 1 + latDist (0, 0) r / (L : ℝ)`. -/
public lemma siteDistToCoarse_anchor_offset_le {L : ℕ} (hL : 1 ≤ L) {O o : LatticeSite}
    (ho : o ∈ blockAnchorSites L O) (r : LatticeSite) :
    siteDistToCoarse L (latAdd o r) O ≤ 1 + latDist (0, 0) r / (L : ℝ) := by
  obtain ⟨h1l, h1u, h2l, h2u⟩ := mem_blockAnchorSites ho
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hcoord : ∀ (oi Oi ri : ℤ), (L : ℤ) * Oi ≤ oi → oi < (L : ℤ) * (Oi + 1) →
      |(((oi + ri : ℤ) : ℝ) - blockCenterOffset L) / (L : ℝ) - (Oi : ℝ)| ≤
        (1 / 2 : ℝ) + ((|ri| : ℤ) : ℝ) / (L : ℝ) := by
    intro oi Oi ri hlo hhi
    have hlo_r : (L : ℝ) * (Oi : ℝ) ≤ (oi : ℝ) := by exact_mod_cast hlo
    have hhi_r : (oi : ℝ) ≤ (L : ℝ) * (Oi : ℝ) + (L : ℝ) - 1 := by
      have : oi ≤ (L : ℤ) * Oi + (L : ℤ) - 1 := by linarith
      exact_mod_cast this
    have hrew : (((oi + ri : ℤ) : ℝ) - blockCenterOffset L) / (L : ℝ) - (Oi : ℝ) =
        ((oi : ℝ) - (L : ℝ) * (Oi : ℝ) - ((L : ℝ) - 1) / 2) / (L : ℝ) + (ri : ℝ) / (L : ℝ) := by
      unfold blockCenterOffset; push_cast; field_simp [hLr.ne']; ring
    rw [hrew]
    have htri := abs_add_le
      (((oi : ℝ) - (L : ℝ) * (Oi : ℝ) - ((L : ℝ) - 1) / 2) / (L : ℝ))
      ((ri : ℝ) / (L : ℝ))
    have hbase : |((oi : ℝ) - (L : ℝ) * (Oi : ℝ) - ((L : ℝ) - 1) / 2) / (L : ℝ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hLr, div_le_iff₀ hLr, abs_le]
      constructor <;> linarith
    have hri : |(ri : ℝ) / (L : ℝ)| = ((|ri| : ℤ) : ℝ) / (L : ℝ) := by
      rw [abs_div, abs_of_pos hLr, Int.cast_abs]
    linarith
  have hc1 := hcoord o.1 O.1 r.1 h1l h1u
  have hc2 := hcoord o.2 O.2 r.2 h2l h2u
  push_cast at hc1 hc2
  rw [← Int.cast_abs (a := r.1)] at hc1
  rw [← Int.cast_abs (a := r.2)] at hc2
  unfold siteDistToCoarse latAdd latDist
  simp only [zero_sub, abs_neg]
  push_cast
  rw [← Int.cast_abs (a := r.1), ← Int.cast_abs (a := r.2)]
  have hdiv : (((|r.1| : ℤ) : ℝ) + ((|r.2| : ℤ) : ℝ)) / (L : ℝ) =
      ((|r.1| : ℤ) : ℝ) / (L : ℝ) + ((|r.2| : ℤ) : ℝ) / (L : ℝ) := add_div _ _ _
  linarith

private lemma exp_coarse_pair_le_pathWeight {L : ℕ} (hL : 2 ≤ L) {μ : ℝ} (hμ : 0 < μ)
    {O o : LatticeSite} (ho : o ∈ blockAnchorSites L O)
    (r : Fin 4 → LatticeSite) (y₃ y₄ : LatticeSite)
    (hy₃ : y₃ = latAdd o (r 2) ∨ y₃ = o) (hy₄ : y₄ = latAdd o (r 3) ∨ y₄ = o) :
    Real.exp (μ * (siteDistToCoarse L y₃ O + siteDistToCoarse L y₄ O)) ≤
      Real.exp (2 * μ) * pathWeight (μ / 2) (pathParam r) := by
  have hL1 : 1 ≤ L := by omega
  have hLr : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hd3 : siteDistToCoarse L y₃ O ≤ 1 + latDist (0, 0) (r 2) / (L : ℝ) := by
    rcases hy₃ with hy₃ | hy₃
    · rw [hy₃]; exact siteDistToCoarse_anchor_offset_le hL1 ho (r 2)
    · rw [hy₃]
      have h0 := siteDistToCoarse_anchor_offset_le hL1 ho (0, 0)
      have h0eq : latAdd o (0, 0) = o := by cases o; simp [latAdd]
      have hd0 : latDist (0, 0) (0, 0) = 0 := by simp [latDist]
      rw [h0eq, hd0, zero_div, add_zero] at h0
      have hnn : 0 ≤ latDist (0, 0) (r 2) / (L : ℝ) := div_nonneg (by unfold latDist; positivity) hLr_pos.le
      linarith
  have hd4 : siteDistToCoarse L y₄ O ≤ 1 + latDist (0, 0) (r 3) / (L : ℝ) := by
    rcases hy₄ with hy₄ | hy₄
    · rw [hy₄]; exact siteDistToCoarse_anchor_offset_le hL1 ho (r 3)
    · rw [hy₄]
      have h0 := siteDistToCoarse_anchor_offset_le hL1 ho (0, 0)
      have h0eq : latAdd o (0, 0) = o := by cases o; simp [latAdd]
      have hd0 : latDist (0, 0) (0, 0) = 0 := by simp [latDist]
      rw [h0eq, hd0, zero_div, add_zero] at h0
      have hnn : 0 ≤ latDist (0, 0) (r 3) / (L : ℝ) := div_nonneg (by unfold latDist; positivity) hLr_pos.le
      linarith
  have hS_le : latDist (0, 0) (r 2) + latDist (0, 0) (r 3) ≤ pathParam r := by
    unfold pathParam latDist
    simp only [zero_sub, abs_neg]
    rw [Fin.sum_univ_four]
    have h0 : (0 : ℝ) ≤ ((|(r 0).1| + |(r 0).2| : ℤ) : ℝ) := by positivity
    have h1 : (0 : ℝ) ≤ ((|(r 1).1| + |(r 1).2| : ℤ) : ℝ) := by positivity
    linarith
  have hp_nn : 0 ≤ pathParam r := by
    unfold pathParam
    have : (0 : ℝ) ≤ ∑ i : Fin 4, ((|(r i).1| + |(r i).2| : ℤ) : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hdiv2 : (latDist (0, 0) (r 2) + latDist (0, 0) (r 3)) / (L : ℝ) ≤ pathParam r / 2 := by
    calc (latDist (0, 0) (r 2) + latDist (0, 0) (r 3)) / (L : ℝ)
        ≤ pathParam r / (L : ℝ) := div_le_div_of_nonneg_right hS_le hLr_pos.le
      _ ≤ pathParam r / 2 := div_le_div_of_nonneg_left hp_nn (by norm_num) hLr
  have hexp_le : Real.exp (μ * (siteDistToCoarse L y₃ O + siteDistToCoarse L y₄ O)) ≤
      Real.exp (2 * μ) * Real.exp ((μ / 2) * pathParam r) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsum_d : siteDistToCoarse L y₃ O + siteDistToCoarse L y₄ O ≤ 2 + pathParam r / 2 := by
      have hadd := add_div (latDist (0, 0) (r 2)) (latDist (0, 0) (r 3)) (L : ℝ)
      linarith
    nlinarith [hμ, hsum_d]
  have hpw_ge : Real.exp ((μ / 2) * pathParam r) ≤ pathWeight (μ / 2) (pathParam r) := by
    unfold pathWeight
    have h1 : (1 : ℝ) ≤ (1 + pathParam r) ^ 2 := by nlinarith
    exact le_mul_of_one_le_right (Real.exp_pos _).le h1
  exact hexp_le.trans (mul_le_mul_of_nonneg_left hpw_ge (Real.exp_pos _).le)

/-- **Uniform Norm Bound for `anchoredQuarticPacket` Paid by `pathWeight (fam.m_op / 2) (pathParam r)`:**
for EVERY `L ≥ 6`, `fam`, `h`, `o ∈ blockAnchorSites L O`, and `r : Fin 4 → LatticeSite`:
`weightedL1Norm (anchoredQuarticPacket fam h O o (r 0) (r 1) (r 2) (r 3)) ≤ 16 * quadWtExpConst fam.m_op * exp(2 * fam.m_op) * covEnvConst fam * fam.C0² * pathWeight (fam.m_op / 2) (pathParam r)`! -/
public theorem anchoredQuarticPacket_norm_le {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    {O o : LatticeSite} (ho : o ∈ blockAnchorSites L O) (r : Fin 4 → LatticeSite) :
    weightedL1Norm (anchoredQuarticPacket fam h O o (r 0) (r 1) (r 2) (r 3)) ≤
      16 * quadWtExpConst fam.m_op * Real.exp (2 * fam.m_op) *
        covEnvConst fam * fam.C0 ^ 2 * pathWeight (fam.m_op / 2) (pathParam r) := by
  let hw_nn : ∀ rs, 0 ≤ quadPacketWeight (fam.m_op / 2) rs :=
    fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le
  let B : ℝ := quadWtExpConst fam.m_op * Real.exp (2 * fam.m_op) *
    covEnvConst fam * fam.C0 ^ 2 * pathWeight (fam.m_op / 2) (pathParam r)
  have hsingle : ∀ (x₁ x₂ y₃ y₄ : LatticeSite),
      (y₃ = latAdd o (r 2) ∨ y₃ = o) → (y₄ = latAdd o (r 3) ∨ y₄ = o) →
      weightedL1Norm (singleContrQuadPacket fam h O x₁ x₂ y₃ y₄) ≤ B := by
    intro x₁ x₂ y₃ y₄ hy₃ hy₄
    have h1 := singleContrQuadPacket_norm_le fam h O x₁ x₂ y₃ y₄
    have h2 := exp_coarse_pair_le_pathWeight (by omega : 2 ≤ L) fam.hm_op ho r y₃ y₄ hy₃ hy₄
    have hq_nn : 0 ≤ quadWtExpConst fam.m_op := quadWtExpConst_nonneg fam.hm_op
    have hH_nn : 0 ≤ covEnvConst fam := covEnvConst_nonneg fam
    calc weightedL1Norm (singleContrQuadPacket fam h O x₁ x₂ y₃ y₄)
        ≤ quadWtExpConst fam.m_op *
            (Real.exp (2 * fam.m_op) * pathWeight (fam.m_op / 2) (pathParam r)) *
            covEnvConst fam * fam.C0 ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left h2 hq_nn
          have hmul2 := mul_le_mul_of_nonneg_right hmul (mul_nonneg hH_nn (sq_nonneg fam.C0))
          linarith [show quadWtExpConst fam.m_op * Real.exp (fam.m_op * (siteDistToCoarse L y₃ O + siteDistToCoarse L y₄ O)) * covEnvConst fam * fam.C0 ^ 2 =
              (quadWtExpConst fam.m_op * Real.exp (fam.m_op * (siteDistToCoarse L y₃ O + siteDistToCoarse L y₄ O))) * (covEnvConst fam * fam.C0 ^ 2) by ring,
            show quadWtExpConst fam.m_op * (Real.exp (2 * fam.m_op) * pathWeight (fam.m_op / 2) (pathParam r)) * covEnvConst fam * fam.C0 ^ 2 =
              (quadWtExpConst fam.m_op * (Real.exp (2 * fam.m_op) * pathWeight (fam.m_op / 2) (pathParam r))) * (covEnvConst fam * fam.C0 ^ 2) by ring]
      _ = B := by dsimp only [B]; ring
  have hsub_le : ∀ a b : FullQuadCoeffSpace (fam.m_op / 2),
      weightedL1Norm (weightedL1Sub hw_nn a b) ≤ weightedL1Norm a + weightedL1Norm b := fun a b => by
    unfold weightedL1Sub
    simpa only [weightedL1Norm_neg] using weightedL1Norm_add_le hw_nn a (weightedL1Neg b)
  let pair34 : LatticeSite → LatticeSite → FullQuadCoeffSpace (fam.m_op / 2) := fun x₁ x₂ =>
    weightedL1Add hw_nn
      (weightedL1Sub hw_nn
        (weightedL1Sub hw_nn
          (singleContrQuadPacket fam h O x₁ x₂ (latAdd o (r 2)) (latAdd o (r 3)))
          (singleContrQuadPacket fam h O x₁ x₂ o (latAdd o (r 3))))
        (singleContrQuadPacket fam h O x₁ x₂ (latAdd o (r 2)) o))
      (singleContrQuadPacket fam h O x₁ x₂ o o)
  have hpair4 : ∀ x₁ x₂ : LatticeSite, weightedL1Norm (pair34 x₁ x₂) ≤ 4 * B := by
    intro x₁ x₂
    have t1 := weightedL1Norm_add_le hw_nn
      (weightedL1Sub hw_nn
        (weightedL1Sub hw_nn
          (singleContrQuadPacket fam h O x₁ x₂ (latAdd o (r 2)) (latAdd o (r 3)))
          (singleContrQuadPacket fam h O x₁ x₂ o (latAdd o (r 3))))
        (singleContrQuadPacket fam h O x₁ x₂ (latAdd o (r 2)) o))
      (singleContrQuadPacket fam h O x₁ x₂ o o)
    have t2 := hsub_le
      (weightedL1Sub hw_nn
        (singleContrQuadPacket fam h O x₁ x₂ (latAdd o (r 2)) (latAdd o (r 3)))
        (singleContrQuadPacket fam h O x₁ x₂ o (latAdd o (r 3))))
      (singleContrQuadPacket fam h O x₁ x₂ (latAdd o (r 2)) o)
    have t3 := hsub_le
      (singleContrQuadPacket fam h O x₁ x₂ (latAdd o (r 2)) (latAdd o (r 3)))
      (singleContrQuadPacket fam h O x₁ x₂ o (latAdd o (r 3)))
    dsimp only [pair34]
    linarith [hsingle x₁ x₂ (latAdd o (r 2)) (latAdd o (r 3)) (Or.inl rfl) (Or.inl rfl),
      hsingle x₁ x₂ o (latAdd o (r 3)) (Or.inr rfl) (Or.inl rfl),
      hsingle x₁ x₂ (latAdd o (r 2)) o (Or.inl rfl) (Or.inr rfl),
      hsingle x₁ x₂ o o (Or.inr rfl) (Or.inr rfl)]
  have h_eq_p : anchoredQuarticPacket fam h O o (r 0) (r 1) (r 2) (r 3) =
      weightedL1Add hw_nn
        (weightedL1Sub hw_nn
          (weightedL1Sub hw_nn (pair34 (latAdd o (r 0)) (latAdd o (r 1))) (pair34 o (latAdd o (r 1))))
          (pair34 (latAdd o (r 0)) o))
        (pair34 o o) := rfl
  rw [h_eq_p]
  have u1 := weightedL1Norm_add_le hw_nn
    (weightedL1Sub hw_nn
      (weightedL1Sub hw_nn (pair34 (latAdd o (r 0)) (latAdd o (r 1))) (pair34 o (latAdd o (r 1))))
      (pair34 (latAdd o (r 0)) o))
    (pair34 o o)
  have u2 := hsub_le
    (weightedL1Sub hw_nn (pair34 (latAdd o (r 0)) (latAdd o (r 1))) (pair34 o (latAdd o (r 1))))
    (pair34 (latAdd o (r 0)) o)
  have u3 := hsub_le (pair34 (latAdd o (r 0)) (latAdd o (r 1))) (pair34 o (latAdd o (r 1)))
  have p1 := hpair4 (latAdd o (r 0)) (latAdd o (r 1))
  have p2 := hpair4 o (latAdd o (r 1))
  have p3 := hpair4 (latAdd o (r 0)) o
  have p4 := hpair4 o o
  linarith [show 16 * quadWtExpConst fam.m_op * Real.exp (2 * fam.m_op) * covEnvConst fam * fam.C0 ^ 2 *
      pathWeight (fam.m_op / 2) (pathParam r) = 16 * B by dsimp only [B]; ring]

/-- **Exact `L^{-h}` History-Difference Bound for `anchoredQuarticPacket`:**
for EVERY `L ≥ 6`, `fam`, `h ≤ hbar`, `o ∈ blockAnchorSites L O`, and `r : Fin 4 → LatticeSite`:
`weightedL1Norm (pkt hbar - pkt h) ≤ 16 * quadWtExpConst fam.m_op * exp(2 * fam.m_op) * (H² C₀² + 2 H C₀) * C_hist * L^{-h} * pathWeight (fam.m_op / 2) (pathParam r)`! -/
public theorem anchoredQuarticPacket_hist_diff_le {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h hbar : ℕ) (hh : h ≤ hbar)
    {O o : LatticeSite} (ho : o ∈ blockAnchorSites L O) (r : Fin 4 → LatticeSite) :
    let hw_nn : ∀ rs, 0 ≤ quadPacketWeight (fam.m_op / 2) rs :=
      fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le
    weightedL1Norm (weightedL1Sub hw_nn
      (anchoredQuarticPacket fam hbar O o (r 0) (r 1) (r 2) (r 3))
      (anchoredQuarticPacket fam h O o (r 0) (r 1) (r 2) (r 3))) ≤
      16 * quadWtExpConst fam.m_op * Real.exp (2 * fam.m_op) *
        ((covEnvConst fam) ^ 2 * fam.C0 ^ 2 + 2 * covEnvConst fam * fam.C0) *
        fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * pathWeight (fam.m_op / 2) (pathParam r) := by
  intro hw_nn
  let H := covEnvConst fam
  have hH_nn : 0 ≤ H := covEnvConst_nonneg fam
  have hChist_nn : 0 ≤ fam.C_hist := fam.hC_hist
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let B : ℝ := quadWtExpConst fam.m_op * Real.exp (2 * fam.m_op) *
    (H ^ 2 * fam.C0 ^ 2 + 2 * H * fam.C0) * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) *
    pathWeight (fam.m_op / 2) (pathParam r)
  let diff1 : LatticeSite → LatticeSite → LatticeSite → LatticeSite → FullQuadCoeffSpace (fam.m_op / 2) :=
    fun x₁ x₂ y₃ y₄ => weightedL1Sub hw_nn
      (singleContrQuadPacket fam hbar O x₁ x₂ y₃ y₄)
      (singleContrQuadPacket fam h O x₁ x₂ y₃ y₄)
  have hsingle : ∀ (x₁ x₂ y₃ y₄ : LatticeSite),
      (y₃ = latAdd o (r 2) ∨ y₃ = o) → (y₄ = latAdd o (r 3) ∨ y₄ = o) →
      weightedL1Norm (diff1 x₁ x₂ y₃ y₄) ≤ B := by
    intro x₁ x₂ y₃ y₄ hy₃ hy₄
    have h1 := singleContrQuadPacket_hist_diff_le hL fam h hbar hh O x₁ x₂ y₃ y₄
    have h2 := exp_coarse_pair_le_pathWeight (by omega : 2 ≤ L) fam.hm_op ho r y₃ y₄ hy₃ hy₄
    have hq_nn : 0 ≤ quadWtExpConst fam.m_op := quadWtExpConst_nonneg fam.hm_op
    have hrest_nn : 0 ≤ (H ^ 2 * fam.C0 ^ 2 + 2 * H * fam.C0) * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := by
      have := fam.hC0; positivity
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hq_nn) hrest_nn
    dsimp only [diff1, B]
    have hlhs : quadWtExpConst fam.m_op * Real.exp (fam.m_op * (siteDistToCoarse L y₃ O + siteDistToCoarse L y₄ O)) *
        (H ^ 2 * fam.C0 ^ 2 + 2 * H * fam.C0) * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) =
        (quadWtExpConst fam.m_op * Real.exp (fam.m_op * (siteDistToCoarse L y₃ O + siteDistToCoarse L y₄ O))) *
        ((H ^ 2 * fam.C0 ^ 2 + 2 * H * fam.C0) * fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) := by ring
    have hrhs : (quadWtExpConst fam.m_op * (Real.exp (2 * fam.m_op) * pathWeight (fam.m_op / 2) (pathParam r))) *
        ((H ^ 2 * fam.C0 ^ 2 + 2 * H * fam.C0) * fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) =
        quadWtExpConst fam.m_op * Real.exp (2 * fam.m_op) * (H ^ 2 * fam.C0 ^ 2 + 2 * H * fam.C0) *
        fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * pathWeight (fam.m_op / 2) (pathParam r) := by ring
    dsimp only [H] at h1 hlhs hrhs hmul ⊢
    linarith
  let pairDiff : LatticeSite → LatticeSite → FullQuadCoeffSpace (fam.m_op / 2) := fun x₁ x₂ =>
    weightedL1Add hw_nn
      (weightedL1Sub hw_nn
        (weightedL1Sub hw_nn (diff1 x₁ x₂ (latAdd o (r 2)) (latAdd o (r 3)))
          (diff1 x₁ x₂ o (latAdd o (r 3))))
        (diff1 x₁ x₂ (latAdd o (r 2)) o))
      (diff1 x₁ x₂ o o)
  have heq_sub : weightedL1Sub hw_nn
      (anchoredQuarticPacket fam hbar O o (r 0) (r 1) (r 2) (r 3))
      (anchoredQuarticPacket fam h O o (r 0) (r 1) (r 2) (r 3)) =
      weightedL1Add hw_nn
        (weightedL1Sub hw_nn
          (weightedL1Sub hw_nn (pairDiff (latAdd o (r 0)) (latAdd o (r 1)))
            (pairDiff o (latAdd o (r 1))))
          (pairDiff (latAdd o (r 0)) o))
        (pairDiff o o) := by
    apply weightedL1_ext_pms
    intro uu
    simp only [anchoredQuarticPacket, pairDiff, diff1, weightedL1Add, weightedL1Sub, weightedL1Neg]
    ring
  rw [heq_sub]
  have hsub_le : ∀ a b : FullQuadCoeffSpace (fam.m_op / 2),
      weightedL1Norm (weightedL1Sub hw_nn a b) ≤ weightedL1Norm a + weightedL1Norm b := fun a b => by
    unfold weightedL1Sub
    simpa only [weightedL1Norm_neg] using weightedL1Norm_add_le hw_nn a (weightedL1Neg b)
  have hpair4 : ∀ x₁ x₂ : LatticeSite, weightedL1Norm (pairDiff x₁ x₂) ≤ 4 * B := by
    intro x₁ x₂
    have t1 := weightedL1Norm_add_le hw_nn
      (weightedL1Sub hw_nn
        (weightedL1Sub hw_nn (diff1 x₁ x₂ (latAdd o (r 2)) (latAdd o (r 3)))
          (diff1 x₁ x₂ o (latAdd o (r 3))))
        (diff1 x₁ x₂ (latAdd o (r 2)) o))
      (diff1 x₁ x₂ o o)
    have t2 := hsub_le
      (weightedL1Sub hw_nn (diff1 x₁ x₂ (latAdd o (r 2)) (latAdd o (r 3)))
        (diff1 x₁ x₂ o (latAdd o (r 3))))
      (diff1 x₁ x₂ (latAdd o (r 2)) o)
    have t3 := hsub_le (diff1 x₁ x₂ (latAdd o (r 2)) (latAdd o (r 3)))
      (diff1 x₁ x₂ o (latAdd o (r 3)))
    dsimp only [pairDiff]
    linarith [hsingle x₁ x₂ (latAdd o (r 2)) (latAdd o (r 3)) (Or.inl rfl) (Or.inl rfl),
      hsingle x₁ x₂ o (latAdd o (r 3)) (Or.inr rfl) (Or.inl rfl),
      hsingle x₁ x₂ (latAdd o (r 2)) o (Or.inl rfl) (Or.inr rfl),
      hsingle x₁ x₂ o o (Or.inr rfl) (Or.inr rfl)]
  have u1 := weightedL1Norm_add_le hw_nn
    (weightedL1Sub hw_nn
      (weightedL1Sub hw_nn (pairDiff (latAdd o (r 0)) (latAdd o (r 1)))
        (pairDiff o (latAdd o (r 1))))
      (pairDiff (latAdd o (r 0)) o))
    (pairDiff o o)
  have u2 := hsub_le
    (weightedL1Sub hw_nn (pairDiff (latAdd o (r 0)) (latAdd o (r 1)))
      (pairDiff o (latAdd o (r 1))))
    (pairDiff (latAdd o (r 0)) o)
  have u3 := hsub_le (pairDiff (latAdd o (r 0)) (latAdd o (r 1))) (pairDiff o (latAdd o (r 1)))
  linarith [hpair4 (latAdd o (r 0)) (latAdd o (r 1)), hpair4 o (latAdd o (r 1)),
    hpair4 (latAdd o (r 0)) o, hpair4 o o,
    show 16 * quadWtExpConst fam.m_op * Real.exp (2 * fam.m_op) *
      (H ^ 2 * fam.C0 ^ 2 + 2 * H * fam.C0) * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) *
      pathWeight (fam.m_op / 2) (pathParam r) = 16 * B by dsimp only [B]; ring]

/-! ### 2. Exact Matrix-Square Schur Identity & Haar–Casimir Anticommutator Cancellation -/

private lemma frobInner_add_left_pms {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  unfold frobInner; rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

private lemma frobInner_add_right_pms {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

private lemma frobInner_sub_left_pms {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  unfold frobInner; rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

private lemma frobInner_sub_right_pms {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  unfold frobInner; rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

private lemma frobInner_smul_left_pms {N : ℕ} (r : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner ((r : ℂ) • A) B = r * frobInner A B := by
  unfold frobInner
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma frobInner_smul_right_pms {N : ℕ} (r : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A ((r : ℂ) • B) = r * frobInner A B := by
  unfold frobInner
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma frobInner_sum_left_pms {ι : Type*} {N : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (∑ i ∈ s, f i) B = ∑ i ∈ s, frobInner (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold frobInner; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_left_pms, ih]

private lemma frobInner_sum_right_pms {ι : Type*} {N : ℕ} (s : Finset ι)
    (A : Matrix (Fin N) (Fin N) ℂ) (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (∑ i ∈ s, f i) = ∑ i ∈ s, frobInner A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold frobInner; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_right_pms, ih]

private lemma frobInner_symm_pms {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  have h1 : ((Bᴴ * A)ᴴ).trace = starRingEnd ℂ ((Bᴴ * A).trace) := Matrix.trace_conjTranspose _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h1
  have h2 := congrArg Complex.re h1
  simpa using h2

/-- **Exact Pointwise Casimir–Cubic–Haar Anticommutator Identity:**
for ANY two skew-Hermitian matrices `U, T : Matrix (Fin N) (Fin N) ℂ` (`Uᴴ = -U`, `Tᴴ = -T`),
`frobInner T (T * U² + U * T * U + U² * T) / 6 + frobNormSq (matAd U T) / 24 = -(1 / 8) * frobNormSq (U * T + T * U)`! -/
public theorem casimir_cubic_haar_anticomm_identity {N : ℕ}
    (U T : Matrix (Fin N) (Fin N) ℂ) (hU : Uᴴ = -U) (hT : Tᴴ = -T) :
    frobInner T (T * U ^ 2 + U * T * U + U ^ 2 * T) / 6 +
      frobNormSq (matAd U T) / 24 =
      -(1 / 8 : ℝ) * frobNormSq (U * T + T * U) := by
  let b : ℝ := ((T ^ 2 * U ^ 2).trace).re
  let t : ℝ := ((T * U * T * U).trace).re
  have htr1 : ((T * (T * U ^ 2)).trace).re = b := by
    dsimp only [b]; rw [← Matrix.mul_assoc, ← sq]
  have htr2 : ((T * (U * T * U)).trace).re = t := by
    dsimp only [t]; simp only [Matrix.mul_assoc]
  have htr3 : ((T * (U ^ 2 * T)).trace).re = b := by
    dsimp only [b]; rw [Matrix.trace_mul_comm T (U ^ 2 * T), Matrix.mul_assoc, ← sq, Matrix.trace_mul_comm]
  have htr4 : ((U * T * (T * U)).trace).re = b := by
    dsimp only [b]
    have h1 : (U * T * (T * U)).trace = (T * (T * U) * U).trace := by
      rw [Matrix.mul_assoc U T (T * U), Matrix.trace_mul_comm U (T * (T * U))]
    have h2 : T * (T * U) * U = T ^ 2 * U ^ 2 := by rw [sq T, sq U]; simp only [Matrix.mul_assoc]
    rw [h1, h2]
  have htr5 : ((U * T * (U * T)).trace).re = t := by
    dsimp only [t]
    have h1 : (U * T * (U * T)).trace = (T * (U * T) * U).trace := by
      rw [Matrix.mul_assoc U T (U * T), Matrix.trace_mul_comm U (T * (U * T))]
    have h2 : T * (U * T) * U = T * U * T * U := by simp only [Matrix.mul_assoc]
    rw [h1, h2]
  have htr6 : ((T * U * (U * T)).trace).re = b := by
    rw [Matrix.trace_mul_comm (T * U) (U * T)]
    exact htr4
  have hcubic : frobInner T (T * U ^ 2 + U * T * U + U ^ 2 * T) = -2 * b - t := by
    unfold frobInner
    rw [hT, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_neg,
      Matrix.trace_add, Matrix.trace_add, Complex.neg_re, Complex.add_re, Complex.add_re,
      htr1, htr2, htr3]
    ring
  have htr2' : ((T * U * (T * U)).trace).re = t := by
    dsimp only [t]; simp only [Matrix.mul_assoc]
  have hcomm : frobNormSq (matAd U T) = 2 * b - 2 * t := by
    unfold frobNormSq frobInner matAd
    have hct : (U * T - T * U)ᴴ = T * U - U * T := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hU, hT, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [hct, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Complex.sub_re, Complex.sub_re, Complex.sub_re, htr6, htr2', htr5, htr4]
    ring
  have hanti : frobNormSq (U * T + T * U) = 2 * b + 2 * t := by
    unfold frobNormSq frobInner
    have hct : (U * T + T * U)ᴴ = T * U + U * T := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hU, hT, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [hct, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re, Complex.add_re, htr6, htr2', htr5, htr4]
    ring
  rw [hcubic, hcomm, hanti]
  ring

/-- **Summed Haar–Casimir + `A_ij C_ij` Difference Anticommutator Identity:**
for ANY finite site set `ι`, symmetric matrix `M i j` with unit row sums (`∑ j, M i j = 1`, e.g.,
`M i j = A i j * C i j` where `A * C = I`!), and ANY skew-Hermitian field `Y : ι → Matrix`:
`-(1/8) ∑ i, ‖{Y i, T}‖² + (1/8) ∑ i, ∑ j, M i j ⟨{Y i, T}, {Y j, T}⟩ = -(1/16) ∑ i, ∑ j, M i j ‖{Y i - Y j, T}‖²`!
Manifestly invariant under ANY constant shift `Y i ↦ Y i + U`! -/
public theorem haar_cubic_quad_anticomm_diff_identity {ι : Type*} [Fintype ι] {N : ℕ}
    (M : ι → ι → ℝ) (hMsymm : ∀ i j, M i j = M j i) (hMrow : ∀ i, ∑ j : ι, M i j = 1)
    (T : Matrix (Fin N) (Fin N) ℂ) (Y : ι → Matrix (Fin N) (Fin N) ℂ) :
    -(1 / 8 : ℝ) * (∑ i : ι, frobNormSq (Y i * T + T * Y i)) +
      (1 / 8 : ℝ) * (∑ i : ι, ∑ j : ι, M i j * frobInner (Y i * T + T * Y i) (Y j * T + T * Y j)) =
      -(1 / 16 : ℝ) * (∑ i : ι, ∑ j : ι, M i j *
        frobNormSq ((Y i - Y j) * T + T * (Y i - Y j))) := by
  let W : ι → Matrix (Fin N) (Fin N) ℂ := fun i => Y i * T + T * Y i
  have hdiff_W : ∀ i j : ι, (Y i - Y j) * T + T * (Y i - Y j) = W i - W j := fun i j => by
    dsimp only [W]; rw [Matrix.sub_mul, Matrix.mul_sub]; abel
  have hnorm_diff : ∀ i j : ι,
      frobNormSq (W i - W j) = frobNormSq (W i) + frobNormSq (W j) - 2 * frobInner (W i) (W j) := by
    intro i j
    unfold frobNormSq
    rw [frobInner_sub_left_pms, frobInner_sub_right_pms, frobInner_sub_right_pms,
      frobInner_symm_pms (W j) (W i)]
    ring
  have hsum_i : (∑ i : ι, ∑ j : ι, M i j * frobNormSq (W i)) = ∑ i : ι, frobNormSq (W i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hMrow i, one_mul]
  have hsum_j : (∑ i : ι, ∑ j : ι, M i j * frobNormSq (W j)) = ∑ j : ι, frobNormSq (W j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcol : ∑ i : ι, M i j = 1 := by
      calc ∑ i : ι, M i j = ∑ i : ι, M j i := Finset.sum_congr rfl fun i _ => hMsymm i j
        _ = 1 := hMrow j
    rw [← Finset.sum_mul, hcol, one_mul]
  have hrhs : (∑ i : ι, ∑ j : ι, M i j * frobNormSq ((Y i - Y j) * T + T * (Y i - Y j))) =
      2 * (∑ i : ι, frobNormSq (W i)) -
        2 * (∑ i : ι, ∑ j : ι, M i j * frobInner (W i) (W j)) := by
    simp_rw [hdiff_W, hnorm_diff, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h2 : (∑ i : ι, ∑ j : ι, M i j * (2 * frobInner (W i) (W j))) =
        2 * ∑ i : ι, ∑ j : ι, M i j * frobInner (W i) (W j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_i, hsum_j, h2]; ring
  rw [hrhs]
  dsimp only [W]
  ring

/-- **Exact Finite-Volume Matrix-Square Schur Identity for the Physical Quartic (`(1)`):**
for ANY finite fine/coarse site sets `ι_f, ι_c`, symmetric `K`, `A = K + Qᵀ Q`, `A P = Qᵀ`,
`K' = I - Q P`, and ANY skew-Hermitian matrix fields `X : ι_f → Matrix`, `V : ι_c → Matrix`
(NO commutativity assumed!), setting `Y = P V`, `Z = X - Y`, `μ = Q X`, `R = V - μ`,
`D = X² - P(V²)`, `S = Q(X²) - μ²`, `P₃(X) = Q(X³)/6 - Q(X²) μ / 2 + μ³ / 3`:
```
(⟨X², K X²⟩/8 + ⟨K X, X³⟩/6)
+ (‖V² - μ²‖²/8 + ⟨R, V³ - μ³⟩/6 - ⟨R, P₃(X)⟩)
- (⟨V², K' V²⟩/8 + ⟨K' V, V³⟩/6)
= (⟨D, A D⟩ + 2 ⟨R², S⟩ - ‖S‖²)/8 + ⟨A Z, X³ - P(V³)⟩/6
```
identically! -/
public theorem physical_quartic_schur_square_identity
    {ι_f ι_c : Type*} [Fintype ι_f] [Fintype ι_c] [DecidableEq ι_c] {N : ℕ}
    (K : ι_f → ι_f → ℝ) (Q : ι_c → ι_f → ℝ) (P : ι_f → ι_c → ℝ)
    (hK_sym : ∀ i j, K i j = K j i)
    (hAP : ∀ i y, (∑ j : ι_f, (K i j + ∑ w : ι_c, Q w i * Q w j) * P j y) = Q y i)
    (X : ι_f → Matrix (Fin N) (Fin N) ℂ) (V : ι_c → Matrix (Fin N) (Fin N) ℂ)
    (hX_skew : ∀ i, (X i)ᴴ = -X i) (hV_skew : ∀ y, (V y)ᴴ = -V y) :
    let A : ι_f → ι_f → ℝ := fun i j => K i j + ∑ w : ι_c, Q w i * Q w j
    let K' : ι_c → ι_c → ℝ := fun y w => (if y = w then 1 else 0) - ∑ i : ι_f, Q y i * P i w
    let matQ : (ι_f → Matrix (Fin N) (Fin N) ℂ) → (ι_c → Matrix (Fin N) (Fin N) ℂ) :=
      fun F y => ∑ i : ι_f, (Q y i : ℂ) • F i
    let matP : (ι_c → Matrix (Fin N) (Fin N) ℂ) → (ι_f → Matrix (Fin N) (Fin N) ℂ) :=
      fun G i => ∑ y : ι_c, (P i y : ℂ) • G y
    let matK : (ι_f → Matrix (Fin N) (Fin N) ℂ) → (ι_f → Matrix (Fin N) (Fin N) ℂ) :=
      fun F i => ∑ j : ι_f, (K i j : ℂ) • F j
    let matA : (ι_f → Matrix (Fin N) (Fin N) ℂ) → (ι_f → Matrix (Fin N) (Fin N) ℂ) :=
      fun F i => ∑ j : ι_f, (A i j : ℂ) • F j
    let matK' : (ι_c → Matrix (Fin N) (Fin N) ℂ) → (ι_c → Matrix (Fin N) (Fin N) ℂ) :=
      fun G y => ∑ w : ι_c, (K' y w : ℂ) • G w
    let Z : ι_f → Matrix (Fin N) (Fin N) ℂ := fun i => X i - matP V i
    let μ : ι_c → Matrix (Fin N) (Fin N) ℂ := matQ X
    let R : ι_c → Matrix (Fin N) (Fin N) ℂ := fun y => V y - μ y
    let D : ι_f → Matrix (Fin N) (Fin N) ℂ := fun i => X i ^ 2 - matP (fun y => V y ^ 2) i
    let S : ι_c → Matrix (Fin N) (Fin N) ℂ := fun y => matQ (fun i => X i ^ 2) y - μ y ^ 2
    let P3 : ι_c → Matrix (Fin N) (Fin N) ℂ := fun y =>
      ((1 / 6 : ℝ) : ℂ) • matQ (fun i => X i ^ 3) y -
      ((1 / 2 : ℝ) : ℂ) • (matQ (fun i => X i ^ 2) y * μ y) +
      ((1 / 3 : ℝ) : ℂ) • μ y ^ 3
    ((∑ i : ι_f, frobInner (X i ^ 2) (matK (fun j => X j ^ 2) i)) / 8 +
     (∑ i : ι_f, frobInner (matK X i) (X i ^ 3)) / 6) +
    ((∑ y : ι_c, frobNormSq (V y ^ 2 - μ y ^ 2)) / 8 +
     (∑ y : ι_c, frobInner (R y) (V y ^ 3 - μ y ^ 3)) / 6 -
     (∑ y : ι_c, frobInner (R y) (P3 y))) -
    ((∑ y : ι_c, frobInner (V y ^ 2) (matK' (fun w => V w ^ 2) y)) / 8 +
     (∑ y : ι_c, frobInner (matK' V y) (V y ^ 3)) / 6) =
    ((∑ i : ι_f, frobInner (D i) (matA D i)) +
      2 * (∑ y : ι_c, frobInner (R y ^ 2) (S y)) -
      (∑ y : ι_c, frobNormSq (S y))) / 8 +
    (∑ i : ι_f, frobInner (matA Z i) (X i ^ 3 - matP (fun y => V y ^ 3) i)) / 6 := by
  intro A K' matQ matP matK matA matK' Z μ R D S P3
  have hA_sym : ∀ i j, A i j = A j i := fun i j => by
    dsimp only [A]; rw [hK_sym i j]
    congr 1; exact Finset.sum_congr rfl fun w _ => mul_comm _ _
  -- Auxiliary fact 1: Exact Schur quadratic identity on ANY matrix field `(F, G)`:
  -- `⟨F, K F⟩ + ‖G - Q F‖² - ⟨G, K' G⟩ = ⟨F - P G, A (F - P G)⟩`!
  have hSchur_mat : ∀ (F : ι_f → Matrix (Fin N) (Fin N) ℂ) (G : ι_c → Matrix (Fin N) (Fin N) ℂ),
      (∑ i : ι_f, frobInner (F i) (matK F i)) +
      (∑ y : ι_c, frobNormSq (G y - matQ F y)) -
      (∑ y : ι_c, frobInner (G y) (matK' G y)) =
      ∑ i : ι_f, frobInner (F i - matP G i) (matA (fun j => F j - matP G j) i) := by
    intro F G
    -- Expand BOTH sides as pure linear combinations of `frobInner (F i) (F j)`, `frobInner (F i) (G y)`, `frobInner (G y) (G w)`!
    have hAP_mat : ∀ i : ι_f, matA (matP G) i = ∑ y : ι_c, (Q y i : ℂ) • G y := by
      intro i
      dsimp only [matA, matP]
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      simp_rw [← Complex.ofReal_mul]
      rw [← Complex.ofReal_sum]
      exact congrArg Complex.ofReal (hAP i y)
    have hK'G : ∀ y : ι_c, matK' G y = G y - matQ (matP G) y := by
      intro y
      dsimp only [matK', K', matQ, matP]
      have h1 : (∑ w : ι_c, (((if y = w then (1 : ℝ) else 0) - ∑ i : ι_f, Q y i * P i w : ℝ) : ℂ) • G w) =
          (∑ w : ι_c, ((if y = w then (1 : ℝ) else 0 : ℝ) : ℂ) • G w) -
          (∑ w : ι_c, ((∑ i : ι_f, Q y i * P i w : ℝ) : ℂ) • G w) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _ => by rw [Complex.ofReal_sub, sub_smul]
      rw [h1]
      congr 1
      · rw [Finset.sum_eq_single y]
        · simp
        · intro w _ hwy; simp [Ne.symm hwy]
        · intro h; exact absurd (Finset.mem_univ y) h
      · simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
    have hA_selfadj : ∀ (H₁ H₂ : ι_f → Matrix (Fin N) (Fin N) ℂ),
        (∑ i : ι_f, frobInner (H₁ i) (matA H₂ i)) = ∑ i : ι_f, frobInner (matA H₁ i) (H₂ i) := by
      intro H₁ H₂
      dsimp only [matA]
      simp_rw [frobInner_sum_right_pms, frobInner_sum_left_pms, frobInner_smul_right_pms, frobInner_smul_left_pms]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hA_sym j i]
    have hQF_dot : ∀ (H : ι_f → Matrix (Fin N) (Fin N) ℂ),
        (∑ i : ι_f, frobInner (H i) (matA (matP G) i)) = ∑ y : ι_c, frobInner (matQ H y) (G y) := by
      intro H
      simp_rw [hAP_mat, frobInner_sum_right_pms, frobInner_smul_right_pms]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [matQ]
      rw [frobInner_sum_left_pms]
      refine Finset.sum_congr rfl fun i _ => by rw [frobInner_smul_left_pms]
    have hAFA : (∑ i : ι_f, frobInner (F i) (matA F i)) =
        (∑ i : ι_f, frobInner (F i) (matK F i)) + ∑ y : ι_c, frobNormSq (matQ F y) := by
      dsimp only [matA, A, matK, matQ, frobNormSq]
      have h1 : ∀ i : ι_f,
          frobInner (F i) (∑ j : ι_f, ((K i j + ∑ w : ι_c, Q w i * Q w j : ℝ) : ℂ) • F j) =
          frobInner (F i) (∑ j : ι_f, (K i j : ℂ) • F j) +
          ∑ w : ι_c, ∑ j : ι_f, Q w i * Q w j * frobInner (F i) (F j) := by
        intro i
        simp_rw [frobInner_sum_right_pms, frobInner_smul_right_pms, add_mul, Finset.sum_add_distrib]
        congr 1
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp_rw [frobInner_sum_left_pms, frobInner_sum_right_pms, frobInner_smul_left_pms,
        frobInner_smul_right_pms]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    -- Expand RHS `⟨F - PG, A(F - PG)⟩`!
    have hRHS_exp : (∑ i : ι_f, frobInner (F i - matP G i) (matA (fun j => F j - matP G j) i)) =
        (∑ i : ι_f, frobInner (F i) (matA F i)) -
        2 * (∑ y : ι_c, frobInner (matQ F y) (G y)) +
        ∑ y : ι_c, frobInner (matQ (matP G) y) (G y) := by
      have hlin : ∀ i : ι_f, matA (fun j => F j - matP G j) i = matA F i - matA (matP G) i := by
        intro i; dsimp only [matA]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => smul_sub _ _ _
      simp_rw [hlin, frobInner_sub_left_pms, frobInner_sub_right_pms, Finset.sum_sub_distrib]
      have hcross : (∑ i : ι_f, frobInner (matP G i) (matA F i)) = ∑ i : ι_f, frobInner (F i) (matA (matP G) i) := by
        rw [hA_selfadj (matP G) F]
        exact Finset.sum_congr rfl fun i _ => frobInner_symm_pms _ _
      rw [hcross, hQF_dot F, hQF_dot (matP G)]
      ring
    -- Expand LHS!
    have hLHS_obs : (∑ y : ι_c, frobNormSq (G y - matQ F y)) =
        (∑ y : ι_c, frobNormSq (G y)) - 2 * (∑ y : ι_c, frobInner (matQ F y) (G y)) +
        ∑ y : ι_c, frobNormSq (matQ F y) := by
      have h1 : ∀ y : ι_c, frobNormSq (G y - matQ F y) =
          frobNormSq (G y) - 2 * frobInner (matQ F y) (G y) + frobNormSq (matQ F y) := fun y => by
        unfold frobNormSq
        rw [frobInner_sub_left_pms, frobInner_sub_right_pms, frobInner_sub_right_pms,
          frobInner_symm_pms (G y) (matQ F y)]
        ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hLHS_K' : (∑ y : ι_c, frobInner (G y) (matK' G y)) =
        (∑ y : ι_c, frobNormSq (G y)) - ∑ y : ι_c, frobInner (matQ (matP G) y) (G y) := by
      simp_rw [hK'G, frobInner_sub_right_pms, Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun y _ => frobInner_symm_pms _ _
    rw [hRHS_exp, hAFA, hLHS_obs, hLHS_K']
    ring
  -- Auxiliary fact 2: Exact identity for the cubic pairing part!
  have hCubic_part :
      ((∑ i : ι_f, frobInner (matK X i) (X i ^ 3)) / 6 +
       (∑ y : ι_c, frobInner (R y) (V y ^ 3 - μ y ^ 3)) / 6 -
       (∑ y : ι_c, frobInner (R y) (P3 y)) -
       (∑ y : ι_c, frobInner (matK' V y) (V y ^ 3)) / 6) =
      (∑ i : ι_f, frobInner (matA Z i) (X i ^ 3 - matP (fun y => V y ^ 3) i)) / 6 -
      (∑ y : ι_c, frobInner (μ y * R y + R y * μ y) (S y)) / 4 := by
    have hKX_eq : ∀ i : ι_f, matK X i = matA Z i + ∑ y : ι_c, (Q y i : ℂ) • R y := by
      intro i
      dsimp only [matK, matA, A, Z, matP, R, μ, matQ]
      have hAPi : (∑ j : ι_f, ((K i j + ∑ w : ι_c, Q w i * Q w j : ℝ) : ℂ) • ∑ y : ι_c, (P j y : ℂ) • V y) =
          ∑ y : ι_c, (Q y i : ℂ) • V y := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_smul]
        congr 1
        simp_rw [← Complex.ofReal_mul]
        rw [← Complex.ofReal_sum]
        exact congrArg Complex.ofReal (hAP i y)
      have hsplitA : (∑ j : ι_f, ((K i j + ∑ w : ι_c, Q w i * Q w j : ℝ) : ℂ) • (X j - ∑ y : ι_c, (P j y : ℂ) • V y)) =
          (∑ j : ι_f, (K i j : ℂ) • X j) +
          (∑ y : ι_c, (Q y i : ℂ) • ∑ j : ι_f, (Q y j : ℂ) • X j) -
          (∑ y : ι_c, (Q y i : ℂ) • V y) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, hAPi]
        congr 1
        simp_rw [Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
        congr 1
        simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
      have hQR : (∑ y : ι_c, (Q y i : ℂ) • (V y - ∑ j : ι_f, (Q y j : ℂ) • X j)) =
          (∑ y : ι_c, (Q y i : ℂ) • V y) -
          (∑ y : ι_c, (Q y i : ℂ) • ∑ j : ι_f, (Q y j : ℂ) • X j) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib]
      rw [hsplitA, hQR]; abel
    have hK'V_eq : ∀ y : ι_c, matK' V y = R y + matQ Z y := by
      intro y
      dsimp only [matK', K', R, μ, matQ, Z, matP]
      have h1 : (∑ w : ι_c, (((if y = w then (1 : ℝ) else 0) - ∑ i : ι_f, Q y i * P i w : ℝ) : ℂ) • V w) =
          V y - ∑ i : ι_f, (Q y i : ℂ) • ∑ w : ι_c, (P i w : ℂ) • V w := by
        simp_rw [Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_eq_single y]
          · simp
          · intro w _ hwy; simp [Ne.symm hwy]
          · intro h; exact absurd (Finset.mem_univ y) h
        · simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
          exact Finset.sum_comm
      rw [h1]
      simp_rw [smul_sub, Finset.sum_sub_distrib]
      abel
    have hAP_adj : ∀ (G : ι_c → Matrix (Fin N) (Fin N) ℂ),
        (∑ i : ι_f, frobInner (matA Z i) (matP G i)) = ∑ y : ι_c, frobInner (matQ Z y) (G y) := by
      intro G
      have hAP_mat : ∀ i : ι_f, matA (matP G) i = ∑ y : ι_c, (Q y i : ℂ) • G y := by
        intro i; dsimp only [matA, matP]; simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_smul]; congr 1
        simp_rw [← Complex.ofReal_mul]; rw [← Complex.ofReal_sum]
        exact congrArg Complex.ofReal (hAP i y)
      have hself : (∑ i : ι_f, frobInner (matA Z i) (matP G i)) = ∑ i : ι_f, frobInner (Z i) (matA (matP G) i) := by
        dsimp only [matA]
        simp_rw [frobInner_sum_left_pms, frobInner_sum_right_pms, frobInner_smul_left_pms, frobInner_smul_right_pms]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hA_sym j i]
      rw [hself]
      simp_rw [hAP_mat, frobInner_sum_right_pms, frobInner_smul_right_pms]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [matQ]; rw [frobInner_sum_left_pms]
      exact Finset.sum_congr rfl fun i _ => (frobInner_smul_left_pms _ _ _).symm
    have hQR_adj : (∑ i : ι_f, frobInner (∑ y : ι_c, (Q y i : ℂ) • R y) (X i ^ 3)) =
        ∑ y : ι_c, frobInner (R y) (matQ (fun i => X i ^ 3) y) := by
      simp_rw [frobInner_sum_left_pms, frobInner_smul_left_pms]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [matQ]; rw [frobInner_sum_right_pms]
      exact Finset.sum_congr rfl fun i _ => (frobInner_smul_right_pms _ _ _).symm
    have hP3_rem : ∀ y : ι_c,
        frobInner (R y) (matQ (fun i => X i ^ 3) y - μ y ^ 3) / 6 - frobInner (R y) (P3 y) =
        -(frobInner (μ y * R y + R y * μ y) (S y)) / 4 := by
      intro y
      have hdiff_P3 : ((1 / 6 : ℝ) : ℂ) • (matQ (fun i => X i ^ 3) y - μ y ^ 3) - P3 y =
          ((1 / 2 : ℝ) : ℂ) • (S y * μ y) := by
        dsimp only [P3, S]
        rw [Matrix.sub_mul, smul_sub, smul_sub]
        have hpow : μ y ^ 2 * μ y = μ y ^ 3 := (pow_succ (μ y) 2).symm
        rw [hpow]
        have hc1 : ((1 / 6 : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
        calc ((1 / 6 : ℝ) : ℂ) • matQ (fun i => X i ^ 3) y - ((1 / 6 : ℝ) : ℂ) • μ y ^ 3 -
              (((1 / 6 : ℝ) : ℂ) • matQ (fun i => X i ^ 3) y -
                ((1 / 2 : ℝ) : ℂ) • (matQ (fun i => X i ^ 2) y * μ y) +
                ((1 / 3 : ℝ) : ℂ) • μ y ^ 3)
            = ((1 / 2 : ℝ) : ℂ) • (matQ (fun i => X i ^ 2) y * μ y) -
              (((1 / 6 : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ)) • μ y ^ 3 := by rw [add_smul]; abel
          _ = _ := by rw [hc1]
      have hμ_skew : (μ y)ᴴ = -μ y := by
        dsimp only [μ, matQ]
        have hct_sum : ∀ s : Finset ι_f,
            (∑ i ∈ s, (Q y i : ℂ) • X i)ᴴ = ∑ i ∈ s, -((Q y i : ℂ) • X i) := fun s => by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.conjTranspose_add, ih,
              Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX_skew a, smul_neg]
        rw [hct_sum Finset.univ, Finset.sum_neg_distrib]
      have hR_skew : (R y)ᴴ = -R y := by
        dsimp only [R]; rw [Matrix.conjTranspose_sub, hV_skew y, hμ_skew]; abel
      have hS_herm : (S y)ᴴ = S y := by
        dsimp only [S, matQ]
        have hct_sq : ∀ s : Finset ι_f,
            (∑ i ∈ s, (Q y i : ℂ) • X i ^ 2)ᴴ = ∑ i ∈ s, (Q y i : ℂ) • X i ^ 2 := fun s => by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Matrix.conjTranspose_add, ih,
              Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
              sq, Matrix.conjTranspose_mul, hX_skew a, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        rw [Matrix.conjTranspose_sub, hct_sq Finset.univ, sq, Matrix.conjTranspose_mul,
          hμ_skew, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      have htr_sym : frobInner (R y) (S y * μ y) = -(1 / 2 : ℝ) * frobInner (μ y * R y + R y * μ y) (S y) := by
        unfold frobInner
        have h1 : ((R y)ᴴ * (S y * μ y)).trace.re = -((R y * S y * μ y).trace).re := by
          rw [hR_skew, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, Matrix.mul_assoc]
        have h2 : ((μ y * R y + R y * μ y)ᴴ * S y).trace.re =
            ((R y * μ y * S y).trace).re + ((μ y * R y * S y).trace).re := by
          rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            hR_skew, hμ_skew, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
            Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
        have hcyc1 : ((μ y * R y * S y).trace).re = ((R y * S y * μ y).trace).re := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm (μ y) (R y * S y)]
        have hcyc2 : ((R y * μ y * S y).trace).re = ((R y * S y * μ y).trace).re := by
          have hct : (R y * μ y * S y)ᴴ = S y * μ y * R y := by
            simp only [Matrix.conjTranspose_mul, hS_herm, hμ_skew, hR_skew,
              Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
          have hre_ct : (((R y * μ y * S y)ᴴ).trace).re = ((R y * μ y * S y).trace).re := by
            rw [Matrix.trace_conjTranspose]; simp
          rw [← hre_ct, hct, Matrix.trace_mul_comm (S y * μ y) (R y), Matrix.mul_assoc]
        rw [h1, h2, hcyc1, hcyc2]
        ring
      calc frobInner (R y) (matQ (fun i => X i ^ 3) y - μ y ^ 3) / 6 - frobInner (R y) (P3 y)
          = frobInner (R y) (((1 / 6 : ℝ) : ℂ) • (matQ (fun i => X i ^ 3) y - μ y ^ 3) - P3 y) := by
            rw [frobInner_sub_right_pms (R y) (((1 / 6 : ℝ) : ℂ) • (matQ (fun i => X i ^ 3) y - μ y ^ 3)) (P3 y),
              frobInner_smul_right_pms]; ring
        _ = frobInner (R y) (((1 / 2 : ℝ) : ℂ) • (S y * μ y)) := by rw [hdiff_P3]
        _ = (1 / 2 : ℝ) * frobInner (R y) (S y * μ y) := frobInner_smul_right_pms _ _ _
        _ = -(frobInner (μ y * R y + R y * μ y) (S y)) / 4 := by rw [htr_sym]; ring
    simp_rw [hKX_eq, frobInner_add_left_pms, Finset.sum_add_distrib, hQR_adj,
      hK'V_eq, frobInner_add_left_pms, Finset.sum_add_distrib, ← hAP_adj (fun y => V y ^ 3)]
    have hsplit_AZ : (∑ i : ι_f, frobInner (matA Z i) (X i ^ 3 - matP (fun y => V y ^ 3) i)) =
        (∑ i : ι_f, frobInner (matA Z i) (X i ^ 3)) -
        (∑ i : ι_f, frobInner (matA Z i) (matP (fun y => V y ^ 3) i)) := by
      simp_rw [frobInner_sub_right_pms, Finset.sum_sub_distrib]
    have hcomb_R : ∀ y : ι_c,
        frobInner (R y) (matQ (fun i => X i ^ 3) y) + frobInner (R y) (V y ^ 3 - μ y ^ 3) -
          frobInner (R y) (V y ^ 3) =
        frobInner (R y) (matQ (fun i => X i ^ 3) y - μ y ^ 3) := fun y => by
      rw [frobInner_sub_right_pms, frobInner_sub_right_pms]; ring
    have hsum_P3 : (∑ y : ι_c, frobInner (R y) (matQ (fun i => X i ^ 3) y)) / 6 +
        (∑ y : ι_c, frobInner (R y) (V y ^ 3 - μ y ^ 3)) / 6 -
        (∑ y : ι_c, frobInner (R y) (P3 y)) -
        (∑ y : ι_c, frobInner (R y) (V y ^ 3)) / 6 =
        -(∑ y : ι_c, frobInner (μ y * R y + R y * μ y) (S y)) / 4 := by
      calc _ = ∑ y : ι_c, (frobInner (R y) (matQ (fun i => X i ^ 3) y - μ y ^ 3) / 6 - frobInner (R y) (P3 y)) := by
            rw [Finset.sum_div, Finset.sum_div, Finset.sum_div,
              ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← hcomb_R y]; ring
        _ = ∑ y : ι_c, -(frobInner (μ y * R y + R y * μ y) (S y)) / 4 :=
            Finset.sum_congr rfl fun y _ => hP3_rem y
        _ = -(∑ y : ι_c, frobInner (μ y * R y + R y * μ y) (S y)) / 4 := by
            simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
    rw [hsplit_AZ]
    simp_rw [frobInner_add_left_pms, Finset.sum_add_distrib] at hsum_P3
    linarith
  -- Combine Auxiliary fact 1 (applied to `F = X²`, `G = V²`) + Auxiliary fact 2 + `V² - μ² - (μ R + R μ) = R²`!
  have hSq_part := hSchur_mat (fun i => X i ^ 2) (fun y => V y ^ 2)
  have hObs_sq : ∀ y : ι_c,
      frobNormSq (V y ^ 2 - μ y ^ 2) =
      frobNormSq (V y ^ 2 - matQ (fun i => X i ^ 2) y) +
      2 * frobInner (V y ^ 2 - μ y ^ 2) (S y) - frobNormSq (S y) := by
    intro y
    have hsplit : V y ^ 2 - matQ (fun i => X i ^ 2) y = (V y ^ 2 - μ y ^ 2) - S y := by
      dsimp only [S]; abel
    rw [hsplit]
    have hexp : frobNormSq ((V y ^ 2 - μ y ^ 2) - S y) =
        frobNormSq (V y ^ 2 - μ y ^ 2) - 2 * frobInner (V y ^ 2 - μ y ^ 2) (S y) + frobNormSq (S y) := by
      unfold frobNormSq
      rw [frobInner_sub_left_pms,
        frobInner_sub_right_pms (V y ^ 2 - μ y ^ 2) (V y ^ 2 - μ y ^ 2) (S y),
        frobInner_sub_right_pms (S y) (V y ^ 2 - μ y ^ 2) (S y),
        frobInner_symm_pms (S y) (V y ^ 2 - μ y ^ 2)]
      ring
    linarith
  have hRsq : ∀ y : ι_c, (V y ^ 2 - μ y ^ 2) - (μ y * R y + R y * μ y) = R y ^ 2 := by
    intro y
    dsimp only [R]
    rw [sq, sq, sq]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hRS_comb : (∑ y : ι_c, frobInner (V y ^ 2 - μ y ^ 2) (S y)) -
      (∑ y : ι_c, frobInner (μ y * R y + R y * μ y) (S y)) =
      ∑ y : ι_c, frobInner (R y ^ 2) (S y) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← frobInner_sub_left_pms, hRsq y]
  have hObs_sum : (∑ y : ι_c, frobNormSq (V y ^ 2 - μ y ^ 2)) =
      (∑ y : ι_c, frobNormSq (V y ^ 2 - matQ (fun i => X i ^ 2) y)) +
      2 * (∑ y : ι_c, frobInner (V y ^ 2 - μ y ^ 2) (S y)) -
      (∑ y : ι_c, frobNormSq (S y)) := by
    simp_rw [hObs_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  dsimp only [D] at *
  linarith

/-! ### 3. Direct Multi-Layer Gaussian Calibration Bridge (`FixedTagPartitionIdentity30B` → `CalibrationDrift30B`) -/

/-- **Direct Section 4 Calibration & Drift Bridge (NO second `log Z` comparison!):**
combines `FixedTagPartitionIdentity30B.doubled_pinnedTorus_A_val_eq_multilayer_gauss`,
`PhysicalOrder2DriftBridge30B.double_exp_winding_series_summable_and_le`, and
`CalibrationDrift30B.driftExternalInputs_of_sublinearCalibration` so that comparing the doubled
multi-layer Gaussian expectation `4 E_{Q_m}[J₂ - V₄/2] - E_{Q_{2m}}[J₂ - V₄/2]` directly against
`(3 d / 2) ∑_{h < s} B.alpha h` up to `C_last + C_prop * winding_series` proves BOTH
`B.alpha_lim = -blockGamma M B.L` AND `DriftExternalInputs M B PT`! -/
public theorem drift_of_direct_multilayer_gauss_winding
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (G_lap : GeneralLaplaceWickGreenFacts)
    (B : BlockClosureExternalInputs M)
    (spec : GroupObsSpec M B.L)
    (hproj_meas : Measurable (fun cfg : (Fin B.L × Fin B.L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (m : ℕ) [NeZero m] (hm : 4 ≤ m)
    (C_last C_prop c_wind C_w : ℝ)
    (hCprop : 0 ≤ C_prop) (hc_wind : 0 < c_wind) (hCw : 1 ≤ C_w)
    (hgauss_cmp :
      ∀ (s : ℕ) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (∀ a, (T a)ᴴ = -T a) →
        (∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) →
        (∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a)) →
        (∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
          X ∈ Submodule.span ℝ (Set.range T)) →
        (∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T)) →
        ∀ {Dm D2m : ℕ}
          (eIdx_m : MultiLayerUnpinnedSite m B.L s × Fin M.dim ≃ Fin Dm)
          (eIdx_2m : MultiLayerUnpinnedSite (2 * m) B.L s × Fin M.dim ≃ Fin D2m),
          let Qm := multiLayerFullMatrix spec m s eIdx_m
          let Q2m := multiLayerFullMatrix spec (2 * m) s eIdx_2m
          let Xm : (Fin Dm → ℝ) → ∀ r : Fin (s + 1), TorusSite (torusDim m B.L r.val) →
              Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
            fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx_m (p, a))) r x : ℂ) • T a
          let X2m : (Fin D2m → ℝ) → ∀ r : Fin (s + 1), TorusSite (torusDim (2 * m) B.L r.val) →
              Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
            fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx_2m (p, a))) r x : ℂ) • T a
          let J2m : (Fin Dm → ℝ) → ℝ := fun z => -(M.cG / 24) * ∑ i : Fin Dm, z i ^ 2
          let J22m : (Fin D2m → ℝ) → ℝ := fun z => -(M.cG / 24) * ∑ i : Fin D2m, z i ^ 2
          let V4m : (Fin Dm → ℝ) → ℝ := fun z => multiLayerQuarticPoly M spec m s (Xm z)
          let V42m : (Fin D2m → ℝ) → ℝ := fun z => multiLayerQuarticPoly M spec (2 * m) s (X2m z)
          |(4 * ((∫ z, J2m z ∂(centeredGaussProb Qm)) - (1 / 2 : ℝ) * (∫ z, V4m z ∂(centeredGaussProb Qm))) -
            ((∫ z, J22m z ∂(centeredGaussProb Q2m)) - (1 / 2 : ℝ) * (∫ z, V42m z ∂(centeredGaussProb Q2m)))) -
            (3 * (M.dim : ℝ) / 2) * (∑ h ∈ Finset.range s, B.alpha h)| ≤
          C_last +
            C_prop * (∑ j ∈ Finset.range s,
              (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (B.L : ℝ) ^ j) ^ 2 * C_w ^ (j + 1) *
                Real.exp (-c_wind * (m : ℝ) * (B.L : ℝ) ^ j))) :
    B.alpha_lim = -blockGamma M B.L ∧
    ∃ PT : PinnedTorusSystem M, Nonempty (DriftExternalInputs M B PT) := by
  obtain ⟨PT, CG, hCG, hgreen⟩ := exists_pinnedTorusSystem_with_green_asymp M hM G_lap
  obtain ⟨K_ser, hKser_nn, hser⟩ := double_exp_winding_series_summable_and_le B.hL hc_wind hCw
  obtain ⟨hser_summ, hser_le⟩ := hser m (by omega)
  rcases hM.has_orthonormal_lie_basis with ⟨T, hskew, horth, hexp, hspan, hclosed, _⟩
  let C_tot : ℝ := C_last + C_prop * (K_ser * Real.exp (-(c_wind / 4) * (m : ℝ))) +
    |(3 * (M.dim : ℝ) / 2) * blockGamma M m|
  have hcal : SublinearDoubledCalibration B PT := by
    intro ε hε
    refine ⟨C_tot, fun k => ⟨k, le_rfl, m, hm, ?_⟩⟩
    let eIdx_m := Fintype.equivFin (MultiLayerUnpinnedSite m B.L k × Fin M.dim)
    let eIdx_2m := Fintype.equivFin (MultiLayerUnpinnedSite (2 * m) B.L k × Fin M.dim)
    have hA_eq := doubled_pinnedTorus_A_val_eq_multilayer_gauss M hM PT spec m hm k hproj_meas
      T hskew horth hexp hspan hclosed eIdx_m eIdx_2m
    have hcmp := hgauss_cmp k T hskew horth hexp hspan hclosed eIdx_m eIdx_2m
    dsimp only [] at hA_eq hcmp
    rw [← hA_eq] at hcmp
    have hpart : (∑ j ∈ Finset.range k,
          (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (B.L : ℝ) ^ j) ^ 2 * C_w ^ (j + 1) *
            Real.exp (-c_wind * (m : ℝ) * (B.L : ℝ) ^ j)) ≤
        K_ser * Real.exp (-(c_wind / 4) * (m : ℝ)) :=
      (hser_summ.sum_le_tsum (Finset.range k) (fun j _ => by positivity)).trans hser_le
    have h2 := mul_le_mul_of_nonneg_left hpart hCprop
    have hεk : 0 ≤ ε * (k : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg k)
    dsimp only [C_tot]; linarith
  exact ⟨(sublinearDoubledCalibration_implies_drift M B PT CG hCG hgreen hcal).1,
    PT, ⟨driftExternalInputs_of_sublinearCalibration M B PT CG hCG hgreen hcal⟩⟩

end PCMMassGap
