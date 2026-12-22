-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.Hilbert

/-!
# Hypothesis Records of the Intermediate Theorems

The theorems for single sections of the paper take these records as hypotheses. The final theorems in
`Paper/Statements.lean` do not: `GeneralClusterBlockFacts`, `GeneralLaplaceWickGreenFacts` and
`GeneralCompactGroupFacts` are proved in `Proofs/OutsideFacts.lean`, and the other records, except
`LiuWeightedSumInputs`, are constructed from `LiuStatements` and the proved `SharpO4ScalarOperators`. The record
`LiuWeightedSumInputs` is only a hypothesis of `liu_prop_6_4_sqrt_correction`. All physical measures, expectations, Hilbert spaces, transfer
operators, symmetry sectors and relative entropies are concrete, see `Defs/Core.lean` and `Defs/Hilbert.lean`.

All qualifications of the paper are preserved: no invariant-sector gap, no mass
ratios, and no uniqueness of Gibbs states are assumed or claimed.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### Section 2.1, hypothesis records: `i`-indexed `√w(k_i)` weights and 2D `i + l` convolution -/

/-- Weighted finite-sum inputs from `[Liu, (6.7)–(6.9), Prop. 6.3, Lemma 6.5]` and
`[O4, (3.38), §3.6.2]` using the corrected inner `i`-indexed square-root weight
normalization `√w(k_i)` on 2D Fourier frequencies `ℤ × ℤ` (fixing the missing square
root in `[Liu, Prop. 6.4, p. 14]`). Both the 2D `i + l` sum-frequency regrouping
`C3_raw ω² ∑_j ∑_{i,l} b_j (√w(i))² (√w(l))² E_j(i + l) ≤ C3_raw C_conv_w ω² T_w U_{r'} + err` and the coupled
Cauchy–Schwarz resolution `max(U_r, U_{r'}) ≤ C v (v + T_w)` are proved in Lean.

The record contains numbers and inequalities only. The comments on the fields say what the numbers stand for in
Liu's setting. No current, probability law, set of frequencies or Lie algebra is required. -/
structure LiuWeightedSumInputs where
  /-- Finite outer frequency index set `2M ≤ |k_j| ≤ 4M` with both real phases. -/
  J : Type
  [fintypeJ : Fintype J]
  /-- Positive outer frequency weights `b_j = |k_j|⁻² > 0`. -/
  b : J → ℝ
  hb_pos : ∀ j, 0 < b j
  /-- Finite 2D inner frequency set `I_freq ⊂ ℤ²` (representing `|k_i| ≤ K'`). -/
  I_freq : Finset (ℤ × ℤ)
  /-- Dyadic frequency weight `w(k) ≥ 0` (`[O4, (3.38)]`). -/
  w : (ℤ × ℤ) → ℝ
  hw_nonneg : ∀ k : ℤ × ℤ, 0 ≤ w k
  /-- Dyadic weight total sum `T_w = ∑_{i ∈ I_freq} w(i)`. -/
  Tw : ℝ
  hTw_eq : Tw = ∑ i ∈ I_freq, w i
  /-- Dyadic convolution constant `C_conv_w > 0` (`[O4, (3.38)]: w * w ≤ C_conv_w T_w w`). -/
  Cconv_w : ℝ
  hCconv_w : 0 < Cconv_w
  /-- Dyadic weight convolution inequality `(w * w)(n) ≤ C_conv_w T_w w(n)` (`[O4, (3.38)]`). -/
  weight_conv :
    ∀ n : ℤ × ℤ,
      ∑ i ∈ I_freq, ∑ l ∈ I_freq, (if i + l = n then w i * w l else 0) ≤
        Cconv_w * Tw * w n
  /-- Current stiffness upper scale `v > 0`. -/
  v : ℝ
  hv : 0 < v
  /-- Positive rotation frequency `ω ≥ ω₀ > 0` of `ad_a` on the plane `(r, r')`. -/
  ω : ℝ
  ω₀ : ℝ
  hω₀ : 0 < ω₀
  hω : ω₀ ≤ ω
  /-- Per-mode squared current expectations `E_mode_r j n = E[|J(P_j^r ψ φ_n)|²] ≥ 0`
  and symmetrically for colour `r'`. -/
  E_mode_r : J → (ℤ × ℤ) → ℝ
  E_mode_r' : J → (ℤ × ℤ) → ℝ
  hE_mode_r : ∀ j n, 0 ≤ E_mode_r j n
  hE_mode_r' : ∀ j n, 0 ≤ E_mode_r' j n
  /-- Squared-current sums `U_r, U_{r'}` defined with the `√w(k_i)` direction squared. -/
  Ur : ℝ
  Ur' : ℝ
  hUr_eq : Ur = ∑ j : J, ∑ i ∈ I_freq, b j * (Real.sqrt (w i)) ^ 2 * E_mode_r j i
  hUr'_eq : Ur' = ∑ j : J, ∑ i ∈ I_freq, b j * (Real.sqrt (w i)) ^ 2 * E_mode_r' j i
  /-- Per-mode `L²` norms `‖J(P_j^{r'}/ω)‖₂`, `‖D_j^{(r)}‖₂` and the symmetric `r'` pair. -/
  normJ_r : J → ℝ
  normD_r : J → ℝ
  normJ_r' : J → ℝ
  normD_r' : J → ℝ
  hnormJ_r : ∀ j, 0 ≤ normJ_r j
  hnormD_r : ∀ j, 0 ≤ normD_r j
  hnormJ_r' : ∀ j, 0 ≤ normJ_r' j
  hnormD_r' : ∀ j, 0 ≤ normD_r' j
  /-- Gradient Ward constant `C₁ > 0` (`[Liu, Prop. 6.3]`). -/
  C1 : ℝ
  hC1 : 0 < C1
  /-- Hessian estimate constant `C₂ > 0` (`[Liu, (6.8)]`). -/
  C2 : ℝ
  hC2 : 0 < C2
  /-- Raw crossed-derivative constant `C₃_raw > 0` (`[Liu, (6.9)]`) before applying `w * w`. -/
  C3_raw : ℝ
  hC3_raw : 0 < C3_raw
  /-- Adjustable-accuracy error `err = O(B^{-N_*}) ≥ 0` bounded by `min(v, v³)`. -/
  err : ℝ
  herr_nonneg : 0 ≤ err
  herr_le_v : err ≤ v
  herr_le_v3 : err ≤ v ^ 3
  /-- Adjoint identity for colour `r` bounded by the weighted sum of `L²` norms. -/
  adjoint_r : Ur - err * Real.sqrt Ur ≤ ∑ j : J, b j * normJ_r j * normD_r j
  /-- Adjoint identity for colour `r'`. -/
  adjoint_r' : Ur' - err * Real.sqrt Ur' ≤ ∑ j : J, b j * normJ_r' j * normD_r' j
  /-- Gradient Ward sum bound for colour `r` (`[Liu, Prop. 6.3]`). -/
  ward_r : ∑ j : J, b j * normJ_r j ^ 2 ≤ C1 * v / ω ^ 2
  /-- Gradient Ward sum bound for colour `r'`. -/
  ward_r' : ∑ j : J, b j * normJ_r' j ^ 2 ≤ C1 * v / ω ^ 2
  /-- Second moment of `D_j` for colour `r` (`[Liu, (6.8)–(6.9)]`) with explicit 2D `i, l`
  sum-frequency `i + l` crossed sum (before regrouping by `n = i + l` and applying `w * w`). -/
  hessian_crossed_r :
    ∑ j : J, b j * normD_r j ^ 2 ≤
      C2 * v * Ur +
      C3_raw * ω ^ 2 *
        (∑ j : J, ∑ i ∈ I_freq, ∑ l ∈ I_freq,
          b j * ((Real.sqrt (w i)) ^ 2 * (Real.sqrt (w l)) ^ 2) * E_mode_r' j (i + l)) +
      err
  /-- Second moment of `D_j` for colour `r'`. -/
  hessian_crossed_r' :
    ∑ j : J, b j * normD_r' j ^ 2 ≤
      C2 * v * Ur' +
      C3_raw * ω ^ 2 *
        (∑ j : J, ∑ i ∈ I_freq, ∑ l ∈ I_freq,
          b j * ((Real.sqrt (w i)) ^ 2 * (Real.sqrt (w l)) ^ 2) * E_mode_r j (i + l)) +
      err
  /-- High-frequency cutoff tail beyond `I_freq` (`[O4, §3.6.1]`) absorbed into `err`. -/
  tail_r' :
    C3_raw * ω ^ 2 * Cconv_w * Tw *
      (∑ j : J, ∑ n ∈ (I_freq.product I_freq).image (fun p => p.1 + p.2) \ I_freq,
        b j * w n * E_mode_r' j n) ≤ err
  tail_r :
    C3_raw * ω ^ 2 * Cconv_w * Tw *
      (∑ j : J, ∑ n ∈ (I_freq.product I_freq).image (fun p => p.1 + p.2) \ I_freq,
        b j * w n * E_mode_r j n) ≤ err

attribute [instance] LiuWeightedSumInputs.fintypeJ

/-! ### Section 2.4 pinned-cell stiffness induction & `[Liu, Prop. 6.6, §7]`, hypothesis records -/

/-- Scale and error parameters governing the pinned-cell stiffness induction in Section 2. -/
structure StiffnessParams (M : PCMGroupRep) where
  /-- Single-axis constant `γ_G` of `[Liu, (2.4), Lemma 3.3(a)]` satisfying `0 < γ_G` and
  `2 γ_G ≤ c_G` (`γ_G ≤ Γ_G ≤ c_G / 2`). -/
  gammaG : ℝ
  hgammaG_pos : 0 < gammaG
  hgammaG_le : 2 * gammaG ≤ M.cG
  /-- Large fixed threshold `B₀ ≥ 16` (`[Liu, §6]`). -/
  B0 : ℝ
  hB0 : 16 ≤ B0
  /-- Orbital derivative bound `κ ≥ 1` (`[Liu, (2.1)]`). -/
  kappa : ℝ
  hkappa : 1 ≤ kappa
  /-- Scale-separation integer `b ≥ 1`. -/
  b : ℕ
  hb : 1 ≤ b
  /-- Combined long-step logarithmic loss constant `C_b ≥ 0` from the ordered-derivative
  variance gain `Var J(A) ≥ (c_G / (8π)) log L - C_b log B - C_quad (log L)² / (h + 1)`. -/
  Cb : ℝ
  hCb : 0 ≤ Cb
  /-- Quadratic log-length loss constant `C_quad ≥ 0`. -/
  Cquad : ℝ
  hCquad : 0 ≤ Cquad
  /-- Long-regime lower threshold `A₀` chosen large enough to satisfy `L ≥ B^{10 b}`,
  strict `√h` decrease, integer rounding headroom, and no negative overshoot (`§2.4`). -/
  A0 : ℝ
  hA0_scale : ((10 * (b : ℝ) + 1) ^ 2) ≤ A0
  hA0_dec : ((32 * Real.pi / M.cG) * (Cb + Cquad + M.cG / (8 * Real.pi) + 1)) ^ 2 ≤ A0
  hA0_no_overshoot : (M.cG / (8 * Real.pi)) ^ 2 ≤ A0
  /-- Prescribed target exponent `D₀ ≥ 1` for the short-step output `B^{-D₀}`. -/
  D0 : ℝ
  hD0 : 1 ≤ D0
  /-- Short-step total log-length constant `C_short ≥ 0` (`[Liu, Prop. 6.6]`). -/
  Cshort : ℝ
  hCshort : 0 ≤ Cshort
  /-- `B₀` is large enough that accumulated telescoping, short-step, and prefix errors stay
  below the `2 B` headroom of `[Liu, (6.2)]` (`§2.4`). -/
  hB0_headroom : ∀ B ≥ B0,
    Cshort * (Real.log B) ^ 2 +
      (256 * Real.pi ^ 2 / M.cG ^ 2) * (Cb + Cquad + M.cG / (8 * Real.pi)) *
        Real.sqrt (B * Real.log B) +
      (8 * Real.pi / M.cG) * (Cb + Cquad + M.cG / (8 * Real.pi) + A0) * Real.log B + 2 ≤ B

/-- Scale parameter `B(β) = max B₀ (1 + β κ)` of Section 2.1. -/
noncomputable def stiffnessB {M : PCMGroupRep} (P : StiffnessParams M) (β : ℝ) : ℝ :=
  max P.B0 (1 + β * P.kappa)

/-- Size-induction constant `C_* = 8π / γ_G + 2` of `[Liu, (6.2)]`. -/
noncomputable def sizeConstCstar {M : PCMGroupRep} (P : StiffnessParams M) : ℝ :=
  8 * Real.pi / P.gammaG + 2

/-- Constant `C` in the bound `log R ≤ (8π / c_G) β + C √(B log B)` for the final side `R` of the long
and short steps. It has the form of the first bound of `[Liu, (6.1)]`, and it depends only on the
constants that are fixed before `B₀` (TeX 785 to 814). -/
noncomputable def sizeErrorConst (cG Cb Cquad A0 Cshort : ℝ) : ℝ :=
  (256 * Real.pi ^ 2 / cG ^ 2) * (Cb + Cquad + cG / (8 * Real.pi)) +
    (8 * Real.pi / cG) * (Cb + Cquad + cG / (8 * Real.pi) + A0) + 8 * Cshort + 1

/-- Next stiffness upper bound produced by one all-axis long step of log-length `L_log`. -/
noncomputable def longStepNext {M : PCMGroupRep} (P : StiffnessParams M) (β h L_log : ℝ) : ℝ :=
  h - ((M.cG / (8 * Real.pi)) * L_log - P.Cb * Real.log (stiffnessB P β) -
    P.Cquad * L_log ^ 2 / (h + 1))

/-! ### Concrete pinned square-cell Hessian (`§2.1`, `[Liu, §§4, 6]`) -/

/-- Exact real Lie algebra `𝔤 = T_1(ρ(G)) ⊆ u(repDim)` via `NormedSpace.exp`. -/
def IsInLieAlg (M : PCMGroupRep) (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : Prop :=
  Xᴴ = -X ∧ ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)

/-- Pinned square cell sites `{0, ..., R} × {0, ..., R} ⊂ ℤ²`. -/
def cellSites (R : ℕ) : Finset LatticeSite :=
  Finset.Icc (0 : ℤ) (R : ℤ) ×ˢ Finset.Icc (0 : ℤ) (R : ℤ)

/-- Boundary (ring) sites of the `R × R` pinned square cell. -/
def cellBoundary (R : ℕ) : Finset LatticeSite :=
  (cellSites R).filter (fun p => p.1 = 0 ∨ p.1 = (R : ℤ) ∨ p.2 = 0 ∨ p.2 = (R : ℤ))

/-- Interior (free) sites of the `R × R` pinned square cell. -/
def cellInterior (R : ℕ) : Finset LatticeSite :=
  cellSites R \ cellBoundary R

/-- Horizontal edge set `{(x, y) | 0 ≤ x < R, 0 ≤ y ≤ R}` of the `R × R` cell. -/
def cellHorizEdges (R : ℕ) : Finset LatticeSite :=
  Finset.Ico (0 : ℤ) (R : ℤ) ×ˢ Finset.Icc (0 : ℤ) (R : ℤ)

/-- Vertical edge set `{(x, y) | 0 ≤ x ≤ R, 0 ≤ y < R}` of the `R × R` cell. -/
def cellVertEdges (R : ℕ) : Finset LatticeSite :=
  Finset.Icc (0 : ℤ) (R : ℤ) ×ˢ Finset.Ico (0 : ℤ) (R : ℤ)

/-- Halved tangential boundary weight for a horizontal edge at height `y`: `1/2` on `y ∈ {0, R}`,
`1` in the interior (`§2.1`). -/
noncomputable def horizEdgeWeight (R : ℕ) (p : LatticeSite) : ℝ :=
  if p.2 = 0 ∨ p.2 = (R : ℤ) then (1 / 2 : ℝ) else 1

/-- Halved tangential boundary weight for a vertical edge at column `x`: `1/2` on `x ∈ {0, R}`,
`1` in the interior (`§2.1`). -/
noncomputable def vertEdgeWeight (R : ℕ) (p : LatticeSite) : ℝ :=
  if p.1 = 0 ∨ p.1 = (R : ℤ) then (1 / 2 : ℝ) else 1

/-- Permitted pinned square-cell parameters on the `R × R` cell: arbitrary boundary spins and
arbitrary signed edge couplings `|β_e| ≤ β`. -/
structure PinnedCellData (M : PCMGroupRep) (β : ℝ) (R : ℕ) where
  pinValues : LatticeSite → M.G
  horizCoupling : LatticeSite → ℝ
  vertCoupling : LatticeSite → ℝ
  horiz_bound : ∀ p, |horizCoupling p| ≤ β
  vert_bound : ∀ p, |vertCoupling p| ≤ β

/-- Extend interior spins `η` by `C.pinValues` on the boundary of the `R × R` cell. -/
def PinnedCellData.extendConfig {M : PCMGroupRep} {β : ℝ} {R : ℕ}
    (C : PinnedCellData M β R) (η : {x // x ∈ cellInterior R} → M.G) : LatticeConfig M.G :=
  fun x => if hx : x ∈ cellInterior R then η ⟨x, hx⟩ else C.pinValues x

/-- Boltzmann weight on the pinned `R × R` cell with halved tangential boundary weights. -/
noncomputable def pinnedCellBoltzmann (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C : PinnedCellData M β R) (η : {x // x ∈ cellInterior R} → M.G) : ℝ :=
  let ω := C.extendConfig η
  Real.exp (
    (∑ p ∈ cellHorizEdges R,
      horizEdgeWeight R p * C.horizCoupling p * M.interaction (ω p) (ω (p.1 + 1, p.2))) +
    (∑ p ∈ cellVertEdges R,
      vertEdgeWeight R p * C.vertCoupling p * M.interaction (ω p) (ω (p.1, p.2 + 1))))

/-- Partition function of the pinned `R × R` cell. -/
noncomputable def pinnedCellZ (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C : PinnedCellData M β R) : ℝ :=
  ∫ η : {x // x ∈ cellInterior R} → M.G,
    pinnedCellBoltzmann M C η ∂(M.productHaar {x // x ∈ cellInterior R})

/-- Real expectation of `f` under the pinned `R × R` cell Boltzmann measure. -/
noncomputable def pinnedCellExpect (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C : PinnedCellData M β R) (f : LatticeConfig M.G → ℝ) : ℝ :=
  (pinnedCellZ M C)⁻¹ *
    ∫ η : {x // x ∈ cellInterior R} → M.G,
      pinnedCellBoltzmann M C η * f (C.extendConfig η)
      ∂(M.productHaar {x // x ∈ cellInterior R})

/-- Current `X_R(A)` on the pinned `R × R` cell for a constant field `A = (A₁, A₂) ∈ 𝔤²`. -/
noncomputable def pinnedCellCurrent (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C : PinnedCellData M β R)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ω : LatticeConfig M.G) : ℝ :=
  -((1 : ℝ) / (R : ℝ)) * (
    (∑ p ∈ cellHorizEdges R,
      horizEdgeWeight R p * C.horizCoupling p *
        ((M.ρ (ω p))ᴴ * A₁ * M.ρ (ω (p.1 + 1, p.2))).trace.re) +
    (∑ p ∈ cellVertEdges R,
      vertEdgeWeight R p * C.vertCoupling p *
        ((M.ρ (ω p))ᴴ * A₂ * M.ρ (ω (p.1, p.2 + 1))).trace.re))

/-- Contact (second derivative of energy) `K_R(A)` on the pinned `R × R` cell for `A = (A₁, A₂)`. -/
noncomputable def pinnedCellContact (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C : PinnedCellData M β R)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ω : LatticeConfig M.G) : ℝ :=
  -((1 : ℝ) / ((R : ℝ) ^ 2)) * (
    (∑ p ∈ cellHorizEdges R,
      horizEdgeWeight R p * C.horizCoupling p *
        ((M.ρ (ω p))ᴴ * (A₁ * A₁) * M.ρ (ω (p.1 + 1, p.2))).trace.re) +
    (∑ p ∈ cellVertEdges R,
      vertEdgeWeight R p * C.vertCoupling p *
        ((M.ρ (ω p))ᴴ * (A₂ * A₂) * M.ρ (ω (p.1, p.2 + 1))).trace.re))

/-- Exact pinned-cell Hessian `H_R(A, A) = E[K_R(A)] - Var(X_R(A))` (`§2.1`). -/
noncomputable def pinnedCellHessian (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C : PinnedCellData M β R)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ℝ :=
  let mX := pinnedCellExpect M C (pinnedCellCurrent M C A₁ A₂)
  pinnedCellExpect M C (pinnedCellContact M C A₁ A₂) -
    pinnedCellExpect M C (fun ω => (pinnedCellCurrent M C A₁ A₂ ω - mX) ^ 2)

/-- Set of all pinned-cell Hessian values over permitted pins, couplings `|β_e| ≤ β`, and
unit constant fields `A = (A₁, A₂) ∈ 𝔤²` (`|A₁|² + |A₂|² = 1`). -/
def pinnedCellHessianSet (M : PCMGroupRep) (β : ℝ) (R : ℕ) : Set ℝ :=
  {h : ℝ | ∃ (C : PinnedCellData M β R)
      (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      IsInLieAlg M A₁ ∧ IsInLieAlg M A₂ ∧
      frobNormSq A₁ + frobNormSq A₂ = 1 ∧
      h = pinnedCellHessian M C A₁ A₂}

/-- Concrete uniform pinned-cell Hessian supremum `sup H_R(A, A)` (`§2.1`). -/
noncomputable def concretePinnedHessianSup (M : PCMGroupRep) (β : ℝ) (R : ℕ) : ℝ :=
  sSup (pinnedCellHessianSet M β R)

/-- External `[Liu, §§6–7]` pinned-cell Hessian and disagreement-percolation inputs for
Proposition 2.1 (`prop:screen`), operating directly on the CONCRETE finite-volume Boltzmann
expectation `finVolExpect M G_sub F` and CONCRETE Haar average `HasZeroLeftOrRightAvg M F`.
Disagreement percolation requires an actual integer cell scale `R ≥ 1` with both properties of
`[Liu, (6.1)]`: `log R ≤ (8π / c_G) β + C √(B log B)` and `pinnedHessianSup β R ≤ B^{-D₀}`.

The record requires only the laws written in its fields. The comments say which object each field is in the model
application, where the record is constructed. -/
structure ScreeningExternalInputs (M : PCMGroupRep) where
  /-- Stiffness induction parameters. -/
  stiff : StiffnessParams M
  /-- Uniform pinned-cell Hessian stiffness bound `h(β, R)` at integer cell radius `R ≥ 1`. -/
  pinnedHessianSup : ℝ → ℕ → ℝ
  /-- Base bound at cell radius `R = 1` from `|β_e| ≤ β`. -/
  pinnedHessian_init : ∀ β > 0, pinnedHessianSup β 1 ≤ β
  /-- Nonnegativity of the pinned-cell Hessian supremum. -/
  pinnedHessian_nonneg : ∀ β > 0, ∀ R : ℕ, 1 ≤ R → 0 ≤ pinnedHessianSup β R
  /-- Ordered-score quadratic gain `Λ(β, R, L, h) > 0`, cross-covariance norm `T(β, R, L, h)`,
  truncation error `eps(β, R, L, h) ≥ 0`, and variance prefactor `Cvar(β, R, L, h) ≥ 1` on the
  pinned cell law at `v = h + 1` (`§2.3–2.4`). Because `Cvar ≥ 1` and
  `v = h + 1` enters `H = v - Var J` explicitly, the unit slack `+ 1` is accounted for directly
  and absorbed via `1 ≤ Real.log B` rather than via a trivial `Cvar = 0` scalar shortcut. -/
  scoreLambda : ℝ → ℕ → ℕ → ℝ → ℝ
  scoreCrossT : ℝ → ℕ → ℕ → ℝ → ℝ
  scoreEps : ℝ → ℕ → ℕ → ℝ → ℝ
  scoreCvar : ℝ → ℕ → ℕ → ℝ → ℝ
  score_moment_pos :
    ∀ β > 0, ∀ (R L : ℕ) (h : ℝ),
      1 ≤ R → 1 ≤ L →
      pinnedHessianSup β R ≤ h →
      stiff.A0 * Real.log (stiffnessB stiff β) ≤ h →
      h ≤ stiffnessB stiff β →
      10 * (stiff.b : ℝ) * Real.log (stiffnessB stiff β) ≤ Real.log (L : ℝ) →
      Real.log (L : ℝ) ≤ h →
      Real.log (2 + ((R * L : ℕ) : ℝ)) ≤ sizeConstCstar stiff * stiffnessB stiff β →
      0 < scoreLambda β R L h ∧ 0 ≤ scoreEps β R L h ∧ 1 ≤ scoreCvar β R L h
  score_moment_lower :
    ∀ β > 0, ∀ (R L : ℕ) (h : ℝ),
      1 ≤ R → 1 ≤ L →
      pinnedHessianSup β R ≤ h →
      stiff.A0 * Real.log (stiffnessB stiff β) ≤ h →
      h ≤ stiffnessB stiff β →
      10 * (stiff.b : ℝ) * Real.log (stiffnessB stiff β) ≤ Real.log (L : ℝ) →
      Real.log (L : ℝ) ≤ h →
      Real.log (2 + ((R * L : ℕ) : ℝ)) ≤ sizeConstCstar stiff * stiffnessB stiff β →
      let v := h + 1
      let Λ := scoreLambda β R L h
      let T := scoreCrossT β R L h
      let eps := scoreEps β R L h
      let Cvar := scoreCvar β R L h
      (M.cG / (8 * Real.pi)) * Real.log (L : ℝ) -
          (stiff.Cb - 1) * Real.log (stiffnessB stiff β) -
          stiff.Cquad * (Real.log (L : ℝ)) ^ 2 / v ≤
        Λ / 2 - eps / v - (Cvar / 4) * (T ^ 2 / v + 1)
  hessian_from_variance :
    ∀ β > 0, ∀ (R L : ℕ) (h : ℝ),
      1 ≤ R → 1 ≤ L →
      pinnedHessianSup β R ≤ h →
      stiff.A0 * Real.log (stiffnessB stiff β) ≤ h →
      h ≤ stiffnessB stiff β →
      10 * (stiff.b : ℝ) * Real.log (stiffnessB stiff β) ≤ Real.log (L : ℝ) →
      Real.log (L : ℝ) ≤ h →
      Real.log (2 + ((R * L : ℕ) : ℝ)) ≤ sizeConstCstar stiff * stiffnessB stiff β →
      let v := h + 1
      let Λ := scoreLambda β R L h
      let T := scoreCrossT β R L h
      let eps := scoreEps β R L h
      let Cvar := scoreCvar β R L h
      pinnedHessianSup β (R * L) ≤
        v - (v * Λ - eps) ^ 2 / (2 * v ^ 2 * Λ + Cvar * (v * T ^ 2 + v ^ 2))
  /-- Result of all short steps (`[Liu, §6.9]`): from `pinnedHessianSup β R ≤ A₀ log B` to
  `B^{-D₀}` at an integer scale `R * L_s` with `log L_s ≤ C_short (log B)²`. -/
  short_step_from_liu :
    ∀ β > 0, ∀ (R : ℕ),
      1 ≤ R →
      pinnedHessianSup β R ≤ stiff.A0 * Real.log (stiffnessB stiff β) →
      Real.log (2 + (R : ℝ)) + stiff.Cshort * (Real.log (stiffnessB stiff β)) ^ 2 ≤
        sizeConstCstar stiff * stiffnessB stiff β →
      ∃ L_s : ℕ, 1 ≤ L_s ∧
        Real.log (L_s : ℝ) ≤ stiff.Cshort * (Real.log (stiffnessB stiff β)) ^ 2 ∧
        pinnedHessianSup β (R * L_s) ≤ (stiffnessB stiff β) ^ (-stiff.D0)
  /-- Coarse-site disagreement percolation log-loss constant `C_perc ≥ 0` (`[Liu, §7]`). -/
  Cperc : ℝ
  hCperc : 0 ≤ Cperc
  /-- Uniform prefactor `C_screen > 0` in finite-volume screening (`[Liu, §7]`). -/
  Cscreen : ℝ
  hCscreen : 0 < Cscreen
  /-- Disagreement percolation (`[Liu, §7]`): once an integer cell scale `R ≥ 1` achieves both
  properties of `[Liu, (6.1)]`, `pinnedHessianSup β R ≤ B^{-D₀}` and
  `log R ≤ (8π / c_G) β + C √(B log B)`, there exists `a > 0` with
  `-log a ≤ log R + C_perc log B` controlling ALL concrete finite-volume Boltzmann expectations
  `finVolExpect M G_sub F` of bounded measurable observables with concrete zero left/right
  Haar average. -/
  percolation_from_hessian :
    ∀ β > 0, ∀ (R : ℕ),
      1 ≤ R →
      pinnedHessianSup β R ≤ (stiffnessB stiff β) ^ (-stiff.D0) →
      Real.log (R : ℝ) ≤ (8 * Real.pi / M.cG) * β +
        sizeErrorConst M.cG stiff.Cb stiff.Cquad stiff.A0 stiff.Cshort *
          Real.sqrt (stiffnessB stiff β * Real.log (stiffnessB stiff β)) →
      ∃ a : ℝ, 0 < a ∧
        -Real.log a ≤ Real.log (R : ℝ) + Cperc * Real.log (stiffnessB stiff β) ∧
        ∀ (G_sub : FiniteSubgraphData M β) (A : Finset LatticeSite) (r : ℕ)
          (F : LocalObs M.G) (normF : ℝ),
          A ⊆ G_sub.sites →
          SetsSeparatedBy A G_sub.pins r →
          Measurable F →
          SupportedOn A F →
          BoundedObs normF F →
          0 ≤ normF →
          HasZeroLeftOrRightAvg M F →
          ‖finVolExpect M G_sub F‖ ≤
            Cscreen * (A.card : ℝ) * normF * Real.exp (-a * (r : ℝ))

/-! ### Section 3, hypothesis records: coupling-dependent block Markov kernels & retained density class -/

/-- Canonical coupling-step drift rate `γ = c_G log L / (8π)` (§3). -/
noncomputable def blockGamma (M : PCMGroupRep) (L : ℕ) : ℝ :=
  M.cG * Real.log (L : ℝ) / (8 * Real.pi)

/-- Reference coupling level `H_j = H + γ j` (§3). -/
noncomputable def blockHj (M : PCMGroupRep) (L : ℕ) (H : ℝ) (j : ℕ) : ℝ :=
  H + blockGamma M L * (j : ℝ)

/-- Terminal chord cutoff `t_H = H^{-1/2} (log H)^P` (§3, Corollary 3.2). -/
noncomputable def terminalCutoff (P H : ℝ) : ℝ :=
  H ^ (-(1 / 2 : ℝ)) * (Real.log H) ^ P

/-- Admitted dyadic terminal periods `m = 2^p ≥ 4` (`§3`, `§5.1`, closed under doubling `m ↦ 2m`). -/
def IsAdmittedPeriod (m : ℕ) : Prop :=
  ∃ p : ℕ, 2 ≤ p ∧ m = 2 ^ p

/-- Scale-dependent admitted dyadic periods at coupling scale `H`: `m = 2^p ≥ 4` and
`m ≥ C_adm ⌈(log H)²⌉` (`§3`), closed under multiplication by any dyadic `L = 2^q`. -/
def IsAdmittedPeriodAt (C_adm H : ℝ) (m : ℕ) : Prop :=
  IsAdmittedPeriod m ∧ C_adm * (Nat.ceil ((Real.log H) ^ 2) : ℝ) ≤ (m : ℝ)

/-- Torus side length `m · L^k` defined recursively so `torusDim m L (k + 1) = torusDim m L k * L`
definitionally (avoiding casts in iterated block Markov kernels). -/
def torusDim (m L : ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 => torusDim m L k * L

instance torusDim_neZero (m L : ℕ) [NeZero m] [NeZero L] : ∀ k, NeZero (torusDim m L k)
  | 0 => by dsimp only [torusDim]; infer_instance
  | k + 1 => by
      have : NeZero (torusDim m L k) := torusDim_neZero m L k
      dsimp only [torusDim]
      infer_instance

/-- Recursive `N`-step composition of coupling-dependent one-step block Markov kernels via
`Kernel.comp`. Here `bRev r` is the inverse coupling applied at step `N - 1 - r` (mapping
`torusDim m L (r + 1) → torusDim m L r`), so `N` steps apply `b_0, b_1, ..., b_{N-1}` in order. -/
noncomputable def iterateBlockKernelsTraj {M : PCMGroupRep} (L : ℕ) [NeZero L]
    (oneStep : ∀ (m : ℕ) [NeZero m], ℝ → Kernel (TorusConfig M (m * L)) (TorusConfig M m))
    (m : ℕ) [NeZero m] (bRev : ℕ → ℝ) :
    ∀ N : ℕ, Kernel (TorusConfig M (torusDim m L N)) (TorusConfig M m)
  | 0 => Kernel.id
  | r + 1 =>
      Kernel.comp (iterateBlockKernelsTraj L oneStep m bRev r)
        (oneStep (torusDim m L r) (bRev r))

instance iterateBlockKernelsTraj_isMarkov {M : PCMGroupRep} (L : ℕ) [NeZero L]
    (oneStep : ∀ (m : ℕ) [NeZero m], ℝ → Kernel (TorusConfig M (m * L)) (TorusConfig M m))
    [∀ (m : ℕ) [NeZero m] (b : ℝ), IsMarkovKernel (oneStep m b)]
    (m : ℕ) [NeZero m] (bRev : ℕ → ℝ) :
    ∀ N : ℕ, IsMarkovKernel (iterateBlockKernelsTraj L oneStep m bRev N)
  | 0 => by
      dsimp only [iterateBlockKernelsTraj, torusDim]
      exact (inferInstance : IsMarkovKernel (Kernel.id : Kernel (TorusConfig M m) (TorusConfig M m)))
  | r + 1 => by
      have : IsMarkovKernel (iterateBlockKernelsTraj L oneStep m bRev r) :=
        iterateBlockKernelsTraj_isMarkov L oneStep m bRev r
      dsimp only [iterateBlockKernelsTraj]
      exact Kernel.IsMarkovKernel.comp
        (iterateBlockKernelsTraj L oneStep m bRev r) (oneStep (torusDim m L r) (bRev r))

/-- Coordinates inside a single `L^N × L^N` microscopic ancestral block (`§5.3`). -/
abbrev AncestralSite (L N : ℕ) := Fin (L ^ N) × Fin (L ^ N)

/-- Block-shifted ancestral configuration read from `ω : LatticeConfig M.G` at block origin
`(ox, oy) ∈ ℤ²`. -/
def readAncestralBlock {G : Type} (L N : ℕ) (ox oy : ℤ) (ω : LatticeConfig G) :
    AncestralSite L N → G :=
  fun p => ω (ox + (p.1.val : ℤ), oy + (p.2.val : ℤ))

/-- External `[O4, §§4–5, App. A–D]` coupling-dependent group-target block-observation Markov
kernel and renewed density class on concrete torus configurations `V : TorusConfig M m` for
admitted dyadic periods `IsAdmittedPeriod m`, together with the trajectory-indexed single-block
ancestral kernel (`§5.1`, `§5.3`) and compact Lie group small-ball Haar volume.

The record requires only the laws written in its fields. The comments say which object each field is in the model
application, where the record is constructed. -/
structure BlockClosureExternalInputs (M : PCMGroupRep) where
  /-- Chosen dyadic blocking factor `L = 2^q ≥ 2` (`§3`). -/
  L : ℕ
  hL : 2 ≤ L
  hL_dyadic : ∃ q : ℕ, 1 ≤ q ∧ L = 2 ^ q
  [L_neZero : NeZero L]
  /-- Period admission constant `C_adm > 0` (`m ≥ C_adm ⌈(log H)²⌉`, `§3`). -/
  C_adm : ℝ
  hC_adm : 0 < C_adm
  /-- Chosen polylogarithmic exponent `P ≥ 2`. -/
  P : ℝ
  hP : 2 ≤ P
  /-- Lower threshold `H₀ ≥ 8` on `H`. -/
  H0 : ℝ
  hH0 : 8 ≤ H0
  /-- Step constant `C_L > 0`. -/
  CL : ℝ
  hCL : 0 < CL
  /-- Period-independent bulk leading drift sequence `α_h`. -/
  alpha : ℕ → ℝ
  /-- Period-independent bulk subleading sequence `κ_h`. -/
  kappa_seq : ℕ → ℝ
  /-- Uniform bound `|α_h| + |κ_h| ≤ C_L`. -/
  alpha_kappa_bound : ∀ h, |alpha h| + |kappa_seq h| ≤ CL
  /-- Exponential convergence of BOTH bulk canonical coefficients `α_h → α_lim` AND
  `κ_h → κ_lim` in `h` (rate `ρ_conv ∈ [0, 1)`). -/
  alpha_lim : ℝ
  kappa_lim : ℝ
  Cconv : ℝ
  hCconv : 0 ≤ Cconv
  rho_conv : ℝ
  hrho_nonneg : 0 ≤ rho_conv
  hrho_lt_one : rho_conv < 1
  alpha_exp_conv : ∀ h : ℕ, |alpha h - alpha_lim| ≤ Cconv * rho_conv ^ h
  kappa_exp_conv : ∀ h : ℕ, |kappa_seq h - kappa_lim| ≤ Cconv * rho_conv ^ h
  /-- Bulk extracted remainder `Δ(h, H_j, b)` (common across admitted periods). -/
  delta_rem : ℕ → ℝ → ℝ → ℝ
  /-- Remainder bound `|Δ| ≤ C_L H_j^{-1.05}` on `[H_j / 2, 2 H_j]`. -/
  delta_bound :
    ∀ h Hj b, H0 ≤ Hj → Hj / 2 ≤ b → b ≤ 2 * Hj →
      |delta_rem h Hj b| ≤ CL * Hj ^ (-(1.05 : ℝ))
  /-- Concrete coupling-dependent one-step group-target block-observation Markov kernel
  `Q_{m, b} : TorusConfig M (m * L) ⇝ TorusConfig M m` (`§3`, observation density `∝ exp(-b ‖V - U‖² / 2)`). -/
  oneStepBlockKernel : ∀ (m : ℕ) [NeZero m], ℝ →
    Kernel (TorusConfig M (m * L)) (TorusConfig M m)
  [oneStep_isMarkov : ∀ (m : ℕ) [NeZero m] (b : ℝ), IsMarkovKernel (oneStepBlockKernel m b)]
  /-- Retained kinetic energy `E_{h, t}(V)` on an `m × m` torus configuration `V`. -/
  retainedEnergy : ∀ (m : ℕ) [NeZero m], ℕ → ℝ → TorusConfig M m → ℝ
  /-- Retained seven-list + regular error `R_{h, t, b}(V)` on `V` (carrying cutoff `t`). -/
  retainedError : ∀ (m : ℕ) [NeZero m], ℕ → ℝ → ℝ → TorusConfig M m → ℝ
  /-- Retained bad-edge cover factor `Ξ_{h, t, b}(V)` on `V` (carrying cutoff `t`). -/
  retainedCover : ∀ (m : ℕ) [NeZero m], ℕ → ℝ → ℝ → TorusConfig M m → ℝ
  /-- Measurability of the retained weight components. -/
  retainedEnergy_meas : ∀ (m : ℕ) [NeZero m] (h : ℕ) (t : ℝ), Measurable (retainedEnergy m h t)
  retainedError_meas : ∀ (m : ℕ) [NeZero m] (h : ℕ) (t b : ℝ), Measurable (retainedError m h t b)
  retainedCover_meas : ∀ (m : ℕ) [NeZero m] (h : ℕ) (t b : ℝ), Measurable (retainedCover m h t b)
  /-- At initial depth `h = 0`, the regular/seven-list error `R_{0, t, β} = 0` vanishes and the
  total represented weight `W_{0, t, β}(V)` equals the exact bare torus Boltzmann weight
  `torusBoltzmannWeight M m β V`, with the cutoff-dependent cover `Ξ_{0, t, β}(V)` absorbing
  the exact bad-edge mask difference (`§3`). -/
  initial_error_zero : ∀ (m : ℕ) [NeZero m] (t β : ℝ) (V : TorusConfig M m),
    retainedError m 0 t β V = 0
  initial_weight_eq : ∀ (m : ℕ) [NeZero m] (t β : ℝ) (V : TorusConfig M m),
    retainedDensityWeight β (retainedEnergy m 0 t) (retainedError m 0 t β) (retainedCover m 0 t β) V =
      torusBoltzmannWeight M m β V
  /-- One-step group-target block-integration renewal on scale-admitted dyadic periods
  `IsAdmittedPeriodAt C_adm H_j m`, conditional on all 4 target-manifold geometric checks
  (skew-Hermitian relative chart parity, normal-tangent orthogonality, convex block-mean chord
  bound, and small-ball capped-chord bound `≤ 8 m² / H`), discharged in Lean via
  `group_block_geometry_checks`. -/
  one_step_density_renewal :
    (∀ (A X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ), Xᴴ = -X →
      frobInner (Aᴴ - 1) X = -frobInner (A - 1) X) →
    (∀ (gSub : Set (Matrix (Fin M.repDim) (Fin M.repDim) ℂ))
      (v w : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      v ∈ gSub → (∀ X ∈ gSub, frobInner w X = 0) → frobInner v w = 0) →
    (∀ {ι : Type} [Fintype ι] {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      (b_wt : ι → ℝ) (q : ι → E),
      (∀ x, 0 ≤ b_wt x) → (∑ x : ι, b_wt x = 1) →
      ∑ z : ι, b_wt z * ‖(∑ x : ι, b_wt x • q x) - q z‖ ≤
        ∑ x : ι, ∑ z : ι, b_wt x * b_wt z * ‖q x - q z‖) →
    (∀ (m : ℕ) [NeZero m] (H t : ℝ) (V : TorusConfig M m),
      0 < H → torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
      torusCappedChordSum M t V ≤ 8 * (m : ℝ) ^ 2 / H) →
    ∀ (m : ℕ) [NeZero m] (h j : ℕ) (H b : ℝ),
      IsAdmittedPeriodAt C_adm (blockHj M L H j) m → 1 ≤ j → H0 ≤ H →
      blockHj M L H j / 2 ≤ b → b ≤ 2 * blockHj M L H j →
      let Hj := blockHj M L H j
      let Hprev := blockHj M L H (j - 1)
      let t_in := terminalCutoff P Hj
      let t_out := terminalCutoff P Hprev
      let b' := b + alpha h + kappa_seq h / b + delta_rem h Hj b
      let W_in := retainedDensityWeight b (retainedEnergy (m * L) h t_in)
        (retainedError (m * L) h t_in b) (retainedCover (m * L) h t_in b)
      let W_out := retainedDensityWeight b' (retainedEnergy m (h + 1) t_out)
        (retainedError m (h + 1) t_out b') (retainedCover m (h + 1) t_out b')
      let Z_in := ∫ V, W_in V ∂(M.productHaar (TorusSite (m * L)))
      let Z_out := ∫ V, W_out V ∂(M.productHaar (TorusSite m))
      0 < Z_in ∧ 0 < Z_out ∧
      ((M.productHaar (TorusSite (m * L))).withDensity
        (fun V => ENNReal.ofReal (W_in V / Z_in))).bind (oneStepBlockKernel m b) =
      (M.productHaar (TorusSite m)).withDensity
        (fun V => ENNReal.ofReal (W_out V / Z_out))
  /-- Direct kinetic lower constant `d₀ > 0` (`E_{h, t}(V) ≥ d₀ ∑_e min(r_e², t r_e)`). -/
  d0 : ℝ
  hd0 : 0 < d0
  /-- Regular-error cap `C_R ≥ 0` (`|R(V)| ≤ C_R m²`). -/
  CR : ℝ
  hCR : 0 ≤ CR
  /-- Cover-factor cap `C_Xi ≥ 0` (`0 ≤ Ξ(V) ≤ exp(C_Xi m²)`). -/
  CXi : ℝ
  hCXi : 0 ≤ CXi
  /-- Small-ball kinetic constant `C_E ≥ 0` (`E_{h, t}(V) ≤ C_E m² / H` on `max |V_X - I| ≤ H^{-1/2}`). -/
  CE : ℝ
  hCE : 0 ≤ CE
  /-- Direct kinetic lower bound on every configuration `V`. -/
  energy_lower :
    ∀ (m : ℕ) [NeZero m] (h : ℕ) (t : ℝ) (V : TorusConfig M m),
      0 < t → d0 * torusCappedChordSum M t V ≤ retainedEnergy m h t V
  /-- Regular-error bound `|R_{h, t_H, b}(V)| ≤ C_R m²` in the renewed density class. -/
  error_bound :
    ∀ (m : ℕ) [NeZero m] (h : ℕ) (H b : ℝ) (V : TorusConfig M m),
      H0 ≤ H → H / 2 ≤ b → b ≤ 2 * H →
      |retainedError m h (terminalCutoff P H) b V| ≤ CR * (m : ℝ) ^ 2
  /-- Nonnegativity and exponential volume cap on `Ξ_{h, t, b}(V)`. -/
  cover_nonneg :
    ∀ (m : ℕ) [NeZero m] (h : ℕ) (t b : ℝ) (V : TorusConfig M m),
      0 ≤ retainedCover m h t b V
  cover_upper :
    ∀ (m : ℕ) [NeZero m] (h : ℕ) (H b : ℝ) (V : TorusConfig M m),
      H0 ≤ H → H / 2 ≤ b → b ≤ 2 * H →
      retainedCover m h (terminalCutoff P H) b V ≤ Real.exp (CXi * (m : ℝ) ^ 2)
  /-- On the small-ball product set `max_X ‖ρ(V_X) - I‖_HS ≤ H^{-1/2}`, all chords stay
  below `t_H` so `Ξ_{h, t_H, b}(V) = 1` and `E_{h, t_H}(V) ≤ C_E m² / H` (`§3`). -/
  small_ball_cover_one :
    ∀ (m : ℕ) [NeZero m] (h : ℕ) (H b : ℝ) (V : TorusConfig M m),
      H0 ≤ H → H / 2 ≤ b → b ≤ 2 * H →
      torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
      retainedCover m h (terminalCutoff P H) b V = 1 ∧
      retainedEnergy m h (terminalCutoff P H) V ≤ CE * (m : ℝ) ^ 2 / H
  /-- Compact Lie group small-ball Haar volume lower bound (`§5.1`, smooth coordinates at `1`):
  `c_haar * r^d ≤ λ({g ∈ G | δ(g, 1) ≤ r})` for all `0 < r ≤ 1`. -/
  c_haar : ℝ
  hc_haar : 0 < c_haar
  small_ball_haar_vol :
    ∀ r : ℝ, 0 < r → r ≤ 1 →
      c_haar * r ^ M.dim ≤ (M.haarProb {g : M.G | M.chordDist g 1 ≤ r}).toReal
  /-- Trajectory-indexed single-block ancestral observation Markov kernel
  `Q_{β, H, N} : (L^N × L^N → G) ⇝ G` obtained by composing all `N` steps with the exact
  running coupling history `b_0, ..., b_{N-1}` inside a single `L^N × L^N` block (`§5.1`, `§5.3`). -/
  ancestralKernel : ℝ → ℝ → ∀ (N : ℕ), Kernel (AncestralSite L N → M.G) M.G
  [ancestral_isMarkov : ∀ (β H : ℝ) (N : ℕ), IsMarkovKernel (ancestralKernel β H N)]
  /-- `G_eff`-equivariance of `ancestralKernel`: integrating a continuous test `g : G → ℂ`
  commutes with the simultaneous diagonal action of `EffectiveGroup M.G` (`§5.3`). -/
  ancestral_geff_equivariant :
    ∀ (β H : ℝ) (N : ℕ) (q : EffectiveGroup M.G) (g : C(M.G, ℂ)) (cfg : AncestralSite L N → M.G),
      ∫ v, g (effectiveAct q v) ∂(ancestralKernel β H N cfg) =
        ∫ v, g v ∂(ancestralKernel β H N (fun p => effectiveAct q (cfg p)))
  /-- Law of two neighbouring block values after `N` steps (`§5.1`, `§5.3`): for a translation-invariant `μ`, an
  admitted period and a pair that does not cross the edge of the torus, it is the average over `μ` of the product of
  the two ancestral kernels. -/
  iterated_block_edge_marginal :
    ∀ (m : ℕ) [NeZero m] (β H : ℝ) (N : ℕ) (μ : Measure (LatticeConfig M.G))
      [IsProbabilityMeasure μ] (dir : CoordDir),
      IsAdmittedPeriodAt C_adm β m →
      IsTranslationInvariant M μ →
      ∀ (x : TorusSite m),
        (match dir with
          | .time => x.1.val + 1 < m
          | .space => x.2.val + 1 < m) →
        let step := match dir with | .time => stepX m | .space => stepY m
        let ox : ℤ := match dir with | .time => (L ^ N : ℤ) | .space => 0
        let oy : ℤ := match dir with | .time => 0 | .space => (L ^ N : ℤ)
        let bSeq : ℕ → ℝ := Nat.rec β (fun k bk =>
          let Hj := blockHj M L H (N - k)
          bk + alpha k + kappa_seq k / bk + delta_rem k Hj bk)
        ∀ (φ : M.G → M.G → ℝ), Measurable (Function.uncurry φ) → (∃ C, ∀ u v, |φ u v| ≤ C) →
          (∫ V, φ (V x) (V (x + step)) ∂(
              (squareMarginal M (torusDim m L N) μ).bind
                (iterateBlockKernelsTraj L oneStepBlockKernel m (fun r => bSeq (N - 1 - r)) N))) =
          ∫ ω, (∫ u, ∫ v, φ u v
            ∂(ancestralKernel β H N (readAncestralBlock L N ox oy ω))
            ∂(ancestralKernel β H N (readAncestralBlock L N 0 0 ω))) ∂μ

attribute [instance] BlockClosureExternalInputs.L_neZero
  BlockClosureExternalInputs.oneStep_isMarkov
  BlockClosureExternalInputs.ancestral_isMarkov

/-- Coupled trajectory `b_k` from iterating `b_{k+1} = b_k + α_k + κ_k / b_k + Δ_k`. -/
noncomputable def blockCouplingSeq (M : PCMGroupRep)
    (B : BlockClosureExternalInputs M) (β H : ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => β
  | k + 1 =>
    let bk := blockCouplingSeq M B β H N k
    let Hj := blockHj M B.L H (N - k)
    bk + B.alpha k + B.kappa_seq k / bk + B.delta_rem k Hj bk

/-- `N`-step composed block-observation Markov kernel with exact running coupling trajectory
`b_0, ..., b_{N-1}` (`blockCouplingSeq M B β H N`). -/
noncomputable def BlockClosureExternalInputs.iteratedBlockKernel {M : PCMGroupRep}
    (B : BlockClosureExternalInputs M) (m : ℕ) [NeZero m] (β H : ℝ) (N : ℕ) :
    Kernel (TorusConfig M (torusDim m B.L N)) (TorusConfig M m) :=
  iterateBlockKernelsTraj B.L B.oneStepBlockKernel m
    (fun r => blockCouplingSeq M B β H N (N - 1 - r)) N

instance BlockClosureExternalInputs.iteratedBlockKernel_isMarkov {M : PCMGroupRep}
    (B : BlockClosureExternalInputs M) (m : ℕ) [NeZero m] (β H : ℝ) (N : ℕ) :
    IsMarkovKernel (B.iteratedBlockKernel m β H N) :=
  iterateBlockKernelsTraj_isMarkov B.L B.oneStepBlockKernel m _ N

  /-- Layer weight `W_{m, h}(V)` at cutoff `terminalCutoff B.P H_level` and coupling `b`. -/
noncomputable def BlockClosureExternalInputs.layerWeight {M : PCMGroupRep}
    (B : BlockClosureExternalInputs M) (m : ℕ) [NeZero m] (h : ℕ) (H_level b : ℝ)
    (V : TorusConfig M m) : ℝ :=
  retainedDensityWeight b
    (B.retainedEnergy m h (terminalCutoff B.P H_level))
    (B.retainedError m h (terminalCutoff B.P H_level) b)
    (B.retainedCover m h (terminalCutoff B.P H_level) b) V

/-- Terminal weight `W_m(V)` at terminal scale `H_0 = H` (`layerWeight` at `H`). -/
noncomputable def BlockClosureExternalInputs.terminalWeight {M : PCMGroupRep}
    (B : BlockClosureExternalInputs M) (m : ℕ) [NeZero m] (h : ℕ) (H b : ℝ)
    (V : TorusConfig M m) : ℝ :=
  B.layerWeight m h H b V

/-- Uniform volume constant `CW = CR + CXi + 2 * CE + 1 > 0` for Corollary 3.2. -/
noncomputable def BlockClosureExternalInputs.CW {M : PCMGroupRep}
    (B : BlockClosureExternalInputs M) : ℝ :=
  B.CR + B.CXi + 2 * B.CE + 1

/-- Uniform kinetic decay constant `cW = d₀ / 2 > 0` for Corollary 3.2. -/
noncomputable def BlockClosureExternalInputs.cW {M : PCMGroupRep}
    (B : BlockClosureExternalInputs M) : ℝ :=
  B.d0 / 2

/-- Admissibility of depth `N` and terminal coupling scale `H = √β` for the block trajectory
`blockCouplingSeq` (Corollary 3.2). -/
def AdmittedTerminalDepth (M : PCMGroupRep) (B : BlockClosureExternalInputs M)
    (β H : ℝ) (N : ℕ) : Prop :=
  B.H0 ≤ H ∧ H = Real.sqrt β ∧ blockHj M B.L H N ≤ β ∧
  ∀ k ≤ N,
    blockHj M B.L H (N - k) / 2 ≤ blockCouplingSeq M B β H N k ∧
    blockCouplingSeq M B β H N k ≤ 2 * blockHj M B.L H (N - k)

/-- Concrete expected squared adjacent terminal chord `E_μ[δ(V_0, V_dir)²]` at trajectory
`(β, H, N)` in coordinate direction `dir ∈ {time, space}` (`§5.1`, Lemma 5.1), computed directly
from the trajectory-indexed single-block ancestral Markov kernel `B.ancestralKernel β H N`. -/
noncomputable def terminalSqEdgeExpect (M : PCMGroupRep)
    (B : BlockClosureExternalInputs M) (μ : Measure (LatticeConfig M.G))
    (β H : ℝ) (N : ℕ) (dir : CoordDir) : ℝ :=
  let ox : ℤ := match dir with | .time => (B.L ^ N : ℤ) | .space => 0
  let oy : ℤ := match dir with | .time => 0 | .space => (B.L ^ N : ℤ)
  ∫ ω, (∫ u, ∫ v, M.chordDist u v ^ 2
    ∂(B.ancestralKernel β H N (readAncestralBlock B.L N ox oy ω))
    ∂(B.ancestralKernel β H N (readAncestralBlock B.L N 0 0 ω))) ∂μ

/-! ### Section 4, hypothesis records: actual pinned torus partition integral & `[O4, §6.2–6.3]` -/

/-- Constant `C_ρ = E[Tr Z⁴] / 12 - d c_G / 48` of Lemma 4.1. -/
noncomputable def cRhoConst (M : PCMGroupRep) (quarticTraceExpect : ℝ) : ℝ :=
  quarticTraceExpect / 12 - (M.dim : ℝ) * M.cG / 48

/-- Fixed-volume Laplace expansion for the CONCRETE pinned-at-origin torus partition integral
`pinnedTorusZ M n β` across all `n ≥ 4`. Because the leading term is strictly affine in
`log β` (`c_gauss n - (d (n² - 1) / 2) log β`), `A_val n` is uniquely determined as the true
`β⁻¹` asymptotic coefficient of `Real.log (pinnedTorusZ M n β)`.

The record requires only the laws written in its fields. The comments say which object each field is in the model
application, where the record is constructed. -/
structure PinnedTorusSystem (M : PCMGroupRep) where
  /-- Fixed-`n` Gaussian normalization constant `c_gauss(n)` (independent of `β`). -/
  c_gauss : ℕ → ℝ
  /-- Coefficient `A(n)` of `β⁻¹` in `Real.log (pinnedTorusZ M n β)` at fixed `n ≥ 4`. -/
  A_val : ℕ → ℝ
  /-- Verification that `A(n)` is the actual `β⁻¹` asymptotic coefficient of
  `Real.log (pinnedTorusZ M n β)` after subtracting the exact Gaussian leading term
  `c_gauss n - (d (n² - 1) / 2) log β`. -/
  A_is_inv_beta_coeff :
    ∀ (n : ℕ) [NeZero n], 4 ≤ n → ∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
      |β * (Real.log (pinnedTorusZ M n β) -
          (c_gauss n - ((M.dim : ℝ) * ((n : ℝ) ^ 2 - 1) / 2) * Real.log β)) - A_val n| < ε
  /-- Standard tangent Gaussian quartic trace expectation `E[Tr Z⁴]`. -/
  quarticTraceExpect : ℝ
  /-- Mean-zero symmetric Green function `𝒢_n` on `(ℤ / nℤ)²` for every `n ≥ 4`. -/
  T_green : ∀ (n : ℕ) [NeZero n], 4 ≤ n → TorusGreenData n
  /-- Orthonormal Lie-algebra basis commutator squared norms `‖[T_a, T_b]‖²` (`a, b : Fin M.dim`)
  satisfying the adjoint Casimir row sum `∑_a ‖[T_a, T_b]‖² = c_G` (`[Liu, §2.5]`). -/
  commSqNorm : Fin M.dim → Fin M.dim → ℝ
  commSqNorm_row_sum : ∀ b : Fin M.dim, ∑ a : Fin M.dim, commSqNorm a b = M.cG
  /-- General finite-dimensional Laplace + Haar Jacobian (`1 - c_G t² |X|² / 24`) perturbation
  formula for the `β⁻¹` coefficient `A(n)` of `Real.log (pinnedTorusZ M n β)` in terms of
  per-bond quartic trace expectation `E_quartic`, per-bond commutator expectation `E_comm`,
  and per-site quadratic Haar Jacobian expectation `E_diag`. The difference-field scaling
  `C_{xx} + C_{yy} - 2 C_{xy} = r_n`, the double-basis Casimir sum `∑_{a,b} |[a,b]|² = d c_G`,
  and the torus determinant identity are all proved in Lean. -/
  E_quartic : ∀ (n : ℕ) [NeZero n], 4 ≤ n → TorusSite n → TorusSite n → ℝ
  E_comm : ∀ (n : ℕ) [NeZero n], 4 ≤ n → TorusSite n → TorusSite n → ℝ
  E_diag : ∀ (n : ℕ) [NeZero n], 4 ≤ n → TorusSite n → ℝ
  laplace_perturbation :
    ∀ (n : ℕ) [NeZero n] (hn : 4 ≤ n),
      A_val n =
        (1 / 24 : ℝ) * (∑ x : TorusSite n,
            (E_quartic n hn x (x + stepX n) + E_quartic n hn x (x + stepY n))) +
        (1 / 24 : ℝ) * (∑ x : TorusSite n,
            (E_comm n hn x (x + stepX n) + E_comm n hn x (x + stepY n))) -
        (M.cG / 24) * (∑ x : TorusSite n, E_diag n hn x)
  /-- General Gaussian second-moment identity `E[|X_x|²] = d C_{xx}`. -/
  wick_diag :
    ∀ (n : ℕ) [NeZero n] (hn : 4 ≤ n) (x : TorusSite n),
      E_diag n hn x = (M.dim : ℝ) * (T_green n hn).cov x x
  /-- General Gaussian scaling for difference field `X_y - X_x` (variance `C_{xx} + C_{yy} - 2 C_{xy}`). -/
  wick_quartic :
    ∀ (n : ℕ) [NeZero n] (hn : 4 ≤ n) (x y : TorusSite n),
      E_quartic n hn x y =
        ((T_green n hn).cov x x + (T_green n hn).cov y y - 2 * (T_green n hn).cov x y) ^ 2 *
          quarticTraceExpect
  /-- General Isserlis 2-pairing Wick formula for skew-symmetric commutator `[X_x, X_y]`:
  `E[‖[X_x, X_y]‖²] = (∑_{a,b} ‖[T_a, T_b]‖²) * (C_{xx} C_{yy} - C_{xy}²)`. -/
  wick_comm :
    ∀ (n : ℕ) [NeZero n] (hn : 4 ≤ n) (x y : TorusSite n),
      E_comm n hn x y =
        (∑ a : Fin M.dim, ∑ b : Fin M.dim, commSqNorm a b) *
          ((T_green n hn).cov x x * (T_green n hn).cov y y - (T_green n hn).cov x y ^ 2)

/-- External inputs from `[O4, §6.2–6.3]` for Proposition 4.2 (`prop:drift`), linked directly
to `PT : PinnedTorusSystem M`. As in the paper (`§4`), the terminal period `m ≥ 4` is fixed
before sending depth `s → ∞`, with period-dependent last-layer bound `Clast m'` uniform in `s`. -/
structure DriftExternalInputs (M : PCMGroupRep) (B : BlockClosureExternalInputs M)
    (PT : PinnedTorusSystem M) where
  /-- Fixed admitted dyadic terminal period `m ≥ 4`. -/
  m : ℕ
  hm : 4 ≤ m
  hm_adm : IsAdmittedPeriod m
  /-- 2D square-lattice Green logarithmic asymptotic `𝒢_n(0) = (2π)⁻¹ log n + O(1)` (`[O4, §6.2]`). -/
  CG : ℝ
  hCG : 0 ≤ CG
  green_asymp :
    ∀ (n : ℕ) [NeZero n] (hn : 4 ≤ n),
      |(PT.T_green n hn).G 0 - Real.log (n : ℝ) / (2 * Real.pi)| ≤ CG
  /-- Winding decay exponent `c_wind > 0` and base factor `C_w ≥ 1` (`§4`). -/
  c_wind : ℝ
  hc_wind : 0 < c_wind
  Cw : ℝ
  hCw : 1 ≤ Cw
  /-- Per-terminal-site bulk `β⁻¹` free energy `v_layer s` at depth `s` (common to periods
  `m` and `2 m` by bulk period-independence). -/
  v_layer : ℕ → ℝ
  /-- Period-dependent last-layer finite-period correction bound `Clast m' ≥ 0`, uniform in `s`. -/
  Clast : ℕ → ℝ
  hClast : ∀ m', 0 ≤ Clast m'
  /-- Fixed-period Gaussian matching at `m' ∈ {m, 2 m}` (`§4`, `[O4, §6.3]`):
  at `n = m' L^s`, `A(n)` equals the volume-proportional bulk term `v_layer s * m'²` minus
  the pinned last-layer Gaussian `β⁻¹` shift `(d (m'² - 1) / 2) * ∑_{h < s} α_h`, up to
  `Clast m'` (uniform in `s`) and the finite-vs-bulk winding discrepancy series. -/
  layer_matching :
    ∀ (m' : ℕ), (m' = m ∨ m' = 2 * m) → ∀ s : ℕ,
      let n := m' * B.L ^ s
      let Bs := ∑ h ∈ Finset.range s, B.alpha h
      |PT.A_val n - (v_layer s * (m' : ℝ) ^ 2 -
          ((M.dim : ℝ) * ((m' : ℝ) ^ 2 - 1) / 2) * Bs)| ≤
        Clast m' +
          ∑' j : ℕ,
            ((1 + (j : ℝ)) ^ 2 * ((m' : ℝ) * (B.L : ℝ) ^ j) ^ 2 * Cw ^ (j + 1) *
              Real.exp (-c_wind * (m' : ℝ) * (B.L : ℝ) ^ j))

/-! ### Section 5.3 external input: general compact-group Brauer–Burnside–Chevalley theorem -/

/-- General compact-group representation-theory textbook input (Brauer–Burnside–Chevalley
tensor-power theorem) for Lemma 5.2 (`lem:effective-types`) plus existence of a nontrivial
left-acting irreducible representation of `G_eff` (such as the left adjoint representation
`Ad_L`, whose kernel contains `Z(G) × G ⊇ diag Z(G)`).
Notice `brauer_burnside_tensor_power` is stated for ANY abstract finite-dimensional faithful
self-dual unitary representation `(W, ρW, J)` of `EffectiveGroup M.G` — the application to
the concrete span of the matrix entries, separate-variable realization on `G^k`
via `PiTensorProduct.lift`, normalization to unit Haar `L²` norm, supremum bound, and
chord-Lipschitz regularity are all proved in Lean. -/
structure EffectiveTypesExternalInputs (M : PCMGroupRep) where
  /-- Classical Brauer–Burnside–Chevalley tensor-power theorem for compact groups:
  for ANY continuous finite-dimensional faithful self-dual unitary representation `(W, ρW, J)`
  of `EffectiveGroup M.G` (with continuous orbit maps `q ↦ ρW q w`) and ANY continuous
  irreducible unitary representation `π` of `EffectiveGroup M.G`, there exist `k ≥ 1` and a
  nonzero `G_eff`-equivariant linear map `Ψ : π.V →ₗ[ℂ] PiTensorProduct ℂ (fun _ : Fin k => W)`. -/
  brauer_burnside_tensor_power :
    ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
      (ρW : EffectiveGroup M.G →* (W →ₗᵢ[ℂ] W))
      (J : W → W),
      (∀ w : W, Continuous (fun q : EffectiveGroup M.G => ρW q w)) →
      (∀ q : EffectiveGroup M.G, (∀ w : W, ρW q w = w) → q = 1) →
      (∀ w₁ w₂ : W, J (w₁ + w₂) = J w₁ + J w₂) →
      (∀ (c : ℂ) (w : W), J (c • w) = starRingEnd ℂ c • J w) →
      (∀ w : W, J (J w) = w) →
      (∀ q w, J (ρW q w) = ρW q (J w)) →
      ∀ π : EffectiveIrrep M,
        ∃ (k : ℕ) (_ : 1 ≤ k)
          (Ψ : π.V →ₗ[ℂ] PiTensorProduct ℂ (fun _ : Fin k => W)),
          (∃ v₀ : π.V, Ψ v₀ ≠ 0) ∧
          (∀ (q : EffectiveGroup M.G) (v : π.V),
            Ψ (π.rep q v) = PiTensorProduct.map (fun _ : Fin k => (ρW q).toLinearMap) (Ψ v))
  /-- Existence of at least one nontrivial irreducible representation `π_L` of `G_eff`
  acting trivially on the right factor `(1, h)` (e.g., the left adjoint representation on a
  non-Abelian simple Lie group), used for `H_left_charged` in Theorem 1.1(e). -/
  exists_left_nontrivial :
    ∃ πL : EffectiveIrrep M, πL.IsNontrivial ∧
      ∀ (h : M.G) (v : πL.V), πL.rep (QuotientGroup.mk (1, h)) v = v

/-! ### Independent general outside results, even-square limits, & model eligibility (§1, `[Liu, §2.5, §6.6, §7]`, `[O4]`) -/

/-- Periodic extension of a torus configuration on `(ℤ / mℤ)²` to `ℤ²` via coordinatewise
reduction modulo `m`, used to state subsequential local limits of even-square periodic
PCM Gibbs measures (`§1`). -/
def periodicExtendTorus (M : PCMGroupRep) (m : ℕ) [NeZero m] (V : TorusConfig M m) :
    LatticeConfig M.G :=
  fun x => V ((x.1 : ZMod m), (x.2 : ZMod m))

/-- A lattice probability measure `μ` is a subsequential local limit of even-square periodic
PCM Gibbs measures at inverse temperature `β` if there exists a strictly increasing sequence
`k : ℕ → ℕ` (`1 ≤ k j`) along which expectations of every continuous local observable on
`torusGibbsMeasure M (2 * k j) β` converge to `∫ ω, F ω ∂μ` (`§1`). -/
def IsEvenSquareSubseqLimit (M : PCMGroupRep) (β : ℝ)
    (μ : Measure (LatticeConfig M.G)) : Prop :=
  ∃ (k : ℕ → ℕ) (hk_pos : ∀ j, 1 ≤ k j), StrictMono k ∧
    ∀ (A : Finset LatticeSite) (F : LocalObs M.G),
      Continuous F → SupportedOn A F →
      Filter.Tendsto
        (fun j =>
          haveI : NeZero (2 * k j) := ⟨by have := hk_pos j; omega⟩
          ∫ V : TorusConfig M (2 * k j), F (periodicExtendTorus M (2 * k j) V)
            ∂(torusGibbsMeasure M (2 * k j) β))
        Filter.atTop (nhds (∫ ω, F ω ∂μ))

/-- Paper standing model eligibility predicate (`§1`, `[Liu, §2.5]`): `M` is a compact connected
simple non-Abelian Lie group with a faithful unitary representation `ρ : G → U(repDim)` whose
exact real Lie algebra `𝔤 = {X : Xᴴ = -X ∧ ∀ t : ℝ, exp(t X) ∈ range(ρ)}` has an orthonormal
basis `{T_a}_{a : Fin M.dim}` in the Frobenius trace inner product, is closed under `matAd`, is
simple as a real Lie algebra, and has `∑_b ∑_a ‖[T_a, T_b]‖_HS² = M.dim · M.cG`. This fixes both
`M.dim = dim(𝔤)` and `M.cG = c_G`. -/
structure IsSimpleNonAbelianModel (M : PCMGroupRep) : Prop where
  /-- `M.G` is connected as a compact Lie group. -/
  connected : ConnectedSpace M.G
  /-- `M.G` is non-Abelian (so its left adjoint representation is nontrivial). -/
  nonabelian : ∃ a b : M.G, a * b ≠ b * a
  /-- Existence of an orthonormal basis `{T_a}_{a : Fin M.dim}` of the exact real tangent
  Lie algebra `𝔤 = T_1(ρ(G)) ⊆ u(repDim)` (via `NormedSpace.exp`), closed under `matAd`,
  simple as a real Lie algebra, with `∑_b ∑_a ‖[T_a, T_b]‖_HS² = M.dim · M.cG`. The last clause only
  defines the number `c_G`. That the sum over `a` is `c_G` for every single `b` (Schur's lemma, `§1`) is
  proved in `Proofs/SimpleModelBasis.lean`. -/
  exists_orthonormal_lie_basis :
    ∃ T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      (∀ a, (T a)ᴴ = -T a) ∧
      (∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) ∧
      (∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a)) ∧
      (∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
        X ∈ Submodule.span ℝ (Set.range T)) ∧
      (∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T)) ∧
      (∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        I ≤ Submodule.span ℝ (Set.range T) →
        (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
        I = ⊥ ∨ I = Submodule.span ℝ (Set.range T)) ∧
      (∑ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = (M.dim : ℝ) * M.cG)

/-- Independent general compact Lie group Haar small-ball volume lower bound (`§5.1`, standard
exponential-coordinate volume comparison on compact Lie groups), stated without assuming any
block-integration renewal, group observation kernel, or canonical `α_h, κ_h` convergence. -/
structure GeneralClusterBlockFacts : Prop where
  /-- General compact Lie group small-ball Haar volume lower bound in exponential coordinates
  at the identity (`§5.1`). -/
  compact_lie_small_ball_vol :
    ∀ (M : PCMGroupRep), IsSimpleNonAbelianModel M →
      ∃ c_haar > 0, ∀ r : ℝ, 0 < r → r ≤ 1 →
        c_haar * r ^ M.dim ≤ (M.haarProb {g : M.G | M.chordDist g 1 ≤ r}).toReal

/-- Independent general 2D discrete torus Green-function asymptotic (`[O4, §6.2]`),
multivariate Laplace first-correction asymptotic at a unique nondegenerate minimum
(`Kirwin 2008`, *Higher Asymptotics of Laplace's Approximation*, Thm 2.1 pp. 4–5 & App. p. 17,
`arXiv:0810.1700`, `N = 2, ν = 2, λ = k`), and finite-dimensional Gaussian Isserlis–Wick pairing
formula (`Isserlis 1918`; `Munthe-Kaas–Verdier–Vilmart`, Thms 1 & 4) on the same inverse-Hessian
Gaussian. Stated for arbitrary compact probability spaces and arbitrary fixed dimensions `k ≥ 1`,
with zero specialization to PCM, Lie groups, Haar Jacobians, or tori. -/
structure GeneralLaplaceWickGreenFacts : Prop where
  /-- Existence and logarithmic asymptotic `𝒢_n(0) = (2π)⁻¹ log n + O(1)` of the mean-zero
  symmetric 2D square-lattice torus Green function (`[O4, §6.2]`). -/
  torus_green_existence_and_asymp :
    ∃ CG ≥ 0,
      ∀ (n : ℕ) [NeZero n], 4 ≤ n →
        ∃ T : TorusGreenData n, |T.G 0 - Real.log (n : ℝ) / (2 * Real.pi)| ≤ CG
  /-- General multivariate Laplace first-correction expansion at a unique nondegenerate minimum
  paired with centered Isserlis–Wick 1st, 2nd & 4th moment identities matching `N(0, Q⁻¹)`
  (`Kirwin 2008`, Thm 2.1 pp. 4–5 & App. p. 17; `Munthe-Kaas–Verdier–Vilmart`, Thms 1 & 4):
  for ANY compact Borel probability space `(X, μ)`, fixed dimension `k ≥ 1`, continuous
  action `S : X → ℝ` with unique zero minimum `x₀`, genuine OPEN coordinate neighborhood `U₀`
  mapped homeomorphically (`ContinuousOn φ U₀`, `ContinuousOn φInv (Metric.ball 0 r₀)`) onto
  `Metric.ball (0 : Fin k → ℝ) r₀` (`r₀ > 0`, `φ x₀ = 0`) pushing `μ.restrict U₀` forward to
  `(volume.restrict (Metric.ball 0 r₀)).withDensity (ENNReal.ofReal ∘ J)` with `J 0 > 0`
  (no singular part), positive exterior action gap `δ > 0` off `U₀`, symmetric positive-definite
  Hessian `Q` (`Q * Cov = 1`), continuous homogeneous degree-4 `P4`, continuous homogeneous
  degree-2 `J2`, and UNIFORM ball remainders `|S (φInv y) - (1/2 · ⟨y, Q y⟩ + P4 y)| ≤ CS ‖y‖⁵`
  and `|J y / J 0 - (1 + J2 y)| ≤ CJ ‖y‖⁴` on `Metric.ball 0 r₀`:
  there exist a probability space `(Ω, P)` with coordinate variables `Z : Fin k → Ω → ℝ`
  (realized by the centered Gaussian `N(0, Q⁻¹)`) obeying the centered Isserlis–Wick 1st, 2nd,
  and 4th moment identities for covariance `Cov = Q⁻¹` (including repeated indices) and a
  constant `c_gauss : ℝ` such that `A = ∫ ω, (J2 (fun i => Z i ω) - P4 (fun i => Z i ω)) ∂P`
  is the exact `β⁻¹` asymptotic coefficient of `Real.log (∫ x, Real.exp (-β * S x) ∂μ)`. -/
  laplace_unique_min_first_correction :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ]
      (k : ℕ), 1 ≤ k →
      ∀ (S : X → ℝ), Continuous S → ∀ (x₀ : X),
      S x₀ = 0 → (∀ x : X, x ≠ x₀ → 0 < S x) →
      ∀ (U₀ : Set X), IsOpen U₀ → x₀ ∈ U₀ →
      ∀ (r₀ : ℝ), 0 < r₀ →
      ∀ (φ : X → (Fin k → ℝ)) (φInv : (Fin k → ℝ) → X),
      Measurable φ → ContinuousOn φ U₀ → ContinuousOn φInv (Metric.ball 0 r₀) → φ x₀ = 0 →
      Set.MapsTo φ U₀ (Metric.ball 0 r₀) →
      Set.MapsTo φInv (Metric.ball 0 r₀) U₀ →
      (∀ x ∈ U₀, φInv (φ x) = x) →
      (∀ y ∈ Metric.ball 0 r₀, φ (φInv y) = y) →
      ∀ (J : (Fin k → ℝ) → ℝ), Measurable J → (∀ y, 0 ≤ J y) →
      0 < J 0 →
      Measure.map φ (μ.restrict U₀) =
        (volume.restrict (Metric.ball (0 : Fin k → ℝ) r₀)).withDensity
          (fun y => ENNReal.ofReal (J y)) →
      ∀ (δ : ℝ), 0 < δ → (∀ x : X, x ∉ U₀ → δ ≤ S x) →
      ∀ (Q Cov : Matrix (Fin k) (Fin k) ℝ),
      Q.IsHermitian →
      (∀ y : Fin k → ℝ, y ≠ 0 → 0 < dotProduct y (Q.mulVec y)) →
      Q * Cov = 1 →
      ∀ (P4 J2 : (Fin k → ℝ) → ℝ),
      Continuous P4 → Continuous J2 →
      (∀ (t : ℝ) (y : Fin k → ℝ), P4 (t • y) = t ^ 4 * P4 y) →
      (∀ (t : ℝ) (y : Fin k → ℝ), J2 (t • y) = t ^ 2 * J2 y) →
      (∃ CS ≥ 0, ∀ y ∈ Metric.ball (0 : Fin k → ℝ) r₀,
        |S (φInv y) - ((1 / 2 : ℝ) * dotProduct y (Q.mulVec y) + P4 y)| ≤ CS * ‖y‖ ^ 5) →
      (∃ CJ ≥ 0, ∀ y ∈ Metric.ball (0 : Fin k → ℝ) r₀,
        |J y / J 0 - (1 + J2 y)| ≤ CJ * ‖y‖ ^ 4) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Z : Fin k → Ω → ℝ) (c_gauss : ℝ),
        (∀ i : Fin k, Measurable (Z i)) ∧
        (∀ i : Fin k, Integrable (Z i) P) ∧
        (∀ i j : Fin k, Integrable (fun ω => Z i ω * Z j ω) P) ∧
        (∀ i j p q : Fin k, Integrable (fun ω => Z i ω * Z j ω * Z p ω * Z q ω) P) ∧
        (∀ i : Fin k, ∫ ω, Z i ω ∂P = 0) ∧
        (∀ i j : Fin k, ∫ ω, Z i ω * Z j ω ∂P = Cov i j) ∧
        (∀ i j p q : Fin k,
          ∫ ω, Z i ω * Z j ω * Z p ω * Z q ω ∂P =
            Cov i j * Cov p q + Cov i p * Cov j q + Cov i q * Cov j p) ∧
        (∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
          |β * (Real.log (∫ x, Real.exp (-β * S x) ∂μ) -
              (c_gauss - ((k : ℝ) / 2) * Real.log β)) -
            (∫ ω, (J2 (fun i => Z i ω) - P4 (fun i => Z i ω)) ∂P)| < ε)

/-- Independent general compact-group Brauer–Burnside–Chevalley tensor-power theorem (with
orbit continuity of `ρW` and a conjugation `J` that commutes with the group, stated for the group `G_eff` of every
model). -/
structure GeneralCompactGroupFacts : Prop where
  /-- Classical compact-group Brauer–Burnside–Chevalley theorem (`§5.3`). -/
  brauer_burnside_compact :
    ∀ (M : PCMGroupRep)
      (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
      (ρW : EffectiveGroup M.G →* (W →ₗᵢ[ℂ] W))
      (J : W → W),
      (∀ w : W, Continuous (fun q : EffectiveGroup M.G => ρW q w)) →
      (∀ q : EffectiveGroup M.G, (∀ w : W, ρW q w = w) → q = 1) →
      (∀ w₁ w₂ : W, J (w₁ + w₂) = J w₁ + J w₂) →
      (∀ (c : ℂ) (w : W), J (c • w) = starRingEnd ℂ c • J w) →
      (∀ w : W, J (J w) = w) →
      (∀ q w, J (ρW q w) = ρW q (J w)) →
      ∀ π : EffectiveIrrep M,
        ∃ (k : ℕ) (_ : 1 ≤ k)
          (Ψ : π.V →ₗ[ℂ] PiTensorProduct ℂ (fun _ : Fin k => W)),
          (∃ v₀ : π.V, Ψ v₀ ≠ 0) ∧
          (∀ (q : EffectiveGroup M.G) (v : π.V),
            Ψ (π.rep q v) = PiTensorProduct.map (fun _ : Fin k => (ρW q).toLinearMap) (Ψ v))

end PCMMassGap
