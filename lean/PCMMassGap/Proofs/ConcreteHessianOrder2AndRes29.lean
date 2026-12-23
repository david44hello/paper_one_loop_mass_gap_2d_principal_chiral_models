-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.CellSubcellDecomp
public import PCMMassGap.Proofs.CellDisintegration
public import PCMMassGap.Proofs.ConcreteScoreDeriv
public import PCMMassGap.Proofs.ConcreteJointScore
public import PCMMassGap.Proofs.ConcreteSmoothPoly29
public import PCMMassGap.Proofs.ConcreteCellResiduals29
public import PCMMassGap.Proofs.ConcreteCellDerivBounds29
public import PCMMassGap.Proofs.ConcreteCellHigherDerivs29
public import PCMMassGap.Proofs.ConcreteHessianOrder1AndRes29

/-!
# Section 2.1–2.2 Second-Order Subcell Hessian Derivatives (`r = 2`) from `[Liu, Prop. 5.1]`

Proves directly in Lean (pure standard axioms):
1. **Multi-current & bond-sum moment bounds (`abs_pinnedCellExpect_prod1_le` to
   `abs_pinnedCellExpect_prod4_le`):** Direct specializations of `pinnedCellExpect_prod8_le`
   (`p = 8` Hölder) and `abs_pinnedCellBondSum_le` (`B_sc = 4 β √repDim`) under `[Liu, Prop. 5.1]`.
2. **Product rotation derivatives (`hasDerivAt_subcellBondCurrentProd_ringRot_gen`,
   `hasDerivAt_subcellCurrentProd3_ringRot_gen`):** Unified `hmatch` rotation derivatives of
   `E_c[B * X(F)]` and `E_c[X(F) * X(G) * X(H)]` via `hasDerivAt_subcellExpect_ringRot_gen`.
3. **Reusable `r = 1` building-block bounds (`abs_deriv_subcellBondSum_le`,
   `abs_deriv_subcellCurrent_le`, `abs_deriv_subcellBondCurrentProd_le`,
   `abs_deriv_subcellCurrentProd2_le`, `abs_deriv_subcellCurrentProd3_le`).**
4. **`abs_subcellFieldHessianBilin_deriv2_le_of_liu_5_1` (`v1.tex:445–470`, `r = 2`):**
   Exact second-order subcell Hessian derivative bound under unified `hmatch_u` & `hmatch_v`
   (covering both interior constant-subtracted subcells and outer boundary-vanishing subcells):
   `|∂_v ∂_u H_c(F, G)| ≤ 640 * M_sc * (1 + M_sc ^ 3) * N₁_c(F) * N₁_c(G) * (U_u + G_u) * (U_v + G_v)`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Moment Helpers from `pinnedCellExpect_prod8_le` (`p = 8`) & `abs_pinnedCellBondSum_le` -/

private lemma pow_le_one_add_cube {x : ℝ} (hx : 0 ≤ x) :
    x ≤ 1 + x ^ 3 ∧ x ^ 2 ≤ 1 + x ^ 3 ∧ x ^ 3 ≤ 1 + x ^ 3 := by
  refine ⟨?_, ?_, by linarith⟩
  · by_cases h1 : x ≤ 1
    · have : 0 ≤ x ^ 3 := pow_nonneg hx 3; linarith only [h1, this]
    · push Not at h1
      have : x ≤ x ^ 3 := by nlinarith [sq_nonneg x]
      linarith only [this]
  · by_cases h1 : x ≤ 1
    · have h2 : x ^ 2 ≤ 1 := by nlinarith
      have h3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
      linarith only [h2, h3]
    · push Not at h1
      have h2 : x ^ 2 ≤ x ^ 3 := by nlinarith [sq_nonneg x]
      linarith only [h2]

private lemma pinnedCellExpect_one_pow8 (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) :
    (pinnedCellExpect M C₀ (fun _ => |(1 : ℝ)| ^ 8)) ^ (1 / (8 : ℝ)) = 1 := by
  have h1 : (fun _ : LatticeConfig M.G => |(1 : ℝ)| ^ 8) = fun _ => (1 : ℝ) := by
    funext _; norm_num
  rw [h1, pinnedCellExpect_const, Real.one_rpow]

private lemma pinnedCellExpect_const_bound_pow8 (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (f : LatticeConfig M.G → ℝ)
    (hf : Continuous (fun η => f (C₀.extendConfig η)))
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ ω, |f ω| ≤ K) :
    (pinnedCellExpect M C₀ (fun ω => |f ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤ K := by
  have hmono := pinnedCellExpect_mono M C₀ (fun ω => |f ω| ^ 8) (fun _ => K ^ 8)
    (hf.abs.pow 8) continuous_const
    (fun ω => pow_le_pow_left₀ (abs_nonneg _) (hb ω) 8)
  rw [pinnedCellExpect_const] at hmono
  have hr := Real.rpow_le_rpow (pinnedCellExpect_nonneg M C₀ _ fun _ => by positivity) hmono (by norm_num : (0 : ℝ) ≤ 1 / 8)
  have hK8 : (K ^ 8) ^ (1 / (8 : ℝ)) = K := by
    rw [← Real.rpow_natCast K 8, ← Real.rpow_mul hK]; norm_num
  rwa [hK8] at hr

public lemma abs_pinnedCellExpect_prod4_le (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (f0 f1 f2 f3 : LatticeConfig M.G → ℝ)
    (h0 : Continuous (fun η => f0 (C₀.extendConfig η)))
    (h1 : Continuous (fun η => f1 (C₀.extendConfig η)))
    (h2 : Continuous (fun η => f2 (C₀.extendConfig η)))
    (h3 : Continuous (fun η => f3 (C₀.extendConfig η)))
    {B0 B1 B2 B3 : ℝ}
    (hB0 : (pinnedCellExpect M C₀ (fun ω => |f0 ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤ B0)
    (hB1 : (pinnedCellExpect M C₀ (fun ω => |f1 ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤ B1)
    (hB2 : (pinnedCellExpect M C₀ (fun ω => |f2 ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤ B2)
    (hB3 : (pinnedCellExpect M C₀ (fun ω => |f3 ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤ B3) :
    |pinnedCellExpect M C₀ (fun ω => f0 ω * f1 ω * f2 ω * f3 ω)| ≤ B0 * B1 * B2 * B3 := by
  have hp := pinnedCellExpect_prod8_le M C₀ f0 f1 f2 f3 (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    h0 h1 h2 h3 continuous_const continuous_const continuous_const continuous_const
  simp only [mul_one, pinnedCellExpect_one_pow8] at hp
  have hnn : ∀ z : LatticeConfig M.G → ℝ,
      0 ≤ (pinnedCellExpect M C₀ (fun ω => |z ω| ^ 8)) ^ (1 / (8 : ℝ)) := fun z =>
    Real.rpow_nonneg (pinnedCellExpect_nonneg M C₀ _ fun _ => by positivity) _
  have hB0_nn : 0 ≤ B0 := le_trans (hnn f0) hB0
  have hB1_nn : 0 ≤ B1 := le_trans (hnn f1) hB1
  have hB2_nn : 0 ≤ B2 := le_trans (hnn f2) hB2
  have hm1 := mul_le_mul hB0 hB1 (hnn f1) hB0_nn
  have hm2 := mul_le_mul hm1 hB2 (hnn f2) (mul_nonneg hB0_nn hB1_nn)
  have hm3 := mul_le_mul hm2 hB3 (hnn f3) (mul_nonneg (mul_nonneg hB0_nn hB1_nn) hB2_nn)
  exact le_trans hp hm3

public lemma abs_pinnedCellExpect_prod3_le (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (f0 f1 f2 : LatticeConfig M.G → ℝ)
    (h0 : Continuous (fun η => f0 (C₀.extendConfig η)))
    (h1 : Continuous (fun η => f1 (C₀.extendConfig η)))
    (h2 : Continuous (fun η => f2 (C₀.extendConfig η)))
    {B0 B1 B2 : ℝ}
    (hB0 : (pinnedCellExpect M C₀ (fun ω => |f0 ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤ B0)
    (hB1 : (pinnedCellExpect M C₀ (fun ω => |f1 ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤ B1)
    (hB2 : (pinnedCellExpect M C₀ (fun ω => |f2 ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤ B2) :
    |pinnedCellExpect M C₀ (fun ω => f0 ω * f1 ω * f2 ω)| ≤ B0 * B1 * B2 := by
  have h := abs_pinnedCellExpect_prod4_le M C₀ f0 f1 f2 (fun _ => 1) h0 h1 h2 continuous_const
    hB0 hB1 hB2 (by rw [pinnedCellExpect_one_pow8])
  simpa only [mul_one] using h

public lemma abs_pinnedCellExpect_prod2_le (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (f0 f1 : LatticeConfig M.G → ℝ)
    (h0 : Continuous (fun η => f0 (C₀.extendConfig η)))
    (h1 : Continuous (fun η => f1 (C₀.extendConfig η)))
    {B0 B1 : ℝ}
    (hB0 : (pinnedCellExpect M C₀ (fun ω => |f0 ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤ B0)
    (hB1 : (pinnedCellExpect M C₀ (fun ω => |f1 ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤ B1) :
    |pinnedCellExpect M C₀ (fun ω => f0 ω * f1 ω)| ≤ B0 * B1 := by
  have h := abs_pinnedCellExpect_prod3_le M C₀ f0 f1 (fun _ => 1) h0 h1 continuous_const
    hB0 hB1 (by rw [pinnedCellExpect_one_pow8])
  simpa only [mul_one] using h

public lemma abs_pinnedCellExpect_prod1_le (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (f0 : LatticeConfig M.G → ℝ)
    (h0 : Continuous (fun η => f0 (C₀.extendConfig η)))
    {B0 : ℝ}
    (hB0 : (pinnedCellExpect M C₀ (fun ω => |f0 ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤ B0) :
    |pinnedCellExpect M C₀ f0| ≤ B0 := by
  have h := abs_pinnedCellExpect_prod2_le M C₀ f0 (fun _ => 1) h0 continuous_const
    hB0 (by rw [pinnedCellExpect_one_pow8])
  simpa only [mul_one] using h

/-! ### 2. Local Continuity & Rotation Helpers for `B * X` and `X₁ * X₂ * X₃` -/

open scoped Matrix.Norms.Operator in
private lemma continuous_exp_smul_entry_r2 {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    Continuous (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • X)) i j) := by
  have hc1 : Continuous (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X)) :=
    NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
  have hc2 : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact hc2.comp hc1

private lemma continuous_rot_edge_trace_r2 (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C₀ : PinnedCellData M β R) (c : Fin L × Fin L)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (q₁ q₂ : LatticeSite) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Continuous (fun p : ℝ × ({q // q ∈ cellInterior R} → M.G) =>
      ((NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₁)) * M.ρ (C₀.extendConfig p.2 q₁))ᴴ * A *
       (NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₂)) * M.ρ (C₀.extendConfig p.2 q₂))).trace.re) := by
  have hext_ij : ∀ q (i j : Fin M.repDim),
      Continuous (fun p : ℝ × ({q // q ∈ cellInterior R} → M.G) =>
        (NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q)) * M.ρ (C₀.extendConfig p.2 q)) i j) := by
    intro q i j
    have hrho : Continuous (fun p : ℝ × ({q // q ∈ cellInterior R} → M.G) => M.ρ (C₀.extendConfig p.2 q)) := by
      refine M.ρ_continuous.comp ?_
      unfold PinnedCellData.extendConfig
      by_cases hq : q ∈ cellInterior R
      · simp only [hq, ↓reduceDIte]
        exact (continuous_apply (⟨q, hq⟩ : {q // q ∈ cellInterior R})).comp continuous_snd
      · simp only [hq, ↓reduceDIte]; exact continuous_const (y := C₀.pinValues q)
    simp_rw [Matrix.mul_apply]
    refine continuous_finsetSum _ fun k _ => ?_
    exact ((continuous_exp_smul_entry_r2 (u (subcellShiftSite R c q)) i k).comp continuous_fst).mul
      ((continuous_apply j).comp ((continuous_apply k).comp hrho))
  have hrew : (fun p : ℝ × ({q // q ∈ cellInterior R} → M.G) =>
      ((NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₁)) * M.ρ (C₀.extendConfig p.2 q₁))ᴴ * A *
       (NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₂)) * M.ρ (C₀.extendConfig p.2 q₂))).trace.re) =
      fun p => ∑ i : Fin M.repDim, ∑ j : Fin M.repDim, ∑ k : Fin M.repDim,
        (star ((NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₁)) * M.ρ (C₀.extendConfig p.2 q₁)) k i) *
          A k j *
          (NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₂)) * M.ρ (C₀.extendConfig p.2 q₂)) j i).re := by
    funext p; rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => by simp [Matrix.conjTranspose_apply]
  rw [hrew]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ => Complex.continuous_re.comp ?_
  exact ((continuous_star.comp (hext_ij q₁ k i)).mul continuous_const).mul (hext_ij q₂ j i)

private lemma current_rotDeriv_at_zero_r2 (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C₀ : PinnedCellData M β R) (c : Fin L × Fin L)
    (u F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω : LatticeConfig M.G) :
    let F₁c := fun q => F₁ (subcellShiftSite R c q)
    let F₂c := fun q => F₂ (subcellShiftSite R c q)
    let dSu₁c := fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q)
    let dSu₂c := fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)
    let BuF₁c := fun q => (endpointAvgBracketField u F₁ F₂).1 (subcellShiftSite R c q)
    let BuF₂c := fun q => (endpointAvgBracketField u F₁ F₂).2 (subcellShiftSite R c q);
    -((1 : ℝ) / (R : ℝ)) * (
      (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        ((M.ρ (ω p))ᴴ * (F₁c p * u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p) * F₁c p) *
         M.ρ (ω (p.1 + 1, p.2))).trace.re) +
      (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        ((M.ρ (ω p))ᴴ * (F₂c p * u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p) * F₂c p) *
         M.ρ (ω (p.1, p.2 + 1))).trace.re)) =
    pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c ω +
      (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c F₁c F₂c ω := by
  intro F₁c F₂c dSu₁c dSu₂c BuF₁c BuF₂c
  have hR_ne : (R : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : R ≠ 0)).ne'
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : L ≠ 0)).ne'
  have hshH : ∀ p : LatticeSite,
      subcellShiftSite R c (p.1 + 1, p.2) = ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) :=
    fun p => by unfold subcellShiftSite; ext <;> ring
  have hshV : ∀ p : LatticeSite,
      subcellShiftSite R c (p.1, p.2 + 1) = ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1) :=
    fun p => by unfold subcellShiftSite; ext <;> ring
  have hmat_id : ∀ (F U₀ U₁ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      F * U₁ - U₀ * F =
        matAd F (((1 / 2 : ℝ) : ℂ) • (U₀ + U₁)) +
        ((1 / 2 : ℝ) : ℂ) • ((U₁ - U₀) * F + F * (U₁ - U₀)) := fun F U₀ U₁ => by
    unfold matAd; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by push_cast; ring
  have htr_lin : ∀ (U V A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      (U * (A + B) * V).trace.re = (U * A * V).trace.re + (U * B * V).trace.re := fun U V A B => by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  have htr_sm : ∀ (r : ℝ) (U V A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      (U * ((r : ℂ) • A) * V).trace.re = r * (U * A * V).trace.re := fun r U V A => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hH_split :
      (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        ((M.ρ (ω p))ᴴ * (F₁c p * u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p) * F₁c p) *
         M.ρ (ω (p.1 + 1, p.2))).trace.re) =
      (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        ((M.ρ (ω p))ᴴ * BuF₁c p * M.ρ (ω (p.1 + 1, p.2))).trace.re) +
      (1 / (2 * (R : ℝ) * (L : ℝ))) *
        (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
          ((M.ρ (ω p))ᴴ * (dSu₁c p * F₁c p + F₁c p * dSu₁c p) * M.ρ (ω (p.1 + 1, p.2))).trace.re) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hmat_id (F₁c p) (u (subcellShiftSite R c p)) (u (subcellShiftSite R c (p.1 + 1, p.2))), htr_lin]
    have hBu : matAd (F₁c p) (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) + u (subcellShiftSite R c (p.1 + 1, p.2)))) =
        BuF₁c p := by dsimp only [BuF₁c, F₁c, endpointAvgBracketField]; rw [hshH p]
    have hdSu : ((1 / 2 : ℝ) : ℂ) • ((u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p)) * F₁c p +
          F₁c p * (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p))) =
        (((1 / (2 * (R : ℝ) * (L : ℝ))) : ℝ) : ℂ) • (dSu₁c p * F₁c p + F₁c p * dSu₁c p) := by
      dsimp only [dSu₁c, discreteGradField]
      rw [hshH p, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_smul]
      congr 1
      have hRL_ne : ((R : ℂ) * (L : ℂ)) ≠ 0 := mul_ne_zero (by exact_mod_cast hR_ne) (by exact_mod_cast hL_ne)
      push_cast; field_simp [hRL_ne]; rw [div_self hRL_ne]
    rw [hBu, hdSu, htr_sm]; ring
  have hV_split :
      (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        ((M.ρ (ω p))ᴴ * (F₂c p * u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p) * F₂c p) *
         M.ρ (ω (p.1, p.2 + 1))).trace.re) =
      (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        ((M.ρ (ω p))ᴴ * BuF₂c p * M.ρ (ω (p.1, p.2 + 1))).trace.re) +
      (1 / (2 * (R : ℝ) * (L : ℝ))) *
        (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
          ((M.ρ (ω p))ᴴ * (dSu₂c p * F₂c p + F₂c p * dSu₂c p) * M.ρ (ω (p.1, p.2 + 1))).trace.re) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hmat_id (F₂c p) (u (subcellShiftSite R c p)) (u (subcellShiftSite R c (p.1, p.2 + 1))), htr_lin]
    have hBu : matAd (F₂c p) (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) + u (subcellShiftSite R c (p.1, p.2 + 1)))) =
        BuF₂c p := by dsimp only [BuF₂c, F₂c, endpointAvgBracketField]; rw [hshV p]
    have hdSu : ((1 / 2 : ℝ) : ℂ) • ((u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p)) * F₂c p +
          F₂c p * (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p))) =
        (((1 / (2 * (R : ℝ) * (L : ℝ))) : ℝ) : ℂ) • (dSu₂c p * F₂c p + F₂c p * dSu₂c p) := by
      dsimp only [dSu₂c, discreteGradField]
      rw [hshV p, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_smul]
      congr 1
      have hRL_ne : ((R : ℂ) * (L : ℂ)) ≠ 0 := mul_ne_zero (by exact_mod_cast hR_ne) (by exact_mod_cast hL_ne)
      push_cast; field_simp [hRL_ne]; rw [div_self hRL_ne]
    rw [hBu, hdSu, htr_sm]; ring
  rw [hH_split, hV_split]
  unfold pinnedCellCurrentOfField pinnedCellFieldContactBilin
  field_simp [hR_ne, hL_ne]
  ring

/-- Exact `hmatch` rotation derivative of `E_c[B(M_H, M_V) * X_c(F)]`! -/
public theorem hasDerivAt_subcellBondCurrentProd_ringRot_gen (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (u F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (hmatch : ∀ q ∈ cellBoundary R, subcellShiftSite R c q ∉ ringSites R L →
      u (subcellShiftSite R c q) = 0)
    (ω_ring : {x // x ∈ ringSites R L} → M.G)
    (M_H M_V : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    let C₀ := restrictSubcell C ω_ring c
    let F₁c := fun q => F₁ (subcellShiftSite R c q)
    let F₂c := fun q => F₂ (subcellShiftSite R c q)
    let dSu₁c := fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q)
    let dSu₂c := fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)
    let BuF₁c := fun q => (endpointAvgBracketField u F₁ F₂).1 (subcellShiftSite R c q)
    let BuF₂c := fun q => (endpointAvgBracketField u F₁ F₂).2 (subcellShiftSite R c q)
    let M' := subcellBondSumRotDeriv R c u M_H M_V
    HasDerivAt
      (fun t : ℝ => pinnedCellExpect M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) (fun ω =>
        pinnedCellBondSum M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) M_H M_V ω *
        pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) F₁c F₂c ω))
      (pinnedCellExpect M C₀ (fun ω =>
          pinnedCellBondSum M C₀ M'.1 M'.2 ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω +
          pinnedCellBondSum M C₀ M_H M_V ω *
            (pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c ω +
              (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c F₁c F₂c ω)) -
        (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω =>
            (pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω) *
              pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c ω) -
          pinnedCellExpect M C₀ (fun ω =>
            pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω) *
          pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c)))
      0 := by
  intro C₀ F₁c F₂c dSu₁c dSu₂c BuF₁c BuF₂c M'
  change HasDerivAt
    (fun t : ℝ => pinnedCellExpect M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) (fun ω =>
      pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω)) _ 0
  let mkBond : (LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →
      (LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →
      ℝ → ({q // q ∈ cellInterior R} → M.G) → ℝ := fun A₁ A₂ t η =>
    let ω := C₀.extendConfig η;
    ((R : ℝ) ^ 2)⁻¹ * (
      (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ * A₁ p *
         (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
          M.ρ (ω (p.1 + 1, p.2)))).trace.re) +
      (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ * A₂ p *
         (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
          M.ρ (ω (p.1, p.2 + 1)))).trace.re))
  let mkCur : (LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →
      (LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →
      ℝ → ({q // q ∈ cellInterior R} → M.G) → ℝ := fun H₁ H₂ t η =>
    let ω := C₀.extendConfig η;
    -((1 : ℝ) / (R : ℝ)) * (
      (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ * H₁ p *
         (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
          M.ρ (ω (p.1 + 1, p.2)))).trace.re) +
      (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ * H₂ p *
         (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
          M.ρ (ω (p.1, p.2 + 1)))).trace.re))
  have hH_sites : ∀ p ∈ cellHorizEdges R, p ∈ cellSites R ∧ (p.1 + 1, p.2) ∈ cellSites R := fun p hp => by
    unfold cellHorizEdges at hp; unfold cellSites
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩; rcases Finset.mem_Ico.mp h1 with ⟨a, b⟩
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨a, by omega⟩, h2⟩,
           Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h2⟩⟩
  have hV_sites : ∀ p ∈ cellVertEdges R, p ∈ cellSites R ∧ (p.1, p.2 + 1) ∈ cellSites R := fun p hp => by
    unfold cellVertEdges at hp; unfold cellSites
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩; rcases Finset.mem_Ico.mp h2 with ⟨a, b⟩
    exact ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨a, by omega⟩⟩,
           Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
  have hB_eq : ∀ t η, pinnedCellBondSum M C₀ M_H M_V
      ((restrictSubcell C (ringRotFlow M u hu t ω_ring) c).extendConfig (subcellRotFlow M c u hu t η)) =
      mkBond M_H M_V t η := fun t η => by
    unfold pinnedCellBondSum; dsimp only [mkBond, C₀]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η p (hH_sites p hp).1,
          rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η (p.1 + 1, p.2) (hH_sites p hp).2]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η p (hV_sites p hp).1,
          rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η (p.1, p.2 + 1) (hV_sites p hp).2]
  have hC_eq : ∀ t η, pinnedCellCurrentOfField M C₀ F₁c F₂c
      ((restrictSubcell C (ringRotFlow M u hu t ω_ring) c).extendConfig (subcellRotFlow M c u hu t η)) =
      mkCur F₁c F₂c t η := fun t η => by
    unfold pinnedCellCurrentOfField; dsimp only [mkCur, C₀]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η p (hH_sites p hp).1,
          rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η (p.1 + 1, p.2) (hH_sites p hp).2]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η p (hV_sites p hp).1,
          rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η (p.1, p.2 + 1) (hV_sites p hp).2]
  have hB_cont : ∀ A₁ A₂, Continuous (Function.uncurry (mkBond A₁ A₂)) := fun A₁ A₂ =>
    Continuous.mul continuous_const (Continuous.add
      (continuous_finsetSum _ fun p _ => Continuous.mul continuous_const (continuous_rot_edge_trace_r2 M C₀ c u p (p.1 + 1, p.2) (A₁ p)))
      (continuous_finsetSum _ fun p _ => Continuous.mul continuous_const (continuous_rot_edge_trace_r2 M C₀ c u p (p.1, p.2 + 1) (A₂ p))))
  have hC_cont : ∀ H₁ H₂, Continuous (Function.uncurry (mkCur H₁ H₂)) := fun H₁ H₂ =>
    Continuous.mul continuous_const (Continuous.add
      (continuous_finsetSum _ fun p _ => Continuous.mul continuous_const (continuous_rot_edge_trace_r2 M C₀ c u p (p.1 + 1, p.2) (H₁ p)))
      (continuous_finsetSum _ fun p _ => Continuous.mul continuous_const (continuous_rot_edge_trace_r2 M C₀ c u p (p.1, p.2 + 1) (H₂ p))))
  have hB_deriv : ∀ η t, HasDerivAt (fun s => mkBond M_H M_V s η) (mkBond M'.1 M'.2 t η) t := fun η t => by
    have hH := HasDerivAt.fun_sum (u := cellHorizEdges R) fun p _ =>
      (hasDerivAt_edgeTest_leftRot_at M (M_H p)
        (u (subcellShiftSite R c p)) (u (subcellShiftSite R c (p.1 + 1, p.2)))
        (hu (subcellShiftSite R c p)).1 (C₀.extendConfig η p) (C₀.extendConfig η (p.1 + 1, p.2)) t).const_mul
        (horizEdgeWeight R p * C₀.horizCoupling p)
    have hV := HasDerivAt.fun_sum (u := cellVertEdges R) fun p _ =>
      (hasDerivAt_edgeTest_leftRot_at M (M_V p)
        (u (subcellShiftSite R c p)) (u (subcellShiftSite R c (p.1, p.2 + 1)))
        (hu (subcellShiftSite R c p)).1 (C₀.extendConfig η p) (C₀.extendConfig η (p.1, p.2 + 1)) t).const_mul
        (vertEdgeWeight R p * C₀.vertCoupling p)
    exact (hH.add hV).const_mul ((R : ℝ) ^ 2)⁻¹
  have hC_deriv : ∀ η t, HasDerivAt (fun s => mkCur F₁c F₂c s η)
      (mkCur
        (fun p => F₁c p * u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p) * F₁c p)
        (fun p => F₂c p * u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p) * F₂c p)
        t η) t := fun η t => by
    have hH := HasDerivAt.fun_sum (u := cellHorizEdges R) fun p _ =>
      (hasDerivAt_edgeTest_leftRot_at M (F₁c p)
        (u (subcellShiftSite R c p)) (u (subcellShiftSite R c (p.1 + 1, p.2)))
        (hu (subcellShiftSite R c p)).1 (C₀.extendConfig η p) (C₀.extendConfig η (p.1 + 1, p.2)) t).const_mul
        (horizEdgeWeight R p * C₀.horizCoupling p)
    have hV := HasDerivAt.fun_sum (u := cellVertEdges R) fun p _ =>
      (hasDerivAt_edgeTest_leftRot_at M (F₂c p)
        (u (subcellShiftSite R c p)) (u (subcellShiftSite R c (p.1, p.2 + 1)))
        (hu (subcellShiftSite R c p)).1 (C₀.extendConfig η p) (C₀.extendConfig η (p.1, p.2 + 1)) t).const_mul
        (vertEdgeWeight R p * C₀.vertCoupling p)
    exact (hH.add hV).const_mul (-(1 / (R : ℝ)))
  exact hasDerivAt_subcellExpect_ringRot_gen M hR hL C c u hu hmatch ω_ring
    (fun ω => pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω)
    (fun ω => pinnedCellBondSum M C₀ M'.1 M'.2 ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω +
      pinnedCellBondSum M C₀ M_H M_V ω *
        (pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c ω +
          (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c F₁c F₂c ω))
    (fun t η => mkBond M_H M_V t η * mkCur F₁c F₂c t η)
    (fun t η => mkBond M'.1 M'.2 t η * mkCur F₁c F₂c t η +
      mkBond M_H M_V t η * mkCur
        (fun p => F₁c p * u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p) * F₁c p)
        (fun p => F₂c p * u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p) * F₂c p) t η)
    (fun t η => by rw [hB_eq t η, hC_eq t η])
    (fun η => by
      dsimp only [mkBond, mkCur, pinnedCellBondSum, pinnedCellCurrentOfField]
      simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]; rfl)
    (fun η => by
      dsimp only [mkBond, mkCur, pinnedCellBondSum, pinnedCellCurrentOfField]
      simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
      rw [current_rotDeriv_at_zero_r2 M hR hL C₀ c u F₁ F₂ (C₀.extendConfig η)]; rfl)
    (fun η t => (hB_deriv η t).mul (hC_deriv η t))
    ((hB_cont M_H M_V).mul (hC_cont F₁c F₂c))
    (((hB_cont M'.1 M'.2).mul (hC_cont F₁c F₂c)).add ((hB_cont M_H M_V).mul (hC_cont _ _)))

/-- Exact `hmatch` rotation derivative of `E_c[(X_c(F) * X_c(G)) * X_c(H)]`! -/
public theorem hasDerivAt_subcellCurrentProd3_ringRot_gen (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (u F₁ F₂ G₁ G₂ H₁ H₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (hmatch : ∀ q ∈ cellBoundary R, subcellShiftSite R c q ∉ ringSites R L →
      u (subcellShiftSite R c q) = 0)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    let C₀ := restrictSubcell C ω_ring c
    let F₁c := fun q => F₁ (subcellShiftSite R c q)
    let F₂c := fun q => F₂ (subcellShiftSite R c q)
    let G₁c := fun q => G₁ (subcellShiftSite R c q)
    let G₂c := fun q => G₂ (subcellShiftSite R c q)
    let H₁c := fun q => H₁ (subcellShiftSite R c q)
    let H₂c := fun q => H₂ (subcellShiftSite R c q)
    let dSu₁c := fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q)
    let dSu₂c := fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)
    let BuF₁c := fun q => (endpointAvgBracketField u F₁ F₂).1 (subcellShiftSite R c q)
    let BuF₂c := fun q => (endpointAvgBracketField u F₁ F₂).2 (subcellShiftSite R c q)
    let BuG₁c := fun q => (endpointAvgBracketField u G₁ G₂).1 (subcellShiftSite R c q)
    let BuG₂c := fun q => (endpointAvgBracketField u G₁ G₂).2 (subcellShiftSite R c q)
    let BuH₁c := fun q => (endpointAvgBracketField u H₁ H₂).1 (subcellShiftSite R c q)
    let BuH₂c := fun q => (endpointAvgBracketField u H₁ H₂).2 (subcellShiftSite R c q)
    let XF := pinnedCellCurrentOfField M C₀ F₁c F₂c
    let XG := pinnedCellCurrentOfField M C₀ G₁c G₂c
    let XH := pinnedCellCurrentOfField M C₀ H₁c H₂c
    let XU := pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c
    let dXF := fun ω => pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c ω +
      (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c F₁c F₂c ω
    let dXG := fun ω => pinnedCellCurrentOfField M C₀ BuG₁c BuG₂c ω +
      (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c G₁c G₂c ω
    let dXH := fun ω => pinnedCellCurrentOfField M C₀ BuH₁c BuH₂c ω +
      (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c H₁c H₂c ω
    HasDerivAt
      (fun t : ℝ => pinnedCellExpect M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) (fun ω =>
        (pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) F₁c F₂c ω *
         pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) G₁c G₂c ω) *
        pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) H₁c H₂c ω))
      (pinnedCellExpect M C₀ (fun ω =>
          (dXF ω * XG ω + XF ω * dXG ω) * XH ω + (XF ω * XG ω) * dXH ω) -
        (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => ((XF ω * XG ω) * XH ω) * XU ω) -
          pinnedCellExpect M C₀ (fun ω => (XF ω * XG ω) * XH ω) * pinnedCellExpect M C₀ XU))
      0 := by
  intro C₀ F₁c F₂c G₁c G₂c H₁c H₂c dSu₁c dSu₂c BuF₁c BuF₂c BuG₁c BuG₂c BuH₁c BuH₂c XF XG XH XU dXF dXG dXH
  change HasDerivAt
    (fun t : ℝ => pinnedCellExpect M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c)
      (fun ω => (XF ω * XG ω) * XH ω)) _ 0
  let mkCur : (LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →
      (LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →
      ℝ → ({q // q ∈ cellInterior R} → M.G) → ℝ := fun A₁ A₂ t η =>
    let ω := C₀.extendConfig η;
    -((1 : ℝ) / (R : ℝ)) * (
      (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ * A₁ p *
         (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
          M.ρ (ω (p.1 + 1, p.2)))).trace.re) +
      (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ * A₂ p *
         (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
          M.ρ (ω (p.1, p.2 + 1)))).trace.re))
  have hH_sites : ∀ p ∈ cellHorizEdges R, p ∈ cellSites R ∧ (p.1 + 1, p.2) ∈ cellSites R := fun p hp => by
    unfold cellHorizEdges at hp; unfold cellSites
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩; rcases Finset.mem_Ico.mp h1 with ⟨a, b⟩
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨a, by omega⟩, h2⟩,
           Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h2⟩⟩
  have hV_sites : ∀ p ∈ cellVertEdges R, p ∈ cellSites R ∧ (p.1, p.2 + 1) ∈ cellSites R := fun p hp => by
    unfold cellVertEdges at hp; unfold cellSites
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩; rcases Finset.mem_Ico.mp h2 with ⟨a, b⟩
    exact ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨a, by omega⟩⟩,
           Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
  have hmk_eq : ∀ A₁ A₂ t η, pinnedCellCurrentOfField M C₀ A₁ A₂
      ((restrictSubcell C (ringRotFlow M u hu t ω_ring) c).extendConfig (subcellRotFlow M c u hu t η)) =
      mkCur A₁ A₂ t η := fun A₁ A₂ t η => by
    unfold pinnedCellCurrentOfField; dsimp only [mkCur, C₀]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η p (hH_sites p hp).1,
          rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η (p.1 + 1, p.2) (hH_sites p hp).2]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η p (hV_sites p hp).1,
          rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η (p.1, p.2 + 1) (hV_sites p hp).2]
  have hmk_cont : ∀ A₁ A₂, Continuous (Function.uncurry (mkCur A₁ A₂)) := fun A₁ A₂ =>
    Continuous.mul continuous_const (Continuous.add
      (continuous_finsetSum _ fun p _ => Continuous.mul continuous_const (continuous_rot_edge_trace_r2 M C₀ c u p (p.1 + 1, p.2) (A₁ p)))
      (continuous_finsetSum _ fun p _ => Continuous.mul continuous_const (continuous_rot_edge_trace_r2 M C₀ c u p (p.1, p.2 + 1) (A₂ p))))
  have hmk_deriv : ∀ A₁ A₂ η t, HasDerivAt (fun s => mkCur A₁ A₂ s η)
      (mkCur
        (fun p => A₁ p * u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p) * A₁ p)
        (fun p => A₂ p * u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p) * A₂ p)
        t η) t := fun A₁ A₂ η t => by
    have hH := HasDerivAt.fun_sum (u := cellHorizEdges R) fun p _ =>
      (hasDerivAt_edgeTest_leftRot_at M (A₁ p)
        (u (subcellShiftSite R c p)) (u (subcellShiftSite R c (p.1 + 1, p.2)))
        (hu (subcellShiftSite R c p)).1 (C₀.extendConfig η p) (C₀.extendConfig η (p.1 + 1, p.2)) t).const_mul
        (horizEdgeWeight R p * C₀.horizCoupling p)
    have hV := HasDerivAt.fun_sum (u := cellVertEdges R) fun p _ =>
      (hasDerivAt_edgeTest_leftRot_at M (A₂ p)
        (u (subcellShiftSite R c p)) (u (subcellShiftSite R c (p.1, p.2 + 1)))
        (hu (subcellShiftSite R c p)).1 (C₀.extendConfig η p) (C₀.extendConfig η (p.1, p.2 + 1)) t).const_mul
        (vertEdgeWeight R p * C₀.vertCoupling p)
    exact (hH.add hV).const_mul (-(1 / (R : ℝ)))
  let fR := mkCur F₁c F₂c
  let gR := mkCur G₁c G₂c
  let hR' := mkCur H₁c H₂c
  let dfR := mkCur (fun p => F₁c p * u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p) * F₁c p)
    (fun p => F₂c p * u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p) * F₂c p)
  let dgR := mkCur (fun p => G₁c p * u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p) * G₁c p)
    (fun p => G₂c p * u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p) * G₂c p)
  let dhR := mkCur (fun p => H₁c p * u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p) * H₁c p)
    (fun p => H₂c p * u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p) * H₂c p)
  exact hasDerivAt_subcellExpect_ringRot_gen M hR hL C c u hu hmatch ω_ring
    (fun ω => (XF ω * XG ω) * XH ω)
    (fun ω => (dXF ω * XG ω + XF ω * dXG ω) * XH ω + (XF ω * XG ω) * dXH ω)
    (fun t η => (fR t η * gR t η) * hR' t η)
    (fun t η => (dfR t η * gR t η + fR t η * dgR t η) * hR' t η + (fR t η * gR t η) * dhR t η)
    (fun t η => by dsimp only [fR, gR, hR', XF, XG, XH]; rw [hmk_eq F₁c F₂c t η, hmk_eq G₁c G₂c t η, hmk_eq H₁c H₂c t η])
    (fun η => by
      dsimp only [fR, gR, hR', mkCur, XF, XG, XH, pinnedCellCurrentOfField]
      simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]; rfl)
    (fun η => by
      dsimp only [fR, gR, hR', dfR, dgR, dhR, mkCur, XF, XG, XH, dXF, dXG, dXH]
      simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
      rw [current_rotDeriv_at_zero_r2 M hR hL C₀ c u F₁ F₂ (C₀.extendConfig η),
          current_rotDeriv_at_zero_r2 M hR hL C₀ c u G₁ G₂ (C₀.extendConfig η),
          current_rotDeriv_at_zero_r2 M hR hL C₀ c u H₁ H₂ (C₀.extendConfig η)]; rfl)
    (fun η t => ((hmk_deriv F₁c F₂c η t).mul (hmk_deriv G₁c G₂c η t)).mul (hmk_deriv H₁c H₂c η t))
    (((hmk_cont F₁c F₂c).mul (hmk_cont G₁c G₂c)).mul (hmk_cont H₁c H₂c))
    ((((hmk_cont _ _).mul (hmk_cont G₁c G₂c)).add ((hmk_cont F₁c F₂c).mul (hmk_cont _ _))).mul (hmk_cont H₁c H₂c)
      |>.add (((hmk_cont F₁c F₂c).mul (hmk_cont G₁c G₂c)).mul (hmk_cont _ _)))

/-! ### 3. Reusable `r = 1` Building-Block Bounds Under `[Liu, Prop. 5.1]` -/

private lemma pinnedCellExpect_add_eq (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (f g : LatticeConfig M.G → ℝ)
    (hf : Continuous (fun η => f (C₀.extendConfig η)))
    (hg : Continuous (fun η => g (C₀.extendConfig η))) :
    pinnedCellExpect M C₀ (fun ω => f ω + g ω) = pinnedCellExpect M C₀ f + pinnedCellExpect M C₀ g := by
  have hB : Continuous (pinnedCellBoltzmann M C₀) := by
    refine continuous_pinnedCellBoltzmann_of_ext M (fun _ => C₀) id
      (fun _ => continuous_const) (fun _ => continuous_const) fun p => by
      unfold PinnedCellData.extendConfig
      by_cases hp : p ∈ cellInterior R
      · simp only [hp, ↓reduceDIte]; exact continuous_apply (⟨p, hp⟩ : {x // x ∈ cellInterior R})
      · simp only [hp, ↓reduceDIte]; exact continuous_const
  unfold pinnedCellExpect
  have hrew : (fun η => pinnedCellBoltzmann M C₀ η * (f (C₀.extendConfig η) + g (C₀.extendConfig η))) =
      fun η => pinnedCellBoltzmann M C₀ η * f (C₀.extendConfig η) +
        pinnedCellBoltzmann M C₀ η * g (C₀.extendConfig η) := funext fun _ => by ring
  have hI1 : Integrable (fun η => pinnedCellBoltzmann M C₀ η * f (C₀.extendConfig η))
      (M.productHaar {x // x ∈ cellInterior R}) :=
    (hB.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI2 : Integrable (fun η => pinnedCellBoltzmann M C₀ η * g (C₀.extendConfig η))
      (M.productHaar {x // x ∈ cellInterior R}) :=
    (hB.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hrew, integral_add hI1 hI2]
  ring

private lemma pinnedCellExpect_const_mul_eq (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (a : ℝ) (f : LatticeConfig M.G → ℝ) :
    pinnedCellExpect M C₀ (fun ω => a * f ω) = a * pinnedCellExpect M C₀ f := by
  unfold pinnedCellExpect
  have hrew : (fun η => pinnedCellBoltzmann M C₀ η * (a * f (C₀.extendConfig η))) =
      fun η => a * (pinnedCellBoltzmann M C₀ η * f (C₀.extendConfig η)) := funext fun _ => by ring
  rw [hrew, integral_const_mul]; ring

private lemma bondSumRotDeriv_norm_le {N R L : ℕ} (c : Fin L × Fin L)
    (v M_H M_V : LatticeSite → Matrix (Fin N) (Fin N) ℂ)
    {K : ℝ} (hK : 0 ≤ K)
    (hMH : ∀ p ∈ cellHorizEdges R, Real.sqrt (frobNormSq (M_H p)) ≤ K)
    (hMV : ∀ p ∈ cellVertEdges R, Real.sqrt (frobNormSq (M_V p)) ≤ K) :
    (∀ p ∈ cellHorizEdges R, Real.sqrt (frobNormSq ((subcellBondSumRotDeriv R c v M_H M_V).1 p)) ≤
      2 * subcellSiteSup R L c v * K) ∧
    (∀ p ∈ cellVertEdges R, Real.sqrt (frobNormSq ((subcellBondSumRotDeriv R c v M_H M_V).2 p)) ≤
      2 * subcellSiteSup R L c v * K) := by
  have hU_nn := subcellSiteSup_nonneg R L c v
  have hH_sites : ∀ p ∈ cellHorizEdges R, p ∈ cellSites R ∧ (p.1 + 1, p.2) ∈ cellSites R := fun p hp => by
    unfold cellHorizEdges at hp; unfold cellSites
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩; rcases Finset.mem_Ico.mp h1 with ⟨a, b⟩
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨a, by omega⟩, h2⟩,
           Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h2⟩⟩
  have hV_sites : ∀ p ∈ cellVertEdges R, p ∈ cellSites R ∧ (p.1, p.2 + 1) ∈ cellSites R := fun p hp => by
    unfold cellVertEdges at hp; unfold cellSites
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩; rcases Finset.mem_Ico.mp h2 with ⟨a, b⟩
    exact ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨a, by omega⟩⟩,
           Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
  constructor
  · intro p hp
    unfold subcellBondSumRotDeriv; dsimp only
    have h1 := sqrt_frobNormSq_sub_le (M_H p * v (subcellShiftSite R c (p.1 + 1, p.2)))
      (v (subcellShiftSite R c p) * M_H p)
    have h2 := le_trans (sqrt_frobNormSq_mul_le (M_H p) (v (subcellShiftSite R c (p.1 + 1, p.2))))
      (mul_le_mul (hMH p hp) (le_subcellSiteSup (u := v) (hH_sites p hp).2) (Real.sqrt_nonneg _) hK)
    have h3 := le_trans (sqrt_frobNormSq_mul_le (v (subcellShiftSite R c p)) (M_H p))
      (mul_le_mul (le_subcellSiteSup (u := v) (hH_sites p hp).1) (hMH p hp) (Real.sqrt_nonneg _) hU_nn)
    linarith only [h1, h2, h3]
  · intro p hp
    unfold subcellBondSumRotDeriv; dsimp only
    have h1 := sqrt_frobNormSq_sub_le (M_V p * v (subcellShiftSite R c (p.1, p.2 + 1)))
      (v (subcellShiftSite R c p) * M_V p)
    have h2 := le_trans (sqrt_frobNormSq_mul_le (M_V p) (v (subcellShiftSite R c (p.1, p.2 + 1))))
      (mul_le_mul (hMV p hp) (le_subcellSiteSup (u := v) (hV_sites p hp).2) (Real.sqrt_nonneg _) hK)
    have h3 := le_trans (sqrt_frobNormSq_mul_le (v (subcellShiftSite R c p)) (M_V p))
      (mul_le_mul (le_subcellSiteSup (u := v) (hV_sites p hp).1) (hMV p hp) (Real.sqrt_nonneg _) hU_nn)
    linarith only [h1, h2, h3]

private lemma contact_bondSum_norm_le {N R : ℕ}
    (A₁ A₂ B₁ B₂ : LatticeSite → Matrix (Fin N) (Fin N) ℂ) :
    let K_H := fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (A₁ p * B₁ p + B₁ p * A₁ p)
    let K_V := fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (A₂ p * B₂ p + B₂ p * A₂ p)
    (∀ p ∈ cellHorizEdges R, Real.sqrt (frobNormSq (K_H p)) ≤
      staggeredCellC1Norm R A₁ A₂ * staggeredCellC1Norm R B₁ B₂) ∧
    (∀ p ∈ cellVertEdges R, Real.sqrt (frobNormSq (K_V p)) ≤
      staggeredCellC1Norm R A₁ A₂ * staggeredCellC1Norm R B₁ B₂) := by
  have hle_H : ∀ (F₁ F₂ : LatticeSite → Matrix (Fin N) (Fin N) ℂ) (p : LatticeSite),
      p ∈ cellHorizEdges R → Real.sqrt (frobNormSq (F₁ p)) ≤ staggeredCellC1Norm R F₁ F₂ := fun F₁ F₂ p hp => by
    unfold staggeredCellC1Norm
    have h1 : Real.sqrt (frobNormSq (F₁ p)) ≤ finsetSupNonneg (cellHorizEdges R) (fun q => Real.sqrt (frobNormSq (F₁ q))) := by
      unfold finsetSupNonneg; have hne : (cellHorizEdges R).Nonempty := ⟨p, hp⟩
      rw [dite_eq_left hne]; exact le_trans (Finset.le_sup' (fun q => Real.sqrt (frobNormSq (F₁ q))) hp) (le_max_right _ _)
    have hnn : ∀ (s : Finset LatticeSite) (g : LatticeSite → ℝ), 0 ≤ finsetSupNonneg s g := fun s g => by
      unfold finsetSupNonneg; split_ifs; exact le_max_left _ _; rfl
    have h2 : 0 ≤ (R : ℝ) * (finsetSupNonneg (validGridNeighbors (cellHorizEdges R) (1, 0))
          (fun q => Real.sqrt (frobNormSq (F₁ (q.1 + 1, q.2) - F₁ q))) +
        finsetSupNonneg (validGridNeighbors (cellHorizEdges R) (0, 1))
          (fun q => Real.sqrt (frobNormSq (F₁ (q.1, q.2 + 1) - F₁ q))) +
        finsetSupNonneg (validGridNeighbors (cellVertEdges R) (1, 0))
          (fun q => Real.sqrt (frobNormSq (F₂ (q.1 + 1, q.2) - F₂ q))) +
        finsetSupNonneg (validGridNeighbors (cellVertEdges R) (0, 1))
          (fun q => Real.sqrt (frobNormSq (F₂ (q.1, q.2 + 1) - F₂ q)))) :=
      mul_nonneg (Nat.cast_nonneg R) (add_nonneg (add_nonneg (add_nonneg (hnn _ _) (hnn _ _)) (hnn _ _)) (hnn _ _))
    linarith only [h1, hnn (cellVertEdges R) (fun q => Real.sqrt (frobNormSq (F₂ q))), h2]
  have hle_V : ∀ (F₁ F₂ : LatticeSite → Matrix (Fin N) (Fin N) ℂ) (p : LatticeSite),
      p ∈ cellVertEdges R → Real.sqrt (frobNormSq (F₂ p)) ≤ staggeredCellC1Norm R F₁ F₂ := fun F₁ F₂ p hp => by
    unfold staggeredCellC1Norm
    have h1 : Real.sqrt (frobNormSq (F₂ p)) ≤ finsetSupNonneg (cellVertEdges R) (fun q => Real.sqrt (frobNormSq (F₂ q))) := by
      unfold finsetSupNonneg; have hne : (cellVertEdges R).Nonempty := ⟨p, hp⟩
      rw [dite_eq_left hne]; exact le_trans (Finset.le_sup' (fun q => Real.sqrt (frobNormSq (F₂ q))) hp) (le_max_right _ _)
    have hnn : ∀ (s : Finset LatticeSite) (g : LatticeSite → ℝ), 0 ≤ finsetSupNonneg s g := fun s g => by
      unfold finsetSupNonneg; split_ifs; exact le_max_left _ _; rfl
    have h2 : 0 ≤ (R : ℝ) * (finsetSupNonneg (validGridNeighbors (cellHorizEdges R) (1, 0))
          (fun q => Real.sqrt (frobNormSq (F₁ (q.1 + 1, q.2) - F₁ q))) +
        finsetSupNonneg (validGridNeighbors (cellHorizEdges R) (0, 1))
          (fun q => Real.sqrt (frobNormSq (F₁ (q.1, q.2 + 1) - F₁ q))) +
        finsetSupNonneg (validGridNeighbors (cellVertEdges R) (1, 0))
          (fun q => Real.sqrt (frobNormSq (F₂ (q.1 + 1, q.2) - F₂ q))) +
        finsetSupNonneg (validGridNeighbors (cellVertEdges R) (0, 1))
          (fun q => Real.sqrt (frobNormSq (F₂ (q.1, q.2 + 1) - F₂ q)))) :=
      mul_nonneg (Nat.cast_nonneg R) (add_nonneg (add_nonneg (add_nonneg (hnn _ _) (hnn _ _)) (hnn _ _)) (hnn _ _))
    linarith only [h1, hnn (cellHorizEdges R) (fun q => Real.sqrt (frobNormSq (F₁ q))), h2]
  constructor
  · intro p hp
    dsimp only
    rw [sqrt_frobNormSq_smul (-(1 / 2 : ℝ))]
    have habs : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [habs]
    have h1 := sqrt_frobNormSq_add_le (A₁ p * B₁ p) (B₁ p * A₁ p)
    have h2 := le_trans (sqrt_frobNormSq_mul_le _ _)
      (mul_le_mul (hle_H A₁ A₂ p hp) (hle_H B₁ B₂ p hp) (Real.sqrt_nonneg _) (staggeredCellC1Norm_nonneg R A₁ A₂))
    have h3 := le_trans (sqrt_frobNormSq_mul_le _ _)
      (mul_le_mul (hle_H B₁ B₂ p hp) (hle_H A₁ A₂ p hp) (Real.sqrt_nonneg _) (staggeredCellC1Norm_nonneg R B₁ B₂))
    linarith only [h1, h2, h3]
  · intro p hp
    dsimp only
    rw [sqrt_frobNormSq_smul (-(1 / 2 : ℝ))]
    have habs : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [habs]
    have h1 := sqrt_frobNormSq_add_le (A₂ p * B₂ p) (B₂ p * A₂ p)
    have h2 := le_trans (sqrt_frobNormSq_mul_le _ _)
      (mul_le_mul (hle_V A₁ A₂ p hp) (hle_V B₁ B₂ p hp) (Real.sqrt_nonneg _) (staggeredCellC1Norm_nonneg R A₁ A₂))
    have h3 := le_trans (sqrt_frobNormSq_mul_le _ _)
      (mul_le_mul (hle_V B₁ B₂ p hp) (hle_V A₁ A₂ p hp) (Real.sqrt_nonneg _) (staggeredCellC1Norm_nonneg R B₁ B₂))
    linarith only [h1, h2, h3]

/-- Reusable `r = 1` bound for `E_c[B(M_H, M_V)]`. -/
private lemma abs_deriv_subcellBondSum_le (M : PCMGroupRep) {β : ℝ} (hβ : 0 < β)
    {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (v : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hv : ∀ x, IsInLieAlg M (v x))
    (hmatch : ∀ q ∈ cellBoundary R, subcellShiftSite R c q ∉ ringSites R L →
      v (subcellShiftSite R c q) = 0)
    (ω_ring : {x // x ∈ ringSites R L} → M.G)
    {L8 : ℝ} (hL8_nn : 0 ≤ L8)
    (hL8_v : (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
        |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)) ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
      L8 * staggeredCellC1Norm R
        (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)))
    (M_H M_V : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {K : ℝ} (hK : 0 ≤ K)
    (hMH : ∀ p ∈ cellHorizEdges R, Real.sqrt (frobNormSq (M_H p)) ≤ K)
    (hMV : ∀ p ∈ cellVertEdges R, Real.sqrt (frobNormSq (M_V p)) ≤ K) :
    let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
    let V : ℝ := subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
      (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
      (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))
    ∃ d : ℝ,
      HasDerivAt (fun t : ℝ => pinnedCellExpect M (restrictSubcell C (ringRotFlow M v hv t ω_ring) c)
        (pinnedCellBondSum M (restrictSubcell C (ringRotFlow M v hv t ω_ring) c) M_H M_V)) d 0 ∧
      |d| ≤ 2 * M_sc * (1 + M_sc) * K * V := by
  set C₀ := restrictSubcell C ω_ring c
  set B_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ)
  set M_sc : ℝ := B_sc + L8
  set U := subcellSiteSup R L c v
  set NV := staggeredCellC1Norm R
    (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
    (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))
  set G_v := (L : ℝ)⁻¹ * NV
  set V := U + G_v
  have hB_nn : 0 ≤ B_sc := by positivity
  have hM_nn : 0 ≤ M_sc := by linarith only [hB_nn, hL8_nn]
  have hU_nn : 0 ≤ U := subcellSiteSup_nonneg R L c v
  have hNV_nn : 0 ≤ NV := staggeredCellC1Norm_nonneg R _ _
  have hGv_nn : 0 ≤ G_v := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) hNV_nn
  have hd := hasDerivAt_subcellBondSum_ringRot_gen M hR hL C c v hv hmatch ω_ring M_H M_V
  refine ⟨_, hd, ?_⟩
  have hM' := bondSumRotDeriv_norm_le c v M_H M_V hK hMH hMV
  have hB1 : |pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ (subcellBondSumRotDeriv R c v M_H M_V).1
      (subcellBondSumRotDeriv R c v M_H M_V).2)| ≤ B_sc * (2 * U * K) :=
    abs_pinnedCellExpect_prod1_le M C₀ _ (continuous_pinnedCellBondSum_ext M C₀ _ _)
      (pinnedCellExpect_const_bound_pow8 M C₀ _ (continuous_pinnedCellBondSum_ext M C₀ _ _) (by positivity)
        (fun ω => abs_pinnedCellBondSum_le M hβ hR C₀ _ _ (2 * U * K) (by positivity) hM'.1 hM'.2 ω))
  have hB0_pow := pinnedCellExpect_const_bound_pow8 M C₀ (pinnedCellBondSum M C₀ M_H M_V)
    (continuous_pinnedCellBondSum_ext M C₀ M_H M_V) (by positivity)
    (fun ω => abs_pinnedCellBondSum_le M hβ hR C₀ M_H M_V K hK hMH hMV ω)
  have hB2 : |pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ M_H M_V ω *
      pinnedCellCurrentOfField M C₀ (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)) ω)| ≤ (B_sc * K) * (L8 * NV) :=
    abs_pinnedCellExpect_prod2_le M C₀ _ _ (continuous_pinnedCellBondSum_ext M C₀ M_H M_V)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hB0_pow hL8_v
  have hB3 : |pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ M_H M_V)| ≤ B_sc * K :=
    abs_pinnedCellExpect_prod1_le M C₀ _ (continuous_pinnedCellBondSum_ext M C₀ M_H M_V) hB0_pow
  have hB4 : |pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀
      (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
      (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)))| ≤ L8 * NV :=
    abs_pinnedCellExpect_prod1_le M C₀ _ (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hL8_v
  have htri : |pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ (subcellBondSumRotDeriv R c v M_H M_V).1
      (subcellBondSumRotDeriv R c v M_H M_V).2) -
    (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ M_H M_V ω *
      pinnedCellCurrentOfField M C₀ (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)) ω) -
      pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ M_H M_V) *
      pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀
        (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))))| ≤
      B_sc * (2 * U * K) + (L : ℝ)⁻¹ * ((B_sc * K) * (L8 * NV) + (B_sc * K) * (L8 * NV)) := by
    have h2 : |pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ M_H M_V ω *
        pinnedCellCurrentOfField M C₀ (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)) ω) -
        pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ M_H M_V) *
        pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀
          (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)))| ≤
        (B_sc * K) * (L8 * NV) + (B_sc * K) * (L8 * NV) := by
      calc |pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ M_H M_V ω *
              pinnedCellCurrentOfField M C₀ (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
                (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)) ω) -
            pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ M_H M_V) *
            pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀
              (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)))|
          ≤ |pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ M_H M_V ω *
              pinnedCellCurrentOfField M C₀ (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
                (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)) ω)| +
            |pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ M_H M_V) *
              pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀
                (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
                (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)))| := abs_sub _ _
        _ = |pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ M_H M_V ω *
              pinnedCellCurrentOfField M C₀ (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
                (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)) ω)| +
            |pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ M_H M_V)| *
              |pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀
                (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
                (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)))| := by rw [abs_mul]
        _ ≤ (B_sc * K) * (L8 * NV) + (B_sc * K) * (L8 * NV) :=
            add_le_add hB2 (mul_le_mul hB3 hB4 (abs_nonneg _) (by positivity))
    calc |pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ (subcellBondSumRotDeriv R c v M_H M_V).1
            (subcellBondSumRotDeriv R c v M_H M_V).2) -
          (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ M_H M_V ω *
            pinnedCellCurrentOfField M C₀ (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)) ω) -
            pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ M_H M_V) *
            pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀
              (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))))|
        ≤ |pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ (subcellBondSumRotDeriv R c v M_H M_V).1
            (subcellBondSumRotDeriv R c v M_H M_V).2)| +
          |(L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ M_H M_V ω *
            pinnedCellCurrentOfField M C₀ (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)) ω) -
            pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ M_H M_V) *
            pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀
              (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))))| := abs_sub _ _
      _ = |pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ (subcellBondSumRotDeriv R c v M_H M_V).1
            (subcellBondSumRotDeriv R c v M_H M_V).2)| +
          (L : ℝ)⁻¹ * |pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ M_H M_V ω *
            pinnedCellCurrentOfField M C₀ (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)) ω) -
            pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ M_H M_V) *
            pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀
              (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)))| := by
            rw [abs_mul ((L : ℝ)⁻¹), abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) L))]
      _ ≤ B_sc * (2 * U * K) + (L : ℝ)⁻¹ * ((B_sc * K) * (L8 * NV) + (B_sc * K) * (L8 * NV)) :=
            add_le_add hB1 (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (Nat.cast_nonneg L)))
  have hB_le : B_sc ≤ M_sc := by linarith only [hL8_nn]
  have hL_le : L8 ≤ M_sc := by linarith only [hB_nn]
  have hstep1 : B_sc * (2 * U * K) ≤ 2 * M_sc * K * V := by
    have h1 : B_sc * U ≤ M_sc * V := mul_le_mul hB_le (by linarith only [hGv_nn]) hU_nn hM_nn
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * K)
    linarith only [h2]
  have hstep2 : (L : ℝ)⁻¹ * ((B_sc * K) * (L8 * NV) + (B_sc * K) * (L8 * NV)) ≤ 2 * M_sc ^ 2 * K * V := by
    have hrew : (L : ℝ)⁻¹ * ((B_sc * K) * (L8 * NV) + (B_sc * K) * (L8 * NV)) = 2 * (B_sc * L8) * K * G_v := by
      dsimp only [G_v]; ring
    have hBL : B_sc * L8 ≤ M_sc ^ 2 := by
      have := mul_le_mul hB_le hL_le hL8_nn hM_nn; linarith only [this, show M_sc * M_sc = M_sc ^ 2 by ring]
    have h1 : (B_sc * L8) * G_v ≤ M_sc ^ 2 * V :=
      mul_le_mul hBL (by linarith only [hU_nn]) hGv_nn (sq_nonneg M_sc)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * K)
    linarith only [hrew, h2]
  have hcomb : 2 * M_sc * K * V + 2 * M_sc ^ 2 * K * V = 2 * M_sc * (1 + M_sc) * K * V := by ring
  linarith only [htri, hstep1, hstep2, hcomb]

/-- Reusable `r = 1` bound for `E_c[X_c(F)]`. -/
private lemma abs_deriv_subcellCurrent_le (M : PCMGroupRep) {β : ℝ} (hβ : 0 < β)
    {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (v F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hv : ∀ x, IsInLieAlg M (v x))
    (hmatch : ∀ q ∈ cellBoundary R, subcellShiftSite R c q ∉ ringSites R L →
      v (subcellShiftSite R c q) = 0)
    (ω_ring : {x // x ∈ ringSites R L} → M.G)
    {L8 : ℝ} (hL8_nn : 0 ≤ L8)
    (hL8_F : (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
        |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
      L8 * staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)))
    (hL8_BvF : (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
        |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => (endpointAvgBracketField v F₁ F₂).1 (subcellShiftSite R c q))
          (fun q => (endpointAvgBracketField v F₁ F₂).2 (subcellShiftSite R c q)) ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
      L8 * staggeredCellC1Norm R
        (fun q => (endpointAvgBracketField v F₁ F₂).1 (subcellShiftSite R c q))
        (fun q => (endpointAvgBracketField v F₁ F₂).2 (subcellShiftSite R c q)))
    (hL8_v : (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
        |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)) ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
      L8 * staggeredCellC1Norm R
        (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))) :
    let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
    let NF : ℝ := staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
    let V : ℝ := subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
      (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
      (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))
    ∃ d : ℝ,
      HasDerivAt (fun t : ℝ => pinnedCellExpect M (restrictSubcell C (ringRotFlow M v hv t ω_ring) c)
        (pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M v hv t ω_ring) c)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)))) d 0 ∧
      |d| ≤ 5 * M_sc * (1 + M_sc) * NF * V := by
  set C₀ := restrictSubcell C ω_ring c
  set F₁c := fun q => F₁ (subcellShiftSite R c q)
  set F₂c := fun q => F₂ (subcellShiftSite R c q)
  set dSv₁c := fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q)
  set dSv₂c := fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)
  set BvF₁c := fun q => (endpointAvgBracketField v F₁ F₂).1 (subcellShiftSite R c q)
  set BvF₂c := fun q => (endpointAvgBracketField v F₁ F₂).2 (subcellShiftSite R c q)
  set B_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ)
  set M_sc : ℝ := B_sc + L8
  set NF := staggeredCellC1Norm R F₁c F₂c
  set NV := staggeredCellC1Norm R dSv₁c dSv₂c
  set U := subcellSiteSup R L c v
  set G_v := (L : ℝ)⁻¹ * NV
  set V := U + G_v
  have hB_nn : 0 ≤ B_sc := by positivity
  have hM_nn : 0 ≤ M_sc := by linarith only [hB_nn, hL8_nn]
  have hNF_nn : 0 ≤ NF := staggeredCellC1Norm_nonneg R F₁c F₂c
  have hNV_nn : 0 ≤ NV := staggeredCellC1Norm_nonneg R dSv₁c dSv₂c
  have hU_nn : 0 ≤ U := subcellSiteSup_nonneg R L c v
  have hGv_nn : 0 ≤ G_v := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) hNV_nn
  have hV_nn : 0 ≤ V := by linarith only [hU_nn, hGv_nn]
  have hd := hasDerivAt_subcellCurrent_ringRot_gen M hR hL C c v F₁ F₂ hv hmatch ω_ring
  refine ⟨_, hd, ?_⟩
  have hBvF_norm := staggeredCellC1Norm_endpointAvgBracket_le hR hL c v F₁ F₂
  have hK_norm := contact_bondSum_norm_le (R := R) dSv₁c dSv₂c F₁c F₂c
  have hK_eq : pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c =
      pinnedCellBondSum M C₀
        (fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSv₁c p * F₁c p + F₁c p * dSv₁c p))
        (fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSv₂c p * F₂c p + F₂c p * dSv₂c p)) :=
    funext fun ω => pinnedCellFieldContactBilin_eq_bondSum M C₀ dSv₁c dSv₂c F₁c F₂c ω
  have hK_cont : Continuous (fun η => pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c (C₀.extendConfig η)) := by
    rw [hK_eq]; exact continuous_pinnedCellBondSum_ext M C₀ _ _
  have hE_add : pinnedCellExpect M C₀ (fun ω => pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c ω +
        (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c ω) =
      pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c) +
      (L : ℝ)⁻¹ * pinnedCellExpect M C₀ (pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c) := by
    rw [pinnedCellExpect_add_eq M C₀ _ _ (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
      (continuous_const.mul hK_cont), pinnedCellExpect_const_mul_eq]
  have h1 : |pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c)| ≤ 4 * M_sc * NF * V := by
    have ha := abs_pinnedCellExpect_prod1_le M C₀ _ (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hL8_BvF
    have hb := mul_le_mul_of_nonneg_left hBvF_norm hL8_nn
    have hc : L8 * (4 * NF * V) ≤ 4 * M_sc * NF * V := by
      have := mul_le_mul_of_nonneg_right (show L8 ≤ M_sc by linarith only [hB_nn]) (by positivity : 0 ≤ 4 * NF * V)
      linarith only [this]
    linarith only [ha, hb, hc]
  have h2 : (L : ℝ)⁻¹ * |pinnedCellExpect M C₀ (pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c)| ≤
      M_sc * NF * V := by
    have ha : |pinnedCellExpect M C₀ (pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c)| ≤ B_sc * (NV * NF) := by
      rw [hK_eq]
      exact abs_pinnedCellExpect_prod1_le M C₀ _ (continuous_pinnedCellBondSum_ext M C₀ _ _)
        (pinnedCellExpect_const_bound_pow8 M C₀ _ (continuous_pinnedCellBondSum_ext M C₀ _ _)
          (mul_nonneg hB_nn (mul_nonneg hNV_nn hNF_nn))
          (fun ω => abs_pinnedCellBondSum_le M hβ hR C₀ _ _ (NV * NF) (mul_nonneg hNV_nn hNF_nn) hK_norm.1 hK_norm.2 ω))
    have hb := mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr (Nat.cast_nonneg L))
    have hrew : (L : ℝ)⁻¹ * (B_sc * (NV * NF)) = B_sc * NF * G_v := by dsimp only [G_v]; ring
    have hc : B_sc * NF * G_v ≤ M_sc * NF * V := by
      have hm := mul_le_mul (show B_sc ≤ M_sc by linarith only [hL8_nn]) (show G_v ≤ V by linarith only [hU_nn]) hGv_nn hM_nn
      have := mul_le_mul_of_nonneg_right hm hNF_nn
      linarith only [this]
    linarith only [hb, hrew, hc]
  have h3 : (L : ℝ)⁻¹ * |pinnedCellExpect M C₀ (fun ω => pinnedCellCurrentOfField M C₀ F₁c F₂c ω *
        pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω) -
      pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ F₁c F₂c) *
        pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)| ≤ 2 * M_sc ^ 2 * NF * V := by
    have ha := abs_pinnedCellExpect_prod2_le M C₀ _ _ (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hL8_F hL8_v
    have hb := mul_le_mul
      (abs_pinnedCellExpect_prod1_le M C₀ _ (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hL8_F)
      (abs_pinnedCellExpect_prod1_le M C₀ _ (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hL8_v)
      (abs_nonneg _) (mul_nonneg hL8_nn hNF_nn)
    have hsub : |pinnedCellExpect M C₀ (fun ω => pinnedCellCurrentOfField M C₀ F₁c F₂c ω *
          pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω) -
        pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ F₁c F₂c) *
          pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)| ≤
        L8 * NF * (L8 * NV) + L8 * NF * (L8 * NV) := by
      calc |pinnedCellExpect M C₀ (fun ω => pinnedCellCurrentOfField M C₀ F₁c F₂c ω *
              pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω) -
            pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ F₁c F₂c) *
              pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)|
          ≤ |pinnedCellExpect M C₀ (fun ω => pinnedCellCurrentOfField M C₀ F₁c F₂c ω *
              pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω)| +
            |pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ F₁c F₂c) *
              pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)| := abs_sub _ _
        _ = |pinnedCellExpect M C₀ (fun ω => pinnedCellCurrentOfField M C₀ F₁c F₂c ω *
              pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω)| +
            |pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ F₁c F₂c)| *
              |pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)| := by rw [abs_mul]
        _ ≤ L8 * NF * (L8 * NV) + L8 * NF * (L8 * NV) := add_le_add ha hb
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (Nat.cast_nonneg L))
    have hrew : (L : ℝ)⁻¹ * (L8 * NF * (L8 * NV) + L8 * NF * (L8 * NV)) = 2 * L8 ^ 2 * NF * G_v := by
      dsimp only [G_v]; ring
    have hL2 : L8 ^ 2 ≤ M_sc ^ 2 := pow_le_pow_left₀ hL8_nn (show L8 ≤ M_sc by linarith only [hB_nn]) 2
    have hc : 2 * L8 ^ 2 * NF * G_v ≤ 2 * M_sc ^ 2 * NF * V := by
      have hm := mul_le_mul hL2 (show G_v ≤ V by linarith only [hU_nn]) hGv_nn (sq_nonneg M_sc)
      have := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2 * NF)
      linarith only [this]
    linarith only [hmul, hrew, hc]
  rw [hE_add]
  have ht1 := abs_sub
    (pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c) +
      (L : ℝ)⁻¹ * pinnedCellExpect M C₀ (pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c))
    ((L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => pinnedCellCurrentOfField M C₀ F₁c F₂c ω *
        pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω) -
      pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ F₁c F₂c) *
        pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)))
  have ht2 := abs_add_le (pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c))
    ((L : ℝ)⁻¹ * pinnedCellExpect M C₀ (pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c))
  rw [abs_mul ((L : ℝ)⁻¹), abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) L))] at ht1 ht2
  have hcomb : 4 * M_sc * NF * V + M_sc * NF * V + 2 * M_sc ^ 2 * NF * V ≤ 5 * M_sc * (1 + M_sc) * NF * V := by
    have hnn : 0 ≤ 3 * M_sc ^ 2 * NF * V := by positivity
    linarith only [hnn, show 5 * M_sc * (1 + M_sc) * NF * V = 5 * M_sc * NF * V + 5 * M_sc ^ 2 * NF * V by ring]
  linarith only [ht1, ht2, h1, h2, h3, hcomb]

/-- Reusable `r = 1` bound for `E_c[B(M_H, M_V) * X_c(F)]`. -/
private lemma abs_deriv_subcellBondCurrentProd_le (M : PCMGroupRep) {β : ℝ} (hβ : 0 < β)
    {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (v F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hv : ∀ x, IsInLieAlg M (v x))
    (hmatch : ∀ q ∈ cellBoundary R, subcellShiftSite R c q ∉ ringSites R L →
      v (subcellShiftSite R c q) = 0)
    (ω_ring : {x // x ∈ ringSites R L} → M.G)
    {L8 : ℝ} (hL8_nn : 0 ≤ L8)
    (hL8_F : (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
        |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
      L8 * staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)))
    (hL8_BvF : (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
        |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => (endpointAvgBracketField v F₁ F₂).1 (subcellShiftSite R c q))
          (fun q => (endpointAvgBracketField v F₁ F₂).2 (subcellShiftSite R c q)) ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
      L8 * staggeredCellC1Norm R
        (fun q => (endpointAvgBracketField v F₁ F₂).1 (subcellShiftSite R c q))
        (fun q => (endpointAvgBracketField v F₁ F₂).2 (subcellShiftSite R c q)))
    (hL8_v : (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
        |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)) ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
      L8 * staggeredCellC1Norm R
        (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)))
    (M_H M_V : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {K : ℝ} (hK : 0 ≤ K)
    (hMH : ∀ p ∈ cellHorizEdges R, Real.sqrt (frobNormSq (M_H p)) ≤ K)
    (hMV : ∀ p ∈ cellVertEdges R, Real.sqrt (frobNormSq (M_V p)) ≤ K) :
    let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
    let NF : ℝ := staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
    let V : ℝ := subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
      (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
      (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))
    ∃ d : ℝ,
      HasDerivAt (fun t : ℝ => pinnedCellExpect M (restrictSubcell C (ringRotFlow M v hv t ω_ring) c) (fun ω =>
        pinnedCellBondSum M (restrictSubcell C (ringRotFlow M v hv t ω_ring) c) M_H M_V ω *
        pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M v hv t ω_ring) c)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) ω)) d 0 ∧
      |d| ≤ 7 * M_sc ^ 2 * (1 + M_sc) * K * NF * V := by
  set C₀ := restrictSubcell C ω_ring c
  set F₁c := fun q => F₁ (subcellShiftSite R c q)
  set F₂c := fun q => F₂ (subcellShiftSite R c q)
  set dSv₁c := fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q)
  set dSv₂c := fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)
  set BvF₁c := fun q => (endpointAvgBracketField v F₁ F₂).1 (subcellShiftSite R c q)
  set BvF₂c := fun q => (endpointAvgBracketField v F₁ F₂).2 (subcellShiftSite R c q)
  set B_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ)
  set M_sc : ℝ := B_sc + L8
  set NF := staggeredCellC1Norm R F₁c F₂c
  set NV := staggeredCellC1Norm R dSv₁c dSv₂c
  set U := subcellSiteSup R L c v
  set G_v := (L : ℝ)⁻¹ * NV
  set V := U + G_v
  have hB_nn : 0 ≤ B_sc := by positivity
  have hM_nn : 0 ≤ M_sc := by linarith only [hB_nn, hL8_nn]
  have hNF_nn : 0 ≤ NF := staggeredCellC1Norm_nonneg R F₁c F₂c
  have hNV_nn : 0 ≤ NV := staggeredCellC1Norm_nonneg R dSv₁c dSv₂c
  have hU_nn : 0 ≤ U := subcellSiteSup_nonneg R L c v
  have hGv_nn : 0 ≤ G_v := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) hNV_nn
  have hV_nn : 0 ≤ V := by linarith only [hU_nn, hGv_nn]
  have hB_le : B_sc ≤ M_sc := by linarith only [hL8_nn]
  have hL_le : L8 ≤ M_sc := by linarith only [hB_nn]
  have hd := hasDerivAt_subcellBondCurrentProd_ringRot_gen M hR hL C c v F₁ F₂ hv hmatch ω_ring M_H M_V
  refine ⟨_, hd, ?_⟩
  have hM' := bondSumRotDeriv_norm_le c v M_H M_V hK hMH hMV
  have hBvF_norm := staggeredCellC1Norm_endpointAvgBracket_le hR hL c v F₁ F₂
  have hK_norm := contact_bondSum_norm_le (R := R) dSv₁c dSv₂c F₁c F₂c
  have hK_eq : pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c =
      pinnedCellBondSum M C₀
        (fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSv₁c p * F₁c p + F₁c p * dSv₁c p))
        (fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSv₂c p * F₂c p + F₂c p * dSv₂c p)) :=
    funext fun ω => pinnedCellFieldContactBilin_eq_bondSum M C₀ dSv₁c dSv₂c F₁c F₂c ω
  have hB0_pow := pinnedCellExpect_const_bound_pow8 M C₀ (pinnedCellBondSum M C₀ M_H M_V)
    (continuous_pinnedCellBondSum_ext M C₀ M_H M_V) (by positivity)
    (fun ω => abs_pinnedCellBondSum_le M hβ hR C₀ M_H M_V K hK hMH hMV ω)
  have hB'_pow := pinnedCellExpect_const_bound_pow8 M C₀
    (pinnedCellBondSum M C₀ (subcellBondSumRotDeriv R c v M_H M_V).1 (subcellBondSumRotDeriv R c v M_H M_V).2)
    (continuous_pinnedCellBondSum_ext M C₀ _ _) (by positivity)
    (fun ω => abs_pinnedCellBondSum_le M hβ hR C₀ _ _ (2 * U * K) (by positivity) hM'.1 hM'.2 ω)
  have hK_pow : (pinnedCellExpect M C₀ (fun ω =>
      |pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤ B_sc * (NV * NF) := by
    rw [hK_eq]
    exact pinnedCellExpect_const_bound_pow8 M C₀ _ (continuous_pinnedCellBondSum_ext M C₀ _ _)
      (by positivity) (fun ω => abs_pinnedCellBondSum_le M hβ hR C₀ _ _ (NV * NF) (mul_nonneg hNV_nn hNF_nn) hK_norm.1 hK_norm.2 ω)
  have hK_cont : Continuous (fun η => pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c (C₀.extendConfig η)) := by
    rw [hK_eq]; exact continuous_pinnedCellBondSum_ext M C₀ _ _
  have hE_split :
      pinnedCellExpect M C₀ (fun ω =>
        pinnedCellBondSum M C₀ (subcellBondSumRotDeriv R c v M_H M_V).1 (subcellBondSumRotDeriv R c v M_H M_V).2 ω *
          pinnedCellCurrentOfField M C₀ F₁c F₂c ω +
        pinnedCellBondSum M C₀ M_H M_V ω *
          (pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c ω +
            (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c ω)) =
      pinnedCellExpect M C₀ (fun ω =>
        pinnedCellBondSum M C₀ (subcellBondSumRotDeriv R c v M_H M_V).1 (subcellBondSumRotDeriv R c v M_H M_V).2 ω *
          pinnedCellCurrentOfField M C₀ F₁c F₂c ω) +
      pinnedCellExpect M C₀ (fun ω =>
        pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c ω) +
      (L : ℝ)⁻¹ * pinnedCellExpect M C₀ (fun ω =>
        pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c ω) := by
    have hfun : (fun ω =>
          pinnedCellBondSum M C₀ (subcellBondSumRotDeriv R c v M_H M_V).1 (subcellBondSumRotDeriv R c v M_H M_V).2 ω *
            pinnedCellCurrentOfField M C₀ F₁c F₂c ω +
          pinnedCellBondSum M C₀ M_H M_V ω *
            (pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c ω +
              (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c ω)) =
        fun ω =>
          (pinnedCellBondSum M C₀ (subcellBondSumRotDeriv R c v M_H M_V).1 (subcellBondSumRotDeriv R c v M_H M_V).2 ω *
            pinnedCellCurrentOfField M C₀ F₁c F₂c ω +
           pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c ω) +
          (L : ℝ)⁻¹ * (pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c ω) := by
      funext ω; ring
    rw [hfun,
      pinnedCellExpect_add_eq M C₀ _ _
        (((continuous_pinnedCellBondSum_ext M C₀ _ _).mul (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)).add
          ((continuous_pinnedCellBondSum_ext M C₀ _ _).mul (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)))
        (continuous_const.mul ((continuous_pinnedCellBondSum_ext M C₀ _ _).mul hK_cont)),
      pinnedCellExpect_add_eq M C₀ _ _
        ((continuous_pinnedCellBondSum_ext M C₀ _ _).mul (continuous_pinnedCellCurrentOfField_ext M C₀ _ _))
        ((continuous_pinnedCellBondSum_ext M C₀ _ _).mul (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)),
      pinnedCellExpect_const_mul_eq]
  have h1 : |pinnedCellExpect M C₀ (fun ω =>
      pinnedCellBondSum M C₀ (subcellBondSumRotDeriv R c v M_H M_V).1 (subcellBondSumRotDeriv R c v M_H M_V).2 ω *
        pinnedCellCurrentOfField M C₀ F₁c F₂c ω)| ≤ 2 * M_sc ^ 2 * K * NF * V := by
    have ha := abs_pinnedCellExpect_prod2_le M C₀ _ _ (continuous_pinnedCellBondSum_ext M C₀ _ _)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hB'_pow hL8_F
    have hBL : B_sc * L8 ≤ M_sc ^ 2 := by
      have := mul_le_mul hB_le hL_le hL8_nn hM_nn; linarith only [this, show M_sc * M_sc = M_sc ^ 2 by ring]
    have hrew : B_sc * (2 * U * K) * (L8 * NF) = 2 * (B_sc * L8) * K * NF * U := by ring
    have hc : 2 * (B_sc * L8) * K * NF * U ≤ 2 * M_sc ^ 2 * K * NF * V := by
      have hm := mul_le_mul hBL (show U ≤ V by linarith only [hGv_nn]) hU_nn (sq_nonneg M_sc)
      have := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2 * K * NF)
      linarith only [this]
    linarith only [ha, hrew, hc]
  have h2 : |pinnedCellExpect M C₀ (fun ω =>
      pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c ω)| ≤
      4 * M_sc ^ 2 * K * NF * V := by
    have ha := abs_pinnedCellExpect_prod2_le M C₀ _ _ (continuous_pinnedCellBondSum_ext M C₀ _ _)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hB0_pow hL8_BvF
    have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBvF_norm hL8_nn) (by positivity : 0 ≤ B_sc * K)
    have hBL : B_sc * L8 ≤ M_sc ^ 2 := by
      have := mul_le_mul hB_le hL_le hL8_nn hM_nn; linarith only [this, show M_sc * M_sc = M_sc ^ 2 by ring]
    have hc : B_sc * K * (L8 * (4 * NF * V)) ≤ 4 * M_sc ^ 2 * K * NF * V := by
      have := mul_le_mul_of_nonneg_right hBL (by positivity : 0 ≤ 4 * K * NF * V)
      linarith only [this]
    linarith only [ha, hb, hc]
  have h3 : (L : ℝ)⁻¹ * |pinnedCellExpect M C₀ (fun ω =>
      pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c ω)| ≤
      M_sc ^ 2 * K * NF * V := by
    have ha := abs_pinnedCellExpect_prod2_le M C₀ _ _ (continuous_pinnedCellBondSum_ext M C₀ _ _)
      hK_cont hB0_pow hK_pow
    have hb := mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr (Nat.cast_nonneg L))
    have hrew : (L : ℝ)⁻¹ * (B_sc * K * (B_sc * (NV * NF))) = B_sc ^ 2 * K * NF * G_v := by dsimp only [G_v]; ring
    have hB2 : B_sc ^ 2 ≤ M_sc ^ 2 := pow_le_pow_left₀ hB_nn hB_le 2
    have hc : B_sc ^ 2 * K * NF * G_v ≤ M_sc ^ 2 * K * NF * V := by
      have hm := mul_le_mul hB2 (show G_v ≤ V by linarith only [hU_nn]) hGv_nn (sq_nonneg M_sc)
      have := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ K * NF)
      linarith only [this]
    linarith only [hb, hrew, hc]
  have h4 : (L : ℝ)⁻¹ * |pinnedCellExpect M C₀ (fun ω =>
      (pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω) *
        pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω) -
      pinnedCellExpect M C₀ (fun ω =>
        pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω) *
      pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)| ≤ 2 * M_sc ^ 3 * K * NF * V := by
    have ha := abs_pinnedCellExpect_prod3_le M C₀ _ _ _ (continuous_pinnedCellBondSum_ext M C₀ _ _)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
      hB0_pow hL8_F hL8_v
    have hb1 := abs_pinnedCellExpect_prod2_le M C₀ _ _ (continuous_pinnedCellBondSum_ext M C₀ _ _)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hB0_pow hL8_F
    have hb2 := abs_pinnedCellExpect_prod1_le M C₀ _ (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hL8_v
    have hb := mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
    have hsub : |pinnedCellExpect M C₀ (fun ω =>
          (pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω) *
            pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω) -
        pinnedCellExpect M C₀ (fun ω =>
          pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω) *
        pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)| ≤
        B_sc * K * (L8 * NF) * (L8 * NV) + B_sc * K * (L8 * NF) * (L8 * NV) := by
      calc |pinnedCellExpect M C₀ (fun ω =>
              (pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω) *
                pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω) -
            pinnedCellExpect M C₀ (fun ω =>
              pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω) *
            pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)|
          ≤ |pinnedCellExpect M C₀ (fun ω =>
              (pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω) *
                pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω)| +
            |pinnedCellExpect M C₀ (fun ω =>
              pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω) *
            pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)| := abs_sub _ _
        _ = |pinnedCellExpect M C₀ (fun ω =>
              (pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω) *
                pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω)| +
            |pinnedCellExpect M C₀ (fun ω =>
              pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω)| *
            |pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)| := by rw [abs_mul]
        _ ≤ B_sc * K * (L8 * NF) * (L8 * NV) + B_sc * K * (L8 * NF) * (L8 * NV) := add_le_add ha hb
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (Nat.cast_nonneg L))
    have hrew : (L : ℝ)⁻¹ * (B_sc * K * (L8 * NF) * (L8 * NV) + B_sc * K * (L8 * NF) * (L8 * NV)) =
        2 * (B_sc * L8 ^ 2) * K * NF * G_v := by dsimp only [G_v]; ring
    have hBL2 : B_sc * L8 ^ 2 ≤ M_sc ^ 3 := by
      have h1 := mul_le_mul hB_le (pow_le_pow_left₀ hL8_nn hL_le 2) (sq_nonneg L8) hM_nn
      linarith only [h1, show M_sc * M_sc ^ 2 = M_sc ^ 3 by ring]
    have hc : 2 * (B_sc * L8 ^ 2) * K * NF * G_v ≤ 2 * M_sc ^ 3 * K * NF * V := by
      have hm := mul_le_mul hBL2 (show G_v ≤ V by linarith only [hU_nn]) hGv_nn (pow_nonneg hM_nn 3)
      have := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2 * K * NF)
      linarith only [this]
    linarith only [hmul, hrew, hc]
  rw [hE_split]
  have ht1 := abs_sub
    (pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ (subcellBondSumRotDeriv R c v M_H M_V).1
      (subcellBondSumRotDeriv R c v M_H M_V).2 ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω) +
     pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c ω) +
     (L : ℝ)⁻¹ * pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ M_H M_V ω *
       pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c ω))
    ((L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω =>
        (pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω) *
          pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω) -
      pinnedCellExpect M C₀ (fun ω =>
        pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω) *
      pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)))
  have ht2 := abs_add_le
    (pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ (subcellBondSumRotDeriv R c v M_H M_V).1
      (subcellBondSumRotDeriv R c v M_H M_V).2 ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω) +
     pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c ω))
    ((L : ℝ)⁻¹ * pinnedCellExpect M C₀ (fun ω =>
      pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c ω))
  have ht3 := abs_add_le
    (pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ (subcellBondSumRotDeriv R c v M_H M_V).1
      (subcellBondSumRotDeriv R c v M_H M_V).2 ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω))
    (pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c ω))
  rw [abs_mul ((L : ℝ)⁻¹), abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) L))] at ht1 ht2
  have hcomb : 2 * M_sc ^ 2 * K * NF * V + 4 * M_sc ^ 2 * K * NF * V + M_sc ^ 2 * K * NF * V +
      2 * M_sc ^ 3 * K * NF * V ≤ 7 * M_sc ^ 2 * (1 + M_sc) * K * NF * V := by
    have hnn : 0 ≤ 5 * M_sc ^ 3 * K * NF * V := by positivity
    linarith only [hnn, show 7 * M_sc ^ 2 * (1 + M_sc) * K * NF * V =
      7 * M_sc ^ 2 * K * NF * V + 7 * M_sc ^ 3 * K * NF * V by ring]
  linarith only [ht1, ht2, ht3, h1, h2, h3, h4, hcomb]

/-- Reusable `r = 1` bound for `E_c[X_c(F) * X_c(G)]`. -/
private lemma abs_deriv_subcellCurrentProd2_le (M : PCMGroupRep) {β : ℝ} (hβ : 0 < β)
    {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (v F₁ F₂ G₁ G₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hv : ∀ x, IsInLieAlg M (v x))
    (hmatch : ∀ q ∈ cellBoundary R, subcellShiftSite R c q ∉ ringSites R L →
      v (subcellShiftSite R c q) = 0)
    (ω_ring : {x // x ∈ ringSites R L} → M.G)
    {L8 : ℝ} (hL8_nn : 0 ≤ L8)
    (hL8_F : (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
        |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
      L8 * staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)))
    (hL8_G : (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
        |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q)) ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
      L8 * staggeredCellC1Norm R (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q)))
    (hL8_BvF : (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
        |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => (endpointAvgBracketField v F₁ F₂).1 (subcellShiftSite R c q))
          (fun q => (endpointAvgBracketField v F₁ F₂).2 (subcellShiftSite R c q)) ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
      L8 * staggeredCellC1Norm R
        (fun q => (endpointAvgBracketField v F₁ F₂).1 (subcellShiftSite R c q))
        (fun q => (endpointAvgBracketField v F₁ F₂).2 (subcellShiftSite R c q)))
    (hL8_BvG : (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
        |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => (endpointAvgBracketField v G₁ G₂).1 (subcellShiftSite R c q))
          (fun q => (endpointAvgBracketField v G₁ G₂).2 (subcellShiftSite R c q)) ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
      L8 * staggeredCellC1Norm R
        (fun q => (endpointAvgBracketField v G₁ G₂).1 (subcellShiftSite R c q))
        (fun q => (endpointAvgBracketField v G₁ G₂).2 (subcellShiftSite R c q)))
    (hL8_v : (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
        |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)) ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
      L8 * staggeredCellC1Norm R
        (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))) :
    let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
    let NF : ℝ := staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
    let NG : ℝ := staggeredCellC1Norm R (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q))
    let V : ℝ := subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
      (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
      (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))
    ∃ d : ℝ,
      HasDerivAt (fun t : ℝ => pinnedCellExpect M (restrictSubcell C (ringRotFlow M v hv t ω_ring) c) (fun ω =>
        pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M v hv t ω_ring) c)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) ω *
        pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M v hv t ω_ring) c)
          (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q)) ω)) d 0 ∧
      |d| ≤ 10 * M_sc ^ 2 * (1 + M_sc) * NF * NG * V := by
  set C₀ := restrictSubcell C ω_ring c
  set F₁c := fun q => F₁ (subcellShiftSite R c q)
  set F₂c := fun q => F₂ (subcellShiftSite R c q)
  set G₁c := fun q => G₁ (subcellShiftSite R c q)
  set G₂c := fun q => G₂ (subcellShiftSite R c q)
  set dSv₁c := fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q)
  set dSv₂c := fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)
  set BvF₁c := fun q => (endpointAvgBracketField v F₁ F₂).1 (subcellShiftSite R c q)
  set BvF₂c := fun q => (endpointAvgBracketField v F₁ F₂).2 (subcellShiftSite R c q)
  set BvG₁c := fun q => (endpointAvgBracketField v G₁ G₂).1 (subcellShiftSite R c q)
  set BvG₂c := fun q => (endpointAvgBracketField v G₁ G₂).2 (subcellShiftSite R c q)
  set B_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ)
  set M_sc : ℝ := B_sc + L8
  set NF := staggeredCellC1Norm R F₁c F₂c
  set NG := staggeredCellC1Norm R G₁c G₂c
  set NV := staggeredCellC1Norm R dSv₁c dSv₂c
  set U := subcellSiteSup R L c v
  set G_v := (L : ℝ)⁻¹ * NV
  set V := U + G_v
  have hB_nn : 0 ≤ B_sc := by positivity
  have hM_nn : 0 ≤ M_sc := by linarith only [hB_nn, hL8_nn]
  have hNF_nn : 0 ≤ NF := staggeredCellC1Norm_nonneg R F₁c F₂c
  have hNG_nn : 0 ≤ NG := staggeredCellC1Norm_nonneg R G₁c G₂c
  have hNV_nn : 0 ≤ NV := staggeredCellC1Norm_nonneg R dSv₁c dSv₂c
  have hU_nn : 0 ≤ U := subcellSiteSup_nonneg R L c v
  have hGv_nn : 0 ≤ G_v := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) hNV_nn
  have hV_nn : 0 ≤ V := by linarith only [hU_nn, hGv_nn]
  have hB_le : B_sc ≤ M_sc := by linarith only [hL8_nn]
  have hL_le : L8 ≤ M_sc := by linarith only [hB_nn]
  have hd := hasDerivAt_subcellCurrentProd_ringRot_gen M hR hL C c v F₁ F₂ G₁ G₂ hv hmatch ω_ring
  refine ⟨_, hd, ?_⟩
  have hBvF_norm := staggeredCellC1Norm_endpointAvgBracket_le hR hL c v F₁ F₂
  have hBvG_norm := staggeredCellC1Norm_endpointAvgBracket_le hR hL c v G₁ G₂
  have hKF_norm := contact_bondSum_norm_le (R := R) dSv₁c dSv₂c F₁c F₂c
  have hKG_norm := contact_bondSum_norm_le (R := R) dSv₁c dSv₂c G₁c G₂c
  have hKF_eq : pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c =
      pinnedCellBondSum M C₀
        (fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSv₁c p * F₁c p + F₁c p * dSv₁c p))
        (fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSv₂c p * F₂c p + F₂c p * dSv₂c p)) :=
    funext fun ω => pinnedCellFieldContactBilin_eq_bondSum M C₀ dSv₁c dSv₂c F₁c F₂c ω
  have hKG_eq : pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c G₁c G₂c =
      pinnedCellBondSum M C₀
        (fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSv₁c p * G₁c p + G₁c p * dSv₁c p))
        (fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSv₂c p * G₂c p + G₂c p * dSv₂c p)) :=
    funext fun ω => pinnedCellFieldContactBilin_eq_bondSum M C₀ dSv₁c dSv₂c G₁c G₂c ω
  have hKF_cont : Continuous (fun η => pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c (C₀.extendConfig η)) := by
    rw [hKF_eq]; exact continuous_pinnedCellBondSum_ext M C₀ _ _
  have hKG_cont : Continuous (fun η => pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c G₁c G₂c (C₀.extendConfig η)) := by
    rw [hKG_eq]; exact continuous_pinnedCellBondSum_ext M C₀ _ _
  have hKF_pow : (pinnedCellExpect M C₀ (fun ω =>
      |pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤ B_sc * (NV * NF) := by
    rw [hKF_eq]
    exact pinnedCellExpect_const_bound_pow8 M C₀ _ (continuous_pinnedCellBondSum_ext M C₀ _ _)
      (by positivity) (fun ω => abs_pinnedCellBondSum_le M hβ hR C₀ _ _ (NV * NF) (mul_nonneg hNV_nn hNF_nn) hKF_norm.1 hKF_norm.2 ω)
  have hKG_pow : (pinnedCellExpect M C₀ (fun ω =>
      |pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c G₁c G₂c ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤ B_sc * (NV * NG) := by
    rw [hKG_eq]
    exact pinnedCellExpect_const_bound_pow8 M C₀ _ (continuous_pinnedCellBondSum_ext M C₀ _ _)
      (by positivity) (fun ω => abs_pinnedCellBondSum_le M hβ hR C₀ _ _ (NV * NG) (mul_nonneg hNV_nn hNG_nn) hKG_norm.1 hKG_norm.2 ω)
  -- Helper: bound `|E_c[(X(B_v A) + L⁻¹ K(dS v, A)) * X(B)]| ≤ 5 M_sc² N_A N_B V`
  have hpair : ∀ (A₁c A₂c B₁c B₂c BvA₁c BvA₂c : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
      (NA NB : ℝ) (_hNA : 0 ≤ NA) (_hNB : 0 ≤ NB)
      (_hB : (pinnedCellExpect M C₀ (fun ω => |pinnedCellCurrentOfField M C₀ B₁c B₂c ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤ L8 * NB)
      (_hBvA : (pinnedCellExpect M C₀ (fun ω => |pinnedCellCurrentOfField M C₀ BvA₁c BvA₂c ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
        L8 * (4 * NA * V))
      (_hKA_cont : Continuous (fun η => pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c A₁c A₂c (C₀.extendConfig η)))
      (_hKA_pow : (pinnedCellExpect M C₀ (fun ω =>
        |pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c A₁c A₂c ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤ B_sc * (NV * NA)),
      |pinnedCellExpect M C₀ (fun ω =>
        (pinnedCellCurrentOfField M C₀ BvA₁c BvA₂c ω +
          (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c A₁c A₂c ω) *
        pinnedCellCurrentOfField M C₀ B₁c B₂c ω)| ≤ 5 * M_sc ^ 2 * NA * NB * V := by
    intro A₁c A₂c B₁c B₂c BvA₁c BvA₂c NA NB hNA hNB hB hBvA hKA_cont hKA_pow
    have hfun : (fun ω =>
          (pinnedCellCurrentOfField M C₀ BvA₁c BvA₂c ω +
            (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c A₁c A₂c ω) *
          pinnedCellCurrentOfField M C₀ B₁c B₂c ω) =
        fun ω => pinnedCellCurrentOfField M C₀ BvA₁c BvA₂c ω * pinnedCellCurrentOfField M C₀ B₁c B₂c ω +
          (L : ℝ)⁻¹ * (pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c A₁c A₂c ω *
            pinnedCellCurrentOfField M C₀ B₁c B₂c ω) := funext fun _ => by ring
    rw [hfun,
      pinnedCellExpect_add_eq M C₀ _ _
        ((continuous_pinnedCellCurrentOfField_ext M C₀ _ _).mul (continuous_pinnedCellCurrentOfField_ext M C₀ _ _))
        (continuous_const.mul (hKA_cont.mul (continuous_pinnedCellCurrentOfField_ext M C₀ _ _))),
      pinnedCellExpect_const_mul_eq]
    have ha := abs_pinnedCellExpect_prod2_le M C₀ _ _ (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hBvA hB
    have hb := abs_pinnedCellExpect_prod2_le M C₀ _ _ hKA_cont
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hKA_pow hB
    have hL2 : L8 ^ 2 ≤ M_sc ^ 2 := pow_le_pow_left₀ hL8_nn hL_le 2
    have hBL : B_sc * L8 ≤ M_sc ^ 2 := by
      have := mul_le_mul hB_le hL_le hL8_nn hM_nn; linarith only [this, show M_sc * M_sc = M_sc ^ 2 by ring]
    have ha' : L8 * (4 * NA * V) * (L8 * NB) ≤ 4 * M_sc ^ 2 * NA * NB * V := by
      have := mul_le_mul_of_nonneg_right hL2 (by positivity : 0 ≤ 4 * NA * NB * V)
      linarith only [this, show L8 * (4 * NA * V) * (L8 * NB) = L8 ^ 2 * (4 * NA * NB * V) by ring]
    have hb' : (L : ℝ)⁻¹ * (B_sc * (NV * NA) * (L8 * NB)) ≤ M_sc ^ 2 * NA * NB * V := by
      have hrew : (L : ℝ)⁻¹ * (B_sc * (NV * NA) * (L8 * NB)) = (B_sc * L8) * NA * NB * G_v := by dsimp only [G_v]; ring
      have hm := mul_le_mul hBL (show G_v ≤ V by linarith only [hU_nn]) hGv_nn (sq_nonneg M_sc)
      have := mul_le_mul_of_nonneg_right hm (mul_nonneg hNA hNB)
      linarith only [hrew, this]
    have htri := abs_add_le
      (pinnedCellExpect M C₀ (fun ω => pinnedCellCurrentOfField M C₀ BvA₁c BvA₂c ω * pinnedCellCurrentOfField M C₀ B₁c B₂c ω))
      ((L : ℝ)⁻¹ * pinnedCellExpect M C₀ (fun ω => pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c A₁c A₂c ω *
        pinnedCellCurrentOfField M C₀ B₁c B₂c ω))
    rw [abs_mul ((L : ℝ)⁻¹), abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) L))] at htri
    have hb2 := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (Nat.cast_nonneg L))
    linarith only [htri, ha, ha', hb2, hb']
  have h1 := hpair F₁c F₂c G₁c G₂c BvF₁c BvF₂c NF NG hNF_nn hNG_nn hL8_G
    (le_trans hL8_BvF (mul_le_mul_of_nonneg_left hBvF_norm hL8_nn)) hKF_cont hKF_pow
  have h2_raw := hpair G₁c G₂c F₁c F₂c BvG₁c BvG₂c NG NF hNG_nn hNF_nn hL8_F
    (le_trans hL8_BvG (mul_le_mul_of_nonneg_left hBvG_norm hL8_nn)) hKG_cont hKG_pow
  have h2_eq : (fun ω => pinnedCellCurrentOfField M C₀ F₁c F₂c ω *
        (pinnedCellCurrentOfField M C₀ BvG₁c BvG₂c ω +
          (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c G₁c G₂c ω)) =
      fun ω => (pinnedCellCurrentOfField M C₀ BvG₁c BvG₂c ω +
          (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c G₁c G₂c ω) *
        pinnedCellCurrentOfField M C₀ F₁c F₂c ω := funext fun _ => mul_comm _ _
  have h3 : (L : ℝ)⁻¹ * |pinnedCellExpect M C₀ (fun ω =>
      (pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
        pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω) -
      pinnedCellExpect M C₀ (fun ω =>
        pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
      pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)| ≤ 2 * M_sc ^ 3 * NF * NG * V := by
    have ha := abs_pinnedCellExpect_prod3_le M C₀ _ _ _
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hL8_F hL8_G hL8_v
    have hb1 := abs_pinnedCellExpect_prod2_le M C₀ _ _
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hL8_F hL8_G
    have hb2 := abs_pinnedCellExpect_prod1_le M C₀ _ (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hL8_v
    have hb := mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
    have hsub : |pinnedCellExpect M C₀ (fun ω =>
          (pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
            pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω) -
        pinnedCellExpect M C₀ (fun ω =>
          pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
        pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)| ≤
        L8 * NF * (L8 * NG) * (L8 * NV) + L8 * NF * (L8 * NG) * (L8 * NV) := by
      calc |pinnedCellExpect M C₀ (fun ω =>
              (pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
                pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω) -
            pinnedCellExpect M C₀ (fun ω =>
              pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
            pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)|
          ≤ |pinnedCellExpect M C₀ (fun ω =>
              (pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
                pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω)| +
            |pinnedCellExpect M C₀ (fun ω =>
              pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
            pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)| := abs_sub _ _
        _ = |pinnedCellExpect M C₀ (fun ω =>
              (pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
                pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω)| +
            |pinnedCellExpect M C₀ (fun ω =>
              pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω)| *
            |pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)| := by rw [abs_mul]
        _ ≤ L8 * NF * (L8 * NG) * (L8 * NV) + L8 * NF * (L8 * NG) * (L8 * NV) := add_le_add ha hb
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (Nat.cast_nonneg L))
    have hrew : (L : ℝ)⁻¹ * (L8 * NF * (L8 * NG) * (L8 * NV) + L8 * NF * (L8 * NG) * (L8 * NV)) =
        2 * L8 ^ 3 * NF * NG * G_v := by dsimp only [G_v]; ring
    have hL3 : L8 ^ 3 ≤ M_sc ^ 3 := pow_le_pow_left₀ hL8_nn hL_le 3
    have hc : 2 * L8 ^ 3 * NF * NG * G_v ≤ 2 * M_sc ^ 3 * NF * NG * V := by
      have hm := mul_le_mul hL3 (show G_v ≤ V by linarith only [hU_nn]) hGv_nn (pow_nonneg hM_nn 3)
      have := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2 * NF * NG)
      linarith only [this]
    linarith only [hmul, hrew, hc]
  rw [pinnedCellExpect_add_eq M C₀ _ _
    (((continuous_pinnedCellCurrentOfField_ext M C₀ _ _).add (continuous_const.mul hKF_cont)).mul
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _))
    ((continuous_pinnedCellCurrentOfField_ext M C₀ _ _).mul
      ((continuous_pinnedCellCurrentOfField_ext M C₀ _ _).add (continuous_const.mul hKG_cont))),
    h2_eq]
  have ht1 := abs_sub
    (pinnedCellExpect M C₀ (fun ω => (pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c ω +
        (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c ω) *
        pinnedCellCurrentOfField M C₀ G₁c G₂c ω) +
     pinnedCellExpect M C₀ (fun ω => (pinnedCellCurrentOfField M C₀ BvG₁c BvG₂c ω +
        (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c G₁c G₂c ω) *
        pinnedCellCurrentOfField M C₀ F₁c F₂c ω))
    ((L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω =>
        (pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
          pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω) -
      pinnedCellExpect M C₀ (fun ω =>
        pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
      pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)))
  have ht2 := abs_add_le
    (pinnedCellExpect M C₀ (fun ω => (pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c ω +
        (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c ω) *
        pinnedCellCurrentOfField M C₀ G₁c G₂c ω))
    (pinnedCellExpect M C₀ (fun ω => (pinnedCellCurrentOfField M C₀ BvG₁c BvG₂c ω +
        (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c G₁c G₂c ω) *
        pinnedCellCurrentOfField M C₀ F₁c F₂c ω))
  rw [abs_mul ((L : ℝ)⁻¹), abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) L))] at ht1
  have hcomb : 5 * M_sc ^ 2 * NF * NG * V + 5 * M_sc ^ 2 * NG * NF * V + 2 * M_sc ^ 3 * NF * NG * V ≤
      10 * M_sc ^ 2 * (1 + M_sc) * NF * NG * V := by
    have hnn : 0 ≤ 8 * M_sc ^ 3 * NF * NG * V := by positivity
    linarith only [hnn, show 10 * M_sc ^ 2 * (1 + M_sc) * NF * NG * V =
      10 * M_sc ^ 2 * NF * NG * V + 10 * M_sc ^ 3 * NF * NG * V by ring,
      show 5 * M_sc ^ 2 * NG * NF * V = 5 * M_sc ^ 2 * NF * NG * V by ring]
  linarith only [ht1, ht2, h1, h2_raw, h3, hcomb]

/-- Reusable `r = 1` bound for `E_c[(X_c(F) * X_c(G)) * X_c(H)]`. -/
private lemma abs_deriv_subcellCurrentProd3_le (M : PCMGroupRep) {β : ℝ} (hβ : 0 < β)
    {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (v F₁ F₂ G₁ G₂ H₁ H₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hv : ∀ x, IsInLieAlg M (v x))
    (hmatch : ∀ q ∈ cellBoundary R, subcellShiftSite R c q ∉ ringSites R L →
      v (subcellShiftSite R c q) = 0)
    (ω_ring : {x // x ∈ ringSites R L} → M.G)
    {L8 : ℝ} (hL8_nn : 0 ≤ L8)
    (hL8_F : (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
        |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
      L8 * staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)))
    (hL8_G : (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
        |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q)) ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
      L8 * staggeredCellC1Norm R (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q)))
    (hL8_H : (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
        |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => H₁ (subcellShiftSite R c q)) (fun q => H₂ (subcellShiftSite R c q)) ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
      L8 * staggeredCellC1Norm R (fun q => H₁ (subcellShiftSite R c q)) (fun q => H₂ (subcellShiftSite R c q)))
    (hL8_BvF : (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
        |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => (endpointAvgBracketField v F₁ F₂).1 (subcellShiftSite R c q))
          (fun q => (endpointAvgBracketField v F₁ F₂).2 (subcellShiftSite R c q)) ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
      L8 * staggeredCellC1Norm R
        (fun q => (endpointAvgBracketField v F₁ F₂).1 (subcellShiftSite R c q))
        (fun q => (endpointAvgBracketField v F₁ F₂).2 (subcellShiftSite R c q)))
    (hL8_BvG : (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
        |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => (endpointAvgBracketField v G₁ G₂).1 (subcellShiftSite R c q))
          (fun q => (endpointAvgBracketField v G₁ G₂).2 (subcellShiftSite R c q)) ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
      L8 * staggeredCellC1Norm R
        (fun q => (endpointAvgBracketField v G₁ G₂).1 (subcellShiftSite R c q))
        (fun q => (endpointAvgBracketField v G₁ G₂).2 (subcellShiftSite R c q)))
    (hL8_BvH : (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
        |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => (endpointAvgBracketField v H₁ H₂).1 (subcellShiftSite R c q))
          (fun q => (endpointAvgBracketField v H₁ H₂).2 (subcellShiftSite R c q)) ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
      L8 * staggeredCellC1Norm R
        (fun q => (endpointAvgBracketField v H₁ H₂).1 (subcellShiftSite R c q))
        (fun q => (endpointAvgBracketField v H₁ H₂).2 (subcellShiftSite R c q)))
    (hL8_v : (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
        |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)) ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
      L8 * staggeredCellC1Norm R
        (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))) :
    let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
    let NF : ℝ := staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
    let NG : ℝ := staggeredCellC1Norm R (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q))
    let NH : ℝ := staggeredCellC1Norm R (fun q => H₁ (subcellShiftSite R c q)) (fun q => H₂ (subcellShiftSite R c q))
    let V : ℝ := subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
      (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
      (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))
    ∃ d : ℝ,
      HasDerivAt (fun t : ℝ => pinnedCellExpect M (restrictSubcell C (ringRotFlow M v hv t ω_ring) c) (fun ω =>
        (pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M v hv t ω_ring) c)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) ω *
         pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M v hv t ω_ring) c)
          (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q)) ω) *
        pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M v hv t ω_ring) c)
          (fun q => H₁ (subcellShiftSite R c q)) (fun q => H₂ (subcellShiftSite R c q)) ω)) d 0 ∧
      |d| ≤ 15 * M_sc ^ 3 * (1 + M_sc) * NF * NG * NH * V := by
  set C₀ := restrictSubcell C ω_ring c
  set F₁c := fun q => F₁ (subcellShiftSite R c q)
  set F₂c := fun q => F₂ (subcellShiftSite R c q)
  set G₁c := fun q => G₁ (subcellShiftSite R c q)
  set G₂c := fun q => G₂ (subcellShiftSite R c q)
  set H₁c := fun q => H₁ (subcellShiftSite R c q)
  set H₂c := fun q => H₂ (subcellShiftSite R c q)
  set dSv₁c := fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q)
  set dSv₂c := fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)
  set BvF₁c := fun q => (endpointAvgBracketField v F₁ F₂).1 (subcellShiftSite R c q)
  set BvF₂c := fun q => (endpointAvgBracketField v F₁ F₂).2 (subcellShiftSite R c q)
  set BvG₁c := fun q => (endpointAvgBracketField v G₁ G₂).1 (subcellShiftSite R c q)
  set BvG₂c := fun q => (endpointAvgBracketField v G₁ G₂).2 (subcellShiftSite R c q)
  set BvH₁c := fun q => (endpointAvgBracketField v H₁ H₂).1 (subcellShiftSite R c q)
  set BvH₂c := fun q => (endpointAvgBracketField v H₁ H₂).2 (subcellShiftSite R c q)
  set B_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ)
  set M_sc : ℝ := B_sc + L8
  set NF := staggeredCellC1Norm R F₁c F₂c
  set NG := staggeredCellC1Norm R G₁c G₂c
  set NH := staggeredCellC1Norm R H₁c H₂c
  set NV := staggeredCellC1Norm R dSv₁c dSv₂c
  set U := subcellSiteSup R L c v
  set G_v := (L : ℝ)⁻¹ * NV
  set V := U + G_v
  have hB_nn : 0 ≤ B_sc := by positivity
  have hM_nn : 0 ≤ M_sc := by linarith only [hB_nn, hL8_nn]
  have hNF_nn : 0 ≤ NF := staggeredCellC1Norm_nonneg R F₁c F₂c
  have hNG_nn : 0 ≤ NG := staggeredCellC1Norm_nonneg R G₁c G₂c
  have hNH_nn : 0 ≤ NH := staggeredCellC1Norm_nonneg R H₁c H₂c
  have hNV_nn : 0 ≤ NV := staggeredCellC1Norm_nonneg R dSv₁c dSv₂c
  have hU_nn : 0 ≤ U := subcellSiteSup_nonneg R L c v
  have hGv_nn : 0 ≤ G_v := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) hNV_nn
  have hV_nn : 0 ≤ V := by linarith only [hU_nn, hGv_nn]
  have hB_le : B_sc ≤ M_sc := by linarith only [hL8_nn]
  have hL_le : L8 ≤ M_sc := by linarith only [hB_nn]
  have hd := hasDerivAt_subcellCurrentProd3_ringRot_gen M hR hL C c v F₁ F₂ G₁ G₂ H₁ H₂ hv hmatch ω_ring
  refine ⟨_, hd, ?_⟩
  have hBvF_norm := staggeredCellC1Norm_endpointAvgBracket_le hR hL c v F₁ F₂
  have hBvG_norm := staggeredCellC1Norm_endpointAvgBracket_le hR hL c v G₁ G₂
  have hBvH_norm := staggeredCellC1Norm_endpointAvgBracket_le hR hL c v H₁ H₂
  have hKF_norm := contact_bondSum_norm_le (R := R) dSv₁c dSv₂c F₁c F₂c
  have hKG_norm := contact_bondSum_norm_le (R := R) dSv₁c dSv₂c G₁c G₂c
  have hKH_norm := contact_bondSum_norm_le (R := R) dSv₁c dSv₂c H₁c H₂c
  have hK_cont_pow : ∀ (A₁c A₂c : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      Continuous (fun η => pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c A₁c A₂c (C₀.extendConfig η)) ∧
      (pinnedCellExpect M C₀ (fun ω =>
        |pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c A₁c A₂c ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
        B_sc * (NV * staggeredCellC1Norm R A₁c A₂c) := fun A₁c A₂c => by
    have hEq : pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c A₁c A₂c =
        pinnedCellBondSum M C₀
          (fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSv₁c p * A₁c p + A₁c p * dSv₁c p))
          (fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSv₂c p * A₂c p + A₂c p * dSv₂c p)) :=
      funext fun ω => pinnedCellFieldContactBilin_eq_bondSum M C₀ dSv₁c dSv₂c A₁c A₂c ω
    have hN := contact_bondSum_norm_le (R := R) dSv₁c dSv₂c A₁c A₂c
    have hNA_nn := staggeredCellC1Norm_nonneg R A₁c A₂c
    rw [hEq]
    exact ⟨continuous_pinnedCellBondSum_ext M C₀ _ _,
      pinnedCellExpect_const_bound_pow8 M C₀ _ (continuous_pinnedCellBondSum_ext M C₀ _ _)
        (by positivity) (fun ω => abs_pinnedCellBondSum_le M hβ hR C₀ _ _ (NV * staggeredCellC1Norm R A₁c A₂c)
          (mul_nonneg hNV_nn hNA_nn) hN.1 hN.2 ω)⟩
  -- Helper: bound `|E_c[(X(B_v A) + L⁻¹ K(dS v, A)) * X(B) * X(D)]| ≤ 5 M_sc³ N_A N_B N_D V`
  have htriple : ∀ (A₁c A₂c B₁c B₂c D₁c D₂c BvA₁c BvA₂c : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
      (NA NB ND : ℝ) (_hNA : 0 ≤ NA) (_hNB : 0 ≤ NB) (_hND : 0 ≤ ND)
      (_hB : (pinnedCellExpect M C₀ (fun ω => |pinnedCellCurrentOfField M C₀ B₁c B₂c ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤ L8 * NB)
      (_hD : (pinnedCellExpect M C₀ (fun ω => |pinnedCellCurrentOfField M C₀ D₁c D₂c ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤ L8 * ND)
      (_hBvA : (pinnedCellExpect M C₀ (fun ω => |pinnedCellCurrentOfField M C₀ BvA₁c BvA₂c ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
        L8 * (4 * NA * V))
      (_hKA_cont : Continuous (fun η => pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c A₁c A₂c (C₀.extendConfig η)))
      (_hKA_pow : (pinnedCellExpect M C₀ (fun ω =>
        |pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c A₁c A₂c ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤ B_sc * (NV * NA)),
      |pinnedCellExpect M C₀ (fun ω =>
        ((pinnedCellCurrentOfField M C₀ BvA₁c BvA₂c ω +
          (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c A₁c A₂c ω) *
         pinnedCellCurrentOfField M C₀ B₁c B₂c ω) *
        pinnedCellCurrentOfField M C₀ D₁c D₂c ω)| ≤ 5 * M_sc ^ 3 * NA * NB * ND * V := by
    intro A₁c A₂c B₁c B₂c D₁c D₂c BvA₁c BvA₂c NA NB ND hNA hNB hND hB hD hBvA hKA_cont hKA_pow
    have hfun : (fun ω =>
          ((pinnedCellCurrentOfField M C₀ BvA₁c BvA₂c ω +
            (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c A₁c A₂c ω) *
           pinnedCellCurrentOfField M C₀ B₁c B₂c ω) *
          pinnedCellCurrentOfField M C₀ D₁c D₂c ω) =
        fun ω => (pinnedCellCurrentOfField M C₀ BvA₁c BvA₂c ω * pinnedCellCurrentOfField M C₀ B₁c B₂c ω) *
            pinnedCellCurrentOfField M C₀ D₁c D₂c ω +
          (L : ℝ)⁻¹ * ((pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c A₁c A₂c ω *
            pinnedCellCurrentOfField M C₀ B₁c B₂c ω) * pinnedCellCurrentOfField M C₀ D₁c D₂c ω) := funext fun _ => by ring
    rw [hfun,
      pinnedCellExpect_add_eq M C₀ _ _
        (((continuous_pinnedCellCurrentOfField_ext M C₀ _ _).mul (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)).mul
          (continuous_pinnedCellCurrentOfField_ext M C₀ _ _))
        (continuous_const.mul ((hKA_cont.mul (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)).mul
          (continuous_pinnedCellCurrentOfField_ext M C₀ _ _))),
      pinnedCellExpect_const_mul_eq]
    have ha := abs_pinnedCellExpect_prod3_le M C₀ _ _ _
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hBvA hB hD
    have hb := abs_pinnedCellExpect_prod3_le M C₀ _ _ _
      hKA_cont (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hKA_pow hB hD
    have hL3 : L8 ^ 3 ≤ M_sc ^ 3 := pow_le_pow_left₀ hL8_nn hL_le 3
    have hBL2 : B_sc * L8 ^ 2 ≤ M_sc ^ 3 := by
      have := mul_le_mul hB_le (pow_le_pow_left₀ hL8_nn hL_le 2) (sq_nonneg L8) hM_nn
      linarith only [this, show M_sc * M_sc ^ 2 = M_sc ^ 3 by ring]
    have ha' : L8 * (4 * NA * V) * (L8 * NB) * (L8 * ND) ≤ 4 * M_sc ^ 3 * NA * NB * ND * V := by
      have := mul_le_mul_of_nonneg_right hL3 (by positivity : 0 ≤ 4 * NA * NB * ND * V)
      linarith only [this, show L8 * (4 * NA * V) * (L8 * NB) * (L8 * ND) = L8 ^ 3 * (4 * NA * NB * ND * V) by ring]
    have hb' : (L : ℝ)⁻¹ * (B_sc * (NV * NA) * (L8 * NB) * (L8 * ND)) ≤ M_sc ^ 3 * NA * NB * ND * V := by
      have hrew : (L : ℝ)⁻¹ * (B_sc * (NV * NA) * (L8 * NB) * (L8 * ND)) =
          (B_sc * L8 ^ 2) * NA * NB * ND * G_v := by dsimp only [G_v]; ring
      have hm := mul_le_mul hBL2 (show G_v ≤ V by linarith only [hU_nn]) hGv_nn (pow_nonneg hM_nn 3)
      have := mul_le_mul_of_nonneg_right hm (mul_nonneg (mul_nonneg hNA hNB) hND)
      linarith only [hrew, this]
    have htri := abs_add_le
      (pinnedCellExpect M C₀ (fun ω => (pinnedCellCurrentOfField M C₀ BvA₁c BvA₂c ω * pinnedCellCurrentOfField M C₀ B₁c B₂c ω) *
        pinnedCellCurrentOfField M C₀ D₁c D₂c ω))
      ((L : ℝ)⁻¹ * pinnedCellExpect M C₀ (fun ω => (pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c A₁c A₂c ω *
        pinnedCellCurrentOfField M C₀ B₁c B₂c ω) * pinnedCellCurrentOfField M C₀ D₁c D₂c ω))
    rw [abs_mul ((L : ℝ)⁻¹), abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) L))] at htri
    have hb2 := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (Nat.cast_nonneg L))
    linarith only [htri, ha, ha', hb2, hb']
  have h1 := htriple F₁c F₂c G₁c G₂c H₁c H₂c BvF₁c BvF₂c NF NG NH hNF_nn hNG_nn hNH_nn hL8_G hL8_H
    (le_trans hL8_BvF (mul_le_mul_of_nonneg_left hBvF_norm hL8_nn)) (hK_cont_pow F₁c F₂c).1 (hK_cont_pow F₁c F₂c).2
  have h2 := htriple G₁c G₂c F₁c F₂c H₁c H₂c BvG₁c BvG₂c NG NF NH hNG_nn hNF_nn hNH_nn hL8_F hL8_H
    (le_trans hL8_BvG (mul_le_mul_of_nonneg_left hBvG_norm hL8_nn)) (hK_cont_pow G₁c G₂c).1 (hK_cont_pow G₁c G₂c).2
  have h3 := htriple H₁c H₂c F₁c F₂c G₁c G₂c BvH₁c BvH₂c NH NF NG hNH_nn hNF_nn hNG_nn hL8_F hL8_G
    (le_trans hL8_BvH (mul_le_mul_of_nonneg_left hBvH_norm hL8_nn)) (hK_cont_pow H₁c H₂c).1 (hK_cont_pow H₁c H₂c).2
  have h4 : (L : ℝ)⁻¹ * |pinnedCellExpect M C₀ (fun ω =>
      ((pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
        pinnedCellCurrentOfField M C₀ H₁c H₂c ω) * pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω) -
      pinnedCellExpect M C₀ (fun ω =>
        (pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
          pinnedCellCurrentOfField M C₀ H₁c H₂c ω) *
      pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)| ≤ 2 * M_sc ^ 4 * NF * NG * NH * V := by
    have ha := abs_pinnedCellExpect_prod4_le M C₀ _ _ _ _
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hL8_F hL8_G hL8_H hL8_v
    have hb1 := abs_pinnedCellExpect_prod3_le M C₀ _ _ _
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hL8_F hL8_G hL8_H
    have hb2 := abs_pinnedCellExpect_prod1_le M C₀ _ (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hL8_v
    have hb := mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
    have hsub : |pinnedCellExpect M C₀ (fun ω =>
          ((pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
            pinnedCellCurrentOfField M C₀ H₁c H₂c ω) * pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω) -
        pinnedCellExpect M C₀ (fun ω =>
          (pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
            pinnedCellCurrentOfField M C₀ H₁c H₂c ω) *
        pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)| ≤
        L8 * NF * (L8 * NG) * (L8 * NH) * (L8 * NV) + L8 * NF * (L8 * NG) * (L8 * NH) * (L8 * NV) := by
      calc |pinnedCellExpect M C₀ (fun ω =>
              ((pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
                pinnedCellCurrentOfField M C₀ H₁c H₂c ω) * pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω) -
            pinnedCellExpect M C₀ (fun ω =>
              (pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
                pinnedCellCurrentOfField M C₀ H₁c H₂c ω) *
            pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)|
          ≤ |pinnedCellExpect M C₀ (fun ω =>
              ((pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
                pinnedCellCurrentOfField M C₀ H₁c H₂c ω) * pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω)| +
            |pinnedCellExpect M C₀ (fun ω =>
              (pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
                pinnedCellCurrentOfField M C₀ H₁c H₂c ω) *
            pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)| := abs_sub _ _
        _ = |pinnedCellExpect M C₀ (fun ω =>
              ((pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
                pinnedCellCurrentOfField M C₀ H₁c H₂c ω) * pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω)| +
            |pinnedCellExpect M C₀ (fun ω =>
              (pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
                pinnedCellCurrentOfField M C₀ H₁c H₂c ω)| *
            |pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)| := by rw [abs_mul]
        _ ≤ L8 * NF * (L8 * NG) * (L8 * NH) * (L8 * NV) + L8 * NF * (L8 * NG) * (L8 * NH) * (L8 * NV) := add_le_add ha hb
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (Nat.cast_nonneg L))
    have hrew : (L : ℝ)⁻¹ * (L8 * NF * (L8 * NG) * (L8 * NH) * (L8 * NV) +
        L8 * NF * (L8 * NG) * (L8 * NH) * (L8 * NV)) = 2 * L8 ^ 4 * NF * NG * NH * G_v := by dsimp only [G_v]; ring
    have hL4 : L8 ^ 4 ≤ M_sc ^ 4 := pow_le_pow_left₀ hL8_nn hL_le 4
    have hc : 2 * L8 ^ 4 * NF * NG * NH * G_v ≤ 2 * M_sc ^ 4 * NF * NG * NH * V := by
      have hm := mul_le_mul hL4 (show G_v ≤ V by linarith only [hU_nn]) hGv_nn (pow_nonneg hM_nn 4)
      have := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2 * NF * NG * NH)
      linarith only [this]
    linarith only [hmul, hrew, hc]
  have hfun_split : (fun ω =>
        ((pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c ω + (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c ω) *
            pinnedCellCurrentOfField M C₀ G₁c G₂c ω +
          pinnedCellCurrentOfField M C₀ F₁c F₂c ω *
            (pinnedCellCurrentOfField M C₀ BvG₁c BvG₂c ω + (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c G₁c G₂c ω)) *
          pinnedCellCurrentOfField M C₀ H₁c H₂c ω +
        (pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
          (pinnedCellCurrentOfField M C₀ BvH₁c BvH₂c ω + (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c H₁c H₂c ω)) =
      fun ω =>
        (((pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c ω + (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c ω) *
            pinnedCellCurrentOfField M C₀ G₁c G₂c ω) * pinnedCellCurrentOfField M C₀ H₁c H₂c ω +
         ((pinnedCellCurrentOfField M C₀ BvG₁c BvG₂c ω + (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c G₁c G₂c ω) *
            pinnedCellCurrentOfField M C₀ F₁c F₂c ω) * pinnedCellCurrentOfField M C₀ H₁c H₂c ω) +
        ((pinnedCellCurrentOfField M C₀ BvH₁c BvH₂c ω + (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c H₁c H₂c ω) *
            pinnedCellCurrentOfField M C₀ F₁c F₂c ω) * pinnedCellCurrentOfField M C₀ G₁c G₂c ω := funext fun _ => by ring
  have hc1 : Continuous (fun η => ((pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c (C₀.extendConfig η) +
      (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c (C₀.extendConfig η)) *
      pinnedCellCurrentOfField M C₀ G₁c G₂c (C₀.extendConfig η)) * pinnedCellCurrentOfField M C₀ H₁c H₂c (C₀.extendConfig η)) :=
    (((continuous_pinnedCellCurrentOfField_ext M C₀ _ _).add (continuous_const.mul (hK_cont_pow F₁c F₂c).1)).mul
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)).mul (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
  have hc2 : Continuous (fun η => ((pinnedCellCurrentOfField M C₀ BvG₁c BvG₂c (C₀.extendConfig η) +
      (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c G₁c G₂c (C₀.extendConfig η)) *
      pinnedCellCurrentOfField M C₀ F₁c F₂c (C₀.extendConfig η)) * pinnedCellCurrentOfField M C₀ H₁c H₂c (C₀.extendConfig η)) :=
    (((continuous_pinnedCellCurrentOfField_ext M C₀ _ _).add (continuous_const.mul (hK_cont_pow G₁c G₂c).1)).mul
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)).mul (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
  have hc3 : Continuous (fun η => ((pinnedCellCurrentOfField M C₀ BvH₁c BvH₂c (C₀.extendConfig η) +
      (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c H₁c H₂c (C₀.extendConfig η)) *
      pinnedCellCurrentOfField M C₀ F₁c F₂c (C₀.extendConfig η)) * pinnedCellCurrentOfField M C₀ G₁c G₂c (C₀.extendConfig η)) :=
    (((continuous_pinnedCellCurrentOfField_ext M C₀ _ _).add (continuous_const.mul (hK_cont_pow H₁c H₂c).1)).mul
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)).mul (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
  rw [hfun_split, pinnedCellExpect_add_eq M C₀ _ _ (hc1.add hc2) hc3, pinnedCellExpect_add_eq M C₀ _ _ hc1 hc2]
  have ht1 := abs_sub
    (pinnedCellExpect M C₀ (fun ω => ((pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c ω +
        (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c ω) *
        pinnedCellCurrentOfField M C₀ G₁c G₂c ω) * pinnedCellCurrentOfField M C₀ H₁c H₂c ω) +
     pinnedCellExpect M C₀ (fun ω => ((pinnedCellCurrentOfField M C₀ BvG₁c BvG₂c ω +
        (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c G₁c G₂c ω) *
        pinnedCellCurrentOfField M C₀ F₁c F₂c ω) * pinnedCellCurrentOfField M C₀ H₁c H₂c ω) +
     pinnedCellExpect M C₀ (fun ω => ((pinnedCellCurrentOfField M C₀ BvH₁c BvH₂c ω +
        (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c H₁c H₂c ω) *
        pinnedCellCurrentOfField M C₀ F₁c F₂c ω) * pinnedCellCurrentOfField M C₀ G₁c G₂c ω))
    ((L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω =>
        ((pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
          pinnedCellCurrentOfField M C₀ H₁c H₂c ω) * pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c ω) -
      pinnedCellExpect M C₀ (fun ω =>
        (pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
          pinnedCellCurrentOfField M C₀ H₁c H₂c ω) *
      pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSv₁c dSv₂c)))
  have ht2 := abs_add_le
    (pinnedCellExpect M C₀ (fun ω => ((pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c ω +
        (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c ω) *
        pinnedCellCurrentOfField M C₀ G₁c G₂c ω) * pinnedCellCurrentOfField M C₀ H₁c H₂c ω) +
     pinnedCellExpect M C₀ (fun ω => ((pinnedCellCurrentOfField M C₀ BvG₁c BvG₂c ω +
        (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c G₁c G₂c ω) *
        pinnedCellCurrentOfField M C₀ F₁c F₂c ω) * pinnedCellCurrentOfField M C₀ H₁c H₂c ω))
    (pinnedCellExpect M C₀ (fun ω => ((pinnedCellCurrentOfField M C₀ BvH₁c BvH₂c ω +
        (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c H₁c H₂c ω) *
        pinnedCellCurrentOfField M C₀ F₁c F₂c ω) * pinnedCellCurrentOfField M C₀ G₁c G₂c ω))
  have ht3 := abs_add_le
    (pinnedCellExpect M C₀ (fun ω => ((pinnedCellCurrentOfField M C₀ BvF₁c BvF₂c ω +
        (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c F₁c F₂c ω) *
        pinnedCellCurrentOfField M C₀ G₁c G₂c ω) * pinnedCellCurrentOfField M C₀ H₁c H₂c ω))
    (pinnedCellExpect M C₀ (fun ω => ((pinnedCellCurrentOfField M C₀ BvG₁c BvG₂c ω +
        (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSv₁c dSv₂c G₁c G₂c ω) *
        pinnedCellCurrentOfField M C₀ F₁c F₂c ω) * pinnedCellCurrentOfField M C₀ H₁c H₂c ω))
  rw [abs_mul ((L : ℝ)⁻¹), abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) L))] at ht1
  have hcomb : 5 * M_sc ^ 3 * NF * NG * NH * V + 5 * M_sc ^ 3 * NG * NF * NH * V +
      5 * M_sc ^ 3 * NH * NF * NG * V + 2 * M_sc ^ 4 * NF * NG * NH * V ≤
      15 * M_sc ^ 3 * (1 + M_sc) * NF * NG * NH * V := by
    have hnn : 0 ≤ 13 * M_sc ^ 4 * NF * NG * NH * V := by positivity
    linarith only [hnn, show 15 * M_sc ^ 3 * (1 + M_sc) * NF * NG * NH * V =
      15 * M_sc ^ 3 * NF * NG * NH * V + 15 * M_sc ^ 4 * NF * NG * NH * V by ring,
      show 5 * M_sc ^ 3 * NG * NF * NH * V = 5 * M_sc ^ 3 * NF * NG * NH * V by ring,
      show 5 * M_sc ^ 3 * NH * NF * NG * V = 5 * M_sc ^ 3 * NF * NG * NH * V by ring]
  linarith only [ht1, ht2, ht3, h1, h2, h3, h4, hcomb]

/-! ### 4. Pure-Real Algebraic Combination & Main `r = 2` Subcell Hessian Derivative Bound -/

/-- Pure-real triangle-inequality combination for the 4 parts of `∂_v ∂_u H_c(F, G)`
(zero Matrix/PinnedCellData unfolding → instant compilation). -/
private lemma r2_combine_abs
    (M_sc NF NG NU Uu Gu V Linv : ℝ)
    (hM_nn : 0 ≤ M_sc) (hNF_nn : 0 ≤ NF) (hNG_nn : 0 ≤ NG) (hNU_nn : 0 ≤ NU)
    (hUu_nn : 0 ≤ Uu) (hGu_nn : 0 ≤ Gu) (hV_nn : 0 ≤ V) (hLinv_nn : 0 ≤ Linv)
    (hGu_eq : Gu = Linv * NU)
    (dK' dK dKUF dKUG dKXU dKUFG dKUGF dXF dXG dXU dXBuF dXBuG dXBuFG dXFBG dXFG dXFU dXGU dXFGU : ℝ)
    (eK eKUF eKUG eXF eXG eXU eXBuF eXBuG eXFG eXFU eXGU : ℝ)
    (hbK' : |dK'| ≤ 2 * M_sc * (1 + M_sc) * (2 * Uu * (NF * NG)) * V)
    (hbK : |dK| ≤ 2 * M_sc * (1 + M_sc) * (NF * NG) * V)
    (hbKUF : |dKUF| ≤ 2 * M_sc * (1 + M_sc) * (NU * NF) * V)
    (hbKUG : |dKUG| ≤ 2 * M_sc * (1 + M_sc) * (NU * NG) * V)
    (hbKXU : |dKXU| ≤ 7 * M_sc ^ 2 * (1 + M_sc) * (NF * NG) * NU * V)
    (hbKUFG : |dKUFG| ≤ 7 * M_sc ^ 2 * (1 + M_sc) * (NU * NF) * NG * V)
    (hbKUGF : |dKUGF| ≤ 7 * M_sc ^ 2 * (1 + M_sc) * (NU * NG) * NF * V)
    (hbXF : |dXF| ≤ 5 * M_sc * (1 + M_sc) * NF * V)
    (hbXG : |dXG| ≤ 5 * M_sc * (1 + M_sc) * NG * V)
    (hbXU : |dXU| ≤ 5 * M_sc * (1 + M_sc) * NU * V)
    (hbXBuF : |dXBuF| ≤ 5 * M_sc * (1 + M_sc) * (4 * NF * (Uu + Gu)) * V)
    (hbXBuG : |dXBuG| ≤ 5 * M_sc * (1 + M_sc) * (4 * NG * (Uu + Gu)) * V)
    (hbXBuFG : |dXBuFG| ≤ 10 * M_sc ^ 2 * (1 + M_sc) * (4 * NF * (Uu + Gu)) * NG * V)
    (hbXFBG : |dXFBG| ≤ 10 * M_sc ^ 2 * (1 + M_sc) * NF * (4 * NG * (Uu + Gu)) * V)
    (hbXFG : |dXFG| ≤ 10 * M_sc ^ 2 * (1 + M_sc) * NF * NG * V)
    (hbXFU : |dXFU| ≤ 10 * M_sc ^ 2 * (1 + M_sc) * NF * NU * V)
    (hbXGU : |dXGU| ≤ 10 * M_sc ^ 2 * (1 + M_sc) * NG * NU * V)
    (hbXFGU : |dXFGU| ≤ 15 * M_sc ^ 3 * (1 + M_sc) * NF * NG * NU * V)
    (hEK : |eK| ≤ M_sc * NF * NG)
    (hEKUF : |eKUF| ≤ M_sc * NU * NF)
    (hEKUG : |eKUG| ≤ M_sc * NU * NG)
    (hEXF : |eXF| ≤ M_sc * NF)
    (hEXG : |eXG| ≤ M_sc * NG)
    (hEXU : |eXU| ≤ M_sc * NU)
    (hEXBuF : |eXBuF| ≤ 4 * M_sc * NF * (Uu + Gu))
    (hEXBuG : |eXBuG| ≤ 4 * M_sc * NG * (Uu + Gu))
    (hEXFG : |eXFG| ≤ M_sc ^ 2 * NF * NG)
    (hEXFU : |eXFU| ≤ M_sc ^ 2 * NF * NU)
    (hEXGU : |eXGU| ≤ M_sc ^ 2 * NG * NU) :
    |(dK' - Linv * (dKXU - (dK * eXU + eK * dXU))) -
      (dXBuFG + Linv * dKUFG + dXFBG + Linv * dKUGF -
        Linv * (dXFGU - (dXFG * eXU + eXFG * dXU))) +
      (((dXBuF + Linv * dKUF - Linv * (dXFU - (dXF * eXU + eXF * dXU))) * eXG +
        (eXBuF + Linv * eKUF - Linv * (eXFU - eXF * eXU)) * dXG) +
       (dXF * (eXBuG + Linv * eKUG - Linv * (eXGU - eXG * eXU)) +
        eXF * (dXBuG + Linv * dKUG - Linv * (dXGU - (dXG * eXU + eXG * dXU)))))| ≤
      640 * M_sc * (1 + M_sc ^ 3) * NF * NG * (Uu + Gu) * V := by
  set U := Uu + Gu
  set S := M_sc * (1 + M_sc ^ 3) * NF * NG * U * V
  have hU_nn : 0 ≤ U := by linarith only [hUu_nn, hGu_nn]
  have hS_nn : 0 ≤ S := by positivity
  have hpow := pow_le_one_add_cube hM_nn
  have hP1 : M_sc * (1 + M_sc) ≤ 2 * (M_sc * (1 + M_sc ^ 3)) := by
    have h1 := mul_le_mul_of_nonneg_left (show 1 + M_sc ≤ 2 * (1 + M_sc ^ 3) by linarith only [hpow.1, pow_nonneg hM_nn 3]) hM_nn
    linarith only [h1]
  have hP2 : M_sc ^ 2 * (1 + M_sc) ≤ 2 * (M_sc * (1 + M_sc ^ 3)) := by
    have h1 := mul_le_mul_of_nonneg_left (show M_sc + M_sc ^ 2 ≤ 2 * (1 + M_sc ^ 3) by linarith only [hpow.1, hpow.2.1]) hM_nn
    linarith only [h1, show M_sc * (M_sc + M_sc ^ 2) = M_sc ^ 2 * (1 + M_sc) by ring]
  have hP3 : M_sc ^ 3 * (1 + M_sc) ≤ 2 * (M_sc * (1 + M_sc ^ 3)) := by
    have h1 := mul_le_mul_of_nonneg_left (show M_sc ^ 2 + M_sc ^ 3 ≤ 2 * (1 + M_sc ^ 3) by linarith only [hpow.2.1, hpow.2.2]) hM_nn
    linarith only [h1, show M_sc * (M_sc ^ 2 + M_sc ^ 3) = M_sc ^ 3 * (1 + M_sc) by ring]
  have hUu_le : Uu ≤ U := by linarith only [hGu_nn]
  have hGu_le : Gu ≤ U := by linarith only [hUu_nn]
  have hsc1 : ∀ c : ℝ, 0 ≤ c → c * (M_sc * (1 + M_sc)) * NF * NG * Uu * V ≤ (2 * c) * S := fun c hc => by
    have hm := mul_le_mul hP1 hUu_le hUu_nn (by positivity)
    have h1 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ c * NF * NG * V)
    linarith only [h1, show 2 * (M_sc * (1 + M_sc ^ 3)) * U * (c * NF * NG * V) = (2 * c) * S by dsimp only [S]; ring,
      show M_sc * (1 + M_sc) * Uu * (c * NF * NG * V) = c * (M_sc * (1 + M_sc)) * NF * NG * Uu * V by ring]
  have hsc2U : ∀ c : ℝ, 0 ≤ c → c * (M_sc ^ 2 * (1 + M_sc)) * NF * NG * U * V ≤ (2 * c) * S := fun c hc => by
    have h1 := mul_le_mul_of_nonneg_right hP2 (by positivity : 0 ≤ c * NF * NG * U * V)
    linarith only [h1, show 2 * (M_sc * (1 + M_sc ^ 3)) * (c * NF * NG * U * V) = (2 * c) * S by dsimp only [S]; ring,
      show M_sc ^ 2 * (1 + M_sc) * (c * NF * NG * U * V) = c * (M_sc ^ 2 * (1 + M_sc)) * NF * NG * U * V by ring]
  have hsc2G : ∀ c : ℝ, 0 ≤ c → c * (M_sc ^ 2 * (1 + M_sc)) * NF * NG * Gu * V ≤ (2 * c) * S := fun c hc => by
    have hm := mul_le_mul hP2 hGu_le hGu_nn (by positivity)
    have h1 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ c * NF * NG * V)
    linarith only [h1, show 2 * (M_sc * (1 + M_sc ^ 3)) * U * (c * NF * NG * V) = (2 * c) * S by dsimp only [S]; ring,
      show M_sc ^ 2 * (1 + M_sc) * Gu * (c * NF * NG * V) = c * (M_sc ^ 2 * (1 + M_sc)) * NF * NG * Gu * V by ring]
  have hsc3G : ∀ c : ℝ, 0 ≤ c → c * (M_sc ^ 3 * (1 + M_sc)) * NF * NG * Gu * V ≤ (2 * c) * S := fun c hc => by
    have hm := mul_le_mul hP3 hGu_le hGu_nn (by positivity)
    have h1 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ c * NF * NG * V)
    linarith only [h1, show 2 * (M_sc * (1 + M_sc ^ 3)) * U * (c * NF * NG * V) = (2 * c) * S by dsimp only [S]; ring,
      show M_sc ^ 3 * (1 + M_sc) * Gu * (c * NF * NG * V) = c * (M_sc ^ 3 * (1 + M_sc)) * NF * NG * Gu * V by ring]
  -- Part 1 (≤ 36 S)
  have hp1 : |dK' - Linv * (dKXU - (dK * eXU + eK * dXU))| ≤ 36 * S := by
    have h1 : |dK'| ≤ 8 * S := by
      have ha := hsc1 4 (by norm_num)
      linarith only [hbK', ha, show 2 * M_sc * (1 + M_sc) * (2 * Uu * (NF * NG)) * V =
        4 * (M_sc * (1 + M_sc)) * NF * NG * Uu * V by ring]
    have h2 : Linv * |dKXU| ≤ 14 * S := by
      have ha := mul_le_mul_of_nonneg_left hbKXU hLinv_nn
      have hb := hsc2G 7 (by norm_num)
      linarith only [ha, hb, show Linv * (7 * M_sc ^ 2 * (1 + M_sc) * (NF * NG) * NU * V) =
        7 * (M_sc ^ 2 * (1 + M_sc)) * NF * NG * Gu * V by rw [hGu_eq]; ring]
    have h3 : Linv * (|dK| * |eXU|) ≤ 4 * S := by
      have ha := mul_le_mul_of_nonneg_left (mul_le_mul hbK hEXU (abs_nonneg _) (by positivity)) hLinv_nn
      have hb := hsc2G 2 (by norm_num)
      linarith only [ha, hb, show Linv * (2 * M_sc * (1 + M_sc) * (NF * NG) * V * (M_sc * NU)) =
        2 * (M_sc ^ 2 * (1 + M_sc)) * NF * NG * Gu * V by rw [hGu_eq]; ring]
    have h4 : Linv * (|eK| * |dXU|) ≤ 10 * S := by
      have ha := mul_le_mul_of_nonneg_left (mul_le_mul hEK hbXU (abs_nonneg _) (by positivity)) hLinv_nn
      have hb := hsc2G 5 (by norm_num)
      linarith only [ha, hb, show Linv * (M_sc * NF * NG * (5 * M_sc * (1 + M_sc) * NU * V)) =
        5 * (M_sc ^ 2 * (1 + M_sc)) * NF * NG * Gu * V by rw [hGu_eq]; ring]
    have t1 : |dK' - Linv * (dKXU - (dK * eXU + eK * dXU))| ≤ |dK'| + Linv * (|dKXU| + (|dK| * |eXU| + |eK| * |dXU|)) := by
      have s1 := abs_sub dK' (Linv * (dKXU - (dK * eXU + eK * dXU)))
      rw [abs_mul Linv, abs_of_nonneg hLinv_nn] at s1
      have s2 := abs_sub dKXU (dK * eXU + eK * dXU)
      have s3 := abs_add_le (dK * eXU) (eK * dXU)
      rw [abs_mul, abs_mul] at s3
      have s4 := mul_le_mul_of_nonneg_left (le_trans s2 (add_le_add le_rfl s3)) hLinv_nn
      linarith only [s1, s4]
    linarith only [t1, h1, h2, h3, h4]
  -- Part 2 (≤ 248 S)
  have hp2 : |dXBuFG + Linv * dKUFG + dXFBG + Linv * dKUGF - Linv * (dXFGU - (dXFG * eXU + eXFG * dXU))| ≤ 248 * S := by
    have h1 : |dXBuFG| ≤ 80 * S := by
      have hb := hsc2U 40 (by norm_num)
      linarith only [hbXBuFG, hb, show 10 * M_sc ^ 2 * (1 + M_sc) * (4 * NF * U) * NG * V =
        40 * (M_sc ^ 2 * (1 + M_sc)) * NF * NG * U * V by ring]
    have h2 : Linv * |dKUFG| ≤ 14 * S := by
      have ha := mul_le_mul_of_nonneg_left hbKUFG hLinv_nn
      have hb := hsc2G 7 (by norm_num)
      linarith only [ha, hb, show Linv * (7 * M_sc ^ 2 * (1 + M_sc) * (NU * NF) * NG * V) =
        7 * (M_sc ^ 2 * (1 + M_sc)) * NF * NG * Gu * V by rw [hGu_eq]; ring]
    have h3 : |dXFBG| ≤ 80 * S := by
      have hb := hsc2U 40 (by norm_num)
      linarith only [hbXFBG, hb, show 10 * M_sc ^ 2 * (1 + M_sc) * NF * (4 * NG * U) * V =
        40 * (M_sc ^ 2 * (1 + M_sc)) * NF * NG * U * V by ring]
    have h4 : Linv * |dKUGF| ≤ 14 * S := by
      have ha := mul_le_mul_of_nonneg_left hbKUGF hLinv_nn
      have hb := hsc2G 7 (by norm_num)
      linarith only [ha, hb, show Linv * (7 * M_sc ^ 2 * (1 + M_sc) * (NU * NG) * NF * V) =
        7 * (M_sc ^ 2 * (1 + M_sc)) * NF * NG * Gu * V by rw [hGu_eq]; ring]
    have h5 : Linv * |dXFGU| ≤ 30 * S := by
      have ha := mul_le_mul_of_nonneg_left hbXFGU hLinv_nn
      have hb := hsc3G 15 (by norm_num)
      linarith only [ha, hb, show Linv * (15 * M_sc ^ 3 * (1 + M_sc) * NF * NG * NU * V) =
        15 * (M_sc ^ 3 * (1 + M_sc)) * NF * NG * Gu * V by rw [hGu_eq]; ring]
    have h6 : Linv * (|dXFG| * |eXU|) ≤ 20 * S := by
      have ha := mul_le_mul_of_nonneg_left (mul_le_mul hbXFG hEXU (abs_nonneg _) (by positivity)) hLinv_nn
      have hb := hsc3G 10 (by norm_num)
      linarith only [ha, hb, show Linv * (10 * M_sc ^ 2 * (1 + M_sc) * NF * NG * V * (M_sc * NU)) =
        10 * (M_sc ^ 3 * (1 + M_sc)) * NF * NG * Gu * V by rw [hGu_eq]; ring]
    have h7 : Linv * (|eXFG| * |dXU|) ≤ 10 * S := by
      have ha := mul_le_mul_of_nonneg_left (mul_le_mul hEXFG hbXU (abs_nonneg _) (by positivity)) hLinv_nn
      have hb := hsc3G 5 (by norm_num)
      linarith only [ha, hb, show Linv * (M_sc ^ 2 * NF * NG * (5 * M_sc * (1 + M_sc) * NU * V)) =
        5 * (M_sc ^ 3 * (1 + M_sc)) * NF * NG * Gu * V by rw [hGu_eq]; ring]
    have t1 : |dXBuFG + Linv * dKUFG + dXFBG + Linv * dKUGF - Linv * (dXFGU - (dXFG * eXU + eXFG * dXU))| ≤
        |dXBuFG| + Linv * |dKUFG| + |dXFBG| + Linv * |dKUGF| + Linv * (|dXFGU| + (|dXFG| * |eXU| + |eXFG| * |dXU|)) := by
      have s1 := abs_sub (dXBuFG + Linv * dKUFG + dXFBG + Linv * dKUGF) (Linv * (dXFGU - (dXFG * eXU + eXFG * dXU)))
      have s2 := abs_add_le (dXBuFG + Linv * dKUFG + dXFBG) (Linv * dKUGF)
      have s3 := abs_add_le (dXBuFG + Linv * dKUFG) dXFBG
      have s4 := abs_add_le dXBuFG (Linv * dKUFG)
      rw [abs_mul Linv, abs_of_nonneg hLinv_nn] at s1 s2 s4
      have s5 := abs_sub dXFGU (dXFG * eXU + eXFG * dXU)
      have s6 := abs_add_le (dXFG * eXU) (eXFG * dXU)
      rw [abs_mul, abs_mul] at s6
      have s7 := mul_le_mul_of_nonneg_left (le_trans s5 (add_le_add le_rfl s6)) hLinv_nn
      linarith only [s1, s2, s3, s4, s7]
    linarith only [t1, h1, h2, h3, h4, h5, h6, h7]
  -- Symmetric helper for Parts 3 & 4 (≤ 154 S each)
  have hsym_prod : ∀ (aB aK aU aA aE aO bB bK bU bO : ℝ) (NA NB : ℝ)
      (_hNA : 0 ≤ NA) (_hNB : 0 ≤ NB) (_hprod : NA * NB = NF * NG),
      |aB| ≤ 5 * M_sc * (1 + M_sc) * (4 * NA * U) * V →
      |aK| ≤ 2 * M_sc * (1 + M_sc) * (NU * NA) * V →
      |aU| ≤ 10 * M_sc ^ 2 * (1 + M_sc) * NA * NU * V →
      |aA| ≤ 5 * M_sc * (1 + M_sc) * NA * V →
      |aE| ≤ M_sc * NA →
      |aO| ≤ M_sc * NB →
      |bB| ≤ 4 * M_sc * NA * U →
      |bK| ≤ M_sc * NU * NA →
      |bU| ≤ M_sc ^ 2 * NA * NU →
      |bO| ≤ 5 * M_sc * (1 + M_sc) * NB * V →
      |(aB + Linv * aK - Linv * (aU - (aA * eXU + aE * dXU))) * aO +
       (bB + Linv * bK - Linv * (bU - aE * eXU)) * bO| ≤ 154 * S := by
    intro aB aK aU aA aE aO bB bK bU bO NA NB hNA hNB hprod
      haB haK haU haA haE haO hbB hbK hbU hbO
    have h1 : |aB| * |aO| ≤ 40 * S := by
      have ha := mul_le_mul haB haO (abs_nonneg _) (by positivity)
      have hb := hsc2U 20 (by norm_num)
      have hr : 5 * M_sc * (1 + M_sc) * (4 * NA * U) * V * (M_sc * NB) =
          20 * (M_sc ^ 2 * (1 + M_sc)) * NF * NG * U * V := by
        calc 5 * M_sc * (1 + M_sc) * (4 * NA * U) * V * (M_sc * NB)
            = 20 * (M_sc ^ 2 * (1 + M_sc)) * (NA * NB) * U * V := by ring
          _ = 20 * (M_sc ^ 2 * (1 + M_sc)) * (NF * NG) * U * V := by rw [hprod]
          _ = 20 * (M_sc ^ 2 * (1 + M_sc)) * NF * NG * U * V := by ring
      linarith only [ha, hb, hr]
    have h2 : (Linv * |aK|) * |aO| ≤ 4 * S := by
      have ha := mul_le_mul (mul_le_mul_of_nonneg_left haK hLinv_nn) haO (abs_nonneg _) (by positivity)
      have hb := hsc2G 2 (by norm_num)
      have hr : Linv * (2 * M_sc * (1 + M_sc) * (NU * NA) * V) * (M_sc * NB) =
          2 * (M_sc ^ 2 * (1 + M_sc)) * NF * NG * Gu * V := by
        calc Linv * (2 * M_sc * (1 + M_sc) * (NU * NA) * V) * (M_sc * NB)
            = 2 * (M_sc ^ 2 * (1 + M_sc)) * (NA * NB) * (Linv * NU) * V := by ring
          _ = 2 * (M_sc ^ 2 * (1 + M_sc)) * (NF * NG) * Gu * V := by rw [hprod, hGu_eq]
          _ = 2 * (M_sc ^ 2 * (1 + M_sc)) * NF * NG * Gu * V := by ring
      linarith only [ha, hb, hr]
    have h3 : (Linv * |aU|) * |aO| ≤ 20 * S := by
      have ha := mul_le_mul (mul_le_mul_of_nonneg_left haU hLinv_nn) haO (abs_nonneg _) (by positivity)
      have hb := hsc3G 10 (by norm_num)
      have hr : Linv * (10 * M_sc ^ 2 * (1 + M_sc) * NA * NU * V) * (M_sc * NB) =
          10 * (M_sc ^ 3 * (1 + M_sc)) * NF * NG * Gu * V := by
        calc Linv * (10 * M_sc ^ 2 * (1 + M_sc) * NA * NU * V) * (M_sc * NB)
            = 10 * (M_sc ^ 3 * (1 + M_sc)) * (NA * NB) * (Linv * NU) * V := by ring
          _ = 10 * (M_sc ^ 3 * (1 + M_sc)) * (NF * NG) * Gu * V := by rw [hprod, hGu_eq]
          _ = 10 * (M_sc ^ 3 * (1 + M_sc)) * NF * NG * Gu * V := by ring
      linarith only [ha, hb, hr]
    have h4 : (Linv * (|aA| * |eXU|)) * |aO| ≤ 10 * S := by
      have ha := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul haA hEXU (abs_nonneg _) (by positivity)) hLinv_nn) haO (abs_nonneg _) (by positivity)
      have hb := hsc3G 5 (by norm_num)
      have hr : Linv * (5 * M_sc * (1 + M_sc) * NA * V * (M_sc * NU)) * (M_sc * NB) =
          5 * (M_sc ^ 3 * (1 + M_sc)) * NF * NG * Gu * V := by
        calc Linv * (5 * M_sc * (1 + M_sc) * NA * V * (M_sc * NU)) * (M_sc * NB)
            = 5 * (M_sc ^ 3 * (1 + M_sc)) * (NA * NB) * (Linv * NU) * V := by ring
          _ = 5 * (M_sc ^ 3 * (1 + M_sc)) * (NF * NG) * Gu * V := by rw [hprod, hGu_eq]
          _ = 5 * (M_sc ^ 3 * (1 + M_sc)) * NF * NG * Gu * V := by ring
      linarith only [ha, hb, hr]
    have h5 : (Linv * (|aE| * |dXU|)) * |aO| ≤ 10 * S := by
      have ha := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul haE hbXU (abs_nonneg _) (by positivity)) hLinv_nn) haO (abs_nonneg _) (by positivity)
      have hb := hsc3G 5 (by norm_num)
      have hr : Linv * (M_sc * NA * (5 * M_sc * (1 + M_sc) * NU * V)) * (M_sc * NB) =
          5 * (M_sc ^ 3 * (1 + M_sc)) * NF * NG * Gu * V := by
        calc Linv * (M_sc * NA * (5 * M_sc * (1 + M_sc) * NU * V)) * (M_sc * NB)
            = 5 * (M_sc ^ 3 * (1 + M_sc)) * (NA * NB) * (Linv * NU) * V := by ring
          _ = 5 * (M_sc ^ 3 * (1 + M_sc)) * (NF * NG) * Gu * V := by rw [hprod, hGu_eq]
          _ = 5 * (M_sc ^ 3 * (1 + M_sc)) * NF * NG * Gu * V := by ring
      linarith only [ha, hb, hr]
    have h6 : |bB| * |bO| ≤ 40 * S := by
      have ha := mul_le_mul hbB hbO (abs_nonneg _) (by positivity)
      have hb := hsc2U 20 (by norm_num)
      have hr : 4 * M_sc * NA * U * (5 * M_sc * (1 + M_sc) * NB * V) =
          20 * (M_sc ^ 2 * (1 + M_sc)) * NF * NG * U * V := by
        calc 4 * M_sc * NA * U * (5 * M_sc * (1 + M_sc) * NB * V)
            = 20 * (M_sc ^ 2 * (1 + M_sc)) * (NA * NB) * U * V := by ring
          _ = 20 * (M_sc ^ 2 * (1 + M_sc)) * (NF * NG) * U * V := by rw [hprod]
          _ = 20 * (M_sc ^ 2 * (1 + M_sc)) * NF * NG * U * V := by ring
      linarith only [ha, hb, hr]
    have h7 : (Linv * |bK|) * |bO| ≤ 10 * S := by
      have ha := mul_le_mul (mul_le_mul_of_nonneg_left hbK hLinv_nn) hbO (abs_nonneg _) (by positivity)
      have hb := hsc2G 5 (by norm_num)
      have hr : Linv * (M_sc * NU * NA) * (5 * M_sc * (1 + M_sc) * NB * V) =
          5 * (M_sc ^ 2 * (1 + M_sc)) * NF * NG * Gu * V := by
        calc Linv * (M_sc * NU * NA) * (5 * M_sc * (1 + M_sc) * NB * V)
            = 5 * (M_sc ^ 2 * (1 + M_sc)) * (NA * NB) * (Linv * NU) * V := by ring
          _ = 5 * (M_sc ^ 2 * (1 + M_sc)) * (NF * NG) * Gu * V := by rw [hprod, hGu_eq]
          _ = 5 * (M_sc ^ 2 * (1 + M_sc)) * NF * NG * Gu * V := by ring
      linarith only [ha, hb, hr]
    have h8 : (Linv * (|bU| + |aE| * |eXU|)) * |bO| ≤ 20 * S := by
      have ha := mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hbU (mul_le_mul haE hEXU (abs_nonneg _) (by positivity))) hLinv_nn)
        hbO (abs_nonneg _) (by positivity)
      have hb := hsc3G 10 (by norm_num)
      have hr : Linv * (M_sc ^ 2 * NA * NU + M_sc * NA * (M_sc * NU)) * (5 * M_sc * (1 + M_sc) * NB * V) =
          10 * (M_sc ^ 3 * (1 + M_sc)) * NF * NG * Gu * V := by
        calc Linv * (M_sc ^ 2 * NA * NU + M_sc * NA * (M_sc * NU)) * (5 * M_sc * (1 + M_sc) * NB * V)
            = 10 * (M_sc ^ 3 * (1 + M_sc)) * (NA * NB) * (Linv * NU) * V := by ring
          _ = 10 * (M_sc ^ 3 * (1 + M_sc)) * (NF * NG) * Gu * V := by rw [hprod, hGu_eq]
          _ = 10 * (M_sc ^ 3 * (1 + M_sc)) * NF * NG * Gu * V := by ring
      linarith only [ha, hb, hr]
    have t1 : |aB + Linv * aK - Linv * (aU - (aA * eXU + aE * dXU))| ≤
        |aB| + Linv * |aK| + Linv * (|aU| + (|aA| * |eXU| + |aE| * |dXU|)) := by
      have s1 := abs_sub (aB + Linv * aK) (Linv * (aU - (aA * eXU + aE * dXU)))
      have s2 := abs_add_le aB (Linv * aK)
      rw [abs_mul Linv, abs_of_nonneg hLinv_nn] at s1 s2
      have s3 := abs_sub aU (aA * eXU + aE * dXU)
      have s4 := abs_add_le (aA * eXU) (aE * dXU)
      rw [abs_mul, abs_mul] at s4
      have s5 := mul_le_mul_of_nonneg_left (le_trans s3 (add_le_add le_rfl s4)) hLinv_nn
      linarith only [s1, s2, s5]
    have t2 : |bB + Linv * bK - Linv * (bU - aE * eXU)| ≤ |bB| + Linv * |bK| + Linv * (|bU| + |aE| * |eXU|) := by
      have s1 := abs_sub (bB + Linv * bK) (Linv * (bU - aE * eXU))
      have s2 := abs_add_le bB (Linv * bK)
      rw [abs_mul Linv, abs_of_nonneg hLinv_nn] at s1 s2
      have s3 := abs_sub bU (aE * eXU); rw [abs_mul] at s3
      have s4 := mul_le_mul_of_nonneg_left s3 hLinv_nn
      linarith only [s1, s2, s4]
    have tA := mul_le_mul_of_nonneg_right t1 (abs_nonneg aO)
    have tB := mul_le_mul_of_nonneg_right t2 (abs_nonneg bO)
    have t0 := abs_add_le ((aB + Linv * aK - Linv * (aU - (aA * eXU + aE * dXU))) * aO)
      ((bB + Linv * bK - Linv * (bU - aE * eXU)) * bO)
    rw [abs_mul, abs_mul] at t0
    linarith only [t0, tA, tB, h1, h2, h3, h4, h5, h6, h7, h8]
  have hp3 := hsym_prod dXBuF dKUF dXFU dXF eXF eXG eXBuF eKUF eXFU dXG NF NG hNF_nn hNG_nn rfl
    hbXBuF hbKUF hbXFU hbXF hEXF hEXG hEXBuF hEKUF hEXFU hbXG
  have hp4_raw := hsym_prod dXBuG dKUG dXGU dXG eXG eXF eXBuG eKUG eXGU dXF NG NF hNG_nn hNF_nn (mul_comm NG NF)
    hbXBuG hbKUG hbXGU hbXG hEXG hEXF hEXBuG hEKUG hEXGU hbXF
  have hp4 : |dXF * (eXBuG + Linv * eKUG - Linv * (eXGU - eXG * eXU)) +
      eXF * (dXBuG + Linv * dKUG - Linv * (dXGU - (dXG * eXU + eXG * dXU)))| ≤ 154 * S := by
    have heq : dXF * (eXBuG + Linv * eKUG - Linv * (eXGU - eXG * eXU)) +
        eXF * (dXBuG + Linv * dKUG - Linv * (dXGU - (dXG * eXU + eXG * dXU))) =
        (dXBuG + Linv * dKUG - Linv * (dXGU - (dXG * eXU + eXG * dXU))) * eXF +
        (eXBuG + Linv * eKUG - Linv * (eXGU - eXG * eXU)) * dXF := by ring
    rwa [heq]
  have t_top := abs_add_le
    ((dK' - Linv * (dKXU - (dK * eXU + eK * dXU))) -
      (dXBuFG + Linv * dKUFG + dXFBG + Linv * dKUGF - Linv * (dXFGU - (dXFG * eXU + eXFG * dXU))))
    (((dXBuF + Linv * dKUF - Linv * (dXFU - (dXF * eXU + eXF * dXU))) * eXG +
      (eXBuF + Linv * eKUF - Linv * (eXFU - eXF * eXU)) * dXG) +
     (dXF * (eXBuG + Linv * eKUG - Linv * (eXGU - eXG * eXU)) +
      eXF * (dXBuG + Linv * dKUG - Linv * (dXGU - (dXG * eXU + eXG * dXU)))))
  have t_l := abs_sub (dK' - Linv * (dKXU - (dK * eXU + eK * dXU)))
    (dXBuFG + Linv * dKUFG + dXFBG + Linv * dKUGF - Linv * (dXFGU - (dXFG * eXU + eXFG * dXU)))
  have t_r := abs_add_le
    ((dXBuF + Linv * dKUF - Linv * (dXFU - (dXF * eXU + eXF * dXU))) * eXG +
      (eXBuF + Linv * eKUF - Linv * (eXFU - eXF * eXU)) * dXG)
    (dXF * (eXBuG + Linv * eKUG - Linv * (eXGU - eXG * eXU)) +
      eXF * (dXBuG + Linv * dKUG - Linv * (dXGU - (dXG * eXU + eXG * dXU))))
  have hS_goal : 640 * S = 640 * M_sc * (1 + M_sc ^ 3) * NF * NG * (Uu + Gu) * V := by dsimp only [S, U]; ring
  linarith only [t_top, t_l, t_r, hp1, hp2, hp3, hp4, hS_nn, hS_goal]

/-- **EXACT `r = 2` Subcell Hessian Derivative Bound from `[Liu, Prop. 5.1]` (`v1.tex:445–470`):**
under unified `hmatch_u` & `hmatch_v` (covering both interior constant-subtracted subcells and outer
boundary-vanishing subcells),
`|ringDeriv M v hv (ringDeriv M u hu (fun ω => pinnedCellFieldHessianBilin M (restrictSubcell C ω c) F₁c F₂c G₁c G₂c)) ω_ring|`
is bounded by `640 * M_sc * (1 + M_sc ^ 3) * N₁_c(F) * N₁_c(G) * (U_u + G_u) * (U_v + G_v)`! -/
public theorem abs_subcellFieldHessianBilin_deriv2_le_of_liu_5_1
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
    ∃ C_8 : ℝ, 0 < C_8 ∧
      ∀ (β : ℝ), 0 < β → ∀ (R L : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
        (u v F₁ F₂ G₁ G₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (hu : ∀ x, IsInLieAlg M (u x))
        (hv : ∀ x, IsInLieAlg M (v x))
        (_hmatch_u : ∀ q ∈ cellBoundary R, subcellShiftSite R c q ∉ ringSites R L →
          u (subcellShiftSite R c q) = 0)
        (_hmatch_v : ∀ q ∈ cellBoundary R, subcellShiftSite R c q ∉ ringSites R L →
          v (subcellShiftSite R c q) = 0)
        (_hF₁ : ∀ e, IsInLieAlg M (F₁ e)) (_hF₂ : ∀ e, IsInLieAlg M (F₂ e))
        (_hG₁ : ∀ e, IsInLieAlg M (G₁ e)) (_hG₂ : ∀ e, IsInLieAlg M (G₂ e))
        (_hBuF₁ : ∀ e, IsInLieAlg M ((endpointAvgBracketField u F₁ F₂).1 e))
        (_hBuF₂ : ∀ e, IsInLieAlg M ((endpointAvgBracketField u F₁ F₂).2 e))
        (_hBuG₁ : ∀ e, IsInLieAlg M ((endpointAvgBracketField u G₁ G₂).1 e))
        (_hBuG₂ : ∀ e, IsInLieAlg M ((endpointAvgBracketField u G₁ G₂).2 e))
        (_hBvF₁ : ∀ e, IsInLieAlg M ((endpointAvgBracketField v F₁ F₂).1 e))
        (_hBvF₂ : ∀ e, IsInLieAlg M ((endpointAvgBracketField v F₁ F₂).2 e))
        (_hBvG₁ : ∀ e, IsInLieAlg M ((endpointAvgBracketField v G₁ G₂).1 e))
        (_hBvG₂ : ∀ e, IsInLieAlg M ((endpointAvgBracketField v G₁ G₂).2 e))
        (_hBvBuF₁ : ∀ e, IsInLieAlg M ((endpointAvgBracketField v (endpointAvgBracketField u F₁ F₂).1
          (endpointAvgBracketField u F₁ F₂).2).1 e))
        (_hBvBuF₂ : ∀ e, IsInLieAlg M ((endpointAvgBracketField v (endpointAvgBracketField u F₁ F₂).1
          (endpointAvgBracketField u F₁ F₂).2).2 e))
        (_hBvBuG₁ : ∀ e, IsInLieAlg M ((endpointAvgBracketField v (endpointAvgBracketField u G₁ G₂).1
          (endpointAvgBracketField u G₁ G₂).2).1 e))
        (_hBvBuG₂ : ∀ e, IsInLieAlg M ((endpointAvgBracketField v (endpointAvgBracketField u G₁ G₂).1
          (endpointAvgBracketField u G₁ G₂).2).2 e))
        (_hdSu₁ : ∀ e, IsInLieAlg M ((discreteGradField (R * L) u).1 e))
        (_hdSu₂ : ∀ e, IsInLieAlg M ((discreteGradField (R * L) u).2 e))
        (_hdSv₁ : ∀ e, IsInLieAlg M ((discreteGradField (R * L) v).1 e))
        (_hdSv₂ : ∀ e, IsInLieAlg M ((discreteGradField (R * L) v).2 e))
        (_hBvdSu₁ : ∀ e, IsInLieAlg M ((endpointAvgBracketField v (discreteGradField (R * L) u).1
          (discreteGradField (R * L) u).2).1 e))
        (_hBvdSu₂ : ∀ e, IsInLieAlg M ((endpointAvgBracketField v (discreteGradField (R * L) u).1
          (discreteGradField (R * L) u).2).2 e))
        (ω_ring : {x // x ∈ ringSites R L} → M.G),
        let F₁c := fun q => F₁ (subcellShiftSite R c q)
        let F₂c := fun q => F₂ (subcellShiftSite R c q)
        let G₁c := fun q => G₁ (subcellShiftSite R c q)
        let G₂c := fun q => G₂ (subcellShiftSite R c q)
        let dSu₁c := fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q)
        let dSu₂c := fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)
        let dSv₁c := fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q)
        let dSv₂c := fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)
        let L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
        let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
        |ringDeriv M v hv (ringDeriv M u hu (fun ω =>
            pinnedCellFieldHessianBilin M (restrictSubcell C ω c) F₁c F₂c G₁c G₂c)) ω_ring| ≤
          640 * M_sc * (1 + M_sc ^ 3) *
            staggeredCellC1Norm R F₁c F₂c * staggeredCellC1Norm R G₁c G₂c *
            (subcellSiteSup R L c u + (L : ℝ)⁻¹ * staggeredCellC1Norm R dSu₁c dSu₂c) *
            (subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R dSv₁c dSv₂c) := by
  obtain ⟨C_8, hC8_pos, hL8_bd⟩ := abs_pinnedCellExpect_three_currents_le_of_liu_5_1 M hM hLiu.liu_prop_5_1
  refine ⟨C_8, hC8_pos, fun β hβ R L hR hL C c u v F₁ F₂ G₁ G₂ hu hv hmatch_u hmatch_v
      hF₁ hF₂ hG₁ hG₂ hBuF₁ hBuF₂ hBuG₁ hBuG₂ hBvF₁ hBvF₂ hBvG₁ hBvG₂
      hBvBuF₁ hBvBuF₂ hBvBuG₁ hBvBuG₂ hdSu₁ hdSu₂ hdSv₁ hdSv₂ hBvdSu₁ hBvdSu₂ ω_ring => ?_⟩
  set C₀ := restrictSubcell C ω_ring c
  set F₁c := fun q => F₁ (subcellShiftSite R c q)
  set F₂c := fun q => F₂ (subcellShiftSite R c q)
  set G₁c := fun q => G₁ (subcellShiftSite R c q)
  set G₂c := fun q => G₂ (subcellShiftSite R c q)
  set dSu₁ := (discreteGradField (R * L) u).1
  set dSu₂ := (discreteGradField (R * L) u).2
  set dSu₁c := fun q => dSu₁ (subcellShiftSite R c q)
  set dSu₂c := fun q => dSu₂ (subcellShiftSite R c q)
  set dSv₁c := fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q)
  set dSv₂c := fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)
  set BuF₁ := (endpointAvgBracketField u F₁ F₂).1
  set BuF₂ := (endpointAvgBracketField u F₁ F₂).2
  set BuG₁ := (endpointAvgBracketField u G₁ G₂).1
  set BuG₂ := (endpointAvgBracketField u G₁ G₂).2
  set BuF₁c := fun q => BuF₁ (subcellShiftSite R c q)
  set BuF₂c := fun q => BuF₂ (subcellShiftSite R c q)
  set BuG₁c := fun q => BuG₁ (subcellShiftSite R c q)
  set BuG₂c := fun q => BuG₂ (subcellShiftSite R c q)
  set KH := fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (F₁c p * G₁c p + G₁c p * F₁c p)
  set KV := fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (F₂c p * G₂c p + G₂c p * F₂c p)
  set K' := subcellBondSumRotDeriv R c u KH KV
  set KUF_H := fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSu₁c p * F₁c p + F₁c p * dSu₁c p)
  set KUF_V := fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSu₂c p * F₂c p + F₂c p * dSu₂c p)
  set KUG_H := fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSu₁c p * G₁c p + G₁c p * dSu₁c p)
  set KUG_V := fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSu₂c p * G₂c p + G₂c p * dSu₂c p)
  set L8 := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
  set B_sc := 4 * β * Real.sqrt (M.repDim : ℝ)
  set M_sc := B_sc + L8
  set NF := staggeredCellC1Norm R F₁c F₂c
  set NG := staggeredCellC1Norm R G₁c G₂c
  set NU := staggeredCellC1Norm R dSu₁c dSu₂c
  set NV := staggeredCellC1Norm R dSv₁c dSv₂c
  set Uu := subcellSiteSup R L c u
  set Gu := (L : ℝ)⁻¹ * NU
  set U := Uu + Gu
  set Uv := subcellSiteSup R L c v
  set Gv := (L : ℝ)⁻¹ * NV
  set V := Uv + Gv
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith)
  have hL8_nn : 0 ≤ L8 := by positivity
  have hB_nn : 0 ≤ B_sc := by positivity
  have hM_nn : 0 ≤ M_sc := by linarith only [hB_nn, hL8_nn]
  have hNF_nn : 0 ≤ NF := staggeredCellC1Norm_nonneg R F₁c F₂c
  have hNG_nn : 0 ≤ NG := staggeredCellC1Norm_nonneg R G₁c G₂c
  have hNU_nn : 0 ≤ NU := staggeredCellC1Norm_nonneg R dSu₁c dSu₂c
  have hNV_nn : 0 ≤ NV := staggeredCellC1Norm_nonneg R dSv₁c dSv₂c
  have hUu_nn : 0 ≤ Uu := subcellSiteSup_nonneg R L c u
  have hGu_nn : 0 ≤ Gu := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) hNU_nn
  have hU_nn : 0 ≤ U := by linarith only [hUu_nn, hGu_nn]
  have hUv_nn : 0 ≤ Uv := subcellSiteSup_nonneg R L c v
  have hGv_nn : 0 ≤ Gv := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) hNV_nn
  have hV_nn : 0 ≤ V := by linarith only [hUv_nn, hGv_nn]
  have hL8_all := hL8_bd β hβ R hR C₀
  have hL8_F := hL8_all F₁c F₂c (fun _ => hF₁ _) (fun _ => hF₂ _)
  have hL8_G := hL8_all G₁c G₂c (fun _ => hG₁ _) (fun _ => hG₂ _)
  have hL8_u := hL8_all dSu₁c dSu₂c (fun _ => hdSu₁ _) (fun _ => hdSu₂ _)
  have hL8_v := hL8_all dSv₁c dSv₂c (fun _ => hdSv₁ _) (fun _ => hdSv₂ _)
  have hL8_BuF := hL8_all BuF₁c BuF₂c (fun _ => hBuF₁ _) (fun _ => hBuF₂ _)
  have hL8_BuG := hL8_all BuG₁c BuG₂c (fun _ => hBuG₁ _) (fun _ => hBuG₂ _)
  have hL8_BvF := hL8_all
    (fun q => (endpointAvgBracketField v F₁ F₂).1 (subcellShiftSite R c q))
    (fun q => (endpointAvgBracketField v F₁ F₂).2 (subcellShiftSite R c q))
    (fun _ => hBvF₁ _) (fun _ => hBvF₂ _)
  have hL8_BvG := hL8_all
    (fun q => (endpointAvgBracketField v G₁ G₂).1 (subcellShiftSite R c q))
    (fun q => (endpointAvgBracketField v G₁ G₂).2 (subcellShiftSite R c q))
    (fun _ => hBvG₁ _) (fun _ => hBvG₂ _)
  have hL8_Bvu := hL8_all
    (fun q => (endpointAvgBracketField v dSu₁ dSu₂).1 (subcellShiftSite R c q))
    (fun q => (endpointAvgBracketField v dSu₁ dSu₂).2 (subcellShiftSite R c q))
    (fun _ => hBvdSu₁ _) (fun _ => hBvdSu₂ _)
  have hL8_BvBuF := hL8_all
    (fun q => (endpointAvgBracketField v BuF₁ BuF₂).1 (subcellShiftSite R c q))
    (fun q => (endpointAvgBracketField v BuF₁ BuF₂).2 (subcellShiftSite R c q))
    (fun _ => hBvBuF₁ _) (fun _ => hBvBuF₂ _)
  have hL8_BvBuG := hL8_all
    (fun q => (endpointAvgBracketField v BuG₁ BuG₂).1 (subcellShiftSite R c q))
    (fun q => (endpointAvgBracketField v BuG₁ BuG₂).2 (subcellShiftSite R c q))
    (fun _ => hBvBuG₁ _) (fun _ => hBvBuG₂ _)
  -- Norm bounds on `KH/KV`, `K'`, `KUF`, `KUG`, `BuF`, `BuG`
  have hK_norm := contact_bondSum_norm_le (R := R) F₁c F₂c G₁c G₂c
  have hK'_norm := bondSumRotDeriv_norm_le c u KH KV (mul_nonneg hNF_nn hNG_nn) hK_norm.1 hK_norm.2
  have hKUF_norm := contact_bondSum_norm_le (R := R) dSu₁c dSu₂c F₁c F₂c
  have hKUG_norm' := contact_bondSum_norm_le (R := R) dSu₁c dSu₂c G₁c G₂c
  have hBuF_norm := staggeredCellC1Norm_endpointAvgBracket_le hR hL c u F₁ F₂
  have hBuG_norm := staggeredCellC1Norm_endpointAvgBracket_le hR hL c u G₁ G₂
  -- Rewrite `ringDeriv M u hu H_c` explicitly for EVERY `ω` using `hasDerivAt_subcellFieldHessianBilin_ringRot_gen`
  have hD1_eq : ∀ ω : {x // x ∈ ringSites R L} → M.G,
      ringDeriv M u hu (fun ω' => pinnedCellFieldHessianBilin M (restrictSubcell C ω' c) F₁c F₂c G₁c G₂c) ω =
      let Cω := restrictSubcell C ω c
      let XFω := pinnedCellCurrentOfField M Cω F₁c F₂c
      let XGω := pinnedCellCurrentOfField M Cω G₁c G₂c
      let XUω := pinnedCellCurrentOfField M Cω dSu₁c dSu₂c
      let XBuFω := pinnedCellCurrentOfField M Cω BuF₁c BuF₂c
      let XBuGω := pinnedCellCurrentOfField M Cω BuG₁c BuG₂c
      (pinnedCellExpect M Cω (pinnedCellBondSum M Cω K'.1 K'.2) -
        (L : ℝ)⁻¹ * (pinnedCellExpect M Cω (fun x => pinnedCellBondSum M Cω KH KV x * XUω x) -
          pinnedCellExpect M Cω (pinnedCellBondSum M Cω KH KV) * pinnedCellExpect M Cω XUω)) -
      ((pinnedCellExpect M Cω (fun x => XBuFω x * XGω x) +
        (L : ℝ)⁻¹ * pinnedCellExpect M Cω (fun x => pinnedCellBondSum M Cω KUF_H KUF_V x * XGω x) +
        pinnedCellExpect M Cω (fun x => XFω x * XBuGω x) +
        (L : ℝ)⁻¹ * pinnedCellExpect M Cω (fun x => pinnedCellBondSum M Cω KUG_H KUG_V x * XFω x)) -
        (L : ℝ)⁻¹ * (pinnedCellExpect M Cω (fun x => (XFω x * XGω x) * XUω x) -
          pinnedCellExpect M Cω (fun x => XFω x * XGω x) * pinnedCellExpect M Cω XUω)) +
      (((pinnedCellExpect M Cω XBuFω + (L : ℝ)⁻¹ * pinnedCellExpect M Cω (pinnedCellBondSum M Cω KUF_H KUF_V)) -
        (L : ℝ)⁻¹ * (pinnedCellExpect M Cω (fun x => XFω x * XUω x) -
          pinnedCellExpect M Cω XFω * pinnedCellExpect M Cω XUω)) * pinnedCellExpect M Cω XGω +
       pinnedCellExpect M Cω XFω * ((pinnedCellExpect M Cω XBuGω +
        (L : ℝ)⁻¹ * pinnedCellExpect M Cω (pinnedCellBondSum M Cω KUG_H KUG_V)) -
        (L : ℝ)⁻¹ * (pinnedCellExpect M Cω (fun x => XGω x * XUω x) -
          pinnedCellExpect M Cω XGω * pinnedCellExpect M Cω XUω))) := fun ω => by
    have hd := (hasDerivAt_subcellFieldHessianBilin_ringRot_gen M hR hL C c u F₁ F₂ G₁ G₂ hu hmatch_u ω).deriv
    change deriv (fun t : ℝ => pinnedCellFieldHessianBilin M (restrictSubcell C (ringRotFlow M u hu t ω) c) F₁c F₂c G₁c G₂c) 0 = _
    rw [hd]
    set Cω := restrictSubcell C ω c
    have hKUF_e : pinnedCellFieldContactBilin M Cω dSu₁c dSu₂c F₁c F₂c = pinnedCellBondSum M Cω KUF_H KUF_V :=
      funext fun x => pinnedCellFieldContactBilin_eq_bondSum M Cω dSu₁c dSu₂c F₁c F₂c x
    have hKUG_e : pinnedCellFieldContactBilin M Cω dSu₁c dSu₂c G₁c G₂c = pinnedCellBondSum M Cω KUG_H KUG_V :=
      funext fun x => pinnedCellFieldContactBilin_eq_bondSum M Cω dSu₁c dSu₂c G₁c G₂c x
    have hcF := continuous_pinnedCellCurrentOfField_ext M Cω F₁c F₂c
    have hcG := continuous_pinnedCellCurrentOfField_ext M Cω G₁c G₂c
    have hcBuF := continuous_pinnedCellCurrentOfField_ext M Cω BuF₁c BuF₂c
    have hcBuG := continuous_pinnedCellCurrentOfField_ext M Cω BuG₁c BuG₂c
    have hcKUF := continuous_pinnedCellBondSum_ext M Cω KUF_H KUF_V
    have hcKUG := continuous_pinnedCellBondSum_ext M Cω KUG_H KUG_V
    have h1 : pinnedCellExpect M Cω (fun x =>
        (pinnedCellCurrentOfField M Cω BuF₁c BuF₂c x +
          (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M Cω dSu₁c dSu₂c F₁c F₂c x) *
          pinnedCellCurrentOfField M Cω G₁c G₂c x +
        pinnedCellCurrentOfField M Cω F₁c F₂c x *
          (pinnedCellCurrentOfField M Cω BuG₁c BuG₂c x +
            (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M Cω dSu₁c dSu₂c G₁c G₂c x)) =
        pinnedCellExpect M Cω (fun x => pinnedCellCurrentOfField M Cω BuF₁c BuF₂c x * pinnedCellCurrentOfField M Cω G₁c G₂c x) +
        (L : ℝ)⁻¹ * pinnedCellExpect M Cω (fun x => pinnedCellBondSum M Cω KUF_H KUF_V x * pinnedCellCurrentOfField M Cω G₁c G₂c x) +
        pinnedCellExpect M Cω (fun x => pinnedCellCurrentOfField M Cω F₁c F₂c x * pinnedCellCurrentOfField M Cω BuG₁c BuG₂c x) +
        (L : ℝ)⁻¹ * pinnedCellExpect M Cω (fun x => pinnedCellBondSum M Cω KUG_H KUG_V x * pinnedCellCurrentOfField M Cω F₁c F₂c x) := by
      rw [hKUF_e, hKUG_e]
      have hrew : (fun x =>
            (pinnedCellCurrentOfField M Cω BuF₁c BuF₂c x + (L : ℝ)⁻¹ * pinnedCellBondSum M Cω KUF_H KUF_V x) *
              pinnedCellCurrentOfField M Cω G₁c G₂c x +
            pinnedCellCurrentOfField M Cω F₁c F₂c x *
              (pinnedCellCurrentOfField M Cω BuG₁c BuG₂c x + (L : ℝ)⁻¹ * pinnedCellBondSum M Cω KUG_H KUG_V x)) =
          fun x =>
            ((pinnedCellCurrentOfField M Cω BuF₁c BuF₂c x * pinnedCellCurrentOfField M Cω G₁c G₂c x +
              (L : ℝ)⁻¹ * (pinnedCellBondSum M Cω KUF_H KUF_V x * pinnedCellCurrentOfField M Cω G₁c G₂c x)) +
             pinnedCellCurrentOfField M Cω F₁c F₂c x * pinnedCellCurrentOfField M Cω BuG₁c BuG₂c x) +
            (L : ℝ)⁻¹ * (pinnedCellBondSum M Cω KUG_H KUG_V x * pinnedCellCurrentOfField M Cω F₁c F₂c x) := funext fun _ => by ring
      rw [hrew,
        pinnedCellExpect_add_eq M Cω _ _ (((hcBuF.mul hcG).add (continuous_const.mul (hcKUF.mul hcG))).add (hcF.mul hcBuG))
          (continuous_const.mul (hcKUG.mul hcF)),
        pinnedCellExpect_add_eq M Cω _ _ ((hcBuF.mul hcG).add (continuous_const.mul (hcKUF.mul hcG))) (hcF.mul hcBuG),
        pinnedCellExpect_add_eq M Cω _ _ (hcBuF.mul hcG) (continuous_const.mul (hcKUF.mul hcG)),
        pinnedCellExpect_const_mul_eq, pinnedCellExpect_const_mul_eq]
    have h2 : pinnedCellExpect M Cω (fun x => pinnedCellCurrentOfField M Cω BuF₁c BuF₂c x +
          (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M Cω dSu₁c dSu₂c F₁c F₂c x) =
        pinnedCellExpect M Cω (pinnedCellCurrentOfField M Cω BuF₁c BuF₂c) +
        (L : ℝ)⁻¹ * pinnedCellExpect M Cω (pinnedCellBondSum M Cω KUF_H KUF_V) := by
      rw [hKUF_e, pinnedCellExpect_add_eq M Cω _ _ hcBuF (continuous_const.mul hcKUF), pinnedCellExpect_const_mul_eq]
    have h3 : pinnedCellExpect M Cω (fun x => pinnedCellCurrentOfField M Cω BuG₁c BuG₂c x +
          (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M Cω dSu₁c dSu₂c G₁c G₂c x) =
        pinnedCellExpect M Cω (pinnedCellCurrentOfField M Cω BuG₁c BuG₂c) +
        (L : ℝ)⁻¹ * pinnedCellExpect M Cω (pinnedCellBondSum M Cω KUG_H KUG_V) := by
      rw [hKUG_e, pinnedCellExpect_add_eq M Cω _ _ hcBuG (continuous_const.mul hcKUG), pinnedCellExpect_const_mul_eq]
    dsimp only; rw [h1, h2, h3]
  -- Collect `HasDerivAt` and bounds for each elementary factor along `ringRotFlow M v hv t ω_ring`!
  obtain ⟨dK', hdK', hbK'⟩ := abs_deriv_subcellBondSum_le M hβ hR hL C c v hv hmatch_v ω_ring hL8_nn hL8_v
    K'.1 K'.2 (by positivity) hK'_norm.1 hK'_norm.2
  obtain ⟨dK, hdK, hbK⟩ := abs_deriv_subcellBondSum_le M hβ hR hL C c v hv hmatch_v ω_ring hL8_nn hL8_v
    KH KV (mul_nonneg hNF_nn hNG_nn) hK_norm.1 hK_norm.2
  obtain ⟨dKUF, hdKUF, hbKUF⟩ := abs_deriv_subcellBondSum_le M hβ hR hL C c v hv hmatch_v ω_ring hL8_nn hL8_v
    KUF_H KUF_V (mul_nonneg hNU_nn hNF_nn) hKUF_norm.1 hKUF_norm.2
  obtain ⟨dKUG, hdKUG, hbKUG⟩ := abs_deriv_subcellBondSum_le M hβ hR hL C c v hv hmatch_v ω_ring hL8_nn hL8_v
    KUG_H KUG_V (mul_nonneg hNU_nn hNG_nn) hKUG_norm'.1 hKUG_norm'.2
  obtain ⟨dKXU, hdKXU, hbKXU⟩ := abs_deriv_subcellBondCurrentProd_le M hβ hR hL C c v dSu₁ dSu₂ hv hmatch_v ω_ring
    hL8_nn hL8_u hL8_Bvu hL8_v KH KV (mul_nonneg hNF_nn hNG_nn) hK_norm.1 hK_norm.2
  obtain ⟨dKUFG, hdKUFG, hbKUFG⟩ := abs_deriv_subcellBondCurrentProd_le M hβ hR hL C c v G₁ G₂ hv hmatch_v ω_ring
    hL8_nn hL8_G hL8_BvG hL8_v KUF_H KUF_V (mul_nonneg hNU_nn hNF_nn) hKUF_norm.1 hKUF_norm.2
  obtain ⟨dKUGF, hdKUGF, hbKUGF⟩ := abs_deriv_subcellBondCurrentProd_le M hβ hR hL C c v F₁ F₂ hv hmatch_v ω_ring
    hL8_nn hL8_F hL8_BvF hL8_v KUG_H KUG_V (mul_nonneg hNU_nn hNG_nn) hKUG_norm'.1 hKUG_norm'.2
  obtain ⟨dXF, hdXF, hbXF⟩ := abs_deriv_subcellCurrent_le M hβ hR hL C c v F₁ F₂ hv hmatch_v ω_ring
    hL8_nn hL8_F hL8_BvF hL8_v
  obtain ⟨dXG, hdXG, hbXG⟩ := abs_deriv_subcellCurrent_le M hβ hR hL C c v G₁ G₂ hv hmatch_v ω_ring
    hL8_nn hL8_G hL8_BvG hL8_v
  obtain ⟨dXU, hdXU, hbXU⟩ := abs_deriv_subcellCurrent_le M hβ hR hL C c v dSu₁ dSu₂ hv hmatch_v ω_ring
    hL8_nn hL8_u hL8_Bvu hL8_v
  obtain ⟨dXBuF, hdXBuF, hbXBuF⟩ := abs_deriv_subcellCurrent_le M hβ hR hL C c v BuF₁ BuF₂ hv hmatch_v ω_ring
    hL8_nn hL8_BuF hL8_BvBuF hL8_v
  obtain ⟨dXBuG, hdXBuG, hbXBuG⟩ := abs_deriv_subcellCurrent_le M hβ hR hL C c v BuG₁ BuG₂ hv hmatch_v ω_ring
    hL8_nn hL8_BuG hL8_BvBuG hL8_v
  obtain ⟨dXBuFG, hdXBuFG, hbXBuFG⟩ := abs_deriv_subcellCurrentProd2_le M hβ hR hL C c v BuF₁ BuF₂ G₁ G₂ hv hmatch_v ω_ring
    hL8_nn hL8_BuF hL8_G hL8_BvBuF hL8_BvG hL8_v
  obtain ⟨dXFBG, hdXFBG, hbXFBG⟩ := abs_deriv_subcellCurrentProd2_le M hβ hR hL C c v F₁ F₂ BuG₁ BuG₂ hv hmatch_v ω_ring
    hL8_nn hL8_F hL8_BuG hL8_BvF hL8_BvBuG hL8_v
  obtain ⟨dXFG, hdXFG, hbXFG⟩ := abs_deriv_subcellCurrentProd2_le M hβ hR hL C c v F₁ F₂ G₁ G₂ hv hmatch_v ω_ring
    hL8_nn hL8_F hL8_G hL8_BvF hL8_BvG hL8_v
  obtain ⟨dXFU, hdXFU, hbXFU⟩ := abs_deriv_subcellCurrentProd2_le M hβ hR hL C c v F₁ F₂ dSu₁ dSu₂ hv hmatch_v ω_ring
    hL8_nn hL8_F hL8_u hL8_BvF hL8_Bvu hL8_v
  obtain ⟨dXGU, hdXGU, hbXGU⟩ := abs_deriv_subcellCurrentProd2_le M hβ hR hL C c v G₁ G₂ dSu₁ dSu₂ hv hmatch_v ω_ring
    hL8_nn hL8_G hL8_u hL8_BvG hL8_Bvu hL8_v
  obtain ⟨dXFGU, hdXFGU, hbXFGU⟩ := abs_deriv_subcellCurrentProd3_le M hβ hR hL C c v F₁ F₂ G₁ G₂ dSu₁ dSu₂ hv hmatch_v ω_ring
    hL8_nn hL8_F hL8_G hL8_u hL8_BvF hL8_BvG hL8_Bvu hL8_v
  -- Combine all `HasDerivAt` via sum/diff/product rules!
  have hd_part1 := hdK'.fun_sub ((hdKXU.fun_sub (hdK.fun_mul hdXU)).const_mul (L : ℝ)⁻¹)
  have hd_part2 := (((hdXBuFG.fun_add (hdKUFG.const_mul (L : ℝ)⁻¹)).fun_add hdXFBG).fun_add (hdKUGF.const_mul (L : ℝ)⁻¹)).fun_sub
    ((hdXFGU.fun_sub (hdXFG.fun_mul hdXU)).const_mul (L : ℝ)⁻¹)
  have hd_left := ((hdXBuF.fun_add (hdKUF.const_mul (L : ℝ)⁻¹)).fun_sub ((hdXFU.fun_sub (hdXF.fun_mul hdXU)).const_mul (L : ℝ)⁻¹)).fun_mul hdXG
  have hd_right := hdXF.fun_mul ((hdXBuG.fun_add (hdKUG.const_mul (L : ℝ)⁻¹)).fun_sub ((hdXGU.fun_sub (hdXG.fun_mul hdXU)).const_mul (L : ℝ)⁻¹))
  have hd_tot := (hd_part1.fun_sub hd_part2).fun_add (hd_left.fun_add hd_right)
  have hfun_D2 : (fun t : ℝ => ringDeriv M u hu (fun ω' =>
        pinnedCellFieldHessianBilin M (restrictSubcell C ω' c) F₁c F₂c G₁c G₂c) (ringRotFlow M v hv t ω_ring)) =
      fun t =>
        let Cω := restrictSubcell C (ringRotFlow M v hv t ω_ring) c
        let XFω := pinnedCellCurrentOfField M Cω F₁c F₂c
        let XGω := pinnedCellCurrentOfField M Cω G₁c G₂c
        let XUω := pinnedCellCurrentOfField M Cω dSu₁c dSu₂c
        let XBuFω := pinnedCellCurrentOfField M Cω BuF₁c BuF₂c
        let XBuGω := pinnedCellCurrentOfField M Cω BuG₁c BuG₂c
        (pinnedCellExpect M Cω (pinnedCellBondSum M Cω K'.1 K'.2) -
          (L : ℝ)⁻¹ * (pinnedCellExpect M Cω (fun x => pinnedCellBondSum M Cω KH KV x * XUω x) -
            pinnedCellExpect M Cω (pinnedCellBondSum M Cω KH KV) * pinnedCellExpect M Cω XUω)) -
        ((pinnedCellExpect M Cω (fun x => XBuFω x * XGω x) +
          (L : ℝ)⁻¹ * pinnedCellExpect M Cω (fun x => pinnedCellBondSum M Cω KUF_H KUF_V x * XGω x) +
          pinnedCellExpect M Cω (fun x => XFω x * XBuGω x) +
          (L : ℝ)⁻¹ * pinnedCellExpect M Cω (fun x => pinnedCellBondSum M Cω KUG_H KUG_V x * XFω x)) -
          (L : ℝ)⁻¹ * (pinnedCellExpect M Cω (fun x => (XFω x * XGω x) * XUω x) -
            pinnedCellExpect M Cω (fun x => XFω x * XGω x) * pinnedCellExpect M Cω XUω)) +
        (((pinnedCellExpect M Cω XBuFω + (L : ℝ)⁻¹ * pinnedCellExpect M Cω (pinnedCellBondSum M Cω KUF_H KUF_V)) -
          (L : ℝ)⁻¹ * (pinnedCellExpect M Cω (fun x => XFω x * XUω x) -
            pinnedCellExpect M Cω XFω * pinnedCellExpect M Cω XUω)) * pinnedCellExpect M Cω XGω +
         pinnedCellExpect M Cω XFω * ((pinnedCellExpect M Cω XBuGω +
          (L : ℝ)⁻¹ * pinnedCellExpect M Cω (pinnedCellBondSum M Cω KUG_H KUG_V)) -
          (L : ℝ)⁻¹ * (pinnedCellExpect M Cω (fun x => XGω x * XUω x) -
            pinnedCellExpect M Cω XGω * pinnedCellExpect M Cω XUω))) :=
    funext fun t => hD1_eq (ringRotFlow M v hv t ω_ring)
  have hD2_val := hd_tot.deriv
  dsimp only
  have hD2_outer : ringDeriv M v hv (ringDeriv M u hu (fun ω' =>
      pinnedCellFieldHessianBilin M (restrictSubcell C ω' c) F₁c F₂c G₁c G₂c)) ω_ring =
      deriv (fun t : ℝ => ringDeriv M u hu (fun ω' =>
        pinnedCellFieldHessianBilin M (restrictSubcell C ω' c) F₁c F₂c G₁c G₂c)
        (ringRotFlow M v hv t ω_ring)) 0 := rfl
  rw [hD2_outer, hfun_D2, hD2_val]; simp only [ringRotFlow_zero]
  -- Undifferentiated expectation bounds at `C₀`
  have hEK : |pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ KH KV)| ≤ M_sc * NF * NG := by
    have ha := abs_pinnedCellExpect_prod1_le M C₀ _ (continuous_pinnedCellBondSum_ext M C₀ KH KV)
      (pinnedCellExpect_const_bound_pow8 M C₀ _ (continuous_pinnedCellBondSum_ext M C₀ KH KV) (by positivity)
        (fun ω => abs_pinnedCellBondSum_le M hβ hR C₀ KH KV (NF * NG) (mul_nonneg hNF_nn hNG_nn) hK_norm.1 hK_norm.2 ω))
    have hb := mul_le_mul_of_nonneg_right (show B_sc ≤ M_sc by linarith only [hL8_nn]) (mul_nonneg hNF_nn hNG_nn)
    linarith only [ha, hb]
  have hEKUF : |pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ KUF_H KUF_V)| ≤ M_sc * NU * NF := by
    have ha := abs_pinnedCellExpect_prod1_le M C₀ _ (continuous_pinnedCellBondSum_ext M C₀ KUF_H KUF_V)
      (pinnedCellExpect_const_bound_pow8 M C₀ _ (continuous_pinnedCellBondSum_ext M C₀ KUF_H KUF_V) (by positivity)
        (fun ω => abs_pinnedCellBondSum_le M hβ hR C₀ KUF_H KUF_V (NU * NF) (mul_nonneg hNU_nn hNF_nn) hKUF_norm.1 hKUF_norm.2 ω))
    have hb := mul_le_mul_of_nonneg_right (show B_sc ≤ M_sc by linarith only [hL8_nn]) (mul_nonneg hNU_nn hNF_nn)
    linarith only [ha, hb]
  have hEKUG : |pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ KUG_H KUG_V)| ≤ M_sc * NU * NG := by
    have ha := abs_pinnedCellExpect_prod1_le M C₀ _ (continuous_pinnedCellBondSum_ext M C₀ KUG_H KUG_V)
      (pinnedCellExpect_const_bound_pow8 M C₀ _ (continuous_pinnedCellBondSum_ext M C₀ KUG_H KUG_V) (by positivity)
        (fun ω => abs_pinnedCellBondSum_le M hβ hR C₀ KUG_H KUG_V (NU * NG) (mul_nonneg hNU_nn hNG_nn) hKUG_norm'.1 hKUG_norm'.2 ω))
    have hb := mul_le_mul_of_nonneg_right (show B_sc ≤ M_sc by linarith only [hL8_nn]) (mul_nonneg hNU_nn hNG_nn)
    linarith only [ha, hb]
  have hEXF : |pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ F₁c F₂c)| ≤ M_sc * NF :=
    le_trans (abs_pinnedCellExpect_prod1_le M C₀ _ (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hL8_F)
      (mul_le_mul_of_nonneg_right (by linarith only [hB_nn]) hNF_nn)
  have hEXG : |pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ G₁c G₂c)| ≤ M_sc * NG :=
    le_trans (abs_pinnedCellExpect_prod1_le M C₀ _ (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hL8_G)
      (mul_le_mul_of_nonneg_right (by linarith only [hB_nn]) hNG_nn)
  have hEXU : |pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c)| ≤ M_sc * NU :=
    le_trans (abs_pinnedCellExpect_prod1_le M C₀ _ (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hL8_u)
      (mul_le_mul_of_nonneg_right (by linarith only [hB_nn]) hNU_nn)
  have hEXBuF : |pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c)| ≤ 4 * M_sc * NF * U := by
    have ha := abs_pinnedCellExpect_prod1_le M C₀ _ (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hL8_BuF
    have hb := mul_le_mul (show L8 ≤ M_sc by linarith only [hB_nn]) hBuF_norm (staggeredCellC1Norm_nonneg R _ _) hM_nn
    linarith only [ha, hb]
  have hEXBuG : |pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ BuG₁c BuG₂c)| ≤ 4 * M_sc * NG * U := by
    have ha := abs_pinnedCellExpect_prod1_le M C₀ _ (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hL8_BuG
    have hb := mul_le_mul (show L8 ≤ M_sc by linarith only [hB_nn]) hBuG_norm (staggeredCellC1Norm_nonneg R _ _) hM_nn
    linarith only [ha, hb]
  have hEXFG : |pinnedCellExpect M C₀ (fun x => pinnedCellCurrentOfField M C₀ F₁c F₂c x *
      pinnedCellCurrentOfField M C₀ G₁c G₂c x)| ≤ M_sc ^ 2 * NF * NG := by
    have ha := abs_pinnedCellExpect_prod2_le M C₀ _ _ (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hL8_F hL8_G
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL8_nn (show L8 ≤ M_sc by linarith only [hB_nn]) 2) (mul_nonneg hNF_nn hNG_nn)
    linarith only [ha, hb, show L8 * NF * (L8 * NG) = L8 ^ 2 * (NF * NG) by ring]
  have hEXFU : |pinnedCellExpect M C₀ (fun x => pinnedCellCurrentOfField M C₀ F₁c F₂c x *
      pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c x)| ≤ M_sc ^ 2 * NF * NU := by
    have ha := abs_pinnedCellExpect_prod2_le M C₀ _ _ (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hL8_F hL8_u
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL8_nn (show L8 ≤ M_sc by linarith only [hB_nn]) 2) (mul_nonneg hNF_nn hNU_nn)
    linarith only [ha, hb, show L8 * NF * (L8 * NU) = L8 ^ 2 * (NF * NU) by ring]
  have hEXGU : |pinnedCellExpect M C₀ (fun x => pinnedCellCurrentOfField M C₀ G₁c G₂c x *
      pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c x)| ≤ M_sc ^ 2 * NG * NU := by
    have ha := abs_pinnedCellExpect_prod2_le M C₀ _ _ (continuous_pinnedCellCurrentOfField_ext M C₀ _ _)
      (continuous_pinnedCellCurrentOfField_ext M C₀ _ _) hL8_G hL8_u
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL8_nn (show L8 ≤ M_sc by linarith only [hB_nn]) 2) (mul_nonneg hNG_nn hNU_nn)
    linarith only [ha, hb, show L8 * NG * (L8 * NU) = L8 ^ 2 * (NG * NU) by ring]
  -- Delegate pure-real combination to `r2_combine_abs` (zero Matrix/PinnedCellData unfolding!)
  have hbXBuF' : |dXBuF| ≤ 5 * M_sc * (1 + M_sc) * (4 * NF * (Uu + Gu)) * V :=
    le_trans hbXBuF (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBuF_norm (by positivity)) hV_nn)
  have hbXBuG' : |dXBuG| ≤ 5 * M_sc * (1 + M_sc) * (4 * NG * (Uu + Gu)) * V :=
    le_trans hbXBuG (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBuG_norm (by positivity)) hV_nn)
  have hbXBuFG' : |dXBuFG| ≤ 10 * M_sc ^ 2 * (1 + M_sc) * (4 * NF * (Uu + Gu)) * NG * V :=
    le_trans hbXBuFG (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hBuF_norm (by positivity)) hNG_nn) hV_nn)
  have hbXFBG' : |dXFBG| ≤ 10 * M_sc ^ 2 * (1 + M_sc) * NF * (4 * NG * (Uu + Gu)) * V :=
    le_trans hbXFBG (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBuG_norm (by positivity)) hV_nn)
  exact r2_combine_abs M_sc NF NG NU Uu Gu V (L : ℝ)⁻¹
    hM_nn hNF_nn hNG_nn hNU_nn hUu_nn hGu_nn hV_nn (inv_nonneg.mpr (Nat.cast_nonneg L)) rfl
    dK' dK dKUF dKUG dKXU dKUFG dKUGF dXF dXG dXU dXBuF dXBuG dXBuFG dXFBG dXFG dXFU dXGU dXFGU
    (pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ KH KV))
    (pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ KUF_H KUF_V))
    (pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ KUG_H KUG_V))
    (pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ F₁c F₂c))
    (pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ G₁c G₂c))
    (pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c))
    (pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c))
    (pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ BuG₁c BuG₂c))
    (pinnedCellExpect M C₀ (fun x => pinnedCellCurrentOfField M C₀ F₁c F₂c x * pinnedCellCurrentOfField M C₀ G₁c G₂c x))
    (pinnedCellExpect M C₀ (fun x => pinnedCellCurrentOfField M C₀ F₁c F₂c x * pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c x))
    (pinnedCellExpect M C₀ (fun x => pinnedCellCurrentOfField M C₀ G₁c G₂c x * pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c x))
    hbK' hbK hbKUF hbKUG hbKXU hbKUFG hbKUGF hbXF hbXG hbXU hbXBuF' hbXBuG' hbXBuFG' hbXFBG' hbXFG hbXFU hbXGU hbXFGU
    hEK hEKUF hEKUG hEXF hEXG hEXU hEXBuF hEXBuG hEXFG hEXFU hEXGU

end PCMMassGap
