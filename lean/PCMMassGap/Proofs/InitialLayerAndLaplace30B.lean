-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SimpleModelBasis
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Complex.ExponentialBounds
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.GroupObservationKernel
public import PCMMassGap.Proofs.ExpChordAsymptotic
public import PCMMassGap.Proofs.LieHaarDensity
public import PCMMassGap.Proofs.TorusZMatchingBridge
public import PCMMassGap.Proofs.WindowResolvent30B
public import PCMMassGap.Proofs.UnnormalizedLayerMatching30B
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3–4 Initial `h = 0` Layer, Single-Site `obsZ` Laplace Expansion, Block Schur Complement & Anchor BCH

Pure Lean deductions for Sections 3 and 4 (`v1.tex §3:1280–1286, §4:1445–1490`) with ZERO extra axioms:
1. **Coarse `h = 0` Initial Energy Split & Bad-Edge Factor (distinct from the printed mandatory
   cover of `v1.tex:874–882, 1280–1286`):**
   - `initRetainedEnergy M m t V` and `initRetainedCover M m t β V`, proved measurable and
     establishing the literal coarse split identities (`init_weight_eq_torusBoltzmann`,
     `initRetainedEnergy_lower` with `d0 = 1/2`, `initRetainedCover_bounds`,
     `init_small_ball_cover_one_and_energy_le`, and `initEdgeExcess_large_gradient_reserve` for
     `r ≥ 2 t`). Note: for `r = t + 1/β`, this coarse split only yields `exp(-2/β) → 1` at four
     incident bonds; the printed mandatory cover of `v1.tex:874–882, 1280–1286` requires the
     separate `d₀ < c₀ / 16` / `ℓ₀ = √(1 - c₀) Id` energy with deleted good-row accounting.
2. **Exact Single-Site `obsZ M β` Large-`β` Laplace Expansion (`v1.tex:1445, 1489`):**
   - `obsZ_large_beta_asymp`: applies `GeneralLaplaceWickGreenFacts.laplace_unique_min_first_correction`
     directly to `(M.G, M.haarProb)` via `exists_local_exp_haar_chart`,
     `exp_chord_fourth_order_uniform_ball`, and `haar_jacobian_fourth_order_uniform_ball`,
     proving `log (obsZ M β) = c_obs - (d / 2) log β + A_obs / β + o(β⁻¹)`.
   - `obsZ_shifted_large_beta_asymp`: exact shifted-coupling asymptotic for `log (obsZ M (β + B_h))`
     with `β⁻¹` coefficient `A_obs - (d / 2) B_h` (strictly per-site volume-proportional).
3. **Exact Finite-Dimensional Block Schur Complement & Log-Det Splitting (`v1.tex:1460–1488`):**
   - `schur_complement_quad_eq`: exact quadratic square completion
     `⟨u, A u⟩ + 2 ⟨u, B v⟩ + ⟨v, D v⟩ = ⟨u - P v, A (u - P v)⟩ + ⟨v, S v⟩` with `P = -A⁻¹ B`
     and `S = D - Bᵀ A⁻¹ B`.
   - `schur_complement_block_det_and_logdet`: exact `det (fromBlocks A B Bᵀ D) = A.det * S.det`
     and `log det = log det A + log det S` for symmetric positive-definite `A` and `S`.
4. **Exact Anchor-Recentering Second-Order Skew-Hermitian BCH (`v1.tex:1480–1484`):**
   - `anchor_recenter_second_order_skew_part`: skew-Hermitian part of the degree-2 expansion of
     `exp(t X) exp(-t Y)` equals `t (X - Y) - (t² / 2) [X, Y]` identically.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology ENNReal
open MeasureTheory

/-! ### 1. Exact `h = 0` Initial Retained Kinetic Energy & Bad-Edge Cover (`v1.tex:1280–1286`) -/

/-- Smooth-at-cutoff `C¹` capped edge kinetic energy `r²` for `r ≤ t`, `2 t r - t²` for `r > t`. -/
noncomputable def initEdgeEnergy (t r : ℝ) : ℝ :=
  if r ≤ t then r ^ 2 else 2 * t * r - t ^ 2

/-- Nonnegative bad-edge excess `(r - t)²` for `r > t`, `0` for `r ≤ t` (`r² = initEdgeEnergy + initEdgeExcess`). -/
noncomputable def initEdgeExcess (t r : ℝ) : ℝ :=
  if r ≤ t then 0 else (r - t) ^ 2

public lemma initEdgeEnergy_add_excess (t r : ℝ) :
    initEdgeEnergy t r + initEdgeExcess t r = r ^ 2 := by
  unfold initEdgeEnergy initEdgeExcess
  split_ifs <;> ring

public lemma initEdgeEnergy_ge_min {t r : ℝ} (ht : 0 ≤ t) :
    min (r ^ 2) (t * r) ≤ initEdgeEnergy t r := by
  unfold initEdgeEnergy
  split_ifs with hrt
  · exact min_le_left _ _
  · push Not at hrt
    have h1 : t * r ≤ 2 * t * r - t ^ 2 := by nlinarith
    exact le_trans (min_le_right _ _) h1

public lemma initEdgeExcess_nonneg (t r : ℝ) : 0 ≤ initEdgeExcess t r := by
  unfold initEdgeExcess
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

/-- Exact bad-edge large-gradient reserve (`v1.tex:1280–1286`): for `r ≥ 2 t ≥ 0`,
`initEdgeExcess t r ≥ r² / 4`. -/
public lemma initEdgeExcess_large_gradient_reserve {t r : ℝ} (ht : 0 ≤ t) (hr : 2 * t ≤ r) :
    r ^ 2 / 4 ≤ initEdgeExcess t r := by
  unfold initEdgeExcess
  split_ifs with hrt
  · have hr0 : r = 0 := by linarith
    rw [hr0]; norm_num
  · nlinarith

/-- Concrete `h = 0` initial retained kinetic energy `E_{0, t}(V)` on `TorusConfig M m`. -/
noncomputable def initRetainedEnergy (M : PCMGroupRep) (m : ℕ) [NeZero m] (t : ℝ)
    (V : TorusConfig M m) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : TorusSite m,
    (initEdgeEnergy t (torusEdgeChord M V x (stepX m)) +
     initEdgeEnergy t (torusEdgeChord M V x (stepY m)))

/-- Concrete `h = 0` initial bad-edge cover factor `Ξ_{0, t, β}(V)` on `TorusConfig M m`. -/
noncomputable def initRetainedCover (M : PCMGroupRep) (m : ℕ) [NeZero m] (t β : ℝ)
    (V : TorusConfig M m) : ℝ :=
  Real.exp (-(β / 2) * ∑ x : TorusSite m,
    (initEdgeExcess t (torusEdgeChord M V x (stepX m)) +
     initEdgeExcess t (torusEdgeChord M V x (stepY m))))

private lemma continuous_frobNormSq_init {N : ℕ} :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => frobNormSq A) := by
  unfold frobNormSq frobInner
  have hct : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => Aᴴ) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  have htr : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A.trace) := by
    unfold Matrix.trace Matrix.diag
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
  exact Complex.continuous_re.comp (htr.comp (hct.matrix_mul continuous_id))

private lemma measurable_torusEdgeChord_init (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (x st : TorusSite m) :
    Measurable (fun V : TorusConfig M m => torusEdgeChord M V x st) := by
  unfold torusEdgeChord PCMGroupRep.chordDist
  exact (Real.continuous_sqrt.comp (continuous_frobNormSq_init.comp
    ((M.ρ_continuous.comp (continuous_apply x)).sub
      (M.ρ_continuous.comp (continuous_apply (x + st)))))).measurable

public lemma initRetainedEnergy_meas (M : PCMGroupRep) (m : ℕ) [NeZero m] (t : ℝ) :
    Measurable (initRetainedEnergy M m t) := by
  have hm_edge : Measurable (initEdgeEnergy t) := by
    unfold initEdgeEnergy
    exact Measurable.ite (measurableSet_Iic : MeasurableSet {r : ℝ | r ≤ t})
      (measurable_id.pow_const 2) ((measurable_const.mul measurable_id).sub measurable_const)
  unfold initRetainedEnergy
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun x _ =>
    (hm_edge.comp (measurable_torusEdgeChord_init M m x (stepX m))).add
      (hm_edge.comp (measurable_torusEdgeChord_init M m x (stepY m))))

public lemma initRetainedCover_meas (M : PCMGroupRep) (m : ℕ) [NeZero m] (t β : ℝ) :
    Measurable (initRetainedCover M m t β) := by
  have hm_exc : Measurable (initEdgeExcess t) := by
    unfold initEdgeExcess
    exact Measurable.ite (measurableSet_Iic : MeasurableSet {r : ℝ | r ≤ t})
      measurable_const ((measurable_id.sub measurable_const).pow_const 2)
  unfold initRetainedCover
  exact Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum Finset.univ fun x _ =>
    (hm_exc.comp (measurable_torusEdgeChord_init M m x (stepX m))).add
      (hm_exc.comp (measurable_torusEdgeChord_init M m x (stepY m)))))

/-- Exact `h = 0` weight identity (`BlockClosureExternalInputs.initial_weight_eq`):
`exp(-β E_{0, t}(V) - 0) * Ξ_{0, t, β}(V) = torusBoltzmannWeight M m β V` identically! -/
public theorem init_weight_eq_torusBoltzmann (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (t β : ℝ) (V : TorusConfig M m) :
    retainedDensityWeight β (initRetainedEnergy M m t) (fun _ => 0)
      (initRetainedCover M m t β) V = torusBoltzmannWeight M m β V := by
  unfold retainedDensityWeight initRetainedEnergy initRetainedCover torusBoltzmannWeight
    torusSqChordEnergy
  rw [sub_zero, ← Real.exp_add]
  congr 1
  have hsum :
      (∑ x : TorusSite m, (initEdgeEnergy t (torusEdgeChord M V x (stepX m)) +
          initEdgeEnergy t (torusEdgeChord M V x (stepY m)))) +
      (∑ x : TorusSite m, (initEdgeExcess t (torusEdgeChord M V x (stepX m)) +
          initEdgeExcess t (torusEdgeChord M V x (stepY m)))) =
      ∑ x : TorusSite m,
        (torusEdgeChord M V x (stepX m) ^ 2 + torusEdgeChord M V x (stepY m) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := initEdgeEnergy_add_excess t (torusEdgeChord M V x (stepX m))
    have hy := initEdgeEnergy_add_excess t (torusEdgeChord M V x (stepY m))
    linarith
  have hmul := congrArg (fun z => -(β / 2) * z) hsum
  linarith

/-- Exact `h = 0` kinetic lower bound (`d0 = 1/2 > 0`, `BlockClosureExternalInputs.energy_lower`). -/
public theorem initRetainedEnergy_lower (M : PCMGroupRep) (m : ℕ) [NeZero m]
    {t : ℝ} (ht : 0 ≤ t) (V : TorusConfig M m) :
    (1 / 2 : ℝ) * torusCappedChordSum M t V ≤ initRetainedEnergy M m t V := by
  unfold torusCappedChordSum initRetainedEnergy
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
  exact add_le_add (initEdgeEnergy_ge_min ht) (initEdgeEnergy_ge_min ht)

/-- Nonnegativity and upper cap `≤ 1` (`CXi = 0`) for `initRetainedCover` whenever `0 ≤ β`. -/
public theorem initRetainedCover_bounds (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (t β : ℝ) (hβ : 0 ≤ β) (V : TorusConfig M m) :
    0 ≤ initRetainedCover M m t β V ∧ initRetainedCover M m t β V ≤ 1 := by
  unfold initRetainedCover
  refine ⟨(Real.exp_pos _).le, ?_⟩
  rw [Real.exp_le_one_iff]
  have hsum_nn : 0 ≤ ∑ x : TorusSite m,
      (initEdgeExcess t (torusEdgeChord M V x (stepX m)) +
       initEdgeExcess t (torusEdgeChord M V x (stepY m))) :=
    Finset.sum_nonneg fun _ _ => add_nonneg (initEdgeExcess_nonneg _ _) (initEdgeExcess_nonneg _ _)
  nlinarith

/-- Exact `h = 0` small-ball cover-one and kinetic upper bound (`CE = 4`,
`BlockClosureExternalInputs.small_ball_cover_one`): for `H ≥ 8`, `P ≥ 2`, and
`torusMaxDistId M V ≤ H ^ (-(1/2))`, every edge chord is `≤ 2 H^{-1/2} ≤ terminalCutoff P H`,
so `initRetainedCover = 1` AND `initRetainedEnergy ≤ 4 * m² / H`! -/
public theorem init_small_ball_cover_one_and_energy_le (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (P H β : ℝ) (hP : 2 ≤ P) (hH : 8 ≤ H) (V : TorusConfig M m)
    (hsmall : torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ))) :
    initRetainedCover M m (terminalCutoff P H) β V = 1 ∧
    initRetainedEnergy M m (terminalCutoff P H) V ≤ 4 * (m : ℝ) ^ 2 / H := by
  have hH_pos : 0 < H := by linarith
  -- Prove `2 ≤ (Real.log H) ^ P` from `8 ≤ H` (`exp 2 < 8` since `e < 2.72`, `2.72² = 7.3984 < 8`)
  have hlogH_ge2 : 2 ≤ Real.log H := by
    have hexp2 : Real.exp 2 ≤ 8 := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [hsq]
      nlinarith [Real.exp_pos 1]
    have h1 : Real.exp 2 ≤ H := le_trans hexp2 hH
    have h2 := Real.log_le_log (Real.exp_pos 2) h1
    rwa [Real.log_exp] at h2
  have hlogP_ge2 : 2 ≤ (Real.log H) ^ P := by
    have h1 : (Real.log H) ^ (2 : ℝ) ≤ (Real.log H) ^ P :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hP
    have h2 : (Real.log H) ^ (2 : ℝ) = (Real.log H) ^ 2 := Real.rpow_two (Real.log H)
    have hsq : 4 ≤ (Real.log H) ^ 2 := by nlinarith
    rw [h2] at h1
    linarith
  have h2le_t : 2 * H ^ (-(1 / 2 : ℝ)) ≤ terminalCutoff P H := by
    unfold terminalCutoff
    have hrpow_nn : 0 ≤ H ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hH_pos.le _
    nlinarith
  -- Bound every edge chord by `2 H ^ (-(1/2))` via the Frobenius triangle inequality
  have hfrob_tri : ∀ (A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      Real.sqrt (frobNormSq (A - B)) ≤ Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) := by
    intro A B
    have hcs_sq : (frobInner A B) ^ 2 ≤ frobNormSq A * frobNormSq B := by
      have hquad : ∀ s : ℝ, 0 ≤ frobNormSq A * s ^ 2 - 2 * frobInner A B * s + frobNormSq B := by
        intro s
        have hnn : 0 ≤ frobNormSq ((s : ℂ) • A - B) := by
          unfold frobNormSq frobInner Matrix.trace Matrix.diag
          rw [Complex.re_sum]
          refine Finset.sum_nonneg fun i _ => ?_
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
          refine Finset.sum_nonneg fun j _ => ?_
          rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
          nlinarith [sq_nonneg (((s : ℂ) • A - B) j i).re, sq_nonneg (((s : ℂ) • A - B) j i).im]
        have hexp : frobNormSq ((s : ℂ) • A - B) =
            frobNormSq A * s ^ 2 - 2 * frobInner A B * s + frobNormSq B := by
          unfold frobNormSq frobInner
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
            Complex.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
            Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
            Complex.sub_re, Complex.sub_re, Complex.sub_re,
            Complex.mul_re, Complex.mul_re, Complex.mul_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im]
          have hsym : ((Bᴴ * A).trace).re = ((Aᴴ * B).trace).re := by
            have hct := Matrix.trace_conjTranspose (Aᴴ * B)
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hct
            simpa [Complex.star_def, Complex.conj_re] using congrArg Complex.re hct
          rw [hsym]; ring
        linarith
      by_cases hA0 : frobNormSq A = 0
      · have h0 : ∀ s : ℝ, 0 ≤ -2 * frobInner A B * s + frobNormSq B := fun s => by
          have := hquad s; rw [hA0] at this; linarith
        have hib0 : frobInner A B = 0 := by
          by_contra hne
          have := h0 ((frobNormSq B + 1) / (2 * frobInner A B))
          have hcancel : 2 * frobInner A B * ((frobNormSq B + 1) / (2 * frobInner A B)) =
              frobNormSq B + 1 := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)
          linarith
        rw [hib0, hA0]; norm_num
      · have hA_nn : 0 ≤ frobNormSq A := by
          have := hquad 1; have hnn : 0 ≤ frobNormSq A := by
            unfold frobNormSq frobInner Matrix.trace Matrix.diag; rw [Complex.re_sum]
            refine Finset.sum_nonneg fun i _ => ?_
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
            refine Finset.sum_nonneg fun j _ => ?_
            rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
            nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im]
          exact hnn
        have hA_pos : 0 < frobNormSq A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hs := hquad (frobInner A B / frobNormSq A)
        have hrew : frobNormSq A * (frobInner A B / frobNormSq A) ^ 2 -
            2 * frobInner A B * (frobInner A B / frobNormSq A) + frobNormSq B =
            (frobNormSq A * frobNormSq B - frobInner A B ^ 2) / frobNormSq A := by
          field_simp [hA_pos.ne']; ring
        rw [hrew, div_nonneg_iff] at hs
        rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith
    have hexp_sub : frobNormSq (A - B) = frobNormSq A - 2 * frobInner A B + frobNormSq B := by
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        Complex.sub_re, Complex.sub_re, Complex.sub_re]
      have hsym : ((Bᴴ * A).trace).re = ((Aᴴ * B).trace).re := by
        have hct := Matrix.trace_conjTranspose (Aᴴ * B)
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hct
        simpa [Complex.star_def, Complex.conj_re] using congrArg Complex.re hct
      rw [hsym]; ring
    have hA_nn : 0 ≤ frobNormSq A := by
      unfold frobNormSq frobInner Matrix.trace Matrix.diag; rw [Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im]
    have hB_nn : 0 ≤ frobNormSq B := by
      unfold frobNormSq frobInner Matrix.trace Matrix.diag; rw [Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (B j i).re, sq_nonneg (B j i).im]
    have hneg_ib : -frobInner A B ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
      have h1 : |frobInner A B| ≤ Real.sqrt (frobNormSq A * frobNormSq B) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs_sq
      rw [Real.sqrt_mul hA_nn] at h1
      linarith [(abs_le.mp h1).1]
    have hsq_le : frobNormSq (A - B) ≤ (Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B)) ^ 2 := by
      rw [hexp_sub, add_sq, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
      linarith
    have hroot := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hroot
  have hedge_le : ∀ x st : TorusSite m,
      torusEdgeChord M V x st ≤ 2 * H ^ (-(1 / 2 : ℝ)) := by
    intro x st
    have hx : M.chordDist (V x) 1 ≤ H ^ (-(1 / 2 : ℝ)) :=
      (Finset.le_sup' (f := fun z : TorusSite m => M.chordDist (V z) 1) (Finset.mem_univ x)).trans hsmall
    have hy : M.chordDist (V (x + st)) 1 ≤ H ^ (-(1 / 2 : ℝ)) :=
      (Finset.le_sup' (f := fun z : TorusSite m => M.chordDist (V z) 1) (Finset.mem_univ (x + st))).trans hsmall
    have htri : M.chordDist (V x) (V (x + st)) ≤ M.chordDist (V x) 1 + M.chordDist (V (x + st)) 1 := by
      unfold PCMGroupRep.chordDist
      have heq : M.ρ (V x) - M.ρ (V (x + st)) = (M.ρ (V x) - M.ρ 1) - (M.ρ (V (x + st)) - M.ρ 1) := by
        abel
      rw [heq]
      exact hfrob_tri (M.ρ (V x) - M.ρ 1) (M.ρ (V (x + st)) - M.ρ 1)
    unfold torusEdgeChord
    linarith
  have hedge_le_t : ∀ x st : TorusSite m, torusEdgeChord M V x st ≤ terminalCutoff P H :=
    fun x st => (hedge_le x st).trans h2le_t
  constructor
  · unfold initRetainedCover
    have hsum0 : ∑ x : TorusSite m,
        (initEdgeExcess (terminalCutoff P H) (torusEdgeChord M V x (stepX m)) +
         initEdgeExcess (terminalCutoff P H) (torusEdgeChord M V x (stepY m))) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      unfold initEdgeExcess
      simp [hedge_le_t x (stepX m), hedge_le_t x (stepY m)]
    rw [hsum0, mul_zero, Real.exp_zero]
  · unfold initRetainedEnergy
    have hrpow_sq : (H ^ (-(1 / 2 : ℝ))) ^ 2 = H⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]
      have hexp : -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one]
    have hterm : ∀ x : TorusSite m,
        initEdgeEnergy (terminalCutoff P H) (torusEdgeChord M V x (stepX m)) +
        initEdgeEnergy (terminalCutoff P H) (torusEdgeChord M V x (stepY m)) ≤ 8 * H⁻¹ := by
      intro x
      unfold initEdgeEnergy
      simp only [hedge_le_t x (stepX m), hedge_le_t x (stepY m), ↓reduceIte]
      have h1 : torusEdgeChord M V x (stepX m) ^ 2 ≤ (2 * H ^ (-(1 / 2 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (hedge_le x (stepX m)) 2
      have h2 : torusEdgeChord M V x (stepY m) ^ 2 ≤ (2 * H ^ (-(1 / 2 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (hedge_le x (stepY m)) 2
      have hsq4 : (2 * H ^ (-(1 / 2 : ℝ))) ^ 2 = 4 * H⁻¹ := by rw [mul_pow, hrpow_sq]; ring
      linarith
    have hcard : (Fintype.card (TorusSite m) : ℝ) = (m : ℝ) ^ 2 := by
      simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
    calc (1 / 2 : ℝ) * ∑ x : TorusSite m,
            (initEdgeEnergy (terminalCutoff P H) (torusEdgeChord M V x (stepX m)) +
             initEdgeEnergy (terminalCutoff P H) (torusEdgeChord M V x (stepY m)))
        ≤ (1 / 2 : ℝ) * ∑ _x : TorusSite m, (8 * H⁻¹) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hterm x) (by norm_num)
      _ = (1 / 2 : ℝ) * ((m : ℝ) ^ 2 * (8 * H⁻¹)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ = 4 * (m : ℝ) ^ 2 / H := by rw [div_eq_mul_inv]; ring

/-! ### 2. Exact Single-Site `obsZ M β` Large-`β` Laplace Expansion (`v1.tex:1445, 1489`) -/

private lemma measurable_dexpBasisMat_obs {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Measurable (fun w : Fin M.dim → ℝ =>
      max 0 ((dexpBasisMat T (∑ a : Fin M.dim, (w a : ℂ) • T a) 1).det)) := by
  let Xcoord : (Fin M.dim → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun w => ∑ a : Fin M.dim, (w a : ℂ) • T a
  have hA_cont : Continuous (fun w : Fin M.dim → ℝ => adBasisMat T (Xcoord w)) := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    have heq : (fun w : Fin M.dim → ℝ => adBasisMat T (Xcoord w) a b) =
        fun w => ∑ c : Fin M.dim, w c * frobInner (T a) (matAd (T c) (T b)) := by
      funext w
      dsimp only [adBasisMat, Xcoord]
      have hm : matAd (∑ c : Fin M.dim, (w c : ℂ) • T c) (T b) =
          ∑ c : Fin M.dim, (w c : ℂ) • matAd (T c) (T b) := by
        unfold matAd; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      rw [hm]; unfold frobInner
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [heq]
    exact continuous_finsetSum _ fun c _ => (continuous_apply c).mul continuous_const
  have hdexp_meas : Measurable (fun w : Fin M.dim → ℝ => dexpBasisMat T (Xcoord w) 1) := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    have hlim : ∀ w : Fin M.dim → ℝ,
        Filter.Tendsto (fun N : ℕ =>
          (∑ m ∈ Finset.range N, ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) •
            (adBasisMat T (Xcoord w)) ^ m) a b)
          Filter.atTop (𝓝 ((dexpBasisMat T (Xcoord w) 1) a b)) := by
      intro w
      let _ := Matrix.linftyOpNormedRing (n := Fin M.dim) (α := ℝ)
      let _ := Matrix.linftyOpNormedAlgebra (n := Fin M.dim) (R := ℝ) (α := ℝ)
      have hsumm : Summable (fun m : ℕ =>
          ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) • (adBasisMat T (Xcoord w)) ^ m) := by
        have : CompleteSpace (Matrix (Fin M.dim) (Fin M.dim) ℝ) := FiniteDimensional.complete ℝ _
        refine Summable.of_norm_bounded
          (g := fun m : ℕ => (‖adBasisMat T (Xcoord w)‖ ^ m + 1) / (m.factorial : ℝ)) ?_ fun m => ?_
        · have h1 := Real.summable_pow_div_factorial ‖adBasisMat T (Xcoord w)‖
          have h2 := Real.summable_pow_div_factorial (1 : ℝ)
          have heq : (fun m : ℕ => (‖adBasisMat T (Xcoord w)‖ ^ m + 1) / (m.factorial : ℝ)) =
              fun m => ‖adBasisMat T (Xcoord w)‖ ^ m / (m.factorial : ℝ) +
                (1 : ℝ) ^ m / (m.factorial : ℝ) := by funext m; simp [add_div]
          rw [heq]; exact h1.add h2
        · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_pos (by exact_mod_cast Nat.factorial_pos (m + 1) : (0 : ℝ) < ((m + 1).factorial : ℝ))]
          have hpow : ‖(adBasisMat T (Xcoord w)) ^ m‖ ≤ ‖adBasisMat T (Xcoord w)‖ ^ m + 1 := by
            cases m with
            | zero =>
              simp only [pow_zero]
              rw [Matrix.linfty_opNorm_def]
              have h1 : (Finset.univ : Finset (Fin M.dim)).sup
                  (fun r : Fin M.dim => ∑ c : Fin M.dim, ‖(1 : Matrix (Fin M.dim) (Fin M.dim) ℝ) r c‖₊) ≤ 1 := by
                refine Finset.sup_le fun r _ => ?_
                rw [Finset.sum_eq_single r]
                · simp
                · intro c _ hcr; simp [Ne.symm hcr]
                · intro hr; exact absurd (Finset.mem_univ r) hr
              have h1r : (((Finset.univ : Finset (Fin M.dim)).sup
                  (fun r : Fin M.dim => ∑ c : Fin M.dim, ‖(1 : Matrix (Fin M.dim) (Fin M.dim) ℝ) r c‖₊) : NNReal) : ℝ) ≤ 1 :=
                NNReal.coe_le_one.mpr h1
              linarith
            | succ k =>
              have hle : ‖(adBasisMat T (Xcoord w)) ^ (k + 1)‖ ≤ ‖adBasisMat T (Xcoord w)‖ ^ (k + 1) :=
                norm_pow_le' (adBasisMat T (Xcoord w)) (Nat.succ_pos k)
              linarith
          have hfac_le : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (Nat.le_succ m)
          calc (1 / ((m + 1).factorial : ℝ)) * ‖(adBasisMat T (Xcoord w)) ^ m‖
              = ‖(adBasisMat T (Xcoord w)) ^ m‖ / ((m + 1).factorial : ℝ) := by ring
            _ ≤ (‖adBasisMat T (Xcoord w)‖ ^ m + 1) / (m.factorial : ℝ) :=
                div_le_div₀ (by positivity) hpow (by exact_mod_cast Nat.factorial_pos m) hfac_le
      have hts := hsumm.hasSum.tendsto_sum_nat
      have heval : Continuous (fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ => A a b) :=
        (continuous_apply b).comp (continuous_apply a)
      have ht := (heval.tendsto _).comp hts
      simpa only [dexpBasisMat, dexpSeries, one_smul, Function.comp_def] using ht
    refine measurable_of_tendsto_metrizable (fun N => ?_) (tendsto_pi_nhds.mpr hlim)
    have hcontN : Continuous (fun w : Fin M.dim → ℝ =>
        (∑ m ∈ Finset.range N, ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) •
          (adBasisMat T (Xcoord w)) ^ m) a b) := by
      have hmat : Continuous (fun w : Fin M.dim → ℝ =>
          ∑ m ∈ Finset.range N, ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) •
            (adBasisMat T (Xcoord w)) ^ m) := by
        refine continuous_finsetSum _ fun m _ => ?_
        have hpow_c : Continuous (fun w : Fin M.dim → ℝ => (adBasisMat T (Xcoord w)) ^ m) :=
          hA_cont.pow m
        exact hpow_c.const_smul ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ))
      exact ((continuous_apply b).comp (continuous_apply a)).comp hmat
    exact hcontN.measurable
  have hdet_cont : Continuous (Matrix.det : Matrix (Fin M.dim) (Fin M.dim) ℝ → ℝ) :=
    Continuous.matrix_det continuous_id
  exact measurable_const.max (hdet_cont.measurable.comp hdexp_meas)

/-- Exact large-`β` Laplace expansion of the single-site observation normalizer
`obsZ M β = ∫_G exp(-(β/2) δ(v, 1)²) dV` (`v1.tex:1445, 1489`), proved directly from
`GeneralLaplaceWickGreenFacts.laplace_unique_min_first_correction` on `(M.G, M.haarProb)`! -/
public theorem obsZ_large_beta_asymp (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (G_lap : GeneralLaplaceWickGreenFacts) :
    ∃ c_obs A_obs : ℝ,
      ∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
        |β * (Real.log (obsZ M β) - (c_obs - ((M.dim : ℝ) / 2) * Real.log β)) - A_obs| < ε := by
  rcases hM.has_orthonormal_lie_basis with ⟨T, hskew, horth, hexp, hspan, hclosed, _, _⟩
  rcases exists_local_exp_haar_chart M T hskew horth hexp hspan hclosed with
    ⟨r₀, hr₀_pos, W₀, hW₀_open, h1_mem, ψ, expMap, c₀, hc₀_pos,
     hψ_meas, hψ_contOn, hexp_cont, hψ1, hexp0, hexp_eq, hmaps_ψ, hmaps_exp,
     hleft_inv, hright_inv, hdet_pos, hmap_haar⟩
  let Xcoord : (Fin M.dim → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun y => ∑ a : Fin M.dim, (y a : ℂ) • T a
  have hX_mem : ∀ y, Xcoord y ∈ Submodule.span ℝ (Set.range T) := fun y =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ (y a) (Submodule.subset_span ⟨a, rfl⟩)
  have hX_skew : ∀ y, (Xcoord y)ᴴ = -Xcoord y := fun y => by
    dsimp only [Xcoord]
    rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hskew a, smul_neg]
  have htr_im0 : ∀ a b : Fin M.dim, (((T a)ᴴ * T b).trace).im = 0 := by
    intro a b
    have h1' : (((T a)ᴴ * T b).trace).im = -(((T b)ᴴ * T a).trace).im := by
      have hct := Matrix.trace_conjTranspose ((T a)ᴴ * T b)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hct
      have him := congrArg Complex.im hct
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have htr_comm : ((T a)ᴴ * T b).trace = ((T b)ᴴ * T a).trace := by
      rw [hskew a, hskew b, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg,
        Matrix.trace_neg, Matrix.trace_mul_comm]
    have him2 := congrArg Complex.im htr_comm
    linarith
  have hX_frob : ∀ y : Fin M.dim → ℝ, frobNormSq (Xcoord y) = ∑ a : Fin M.dim, (y a) ^ 2 := by
    intro y
    dsimp only [Xcoord, frobNormSq, frobInner]
    rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_eq_single a]
    · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      have h1 : (((T a)ᴴ * T a).trace).re = 1 := by simpa [frobInner] using horth a a
      rw [Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h1, htr_im0 a a]
      ring
    · intro b _ hba
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      have h0 : (((T a)ᴴ * T b).trace).re = 0 := by
        have := horth a b; simp [frobInner, Ne.symm hba] at this; exact this
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h0, htr_im0 a b]; ring
    · intro ha; exact absurd (Finset.mem_univ a) ha
  -- Action `S(g) = (1/2) * M.chordDist g 1 ^ 2`
  let S : M.G → ℝ := fun g => (1 / 2 : ℝ) * M.chordDist g 1 ^ 2
  have hS_cont : Continuous S := by
    dsimp only [S, PCMGroupRep.chordDist]
    exact continuous_const.mul ((Real.continuous_sqrt.comp (continuous_frobNormSq_init.comp
      (M.ρ_continuous.sub continuous_const))).pow 2)
  have hS_zero : S 1 = 0 := by
    dsimp only [S, PCMGroupRep.chordDist, frobNormSq, frobInner]
    simp
  have hS_pos : ∀ g : M.G, g ≠ 1 → 0 < S g := by
    intro g hne
    dsimp only [S, PCMGroupRep.chordDist]
    have hne_mat : M.ρ g - M.ρ 1 ≠ 0 := fun h => hne (M.ρ_faithful (sub_eq_zero.mp h))
    have hf_pos : 0 < frobNormSq (M.ρ g - M.ρ 1) := by
      unfold frobNormSq frobInner Matrix.trace Matrix.diag
      rw [Complex.re_sum]
      have hnn : ∀ i : Fin M.repDim, 0 ≤ (((M.ρ g - M.ρ 1)ᴴ * (M.ρ g - M.ρ 1)) i i).re := by
        intro i; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        refine Finset.sum_nonneg fun j _ => ?_
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        nlinarith [sq_nonneg ((M.ρ g - M.ρ 1) j i).re, sq_nonneg ((M.ρ g - M.ρ 1) j i).im]
      by_contra hle; push Not at hle
      have h0 : ∑ i : Fin M.repDim, (((M.ρ g - M.ρ 1)ᴴ * (M.ρ g - M.ρ 1)) i i).re = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun i _ => hnn i)
      apply hne_mat
      ext j i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp h0 i (Finset.mem_univ i)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum] at hi
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        nlinarith [sq_nonneg ((M.ρ g - M.ρ 1) k i).re, sq_nonneg ((M.ρ g - M.ρ 1) k i).im])).mp
        hi j (Finset.mem_univ j)
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hj
      refine Complex.ext ?_ ?_
      · simp only [Matrix.zero_apply, Complex.zero_re]
        nlinarith [sq_nonneg ((M.ρ g - M.ρ 1) j i).re, sq_nonneg ((M.ρ g - M.ρ 1) j i).im]
      · simp only [Matrix.zero_apply, Complex.zero_im]
        nlinarith [sq_nonneg ((M.ρ g - M.ρ 1) j i).re, sq_nonneg ((M.ρ g - M.ρ 1) j i).im]
    rw [Real.sq_sqrt hf_pos.le]; positivity
  -- Compact exterior gap off `W₀`
  have hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ g : M.G, g ∉ W₀ → δ ≤ S g := by
    have hKc : IsCompact W₀ᶜ := hW₀_open.isClosed_compl.isCompact
    by_cases hne : W₀ᶜ.Nonempty
    · obtain ⟨g₀, hg₀_mem, hg₀_min⟩ := hKc.exists_isMinOn hne hS_cont.continuousOn
      have hne1 : g₀ ≠ 1 := fun h => hg₀_mem (h ▸ h1_mem)
      exact ⟨S g₀, hS_pos g₀ hne1, fun g hg => hg₀_min hg⟩
    · exact ⟨1, zero_lt_one, fun g hg => absurd ⟨g, hg⟩ hne⟩
  obtain ⟨δ, hδ_pos, hδ_gap⟩ := hgap
  -- Jacobian density `J(y) = c₀ * max 0 (det (dexpBasisMat T (Xcoord y) 1))`
  let J : (Fin M.dim → ℝ) → ℝ := fun y => c₀ * max 0 ((dexpBasisMat T (Xcoord y) 1).det)
  have hJ_meas : Measurable J := measurable_const.mul (measurable_dexpBasisMat_obs T)
  have hJ_nn : ∀ y, 0 ≤ J y := fun y => mul_nonneg hc₀_pos.le (le_max_left _ _)
  have hJ0 : J 0 = c₀ := by
    dsimp only [J, Xcoord]
    have h0 : (∑ a : Fin M.dim, (((0 : Fin M.dim → ℝ) a : ℝ) : ℂ) • T a) = 0 := by simp
    rw [h0, dexpBasisMat_zero_det T, max_eq_right zero_le_one, mul_one]
  -- Homogeneous `P4` and `J2`
  let P4 : (Fin M.dim → ℝ) → ℝ := fun y => -(1 / 24 : ℝ) * (((Xcoord y) ^ 4).trace).re
  let J2 : (Fin M.dim → ℝ) → ℝ := fun y => -(M.cG / 24) * ∑ a : Fin M.dim, (y a) ^ 2
  have hX_cont : Continuous Xcoord :=
    continuous_finsetSum _ fun a _ =>
      (Complex.continuous_ofReal.comp (continuous_apply a)).smul continuous_const
  have hP4_cont : Continuous P4 := by
    dsimp only [P4]
    have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
      unfold Matrix.trace Matrix.diag
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact continuous_const.mul (Complex.continuous_re.comp (htr.comp (hX_cont.pow 4)))
  have hJ2_cont : Continuous J2 :=
    continuous_const.mul (continuous_finsetSum _ fun a _ => (continuous_apply a).pow 2)
  have hP4_hom : ∀ (t : ℝ) (y : Fin M.dim → ℝ), P4 (t • y) = t ^ 4 * P4 y := by
    intro t y
    dsimp only [P4, Xcoord]
    have hsm : (∑ a : Fin M.dim, ((t * y a : ℝ) : ℂ) • T a) = (t : ℂ) • ∑ a : Fin M.dim, (y a : ℂ) • T a := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_mul, smul_smul]
    change -(1 / 24 : ℝ) * (((∑ a : Fin M.dim, ((t * y a : ℝ) : ℂ) • T a) ^ 4).trace).re = _
    rw [hsm, smul_pow, Matrix.trace_smul, smul_eq_mul]
    have hpowc : ((t : ℂ) ^ 4) = ((t ^ 4 : ℝ) : ℂ) := by push_cast; rfl
    rw [hpowc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hJ2_hom : ∀ (t : ℝ) (y : Fin M.dim → ℝ), J2 (t • y) = t ^ 2 * J2 y := by
    intro t y
    dsimp only [J2, Pi.smul_apply, smul_eq_mul]
    have h1 : ∑ a : Fin M.dim, (t * y a) ^ 2 = t ^ 2 * ∑ a : Fin M.dim, (y a) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [h1]; ring
  -- Uniform ball bounds for `S (expMap y)` and `J y / J 0`
  let R : ℝ := Real.sqrt (M.dim : ℝ) * r₀
  have hR_nn : 0 ≤ R := by positivity
  have hball_frob : ∀ y ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀,
      frobNormSq (Xcoord y) ≤ (M.dim : ℝ) * ‖y‖ ^ 2 ∧ frobNormSq (Xcoord y) ≤ R ^ 2 := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have h1 : frobNormSq (Xcoord y) ≤ (M.dim : ℝ) * ‖y‖ ^ 2 := by
      rw [hX_frob]
      calc ∑ a : Fin M.dim, (y a) ^ 2
          ≤ ∑ _a : Fin M.dim, ‖y‖ ^ 2 := Finset.sum_le_sum fun a _ => by
              have ha : |y a| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y a
              have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
              simpa [sq_abs] using hsq
        _ = (M.dim : ℝ) * ‖y‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine ⟨h1, h1.trans ?_⟩
    dsimp only [R]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M.dim)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy.le 2) (Nat.cast_nonneg M.dim)
  have hS_rem : ∃ CS ≥ 0, ∀ y ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀,
      |S (expMap y) - ((1 / 2 : ℝ) * dotProduct y ((1 : Matrix (Fin M.dim) (Fin M.dim) ℝ).mulVec y) +
        P4 y)| ≤ CS * ‖y‖ ^ 5 := by
    obtain ⟨C4, hC4_nn, h4⟩ := exp_chord_fourth_order_uniform_ball (N := M.repDim) R hR_nn
    refine ⟨(1 / 2 : ℝ) * C4 * (Real.sqrt (M.dim : ℝ)) ^ 6 * r₀, by positivity, fun y hy => ?_⟩
    have hy_lt : ‖y‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have ⟨hf_le1, hf_leR⟩ := hball_frob y hy
    have h4y := h4 0 (Xcoord y) (by simp) (hX_skew y)
      (by unfold frobNormSq frobInner; simp; exact sq_nonneg R) hf_leR
    have hS_eq : S (expMap y) = (1 / 2 : ℝ) * frobNormSq (NormedSpace.exp (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) -
        NormedSpace.exp (Xcoord y)) := by
      dsimp only [S, PCMGroupRep.chordDist]
      have hfnn : 0 ≤ frobNormSq (M.ρ (expMap y) - M.ρ 1) := by
        unfold frobNormSq frobInner Matrix.trace Matrix.diag
        rw [Complex.re_sum]
        refine Finset.sum_nonneg fun i _ => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        refine Finset.sum_nonneg fun j _ => ?_
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        nlinarith [sq_nonneg ((M.ρ (expMap y) - M.ρ 1) j i).re, sq_nonneg ((M.ρ (expMap y) - M.ρ 1) j i).im]
      rw [Real.sq_sqrt hfnn, hexp_eq y, map_one, NormedSpace.exp_zero]
      congr 1
      unfold frobNormSq frobInner
      have hneg : NormedSpace.exp (Xcoord y) - 1 = -(1 - NormedSpace.exp (Xcoord y)) := by abel
      rw [hneg, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have hdot : dotProduct y ((1 : Matrix (Fin M.dim) (Fin M.dim) ℝ).mulVec y) = frobNormSq (Xcoord y) := by
      rw [Matrix.one_mulVec, hX_frob]; unfold dotProduct
      refine Finset.sum_congr rfl fun a _ => by ring
    have h0f : frobNormSq (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) = 0 := by
      unfold frobNormSq frobInner; simp
    have h0ad : frobNormSq (matAd (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (Xcoord y)) = 0 := by
      unfold matAd frobNormSq frobInner; simp
    rw [sub_zero, h0f, Real.sqrt_zero, zero_add, h0ad, zero_add] at h4y
    rw [hS_eq, hdot]
    have hrew : (1 / 2 : ℝ) * frobNormSq (NormedSpace.exp 0 - NormedSpace.exp (Xcoord y)) -
        ((1 / 2 : ℝ) * frobNormSq (Xcoord y) + P4 y) =
        (1 / 2 : ℝ) * (frobNormSq (NormedSpace.exp 0 - NormedSpace.exp (Xcoord y)) -
          (frobNormSq (Xcoord y) - (1 / 12 : ℝ) * (((Xcoord y) ^ 4).trace).re)) := by
      dsimp only [P4]; ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsq_le : Real.sqrt (frobNormSq (Xcoord y)) ≤ Real.sqrt (M.dim : ℝ) * ‖y‖ := by
      calc Real.sqrt (frobNormSq (Xcoord y))
          ≤ Real.sqrt ((M.dim : ℝ) * ‖y‖ ^ 2) := Real.sqrt_le_sqrt hf_le1
        _ = Real.sqrt (M.dim : ℝ) * ‖y‖ := by
            rw [Real.sqrt_mul (Nat.cast_nonneg M.dim), Real.sqrt_sq (norm_nonneg y)]
    have hpow6 : (Real.sqrt (frobNormSq (Xcoord y))) ^ 6 ≤ (Real.sqrt (M.dim : ℝ)) ^ 6 * ‖y‖ ^ 6 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le 6
    have hy6_le : ‖y‖ ^ 6 ≤ r₀ * ‖y‖ ^ 5 := by
      rw [pow_succ]; nlinarith [pow_nonneg (norm_nonneg y) 5]
    calc (1 / 2 : ℝ) * |frobNormSq (NormedSpace.exp 0 - NormedSpace.exp (Xcoord y)) -
            (frobNormSq (Xcoord y) - (1 / 12 : ℝ) * (((Xcoord y) ^ 4).trace).re)|
        ≤ (1 / 2 : ℝ) * (C4 * (Real.sqrt (frobNormSq (Xcoord y))) ^ 6) :=
          mul_le_mul_of_nonneg_left h4y (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (C4 * ((Real.sqrt (M.dim : ℝ)) ^ 6 * (r₀ * ‖y‖ ^ 5))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC4_nn) (by norm_num)
          exact hpow6.trans (mul_le_mul_of_nonneg_left hy6_le (by positivity))
      _ = (1 / 2 : ℝ) * C4 * (Real.sqrt (M.dim : ℝ)) ^ 6 * r₀ * ‖y‖ ^ 5 := by ring
  have hJ_rem : ∃ CJ ≥ 0, ∀ y ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀,
      |J y / J 0 - (1 + J2 y)| ≤ CJ * ‖y‖ ^ 4 := by
    obtain ⟨CJ0, hCJ0_nn, hJ4⟩ :=
      haar_jacobian_fourth_order_uniform_ball M hM T hskew horth hexp hspan hclosed R hR_nn
    refine ⟨CJ0 * (M.dim : ℝ) ^ 2, by positivity, fun y hy => ?_⟩
    have ⟨hf_le1, hf_leR⟩ := hball_frob y hy
    have hdetp : 0 < (dexpBasisMat T (Xcoord y) 1).det := hdet_pos y hy
    have hJdiv : J y / J 0 = (dexpBasisMat T (Xcoord y) 1).det := by
      rw [hJ0]; dsimp only [J]; rw [max_eq_right hdetp.le, mul_div_cancel_left₀ _ hc₀_pos.ne']
    have h1J2 : 1 + J2 y = 1 - (M.cG / 24) * frobNormSq (Xcoord y) := by
      dsimp only [J2]; rw [hX_frob]; ring
    rw [hJdiv, h1J2]
    have hbd := hJ4 (Xcoord y) (hX_mem y) hf_leR
    have hsq : frobNormSq (Xcoord y) ^ 2 ≤ (M.dim : ℝ) ^ 2 * ‖y‖ ^ 4 := by
      have hnn : 0 ≤ frobNormSq (Xcoord y) := by rw [hX_frob]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hp := pow_le_pow_left₀ hnn hf_le1 2
      calc frobNormSq (Xcoord y) ^ 2 ≤ ((M.dim : ℝ) * ‖y‖ ^ 2) ^ 2 := hp
        _ = (M.dim : ℝ) ^ 2 * ‖y‖ ^ 4 := by ring
    exact hbd.trans (by
      have := mul_le_mul_of_nonneg_left hsq hCJ0_nn
      linarith)
  -- Invoke `G_lap.laplace_unique_min_first_correction` on `(M.G, M.haarProb)`!
  have hQ_herm : (1 : Matrix (Fin M.dim) (Fin M.dim) ℝ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_one]
  have hQ_pos : ∀ y : Fin M.dim → ℝ, y ≠ 0 →
      0 < dotProduct y ((1 : Matrix (Fin M.dim) (Fin M.dim) ℝ).mulVec y) := by
    intro y hne
    rw [Matrix.one_mulVec]
    have hex : ∃ a : Fin M.dim, y a ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    rcases hex with ⟨a₀, ha₀⟩
    have hpos : 0 < y a₀ * y a₀ := mul_self_pos.mpr ha₀
    have hle : y a₀ * y a₀ ≤ ∑ a : Fin M.dim, y a * y a :=
      Finset.single_le_sum (fun a _ => mul_self_nonneg (y a)) (Finset.mem_univ a₀)
    exact lt_of_lt_of_le hpos hle
  rcases G_lap.laplace_unique_min_first_correction M.G M.haarProb M.dim
      (Nat.succ_le_of_lt M.dim_pos) S hS_cont 1 hS_zero hS_pos
      W₀ hW₀_open h1_mem r₀ hr₀_pos ψ expMap hψ_meas hψ_contOn hexp_cont.continuousOn
      hψ1 hmaps_ψ hmaps_exp hleft_inv hright_inv J hJ_meas hJ_nn (by rw [hJ0]; exact hc₀_pos)
      hmap_haar δ hδ_pos hδ_gap 1 1 hQ_herm hQ_pos (by simp) P4 J2 hP4_cont hJ2_cont
      hP4_hom hJ2_hom hS_rem hJ_rem with
    ⟨Ω, _, P, _, Z, c_obs, _, _, _, _, _, _, _, hasymp⟩
  refine ⟨c_obs, ∫ ω, (J2 (fun i => Z i ω) - P4 (fun i => Z i ω)) ∂P, fun ε hε => ?_⟩
  obtain ⟨β₀, hβ₀, hbd⟩ := hasymp ε hε
  refine ⟨β₀, hβ₀, fun β hβ => ?_⟩
  have hobs_eq : obsZ M β = ∫ g : M.G, Real.exp (-β * S g) ∂M.haarProb := by
    unfold obsZ obsWeight
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only [S]; congr 1; ring
  rw [hobs_eq]
  exact hbd β hβ

/-- Shifted-coupling large-`β` asymptotic of `Real.log (obsZ M (β + B_h))` (`v1.tex:1489`):
the coupling shift `B_h` contributes an exact per-site `β⁻¹` shift `-(M.dim / 2) * B_h`! -/
public theorem obsZ_shifted_large_beta_asymp (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (G_lap : GeneralLaplaceWickGreenFacts) :
    ∃ c_obs A_obs : ℝ, ∀ (B_h : ℝ) (ε : ℝ), 0 < ε → ∃ β₀ > 0, ∀ β ≥ β₀,
      |β * (Real.log (obsZ M (β + B_h)) - (c_obs - ((M.dim : ℝ) / 2) * Real.log β)) -
        (A_obs - ((M.dim : ℝ) / 2) * B_h)| < ε := by
  obtain ⟨c_obs, A_obs, hasymp⟩ := obsZ_large_beta_asymp M hM G_lap
  refine ⟨c_obs, A_obs, fun B_h ε hε => ?_⟩
  have hd_pos : (0 : ℝ) < (M.dim : ℝ) := by exact_mod_cast M.dim_pos
  have hd2_pos : (0 : ℝ) < (M.dim : ℝ) / 2 := by positivity
  obtain ⟨β₁, hβ₁, h1⟩ := hasymp (ε / 6) (by positivity)
  obtain ⟨β₂, hβ₂, h2⟩ := unnormalized_log_shift_asymp_perturbed B_h (fun β => β + B_h)
    (fun δ hδ => ⟨1, zero_lt_one, fun β _ => by simp [hδ]⟩) (ε / (3 * ((M.dim : ℝ) / 2))) (by positivity)
  let β₀ : ℝ := max (max (β₁ + |B_h| + 1) β₂) (2 * |B_h| + 6 * |A_obs| * |B_h| / ε + 2)
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le (by positivity : (0 : ℝ) < β₁ + |B_h| + 1)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨β₀, hβ₀_pos, fun β hβ => ?_⟩
  have hβ_1 : β₁ + |B_h| + 1 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβ_2 : β₂ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ_3 : 2 * |B_h| + 6 * |A_obs| * |B_h| / ε + 2 ≤ β := le_trans (le_max_right _ _) hβ
  have hβ_pos : 0 < β := by linarith [abs_nonneg B_h]
  have hβB_ge1 : β₁ ≤ β + B_h := by have := (abs_le.mp (le_rfl : |B_h| ≤ |B_h|)).1; linarith
  have hβB_ge_half : β / 2 ≤ β + B_h := by
    have := (abs_le.mp (le_rfl : |B_h| ≤ |B_h|)).1
    have hnn : 0 ≤ 6 * |A_obs| * |B_h| / ε := by positivity
    linarith
  have hβB_pos : 0 < β + B_h := by linarith
  have ha1 := h1 (β + B_h) hβB_ge1
  have ha2 := h2 β hβ_2
  let E1 : ℝ := (β + B_h) * (Real.log (obsZ M (β + B_h)) -
    (c_obs - ((M.dim : ℝ) / 2) * Real.log (β + B_h))) - A_obs
  have hrew :
      β * (Real.log (obsZ M (β + B_h)) - (c_obs - ((M.dim : ℝ) / 2) * Real.log β)) -
        (A_obs - ((M.dim : ℝ) / 2) * B_h) =
      (β / (β + B_h)) * E1 - (B_h / (β + B_h)) * A_obs -
        ((M.dim : ℝ) / 2) * (β * (Real.log (β + B_h) - Real.log β) - B_h) := by
    dsimp only [E1]; field_simp [hβB_pos.ne']; ring
  rw [hrew]
  have hfrac1 : |β / (β + B_h)| ≤ 2 := by
    rw [abs_div, abs_of_pos hβ_pos, abs_of_pos hβB_pos, div_le_iff₀ hβB_pos]; linarith
  have ht1 : |(β / (β + B_h)) * E1| < ε / 3 := by
    rw [abs_mul]
    have hE1 : |E1| < ε / 6 := ha1
    calc |β / (β + B_h)| * |E1| ≤ 2 * |E1| := mul_le_mul_of_nonneg_right hfrac1 (abs_nonneg _)
      _ < 2 * (ε / 6) := by linarith
      _ = ε / 3 := by ring
  have ht2 : |(B_h / (β + B_h)) * A_obs| ≤ ε / 3 := by
    rw [abs_mul, abs_div, abs_of_pos hβB_pos]
    have hden : 6 * |A_obs| * |B_h| / ε ≤ β := by
      have : 0 ≤ 2 * |B_h| := by positivity
      linarith
    have hmul : 3 * |B_h| * |A_obs| ≤ ε * (β + B_h) := by
      have h1' := (div_le_iff₀ hε).mp hden
      nlinarith [hβB_ge_half, hε]
    calc |B_h| / (β + B_h) * |A_obs| = (|B_h| * |A_obs|) / (β + B_h) := by ring
      _ ≤ ε / 3 := by
          rw [div_le_div_iff₀ hβB_pos (by norm_num : (0 : ℝ) < 3)]
          linarith
  have ht3 : |((M.dim : ℝ) / 2) * (β * (Real.log (β + B_h) - Real.log β) - B_h)| < ε / 3 := by
    rw [abs_mul, abs_of_pos hd2_pos]
    calc ((M.dim : ℝ) / 2) * |β * (Real.log (β + B_h) - Real.log β) - B_h|
        < ((M.dim : ℝ) / 2) * (ε / (3 * ((M.dim : ℝ) / 2))) :=
          mul_lt_mul_of_pos_left ha2 hd2_pos
      _ = ε / 3 := by field_simp [hd2_pos.ne']
  have habs1 := abs_sub ((β / (β + B_h)) * E1 - (B_h / (β + B_h)) * A_obs)
    (((M.dim : ℝ) / 2) * (β * (Real.log (β + B_h) - Real.log β) - B_h))
  have habs2 := abs_sub ((β / (β + B_h)) * E1) ((B_h / (β + B_h)) * A_obs)
  linarith

/-! ### 3. Exact Finite-Dimensional Block Schur Complement & Log-Det Splitting (`v1.tex:1460–1488`) -/

/-- Exact block quadratic square completion (`v1.tex:1460–1488`):
for any symmetric invertible `A` (`Aᵀ = A`, `A * A⁻¹ = 1`), `B`, `D`, putting `P = -A⁻¹ * B` and
Schur complement `S = D - Bᵀ * A⁻¹ * B`, we have the exact identity
`⟨u, A u⟩ + 2 ⟨u, B v⟩ + ⟨v, D v⟩ = ⟨u - P v, A (u - P v)⟩ + ⟨v, S v⟩`! -/
public theorem schur_complement_quad_eq {N₁ N₂ : ℕ}
    (A : Matrix (Fin N₁) (Fin N₁) ℝ) (hAsym : Aᵀ = A) (hAinv : A * A⁻¹ = 1)
    (B : Matrix (Fin N₁) (Fin N₂) ℝ) (D : Matrix (Fin N₂) (Fin N₂) ℝ)
    (u : Fin N₁ → ℝ) (v : Fin N₂ → ℝ) :
    let P : Matrix (Fin N₁) (Fin N₂) ℝ := -(A⁻¹ * B)
    let S : Matrix (Fin N₂) (Fin N₂) ℝ := D - Bᵀ * A⁻¹ * B
    dotProduct u (A *ᵥ u) + 2 * dotProduct u (B *ᵥ v) + dotProduct v (D *ᵥ v) =
      dotProduct (u - P *ᵥ v) (A *ᵥ (u - P *ᵥ v)) + dotProduct v (S *ᵥ v) := by
  intro P S
  have hAP : A * P = -B := by
    dsimp only [P]
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, hAinv, Matrix.one_mul]
  have htr : ∀ (M : Matrix (Fin N₁) (Fin N₁) ℝ) (x y : Fin N₁ → ℝ),
      dotProduct x (M *ᵥ y) = dotProduct (Mᵀ *ᵥ x) y := fun M x y => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hsym_dot : ∀ x y : Fin N₁ → ℝ, dotProduct x (A *ᵥ y) = dotProduct y (A *ᵥ x) := fun x y => by
    rw [htr A x y, hAsym, dotProduct_comm]
  have hBtr : ∀ (x : Fin N₁ → ℝ) (y : Fin N₂ → ℝ),
      dotProduct x (B *ᵥ y) = dotProduct y (Bᵀ *ᵥ x) := fun x y => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hAPv : A *ᵥ (P *ᵥ v) = -(B *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, hAP, Matrix.neg_mulVec]
  have hP_APv : dotProduct (P *ᵥ v) (A *ᵥ (P *ᵥ v)) = dotProduct v ((Bᵀ * A⁻¹ * B) *ᵥ v) := by
    rw [hAPv, dotProduct_neg, hBtr (P *ᵥ v) v]
    dsimp only [P]
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, dotProduct_neg, neg_neg,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hS_v : dotProduct v (S *ᵥ v) = dotProduct v (D *ᵥ v) - dotProduct v ((Bᵀ * A⁻¹ * B) *ᵥ v) := by
    dsimp only [S]
    rw [Matrix.sub_mulVec, dotProduct_sub]
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    hsym_dot (P *ᵥ v) u, hP_APv, hAPv, dotProduct_neg, hS_v]
  ring

/-- Exact block-matrix Schur-complement determinant and log-determinant splitting (`v1.tex:1460–1488`):
for any symmetric positive-definite `A` and symmetric positive-definite Schur complement
`S = D - Bᵀ * A⁻¹ * B`, proves `(Matrix.fromBlocks A B Bᵀ D).det = A.det * S.det > 0` and
`Real.log (Matrix.fromBlocks A B Bᵀ D).det = Real.log A.det + Real.log S.det`! -/
public theorem schur_complement_block_det_and_logdet {N₁ N₂ : ℕ}
    (A : Matrix (Fin N₁) (Fin N₁) ℝ) (hA : A.IsHermitian)
    (cA : ℝ) (hcA : 0 < cA)
    (hAlo : ∀ u : Fin N₁ → ℝ, cA * (∑ i : Fin N₁, u i ^ 2) ≤ dotProduct u (A *ᵥ u))
    (B : Matrix (Fin N₁) (Fin N₂) ℝ) (D : Matrix (Fin N₂) (Fin N₂) ℝ)
    (hD : D.IsHermitian)
    (cS : ℝ) (hcS : 0 < cS)
    (hSlo : ∀ v : Fin N₂ → ℝ,
      cS * (∑ j : Fin N₂, v j ^ 2) ≤ dotProduct v ((D - Bᵀ * A⁻¹ * B) *ᵥ v)) :
    let S : Matrix (Fin N₂) (Fin N₂) ℝ := D - Bᵀ * A⁻¹ * B
    0 < A.det ∧ 0 < S.det ∧
    0 < (Matrix.fromBlocks A B Bᵀ D).det ∧
    (Matrix.fromBlocks A B Bᵀ D).det = A.det * S.det ∧
    Real.log (Matrix.fromBlocks A B Bᵀ D).det = Real.log A.det + Real.log S.det := by
  intro S
  have hAdet_pos : 0 < A.det := (gaussZ_exact_formula A hA cA hcA hAlo).1
  have hAinv_herm : A⁻¹.IsHermitian := by
    let C_triv : ℝ := ∑ i : Fin N₁, ∑ j : Fin N₁, |A i j| + 1
    have hhi : ∀ u : Fin N₁ → ℝ, dotProduct u (A *ᵥ u) ≤ C_triv * (∑ i : Fin N₁, u i ^ 2) := by
      intro u
      have h1 : |dotProduct u (A *ᵥ u)| ≤ (∑ i : Fin N₁, ∑ j : Fin N₁, |A i j|) * (∑ i : Fin N₁, u i ^ 2) := by
        unfold dotProduct Matrix.mulVec
        calc |∑ i, u i * ∑ j, A i j * u j|
            ≤ ∑ i, |u i * ∑ j, A i j * u j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, ∑ j, |A i j| * (|u i| * |u j|) := Finset.sum_le_sum fun i _ => by
                rw [abs_mul]
                calc |u i| * |∑ j, A i j * u j|
                    ≤ |u i| * ∑ j, |A i j * u j| :=
                      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
                  _ = ∑ j, |A i j| * (|u i| * |u j|) := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [abs_mul]; ring
          _ ≤ ∑ i, ∑ j, |A i j| * ((u i ^ 2 + u j ^ 2) / 2) := Finset.sum_le_sum fun i _ =>
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
                  have := sq_nonneg (|u i| - |u j|); nlinarith [sq_abs (u i), sq_abs (u j)]) (abs_nonneg _)
          _ ≤ ∑ i, ∑ j, |A i j| * (∑ k : Fin N₁, u k ^ 2) := Finset.sum_le_sum fun i _ =>
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
                  have hi : u i ^ 2 ≤ ∑ k : Fin N₁, u k ^ 2 :=
                    Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ i)
                  have hj : u j ^ 2 ≤ ∑ k : Fin N₁, u k ^ 2 :=
                    Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ j)
                  linarith) (abs_nonneg _)
          _ = (∑ i, ∑ j, |A i j|) * (∑ k : Fin N₁, u k ^ 2) := by
                simp_rw [← Finset.sum_mul]
      have h2 := (abs_le.mp h1).2
      have hnn : 0 ≤ ∑ k : Fin N₁, u k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
      dsimp only [C_triv]; nlinarith
    have hpd := pd_shift_invertible_and_bounds A hA cA C_triv 0 hcA le_rfl hAlo hhi
    simpa only [zero_smul, add_zero] using hpd.2.2.2.1
  have hS_herm : S.IsHermitian := by
    dsimp only [S]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hDT : Dᵀ = D := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hD
    have hAiT : (A⁻¹)ᵀ = A⁻¹ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hAinv_herm
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hDT, hAiT, Matrix.mul_assoc]
  have hSdet_pos : 0 < S.det := (gaussZ_exact_formula S hS_herm cS hcS hSlo).1
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet_pos.ne'
  have hdet_eq : (Matrix.fromBlocks A B Bᵀ D).det = A.det * S.det := by
    have : Invertible A := Matrix.invertibleOfIsUnitDet A hA_unit
    have hsch := Matrix.det_fromBlocks₁₁ A B Bᵀ D
    have hinv_eq : (⅟A : Matrix (Fin N₁) (Fin N₁) ℝ) = A⁻¹ := by
      rw [Matrix.invOf_eq_nonsing_inv]
    rw [hinv_eq] at hsch
    simpa only [S, Matrix.mul_assoc] using hsch
  have hblk_pos : 0 < (Matrix.fromBlocks A B Bᵀ D).det := by
    rw [hdet_eq]; exact mul_pos hAdet_pos hSdet_pos
  refine ⟨hAdet_pos, hSdet_pos, hblk_pos, hdet_eq, ?_⟩
  rw [hdet_eq, Real.log_mul hAdet_pos.ne' hSdet_pos.ne']

/-! ### 4. Exact Anchor-Recentering Second-Order Skew-Hermitian BCH (`v1.tex:1480–1484`) -/

/-- Exact anchor-recentering degree-2 BCH tangent projection (`v1.tex:1480–1484`):
for ANY two skew-Hermitian matrices `X, Y` (`Xᴴ = -X`, `Yᴴ = -Y`) and any real `t : ℝ`,
the skew-Hermitian projection `(M - Mᴴ) / 2` of the degree-2 expansion
`M := 1 + t (X - Y) + (t² / 2) (X² - 2 X Y + Y²)` of `exp(t X) exp(-t Y)` equals
**`t (X - Y) - (t² / 2) [X, Y]`** identically! -/
public theorem anchor_recenter_second_order_skew_part {N : ℕ}
    (X Y : Matrix (Fin N) (Fin N) ℂ) (hX : Xᴴ = -X) (hY : Yᴴ = -Y) (t : ℝ) :
    let M2 : Matrix (Fin N) (Fin N) ℂ :=
      1 + (t : ℂ) • (X - Y) + (((t ^ 2 / 2 : ℝ) : ℂ)) • (X ^ 2 - (2 : ℂ) • (X * Y) + Y ^ 2)
    ((1 / 2 : ℝ) : ℂ) • (M2 - M2ᴴ) =
      (t : ℂ) • (X - Y) - (((t ^ 2 / 2 : ℝ) : ℂ)) • matAd X Y := by
  intro M2
  have hX2 : (X ^ 2)ᴴ = X ^ 2 := by rw [sq, Matrix.conjTranspose_mul, hX]; simp
  have hY2 : (Y ^ 2)ᴴ = Y ^ 2 := by rw [sq, Matrix.conjTranspose_mul, hY]; simp
  have hXY : (X * Y)ᴴ = Y * X := by rw [Matrix.conjTranspose_mul, hX, hY]; simp
  have hM2_ct : M2ᴴ =
      1 - (t : ℂ) • (X - Y) + (((t ^ 2 / 2 : ℝ) : ℂ)) • (X ^ 2 - (2 : ℂ) • (Y * X) + Y ^ 2) := by
    dsimp only [M2]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_ofReal,
      Matrix.conjTranspose_sub, hX, hY,
      Matrix.conjTranspose_add, Matrix.conjTranspose_sub, hX2, hY2,
      Matrix.conjTranspose_smul, hXY]
    have h2c : star (2 : ℂ) = (2 : ℂ) := by norm_num
    rw [h2c]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul]
    ring
  rw [hM2_ct]
  dsimp only [M2]
  unfold matAd
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow]
  ring

end PCMMassGap
