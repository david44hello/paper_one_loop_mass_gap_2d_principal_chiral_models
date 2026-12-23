-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.HalfAnnulusAndCutoff
public import PCMMassGap.Proofs.CutoffTrigBounds
public import PCMMassGap.Proofs.DiscreteTrigAndParseval
public import PCMMassGap.Proofs.OrderedScoreDerivations
public import PCMMassGap.Proofs.OrderedScoreMomentBridge
public import PCMMassGap.Proofs.FiveTermEstimates
public import PCMMassGap.Proofs.ConcreteFiveTermBridge29
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.2 Concrete Opposite-Phase Contact Vectors, Parseval Synthesis, `eq:covclaim`, & Reciprocal-Weighted Five-Term Assembly

Pure Lean assembly connecting `ConcreteSmoothPoly29.lean` (`eq:score`, `eq:deriv`, `eq:res1`,
`eq:res2`, and `eq:warduse`) to `ConcreteFiveTermBridge29.ConcreteJointCellDerivBounds` and
`Nonempty (ScreeningExternalInputs M)` (`v1.tex:264–283, 540–765`):
1. **Opposite Real Phases & Concrete Contact Vectors (`discreteRealModeOpp`, `modeContactU`, `modeContactV`):**
   Pairs each half-annulus frequency `k` with opposite real phases `f_i ~ discreteRealMode`
   (`√2 cos θ` / `√2 sin θ`) and `g_i ~ discreteRealModeOpp` (`√2 sin θ` / `-√2 cos θ`), matching
   the complex pair `f_k ⊗ g_k + f_{-k} ⊗ g_{-k}` (`v1.tex:541`) identically:
   - `centered_diff_f_phase` & `centered_diff_g_phase`: exact centered
     half-step difference identities (`d_S f_i` carries leading phase `-discreteRealModeOpp`,
     while `d_S g_i` carries leading phase `+discreteRealMode`, sharing exact phase with `f_i`
     in `eq:covclaim` and with opposite phase in `v1.tex:264–283`).
   - `modeContactU_parseval_synthesis`: exact Parseval synthesis bound with **`Csyn = 1`**
     directly from `DiscreteTrigAndParseval.discrete_cutoff_parseval_synthesis`!
   - `modeContactV_norm_sq_eq`: exact identity
     `∑ i, ∑ n, (modeContactV ... i n)² = (L⁻² ∑_c gridCutoff²) * (M.cG / 2) * T_ann`
     using `cos² + sin² = 1` across paired `Bool` phases and `halfAnnulus2Pi_casimir_paired_with_lie`!
   - `modeContactV_norm_sq_le_lambda_add`: exact `gridCutoff_avg_sq_sub_cutoffIntegral` error bound
     `∑ i, ∑ n, (modeContactV ... i n)² ≤ I_chi * (M.cG / 2) * T_ann + 8 * Real.pi * M.cG`!
2. **Concrete `eq:covclaim` (`cov_err_le_of_grid_symbol_bound`):**
   Combines `cos² + sin² = 1` paired-phase summation with `gridCutoff_avg_sq_sub_cutoffIntegral`
   to turn per-mode `eq:deriv` + `eq:res1` + sinc bounds directly into `hcov_err ≤ C_eps / B²`.
3. **Concrete Reciprocal-Weighted Ordered Five-Term Remainder Reduction (`ordered_five_term_rem_of_L2_decomp`):**
   - Terms 1 & 2: uses reciprocal frequency weights **`(p * q)⁻¹` on `Eff²` and `p * q` on `Egg²`**,
     and **`p / q` on `Egf²` and `q / p` on `Efg²`** (`v1.tex:676–740`), so every weighted sum
     matches `eq:bracketpair` (`O(v²)` at general coupling, `O(v T)` at zero coupling)!
   - Terms 3 & 4: cancels deterministic contact constants via `score_const_mul_mean_zero`, keeps
     the **actual signed mixed Ward expectations** `E[Z(g_j) Curr3]` and `E[Z(f_j) Curr4]`
     (`v1.tex:264–283, 625–657`), and integrates residual errors once more by `alg.ibp` (`eq:score`)
     to `E[D_{g_j} Err3]` and `E[D_{f_j} Err4]` (`v1.tex:620–625`)!
   - Term 5: ordered expectation sum (`O(v T² + B⁻²)`).
4. **End-to-End Wiring (`concreteJointCellDerivBounds_of_mode_eq_deriv_and_res` &
   `screeningExternalInputs_of_liu_and_mode_assembly`):**
   Constructs `ConcreteJointCellDerivBounds M T b` and `Nonempty (ScreeningExternalInputs M)`
   from `LiuPinnedCellInputs` + `ConcreteModeEqDerivAndResBounds` (0 external assumptions,
   pure standard axioms).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Concrete Paired-Mode Contact Vectors `modeContactU`, `modeContactV` & Parseval Synthesis -/

/-- Unit direction component `k̂_μ = k_μ / |k|` (`μ = 0` gives `k₁ / |k|`, `μ = 1` gives `k₂ / |k|`). -/
noncomputable def freqUnitDir (k : ℤ × ℤ) (μ : Fin 2) : ℝ :=
  if μ = 0 then (k.1 : ℝ) / Real.sqrt (freqNormSq k)
  else (k.2 : ℝ) / Real.sqrt (freqNormSq k)

public lemma freqUnitDir_sq_sum {k : ℤ × ℤ} (hk : k ≠ 0) :
    ∑ μ : Fin 2, (freqUnitDir k μ) ^ 2 = 1 := by
  have hpos : 0 < freqNormSq k := by
    unfold freqNormSq
    by_contra hle
    push Not at hle
    have h1 : (k.1 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
    have h2 : (k.2 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
    have hk1 : k.1 = 0 := by exact_mod_cast (sq_eq_zero_iff.mp h1)
    have hk2 : k.2 = 0 := by exact_mod_cast (sq_eq_zero_iff.mp h2)
    exact hk (Prod.ext hk1 hk2)
  rw [Fin.sum_univ_two]
  unfold freqUnitDir
  simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
  rw [div_pow, div_pow, Real.sq_sqrt hpos.le, ← add_div]
  exact div_self hpos.ne'

/-- Paired `Bool` phase squared sum: `(√2 cos θ)² + (√2 sin θ)² = 2` at every grid point `c`. -/
public lemma discreteRealMode_bool_sq_sum (L : ℕ) (k : ℤ × ℤ) (c : Fin L × Fin L) :
    ∑ σ : Bool, (discreteRealMode L k σ c) ^ 2 = 2 := by
  rw [Fintype.sum_bool]
  unfold discreteRealMode
  set θ := 2 * Real.pi * ((k.1 : ℝ) * (c.1 : ℕ) + (k.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [mul_pow, mul_pow, hsq2]
  have htrig := Real.sin_sq_add_cos_sq θ
  linarith

/-- Opposite real paired Fourier mode for `g_i` (`v1.tex:541, 264–283`):
`σ = false` is `√2 sin(2π k·c / L)`, `σ = true` is `-√2 cos(2π k·c / L)`.
Matches the real pairing of `f_k ⊗ g_k + f_{-k} ⊗ g_{-k}` identically:
`d_S f_i` carries leading phase `-discreteRealModeOpp` (`-√2 sin θ` / `+√2 cos θ`), while
`d_S g_i` carries leading phase `+discreteRealMode` (`+√2 cos θ` / `+√2 sin θ`), sharing exact
phase with `f_i` in `eq:covclaim`. -/
noncomputable def discreteRealModeOpp (L : ℕ) (k : ℤ × ℤ) (σ : Bool) (c : Fin L × Fin L) : ℝ :=
  let θ := 2 * Real.pi * ((k.1 : ℝ) * (c.1 : ℕ) + (k.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ)
  match σ with
  | false => Real.sqrt 2 * Real.sin θ
  | true => -(Real.sqrt 2 * Real.cos θ)

/-- Exact signed-swap relation between `discreteRealModeOpp` and `discreteRealMode`. -/
public lemma discreteRealModeOpp_eq_swap (L : ℕ) (k : ℤ × ℤ) (σ : Bool) (c : Fin L × Fin L) :
    discreteRealModeOpp L k σ c =
      match σ with
      | false => discreteRealMode L k true c
      | true => -discreteRealMode L k false c := by
  cases σ <;> rfl

/-- Opposite-phase `Bool` squared sum: `(√2 sin θ)² + (-√2 cos θ)² = 2` at every grid point `c`. -/
public lemma discreteRealModeOpp_bool_sq_sum (L : ℕ) (k : ℤ × ℤ) (c : Fin L × Fin L) :
    ∑ σ : Bool, (discreteRealModeOpp L k σ c) ^ 2 = 2 := by
  rw [Fintype.sum_bool]
  simp only [discreteRealModeOpp_eq_swap, neg_sq]
  have h := discreteRealMode_bool_sq_sum L k c
  rw [Fintype.sum_bool] at h
  linarith

/-- Exact centered half-step difference identity for `f_i`-phase (`√2 cos θ` / `√2 sin θ`,
`v1.tex:264–283`):
`L * (φ_f(θ + h) - φ_f(θ - h)) = (2 * L * sin h) * (-φ_g(θ))`. -/
public lemma centered_diff_f_phase (L θ h : ℝ) (σ : Bool) :
    let φf : ℝ → ℝ := fun t => match σ with
      | false => Real.sqrt 2 * Real.cos t
      | true => Real.sqrt 2 * Real.sin t
    let φg : ℝ → ℝ := fun t => match σ with
      | false => Real.sqrt 2 * Real.sin t
      | true => -(Real.sqrt 2 * Real.cos t)
    L * (φf (θ + h) - φf (θ - h)) = (2 * L * Real.sin h) * (-φg θ) := by
  cases σ <;> dsimp only
  · rw [Real.cos_add, Real.cos_sub]; ring
  · rw [Real.sin_add, Real.sin_sub]; ring

/-- Exact centered half-step difference identity for opposite `g_i`-phase (`√2 sin θ` / `-√2 cos θ`,
`v1.tex:264–283`):
`L * (φ_g(θ + h) - φ_g(θ - h)) = (2 * L * sin h) * φ_f(θ)` (sharing exact phase with `f_i`!). -/
public lemma centered_diff_g_phase (L θ h : ℝ) (σ : Bool) :
    let φf : ℝ → ℝ := fun t => match σ with
      | false => Real.sqrt 2 * Real.cos t
      | true => Real.sqrt 2 * Real.sin t
    let φg : ℝ → ℝ := fun t => match σ with
      | false => Real.sqrt 2 * Real.sin t
      | true => -(Real.sqrt 2 * Real.cos t)
    L * (φg (θ + h) - φg (θ - h)) = (2 * L * Real.sin h) * φf θ := by
  cases σ <;> dsimp only
  · rw [Real.sin_add, Real.sin_sub]; ring
  · rw [Real.cos_add, Real.cos_sub]; ring

/-- Commutator tangent vector `w_i = [A · k̂, T_a]` for mode `i = (a, σ, k)`. -/
noncomputable def modeCommMat {M : PCMGroupRep} {M_cut K_cut : ℝ}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (i : OrderedModeIdx M M_cut K_cut) : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  matAd
    ((((i.2.2.1.1 : ℝ) / Real.sqrt (freqNormSq i.2.2.1) : ℝ) : ℂ) • A₁ +
     (((i.2.2.1.2 : ℝ) / Real.sqrt (freqNormSq i.2.2.1) : ℝ) : ℂ) • A₂)
    (T i.1)

/-- Orthonormal Parseval identity in `𝔤 = span ℝ (range T)`: for every `X ∈ span ℝ (range T)`,
`∑ b : Fin M.dim, (frobInner (T b) X)² = frobNormSq X`. -/
public lemma frobNormSq_eq_sum_frobInner_sq (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hX : X ∈ Submodule.span ℝ (Set.range T)) :
    ∑ b : Fin M.dim, (frobInner (T b) X) ^ 2 = frobNormSq X := by
  have hspan_exp : ∀ Y ∈ Submodule.span ℝ (Set.range T),
      Y = ∑ a : Fin M.dim, (frobInner (T a) Y : ℂ) • T a := by
    intro Y hY
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨a, rfl⟩
      symm; rw [Finset.sum_eq_single a]
      · simp [horth a a]
      · intro b _ hba; simp [horth b a, hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · symm; refine Finset.sum_eq_zero fun a _ => ?_
      have hz : frobInner (T a) 0 = 0 := by unfold frobInner; simp
      simp [hz]
    · intro x y _ _ ihx ihy
      conv_lhs => rw [ihx, ihy]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hadd : frobInner (T a) (x + y) = frobInner (T a) x + frobInner (T a) y := by
        unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      rw [hadd, Complex.ofReal_add, add_smul]
    · intro r x _ ihx
      conv_lhs => rw [ihx]
      change (r : ℂ) • ∑ a : Fin M.dim, (frobInner (T a) x : ℂ) • T a =
        ∑ a : Fin M.dim, (frobInner (T a) ((r : ℂ) • x) : ℂ) • T a
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsm : frobInner (T a) ((r : ℂ) • x) = r * frobInner (T a) x := by
        unfold frobInner
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hsm, Complex.ofReal_mul, smul_smul]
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
  symm
  conv_lhs => rw [hspan_exp X hX]
  unfold frobNormSq frobInner
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  rw [Finset.sum_eq_single a]
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    have h1 : (((T a)ᴴ * T a).trace).re = 1 := by simpa [frobInner] using horth a a
    rw [Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h1, htr_im0 a a]
    ring
  · intro b _ hba
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    have h1 : (((T a)ᴴ * T b).trace).re = 0 := by
      have := horth a b; simp [frobInner, Ne.symm hba] at this; exact this
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h1, htr_im0 a b]
    ring
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Concrete `f_i` leading-gradient contact vector on `CellNoiseIdx M L = (Fin L × Fin L) × (Fin 2 × Fin M.dim)`:
`modeContactU L m i (c, (μ, b)) = L⁻¹ * (χ_c * (-φ_g,i(c))) * k̂_μ * δ_{b, a_i}` (`v1.tex:541, 740–760`),
matching the centered half-step gradient `d_S f_i` of the real `f_i` phase (`cos/sin` → `-sin/cos`). -/
noncomputable def modeContactU {M : PCMGroupRep} {M_cut K_cut : ℝ} (L m : ℕ)
    (i : OrderedModeIdx M M_cut K_cut) (idx : CellNoiseIdx M L) : ℝ :=
  if idx.2.2 = i.1 then
    (L : ℝ)⁻¹ * (gridCutoff L m idx.1 * (-discreteRealModeOpp L i.2.2.1 i.2.1 idx.1)) *
      freqUnitDir i.2.2.1 idx.2.1
  else 0

/-- Concrete `g_i` leading-gradient contact vector on `CellNoiseIdx M L = (Fin L × Fin L) × (Fin 2 × Fin M.dim)`:
`modeContactV T A₁ A₂ L m i (c, (μ, b)) = L⁻¹ * |2π k|⁻¹ * (χ_c φ_f,i(c)) * k̂_μ * ⟨T_b, [A·k̂, T_{a_i}]⟩`
(`v1.tex:541, 740–760`), matching the centered half-step gradient `d_S g_i` of the opposite real `g_i`
phase (`sin / -cos` → `+cos / +sin`, sharing exact phase with `f_i`). -/
noncomputable def modeContactV {M : PCMGroupRep} {M_cut K_cut : ℝ}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (L m : ℕ)
    (i : OrderedModeIdx M M_cut K_cut) (idx : CellNoiseIdx M L) : ℝ :=
  (L : ℝ)⁻¹ * (freq2PiNorm i.2.2.1)⁻¹ *
    (gridCutoff L m idx.1 * discreteRealMode L i.2.2.1 i.2.1 idx.1) *
    freqUnitDir i.2.2.1 idx.2.1 *
    frobInner (T idx.2.2) (modeCommMat T A₁ A₂ i)

private lemma sum_prod_reorder_3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : (α × (β × γ)) → ℝ) :
    (∑ idx : α × (β × γ), f idx) = ∑ c : γ, ∑ b : β, ∑ a : α, f (a, (b, c)) := by
  calc (∑ idx : α × (β × γ), f idx)
      = ∑ a : α, ∑ p : β × γ, f (a, p) := Fintype.sum_prod_type _
    _ = ∑ a : α, ∑ b : β, ∑ c : γ, f (a, (b, c)) :=
        Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    _ = ∑ b : β, ∑ a : α, ∑ c : γ, f (a, (b, c)) := Finset.sum_comm
    _ = ∑ b : β, ∑ c : γ, ∑ a : α, f (a, (b, c)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c : γ, ∑ b : β, ∑ a : α, f (a, (b, c)) := Finset.sum_comm

/-- Exact Parseval synthesis bound for opposite-phase `modeContactU` with **exact constant `Csyn = 1`**
(`v1.tex:742–755`), proved directly from `DiscreteTrigAndParseval.discrete_cutoff_parseval_synthesis`
via the orthogonal signed `Bool`-phase swap `false ↦ true`, `true ↦ -false`! -/
public theorem modeContactU_parseval_synthesis
    (M : PCMGroupRep) {L m : ℕ} (hL : 0 < L)
    {M_cut K_cut : ℝ} (halias : K_cut < Real.pi * (L : ℝ))
    (z : OrderedModeIdx M M_cut K_cut → ℝ) :
    (∑ idx : CellNoiseIdx M L,
      (∑ i : OrderedModeIdx M M_cut K_cut, z i * modeContactU L m i idx) ^ 2) ≤
    1 * ∑ i : OrderedModeIdx M M_cut K_cut, (z i) ^ 2 := by
  rw [one_mul]
  have hχ : ∀ c : Fin L × Fin L, |gridCutoff L m c| ≤ 1 := fun c => by
    have hb := gridCutoff_bounds L m c
    rw [abs_of_nonneg hb.1]; exact hb.2
  -- Orthogonal signed-swap coefficient map: `zSwap (b, false, k) = z (b, true, k)`,
  -- `zSwap (b, true, k) = -z (b, false, k)`, matching `-discreteRealModeOpp` to `discreteRealMode`.
  let zSwap : Fin M.dim → Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut} → ℝ :=
    fun b p => match p.1 with
      | false => z (b, (true, p.2))
      | true => -z (b, (false, p.2))
  have hinner : ∀ (b : Fin M.dim) (μ : Fin 2) (c : Fin L × Fin L),
      (∑ i : OrderedModeIdx M M_cut K_cut, z i * modeContactU L m i (c, (μ, b))) ^ 2 =
      ((L : ℝ) ^ 2)⁻¹ *
        (∑ p : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
          (zSwap b p * freqUnitDir p.2.1 μ) *
            (gridCutoff L m c * discreteRealMode L p.2.1 p.1 c)) ^ 2 := by
    intro b μ c
    have hlin :
        (∑ i : OrderedModeIdx M M_cut K_cut, z i * modeContactU L m i (c, (μ, b))) =
        (L : ℝ)⁻¹ * ∑ p : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
          (zSwap b p * freqUnitDir p.2.1 μ) *
            (gridCutoff L m c * discreteRealMode L p.2.1 p.1 c) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        conv_lhs => rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fintype.sum_bool, Fintype.sum_bool]
        unfold modeContactU
        simp only [↓reduceIte, zSwap, discreteRealModeOpp_eq_swap]
        ring
      · intro a _ hab
        refine Finset.sum_eq_zero fun p _ => ?_
        unfold modeContactU; simp only [Ne.symm hab, ↓reduceIte, mul_zero]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hlin, mul_pow, inv_pow]
  have hreord :
      (∑ idx : CellNoiseIdx M L,
        (∑ i : OrderedModeIdx M M_cut K_cut, z i * modeContactU L m i idx) ^ 2) =
      ∑ b : Fin M.dim, ∑ μ : Fin 2,
        ((L : ℝ) ^ 2)⁻¹ *
          ∑ c : Fin L × Fin L,
            (∑ p : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
              (zSwap b p * freqUnitDir p.2.1 μ) *
                (gridCutoff L m c * discreteRealMode L p.2.1 p.1 c)) ^ 2 := by
    rw [sum_prod_reorder_3 (fun idx =>
      (∑ i : OrderedModeIdx M M_cut K_cut, z i * modeContactU L m i idx) ^ 2)]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => hinner b μ c
  rw [hreord]
  have hstep1 :
      (∑ b : Fin M.dim, ∑ μ : Fin 2,
        ((L : ℝ) ^ 2)⁻¹ *
          ∑ c : Fin L × Fin L,
            (∑ p : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
              (zSwap b p * freqUnitDir p.2.1 μ) *
                (gridCutoff L m c * discreteRealMode L p.2.1 p.1 c)) ^ 2) ≤
      ∑ b : Fin M.dim, ∑ μ : Fin 2,
        ∑ p : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
          (zSwap b p * freqUnitDir p.2.1 μ) ^ 2 :=
    Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun μ _ =>
      discrete_cutoff_parseval_synthesis hL halias (gridCutoff L m) hχ
        (fun p => zSwap b p * freqUnitDir p.2.1 μ)
  have hstep2 :
      (∑ b : Fin M.dim, ∑ μ : Fin 2,
        ∑ p : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
          (zSwap b p * freqUnitDir p.2.1 μ) ^ 2) =
      ∑ b : Fin M.dim, ∑ p : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
        (zSwap b p) ^ 2 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hk_ne : p.2.1 ≠ 0 := annulusInt_nonzero (Finset.mem_filter.mp p.2.2).1
    have hsq : ∑ μ : Fin 2, (zSwap b p * freqUnitDir p.2.1 μ) ^ 2 =
        (zSwap b p) ^ 2 * ∑ μ : Fin 2, (freqUnitDir p.2.1 μ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by ring
    rw [hsq, freqUnitDir_sq_sum hk_ne, mul_one]
  have hstep3 :
      (∑ b : Fin M.dim, ∑ p : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
        (zSwap b p) ^ 2) =
      ∑ i : OrderedModeIdx M M_cut K_cut, (z i) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool, Fintype.sum_bool]
    simp only [zSwap, neg_sq]; ring
  exact hstep1.trans (hstep2.trans hstep3).le

/-- Exact squared-norm identity for `modeContactV` (`v1.tex:758–764`):
`∑ i, ∑ idx, (modeContactV T A₁ A₂ L m i idx)² = (L⁻² ∑_c (gridCutoff L m c)²) * (M.cG / 2) * T_ann`! -/
public theorem modeContactV_norm_sq_eq
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hT_cas : ∀ (M_cut K_cut : ℝ) (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      A₁ ∈ Submodule.span ℝ (Set.range T) →
      A₂ ∈ Submodule.span ℝ (Set.range T) →
      (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, ∑ a : Fin M.dim,
        (freq2PiNormSq k)⁻¹ *
          frobNormSq
            (matAd
              ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
               (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
              (T a))) =
        (M.cG / 2) * (frobNormSq A₁ + frobNormSq A₂) * annulus2PiT M_cut K_cut)
    {M_cut K_cut : ℝ} (L m : ℕ)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T))
    (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1) :
    (∑ i : OrderedModeIdx M M_cut K_cut, ∑ idx : CellNoiseIdx M L,
      (modeContactV T A₁ A₂ L m i idx) ^ 2) =
    (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2) *
      ((M.cG / 2) * annulus2PiT M_cut K_cut) := by
  -- Closure of `matAd` on `span ℝ (range T)`
  have hmatAd_closed : ∀ X ∈ Submodule.span ℝ (Set.range T),
      ∀ Y ∈ Submodule.span ℝ (Set.range T), matAd X Y ∈ Submodule.span ℝ (Set.range T) := by
    intro X hX Y hY
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨a, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
      · rintro _ ⟨b, rfl⟩; exact hclosed a b
      · unfold matAd; simp
      · intro y₁ y₂ _ _ ih1 ih2
        have hadd : matAd (T a) (y₁ + y₂) = matAd (T a) y₁ + matAd (T a) y₂ := by
          unfold matAd; rw [Matrix.mul_add, Matrix.add_mul]; abel
        rw [hadd]; exact Submodule.add_mem _ ih1 ih2
      · intro r y _ ih
        have hsm : matAd (T a) ((r : ℂ) • y) = (r : ℂ) • matAd (T a) y := by
          unfold matAd; rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
        change matAd (T a) ((r : ℂ) • y) ∈ _
        rw [hsm]; exact Submodule.smul_mem _ r ih
    · unfold matAd; simp
    · intro x₁ x₂ _ _ ih1 ih2
      have hadd : matAd (x₁ + x₂) Y = matAd x₁ Y + matAd x₂ Y := by
        unfold matAd; rw [Matrix.add_mul, Matrix.mul_add]; abel
      rw [hadd]; exact Submodule.add_mem _ ih1 ih2
    · intro r x _ ih
      have hsm : matAd ((r : ℂ) • x) Y = (r : ℂ) • matAd x Y := by
        unfold matAd; rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      change matAd ((r : ℂ) • x) Y ∈ _
      rw [hsm]; exact Submodule.smul_mem _ r ih
  -- Compute per-mode `∑ idx, (modeContactV i idx)²`
  have hper_mode : ∀ i : OrderedModeIdx M M_cut K_cut,
      (∑ idx : CellNoiseIdx M L, (modeContactV T A₁ A₂ L m i idx) ^ 2) =
      (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        (gridCutoff L m c * discreteRealMode L i.2.2.1 i.2.1 c) ^ 2) *
      ((freq2PiNormSq i.2.2.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ i)) := by
    intro i
    have hk_ne : i.2.2.1 ≠ 0 := annulusInt_nonzero (Finset.mem_filter.mp i.2.2.2).1
    have hcomm_mem : modeCommMat T A₁ A₂ i ∈ Submodule.span ℝ (Set.range T) := by
      unfold modeCommMat
      refine hmatAd_closed _ ?_ (T i.1) (Submodule.subset_span ⟨i.1, rfl⟩)
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂)
    have hfn_sq : (freq2PiNorm i.2.2.1)⁻¹ ^ 2 = (freq2PiNormSq i.2.2.1)⁻¹ := by
      rw [inv_pow]
      congr 1
      unfold freq2PiNorm
      exact Real.sq_sqrt (by unfold freq2PiNormSq freqNormSq; positivity)
    rw [Fintype.sum_prod_type]
    have hsplit2 :
        (∑ c : Fin L × Fin L, ∑ p : Fin 2 × Fin M.dim, (modeContactV T A₁ A₂ L m i (c, p)) ^ 2) =
        ∑ c : Fin L × Fin L, ∑ μ : Fin 2, ∑ b : Fin M.dim,
          (modeContactV T A₁ A₂ L m i (c, (μ, b))) ^ 2 :=
      Finset.sum_congr rfl fun c _ => Fintype.sum_prod_type _
    rw [hsplit2]
    have hinner : ∀ c : Fin L × Fin L,
        (∑ μ : Fin 2, ∑ b : Fin M.dim, (modeContactV T A₁ A₂ L m i (c, (μ, b))) ^ 2) =
        ((L : ℝ) ^ 2)⁻¹ * (gridCutoff L m c * discreteRealMode L i.2.2.1 i.2.1 c) ^ 2 *
          ((freq2PiNormSq i.2.2.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ i)) := by
      intro c
      have hfac1 : ∀ μ : Fin 2,
          (∑ b : Fin M.dim, (modeContactV T A₁ A₂ L m i (c, (μ, b))) ^ 2) =
          (((L : ℝ) ^ 2)⁻¹ * (freq2PiNormSq i.2.2.1)⁻¹ *
            (gridCutoff L m c * discreteRealMode L i.2.2.1 i.2.1 c) ^ 2 *
            (freqUnitDir i.2.2.1 μ) ^ 2) *
          ∑ b : Fin M.dim, (frobInner (T b) (modeCommMat T A₁ A₂ i)) ^ 2 := by
        intro μ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        unfold modeContactV
        calc ((L : ℝ)⁻¹ * (freq2PiNorm i.2.2.1)⁻¹ *
                (gridCutoff L m c * discreteRealMode L i.2.2.1 i.2.1 c) *
                freqUnitDir i.2.2.1 μ * frobInner (T b) (modeCommMat T A₁ A₂ i)) ^ 2
            = ((L : ℝ) ^ 2)⁻¹ * ((freq2PiNorm i.2.2.1)⁻¹ ^ 2) *
                (gridCutoff L m c * discreteRealMode L i.2.2.1 i.2.1 c) ^ 2 *
                (freqUnitDir i.2.2.1 μ) ^ 2 *
                (frobInner (T b) (modeCommMat T A₁ A₂ i)) ^ 2 := by rw [inv_pow]; ring
          _ = _ := by rw [hfn_sq]
      simp_rw [hfac1, frobNormSq_eq_sum_frobInner_sq M T hskew horth _ hcomm_mem]
      rw [← Finset.sum_mul]
      have hfac2 :
          (∑ μ : Fin 2, ((L : ℝ) ^ 2)⁻¹ * (freq2PiNormSq i.2.2.1)⁻¹ *
            (gridCutoff L m c * discreteRealMode L i.2.2.1 i.2.1 c) ^ 2 *
            (freqUnitDir i.2.2.1 μ) ^ 2) =
          (((L : ℝ) ^ 2)⁻¹ * (freq2PiNormSq i.2.2.1)⁻¹ *
            (gridCutoff L m c * discreteRealMode L i.2.2.1 i.2.1 c) ^ 2) *
          ∑ μ : Fin 2, (freqUnitDir i.2.2.1 μ) ^ 2 := (Finset.mul_sum _ _ _).symm
      rw [hfac2, freqUnitDir_sq_sum hk_ne, mul_one]; ring
    simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [hper_mode]
  -- Pair `σ : Bool` using `discreteRealMode_bool_sq_sum` (`cos² + sin² = 1`)!
  rw [Fintype.sum_prod_type]
  have hsplit_idx :
      (∑ a : Fin M.dim, ∑ p : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
        (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          (gridCutoff L m c * discreteRealMode L p.2.1 p.1 c) ^ 2) *
        ((freq2PiNormSq p.2.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ (a, p)))) =
      ∑ a : Fin M.dim, ∑ σ : Bool, ∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
        (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          (gridCutoff L m c * discreteRealMode L k.1 σ c) ^ 2) *
        ((freq2PiNormSq k.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ (a, σ, k))) :=
    Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _
  rw [hsplit_idx, Finset.sum_comm]
  have hswap :
      (∑ σ : Bool, ∑ a : Fin M.dim, ∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
        (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          (gridCutoff L m c * discreteRealMode L k.1 σ c) ^ 2) *
        ((freq2PiNormSq k.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ (a, σ, k)))) =
      ∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut}, ∑ a : Fin M.dim,
        (∑ σ : Bool, ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          (gridCutoff L m c * discreteRealMode L k.1 σ c) ^ 2) *
        ((freq2PiNormSq k.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ (a, false, k))) := by
    have h1 : ∀ σ : Bool,
        (∑ a : Fin M.dim, ∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
          (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
            (gridCutoff L m c * discreteRealMode L k.1 σ c) ^ 2) *
          ((freq2PiNormSq k.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ (a, σ, k)))) =
        ∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut}, ∑ a : Fin M.dim,
          (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
            (gridCutoff L m c * discreteRealMode L k.1 σ c) ^ 2) *
          ((freq2PiNormSq k.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ (a, false, k))) := by
      intro σ; rw [Finset.sum_comm]; rfl
    rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
  rw [hswap]
  have hbool_sum : ∀ k : ℤ × ℤ,
      (∑ σ : Bool, ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        (gridCutoff L m c * discreteRealMode L k σ c) ^ 2) =
      2 * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2) := by
    intro k
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hc : ∀ c : Fin L × Fin L,
        (∑ σ : Bool, (gridCutoff L m c * discreteRealMode L k σ c) ^ 2) =
        2 * (gridCutoff L m c) ^ 2 := by
      intro c
      have hpull : (∑ σ : Bool, (gridCutoff L m c * discreteRealMode L k σ c) ^ 2) =
          (gridCutoff L m c) ^ 2 * ∑ σ : Bool, (discreteRealMode L k σ c) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hpull, discreteRealMode_bool_sq_sum]; ring
    simp_rw [hc, ← Finset.mul_sum]; ring
  simp_rw [hbool_sum]
  have hcas_eq :
      (∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut}, ∑ a : Fin M.dim,
        2 * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2) *
        ((freq2PiNormSq k.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ (a, false, k)))) =
      (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2) *
        (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, ∑ a : Fin M.dim,
          (freq2PiNormSq k)⁻¹ *
            frobNormSq
              (matAd
                ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
                 (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
                (T a))) := by
    have hcoe :
        (∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut}, ∑ _σ : Bool, ∑ a : Fin M.dim,
          (freq2PiNormSq k.1)⁻¹ *
            frobNormSq
              (matAd
                ((((k.1.1 : ℝ) / Real.sqrt (freqNormSq k.1) : ℝ) : ℂ) • A₁ +
                 (((k.1.2 : ℝ) / Real.sqrt (freqNormSq k.1) : ℝ) : ℂ) • A₂)
                (T a))) =
        ∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, ∑ a : Fin M.dim,
          (freq2PiNormSq k)⁻¹ *
            frobNormSq
              (matAd
                ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
                 (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
                (T a)) :=
      Finset.sum_coe_sort (halfAnnulusInt M_cut K_cut) (fun k : ℤ × ℤ =>
        ∑ _σ : Bool, ∑ a : Fin M.dim,
          (freq2PiNormSq k)⁻¹ *
            frobNormSq
              (matAd
                ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
                 (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
                (T a)))
    conv_rhs => rw [← hcoe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fintype.sum_bool, ← two_mul]
    conv_rhs => rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by unfold modeCommMat; ring
  rw [hcas_eq, hT_cas M_cut K_cut A₁ A₂ hA₁ hA₂, hunit]
  ring

/-- Concrete `Csyn * ∑ ‖V_i‖² ≤ Λ + C_V_err` bound (`Csyn = 1`) from `modeContactV_norm_sq_eq`
and `CutoffTrigBounds.gridCutoff_avg_sq_sub_cutoffIntegral`! -/
public theorem modeContactV_norm_sq_le_lambda_add
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hT_cas : ∀ (M_cut K_cut : ℝ) (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      A₁ ∈ Submodule.span ℝ (Set.range T) →
      A₂ ∈ Submodule.span ℝ (Set.range T) →
      (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, ∑ a : Fin M.dim,
        (freq2PiNormSq k)⁻¹ *
          frobNormSq
            (matAd
              ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
               (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
              (T a))) =
        (M.cG / 2) * (frobNormSq A₁ + frobNormSq A₂) * annulus2PiT M_cut K_cut)
    {M_cut K_cut : ℝ} {L m : ℕ} (hL : 0 < L)
    (hmT : (m : ℝ) * annulus2PiT M_cut K_cut ≤ (L : ℝ))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T))
    (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1) :
    1 * (∑ i : OrderedModeIdx M M_cut K_cut, ∑ idx : CellNoiseIdx M L,
      (modeContactV T A₁ A₂ L m i idx) ^ 2) ≤
    cutoffIntegral m * (M.cG / 2) * annulus2PiT M_cut K_cut + 8 * Real.pi * M.cG := by
  rw [one_mul, modeContactV_norm_sq_eq M T hskew horth hclosed hT_cas L m A₁ A₂ hA₁ hA₂ hunit]
  have hgrid := gridCutoff_avg_sq_sub_cutoffIntegral hL m
  have hle_avg : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2 ≤
      cutoffIntegral m + 16 * Real.pi * (m : ℝ) / (L : ℝ) := by
    have := (abs_le.mp hgrid).2; linarith
  have hT_nn : 0 ≤ annulus2PiT M_cut K_cut :=
    Finset.sum_nonneg fun k _ => by unfold freq2PiNormSq freqNormSq; positivity
  have hcGT_nn : 0 ≤ (M.cG / 2) * annulus2PiT M_cut K_cut :=
    mul_nonneg (by have := M.cG_pos; positivity) hT_nn
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hmul := mul_le_mul_of_nonneg_right hle_avg hcGT_nn
  have herr : (16 * Real.pi * (m : ℝ) / (L : ℝ)) * ((M.cG / 2) * annulus2PiT M_cut K_cut) ≤
      8 * Real.pi * M.cG := by
    have hrew : (16 * Real.pi * (m : ℝ) / (L : ℝ)) * ((M.cG / 2) * annulus2PiT M_cut K_cut) =
        (8 * Real.pi * M.cG) * (((m : ℝ) * annulus2PiT M_cut K_cut) / (L : ℝ)) := by ring
    rw [hrew]
    have hdiv : ((m : ℝ) * annulus2PiT M_cut K_cut) / (L : ℝ) ≤ 1 :=
      (div_le_one hL_pos).mpr hmT
    have h8_nn : 0 ≤ 8 * Real.pi * M.cG := by have := M.cG_pos; have := Real.pi_pos; positivity
    nlinarith only [hdiv, h8_nn]
  linarith only [hmul, herr]

/-! ### 2. Concrete `eq:covclaim` Assembly (`v1.tex:570–585`) -/

/-- Exact `eq:covclaim` deduction (`hcov_err ≤ C_eps / B²`):
given that each paired mode's second-derivative expectation `E[D_{g_i} D_{f_i} J_A]` matches
the concrete discrete-grid leading symbol `v * (L⁻² ∑_c (χ_c φ_i(c))²) * |2π k|⁻² ‖[A·k̂, T_a]‖²`
up to a total remainder `≤ rem_cov`, the continuous-cutoff covariance error `hcov_err` is bounded
by `rem_cov + v * (8 * Real.pi * M.cG) * (m * T_ann / L)`! -/
public theorem cov_err_le_of_grid_symbol_bound
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hT_cas : ∀ (M_cut K_cut : ℝ) (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      A₁ ∈ Submodule.span ℝ (Set.range T) →
      A₂ ∈ Submodule.span ℝ (Set.range T) →
      (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, ∑ a : Fin M.dim,
        (freq2PiNormSq k)⁻¹ *
          frobNormSq
            (matAd
              ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
               (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
              (T a))) =
        (M.cG / 2) * (frobNormSq A₁ + frobNormSq A₂) * annulus2PiT M_cut K_cut)
    {M_cut K_cut v rem_cov : ℝ} (hv : 0 ≤ v)
    {L m : ℕ} (hL : 0 < L)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T))
    (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
    (evalCov : OrderedModeIdx M M_cut K_cut → ℝ)
    (hgrid_err :
      (∑ i : OrderedModeIdx M M_cut K_cut,
        (v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
            (gridCutoff L m c * discreteRealMode L i.2.2.1 i.2.1 c) ^ 2) *
          (freq2PiNormSq i.2.2.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ i) - evalCov i)) ≤
      rem_cov) :
    (∑ i : OrderedModeIdx M M_cut K_cut,
      (v * cutoffIntegral m * (freq2PiNormSq i.2.2.1)⁻¹ *
        frobNormSq (modeCommMat T A₁ A₂ i) - evalCov i)) ≤
    rem_cov + v * (8 * Real.pi * M.cG) * ((m : ℝ) * annulus2PiT M_cut K_cut / (L : ℝ)) := by
  -- Evaluate the exact sum of the continuous symbol minus the discrete-grid symbol!
  have hsum_cont :
      (∑ i : OrderedModeIdx M M_cut K_cut,
        v * cutoffIntegral m * (freq2PiNormSq i.2.2.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ i)) =
      v * cutoffIntegral m * ((M.cG / 2) * annulus2PiT M_cut K_cut) := by
    rw [Fintype.sum_prod_type]
    have hsp :
        (∑ a : Fin M.dim, ∑ p : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
          v * cutoffIntegral m * (freq2PiNormSq p.2.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ (a, p))) =
        ∑ a : Fin M.dim, ∑ σ : Bool, ∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
          v * cutoffIntegral m * (freq2PiNormSq k.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ (a, σ, k)) :=
      Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    rw [hsp, Finset.sum_comm]
    have h1 : ∀ σ : Bool,
        (∑ a : Fin M.dim, ∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
          v * cutoffIntegral m * (freq2PiNormSq k.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ (a, σ, k))) =
        ∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut}, ∑ a : Fin M.dim,
          (v * cutoffIntegral m) * ((freq2PiNormSq k.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ (a, σ, k))) := by
      intro _; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_comm]
    have hfac :
        (∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut}, ∑ σ : Bool, ∑ a : Fin M.dim,
          (v * cutoffIntegral m) * ((freq2PiNormSq k.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ (a, σ, k)))) =
        (v * cutoffIntegral m) *
          ∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, ∑ a : Fin M.dim,
            (freq2PiNormSq k)⁻¹ *
              frobNormSq
                (matAd
                  ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
                   (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
                  (T a)) := by
      rw [← Finset.sum_coe_sort (halfAnnulusInt M_cut K_cut), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      rfl
    rw [hfac, hT_cas M_cut K_cut A₁ A₂ hA₁ hA₂, hunit]; ring
  have hsum_disc :
      (∑ i : OrderedModeIdx M M_cut K_cut,
        v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
            (gridCutoff L m c * discreteRealMode L i.2.2.1 i.2.1 c) ^ 2) *
          (freq2PiNormSq i.2.2.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ i)) =
      v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2) *
        ((M.cG / 2) * annulus2PiT M_cut K_cut) := by
    rw [Fintype.sum_prod_type]
    have hsp :
        (∑ a : Fin M.dim, ∑ p : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
          v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
              (gridCutoff L m c * discreteRealMode L p.2.1 p.1 c) ^ 2) *
            (freq2PiNormSq p.2.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ (a, p))) =
        ∑ a : Fin M.dim, ∑ σ : Bool, ∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
          v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
              (gridCutoff L m c * discreteRealMode L k.1 σ c) ^ 2) *
            (freq2PiNormSq k.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ (a, σ, k)) :=
      Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    rw [hsp, Finset.sum_comm]
    have h1 : ∀ σ : Bool,
        (∑ a : Fin M.dim, ∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
          v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
              (gridCutoff L m c * discreteRealMode L k.1 σ c) ^ 2) *
            (freq2PiNormSq k.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ (a, σ, k))) =
        ∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut}, ∑ a : Fin M.dim,
          v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
              (gridCutoff L m c * discreteRealMode L k.1 σ c) ^ 2) *
            ((freq2PiNormSq k.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ (a, false, k))) := by
      intro _; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by unfold modeCommMat; ring
    rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_comm]
    have hpair : ∀ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
        (∑ σ : Bool, ∑ a : Fin M.dim,
          v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
              (gridCutoff L m c * discreteRealMode L k.1 σ c) ^ 2) *
            ((freq2PiNormSq k.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ (a, false, k)))) =
        (v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2)) *
          (∑ _σ : Bool, ∑ a : Fin M.dim,
            (freq2PiNormSq k.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ (a, false, k))) := by
      intro k
      rw [Finset.sum_comm]
      have hinner : ∀ a : Fin M.dim,
          (∑ σ : Bool,
            v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
                (gridCutoff L m c * discreteRealMode L k.1 σ c) ^ 2) *
              ((freq2PiNormSq k.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ (a, false, k)))) =
          2 * (v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2)) *
            ((freq2PiNormSq k.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ (a, false, k))) := by
        intro a
        rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
        have hc : ∀ c : Fin L × Fin L,
            (∑ σ : Bool, (gridCutoff L m c * discreteRealMode L k.1 σ c) ^ 2) =
            2 * (gridCutoff L m c) ^ 2 := by
          intro c
          have hpull : (∑ σ : Bool, (gridCutoff L m c * discreteRealMode L k.1 σ c) ^ 2) =
              (gridCutoff L m c) ^ 2 * ∑ σ : Bool, (discreteRealMode L k.1 σ c) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hpull, discreteRealMode_bool_sq_sum]; ring
        simp_rw [hc, ← Finset.mul_sum]; ring
      simp_rw [hinner, Fintype.sum_bool, ← two_mul]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring
    simp_rw [hpair]
    rw [← Finset.mul_sum]
    have hcoe := Finset.sum_coe_sort (halfAnnulusInt M_cut K_cut) (fun k =>
      ∑ _σ : Bool, ∑ a : Fin M.dim,
        (freq2PiNormSq k)⁻¹ *
          frobNormSq
            (matAd
              ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
               (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
              (T a)))
    change (v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2)) *
        (∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut}, ∑ _σ : Bool, ∑ a : Fin M.dim,
          (freq2PiNormSq k.1)⁻¹ *
            frobNormSq
              (matAd
                ((((k.1.1 : ℝ) / Real.sqrt (freqNormSq k.1) : ℝ) : ℂ) • A₁ +
                 (((k.1.2 : ℝ) / Real.sqrt (freqNormSq k.1) : ℝ) : ℂ) • A₂)
                (T a))) = _
    rw [hcoe, hT_cas M_cut K_cut A₁ A₂ hA₁ hA₂, hunit]; ring
  rw [Finset.sum_sub_distrib, hsum_cont]
  rw [Finset.sum_sub_distrib, hsum_disc] at hgrid_err
  have hgrid := gridCutoff_avg_sq_sub_cutoffIntegral hL m
  have hdiff_cut : cutoffIntegral m - (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2) ≤
      16 * Real.pi * (m : ℝ) / (L : ℝ) := by
    have := (abs_le.mp hgrid).1; linarith
  have hT_nn : 0 ≤ annulus2PiT M_cut K_cut :=
    Finset.sum_nonneg fun k _ => by unfold freq2PiNormSq freqNormSq; positivity
  have hcoef_nn : 0 ≤ v * ((M.cG / 2) * annulus2PiT M_cut K_cut) :=
    mul_nonneg hv (mul_nonneg (by have := M.cG_pos; positivity) hT_nn)
  have hmul := mul_le_mul_of_nonneg_right hdiff_cut hcoef_nn
  have hrew : (16 * Real.pi * (m : ℝ) / (L : ℝ)) * (v * ((M.cG / 2) * annulus2PiT M_cut K_cut)) =
      v * (8 * Real.pi * M.cG) * ((m : ℝ) * annulus2PiT M_cut K_cut / (L : ℝ)) := by ring
  linarith only [hgrid_err, hmul, hrew]

/-! ### 3. Concrete Reciprocal-Weighted Ordered Five-Term Remainder Reduction (`v1.tex:593–765`) -/

private lemma orderedModeFreq_pos {M : PCMGroupRep} {M_cut K_cut : ℝ}
    (i : OrderedModeIdx M M_cut K_cut) : 0 < orderedModeFreq i := by
  unfold orderedModeFreq freq2PiNorm freq2PiNormSq freqNormSq
  have hne := annulusInt_nonzero (Finset.mem_filter.mp i.2.2.2).1
  have hsq_pos : 0 < (i.2.2.1.1 : ℝ) ^ 2 + (i.2.2.1.2 : ℝ) ^ 2 := by
    by_contra hle; push Not at hle
    have h1 : (i.2.2.1.1 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (i.2.2.1.1 : ℝ), sq_nonneg (i.2.2.1.2 : ℝ)]
    have h2 : (i.2.2.1.2 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (i.2.2.1.1 : ℝ), sq_nonneg (i.2.2.1.2 : ℝ)]
    exact hne (Prod.ext (by exact_mod_cast (sq_eq_zero_iff.mp h1))
      (by exact_mod_cast (sq_eq_zero_iff.mp h2)))
  exact Real.sqrt_pos.mpr (mul_pos (by positivity) hsq_pos)

/-- Exact reciprocal-weighted ordered five-term remainder reduction (`v1.tex:593–765`) combining:
- Terms 1 & 2 exact residual expansion (`D_f Z_f = v ⟨U_i, U_j⟩ + Eff`, etc.) + reciprocal-weighted
  `finset_L2_cauchy_schwarz` with weights **`(p * q)⁻¹` on `Eff²`, `p * q` on `Egg²`**, and
  **`p / q` on `Egf²`, `q / p` on `Efg²`** (`v1.tex:676–740`, matching `eq:bracketpair` uniformly
  at both zero and nonzero coupling),
- Terms 3 & 4 exact split `D_g D_f Z = c + Curr + Err`: cancels deterministic `c` via
  `score_const_mul_mean_zero`, preserves the **actual signed mixed Ward expectations**
  `E[Z(g_j) Curr3]` and `E[Z(f_j) Curr4]` (`v1.tex:264–283, 625–657`), and integrates `Err3`/`Err4`
  once more by `alg.ibp` (`eq:score`) to `E[D_{g_j} Err3]` and `E[D_{f_j} Err4]` (`v1.tex:620–625`),
- Term 5 ordered expectation sum! -/
public theorem ordered_five_term_rem_of_L2_decomp
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M : PCMGroupRep} {M_cut K_cut v : ℝ}
    (alg : ScoreDerivAlgebra Ω P (Bool × OrderedModeIdx M M_cut K_cut))
    {d_cont : ℕ} (U V : OrderedModeIdx M M_cut K_cut → Fin d_cont → ℝ)
    -- Deterministic contact constants subtracted from Terms 3 & 4 via `score_const_mul_mean_zero`
    (c3 c4 : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ)
    -- Non-contact residuals for Terms 1 & 2
    (Eff Egg Egf Efg : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → Ω → ℝ)
    -- Smooth nested-bracket currents and higher-order errors for Terms 3 & 4
    (Curr3 Err3 Curr4 Err4 : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → Ω → ℝ)
    (hEff_eq : ∀ i j ω, alg.D (false, i) (alg.Z (false, j)) ω =
      v * (∑ m : Fin d_cont, U i m * U j m) + Eff i j ω)
    (hEgg_eq : ∀ i j ω, alg.D (true, i) (alg.Z (true, j)) ω =
      v * (∑ n : Fin d_cont, V i n * V j n) + Egg i j ω)
    (hEgf_eq : ∀ i j ω, alg.D (true, i) (alg.Z (false, j)) ω =
      v * (∑ m : Fin d_cont, V i m * U j m) + Egf i j ω)
    (hEfg_eq : ∀ i j ω, alg.D (false, i) (alg.Z (true, j)) ω =
      v * (∑ n : Fin d_cont, U i n * V j n) + Efg i j ω)
    (hD3_eq : ∀ i j ω, alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω =
      c3 i j + Curr3 i j ω + Err3 i j ω)
    (hD4_eq : ∀ i j ω, alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω =
      c4 i j + Curr4 i j ω + Err4 i j ω)
    -- `L²(P)` membership of Terms 1–2 residuals & smoothness of Terms 3–4 currents and errors
    (hEff_L2 : ∀ i j, MemLp (Eff i j) 2 P)
    (hEgg_L2 : ∀ i j, MemLp (Egg i j) 2 P)
    (hEgf_L2 : ∀ i j, MemLp (Egf i j) 2 P)
    (hEfg_L2 : ∀ i j, MemLp (Efg i j) 2 P)
    (hCurr3_sm : ∀ i j, alg.Smooth (Curr3 i j))
    (hErr3_sm : ∀ i j, alg.Smooth (Err3 i j))
    (hCurr4_sm : ∀ i j, alg.Smooth (Curr4 i j))
    (hErr4_sm : ∀ i j, alg.Smooth (Err4 i j))
    -- Concrete scalar bounds on each piece over ordered pairs `S_ord := {(i, j) | p_j ≤ p_i}`
    (B_lin B_ff B_gg B_gf B_fg B_3_ward B_3_err B_4_ward B_4_err B_5 : ℝ)
    (hB_lin :
      let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
        if orderedModeFreq j < orderedModeFreq i then 2
        else if orderedModeFreq i = orderedModeFreq j then 1 else 0
      (∑ i, ∑ j, w i j *
        (v * (∑ m : Fin d_cont, U i m * U j m) * (∫ ω, Egg i j ω ∂P) +
         v * (∑ n : Fin d_cont, V i n * V j n) * (∫ ω, Eff i j ω ∂P) +
         v * (∑ m : Fin d_cont, V i m * U j m) * (∫ ω, Efg i j ω ∂P) +
         v * (∑ n : Fin d_cont, U i n * V j n) * (∫ ω, Egf i j ω ∂P))) ≤ B_lin)
    (hB_ff : (∑ p ∈ (Finset.univ : Finset (OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut)).filter
        (fun p => orderedModeFreq p.2 ≤ orderedModeFreq p.1),
        (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹ * ∫ ω, Eff p.1 p.2 ω ^ 2 ∂P) ≤ B_ff)
    (hB_gg : (∑ p ∈ (Finset.univ : Finset (OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut)).filter
        (fun p => orderedModeFreq p.2 ≤ orderedModeFreq p.1),
        (orderedModeFreq p.1 * orderedModeFreq p.2) * ∫ ω, Egg p.1 p.2 ω ^ 2 ∂P) ≤ B_gg)
    (hB_gf : (∑ p ∈ (Finset.univ : Finset (OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut)).filter
        (fun p => orderedModeFreq p.2 ≤ orderedModeFreq p.1),
        (orderedModeFreq p.1 / orderedModeFreq p.2) * ∫ ω, Egf p.1 p.2 ω ^ 2 ∂P) ≤ B_gf)
    (hB_fg : (∑ p ∈ (Finset.univ : Finset (OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut)).filter
        (fun p => orderedModeFreq p.2 ≤ orderedModeFreq p.1),
        (orderedModeFreq p.2 / orderedModeFreq p.1) * ∫ ω, Efg p.1 p.2 ω ^ 2 ∂P) ≤ B_fg)
    (hB_3_ward :
      let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
        if orderedModeFreq j < orderedModeFreq i then 2
        else if orderedModeFreq i = orderedModeFreq j then 1 else 0
      (∑ i, ∑ j, w i j * (∫ ω, alg.Z (true, j) ω * Curr3 i j ω ∂P)) ≤ B_3_ward)
    (hB_3_err :
      let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
        if orderedModeFreq j < orderedModeFreq i then 2
        else if orderedModeFreq i = orderedModeFreq j then 1 else 0
      (∑ i, ∑ j, w i j * (∫ ω, alg.D (true, j) (Err3 i j) ω ∂P)) ≤ B_3_err)
    (hB_4_ward :
      let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
        if orderedModeFreq j < orderedModeFreq i then 2
        else if orderedModeFreq i = orderedModeFreq j then 1 else 0
      (∑ i, ∑ j, w i j * (∫ ω, alg.Z (false, j) ω * Curr4 i j ω ∂P)) ≤ B_4_ward)
    (hB_4_err :
      let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
        if orderedModeFreq j < orderedModeFreq i then 2
        else if orderedModeFreq i = orderedModeFreq j then 1 else 0
      (∑ i, ∑ j, w i j * (∫ ω, alg.D (false, j) (Err4 i j) ω ∂P)) ≤ B_4_err)
    (hB_5 :
      let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
        if orderedModeFreq j < orderedModeFreq i then 2
        else if orderedModeFreq i = orderedModeFreq j then 1 else 0
      (∑ i, ∑ j, w i j * (-∫ ω, alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω ∂P)) ≤ B_5) :
    (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
      let w := if orderedModeFreq j < orderedModeFreq i then (2 : ℝ)
               else if orderedModeFreq i = orderedModeFreq j then 1 else 0
      w * (∫ ω, (alg.D (false, i) (alg.Z (false, j)) ω * alg.D (true, i) (alg.Z (true, j)) ω +
          alg.D (true, i) (alg.Z (false, j)) ω * alg.D (false, i) (alg.Z (true, j)) ω) ∂P -
        v ^ 2 * ((∑ m : Fin d_cont, U i m * U j m) * (∑ n : Fin d_cont, V i n * V j n) +
          (∑ m : Fin d_cont, V i m * U j m) * (∑ n : Fin d_cont, U i n * V j n)))) +
    (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
      let w := if orderedModeFreq j < orderedModeFreq i then (2 : ℝ)
               else if orderedModeFreq i = orderedModeFreq j then 1 else 0
      w * ∫ ω, (alg.Z (true, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω +
          alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω -
          alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω) ∂P) ≤
    B_lin + 2 * (Real.sqrt B_ff * Real.sqrt B_gg + Real.sqrt B_gf * Real.sqrt B_fg) +
      B_3_ward + B_3_err + B_4_ward + B_4_err + B_5 := by
  let S_ord : Finset (OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut) :=
    Finset.univ.filter (fun p => orderedModeFreq p.2 ≤ orderedModeFreq p.1)
  let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
    if orderedModeFreq j < orderedModeFreq i then 2
    else if orderedModeFreq i = orderedModeFreq j then 1 else 0
  have hw_bound : ∀ i j, 0 ≤ w i j ∧ (orderedModeFreq j ≤ orderedModeFreq i → w i j ≤ 2) ∧
      (¬ orderedModeFreq j ≤ orderedModeFreq i → w i j = 0) := by
    intro i j
    dsimp only [w]
    refine ⟨by split_ifs <;> norm_num, fun _ => by split_ifs <;> norm_num, fun hnot => ?_⟩
    have h1 : ¬ orderedModeFreq j < orderedModeFreq i := fun h => hnot h.le
    have h2 : ¬ orderedModeFreq i = orderedModeFreq j := fun h => hnot h.ge
    simp [h1, h2]
  -- Helper: collapse `∑ i, ∑ j, w i j * g (i, j) ≤ 2 * ∑ p ∈ S_ord, |g p|`
  have hord_le_two : ∀ g : (OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut) → ℝ,
      (∑ i, ∑ j, w i j * g (i, j)) ≤ 2 * ∑ p ∈ S_ord, |g p| := by
    intro g
    rw [← Fintype.sum_prod_type', Finset.mul_sum]
    calc ∑ p : OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut, w p.1 p.2 * g p
        ≤ ∑ p : OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut,
            if orderedModeFreq p.2 ≤ orderedModeFreq p.1 then 2 * |g p| else 0 := by
          refine Finset.sum_le_sum fun p _ => ?_
          by_cases hle : orderedModeFreq p.2 ≤ orderedModeFreq p.1
          · simp only [hle, ↓reduceIte]
            calc w p.1 p.2 * g p ≤ w p.1 p.2 * |g p| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) (hw_bound p.1 p.2).1
              _ ≤ 2 * |g p| := mul_le_mul_of_nonneg_right ((hw_bound p.1 p.2).2.1 hle) (abs_nonneg _)
          · simp only [hle, ↓reduceIte, (hw_bound p.1 p.2).2.2 hle, zero_mul, le_rfl]
      _ = ∑ p ∈ S_ord, 2 * |g p| := by
          dsimp only [S_ord]; rw [Finset.sum_filter]
  -- Part A: Expand Terms 1 & 2 into `B_lin + E[Eff * Egg] + E[Egf * Efg]`
  have hT12_pt : ∀ i j,
      (∫ ω, (alg.D (false, i) (alg.Z (false, j)) ω * alg.D (true, i) (alg.Z (true, j)) ω +
          alg.D (true, i) (alg.Z (false, j)) ω * alg.D (false, i) (alg.Z (true, j)) ω) ∂P -
        v ^ 2 * ((∑ m : Fin d_cont, U i m * U j m) * (∑ n : Fin d_cont, V i n * V j n) +
          (∑ m : Fin d_cont, V i m * U j m) * (∑ n : Fin d_cont, U i n * V j n))) =
      (v * (∑ m : Fin d_cont, U i m * U j m) * (∫ ω, Egg i j ω ∂P) +
       v * (∑ n : Fin d_cont, V i n * V j n) * (∫ ω, Eff i j ω ∂P) +
       v * (∑ m : Fin d_cont, V i m * U j m) * (∫ ω, Efg i j ω ∂P) +
       v * (∑ n : Fin d_cont, U i n * V j n) * (∫ ω, Egf i j ω ∂P)) +
      (∫ ω, Eff i j ω * Egg i j ω ∂P) + (∫ ω, Egf i j ω * Efg i j ω ∂P) := by
    intro i j
    set c1 := v * (∑ m : Fin d_cont, U i m * U j m)
    set c2 := v * (∑ n : Fin d_cont, V i n * V j n)
    set c3' := v * (∑ m : Fin d_cont, V i m * U j m)
    set c4' := v * (∑ n : Fin d_cont, U i n * V j n)
    have hint_ff : Integrable (Eff i j) P := (hEff_L2 i j).integrable one_le_two
    have hint_gg : Integrable (Egg i j) P := (hEgg_L2 i j).integrable one_le_two
    have hint_gf : Integrable (Egf i j) P := (hEgf_L2 i j).integrable one_le_two
    have hint_fg : Integrable (Efg i j) P := (hEfg_L2 i j).integrable one_le_two
    have hint_ffgg : Integrable (fun ω => Eff i j ω * Egg i j ω) P :=
      (hEff_L2 i j).integrable_mul (hEgg_L2 i j)
    have hint_gffg : Integrable (fun ω => Egf i j ω * Efg i j ω) P :=
      (hEgf_L2 i j).integrable_mul (hEfg_L2 i j)
    have hexp :
        (fun ω => alg.D (false, i) (alg.Z (false, j)) ω * alg.D (true, i) (alg.Z (true, j)) ω +
            alg.D (true, i) (alg.Z (false, j)) ω * alg.D (false, i) (alg.Z (true, j)) ω) =
        fun ω => (c1 * c2 + c3' * c4') +
          (c1 * Egg i j ω + c2 * Eff i j ω + c3' * Efg i j ω + c4' * Egf i j ω) +
          (Eff i j ω * Egg i j ω + Egf i j ω * Efg i j ω) := by
      funext ω
      rw [hEff_eq i j ω, hEgg_eq i j ω, hEgf_eq i j ω, hEfg_eq i j ω]
      dsimp only [c1, c2, c3', c4']; ring
    rw [hexp]
    have hI1a : Integrable (fun ω => c1 * Egg i j ω + c2 * Eff i j ω) P :=
      (hint_gg.const_mul c1).add (hint_ff.const_mul c2)
    have hI1b : Integrable (fun ω => c1 * Egg i j ω + c2 * Eff i j ω + c3' * Efg i j ω) P :=
      hI1a.add (hint_fg.const_mul c3')
    have hI1 : Integrable (fun ω => c1 * Egg i j ω + c2 * Eff i j ω + c3' * Efg i j ω + c4' * Egf i j ω) P :=
      hI1b.add (hint_gf.const_mul c4')
    have hI01 : Integrable (fun ω => (c1 * c2 + c3' * c4') +
        (c1 * Egg i j ω + c2 * Eff i j ω + c3' * Efg i j ω + c4' * Egf i j ω)) P :=
      (integrable_const _).add hI1
    have hI2 : Integrable (fun ω => Eff i j ω * Egg i j ω + Egf i j ω * Efg i j ω) P :=
      hint_ffgg.add hint_gffg
    rw [integral_add hI01 hI2,
      integral_add (integrable_const _) hI1,
      integral_const, probReal_univ, one_smul,
      integral_add hI1b (hint_gf.const_mul c4'),
      integral_add hI1a (hint_fg.const_mul c3'),
      integral_add (hint_gg.const_mul c1) (hint_ff.const_mul c2),
      integral_add hint_ffgg hint_gffg,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    dsimp only [c1, c2, c3', c4']; ring
  -- Part B: Expand Terms 3, 4, 5 using `score_const_mul_mean_zero` + `alg.ibp` (`v1.tex:615–657`)
  have hT345_pt : ∀ i j,
      (∫ ω, (alg.Z (true, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω +
          alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω -
          alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω) ∂P) =
      (∫ ω, alg.Z (true, j) ω * Curr3 i j ω ∂P) +
      (∫ ω, alg.D (true, j) (Err3 i j) ω ∂P) +
      (∫ ω, alg.Z (false, j) ω * Curr4 i j ω ∂P) +
      (∫ ω, alg.D (false, j) (Err4 i j) ω ∂P) +
      (-∫ ω, alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω ∂P) := by
    intro i j
    have hZ3_0 : ∫ ω, alg.Z (true, j) ω * c3 i j ∂P = 0 :=
      score_const_mul_mean_zero alg (true, j) (c3 i j)
    have hZ4_0 : ∫ ω, alg.Z (false, j) ω * c4 i j ∂P = 0 :=
      score_const_mul_mean_zero alg (false, j) (c4 i j)
    have hi3 : Integrable (fun ω => alg.Z (true, j) ω *
        alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω) P :=
      alg.smooth_integrable (alg.smooth_mul (alg.smooth_Z _)
        (alg.smooth_D _ (alg.smooth_D _ (alg.smooth_Z _))))
    have hi4 : Integrable (fun ω => alg.Z (false, j) ω *
        alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω) P :=
      alg.smooth_integrable (alg.smooth_mul (alg.smooth_Z _)
        (alg.smooth_D _ (alg.smooth_D _ (alg.smooth_Z _))))
    have hi5 : Integrable (fun ω =>
        alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω) P :=
      alg.smooth_integrable (alg.smooth_D _ (alg.smooth_D _ (alg.smooth_D _ (alg.smooth_Z _))))
    have hrew3 :
        (∫ ω, alg.Z (true, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω ∂P) =
        (∫ ω, alg.Z (true, j) ω * Curr3 i j ω ∂P) +
        (∫ ω, alg.D (true, j) (Err3 i j) ω ∂P) := by
      have hexp3 : (fun ω => alg.Z (true, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω) =
          fun ω => (alg.Z (true, j) ω * c3 i j + alg.Z (true, j) ω * Curr3 i j ω) +
            alg.Z (true, j) ω * Err3 i j ω := by
        funext ω; rw [hD3_eq i j ω]; ring
      have hc3_i : Integrable (fun ω => alg.Z (true, j) ω * c3 i j) P :=
        alg.smooth_integrable (alg.smooth_mul (alg.smooth_Z _) (alg.smooth_const _))
      have hCu3_i : Integrable (fun ω => alg.Z (true, j) ω * Curr3 i j ω) P :=
        alg.smooth_integrable (alg.smooth_mul (alg.smooth_Z _) (hCurr3_sm i j))
      have hEr3_i : Integrable (fun ω => alg.Z (true, j) ω * Err3 i j ω) P :=
        alg.smooth_integrable (alg.smooth_mul (alg.smooth_Z _) (hErr3_sm i j))
      have hc3Cu3_i : Integrable (fun ω => alg.Z (true, j) ω * c3 i j + alg.Z (true, j) ω * Curr3 i j ω) P :=
        hc3_i.add hCu3_i
      rw [hexp3, integral_add hc3Cu3_i hEr3_i, integral_add hc3_i hCu3_i,
        hZ3_0, zero_add, ← alg.ibp (true, j) (hErr3_sm i j)]
    have hrew4 :
        (∫ ω, alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω ∂P) =
        (∫ ω, alg.Z (false, j) ω * Curr4 i j ω ∂P) +
        (∫ ω, alg.D (false, j) (Err4 i j) ω ∂P) := by
      have hexp4 : (fun ω => alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω) =
          fun ω => (alg.Z (false, j) ω * c4 i j + alg.Z (false, j) ω * Curr4 i j ω) +
            alg.Z (false, j) ω * Err4 i j ω := by
        funext ω; rw [hD4_eq i j ω]; ring
      have hc4_i : Integrable (fun ω => alg.Z (false, j) ω * c4 i j) P :=
        alg.smooth_integrable (alg.smooth_mul (alg.smooth_Z _) (alg.smooth_const _))
      have hCu4_i : Integrable (fun ω => alg.Z (false, j) ω * Curr4 i j ω) P :=
        alg.smooth_integrable (alg.smooth_mul (alg.smooth_Z _) (hCurr4_sm i j))
      have hEr4_i : Integrable (fun ω => alg.Z (false, j) ω * Err4 i j ω) P :=
        alg.smooth_integrable (alg.smooth_mul (alg.smooth_Z _) (hErr4_sm i j))
      have hc4Cu4_i : Integrable (fun ω => alg.Z (false, j) ω * c4 i j + alg.Z (false, j) ω * Curr4 i j ω) P :=
        hc4_i.add hCu4_i
      rw [hexp4, integral_add hc4Cu4_i hEr4_i, integral_add hc4_i hCu4_i,
        hZ4_0, zero_add, ← alg.ibp (false, j) (hErr4_sm i j)]
    have hi34 : Integrable (fun ω => alg.Z (true, j) ω *
        alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω +
        alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω) P :=
      hi3.add hi4
    rw [integral_sub hi34 hi5, integral_add hi3 hi4, hrew3, hrew4]
    ring
  -- Apply reciprocal-weighted `finset_L2_cauchy_schwarz` on `S_ord` to Terms 1 & 2!
  have hCS1 : (∑ p ∈ S_ord, |∫ ω, Eff p.1 p.2 ω * Egg p.1 p.2 ω ∂P|) ≤
      Real.sqrt B_ff * Real.sqrt B_gg := by
    have hcs := finset_L2_cauchy_schwarz P S_ord
      (fun p ω => Real.sqrt ((orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹) * Eff p.1 p.2 ω)
      (fun p ω => Real.sqrt (orderedModeFreq p.1 * orderedModeFreq p.2) * Egg p.1 p.2 ω)
      (fun p _ => (hEff_L2 p.1 p.2).const_mul _)
      (fun p _ => (hEgg_L2 p.1 p.2).const_mul _)
    have hprod_eq : ∀ p : OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut,
        (fun ω => (Real.sqrt ((orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹) * Eff p.1 p.2 ω) *
          (Real.sqrt (orderedModeFreq p.1 * orderedModeFreq p.2) * Egg p.1 p.2 ω)) =
        fun ω => Eff p.1 p.2 ω * Egg p.1 p.2 ω := by
      intro p; funext ω
      have hpq : 0 < orderedModeFreq p.1 * orderedModeFreq p.2 :=
        mul_pos (orderedModeFreq_pos p.1) (orderedModeFreq_pos p.2)
      have hcancel : Real.sqrt ((orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹) *
          Real.sqrt (orderedModeFreq p.1 * orderedModeFreq p.2) = 1 := by
        rw [← Real.sqrt_mul (inv_nonneg.mpr hpq.le), inv_mul_cancel₀ hpq.ne', Real.sqrt_one]
      calc (Real.sqrt ((orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹) * Eff p.1 p.2 ω) *
              (Real.sqrt (orderedModeFreq p.1 * orderedModeFreq p.2) * Egg p.1 p.2 ω)
          = (Real.sqrt ((orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹) *
              Real.sqrt (orderedModeFreq p.1 * orderedModeFreq p.2)) *
              (Eff p.1 p.2 ω * Egg p.1 p.2 ω) := by ring
        _ = Eff p.1 p.2 ω * Egg p.1 p.2 ω := by rw [hcancel, one_mul]
    simp_rw [hprod_eq] at hcs
    have hL : (∑ p ∈ S_ord, ∫ ω, (Real.sqrt ((orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹) * Eff p.1 p.2 ω) ^ 2 ∂P) ≤
        B_ff := by
      have heq : ∀ p : OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut,
          (∫ ω, (Real.sqrt ((orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹) * Eff p.1 p.2 ω) ^ 2 ∂P) =
          (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹ * ∫ ω, Eff p.1 p.2 ω ^ 2 ∂P := fun p => by
        have hpq : 0 ≤ (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹ :=
          inv_nonneg.mpr (mul_nonneg (orderedModeFreq_pos p.1).le (orderedModeFreq_pos p.2).le)
        simp_rw [mul_pow, Real.sq_sqrt hpq, integral_const_mul]
      simp_rw [heq]; exact hB_ff
    have hR : (∑ p ∈ S_ord, ∫ ω, (Real.sqrt (orderedModeFreq p.1 * orderedModeFreq p.2) * Egg p.1 p.2 ω) ^ 2 ∂P) ≤
        B_gg := by
      have heq : ∀ p : OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut,
          (∫ ω, (Real.sqrt (orderedModeFreq p.1 * orderedModeFreq p.2) * Egg p.1 p.2 ω) ^ 2 ∂P) =
          (orderedModeFreq p.1 * orderedModeFreq p.2) * ∫ ω, Egg p.1 p.2 ω ^ 2 ∂P := fun p => by
        have hpq : 0 ≤ orderedModeFreq p.1 * orderedModeFreq p.2 :=
          mul_nonneg (orderedModeFreq_pos p.1).le (orderedModeFreq_pos p.2).le
        simp_rw [mul_pow, Real.sq_sqrt hpq, integral_const_mul]
      simp_rw [heq]; exact hB_gg
    exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hL) (Real.sqrt_le_sqrt hR)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hCS2 : (∑ p ∈ S_ord, |∫ ω, Egf p.1 p.2 ω * Efg p.1 p.2 ω ∂P|) ≤
      Real.sqrt B_gf * Real.sqrt B_fg := by
    have hcs := finset_L2_cauchy_schwarz P S_ord
      (fun p ω => Real.sqrt (orderedModeFreq p.1 / orderedModeFreq p.2) * Egf p.1 p.2 ω)
      (fun p ω => Real.sqrt (orderedModeFreq p.2 / orderedModeFreq p.1) * Efg p.1 p.2 ω)
      (fun p _ => (hEgf_L2 p.1 p.2).const_mul _)
      (fun p _ => (hEfg_L2 p.1 p.2).const_mul _)
    have hprod_eq : ∀ p : OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut,
        (fun ω => (Real.sqrt (orderedModeFreq p.1 / orderedModeFreq p.2) * Egf p.1 p.2 ω) *
          (Real.sqrt (orderedModeFreq p.2 / orderedModeFreq p.1) * Efg p.1 p.2 ω)) =
        fun ω => Egf p.1 p.2 ω * Efg p.1 p.2 ω := by
      intro p; funext ω
      have hp := orderedModeFreq_pos p.1
      have hq := orderedModeFreq_pos p.2
      have hcancel : Real.sqrt (orderedModeFreq p.1 / orderedModeFreq p.2) *
          Real.sqrt (orderedModeFreq p.2 / orderedModeFreq p.1) = 1 := by
        have hmul1 : orderedModeFreq p.1 / orderedModeFreq p.2 *
            (orderedModeFreq p.2 / orderedModeFreq p.1) = 1 := by field_simp [hp.ne', hq.ne']
        rw [← Real.sqrt_mul (div_nonneg hp.le hq.le), hmul1, Real.sqrt_one]
      calc (Real.sqrt (orderedModeFreq p.1 / orderedModeFreq p.2) * Egf p.1 p.2 ω) *
              (Real.sqrt (orderedModeFreq p.2 / orderedModeFreq p.1) * Efg p.1 p.2 ω)
          = (Real.sqrt (orderedModeFreq p.1 / orderedModeFreq p.2) *
              Real.sqrt (orderedModeFreq p.2 / orderedModeFreq p.1)) *
              (Egf p.1 p.2 ω * Efg p.1 p.2 ω) := by ring
        _ = Egf p.1 p.2 ω * Efg p.1 p.2 ω := by rw [hcancel, one_mul]
    simp_rw [hprod_eq] at hcs
    have hL : (∑ p ∈ S_ord, ∫ ω, (Real.sqrt (orderedModeFreq p.1 / orderedModeFreq p.2) * Egf p.1 p.2 ω) ^ 2 ∂P) ≤
        B_gf := by
      have heq : ∀ p : OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut,
          (∫ ω, (Real.sqrt (orderedModeFreq p.1 / orderedModeFreq p.2) * Egf p.1 p.2 ω) ^ 2 ∂P) =
          (orderedModeFreq p.1 / orderedModeFreq p.2) * ∫ ω, Egf p.1 p.2 ω ^ 2 ∂P := fun p => by
        have hpq : 0 ≤ orderedModeFreq p.1 / orderedModeFreq p.2 :=
          div_nonneg (orderedModeFreq_pos p.1).le (orderedModeFreq_pos p.2).le
        simp_rw [mul_pow, Real.sq_sqrt hpq, integral_const_mul]
      simp_rw [heq]; exact hB_gf
    have hR : (∑ p ∈ S_ord, ∫ ω, (Real.sqrt (orderedModeFreq p.2 / orderedModeFreq p.1) * Efg p.1 p.2 ω) ^ 2 ∂P) ≤
        B_fg := by
      have heq : ∀ p : OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut,
          (∫ ω, (Real.sqrt (orderedModeFreq p.2 / orderedModeFreq p.1) * Efg p.1 p.2 ω) ^ 2 ∂P) =
          (orderedModeFreq p.2 / orderedModeFreq p.1) * ∫ ω, Efg p.1 p.2 ω ^ 2 ∂P := fun p => by
        have hpq : 0 ≤ orderedModeFreq p.2 / orderedModeFreq p.1 :=
          div_nonneg (orderedModeFreq_pos p.2).le (orderedModeFreq_pos p.1).le
        simp_rw [mul_pow, Real.sq_sqrt hpq, integral_const_mul]
      simp_rw [heq]; exact hB_fg
    exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hL) (Real.sqrt_le_sqrt hR)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  -- Combine all pieces cleanly
  have h12_sum :
      (∑ i, ∑ j, w i j * (∫ ω, (alg.D (false, i) (alg.Z (false, j)) ω * alg.D (true, i) (alg.Z (true, j)) ω +
          alg.D (true, i) (alg.Z (false, j)) ω * alg.D (false, i) (alg.Z (true, j)) ω) ∂P -
        v ^ 2 * ((∑ m : Fin d_cont, U i m * U j m) * (∑ n : Fin d_cont, V i n * V j n) +
          (∑ m : Fin d_cont, V i m * U j m) * (∑ n : Fin d_cont, U i n * V j n)))) ≤
      B_lin + 2 * (Real.sqrt B_ff * Real.sqrt B_gg + Real.sqrt B_gf * Real.sqrt B_fg) := by
    have h12_eq :
        (∑ i, ∑ j, w i j * (∫ ω, (alg.D (false, i) (alg.Z (false, j)) ω * alg.D (true, i) (alg.Z (true, j)) ω +
            alg.D (true, i) (alg.Z (false, j)) ω * alg.D (false, i) (alg.Z (true, j)) ω) ∂P -
          v ^ 2 * ((∑ m : Fin d_cont, U i m * U j m) * (∑ n : Fin d_cont, V i n * V j n) +
            (∑ m : Fin d_cont, V i m * U j m) * (∑ n : Fin d_cont, U i n * V j n)))) =
        (∑ i, ∑ j, w i j *
          (v * (∑ m : Fin d_cont, U i m * U j m) * (∫ ω, Egg i j ω ∂P) +
           v * (∑ n : Fin d_cont, V i n * V j n) * (∫ ω, Eff i j ω ∂P) +
           v * (∑ m : Fin d_cont, V i m * U j m) * (∫ ω, Efg i j ω ∂P) +
           v * (∑ n : Fin d_cont, U i n * V j n) * (∫ ω, Egf i j ω ∂P))) +
        (∑ i, ∑ j, w i j * ∫ ω, Eff i j ω * Egg i j ω ∂P) +
        (∑ i, ∑ j, w i j * ∫ ω, Egf i j ω * Efg i j ω ∂P) := by
      simp_rw [hT12_pt]
      have hterm : ∀ i j,
          w i j * ((v * (∑ m : Fin d_cont, U i m * U j m) * (∫ ω, Egg i j ω ∂P) +
            v * (∑ n : Fin d_cont, V i n * V j n) * (∫ ω, Eff i j ω ∂P) +
            v * (∑ m : Fin d_cont, V i m * U j m) * (∫ ω, Efg i j ω ∂P) +
            v * (∑ n : Fin d_cont, U i n * V j n) * (∫ ω, Egf i j ω ∂P)) +
            (∫ ω, Eff i j ω * Egg i j ω ∂P) + (∫ ω, Egf i j ω * Efg i j ω ∂P)) =
          w i j * (v * (∑ m : Fin d_cont, U i m * U j m) * (∫ ω, Egg i j ω ∂P) +
            v * (∑ n : Fin d_cont, V i n * V j n) * (∫ ω, Eff i j ω ∂P) +
            v * (∑ m : Fin d_cont, V i m * U j m) * (∫ ω, Efg i j ω ∂P) +
            v * (∑ n : Fin d_cont, U i n * V j n) * (∫ ω, Egf i j ω ∂P)) +
          w i j * (∫ ω, Eff i j ω * Egg i j ω ∂P) +
          w i j * (∫ ω, Egf i j ω * Efg i j ω ∂P) := fun i j => by ring
      simp_rw [hterm, Finset.sum_add_distrib]
    rw [h12_eq]
    have h1 := hord_le_two (fun p => ∫ ω, Eff p.1 p.2 ω * Egg p.1 p.2 ω ∂P)
    have h2 := hord_le_two (fun p => ∫ ω, Egf p.1 p.2 ω * Efg p.1 p.2 ω ∂P)
    linarith only [hB_lin, h1, h2, hCS1, hCS2]
  have h345_sum :
      (∑ i, ∑ j, w i j * ∫ ω, (alg.Z (true, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω +
          alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω -
          alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω) ∂P) ≤
      B_3_ward + B_3_err + B_4_ward + B_4_err + B_5 := by
    simp_rw [hT345_pt, mul_add, Finset.sum_add_distrib]
    linarith only [hB_3_ward, hB_3_err, hB_4_ward, hB_4_err, hB_5]
  change (∑ i, ∑ j, w i j * _) + (∑ i, ∑ j, w i j * _) ≤ _
  linarith only [h12_sum, h345_sum]

/-! ### 4. Clean `ConcreteModeEqDerivAndResBounds` Interface & End-to-End `ScreeningExternalInputs M` -/

/-- Exact analytical interface supplied by `ConcreteSmoothPoly29.lean` + `ConcreteCellResiduals29.lean`:
for each permitted cell `C` and unit `(A₁, A₂) ∈ 𝔤²`, supplies the concrete `ScoreDerivAlgebra`
on `jointCellMeasure M C`, `J_A` obeying `eq:totalvar`, the discrete-grid covariance symbol error
(`≤ C_cov / B²`), reciprocal-weighted Terms 1–2 `L²` residual bounds (`(p*q)⁻¹` on `ff`, `p*q` on
`gg`, `p/q` on `gf`, `q/p` on `fg`), actual signed mixed Ward & IBP-reduced error bounds on
Terms 3–4, and Term 5 against our exact opposite-phase contact vectors `modeContactU`, `modeContactV`
(discharging Parseval synthesis `Csyn = 1`, `‖V‖² ≤ Λ + O(1)`, `eq:covclaim`, and
`hrem ≤ C_rem (v T_ann² + v²)` automatically in Lean!). -/
structure ConcreteModeEqDerivAndResBounds (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (b : ℕ) where
  C_cov : ℝ
  hC_cov : 0 ≤ C_cov
  C_five : ℝ
  hC_five : 0 ≤ C_five
  B0_mode : ℝ
  hB0_mode : 16 ≤ B0_mode
  mode_bounds :
    ∀ (B0 : ℝ), B0_mode ≤ B0 →
    ∀ (β : ℝ), 0 < β →
    let B := max B0 (1 + β * (M.repDim : ℝ))
    let Cstar := 8 * Real.pi / (M.cG / 2) + 2
    ∀ (R L : ℕ) (hR : 1 ≤ R) (hL : 1 ≤ L),
    ∀ (h : ℝ), 1 ≤ h → h ≤ B →
      concretePinnedHessianSup M β R ≤ h →
      Real.log (2 + ((R * L : ℕ) : ℝ)) ≤ Cstar * B →
      B ^ (10 * b) ≤ (L : ℝ) →
      Real.log (L : ℝ) ≤ h →
    ∀ (C : PinnedCellData M β (R * L))
      (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      A₁ ∈ Submodule.span ℝ (Set.range T) →
      A₂ ∈ Submodule.span ℝ (Set.range T) →
      frobNormSq A₁ + frobNormSq A₂ = 1 →
      let M_cut := B ^ b
      let K_cut := (L : ℝ) / B ^ (4 * b)
      let m := Nat.ceil (B ^ 4)
      let v := h + 1
      let T_ann := annulus2PiT M_cut K_cut
      have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
      let eIdx := Fintype.equivFin (CellNoiseIdx M L)
      let U : OrderedModeIdx M M_cut K_cut → Fin (Fintype.card (CellNoiseIdx M L)) → ℝ :=
        fun i n => modeContactU L m i (eIdx.symm n)
      let V : OrderedModeIdx M M_cut K_cut → Fin (Fintype.card (CellNoiseIdx M L)) → ℝ :=
        fun i n => modeContactV T A₁ A₂ L m i (eIdx.symm n)
      ∃ (alg : ScoreDerivAlgebra
            (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ))
            (jointCellMeasure M C)
            (Bool × OrderedModeIdx M M_cut K_cut))
        (J_A : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ)
        (c3 c4 : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ)
        (Eff Egg Egf Efg Curr3 Err3 Curr4 Err4 :
          OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut →
          (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ)
        (B_lin B_ff B_gg B_gf B_fg B_3_ward B_3_err B_4_ward B_4_err B_5 : ℝ),
        alg.Smooth J_A ∧
        MemLp J_A 2 (jointCellMeasure M C) ∧
        MemLp (fun ω => ∑ i : OrderedModeIdx M M_cut K_cut,
          orderedScoreTerm alg (false, i) (true, i) ω) 2 (jointCellMeasure M C) ∧
        pinnedCellHessian M C A₁ A₂ =
          v - ∫ ω, (J_A ω - ∫ ω', J_A ω' ∂(jointCellMeasure M C)) ^ 2 ∂(jointCellMeasure M C) ∧
        -- Discrete-grid covariance symbol error (`eq:deriv` + `eq:res1` + sinc)
        (∑ i : OrderedModeIdx M M_cut K_cut,
          (v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
              (gridCutoff L m c * discreteRealMode L i.2.2.1 i.2.1 c) ^ 2) *
            (freq2PiNormSq i.2.2.1)⁻¹ * frobNormSq (modeCommMat T A₁ A₂ i) -
           ∫ ω, alg.D (true, i) (alg.D (false, i) J_A) ω ∂(jointCellMeasure M C))) ≤
          C_cov / B ^ 2 ∧
        -- Non-contact residual splits for Terms 1 & 2
        (∀ i j ω, alg.D (false, i) (alg.Z (false, j)) ω =
          v * (∑ n, U i n * U j n) + Eff i j ω) ∧
        (∀ i j ω, alg.D (true, i) (alg.Z (true, j)) ω =
          v * (∑ n, V i n * V j n) + Egg i j ω) ∧
        (∀ i j ω, alg.D (true, i) (alg.Z (false, j)) ω =
          v * (∑ n, V i n * U j n) + Egf i j ω) ∧
        (∀ i j ω, alg.D (false, i) (alg.Z (true, j)) ω =
          v * (∑ n, U i n * V j n) + Efg i j ω) ∧
        -- Exact deterministic + current + smooth error splits for Terms 3 & 4
        (∀ i j ω, alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω =
          c3 i j + Curr3 i j ω + Err3 i j ω) ∧
        (∀ i j ω, alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω =
          c4 i j + Curr4 i j ω + Err4 i j ω) ∧
        (∀ i j, MemLp (Eff i j) 2 (jointCellMeasure M C)) ∧
        (∀ i j, MemLp (Egg i j) 2 (jointCellMeasure M C)) ∧
        (∀ i j, MemLp (Egf i j) 2 (jointCellMeasure M C)) ∧
        (∀ i j, MemLp (Efg i j) 2 (jointCellMeasure M C)) ∧
        (∀ i j, alg.Smooth (Curr3 i j)) ∧
        (∀ i j, alg.Smooth (Err3 i j)) ∧
        (∀ i j, alg.Smooth (Curr4 i j)) ∧
        (∀ i j, alg.Smooth (Err4 i j)) ∧
        -- Ordered pair bounds (reciprocal weights on Terms 1–2, signed mixed Ward + IBP on Terms 3–4)
        (let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
          if orderedModeFreq j < orderedModeFreq i then 2
          else if orderedModeFreq i = orderedModeFreq j then 1 else 0
         (∑ i, ∑ j, w i j *
          (v * (∑ n, U i n * U j n) * (∫ ω, Egg i j ω ∂(jointCellMeasure M C)) +
           v * (∑ n, V i n * V j n) * (∫ ω, Eff i j ω ∂(jointCellMeasure M C)) +
           v * (∑ n, V i n * U j n) * (∫ ω, Efg i j ω ∂(jointCellMeasure M C)) +
           v * (∑ n, U i n * V j n) * (∫ ω, Egf i j ω ∂(jointCellMeasure M C)))) ≤ B_lin) ∧
        (∑ p ∈ (Finset.univ : Finset (OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut)).filter
            (fun p => orderedModeFreq p.2 ≤ orderedModeFreq p.1),
            (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹ *
              ∫ ω, Eff p.1 p.2 ω ^ 2 ∂(jointCellMeasure M C)) ≤ B_ff ∧
        (∑ p ∈ (Finset.univ : Finset (OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut)).filter
            (fun p => orderedModeFreq p.2 ≤ orderedModeFreq p.1),
            (orderedModeFreq p.1 * orderedModeFreq p.2) *
              ∫ ω, Egg p.1 p.2 ω ^ 2 ∂(jointCellMeasure M C)) ≤ B_gg ∧
        (∑ p ∈ (Finset.univ : Finset (OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut)).filter
            (fun p => orderedModeFreq p.2 ≤ orderedModeFreq p.1),
            (orderedModeFreq p.1 / orderedModeFreq p.2) *
              ∫ ω, Egf p.1 p.2 ω ^ 2 ∂(jointCellMeasure M C)) ≤ B_gf ∧
        (∑ p ∈ (Finset.univ : Finset (OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut)).filter
            (fun p => orderedModeFreq p.2 ≤ orderedModeFreq p.1),
            (orderedModeFreq p.2 / orderedModeFreq p.1) *
              ∫ ω, Efg p.1 p.2 ω ^ 2 ∂(jointCellMeasure M C)) ≤ B_fg ∧
        (let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
          if orderedModeFreq j < orderedModeFreq i then 2
          else if orderedModeFreq i = orderedModeFreq j then 1 else 0
         (∑ i, ∑ j, w i j * (∫ ω, alg.Z (true, j) ω * Curr3 i j ω ∂(jointCellMeasure M C))) ≤ B_3_ward) ∧
        (let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
          if orderedModeFreq j < orderedModeFreq i then 2
          else if orderedModeFreq i = orderedModeFreq j then 1 else 0
         (∑ i, ∑ j, w i j * (∫ ω, alg.D (true, j) (Err3 i j) ω ∂(jointCellMeasure M C))) ≤ B_3_err) ∧
        (let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
          if orderedModeFreq j < orderedModeFreq i then 2
          else if orderedModeFreq i = orderedModeFreq j then 1 else 0
         (∑ i, ∑ j, w i j * (∫ ω, alg.Z (false, j) ω * Curr4 i j ω ∂(jointCellMeasure M C))) ≤ B_4_ward) ∧
        (let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
          if orderedModeFreq j < orderedModeFreq i then 2
          else if orderedModeFreq i = orderedModeFreq j then 1 else 0
         (∑ i, ∑ j, w i j * (∫ ω, alg.D (false, j) (Err4 i j) ω ∂(jointCellMeasure M C))) ≤ B_4_err) ∧
        (let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
          if orderedModeFreq j < orderedModeFreq i then 2
          else if orderedModeFreq i = orderedModeFreq j then 1 else 0
         (∑ i, ∑ j, w i j * (-∫ ω, alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω
           ∂(jointCellMeasure M C))) ≤ B_5) ∧
        B_lin + 2 * (Real.sqrt B_ff * Real.sqrt B_gg + Real.sqrt B_gf * Real.sqrt B_fg) +
          B_3_ward + B_3_err + B_4_ward + B_4_err + B_5 ≤
          C_five * (v * T_ann ^ 2 + v ^ 2)

private lemma mode_scale_bounds_of_B {b L : ℕ} {B h : ℝ}
    (hb : 1 ≤ b) (hL : 1 ≤ L) (hB16 : 16 ≤ B) (hB400 : 400 * Real.pi + 16 ≤ B)
    (hhB : h ≤ B) (hLbig : B ^ (10 * b) ≤ (L : ℝ)) (hlogh : Real.log (L : ℝ) ≤ h) :
    let M_cut := B ^ b
    let K_cut := (L : ℝ) / B ^ (4 * b)
    let m := Nat.ceil (B ^ 4)
    let v := h + 1
    let T_ann := annulus2PiT M_cut K_cut
    K_cut < Real.pi * (L : ℝ) ∧
    (m : ℝ) * T_ann ≤ (L : ℝ) ∧
    v * ((m : ℝ) * T_ann / (L : ℝ)) ≤ 4 / B ^ 2 := by
  intro M_cut K_cut m v T_ann
  have hB_pos : 0 < B := by linarith
  have hL_pos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one hL
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have halias : K_cut < Real.pi * (L : ℝ) := by
    dsimp only [K_cut]
    have h4b : (1 : ℝ) < B ^ (4 * b) := by
      have h1 : (16 : ℝ) ^ (4 * b) ≤ B ^ (4 * b) := pow_le_pow_left₀ (by norm_num) hB16 _
      have h2 : (16 : ℝ) ^ 1 ≤ (16 : ℝ) ^ (4 * b) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [h1, h2]
    have hdiv : (L : ℝ) / B ^ (4 * b) < (L : ℝ) := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    have hpi1 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    nlinarith
  have hM_pi : 8 * Real.pi ≤ M_cut := by
    dsimp only [M_cut]
    have h1 : B ≤ B ^ b := by
      calc B = B ^ 1 := (pow_one B).symm
        _ ≤ B ^ b := pow_le_pow_right₀ (by linarith) hb
    linarith [Real.pi_pos]
  have hMK : 2 * M_cut ≤ K_cut := by
    dsimp only [M_cut, K_cut]
    rw [le_div_iff₀ (by positivity)]
    have h5b_ge : (2 : ℝ) ≤ B ^ (5 * b) := by
      have h1 : (16 : ℝ) ^ (5 * b) ≤ B ^ (5 * b) := pow_le_pow_left₀ (by norm_num) hB16 _
      have h2 : (16 : ℝ) ^ 1 ≤ (16 : ℝ) ^ (5 * b) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [h1, h2]
    have hmul : 2 * B ^ b * B ^ (4 * b) = 2 * B ^ (5 * b) := by
      have : B ^ b * B ^ (4 * b) = B ^ (5 * b) := by rw [← pow_add]; congr 1; omega
      linarith
    have h10 : B ^ (5 * b) * B ^ (5 * b) = B ^ (10 * b) := by rw [← pow_add]; congr 1; omega
    nlinarith only [hmul, h5b_ge, h10, hLbig, show (0 : ℝ) < B ^ (5 * b) by positivity]
  have hT_le_B : T_ann ≤ B := by
    have hassymp := (annulus2PiT_asymptotic hM_pi hMK).2
    have hKM : K_cut / M_cut = (L : ℝ) / B ^ (5 * b) := by
      dsimp only [K_cut, M_cut]; rw [div_div, ← pow_add]; congr 2; omega
    have hlog_KM : Real.log (K_cut / M_cut) = Real.log (L : ℝ) - 5 * (b : ℝ) * Real.log B := by
      rw [hKM, Real.log_div hL_rpos.ne' (by positivity), Real.log_pow]; push_cast; ring
    have hlogB_ge1 : 1 ≤ Real.log B := by
      have hexp1 : Real.exp 1 ≤ 4 := by
        have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
        have hsq : (1 / 4 : ℝ) ≤ Real.exp (-1 : ℝ) := by
          have h1 : (1 / 2 : ℝ) ^ 2 ≤ (Real.exp (-(1 / 2 : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) hhalf 2
          have h2 : (Real.exp (-(1 / 2 : ℝ))) ^ 2 = Real.exp (-1 : ℝ) := by
            rw [sq, ← Real.exp_add]; congr 1; norm_num
          linarith
        rw [Real.exp_neg] at hsq
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hsq
        rw [inv_inv] at hinv; norm_num at hinv; exact hinv
      have h1 : Real.exp 1 ≤ B := by linarith
      have h2 := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at h2
    have h200 : 200 / M_cut ≤ Real.log B / (2 * Real.pi) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 400 * Real.pi ≤ M_cut := by
        dsimp only [M_cut]
        have hle1 : B ≤ B ^ b := by
          calc B = B ^ 1 := (pow_one B).symm
            _ ≤ B ^ b := pow_le_pow_right₀ (by linarith) hb
        linarith [Real.pi_pos]
      nlinarith [Real.pi_pos]
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have h5b : Real.log B / (2 * Real.pi) ≤ 5 * (b : ℝ) * Real.log B / (2 * Real.pi) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith
    have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
    have hdiv_le : Real.log (L : ℝ) / (2 * Real.pi) ≤ Real.log (L : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three]
    rw [hlog_KM, sub_div] at hassymp
    linarith only [hassymp, h200, h5b, hdiv_le, hlogh, hhB]
  have hm_le : (m : ℝ) ≤ 2 * B ^ 4 := by
    dsimp only [m]
    have h1 : (Nat.ceil (B ^ 4) : ℝ) < B ^ 4 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hB4 : (1 : ℝ) ≤ B ^ 4 := by
      have : (16 : ℝ) ^ 4 ≤ B ^ 4 := pow_le_pow_left₀ (by norm_num) hB16 4
      linarith
    linarith
  have hB10_ge : B ^ 10 ≤ (L : ℝ) := by
    have h1 : B ^ 10 ≤ B ^ (10 * b) := pow_le_pow_right₀ (by linarith) (by omega)
    exact h1.trans hLbig
  have hT_nn : 0 ≤ T_ann :=
    Finset.sum_nonneg fun k _ => by unfold freq2PiNormSq freqNormSq; positivity
  have hmT_le_L : (m : ℝ) * T_ann ≤ (L : ℝ) := by
    have h1 : (m : ℝ) * T_ann ≤ (2 * B ^ 4) * B := mul_le_mul hm_le hT_le_B hT_nn (by positivity)
    have h2 : (2 * B ^ 4) * B ≤ B ^ 10 := by
      have hB5 : (2 : ℝ) ≤ B ^ 5 := by
        have : (16 : ℝ) ^ 5 ≤ B ^ 5 := pow_le_pow_left₀ (by norm_num) hB16 5
        linarith
      have hmul : (2 * B ^ 4) * B = 2 * B ^ 5 := by ring
      have hsq : B ^ 10 = B ^ 5 * B ^ 5 := by ring
      nlinarith [show (0 : ℝ) < B ^ 5 by positivity]
    linarith only [h1, h2, hB10_ge]
  have hvmT_le : v * ((m : ℝ) * T_ann / (L : ℝ)) ≤ 4 / B ^ 2 := by
    have hv_le : v ≤ 2 * B := by dsimp only [v]; linarith
    have h1 : v * ((m : ℝ) * T_ann) ≤ (2 * B) * ((2 * B ^ 4) * B) :=
      mul_le_mul hv_le (mul_le_mul hm_le hT_le_B hT_nn (by positivity))
        (mul_nonneg (Nat.cast_nonneg m) hT_nn) (by positivity)
    have h2 : (2 * B) * ((2 * B ^ 4) * B) = 4 * B ^ 6 := by ring
    have h3 : 4 * B ^ 6 * B ^ 2 = 4 * B ^ 8 := by ring
    have hB8 : B ^ 8 ≤ (L : ℝ) := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hB10_ge
    rw [← mul_div_assoc, div_le_div_iff₀ hL_rpos (by positivity)]
    have h4 : 4 * B ^ 8 ≤ 4 * (L : ℝ) := by linarith
    have h5 : v * ((m : ℝ) * T_ann) * B ^ 2 ≤ 4 * B ^ 6 * B ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [h1, h2]) (sq_nonneg B)
    linarith only [h3, h4, h5]
  exact ⟨halias, hmT_le_L, hvmT_le⟩

/-- Constructs `ConcreteJointCellDerivBounds M T b` directly from `ConcreteModeEqDerivAndResBounds`
using our exact concrete `modeContactU`, `modeContactV`, `modeContactU_parseval_synthesis` (`Csyn = 1`),
`modeContactV_norm_sq_le_lambda_add`, `cov_err_le_of_grid_symbol_bound`, and
`ordered_five_term_rem_of_L2_decomp`! -/
public noncomputable def concreteJointCellDerivBounds_of_mode_eq_deriv_and_res
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hT_cas : ∀ (M_cut K_cut : ℝ) (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      A₁ ∈ Submodule.span ℝ (Set.range T) →
      A₂ ∈ Submodule.span ℝ (Set.range T) →
      (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, ∑ a : Fin M.dim,
        (freq2PiNormSq k)⁻¹ *
          frobNormSq
            (matAd
              ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
               (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
              (T a))) =
        (M.cG / 2) * (frobNormSq A₁ + frobNormSq A₂) * annulus2PiT M_cut K_cut)
    (b : ℕ) (hb : 1 ≤ b)
    (M_bd : ConcreteModeEqDerivAndResBounds M T b) :
    ConcreteJointCellDerivBounds M T b where
  C_eps := M_bd.C_cov + 32 * Real.pi * M.cG
  hC_eps := by have := M_bd.hC_cov; have := M.cG_pos; have := Real.pi_pos; positivity
  C_V_err := 8 * Real.pi * M.cG
  hC_V_err := by have := M.cG_pos; have := Real.pi_pos; positivity
  C_rem := M_bd.C_five
  hC_rem := M_bd.hC_five
  B0_deriv := max M_bd.B0_mode (400 * Real.pi + 16)
  hB0_deriv := le_trans M_bd.hB0_mode (le_max_left _ _)
  cell_bounds := fun B0 hB0 β hβ R L hR hL h hh1 hhB hH hRL hLbig hlogh C A₁ A₂ hA₁ hA₂ hunit => by
    have hB0_mode : M_bd.B0_mode ≤ B0 := le_trans (le_max_left _ _) hB0
    have hB0_400pi : 400 * Real.pi + 16 ≤ B0 := le_trans (le_max_right _ _) hB0
    let B := max B0 (1 + β * (M.repDim : ℝ))
    have hB0_le_B : B0 ≤ B := le_max_left _ _
    have hB16 : 16 ≤ B := by linarith [M_bd.hB0_mode]
    have hB400 : 400 * Real.pi + 16 ≤ B := le_trans hB0_400pi hB0_le_B
    have hL_pos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one hL
    let M_cut := B ^ b
    let K_cut := (L : ℝ) / B ^ (4 * b)
    let m := Nat.ceil (B ^ 4)
    let v := h + 1
    let T_ann := annulus2PiT M_cut K_cut
    let eIdx := Fintype.equivFin (CellNoiseIdx M L)
    let U : OrderedModeIdx M M_cut K_cut → Fin (Fintype.card (CellNoiseIdx M L)) → ℝ :=
      fun i n => modeContactU L m i (eIdx.symm n)
    let V : OrderedModeIdx M M_cut K_cut → Fin (Fintype.card (CellNoiseIdx M L)) → ℝ :=
      fun i n => modeContactV T A₁ A₂ L m i (eIdx.symm n)
    have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
    rcases M_bd.mode_bounds B0 hB0_mode β hβ R L hR hL h hh1 hhB hH hRL hLbig hlogh C A₁ A₂ hA₁ hA₂ hunit with
      ⟨alg, J_A, c3, c4, Eff, Egg, Egf, Efg, Curr3, Err3, Curr4, Err4,
       B_lin, B_ff, B_gg, B_gf, B_fg, B_3_ward, B_3_err, B_4_ward, B_4_err, B_5,
       hJs, hJL2, hS0L2, htotal, hgrid_cov,
       hEff_eq, hEgg_eq, hEgf_eq, hEfg_eq, hD3_eq, hD4_eq,
       hEff_L2, hEgg_L2, hEgf_L2, hEfg_L2, hCurr3_sm, hErr3_sm, hCurr4_sm, hErr4_sm,
       hB_lin, hB_ff, hB_gg, hB_gf, hB_fg, hB_3_ward, hB_3_err, hB_4_ward, hB_4_err, hB_5, hB_tot⟩
    obtain ⟨halias, hmT_le_L, hvmT_le⟩ :=
      mode_scale_bounds_of_B hb hL hB16 hB400 hhB hLbig hlogh
    -- Package all fields of `ConcreteJointCellDerivBounds`!
    refine ⟨alg, J_A, Fintype.card (CellNoiseIdx M L), U, V, 1,
      hJs, hJL2, hS0L2, htotal, ?_, ?_, ?_, ?_⟩
    · -- `hcov_err ≤ (M_bd.C_cov + 32 * π * M.cG) / B²` via `cov_err_le_of_grid_symbol_bound`
      have hcov := cov_err_le_of_grid_symbol_bound M T hT_cas (by linarith) hL_pos
        A₁ A₂ hA₁ hA₂ hunit
        (fun i => ∫ ω, alg.D (true, i) (alg.D (false, i) J_A) ω ∂(jointCellMeasure M C)) hgrid_cov
      have h8_nn : 0 ≤ 8 * Real.pi * M.cG := by have := M.cG_pos; have := Real.pi_pos; positivity
      have hgrid_bd : v * (8 * Real.pi * M.cG) * ((m : ℝ) * T_ann / (L : ℝ)) ≤
          32 * Real.pi * M.cG / B ^ 2 := by
        have h1 : v * (8 * Real.pi * M.cG) * ((m : ℝ) * T_ann / (L : ℝ)) =
            (8 * Real.pi * M.cG) * (v * ((m : ℝ) * T_ann / (L : ℝ))) := by ring
        have h2 := mul_le_mul_of_nonneg_left hvmT_le h8_nn
        have h3 : (8 * Real.pi * M.cG) * (4 / B ^ 2) = 32 * Real.pi * M.cG / B ^ 2 := by ring
        linarith only [h1, h2, h3]
      have hsum_div : M_bd.C_cov / B ^ 2 + 32 * Real.pi * M.cG / B ^ 2 =
          (M_bd.C_cov + 32 * Real.pi * M.cG) / B ^ 2 := by ring
      refine hcov.trans ?_
      change M_bd.C_cov / B ^ 2 + v * (8 * Real.pi * M.cG) * ((m : ℝ) * T_ann / (L : ℝ)) ≤
        (M_bd.C_cov + 32 * Real.pi * M.cG) / B ^ 2
      linarith only [hgrid_bd, hsum_div]
    · -- `hsyn` (`Csyn = 1`) via `modeContactU_parseval_synthesis` + `eIdx.symm`
      intro z
      have heq : (∑ n : Fin (Fintype.card (CellNoiseIdx M L)),
            (∑ i : OrderedModeIdx M M_cut K_cut, z i * U i n) ^ 2) =
          ∑ idx : CellNoiseIdx M L,
            (∑ i : OrderedModeIdx M M_cut K_cut, z i * modeContactU L m i idx) ^ 2 :=
        Equiv.sum_comp eIdx.symm (fun idx =>
          (∑ i : OrderedModeIdx M M_cut K_cut, z i * modeContactU L m i idx) ^ 2)
      rw [heq]
      exact modeContactU_parseval_synthesis M hL_pos halias z
    · -- `1 * ∑ ‖V_i‖² ≤ Λ + 8 * π * M.cG` via `modeContactV_norm_sq_le_lambda_add`
      have heq : (∑ i : OrderedModeIdx M M_cut K_cut,
            ∑ n : Fin (Fintype.card (CellNoiseIdx M L)), (V i n) ^ 2) =
          ∑ i : OrderedModeIdx M M_cut K_cut,
            ∑ idx : CellNoiseIdx M L, (modeContactV T A₁ A₂ L m i idx) ^ 2 :=
        Finset.sum_congr rfl fun i _ =>
          Equiv.sum_comp eIdx.symm (fun idx => (modeContactV T A₁ A₂ L m i idx) ^ 2)
      rw [heq]
      exact modeContactV_norm_sq_le_lambda_add M T hskew horth hclosed hT_cas hL_pos hmT_le_L
        A₁ A₂ hA₁ hA₂ hunit
    · -- `hrem ≤ M_bd.C_five * (v * T_ann² + v²)` via `ordered_five_term_rem_of_L2_decomp`
      have hfive := ordered_five_term_rem_of_L2_decomp (jointCellMeasure M C) alg U V c3 c4
        Eff Egg Egf Efg Curr3 Err3 Curr4 Err4
        hEff_eq hEgg_eq hEgf_eq hEfg_eq hD3_eq hD4_eq
        hEff_L2 hEgg_L2 hEgf_L2 hEfg_L2 hCurr3_sm hErr3_sm hCurr4_sm hErr4_sm
        B_lin B_ff B_gg B_gf B_fg B_3_ward B_3_err B_4_ward B_4_err B_5
        hB_lin hB_ff hB_gg hB_gf hB_fg hB_3_ward hB_3_err hB_4_ward hB_4_err hB_5
      exact hfive.trans hB_tot

/-- Reduces `Nonempty (ScreeningExternalInputs M)` on `concretePinnedHessianSup M`
to `LiuPinnedCellInputs` together with `ConcreteModeEqDerivAndResBounds` (`v1.tex §2`),
discharging Parseval synthesis (`Csyn = 1`), `‖V‖²`, `eq:covclaim`, and the reciprocal-weighted
ordered five-term reduction within pure standard axioms. -/
public theorem screeningExternalInputs_of_liu_and_mode_assembly
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (L_in : LiuPinnedCellInputs)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hT_cas : ∀ (M_cut K_cut : ℝ) (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      A₁ ∈ Submodule.span ℝ (Set.range T) →
      A₂ ∈ Submodule.span ℝ (Set.range T) →
      (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, ∑ a : Fin M.dim,
        (freq2PiNormSq k)⁻¹ *
          frobNormSq
            (matAd
              ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
               (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
              (T a))) =
        (M.cG / 2) * (frobNormSq A₁ + frobNormSq A₂) * annulus2PiT M_cut K_cut)
    (b : ℕ) (hb : 1 ≤ b)
    (M_bd : ConcreteModeEqDerivAndResBounds M T b) :
    Nonempty (ScreeningExternalInputs M) :=
  screeningExternalInputs_of_liu_and_joint_deriv M hM L_in T hspan hT_cas b hb
    (concreteJointCellDerivBounds_of_mode_eq_deriv_and_res M T hskew horth hclosed hT_cas b hb M_bd)

end PCMMassGap
