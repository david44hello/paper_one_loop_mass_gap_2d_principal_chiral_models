-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.GroupObservationKernel
public import PCMMassGap.Proofs.TorusBlockKernels
public import PCMMassGap.Proofs.AncestralBlockKernels
public import PCMMassGap.Proofs.TorusDrift
public import PCMMassGap.Proofs.TorusZMatchingBridge
public import PCMMassGap.Proofs.PinnedTorusApplication
public import PCMMassGap.Proofs.UnnormalizedLayerMatching30B
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Multi-Layer Aligned-Saddle Gap, Cesàro-Slope Calibration & Per-`ε` Unnormalized Layer Matching

Pure Lean proofs for Sections 3 and 4 (`v1.tex §4, 1420–1534`) with ZERO extra axioms:
1. **Exact `s`-Step Torus Unnormalized Mass Conservation (`v1.tex:1436–1460`):**
   - `torusZ_eq_integral_iterated_pushforward`: pushing `torusBoltzmannWeight` forward through
     `iterateBlockKernelsTraj` preserves `torusZ M (torusDim m L s) β` identically.
2. **Multi-Layer Pinned-at-Top Aligned-Saddle Uniqueness & Compact Exterior Gap (`v1.tex:1441–1456`):**
   - `MultiLayerTorusConfig M m L s`, `multiLayerTotalAction M spec m L s`, `multiLayerConst`.
   - `multiLayerTotalAction_eq_zero_iff_allOne`: zero bond + observation chord cost with top
     origin pinned (`U_s(0) = 1`) forces every spin at every layer equal to `1` (and places
     every block mean strictly inside the open smooth projection tube `inObsTube`).
   - `exists_multilayer_exterior_gap`: off any open neighborhood `U₀` of `multiLayerConst M m L 1 s`
     in the pinned compact product manifold, `multiLayerTotalAction` has a strictly positive gap `δ > 0`.
3. **Fresh Cesàro-Slope Calibration Reduction & Bridge to `DriftExternalInputs M B PT`:**
   - `eq_of_sublinear_cesaro_approx`: elementary real-analysis slope-uniqueness lemma via
     division by arbitrarily large `s`.
   - `SublinearDoubledCalibration B PT` & `sublinearDoubledCalibration_implies_drift`: deduces
     `B.alpha_lim = -blockGamma M B.L` and uniform bounded drift directly from sublinear doubled
     coefficient error `≤ C + ε s` + `B.alpha_exp_conv` + `PT` Green asymptotic.
   - `driftExternalInputs_of_sublinearCalibration`: constructs `DriftExternalInputs M B PT`
     directly from `SublinearDoubledCalibration B PT` + `PT` Green asymptotic.
   - `PerEpsDoubledLayerExpansion M B` & `sublinearCalibration_of_per_eps_unnormalized_layers`:
     genuinely derives `SublinearDoubledCalibration B PT` from a per-`ε` unnormalized `log torusZ`
     doubled-layer expansion (`β → ∞` coefficient extraction via `torusZ_eq_pinnedTorusZ`,
     `unnormalized_log_shift_asymp_perturbed`, and `inv_beta_coeff_bound_of_asymp`), yielding
     `exists_pinnedTorus_and_drift_of_per_eps_layers` from `GeneralLaplaceWickGreenFacts`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Exact `s`-Step Torus Unnormalized Mass Conservation (`v1.tex:1436–1460`) -/

/-- Exact `s`-step unnormalized partition-function conservation under `iterateBlockKernelsTraj`:
pushing the bare Boltzmann weight `torusBoltzmannWeight M (torusDim m L s) β` forward through
any `s`-step Markov block-observation kernel preserves `torusZ M (torusDim m L s) β` identically. -/
public theorem torusZ_eq_integral_iterated_pushforward
    (M : PCMGroupRep) (L : ℕ) [NeZero L]
    (oneStep : ∀ (m : ℕ) [NeZero m], ℝ → Kernel (TorusConfig M (m * L)) (TorusConfig M m))
    [∀ (m : ℕ) [NeZero m] (b : ℝ), IsMarkovKernel (oneStep m b)]
    (m : ℕ) [NeZero m] (bRev : ℕ → ℝ) (s : ℕ) (β : ℝ)
    (W_term : TorusConfig M m → ℝ)
    (hW_nn : ∀ V, 0 ≤ W_term V)
    (hW_int : Integrable W_term (M.productHaar (TorusSite m)))
    (hpush :
      ((M.productHaar (TorusSite (torusDim m L s))).withDensity
        (fun U => ENNReal.ofReal (torusBoltzmannWeight M (torusDim m L s) β U))).bind
        (iterateBlockKernelsTraj L oneStep m bRev s) =
      (M.productHaar (TorusSite m)).withDensity (fun V => ENNReal.ofReal (W_term V))) :
    torusZ M (torusDim m L s) β = ∫ V, W_term V ∂(M.productHaar (TorusSite m)) := by
  have hcont_frob : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => frobNormSq A) := by
    unfold frobNormSq frobInner
    have hct : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
      unfold Matrix.trace Matrix.diag
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp (htr.comp (hct.matrix_mul continuous_id))
  have hcont_w : Continuous (torusBoltzmannWeight M (torusDim m L s) β) := by
    have hcont_cd : ∀ st x : TorusSite (torusDim m L s),
        Continuous (fun V : TorusConfig M (torusDim m L s) => torusEdgeChord M V x st) := by
      intro st x
      unfold torusEdgeChord PCMGroupRep.chordDist
      exact Real.continuous_sqrt.comp (hcont_frob.comp
        ((M.ρ_continuous.comp (continuous_apply x)).sub
          (M.ρ_continuous.comp (continuous_apply (x + st)))))
    unfold torusBoltzmannWeight torusSqChordEnergy
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun x _ => ?_))
    exact ((hcont_cd (stepX _) x).pow 2).add ((hcont_cd (stepY _) x).pow 2)
  have hWin_int : Integrable (torusBoltzmannWeight M (torusDim m L s) β)
      (M.productHaar (TorusSite (torusDim m L s))) :=
    hcont_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hWin_nn : ∀ U, 0 ≤ torusBoltzmannWeight M (torusDim m L s) β U := fun U => by
    unfold torusBoltzmannWeight; exact (Real.exp_pos _).le
  exact (unnormalized_markov_pushforward_mass_eq
    (M.productHaar (TorusSite (torusDim m L s)))
    (M.productHaar (TorusSite m))
    (iterateBlockKernelsTraj L oneStep m bRev s)
    (torusBoltzmannWeight M (torusDim m L s) β) W_term
    hWin_nn hW_nn hWin_int hW_int hpush).symm

/-! ### 2. Multi-Layer Pinned-at-Top Aligned-Saddle Uniqueness & Compact Exterior Gap (`v1.tex:1441–1456`) -/

/-- `(s + 1)`-layer joint torus configuration stack indexed by `r : Fin (s + 1)`:
layer `r = 0` is the terminal coarse `m × m` torus, up to layer `r = Fin.last s` which is the
microscopic `(m L^s) × (m L^s)` torus. Inherits `TopologicalSpace` and `CompactSpace` directly
from `Pi`! -/
abbrev MultiLayerTorusConfig (M : PCMGroupRep) (m L : ℕ) [NeZero m] [NeZero L] (s : ℕ) : Type :=
  ∀ r : Fin (s + 1), TorusConfig M (torusDim m L r.val)

/-- Top (coarsest, terminal `m × m`) torus configuration of a multi-layer stack (`r = 0`). -/
def multiLayerTop {M : PCMGroupRep} {m L : ℕ} [NeZero m] [NeZero L] {s : ℕ}
    (cfg : MultiLayerTorusConfig M m L s) : TorusConfig M m :=
  cfg 0

/-- Constant configuration `≡ g` across all `s + 1` layers. -/
def multiLayerConst (M : PCMGroupRep) (m L : ℕ) [NeZero m] [NeZero L] (g : M.G) (s : ℕ) :
    MultiLayerTorusConfig M m L s :=
  fun _ _ => g

/-- Read an `L × L` sub-block at coarse site `Y : TorusSite m` from a fine configuration on
`TorusConfig M n` (allowing arbitrary `[NeZero n]` so no `NeZero` instance unification is needed
between `torusDim m L (r + 1)` and `torusDim m L r * L`). -/
def readTorusBlockGen {M : PCMGroupRep} (m L n : ℕ) [NeZero m] [NeZero n]
    (Y : TorusSite m) (U : TorusConfig M n) : (Fin L × Fin L) → M.G :=
  fun p => U (((Y.1.val * L + p.1.val : ℕ) : ZMod n),
              ((Y.2.val * L + p.2.val : ℕ) : ZMod n))

/-- Single-layer unprojected-mean observation proxy `∑_Y ‖ρ(V_Y) - m_Y(U)‖_HS²` between a fine
torus configuration `U` on `n × n` and coarse configuration `V` on `m × m`. Note: this is a
continuous exterior-gap proxy (differing at `O(t⁴)` from the projected action); for the TRUE
two-branch projected + tagged observation action see `oneLayerTrueObsAction` and
`exists_multilayer_true_projected_exterior_gap` below (`v1.tex:1441–1456`). -/
noncomputable def oneLayerObsAction (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L) (m n : ℕ) [NeZero m] [NeZero n]
    (U : TorusConfig M n) (V : TorusConfig M m) : ℝ :=
  ∑ Y : TorusSite m, frobNormSq (M.ρ (V Y) - blockMatrixMean M spec (readTorusBlockGen m L n Y U))

/-- Total `(s + 1)`-layer chord action (microscopic bond energy on the finest layer `Fin.last s`
plus observation chord discrepancies across all `s` coarse-graining layers, `v1.tex:1441–1456`). -/
noncomputable def multiLayerTotalAction (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (cfg : MultiLayerTorusConfig M m L s) : ℝ :=
  torusSqChordEnergy M (cfg (Fin.last s)) +
    ∑ r : Fin s, oneLayerObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
      (cfg r.succ) (cfg r.castSucc)

private lemma continuous_frobNormSq_30b (M : PCMGroupRep) :
    Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => frobNormSq A) := by
  unfold frobNormSq frobInner
  have hct : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
    unfold Matrix.trace Matrix.diag
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
  exact Complex.continuous_re.comp (htr.comp (hct.matrix_mul continuous_id))

private lemma continuous_torusSqChordEnergy_30b (M : PCMGroupRep) (n : ℕ) [NeZero n] :
    Continuous (torusSqChordEnergy M (m := n)) := by
  have hfrob := continuous_frobNormSq_30b M
  have hcd : ∀ st x : TorusSite n,
      Continuous (fun U : TorusConfig M n => torusEdgeChord M U x st) := fun st x => by
    unfold torusEdgeChord PCMGroupRep.chordDist
    exact Real.continuous_sqrt.comp (hfrob.comp
      ((M.ρ_continuous.comp (continuous_apply x)).sub
        (M.ρ_continuous.comp (continuous_apply (x + st)))))
  unfold torusSqChordEnergy
  refine continuous_finsetSum _ fun x _ => ?_
  exact ((hcd (stepX n) x).pow 2).add ((hcd (stepY n) x).pow 2)

public lemma continuous_multiLayerTop (M : PCMGroupRep) (m L : ℕ) [NeZero m] [NeZero L] (s : ℕ) :
    Continuous (multiLayerTop (M := M) (m := m) (L := L) (s := s)) :=
  continuous_apply (0 : Fin (s + 1))

public lemma continuous_multiLayerTotalAction (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) :
    Continuous (multiLayerTotalAction M spec m s) := by
  have hbot : Continuous (fun cfg : MultiLayerTorusConfig M m L s =>
      torusSqChordEnergy M (cfg (Fin.last s))) :=
    (continuous_torusSqChordEnergy_30b M (torusDim m L (Fin.last s).val)).comp
      (continuous_apply (Fin.last s))
  have hobs : ∀ r : Fin s, Continuous (fun cfg : MultiLayerTorusConfig M m L s =>
      oneLayerObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
        (cfg r.succ) (cfg r.castSucc)) := by
    intro r
    unfold oneLayerObsAction
    refine continuous_finsetSum _ fun Y _ => ?_
    have hV : Continuous (fun cfg : MultiLayerTorusConfig M m L s => M.ρ (cfg r.castSucc Y)) :=
      M.ρ_continuous.comp ((continuous_apply Y).comp (continuous_apply r.castSucc))
    have hmean : Continuous (fun cfg : MultiLayerTorusConfig M m L s =>
        blockMatrixMean M spec (readTorusBlockGen (torusDim m L r.castSucc.val) L
          (torusDim m L r.succ.val) Y (cfg r.succ))) := by
      unfold blockMatrixMean readTorusBlockGen
      refine continuous_finsetSum _ fun q _ => ?_
      let idx : TorusSite (torusDim m L r.succ.val) :=
        (((Y.1.val * L + q.1.val : ℕ) : ZMod (torusDim m L r.succ.val)),
         ((Y.2.val * L + q.2.val : ℕ) : ZMod (torusDim m L r.succ.val)))
      exact (M.ρ_continuous.comp ((continuous_apply idx).comp (continuous_apply r.succ))).const_smul
        (spec.b_wt q : ℂ)
    exact (continuous_frobNormSq_30b M).comp (hV.sub hmean)
  exact hbot.add (continuous_finsetSum Finset.univ fun r _ => hobs r)

private lemma frobNormSq_nonneg_30b {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner Matrix.trace Matrix.diag
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im]

private lemma frobNormSq_eq_zero_iff_30b {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h0
    unfold frobNormSq frobInner Matrix.trace Matrix.diag at h0
    rw [Complex.re_sum] at h0
    have hall_i := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im])).mp h0
    ext j i
    have hi := hall_i i (Finset.mem_univ i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum] at hi
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (A k i).re, sq_nonneg (A k i).im])).mp hi j (Finset.mem_univ j)
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hj
    have hre : (A j i).re = 0 := by nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im]
    have him : (A j i).im = 0 := by nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im]
    exact Complex.ext hre him
  · rintro rfl; unfold frobNormSq frobInner; simp

private lemma torusSqChordEnergy_nonneg_30b (M : PCMGroupRep) {n : ℕ} [NeZero n]
    (U : TorusConfig M n) : 0 ≤ torusSqChordEnergy M U :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma oneLayerObsAction_nonneg_30b (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L) (m n : ℕ) [NeZero m] [NeZero n]
    (U : TorusConfig M n) (V : TorusConfig M m) :
    0 ≤ oneLayerObsAction M spec m n U V :=
  Finset.sum_nonneg fun _ _ => frobNormSq_nonneg_30b _

public lemma multiLayerTotalAction_nonneg (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (cfg : MultiLayerTorusConfig M m L s) :
    0 ≤ multiLayerTotalAction M spec m s cfg :=
  add_nonneg (torusSqChordEnergy_nonneg_30b M _)
    (Finset.sum_nonneg fun r _ =>
      oneLayerObsAction_nonneg_30b M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
        (cfg r.succ) (cfg r.castSucc))

private lemma torusSqChordEnergy_eq_zero_iff_const (M : PCMGroupRep) {n : ℕ} [NeZero n]
    (U : TorusConfig M n) :
    torusSqChordEnergy M U = 0 ↔ ∃ g : M.G, ∀ x : TorusSite n, U x = g := by
  constructor
  · intro h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ => add_nonneg (sq_nonneg (torusEdgeChord M U x (stepX n)))
        (sq_nonneg (torusEdgeChord M U x (stepY n))))).mp h0
    have hstepX : ∀ x : TorusSite n, U x = U (x + stepX n) := by
      intro x
      have hx := hall x (Finset.mem_univ x)
      have hsq0 : torusEdgeChord M U x (stepX n) ^ 2 = 0 := by
        nlinarith [sq_nonneg (torusEdgeChord M U x (stepX n)),
                   sq_nonneg (torusEdgeChord M U x (stepY n))]
      have hcd0 : M.chordDist (U x) (U (x + stepX n)) = 0 := sq_eq_zero_iff.mp hsq0
      unfold PCMGroupRep.chordDist at hcd0
      have hf0 : frobNormSq (M.ρ (U x) - M.ρ (U (x + stepX n))) = 0 :=
        (Real.sqrt_eq_zero (frobNormSq_nonneg_30b _)).mp hcd0
      exact M.ρ_faithful (sub_eq_zero.mp ((frobNormSq_eq_zero_iff_30b _).mp hf0))
    have hstepY : ∀ x : TorusSite n, U x = U (x + stepY n) := by
      intro x
      have hx := hall x (Finset.mem_univ x)
      have hsq0 : torusEdgeChord M U x (stepY n) ^ 2 = 0 := by
        nlinarith [sq_nonneg (torusEdgeChord M U x (stepX n)),
                   sq_nonneg (torusEdgeChord M U x (stepY n))]
      have hcd0 : M.chordDist (U x) (U (x + stepY n)) = 0 := sq_eq_zero_iff.mp hsq0
      unfold PCMGroupRep.chordDist at hcd0
      have hf0 : frobNormSq (M.ρ (U x) - M.ρ (U (x + stepY n))) = 0 :=
        (Real.sqrt_eq_zero (frobNormSq_nonneg_30b _)).mp hcd0
      exact M.ρ_faithful (sub_eq_zero.mp ((frobNormSq_eq_zero_iff_30b _).mp hf0))
    refine ⟨U 0, fun x => ?_⟩
    have hX : ∀ k : ℕ, U ((k : ZMod n), (0 : ZMod n)) = U 0 := by
      intro k
      induction k with
      | zero => simp; rfl
      | succ k ih =>
        have h1 : (((k + 1 : ℕ) : ZMod n), (0 : ZMod n)) =
            ((k : ZMod n), (0 : ZMod n)) + stepX n := by
          ext <;> simp [stepX]
        rw [h1, ← hstepX, ih]
    have hY : ∀ (a : ZMod n) (l : ℕ), U (a, (l : ZMod n)) = U (a, 0) := by
      intro a l
      induction l with
      | zero => simp
      | succ l ih =>
        have h1 : (a, ((l + 1 : ℕ) : ZMod n)) = (a, (l : ZMod n)) + stepY n := by
          ext <;> simp [stepY]
        rw [h1, ← hstepY, ih]
    have hx_eq : x = ((x.1.val : ZMod n), (x.2.val : ZMod n)) := by
      ext <;> simp
    rw [hx_eq, hY, hX]
  · rintro ⟨g, hg⟩
    unfold torusSqChordEnergy torusEdgeChord PCMGroupRep.chordDist
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [hg x, hg (x + stepX n), hg (x + stepY n), sub_self,
      (frobNormSq_eq_zero_iff_30b _).mpr rfl, Real.sqrt_zero]
    ring

private lemma blockMatrixMean_const (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L) (g : M.G) :
    blockMatrixMean M spec (fun _ : Fin L × Fin L => g) = M.ρ g := by
  unfold blockMatrixMean
  rw [← Finset.sum_smul]
  have hsum : ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, spec.hb_sum, Complex.ofReal_one]
  rw [hsum, one_smul]

private lemma multiLayerTotalAction_eq_zero_iff_const (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (cfg : MultiLayerTorusConfig M m L s) :
    multiLayerTotalAction M spec m s cfg = 0 ↔ ∃ g : M.G, cfg = multiLayerConst M m L g s := by
  constructor
  · intro h0
    unfold multiLayerTotalAction at h0
    have h1_nn : 0 ≤ torusSqChordEnergy M (cfg (Fin.last s)) := torusSqChordEnergy_nonneg_30b M _
    have h2_nn : 0 ≤ ∑ r : Fin s, oneLayerObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
        (cfg r.succ) (cfg r.castSucc) :=
      Finset.sum_nonneg fun r _ =>
        oneLayerObsAction_nonneg_30b M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
          (cfg r.succ) (cfg r.castSucc)
    have hz1 : torusSqChordEnergy M (cfg (Fin.last s)) = 0 := by linarith
    have hz2 : ∑ r : Fin s, oneLayerObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
        (cfg r.succ) (cfg r.castSucc) = 0 := by linarith
    have hall_obs := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
      oneLayerObsAction_nonneg_30b M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
        (cfg r.succ) (cfg r.castSucc))).mp hz2
    obtain ⟨g, hg_bot⟩ := (torusSqChordEnergy_eq_zero_iff_const M (cfg (Fin.last s))).mp hz1
    have hdown : ∀ k : ℕ, (hk : k ≤ s) → cfg ⟨s - k, Nat.lt_succ_of_le (Nat.sub_le s k)⟩ = fun _ => g := by
      intro k
      induction k with
      | zero =>
        intro _
        have hlast : (⟨s - 0, Nat.lt_succ_of_le (Nat.sub_le s 0)⟩ : Fin (s + 1)) = Fin.last s :=
          Fin.ext (by simp)
        rw [hlast]
        exact funext hg_bot
      | succ k ih =>
        intro hk
        let r : Fin s := ⟨s - (k + 1), by omega⟩
        have hobs_r : oneLayerObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
            (cfg r.succ) (cfg r.castSucc) = 0 := hall_obs r (Finset.mem_univ r)
        have hsucc_eq : r.succ = (⟨s - k, Nat.lt_succ_of_le (Nat.sub_le s k)⟩ : Fin (s + 1)) :=
          Fin.ext (by dsimp only [r, Fin.succ]; omega)
        have hsucc_g : cfg r.succ = fun _ => g := by
          rw [hsucc_eq]; exact ih (by omega)
        have hcast_g : cfg r.castSucc = fun _ => g := by
          funext x
          unfold oneLayerObsAction at hobs_r
          have hY := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => frobNormSq_nonneg_30b _)).mp
            hobs_r x (Finset.mem_univ x)
          have hread : readTorusBlockGen (torusDim m L r.castSucc.val) L (torusDim m L r.succ.val) x
              (cfg r.succ) = fun _ => g := by
            funext p; unfold readTorusBlockGen; rw [hsucc_g]
          rw [hread, blockMatrixMean_const] at hY
          exact M.ρ_faithful (sub_eq_zero.mp ((frobNormSq_eq_zero_iff_30b _).mp hY))
        exact hcast_g
    refine ⟨g, funext fun r => ?_⟩
    have hr_eq : (⟨s - (s - r.val), Nat.lt_succ_of_le (Nat.sub_le s (s - r.val))⟩ : Fin (s + 1)) = r :=
      Fin.ext (by dsimp only; omega)
    have hval := hdown (s - r.val) (Nat.sub_le s r.val)
    rw [hr_eq] at hval
    exact hval
  · rintro ⟨g, rfl⟩
    unfold multiLayerTotalAction multiLayerConst
    have hz1 : torusSqChordEnergy M (fun _ : TorusSite (torusDim m L (Fin.last s).val) => g) = 0 :=
      (torusSqChordEnergy_eq_zero_iff_const M _).mpr ⟨g, fun _ => rfl⟩
    have hz2 : ∑ r : Fin s, oneLayerObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
        (fun _ => g) (fun _ => g) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      unfold oneLayerObsAction
      refine Finset.sum_eq_zero fun Y _ => ?_
      have hread : readTorusBlockGen (torusDim m L r.castSucc.val) L (torusDim m L r.succ.val) Y
          (fun _ => g) = fun _ => g := rfl
      rw [hread, blockMatrixMean_const, sub_self, (frobNormSq_eq_zero_iff_30b _).mpr rfl]
    rw [hz1, hz2, add_zero]

/-- Exact `(s + 1)`-layer pinned-at-top aligned-saddle uniqueness (`v1.tex:1441–1456`):
`multiLayerTotalAction cfg = 0` AND `multiLayerTop cfg 0 = 1` iff every spin at every layer is `1`! -/
public theorem multiLayerTotalAction_eq_zero_iff_allOne (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (cfg : MultiLayerTorusConfig M m L s) :
    (multiLayerTotalAction M spec m s cfg = 0 ∧ multiLayerTop cfg 0 = 1) ↔
      cfg = multiLayerConst M m L 1 s := by
  constructor
  · rintro ⟨h0, hpin⟩
    obtain ⟨g, rfl⟩ := (multiLayerTotalAction_eq_zero_iff_const M spec m s cfg).mp h0
    change g = 1 at hpin
    rw [hpin]
  · rintro rfl
    exact ⟨(multiLayerTotalAction_eq_zero_iff_const M spec m s _).mpr ⟨1, rfl⟩, rfl⟩

/-- Every block mean at a constant configuration `≡ g` lies strictly inside the open smooth
projection tube `inObsTube M spec` (`v1.tex:1443–1454`). -/
public lemma multiLayerConst_inObsTube (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (g : M.G) (Y : TorusSite m) :
    inObsTube M spec (readTorusBlock m L Y (fun _ : TorusSite (m * L) => g)) := by
  refine ⟨g, ?_⟩
  have hread : readTorusBlock m L Y (fun _ : TorusSite (m * L) => g) = fun _ => g := rfl
  rw [hread, blockMatrixMean_const, sub_self, (frobNormSq_eq_zero_iff_30b _).mpr rfl]
  exact sq_pos_of_pos spec.hδ_pos

/-- Compact exterior action gap (`v1.tex:1445–1456`): for ANY open neighborhood `U₀` of the
aligned identity stack `multiLayerConst M m L 1 s`, on the pinned slice `multiLayerTop cfg 0 = 1`
outside `U₀`, `multiLayerTotalAction` is bounded below by a strictly positive constant `δ > 0`! -/
public theorem exists_multilayer_exterior_gap (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (U₀ : Set (MultiLayerTorusConfig M m L s))
    (hU₀_open : IsOpen U₀)
    (h1_mem : multiLayerConst M m L 1 s ∈ U₀) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ cfg : MultiLayerTorusConfig M m L s,
        multiLayerTop cfg 0 = 1 → cfg ∉ U₀ →
        δ ≤ multiLayerTotalAction M spec m s cfg := by
  let K : Set (MultiLayerTorusConfig M m L s) :=
    {cfg | multiLayerTop cfg 0 = 1} ∩ U₀ᶜ
  have hpin_closed : IsClosed {cfg : MultiLayerTorusConfig M m L s | multiLayerTop cfg 0 = 1} :=
    isClosed_eq ((continuous_apply (0 : TorusSite m)).comp (continuous_multiLayerTop M m L s))
      continuous_const
  have hK_compact : IsCompact K := (hpin_closed.inter hU₀_open.isClosed_compl).isCompact
  by_cases hKne : K.Nonempty
  · obtain ⟨cfg₀, hcfg₀_mem, hcfg₀_min⟩ :=
      hK_compact.exists_isMinOn hKne (continuous_multiLayerTotalAction M spec m s).continuousOn
    have hpos : 0 < multiLayerTotalAction M spec m s cfg₀ := by
      refine lt_of_le_of_ne (multiLayerTotalAction_nonneg M spec m s cfg₀) ?_
      intro h0
      have hall1 : cfg₀ = multiLayerConst M m L 1 s :=
        (multiLayerTotalAction_eq_zero_iff_allOne M spec m s cfg₀).mp ⟨h0.symm, hcfg₀_mem.1⟩
      exact hcfg₀_mem.2 (hall1 ▸ h1_mem)
    exact ⟨multiLayerTotalAction M spec m s cfg₀, hpos, fun cfg hpin hnot =>
      hcfg₀_min ⟨hpin, hnot⟩⟩
  · refine ⟨1, zero_lt_one, fun cfg hpin hnot => ?_⟩
    exact absurd ⟨cfg, ⟨hpin, hnot⟩⟩ hKne

/-- TRUE two-branch projected + tagged single-layer observation chord action (`v1.tex:1441–1456`):
at each coarse block `Y`, uses `spec.proj (blockMatrixMean M spec blk)` when `blk ∈ inObsTube`
and the fallback tag spin `blk (tag Y)` outside `inObsTube`. -/
noncomputable def oneLayerTrueObsAction (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L) (m n : ℕ) [NeZero m] [NeZero n]
    (tag : TorusSite m → Fin L × Fin L)
    (U : TorusConfig M n) (V : TorusConfig M m) : ℝ :=
  letI : DecidablePred (inObsTube M spec) := Classical.decPred _
  ∑ Y : TorusSite m,
    let blk := readTorusBlockGen m L n Y U
    let target := if inObsTube M spec blk then spec.proj (blockMatrixMean M spec blk)
                  else blk (tag Y)
    M.chordDist (V Y) target ^ 2

/-- TRUE `(s + 1)`-layer pinned-at-top bond + two-branch projected/tagged observation action
(`v1.tex:1441–1456`). -/
noncomputable def multiLayerTrueObsAction (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (cfg : MultiLayerTorusConfig M m L s) : ℝ :=
  torusSqChordEnergy M (cfg (Fin.last s)) +
    ∑ r : Fin s, oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
      (tags r) (cfg r.succ) (cfg r.castSucc)

/-- Compact exterior action gap for the **TRUE two-branch projected + tagged** `(s + 1)`-layer
action `multiLayerTrueObsAction` (`v1.tex:1445–1456`): off ANY open neighborhood `U₀` of
`multiLayerConst M m L 1 s` in the pinned slice `multiLayerTop cfg 0 = 1`, there exists `δ > 0`
such that `multiLayerTrueObsAction ≥ δ` uniformly over ALL configurations outside `U₀` AND ALL
fallback tag choices `tags`! -/
public theorem exists_multilayer_true_projected_exterior_gap (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (U₀ : Set (MultiLayerTorusConfig M m L s))
    (hU₀_open : IsOpen U₀)
    (h1_mem : multiLayerConst M m L 1 s ∈ U₀) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (cfg : MultiLayerTorusConfig M m L s)
        (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L),
        multiLayerTop cfg 0 = 1 → cfg ∉ U₀ →
        δ ≤ multiLayerTrueObsAction M spec m s tags cfg := by
  let K : Set (MultiLayerTorusConfig M m L s) :=
    {cfg | multiLayerTop cfg 0 = 1} ∩ U₀ᶜ
  have hpin_closed : IsClosed {cfg : MultiLayerTorusConfig M m L s | multiLayerTop cfg 0 = 1} :=
    isClosed_eq ((continuous_apply (0 : TorusSite m)).comp (continuous_multiLayerTop M m L s))
      continuous_const
  have hK_compact : IsCompact K := (hpin_closed.inter hU₀_open.isClosed_compl).isCompact
  -- Proof by contradiction using a compact cluster point on `K` (no metrizability or continuity of `proj` needed!)
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ (cfg : MultiLayerTorusConfig M m L s)
      (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L),
      cfg ∈ K ∧ multiLayerTrueObsAction M spec m s tags cfg < 1 / ((n : ℝ) + 1) := by
    intro n
    rcases hno (1 / ((n : ℝ) + 1)) (by positivity) with ⟨cfg, tags, hpin, hnot, hlt⟩
    exact ⟨cfg, tags, ⟨hpin, hnot⟩, hlt⟩
  choose cfgSeq tagSeq hcfg_K hact_lt using hseq
  -- Extract a cluster point `cfg* ∈ K` of `cfgSeq` via compactness of `K`
  have hmem_atTop : Filter.map cfgSeq Filter.atTop ≤ Filter.principal K :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hcfg_K))
  have : Filter.NeBot (Filter.map cfgSeq Filter.atTop) := Filter.map_neBot
  obtain ⟨cfgStar, hcfgStar_K, hclus⟩ := hK_compact.exists_clusterPt hmem_atTop
  have hclus_ex : ∀ s ∈ nhds cfgStar, ∀ N : ℕ, ∃ n ≥ N, cfgSeq n ∈ s := by
    intro s hs N
    have hmem : s ∩ cfgSeq '' Set.Ici N ∈ nhds cfgStar ⊓ Filter.map cfgSeq Filter.atTop :=
      Filter.inter_mem_inf hs (Filter.image_mem_map (Filter.Ici_mem_atTop N))
    rcases hclus.nonempty_of_mem hmem with ⟨_, hx_s, n, hnN, rfl⟩
    exact ⟨n, hnN, hx_s⟩
  -- Step 1: Show microscopic bond energy vanishes at `cfgStar`
  have hbot_cont : Continuous (fun cfg : MultiLayerTorusConfig M m L s =>
      torusSqChordEnergy M (cfg (Fin.last s))) :=
    (continuous_torusSqChordEnergy_30b M (torusDim m L (Fin.last s).val)).comp
      (continuous_apply (Fin.last s))
  have hbot_zero : torusSqChordEnergy M (cfgStar (Fin.last s)) = 0 := by
    refine le_antisymm ?_ (torusSqChordEnergy_nonneg_30b M _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hnbhd : {cfg : MultiLayerTorusConfig M m L s |
        |torusSqChordEnergy M (cfg (Fin.last s)) - torusSqChordEnergy M (cfgStar (Fin.last s))| < ε / 2} ∈
        nhds cfgStar :=
      (isOpen_lt ((hbot_cont.sub continuous_const).abs) continuous_const).mem_nhds
        (by simp [half_pos hε])
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    rcases hclus_ex _ hnbhd N with ⟨n, hnN, hn_close⟩
    have hact_n := hact_lt n
    have hobs_nn : 0 ≤ ∑ r : Fin s, oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val)
        (torusDim m L r.succ.val) (tagSeq n r) (cfgSeq n r.succ) (cfgSeq n r.castSucc) :=
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hbot_lt : torusSqChordEnergy M (cfgSeq n (Fin.last s)) < 1 / ((n : ℝ) + 1) := by
      unfold multiLayerTrueObsAction at hact_n; linarith
    have h1n_lt : 1 / ((n : ℝ) + 1) < ε / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have hNr : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
      have h2ε : 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    have hnn_bot : 0 ≤ torusSqChordEnergy M (cfgSeq n (Fin.last s)) :=
      torusSqChordEnergy_nonneg_30b M _
    have hn_close' : |torusSqChordEnergy M (cfgSeq n (Fin.last s)) -
        torusSqChordEnergy M (cfgStar (Fin.last s))| < ε / 2 := hn_close
    have hdist := (abs_lt.mp hn_close').1
    linarith
  obtain ⟨g, hg_bot⟩ := (torusSqChordEnergy_eq_zero_iff_const M (cfgStar (Fin.last s))).mp hbot_zero
  -- Step 2: Downward induction using openness of `inObsTube` + nearest-point inequality `spec.proj_nearest`!
  have hdown : ∀ k : ℕ, (hk : k ≤ s) → cfgStar ⟨s - k, Nat.lt_succ_of_le (Nat.sub_le s k)⟩ = fun _ => g := by
    intro k
    induction k with
    | zero =>
      intro _
      have hlast : (⟨s - 0, Nat.lt_succ_of_le (Nat.sub_le s 0)⟩ : Fin (s + 1)) = Fin.last s :=
        Fin.ext (by simp)
      rw [hlast]; exact funext hg_bot
    | succ k ih =>
      intro hk
      let r : Fin s := ⟨s - (k + 1), by omega⟩
      have hsucc_eq : r.succ = (⟨s - k, Nat.lt_succ_of_le (Nat.sub_le s k)⟩ : Fin (s + 1)) :=
        Fin.ext (by dsimp only [r, Fin.succ]; omega)
      have hsucc_g : cfgStar r.succ = fun _ => g := by rw [hsucc_eq]; exact ih (by omega)
      have hcast_g : cfgStar r.castSucc = fun _ => g := by
        funext Y
        have hmean_cont : Continuous (fun cfg : MultiLayerTorusConfig M m L s =>
            blockMatrixMean M spec (readTorusBlockGen (torusDim m L r.castSucc.val) L
              (torusDim m L r.succ.val) Y (cfg r.succ))) := by
          unfold blockMatrixMean readTorusBlockGen
          refine continuous_finsetSum _ fun q _ => ?_
          let idx : TorusSite (torusDim m L r.succ.val) :=
            (((Y.1.val * L + q.1.val : ℕ) : ZMod (torusDim m L r.succ.val)),
             ((Y.2.val * L + q.2.val : ℕ) : ZMod (torusDim m L r.succ.val)))
          exact (M.ρ_continuous.comp ((continuous_apply idx).comp (continuous_apply r.succ))).const_smul
            (spec.b_wt q : ℂ)
        have hV_cont : Continuous (fun cfg : MultiLayerTorusConfig M m L s =>
            M.ρ (cfg r.castSucc Y)) :=
          M.ρ_continuous.comp ((continuous_apply Y).comp (continuous_apply r.castSucc))
        have hmean_star : blockMatrixMean M spec (readTorusBlockGen (torusDim m L r.castSucc.val) L
            (torusDim m L r.succ.val) Y (cfgStar r.succ)) = M.ρ g := by
          have hread : readTorusBlockGen (torusDim m L r.castSucc.val) L
              (torusDim m L r.succ.val) Y (cfgStar r.succ) = fun _ => g := by
            funext p; unfold readTorusBlockGen; rw [hsucc_g]
          rw [hread, blockMatrixMean_const]
        -- Show `frobNormSq (M.ρ (cfgStar r.castSucc Y) - M.ρ g) = 0`!
        have hf0 : frobNormSq (M.ρ (cfgStar r.castSucc Y) - M.ρ g) = 0 := by
          refine le_antisymm ?_ (frobNormSq_nonneg_30b _)
          refine le_of_forall_pos_le_add fun ε hε => ?_
          rw [zero_add]
          let η : ℝ := min (spec.δ / 2) (Real.sqrt ε / 4)
          have hη_pos : 0 < η := lt_min (half_pos spec.hδ_pos) (by positivity)
          -- Open neighborhood where `‖m_Y(cfg) - ρ(g)‖ < η` AND `‖ρ(V_Y(cfg)) - ρ(V_Y(cfgStar))‖ < η`
          have hnbhd1 : {cfg : MultiLayerTorusConfig M m L s |
              frobNormSq (blockMatrixMean M spec (readTorusBlockGen (torusDim m L r.castSucc.val) L
                (torusDim m L r.succ.val) Y (cfg r.succ)) - M.ρ g) < η ^ 2} ∈ nhds cfgStar :=
            (isOpen_lt ((continuous_frobNormSq_30b M).comp (hmean_cont.sub continuous_const))
              continuous_const).mem_nhds (by
                show frobNormSq (blockMatrixMean M spec (readTorusBlockGen (torusDim m L r.castSucc.val) L
                  (torusDim m L r.succ.val) Y (cfgStar r.succ)) - M.ρ g) < η ^ 2
                rw [hmean_star, sub_self, (frobNormSq_eq_zero_iff_30b _).mpr rfl]
                exact sq_pos_of_pos hη_pos)
          have hnbhd2 : {cfg : MultiLayerTorusConfig M m L s |
              frobNormSq (M.ρ (cfg r.castSucc Y) - M.ρ (cfgStar r.castSucc Y)) < η ^ 2} ∈ nhds cfgStar :=
            (isOpen_lt ((continuous_frobNormSq_30b M).comp (hV_cont.sub continuous_const))
              continuous_const).mem_nhds (by
                show frobNormSq (M.ρ (cfgStar r.castSucc Y) - M.ρ (cfgStar r.castSucc Y)) < η ^ 2
                rw [sub_self, (frobNormSq_eq_zero_iff_30b _).mpr rfl]
                exact sq_pos_of_pos hη_pos)
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / η ^ 2)
          rcases hclus_ex _ (Filter.inter_mem hnbhd1 hnbhd2) N with ⟨n, hnN, hm_lt, hV_lt⟩
          let blk := readTorusBlockGen (torusDim m L r.castSucc.val) L (torusDim m L r.succ.val) Y
            (cfgSeq n r.succ)
          let mY := blockMatrixMean M spec blk
          have hm_lt' : frobNormSq (mY - M.ρ g) < η ^ 2 := hm_lt
          have hV_lt' : frobNormSq (M.ρ (cfgSeq n r.castSucc Y) - M.ρ (cfgStar r.castSucc Y)) < η ^ 2 := hV_lt
          have hη_lt_δ : η < spec.δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self spec.hδ_pos)
          have htube : inObsTube M spec blk := ⟨g, hm_lt'.trans (pow_lt_pow_left₀ hη_lt_δ hη_pos.le (by norm_num))⟩
          -- Nearest-point property: `‖mY - ρ(proj mY)‖² ≤ ‖mY - ρ(g)‖² < η²`
          have hproj_near : frobNormSq (mY - M.ρ (spec.proj mY)) < η ^ 2 :=
            lt_of_le_of_lt (spec.proj_nearest mY htube g) hm_lt'
          -- True action gives `‖ρ(V_Y(n)) - ρ(proj mY)‖² < 1/(n+1) < η²`
          have hact_n := hact_lt n
          have hterm_le : M.chordDist (cfgSeq n r.castSucc Y) (spec.proj mY) ^ 2 ≤
              multiLayerTrueObsAction M spec m s (tagSeq n) (cfgSeq n) := by
            unfold multiLayerTrueObsAction
            have h1 : 0 ≤ torusSqChordEnergy M (cfgSeq n (Fin.last s)) :=
              torusSqChordEnergy_nonneg_30b M _
            have h2 : oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val)
                (torusDim m L r.succ.val) (tagSeq n r) (cfgSeq n r.succ) (cfgSeq n r.castSucc) ≤
                ∑ r' : Fin s, oneLayerTrueObsAction M spec (torusDim m L r'.castSucc.val)
                  (torusDim m L r'.succ.val) (tagSeq n r') (cfgSeq n r'.succ) (cfgSeq n r'.castSucc) :=
              Finset.single_le_sum (f := fun r' : Fin s =>
                oneLayerTrueObsAction M spec (torusDim m L r'.castSucc.val)
                  (torusDim m L r'.succ.val) (tagSeq n r') (cfgSeq n r'.succ) (cfgSeq n r'.castSucc))
                (fun r' _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
                (Finset.mem_univ r)
            have h3 : M.chordDist (cfgSeq n r.castSucc Y) (spec.proj mY) ^ 2 ≤
                oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val)
                  (torusDim m L r.succ.val) (tagSeq n r) (cfgSeq n r.succ) (cfgSeq n r.castSucc) := by
              unfold oneLayerTrueObsAction
              have hle := Finset.single_le_sum (f := fun Y' : TorusSite (torusDim m L r.castSucc.val) =>
                  letI : DecidablePred (inObsTube M spec) := Classical.decPred _
                  let blk' := readTorusBlockGen (torusDim m L r.castSucc.val) L
                    (torusDim m L r.succ.val) Y' (cfgSeq n r.succ)
                  let tgt := if inObsTube M spec blk' then spec.proj (blockMatrixMean M spec blk')
                             else blk' (tagSeq n r Y')
                  M.chordDist (cfgSeq n r.castSucc Y') tgt ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ Y)
              simpa only [htube, ↓reduceIte, blk, mY] using hle
            linarith
          have h1n_lt : 1 / ((n : ℝ) + 1) < η ^ 2 := by
            rw [div_lt_iff₀ (by positivity)]
            have hNr : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
            have h1 : 1 < (N : ℝ) * η ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hη_pos)).mp hN
            nlinarith [sq_pos_of_pos hη_pos]
          have hVproj_lt : frobNormSq (M.ρ (cfgSeq n r.castSucc Y) - M.ρ (spec.proj mY)) < η ^ 2 := by
            have hsq : M.chordDist (cfgSeq n r.castSucc Y) (spec.proj mY) ^ 2 =
                frobNormSq (M.ρ (cfgSeq n r.castSucc Y) - M.ρ (spec.proj mY)) :=
              Real.sq_sqrt (frobNormSq_nonneg_30b _)
            linarith
          -- Cauchy-Schwarz 4-term square bound: `‖A + B + C + D‖_F² ≤ 4 (‖A‖² + ‖B‖² + ‖C‖² + ‖D‖²)`
          have h4sq : ∀ A₁ A₂ A₃ A₄ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
              frobNormSq (A₁ + A₂ + A₃ + A₄) ≤
                4 * (frobNormSq A₁ + frobNormSq A₂ + frobNormSq A₃ + frobNormSq A₄) := by
            intro A₁ A₂ A₃ A₄
            unfold frobNormSq frobInner Matrix.trace Matrix.diag
            simp only [Complex.re_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
              Matrix.add_apply, Complex.add_re, Complex.add_im]
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
              Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
              Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ => ?_
            nlinarith [sq_nonneg ((A₁ j i).re - (A₂ j i).re), sq_nonneg ((A₁ j i).re - (A₃ j i).re),
              sq_nonneg ((A₁ j i).re - (A₄ j i).re), sq_nonneg ((A₂ j i).re - (A₃ j i).re),
              sq_nonneg ((A₂ j i).re - (A₄ j i).re), sq_nonneg ((A₃ j i).re - (A₄ j i).re),
              sq_nonneg ((A₁ j i).im - (A₂ j i).im), sq_nonneg ((A₁ j i).im - (A₃ j i).im),
              sq_nonneg ((A₁ j i).im - (A₄ j i).im), sq_nonneg ((A₂ j i).im - (A₃ j i).im),
              sq_nonneg ((A₂ j i).im - (A₄ j i).im), sq_nonneg ((A₃ j i).im - (A₄ j i).im)]
          have hneg_frob : ∀ A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, frobNormSq (-A) = frobNormSq A := by
            intro A; unfold frobNormSq frobInner
            rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
          have hdecomp : M.ρ (cfgStar r.castSucc Y) - M.ρ g =
              -(M.ρ (cfgSeq n r.castSucc Y) - M.ρ (cfgStar r.castSucc Y)) +
              (M.ρ (cfgSeq n r.castSucc Y) - M.ρ (spec.proj mY)) +
              -(mY - M.ρ (spec.proj mY)) +
              (mY - M.ρ g) := by abel
          have h16 : frobNormSq (M.ρ (cfgStar r.castSucc Y) - M.ρ g) ≤ 16 * η ^ 2 := by
            rw [hdecomp]
            have hb := h4sq (-(M.ρ (cfgSeq n r.castSucc Y) - M.ρ (cfgStar r.castSucc Y)))
              (M.ρ (cfgSeq n r.castSucc Y) - M.ρ (spec.proj mY))
              (-(mY - M.ρ (spec.proj mY))) (mY - M.ρ g)
            rw [hneg_frob, hneg_frob] at hb
            linarith [hm_lt', hV_lt', hproj_near, hVproj_lt]
          have hη_sq_le : 16 * η ^ 2 ≤ ε := by
            have h1 : η ≤ Real.sqrt ε / 4 := min_le_right _ _
            have h2 := pow_le_pow_left₀ hη_pos.le h1 2
            rw [div_pow, Real.sq_sqrt hε.le] at h2
            linarith
          linarith
        exact M.ρ_faithful (sub_eq_zero.mp ((frobNormSq_eq_zero_iff_30b _).mp hf0))
      exact hcast_g
  -- Step 3: Every layer of `cfgStar` is `≡ g`, and pinning at `r = 0` forces `g = 1`, contradicting `cfgStar ∉ U₀`!
  have hall_g : cfgStar = multiLayerConst M m L g s := by
    funext r
    have hr_eq : (⟨s - (s - r.val), Nat.lt_succ_of_le (Nat.sub_le s (s - r.val))⟩ : Fin (s + 1)) = r :=
      Fin.ext (by dsimp only; omega)
    have hval := hdown (s - r.val) (Nat.sub_le s r.val)
    rw [hr_eq] at hval
    exact hval
  have hg1 : g = 1 := by
    have hpin := hcfgStar_K.1
    rw [hall_g] at hpin
    exact hpin
  rw [hg1] at hall_g
  exact hcfgStar_K.2 (hall_g ▸ h1_mem)

/-! ### 3. Fresh Cesàro-Slope Calibration Reduction & Bridge to `DriftExternalInputs M B PT` -/

/-- Elementary Cesàro-slope uniqueness: if a real sequence `a : ℕ → ℝ` stays within a fixed
constant `K` of `slope₁ * s` for all `s`, AND approximates `slope₂ * s` up to `C + ε * s` at
arbitrarily large depths for every `ε > 0`, then `slope₁ = slope₂`! -/
public theorem eq_of_sublinear_cesaro_approx (a : ℕ → ℝ) (slope₁ slope₂ K : ℝ) (hK : 0 ≤ K)
    (h1 : ∀ s : ℕ, |a s - slope₁ * (s : ℝ)| ≤ K)
    (h2 : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ k : ℕ, ∃ s : ℕ, k ≤ s ∧ |a s - slope₂ * (s : ℝ)| ≤ C + ε * (s : ℝ)) :
    slope₁ = slope₂ := by
  have habs_le : ∀ η : ℝ, 0 < η → |slope₁ - slope₂| ≤ η := by
    intro η hη
    obtain ⟨C, hC⟩ := h2 (η / 2) (half_pos hη)
    let k : ℕ := Nat.ceil ((|C| + K + 1) / (η / 2)) + 1
    obtain ⟨s, hs, hbound⟩ := hC k
    have hs_pos_nat : 0 < s := by dsimp only [k] at hs; omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos_nat
    have hk_le_s : (|C| + K + 1) / (η / 2) ≤ (s : ℝ) := by
      have h1' : Nat.ceil ((|C| + K + 1) / (η / 2)) ≤ s := by dsimp only [k] at hs; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1')
    have hCK_lt : |C| + K ≤ (η / 2) * (s : ℝ) := by
      have hmul := (div_le_iff₀ (half_pos hη)).mp hk_le_s
      linarith
    have hdiff_s : |(slope₁ - slope₂) * (s : ℝ)| ≤ |C| + K + (η / 2) * (s : ℝ) := by
      have hrew : (slope₁ - slope₂) * (s : ℝ) = (a s - slope₂ * (s : ℝ)) - (a s - slope₁ * (s : ℝ)) := by
        ring
      rw [hrew]
      have htri := abs_sub (a s - slope₂ * (s : ℝ)) (a s - slope₁ * (s : ℝ))
      have hC_le : C ≤ |C| := le_abs_self C
      linarith [h1 s, hbound]
    rw [abs_mul, abs_of_pos hs_pos] at hdiff_s
    have hdiv : |slope₁ - slope₂| ≤ (|C| + K + (η / 2) * (s : ℝ)) / (s : ℝ) :=
      (le_div_iff₀ hs_pos).mpr hdiff_s
    have hsplit : (|C| + K + (η / 2) * (s : ℝ)) / (s : ℝ) = (|C| + K) / (s : ℝ) + η / 2 := by
      field_simp [hs_pos.ne']
    have hpart : (|C| + K) / (s : ℝ) ≤ η / 2 := (div_le_iff₀ hs_pos).mpr (by linarith)
    linarith
  have hzero : |slope₁ - slope₂| = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun η hη => by simpa using habs_le η hη) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

/-- Sublinear doubled-coefficient calibration predicate at arbitrarily large depths:
for every tolerance `ε > 0`, there exists `C` such that for arbitrarily large `s ≥ k` there is
a terminal period `m ≥ 4` with doubled `A`-vs-`B_s` discrepancy plus `|(3d/2) γ_m|` at most
`C + ε s`. -/
def SublinearDoubledCalibration {M : PCMGroupRep} (B : BlockClosureExternalInputs M)
    (PT : PinnedTorusSystem M) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ k : ℕ, ∃ s : ℕ, k ≤ s ∧ ∃ m : ℕ, 4 ≤ m ∧
    |(4 * PT.A_val (m * B.L ^ s) - PT.A_val (2 * (m * B.L ^ s))) -
      (3 * (M.dim : ℝ) / 2) * (∑ h ∈ Finset.range s, B.alpha h)| +
    |(3 * (M.dim : ℝ) / 2) * blockGamma M m| ≤ C + ε * (s : ℝ)

/-- Fresh Cesàro-slope proof that `SublinearDoubledCalibration B PT` + `B.alpha_exp_conv` +
`PT`'s Green asymptotic imply BOTH `B.alpha_lim = -blockGamma M B.L` AND uniform bounded drift
`∃ D ≥ 0, ∀ s, |(∑_{h < s} B.alpha h) + blockGamma M B.L * s| ≤ D`! -/
public theorem sublinearDoubledCalibration_implies_drift
    (M : PCMGroupRep) (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M)
    (CG : ℝ) (hCG : 0 ≤ CG)
    (hgreen : ∀ (n : ℕ) [NeZero n] (hn : 4 ≤ n),
      |(PT.T_green n hn).G 0 - Real.log (n : ℝ) / (2 * Real.pi)| ≤ CG)
    (hcal : SublinearDoubledCalibration B PT) :
    B.alpha_lim = -blockGamma M B.L ∧
    ∃ D ≥ 0, ∀ s : ℕ,
      |(∑ h ∈ Finset.range s, B.alpha h) + blockGamma M B.L * (s : ℝ)| ≤ D := by
  let sc : ℝ := 3 * (M.dim : ℝ) / 2
  have hsc_pos : 0 < sc := by
    have hd : (0 : ℝ) < (M.dim : ℝ) := by exact_mod_cast M.dim_pos
    dsimp only [sc]; positivity
  -- Uniform geometric tail budget `D` for `∑_{h < s} (α_h - α_lim)`
  let D : ℝ := ∑' h : ℕ, B.Cconv * B.rho_conv ^ h
  have hterm_nn : ∀ h : ℕ, 0 ≤ B.Cconv * B.rho_conv ^ h :=
    fun h => mul_nonneg B.hCconv (pow_nonneg B.hrho_nonneg h)
  have hD_nn : 0 ≤ D := tsum_nonneg hterm_nn
  have hD_sum : Summable (fun h : ℕ => B.Cconv * B.rho_conv ^ h) :=
    (summable_geometric_of_lt_one B.hrho_nonneg B.hrho_lt_one).mul_left B.Cconv
  have halpha_tail : ∀ s : ℕ, |(∑ h ∈ Finset.range s, B.alpha h) - B.alpha_lim * (s : ℝ)| ≤ D := by
    intro s
    have hrew : (∑ h ∈ Finset.range s, B.alpha h) - B.alpha_lim * (s : ℝ) =
        ∑ h ∈ Finset.range s, (B.alpha h - B.alpha_lim) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    rw [hrew]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun h _ => B.alpha_exp_conv h).trans
        (hD_sum.sum_le_tsum (Finset.range s) fun h _ => hterm_nn h))
  -- Uniform constant `K_pt` for `|(4 A(n) - A(2 n)) + sc * blockGamma M n|` across all `n ≥ 4`
  let Crho : ℝ := cRhoConst M PT.quarticTraceExpect
  let K_pt : ℝ := |Crho| * 3 + ((M.dim : ℝ) * M.cG / 8) * (5 * CG + Real.log 2 / (2 * Real.pi))
  have hKpt_nn : 0 ≤ K_pt := by
    have hcG := M.cG_pos; have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hpi := Real.pi_pos
    dsimp only [K_pt]; positivity
  have hpt_bd : ∀ n : ℕ, 4 ≤ n →
      |(4 * PT.A_val n - PT.A_val (2 * n)) + sc * blockGamma M n| ≤ K_pt := by
    intro n hn
    have hn2 : 4 ≤ 2 * n := by omega
    have : NeZero n := ⟨by omega⟩
    have : NeZero (2 * n) := ⟨by omega⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hdoub := PCMMassGap.Proofs.doubling_cancellation_and_winding_sum_proof.1 n (by omega)
    have hAn := PCMMassGap.Proofs.lemma_4_1_pinned_torus_proof M PT n hn
    have hA2n := PCMMassGap.Proofs.lemma_4_1_pinned_torus_proof M PT (2 * n) hn2
    have hrew : (4 * PT.A_val n - PT.A_val (2 * n)) + sc * blockGamma M n =
        Crho * (-(3 / 2 : ℝ) + 15 / (16 * (n : ℝ) ^ 2)) -
        ((M.dim : ℝ) * M.cG / 8) *
          (4 * ((PT.T_green n hn).G 0 - Real.log (n : ℝ) / (2 * Real.pi)) -
           ((PT.T_green (2 * n) hn2).G 0 - Real.log ((2 * n : ℕ) : ℝ) / (2 * Real.pi)) -
           Real.log 2 / (2 * Real.pi)) := by
      rw [hAn, hA2n]
      have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
      rw [hcast]
      have hlin :
          4 * (Crho * (n : ℝ) ^ 2 * torusRN n ^ 2 - (M.dim : ℝ) * M.cG / 8 * (PT.T_green n hn).G 0) -
            (Crho * (2 * (n : ℝ)) ^ 2 * torusRN (2 * n) ^ 2 -
              (M.dim : ℝ) * M.cG / 8 * (PT.T_green (2 * n) hn2).G 0) =
          Crho * (4 * (n : ℝ) ^ 2 * torusRN n ^ 2 - (2 * (n : ℝ)) ^ 2 * torusRN (2 * n) ^ 2) -
            (M.dim : ℝ) * M.cG / 8 * (4 * (PT.T_green n hn).G 0 - (PT.T_green (2 * n) hn2).G 0) := by
        ring
      dsimp only [Crho] at hlin ⊢
      rw [hlin, hdoub, Real.log_mul (by norm_num) hn_pos.ne']
      dsimp only [sc, blockGamma]
      ring
    rw [hrew]
    have hfrac : |-(3 / 2 : ℝ) + 15 / (16 * (n : ℝ) ^ 2)| ≤ 3 := by
      have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : 0 ≤ 15 / (16 * (n : ℝ) ^ 2) := by positivity
      have h2 : 15 / (16 * (n : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      rw [abs_le]; constructor <;> linarith
    have hcG_nn : 0 ≤ (M.dim : ℝ) * M.cG / 8 := by have := M.cG_pos; positivity
    have hlog2_nn : 0 ≤ Real.log 2 / (2 * Real.pi) :=
      div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
    have hG_bd :
        |4 * ((PT.T_green n hn).G 0 - Real.log (n : ℝ) / (2 * Real.pi)) -
         ((PT.T_green (2 * n) hn2).G 0 - Real.log ((2 * n : ℕ) : ℝ) / (2 * Real.pi)) -
         Real.log 2 / (2 * Real.pi)| ≤ 5 * CG + Real.log 2 / (2 * Real.pi) := by
      have ht1 := abs_sub
        (4 * ((PT.T_green n hn).G 0 - Real.log (n : ℝ) / (2 * Real.pi)) -
          ((PT.T_green (2 * n) hn2).G 0 - Real.log ((2 * n : ℕ) : ℝ) / (2 * Real.pi)))
        (Real.log 2 / (2 * Real.pi))
      have ht2 := abs_sub
        (4 * ((PT.T_green n hn).G 0 - Real.log (n : ℝ) / (2 * Real.pi)))
        ((PT.T_green (2 * n) hn2).G 0 - Real.log ((2 * n : ℕ) : ℝ) / (2 * Real.pi))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at ht2
      rw [abs_of_nonneg hlog2_nn] at ht1
      linarith [hgreen n hn, hgreen (2 * n) hn2]
    have ht := abs_sub
      (Crho * (-(3 / 2 : ℝ) + 15 / (16 * (n : ℝ) ^ 2)))
      (((M.dim : ℝ) * M.cG / 8) *
        (4 * ((PT.T_green n hn).G 0 - Real.log (n : ℝ) / (2 * Real.pi)) -
         ((PT.T_green (2 * n) hn2).G 0 - Real.log ((2 * n : ℕ) : ℝ) / (2 * Real.pi)) -
         Real.log 2 / (2 * Real.pi)))
    rw [abs_mul, abs_mul ((M.dim : ℝ) * M.cG / 8), abs_of_nonneg hcG_nn] at ht
    have hm1 := mul_le_mul_of_nonneg_left hfrac (abs_nonneg Crho)
    have hm2 := mul_le_mul_of_nonneg_left hG_bd hcG_nn
    dsimp only [K_pt]; linarith
  -- Apply `eq_of_sublinear_cesaro_approx` to `a s := sc * ∑_{h < s} B.alpha h`
  have hslope_eq : sc * B.alpha_lim = -(sc * blockGamma M B.L) := by
    refine eq_of_sublinear_cesaro_approx (fun s => sc * ∑ h ∈ Finset.range s, B.alpha h)
      (sc * B.alpha_lim) (-(sc * blockGamma M B.L)) (sc * D) (mul_nonneg hsc_pos.le hD_nn) ?_ ?_
    · intro s
      have hrew : sc * (∑ h ∈ Finset.range s, B.alpha h) - sc * B.alpha_lim * (s : ℝ) =
          sc * ((∑ h ∈ Finset.range s, B.alpha h) - B.alpha_lim * (s : ℝ)) := by ring
      rw [hrew, abs_mul, abs_of_pos hsc_pos]
      exact mul_le_mul_of_nonneg_left (halpha_tail s) hsc_pos.le
    · intro ε hε
      obtain ⟨C, hC⟩ := hcal ε hε
      refine ⟨C + K_pt, fun k => ?_⟩
      obtain ⟨s, hs, m, hm, htrial⟩ := hC k
      refine ⟨s, hs, ?_⟩
      have hL1 : 1 ≤ B.L := le_trans (by decide) B.hL
      have hn4 : 4 ≤ m * B.L ^ s := hm.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow s _ hL1))
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hLpos : (0 : ℝ) < (B.L : ℝ) := by exact_mod_cast hL1
      have hgam : blockGamma M (m * B.L ^ s) = blockGamma M m + blockGamma M B.L * (s : ℝ) := by
        simp only [blockGamma, Nat.cast_mul, Nat.cast_pow,
          Real.log_mul hmpos.ne' (pow_ne_zero s hLpos.ne'), Real.log_pow]
        ring
      let n := m * B.L ^ s
      have hrew : sc * (∑ h ∈ Finset.range s, B.alpha h) - -(sc * blockGamma M B.L) * (s : ℝ) =
          ((4 * PT.A_val n - PT.A_val (2 * n)) + sc * blockGamma M n) -
          ((4 * PT.A_val n - PT.A_val (2 * n)) - sc * (∑ h ∈ Finset.range s, B.alpha h)) -
          sc * blockGamma M m := by
        dsimp only [n]; rw [hgam]; ring
      rw [hrew]
      have ht1 := abs_sub
        (((4 * PT.A_val n - PT.A_val (2 * n)) + sc * blockGamma M n) -
          ((4 * PT.A_val n - PT.A_val (2 * n)) - sc * (∑ h ∈ Finset.range s, B.alpha h)))
        (sc * blockGamma M m)
      have ht2 := abs_sub
        ((4 * PT.A_val n - PT.A_val (2 * n)) + sc * blockGamma M n)
        ((4 * PT.A_val n - PT.A_val (2 * n)) - sc * (∑ h ∈ Finset.range s, B.alpha h))
      linarith [hpt_bd n hn4, htrial]
  have hlim : B.alpha_lim = -blockGamma M B.L := by
    have hmul : sc * B.alpha_lim = sc * (-blockGamma M B.L) := by linarith
    exact mul_left_cancel₀ hsc_pos.ne' hmul
  refine ⟨hlim, D, hD_nn, fun s => ?_⟩
  simpa only [hlim, neg_mul, sub_neg_eq_add] using halpha_tail s

/-- Constructs a genuine `DriftExternalInputs M B PT` directly from
`SublinearDoubledCalibration B PT` + `PT`'s Green asymptotic. -/
public noncomputable def driftExternalInputs_of_sublinearCalibration
    (M : PCMGroupRep) (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M)
    (CG : ℝ) (hCG : 0 ≤ CG)
    (hgreen : ∀ (n : ℕ) [NeZero n] (hn : 4 ≤ n),
      |(PT.T_green n hn).G 0 - Real.log (n : ℝ) / (2 * Real.pi)| ≤ CG)
    (hcal : SublinearDoubledCalibration B PT) :
    DriftExternalInputs M B PT :=
  let hdrift_ex := (sublinearDoubledCalibration_implies_drift M B PT CG hCG hgreen hcal).2
  let D : ℝ := Classical.choose hdrift_ex
  have hD_spec : 0 ≤ D ∧ ∀ s : ℕ,
      |(∑ h ∈ Finset.range s, B.alpha h) + blockGamma M B.L * (s : ℝ)| ≤ D :=
    Classical.choose_spec hdrift_ex
  let Crho : ℝ := cRhoConst M PT.quarticTraceExpect
  let v_layer : ℕ → ℝ := fun s =>
    (Crho / 4) * (B.L : ℝ) ^ (2 * s) + ((M.dim : ℝ) / 2) * (∑ h ∈ Finset.range s, B.alpha h)
  let Clast : ℕ → ℝ := fun m' =>
    |Crho| + ((M.dim : ℝ) * M.cG / 8) * (CG + |Real.log (m' : ℝ)| / (2 * Real.pi)) +
      ((M.dim : ℝ) / 2) * D
  { m := 4
    hm := le_rfl
    hm_adm := ⟨2, le_rfl, rfl⟩
    CG := CG
    hCG := hCG
    green_asymp := hgreen
    c_wind := 1
    hc_wind := zero_lt_one
    Cw := 1
    hCw := le_rfl
    v_layer := v_layer
    Clast := Clast
    hClast := fun m' => by
      have hcG := M.cG_pos; have hpi := Real.pi_pos; have hD0 := hD_spec.1
      dsimp only [Clast]; positivity
    layer_matching := fun m' hm' s => by
      have hm'_ge4 : 4 ≤ m' := by rcases hm' with rfl | rfl <;> omega
      have hL1 : 1 ≤ B.L := le_trans (by decide) B.hL
      have hn4 : 4 ≤ m' * B.L ^ s :=
        hm'_ge4.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow s _ hL1))
      let n := m' * B.L ^ s
      have : NeZero n := ⟨by omega⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (show 0 < m' by omega)
      have hL_pos : (0 : ℝ) < (B.L : ℝ) := by exact_mod_cast hL1
      let Bs : ℝ := ∑ h ∈ Finset.range s, B.alpha h
      have hAn := PCMMassGap.Proofs.lemma_4_1_pinned_torus_proof M PT n hn4
      have hnrn : (n : ℝ) ^ 2 * torusRN n ^ 2 =
          (B.L : ℝ) ^ (2 * s) * (m' : ℝ) ^ 2 / 4 + (-(1 / 2 : ℝ) + 1 / (4 * (n : ℝ) ^ 2)) := by
        unfold torusRN
        have hncast : (n : ℝ) = (m' : ℝ) * (B.L : ℝ) ^ s := by push_cast [n]; rfl
        have hL2s : (B.L : ℝ) ^ (2 * s) = ((B.L : ℝ) ^ s) ^ 2 := by rw [pow_mul']
        rw [hL2s]
        field_simp [hn_pos.ne']
        rw [hncast]; ring
      have hlogn : Real.log (n : ℝ) = Real.log (m' : ℝ) + (s : ℝ) * Real.log (B.L : ℝ) := by
        have hncast : (n : ℝ) = (m' : ℝ) * (B.L : ℝ) ^ s := by push_cast [n]; rfl
        rw [hncast, Real.log_mul hm'_pos.ne' (pow_ne_zero s hL_pos.ne'), Real.log_pow]
      have hdiff :
          PT.A_val n - (v_layer s * (m' : ℝ) ^ 2 - ((M.dim : ℝ) * ((m' : ℝ) ^ 2 - 1) / 2) * Bs) =
          Crho * (-(1 / 2 : ℝ) + 1 / (4 * (n : ℝ) ^ 2)) -
          ((M.dim : ℝ) * M.cG / 8) * ((PT.T_green n hn4).G 0 - Real.log (n : ℝ) / (2 * Real.pi)) -
          ((M.dim : ℝ) * M.cG / 8) * (Real.log (m' : ℝ) / (2 * Real.pi)) -
          ((M.dim : ℝ) / 2) * (Bs + blockGamma M B.L * (s : ℝ)) := by
        rw [hAn]
        dsimp only [Crho, v_layer, Bs, blockGamma]
        have h1 : cRhoConst M PT.quarticTraceExpect * (n : ℝ) ^ 2 * torusRN n ^ 2 =
            cRhoConst M PT.quarticTraceExpect * ((n : ℝ) ^ 2 * torusRN n ^ 2) := by ring
        rw [h1, hnrn, hlogn]
        field_simp [Real.pi_pos.ne']
        ring
      have hfrac_abs : |-(1 / 2 : ℝ) + 1 / (4 * (n : ℝ) ^ 2)| ≤ 1 := by
        have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        have h1 : 0 ≤ 1 / (4 * (n : ℝ) ^ 2) := by positivity
        have h2 : 1 / (4 * (n : ℝ) ^ 2) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        rw [abs_le]; constructor <;> linarith
      have hcl_le : |PT.A_val n - (v_layer s * (m' : ℝ) ^ 2 -
          ((M.dim : ℝ) * ((m' : ℝ) ^ 2 - 1) / 2) * Bs)| ≤ Clast m' := by
        rw [hdiff]
        have h1 := abs_sub
          (Crho * (-(1 / 2 : ℝ) + 1 / (4 * (n : ℝ) ^ 2)) -
            ((M.dim : ℝ) * M.cG / 8) * ((PT.T_green n hn4).G 0 - Real.log (n : ℝ) / (2 * Real.pi)) -
            ((M.dim : ℝ) * M.cG / 8) * (Real.log (m' : ℝ) / (2 * Real.pi)))
          (((M.dim : ℝ) / 2) * (Bs + blockGamma M B.L * (s : ℝ)))
        have h2 := abs_sub
          (Crho * (-(1 / 2 : ℝ) + 1 / (4 * (n : ℝ) ^ 2)) -
            ((M.dim : ℝ) * M.cG / 8) * ((PT.T_green n hn4).G 0 - Real.log (n : ℝ) / (2 * Real.pi)))
          (((M.dim : ℝ) * M.cG / 8) * (Real.log (m' : ℝ) / (2 * Real.pi)))
        have h3 := abs_sub
          (Crho * (-(1 / 2 : ℝ) + 1 / (4 * (n : ℝ) ^ 2)))
          (((M.dim : ℝ) * M.cG / 8) * ((PT.T_green n hn4).G 0 - Real.log (n : ℝ) / (2 * Real.pi)))
        have hp1 : |Crho * (-(1 / 2 : ℝ) + 1 / (4 * (n : ℝ) ^ 2))| ≤ |Crho| := by
          rw [abs_mul]; nlinarith [abs_nonneg Crho]
        have hcG_nn : 0 ≤ (M.dim : ℝ) * M.cG / 8 := by have := M.cG_pos; positivity
        have hp2 : |((M.dim : ℝ) * M.cG / 8) *
            ((PT.T_green n hn4).G 0 - Real.log (n : ℝ) / (2 * Real.pi))| ≤
            ((M.dim : ℝ) * M.cG / 8) * CG := by
          rw [abs_mul, abs_of_nonneg hcG_nn]
          exact mul_le_mul_of_nonneg_left (hgreen n hn4) hcG_nn
        have hp3 : |((M.dim : ℝ) * M.cG / 8) * (Real.log (m' : ℝ) / (2 * Real.pi))| ≤
            ((M.dim : ℝ) * M.cG / 8) * (|Real.log (m' : ℝ)| / (2 * Real.pi)) := by
          rw [abs_mul, abs_of_nonneg hcG_nn, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        have hp4 : |((M.dim : ℝ) / 2) * (Bs + blockGamma M B.L * (s : ℝ))| ≤
            ((M.dim : ℝ) / 2) * D := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (M.dim : ℝ) / 2)]
          exact mul_le_mul_of_nonneg_left (hD_spec.2 s) (by positivity)
        dsimp only [Clast]; linarith
      have htsum_nn : 0 ≤ ∑' j : ℕ,
          ((1 + (j : ℝ)) ^ 2 * ((m' : ℝ) * (B.L : ℝ) ^ j) ^ 2 * (1 : ℝ) ^ (j + 1) *
            Real.exp (-(1 : ℝ) * (m' : ℝ) * (B.L : ℝ) ^ j)) :=
        tsum_nonneg fun j => by positivity
      linarith }

/-! ### 4. Per-`ε` Unnormalized Doubled-Layer Witness → `SublinearDoubledCalibration` & `DriftExternalInputs` -/

/-- Per-`ε` unnormalized doubled-layer expansion witness (`v1.tex:1436–1534`):
for each tolerance `ε > 0`, allows choosing a fixed terminal period `m ≥ 4` (e.g. large enough
to suppress the winding tail below `ε`) and an `s`-layer unnormalized `log (torusZ M (m' L^s) β)`
doubled combination `4 log Z(m L^s, β) - log Z(2 m L^s, β)` whose `O(1)` Gaussian constant is
independent of `β`, whose effective terminal coupling is `b_s(β) = β + B_s + o(1)`, and whose
`β⁻¹` remainder is at most `C + ε s` for arbitrarily large depths `s ≥ k`! -/
structure PerEpsDoubledLayerExpansion (M : PCMGroupRep) (B : BlockClosureExternalInputs M) where
  per_eps :
    ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℝ), 0 ≤ C ∧
        ∀ k : ℕ, ∃ (s : ℕ) (_ : k ≤ s) (m : ℕ) (_ : 4 ≤ m)
          (c_doub : ℝ) (b_m b_2m r_doub : ℝ → ℝ),
          |(3 * (M.dim : ℝ) / 2) * blockGamma M m| ≤ C ∧
          (∀ δ > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
            |b_m β - (β + ∑ h ∈ Finset.range s, B.alpha h)| < δ) ∧
          (∀ δ > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
            |b_2m β - (β + ∑ h ∈ Finset.range s, B.alpha h)| < δ) ∧
          (∀ δ > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
            |β * r_doub β| ≤ C + ε * (s : ℝ) + δ) ∧
          ∃ β₀ > 0, ∀ β ≥ β₀,
            haveI : NeZero (m * B.L ^ s) := ⟨by
              have hLpos : 0 < B.L ^ s := pow_pos (lt_of_lt_of_le (by decide) B.hL) s
              exact mul_ne_zero (by omega) hLpos.ne'⟩
            haveI : NeZero (2 * (m * B.L ^ s)) := ⟨by
              have hLpos : 0 < B.L ^ s := pow_pos (lt_of_lt_of_le (by decide) B.hL) s
              exact mul_ne_zero (by norm_num) (mul_ne_zero (by omega) hLpos.ne')⟩
            4 * Real.log (torusZ M (m * B.L ^ s) β) -
              Real.log (torusZ M (2 * (m * B.L ^ s)) β) =
            c_doub -
              ((M.dim : ℝ) * (4 * ((m * B.L ^ s : ℕ) : ℝ) ^ 2 - (2 * (m * B.L ^ s : ℕ) : ℝ) ^ 2 -
                4 * (m : ℝ) ^ 2 + (2 * (m : ℝ)) ^ 2) / 2) * Real.log β -
              (4 * ((M.dim : ℝ) * ((m : ℝ) ^ 2 - 1) / 2)) * Real.log (b_m β) +
              (((M.dim : ℝ) * ((2 * (m : ℝ)) ^ 2 - 1) / 2)) * Real.log (b_2m β) +
              r_doub β

/-- Genuine derivation of `SublinearDoubledCalibration B PT` from `PerEpsDoubledLayerExpansion M B`
via `TorusZMatchingBridge.torusZ_eq_pinnedTorusZ`, `unnormalized_log_shift_asymp_perturbed`, and
`inv_beta_coeff_bound_of_asymp` (ZERO circularity!). -/
public theorem sublinearCalibration_of_per_eps_unnormalized_layers
    (M : PCMGroupRep) (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M)
    (W : PerEpsDoubledLayerExpansion M B) :
    SublinearDoubledCalibration B PT := by
  intro ε hε
  obtain ⟨C, hC_nn, hW⟩ := W.per_eps ε hε
  refine ⟨2 * C, fun k => ?_⟩
  rcases hW k with ⟨s, hs, m, hm, c_doub, b_m, b_2m, r_doub, hgam, hbm, hb2m, hr_doub, β_dec, hβ_dec, hdec⟩
  refine ⟨s, hs, m, hm, ?_⟩
  let n : ℕ := m * B.L ^ s
  have hL1 : 1 ≤ B.L := le_trans (by decide) B.hL
  have hn4 : 4 ≤ n := hm.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow s _ hL1))
  have h2n4 : 4 ≤ 2 * n := by omega
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  let Bs : ℝ := ∑ h ∈ Finset.range s, B.alpha h
  let f : ℝ → ℝ := fun β => 4 * Real.log (torusZ M n β) - Real.log (torusZ M (2 * n) β)
  let c₁ : ℝ := 4 * PT.c_gauss n - PT.c_gauss (2 * n)
  let K : ℝ := 4 * ((M.dim : ℝ) * ((n : ℝ) ^ 2 - 1) / 2) -
    ((M.dim : ℝ) * (((2 * n : ℕ) : ℝ) ^ 2 - 1) / 2)
  let A₁ : ℝ := 4 * PT.A_val n - PT.A_val (2 * n)
  let A₂ : ℝ := (3 * (M.dim : ℝ) / 2) * Bs
  let E : ℝ := C + ε * (s : ℝ)
  have hE_nn : 0 ≤ E := add_nonneg hC_nn (mul_nonneg hε.le (Nat.cast_nonneg s))
  -- Asymptotic expansion `h1` from `PT.A_is_inv_beta_coeff` + `torusZ_eq_pinnedTorusZ`
  have h1 : ∀ δ > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
      |β * (f β - (c₁ - K * Real.log β)) - A₁| < δ := by
    intro δ hδ
    obtain ⟨β₁, hβ₁, hb1⟩ := PT.A_is_inv_beta_coeff n hn4 (δ / 8) (by positivity)
    obtain ⟨β₂, hβ₂, hb2⟩ := PT.A_is_inv_beta_coeff (2 * n) h2n4 (δ / 2) (by positivity)
    refine ⟨max β₁ β₂, lt_of_lt_of_le hβ₁ (le_max_left _ _), fun β hβ => ?_⟩
    have h1' := hb1 β (le_trans (le_max_left _ _) hβ)
    have h2' := hb2 β (le_trans (le_max_right _ _) hβ)
    rw [← torusZ_eq_pinnedTorusZ M n β] at h1'
    rw [← torusZ_eq_pinnedTorusZ M (2 * n) β] at h2'
    have hrew : β * (f β - (c₁ - K * Real.log β)) - A₁ =
        4 * (β * (Real.log (torusZ M n β) -
            (PT.c_gauss n - (M.dim : ℝ) * ((n : ℝ) ^ 2 - 1) / 2 * Real.log β)) - PT.A_val n) -
        (β * (Real.log (torusZ M (2 * n) β) -
            (PT.c_gauss (2 * n) - (M.dim : ℝ) * (((2 * n : ℕ) : ℝ) ^ 2 - 1) / 2 * Real.log β)) -
          PT.A_val (2 * n)) := by
      dsimp only [f, c₁, K, A₁]; ring
    rw [hrew]
    have htri := abs_sub
      (4 * (β * (Real.log (torusZ M n β) -
            (PT.c_gauss n - (M.dim : ℝ) * ((n : ℝ) ^ 2 - 1) / 2 * Real.log β)) - PT.A_val n))
      (β * (Real.log (torusZ M (2 * n) β) -
            (PT.c_gauss (2 * n) - (M.dim : ℝ) * (((2 * n : ℕ) : ℝ) ^ 2 - 1) / 2 * Real.log β)) -
        PT.A_val (2 * n))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at htri
    linarith
  -- Asymptotic expansion `h2` from the per-`ε` unnormalized doubled-layer decomposition
  have h2 : ∀ δ > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
      |β * (f β - (c_doub - K * Real.log β)) - A₂| ≤ E + δ := by
    intro δ hδ
    let cm : ℝ := 4 * ((M.dim : ℝ) * ((m : ℝ) ^ 2 - 1) / 2)
    let c2m : ℝ := (M.dim : ℝ) * ((2 * (m : ℝ)) ^ 2 - 1) / 2
    have hcm_pos : 0 < cm := by
      have hd : (0 : ℝ) < (M.dim : ℝ) := by exact_mod_cast M.dim_pos
      have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hsq : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by nlinarith
      dsimp only [cm]; positivity
    have hc2m_pos : 0 < c2m := by
      have hd : (0 : ℝ) < (M.dim : ℝ) := by exact_mod_cast M.dim_pos
      have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hsq : (0 : ℝ) < (2 * (m : ℝ)) ^ 2 - 1 := by nlinarith
      dsimp only [c2m]; positivity
    obtain ⟨β₁, hβ₁, hl1⟩ :=
      unnormalized_log_shift_asymp_perturbed Bs b_m hbm (δ / (3 * cm)) (by positivity)
    obtain ⟨β₂, hβ₂, hl2⟩ :=
      unnormalized_log_shift_asymp_perturbed Bs b_2m hb2m (δ / (3 * c2m)) (by positivity)
    obtain ⟨β₃, hβ₃, hlr⟩ := hr_doub (δ / 3) (by positivity)
    let β₀ : ℝ := max (max β_dec β₁) (max β₂ β₃)
    refine ⟨β₀, lt_of_lt_of_le hβ_dec (le_trans (le_max_left _ _) (le_max_left _ _)), fun β hβ => ?_⟩
    have hd_eq := hdec β (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ)
    have h1' := hl1 β (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ)
    have h2' := hl2 β (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ)
    have hr' := hlr β (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ)
    have hrew : β * (f β - (c_doub - K * Real.log β)) - A₂ =
        -cm * (β * (Real.log (b_m β) - Real.log β) - Bs) +
        c2m * (β * (Real.log (b_2m β) - Real.log β) - Bs) +
        β * r_doub β := by
      change β * ((4 * Real.log (torusZ M n β) - Real.log (torusZ M (2 * n) β)) -
        (c_doub - K * Real.log β)) - A₂ = _
      rw [hd_eq]
      dsimp only [K, A₂, cm, c2m, n]
      push_cast
      ring
    rw [hrew]
    have ht1 := abs_add_le
      (-cm * (β * (Real.log (b_m β) - Real.log β) - Bs) +
        c2m * (β * (Real.log (b_2m β) - Real.log β) - Bs))
      (β * r_doub β)
    have ht2 := abs_add_le
      (-cm * (β * (Real.log (b_m β) - Real.log β) - Bs))
      (c2m * (β * (Real.log (b_2m β) - Real.log β) - Bs))
    have hb_m_le : |-cm * (β * (Real.log (b_m β) - Real.log β) - Bs)| ≤ δ / 3 := by
      rw [abs_mul, abs_neg, abs_of_pos hcm_pos]
      have hmul := mul_le_mul_of_nonneg_left h1'.le hcm_pos.le
      calc cm * |β * (Real.log (b_m β) - Real.log β) - Bs|
          ≤ cm * (δ / (3 * cm)) := hmul
        _ = δ / 3 := by field_simp [hcm_pos.ne']
    have hb_2m_le : |c2m * (β * (Real.log (b_2m β) - Real.log β) - Bs)| ≤ δ / 3 := by
      rw [abs_mul, abs_of_pos hc2m_pos]
      have hmul := mul_le_mul_of_nonneg_left h2'.le hc2m_pos.le
      calc c2m * |β * (Real.log (b_2m β) - Real.log β) - Bs|
          ≤ c2m * (δ / (3 * c2m)) := hmul
        _ = δ / 3 := by field_simp [hc2m_pos.ne']
    dsimp only [E]; linarith
  have hbound := (inv_beta_coeff_bound_of_asymp f c₁ c_doub K A₁ A₂ E hE_nn h1 h2).2
  dsimp only [A₁, A₂, E, n, Bs] at hbound
  linarith

/-- End-to-end Section 4 witness construction: given ANY `B : BlockClosureExternalInputs M`
equipped with `PerEpsDoubledLayerExpansion M B`, constructs BOTH `PT : PinnedTorusSystem M`
(from `GeneralLaplaceWickGreenFacts` via `PinnedTorusApplication`) AND a matching
`DriftExternalInputs M B PT` (zero circularity, pure standard axioms)! -/
public theorem exists_pinnedTorus_and_drift_of_per_eps_layers
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (G_lap : GeneralLaplaceWickGreenFacts)
    (B : BlockClosureExternalInputs M)
    (W : PerEpsDoubledLayerExpansion M B) :
    ∃ PT : PinnedTorusSystem M, Nonempty (DriftExternalInputs M B PT) := by
  obtain ⟨PT, CG, hCG, hgreen⟩ := exists_pinnedTorusSystem_with_green_asymp M hM G_lap
  have hcal : SublinearDoubledCalibration B PT :=
    sublinearCalibration_of_per_eps_unnormalized_layers M B PT W
  exact ⟨PT, ⟨driftExternalInputs_of_sublinearCalibration M B PT CG hCG hgreen hcal⟩⟩

end PCMMassGap
