-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.ProtectedGaussianIBP30B
public import PCMMassGap.Proofs.ExteriorHaarChartAndFoldedGram30B
public import PCMMassGap.Proofs.ExteriorGaussianRefFieldAndSplit30B
public import PCMMassGap.Proofs.ExteriorAppDIntegralBound30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Right-Translated Exterior Haar Chart, `b`-Independent `Z = √b y` Appendix D Bound & Lifted Same-Family `X = (√c₀ d, ℓ d)` Derivation

Pure-Lean formalization (standard axioms `propext`, `Classical.choice`, `Quot.sound`) closing three
concrete finite-torus physical-wiring bridges for `v1.tex §3` (`[SharpO4 §5.2–5.5, App D]`):

1. **Right-Translated Multi-Site Exterior Haar Chart (`exterior_right_product_haar_chart`):**
   - Lifts `ProtectedGaussianIBP30B.frozen_angle_right_haar_chart` (`y ↦ expMap y * q0`,
     `ψ_r(q) = ψ(q * q0⁻¹)`, matching `v1.tex:982, 1091`) across ALL exterior sites `x : E_ext`,
     retaining the full single-site data:
     - `M.ρ (expMap y) = NormedSpace.exp (∑ a, (y a : ℂ) • T a)` (explicit frame relation in `T`),
     - strict Jacobian positivity `0 < (dexpBasisMat T (X y) 1).det` on `Metric.ball 0 r₀`,
     - exact value at origin `J(0) = c₀ > 0` (`dexpBasisMat_zero_det`),
     - forward ball-membership **`ψ_prod U ∈ B_prod ∧ exp_prod (ψ_prod U) = U`** for all `U ∈ W_prod`,
     - exact Bochner integral identity with `c₀ ^ (Fintype.card E_ext)` extracted once:
       `∫ U in W_prod, F U ∂(M.productHaar E_ext) = c₀ ^ (Fintype.card E_ext) * ∫ y in B_prod, (∏ x, detJ (y x)) * F (fun x => expMap (y x) * q0 x) ∂μ_leb`!
2. **`b`-Independent `Z = √b y` Appendix D Bound with Automatic Integrability
   (`exterior_scaled_Z_appD_bound`):**
   - Under `centeredGaussProb (holeExteriorTensorPrec fam h m M.dim H_hole b)`, proves that the
     rescaled field `Z(y) = √b • y` has exact centered Gaussian law `gaussianReal 0 σsq` with
     `b`-INDEPENDENT covariance ceiling `c_* = (holePrecLowerConst L)⁻¹` (zero extra `b` cost in
     `(D.1)` and `(D.2)`!), proves `Measure.map (√b • ·) (centeredGaussProb Q_b) = centeredGaussProb Q_1`,
     discharges product integrability AUTOMATICALLY via
     `ProtectedGaussianIBP30B.centeredGaussProb_appD_product_integrable`, and applies
     `SharpO4ClusterBlockInputs.sharpO4_appD_gaussian_product` directly on `Z = √b y`!
3. **Lifted Same-Family Split `X = (√c₀ d, ℓ d)` Derivation (`lifted_split_X_derives_shift_and_direct`):**
   - From the single infinite-lattice split
     `X(0, u, v) = √c₀ (1{v = u + (1,0)} - 1{v = u})`,
     `X(1, u, v) = √c₀ (1{v = u + (0,1)} - 1{v = u})`,
     `X(j + 2, u, v) = ∑_{k : Fin 2} (ℓ j k (v - u - e_k) - ℓ j k (v - u))` (summable `ℓ`),
     PROVES internally (for ALL `m ≥ 1`, including `m = 1` where residues coincide!):
     - exact `ℤ²`-translation invariance `hX_shift`,
     - exact folded direct-slot norms `‖(torusXKer V)_{0, x}‖_HS² = c₀ r_{x, e₁}²` and
       `‖(torusXKer V)_{1, x}‖_HS² = c₀ r_{x, e₂}²` (discharging `hdirect`!),
     - exact lifted auxiliary bond-difference convolution
       `∑ y, (torusXKer (j + 2, x) y : ℂ) • (M.ρ (V y) - 1) = ∑ k : Fin 2, ∑' a, (ℓ j k a : ℂ) • (M.ρ (V (x + π a + e_k)) - M.ρ (V (x + π a)))`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory Classical

/-! ### 1. Right-Translated Multi-Site Exterior Haar Chart (`v1.tex:982, 1091`) -/

private lemma lintegral_pi_prod_fin_rc {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] :
    ∀ {k : ℕ} (f : Fin k → α → ℝ≥0∞), (∀ j, Measurable (f j)) →
      ∫⁻ x : Fin k → α, (∏ j : Fin k, f j (x j)) ∂(Measure.pi fun _ : Fin k => μ) =
        ∏ j : Fin k, ∫⁻ y : α, f j y ∂μ
  | 0, _, _ => by
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 => μ) :=
      ⟨by
        have hu : (Set.univ : Set (Fin 0 → α)) = Set.univ.pi (fun _ => Set.univ) := by
          ext; simp
        rw [hu, Measure.pi_pi]; simp⟩
    simp
  | k + 1, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => α) 0
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (k + 1) => μ)
        (μ.prod (Measure.pi fun _ : Fin k => μ)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0
    rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    have hrew : (fun p : α × (Fin k → α) =>
        ∏ j : Fin (k + 1), f j (e.symm p j)) =
        fun p => f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j) := by
      funext p; rw [Fin.prod_univ_succ]; simp [e]
    rw [hrew]
    have hmeas2 : Measurable (fun z : Fin k → α => ∏ j : Fin k, f j.succ (z j)) :=
      Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    rw [lintegral_prod_mul (hf 0).aemeasurable hmeas2.aemeasurable,
      lintegral_pi_prod_fin_rc μ (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

private lemma pi_withDensity_eq_rc {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (g : α → ℝ≥0∞) (hg : Measurable g)
    [SigmaFinite (μ.withDensity g)] :
    Measure.pi (fun _ : ι => μ.withDensity g) =
      (Measure.pi fun _ : ι => μ).withDensity (fun x : ι → α => ∏ i : ι, g (x i)) := by
  refine Measure.pi_eq (μ := fun _ : ι => μ.withDensity g) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x : ι → α => ∏ i : ι, g (x i)) =
      fun x : ι → α => ∏ i : ι, (s i).indicator g (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => by rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      rcases hx with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [hind]
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι => α) eι)
      (Measure.pi fun _ : Fin (Fintype.card ι) => μ) (Measure.pi fun _ : ι => μ) :=
    measurePreserving_piCongrLeft (fun _ : ι => μ) eι
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piCongrLeft (fun _ : ι => α) eι).measurableEmbedding]
  have hcomp : (fun z : Fin (Fintype.card ι) → α =>
      ∏ i : ι, (s i).indicator g ((MeasurableEquiv.piCongrLeft (fun _ : ι => α) eι z) i)) =
      fun z => ∏ j : Fin (Fintype.card ι), (s (eι j)).indicator g (z j) := by
    funext z; rw [← Equiv.prod_comp eι]
    refine Finset.prod_congr rfl fun j _ => by simp [MeasurableEquiv.piCongrLeft]
  rw [hcomp, lintegral_pi_prod_fin_rc μ _ (fun j => hg.indicator (hs (eι j))),
    Equiv.prod_comp eι (fun i => ∫⁻ y : α, (s i).indicator g y ∂μ)]
  refine Finset.prod_congr rfl fun i _ => by rw [lintegral_indicator (hs i), ← withDensity_apply g (hs i)]

private lemma pi_restrict_eq_rc {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)]
    (W : ι → Set α) :
    (Measure.pi μ).restrict (Set.univ.pi W) = Measure.pi (fun i => (μ i).restrict (W i)) := by
  symm
  refine Measure.pi_eq (μ := fun i => (μ i).restrict (W i)) fun s hs => ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => by rw [Measure.restrict_apply (hs i)]

private lemma pi_map_coord_eq_rc {ι α β : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)]
    (ψ : ι → α → β) (hψ : ∀ i, Measurable (ψ i))
    [∀ i, SigmaFinite (Measure.map (ψ i) (μ i))] :
    Measure.map (fun (u : ι → α) (i : ι) => ψ i (u i)) (Measure.pi μ) =
      Measure.pi (fun i => Measure.map (ψ i) (μ i)) := by
  symm
  refine Measure.pi_eq (μ := fun i => Measure.map (ψ i) (μ i)) fun s hs => ?_
  have hmeas_prod : Measurable (fun (u : ι → α) (i : ι) => ψ i (u i)) :=
    measurable_pi_iff.mpr fun i => (hψ i).comp (measurable_pi_apply i)
  rw [Measure.map_apply hmeas_prod (MeasurableSet.univ_pi hs)]
  have hpre : (fun (u : ι → α) (i : ι) => ψ i (u i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => ψ i ⁻¹' s i) := by
    ext u; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => by rw [Measure.map_apply (hψ i) (hs i)]

/-- Measurability of the Jacobian determinant `y ↦ (dexpBasisMat T (∑ a, (y a : ℂ) • T a) 1).det`. -/
private lemma measurable_dexpDet_rc (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Measurable (fun y : Fin M.dim → ℝ =>
      (dexpBasisMat T (∑ a : Fin M.dim, (y a : ℂ) • T a) 1).det) := by
  have hX_cont : Continuous (fun y : Fin M.dim → ℝ =>
      ∑ a : Fin M.dim, (y a : ℂ) • T a) :=
    continuous_finsetSum _ fun a _ =>
      (Complex.continuous_ofReal.comp (continuous_apply a)).smul continuous_const
  have had_cont : Continuous (fun y : Fin M.dim → ℝ =>
      adBasisMat T (∑ a : Fin M.dim, (y a : ℂ) • T a)) := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    unfold adBasisMat frobInner Matrix.trace Matrix.diag matAd
    exact Complex.continuous_re.comp
      (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).comp ((continuous_apply i).comp
          (continuous_const.mul ((hX_cont.mul continuous_const).sub (continuous_const.mul hX_cont)))))
  have hentry_meas : ∀ a b : Fin M.dim,
      Measurable (fun y : Fin M.dim → ℝ =>
        (dexpBasisMat T (∑ c : Fin M.dim, (y c : ℂ) • T c) 1) a b) := by
    intro a b
    have hpart_meas : ∀ N : ℕ, Measurable (fun y : Fin M.dim → ℝ =>
        ∑ k ∈ Finset.range N,
          ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) *
            ((adBasisMat T (∑ c : Fin M.dim, (y c : ℂ) • T c)) ^ k) a b) := by
      intro N
      refine Finset.measurable_sum _ fun k _ => measurable_const.mul ?_
      exact ((continuous_apply b).comp ((continuous_apply a).comp (had_cont.pow k))).measurable
    refine measurable_of_tendsto_metrizable hpart_meas (tendsto_pi_nhds.mpr fun y => ?_)
    let A := adBasisMat T (∑ c : Fin M.dim, (y c : ℂ) • T c)
    let _ := Matrix.linftyOpNormedRing (n := Fin M.dim) (α := ℝ)
    let _ := Matrix.linftyOpNormedAlgebra (n := Fin M.dim) (R := ℝ) (α := ℝ)
    have : CompleteSpace (Matrix (Fin M.dim) (Fin M.dim) ℝ) := FiniteDimensional.complete ℝ _
    have hnorm_summ : Summable (fun k : ℕ => ‖A‖ ^ k / (k.factorial : ℝ)) :=
      Real.summable_pow_div_factorial ‖A‖
    have hterm_summ : Summable (fun k : ℕ =>
        ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • A ^ k) := by
      refine Summable.of_norm_bounded hnorm_summ fun k => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < ((k + 1).factorial : ℝ))]
      have hpow_le : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
        cases k with
        | zero =>
          simp only [pow_zero]
          rw [Matrix.linfty_opNorm_def]
          have hsup : Finset.univ.sup (fun i : Fin M.dim =>
              ∑ j : Fin M.dim, ‖(1 : Matrix (Fin M.dim) (Fin M.dim) ℝ) i j‖₊) ≤ 1 := by
            refine Finset.sup_le fun i _ => ?_
            have : ∑ j : Fin M.dim, ‖(1 : Matrix (Fin M.dim) (Fin M.dim) ℝ) i j‖₊ = 1 := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [Ne.symm hji]
              · intro hi; exact (hi (Finset.mem_univ i)).elim
            exact this.le
          exact_mod_cast hsup
        | succ k' => exact norm_pow_le' A (Nat.succ_pos k')
      have hfac_le : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ k)
      have hdiv : 1 / ((k + 1).factorial : ℝ) ≤ 1 / (k.factorial : ℝ) :=
        one_div_le_one_div_of_le (by positivity) hfac_le
      calc (1 / ((k + 1).factorial : ℝ)) * ‖A ^ k‖
          ≤ (1 / (k.factorial : ℝ)) * ‖A‖ ^ k :=
            mul_le_mul hdiv hpow_le (norm_nonneg _) (by positivity)
        _ = ‖A‖ ^ k / (k.factorial : ℝ) := by ring
    have htend_mat : Filter.Tendsto (fun N : ℕ =>
        ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • A ^ k)
        Filter.atTop (nhds (dexpSeries M.dim A 1)) :=
      hterm_summ.hasSum.tendsto_sum_nat
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend_mat ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    have hd := hN₀ N hN
    rw [dist_eq_norm] at hd ⊢
    have hentry_le : ∀ B : Matrix (Fin M.dim) (Fin M.dim) ℝ, ‖B a b‖ ≤ ‖B‖ := fun B => by
      rw [Matrix.linfty_opNorm_def]
      have h1 : ‖B a b‖₊ ≤ ∑ j : Fin M.dim, ‖B a j‖₊ :=
        Finset.single_le_sum (f := fun j => ‖B a j‖₊) (fun _ _ => bot_le) (Finset.mem_univ b)
      have h2 : ∑ j : Fin M.dim, ‖B a j‖₊ ≤
          Finset.univ.sup (fun i => ∑ j : Fin M.dim, ‖B i j‖₊) :=
        Finset.le_sup (f := fun i => ∑ j : Fin M.dim, ‖B i j‖₊) (Finset.mem_univ a)
      exact_mod_cast h1.trans h2
    have hsub_eq : (∑ k ∈ Finset.range N,
        ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) * (A ^ k) a b) - (dexpSeries M.dim A 1) a b =
        ((∑ k ∈ Finset.range N,
          ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • A ^ k) - dexpSeries M.dim A 1) a b := by
      simp [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    change ‖(∑ k ∈ Finset.range N,
        ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) * (A ^ k) a b) - (dexpSeries M.dim A 1) a b‖ < ε
    rw [hsub_eq]
    exact (hentry_le _).trans_lt hd
  have hdet_eq : (fun y : Fin M.dim → ℝ =>
      (dexpBasisMat T (∑ a : Fin M.dim, (y a : ℂ) • T a) 1).det) =
      fun y => ∑ σ : Equiv.Perm (Fin M.dim),
        (Equiv.Perm.sign σ : ℤ) •
          ∏ i : Fin M.dim, (dexpBasisMat T (∑ c : Fin M.dim, (y c : ℂ) • T c) 1) (σ i) i := by
    funext y; simp [Matrix.det_apply, Units.smul_def]
  rw [hdet_eq]
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hentry_meas (σ i) i).const_smul (Equiv.Perm.sign σ : ℤ)

/-- **Right-Translated Multi-Site Exterior Haar Chart (`v1.tex:982, 1091`):**
lifts `ProtectedGaussianIBP30B.frozen_angle_right_haar_chart` across all exterior sites
`E_ext := {x // x ∈ holeExteriorSites m L H_hole}` with the single-site witnesses
`(r₀, W₀, ψ, expMap, c₀)` chosen **BEFORE** quantifying `(L, m, H_hole)` (so every hole pattern
and period shares ONE common radius `r₀` and Haar constant `c₀`!), exposing full frame relation,
forward ball membership `ψ_prod U ∈ B_prod`, strict Jacobian positivity `0 < detJ y` on `B_prod`,
`detJ 0 = 1`, and `c₀ ^ |E_ext|` scalar extraction! -/
public theorem exterior_right_product_haar_chart (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T)) :
    let detJ : (Fin M.dim → ℝ) → ℝ := fun y =>
      (dexpBasisMat T (∑ a : Fin M.dim, (y a : ℂ) • T a) 1).det
    ∃ (r₀ : ℝ) (_ : 0 < r₀) (W₀ : Set M.G) (_ : IsOpen W₀) (_ : (1 : M.G) ∈ W₀)
      (ψ : M.G → (Fin M.dim → ℝ)) (expMap : (Fin M.dim → ℝ) → M.G)
      (c₀ : ℝ) (_ : 0 < c₀),
      Measurable ψ ∧ ContinuousOn ψ W₀ ∧ Continuous expMap ∧
      (∀ y, M.ρ (expMap y) = NormedSpace.exp (∑ a : Fin M.dim, (y a : ℂ) • T a)) ∧
      detJ 0 = 1 ∧
      (∀ y ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀, 0 < detJ y) ∧
      (∀ y : Fin M.dim → ℝ, detJ (-y) = detJ y) ∧
      (∀ {L : ℕ} [NeZero L] (m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L))),
        let E_ext := {x // x ∈ holeExteriorSites m L H_hole}
        ∀ (q0 : E_ext → M.G),
          let W_prod : Set (E_ext → M.G) :=
            Set.univ.pi (fun x : E_ext => (fun g => g * q0 x) '' W₀)
          let B_prod : Set (E_ext → (Fin M.dim → ℝ)) :=
            Set.univ.pi (fun _ : E_ext => Metric.ball (0 : Fin M.dim → ℝ) r₀)
          let ψ_prod : (E_ext → M.G) → (E_ext → (Fin M.dim → ℝ)) :=
            fun U x => ψ (U x * (q0 x)⁻¹)
          let exp_prod : (E_ext → (Fin M.dim → ℝ)) → (E_ext → M.G) :=
            fun y x => expMap (y x) * q0 x
          let μ_leb : Measure (E_ext → (Fin M.dim → ℝ)) :=
            Measure.pi (fun _ : E_ext => (volume : Measure (Fin M.dim → ℝ)))
          MeasurableSet W_prod ∧ MeasurableSet B_prod ∧
          (∀ U ∈ W_prod, ψ_prod U ∈ B_prod ∧ exp_prod (ψ_prod U) = U) ∧
          (∀ y ∈ B_prod, exp_prod y ∈ W_prod ∧ ψ_prod (exp_prod y) = y) ∧
          (∀ F : (E_ext → M.G) → ℝ, Measurable F →
            ∫ U in W_prod, F U ∂(M.productHaar E_ext) =
              c₀ ^ (Fintype.card E_ext) *
                ∫ y in B_prod, (∏ x : E_ext, detJ (y x)) * F (exp_prod y) ∂μ_leb)) := by
  intro detJ
  obtain ⟨r₀, hr₀, W₀, hW₀_open, h1_W₀, ψ, expMap, c₀, hc₀,
    hψ_meas, hψ_cont, hexp_cont, hρ_exp, hdet_pos, hdet_even', hchart⟩ :=
    frozen_angle_right_haar_chart M T hskew horth hexp hspan hclosed
  have hdet0 : detJ 0 = 1 := by
    dsimp only [detJ]
    have h0 : (∑ a : Fin M.dim, ((0 : Fin M.dim → ℝ) a : ℂ) • T a) = 0 := by simp
    rw [h0]
    exact dexpBasisMat_zero_det T
  have hdet_even : ∀ y : Fin M.dim → ℝ, detJ (-y) = detJ y := fun y => by
    dsimp only [detJ]
    have hneg : (∑ a : Fin M.dim, ((-y) a : ℂ) • T a) =
        (∑ a : Fin M.dim, (-(y a : ℂ)) • T a) :=
      Finset.sum_congr rfl fun a _ => by simp
    rw [hneg, hdet_even' y]
  have hdet_meas : Measurable detJ := measurable_dexpDet_rc M T
  let J : (Fin M.dim → ℝ) → ℝ := fun y => c₀ * max 0 (detJ y)
  have hJ_nn : ∀ y, 0 ≤ J y := fun y => mul_nonneg hc₀.le (le_max_left _ _)
  have hJ_meas : Measurable J := measurable_const.mul (measurable_const.max hdet_meas)
  refine ⟨r₀, hr₀, W₀, hW₀_open, h1_W₀, ψ, expMap, c₀, hc₀,
    hψ_meas, hψ_cont, hexp_cont, hρ_exp, hdet0, hdet_pos, hdet_even, ?_⟩
  intro L _ m _ H_hole E_ext q0 W_prod B_prod ψ_prod exp_prod μ_leb
  have hW_meas_i : ∀ x : E_ext, MeasurableSet ((fun g => g * q0 x) '' W₀) :=
    fun x => (hchart (q0 x)).1.measurableSet
  have hW_meas : MeasurableSet W_prod := MeasurableSet.univ_pi hW_meas_i
  have hB_meas : MeasurableSet B_prod :=
    MeasurableSet.univ_pi fun _ => Metric.isOpen_ball.measurableSet
  have hlinv : ∀ U ∈ W_prod, ψ_prod U ∈ B_prod ∧ exp_prod (ψ_prod U) = U := fun U hU =>
    ⟨fun x _ => ((hchart (q0 x)).2.2.2.1 (U x) (hU x (Set.mem_univ x))).1,
     funext fun x => ((hchart (q0 x)).2.2.2.1 (U x) (hU x (Set.mem_univ x))).2⟩
  have hrinv : ∀ y ∈ B_prod, exp_prod y ∈ W_prod ∧ ψ_prod (exp_prod y) = y := fun y hy =>
    ⟨fun x _ => ((hchart (q0 x)).2.2.2.2.1 (y x) (hy x (Set.mem_univ x))).1,
     funext fun x => ((hchart (q0 x)).2.2.2.2.1 (y x) (hy x (Set.mem_univ x))).2⟩
  have hψ_i_meas : ∀ x : E_ext, Measurable (fun g : M.G => ψ (g * (q0 x)⁻¹)) := fun x =>
    hψ_meas.comp (continuous_id.mul continuous_const).measurable
  have hmap_eq : Measure.map ψ_prod ((M.productHaar E_ext).restrict W_prod) =
      (μ_leb.restrict B_prod).withDensity
        (fun y => ENNReal.ofReal (∏ x : E_ext, J (y x))) := by
    have hres_G : (M.productHaar E_ext).restrict W_prod =
        Measure.pi (fun x : E_ext => M.haarProb.restrict ((fun g => g * q0 x) '' W₀)) := by
      unfold PCMGroupRep.productHaar W_prod; exact pi_restrict_eq_rc (fun _ => M.haarProb) _
    have hsf_map : ∀ x : E_ext,
        SigmaFinite (Measure.map (fun g : M.G => ψ (g * (q0 x)⁻¹))
          (M.haarProb.restrict ((fun g => g * q0 x) '' W₀))) := fun x => by
      have : IsFiniteMeasure (Measure.map (fun g : M.G => ψ (g * (q0 x)⁻¹))
          (M.haarProb.restrict ((fun g => g * q0 x) '' W₀))) :=
        Measure.isFiniteMeasure_map _ _
      infer_instance
    rw [hres_G, pi_map_coord_eq_rc _ _ hψ_i_meas]
    have hcoord_eq : (fun x : E_ext =>
        Measure.map (fun g : M.G => ψ (g * (q0 x)⁻¹))
          (M.haarProb.restrict ((fun g => g * q0 x) '' W₀))) =
        (fun _ : E_ext =>
          ((volume : Measure (Fin M.dim → ℝ)).restrict (Metric.ball 0 r₀)).withDensity
            (fun y => ENNReal.ofReal (J y))) :=
      funext fun x => (hchart (q0 x)).2.2.2.2.2
    rw [hcoord_eq]
    have hsf_wd : SigmaFinite
        (((volume : Measure (Fin M.dim → ℝ)).restrict (Metric.ball 0 r₀)).withDensity
          (fun y => ENNReal.ofReal (J y))) := by
      have : IsFiniteMeasure
          (((volume : Measure (Fin M.dim → ℝ)).restrict (Metric.ball 0 r₀)).withDensity
            (fun y => ENNReal.ofReal (J y))) := by
        rw [← (hchart (1 : M.G)).2.2.2.2.2]
        exact Measure.isFiniteMeasure_map _ _
      infer_instance
    rw [pi_withDensity_eq_rc ((volume : Measure (Fin M.dim → ℝ)).restrict (Metric.ball 0 r₀))
      (fun y => ENNReal.ofReal (J y)) (ENNReal.measurable_ofReal.comp hJ_meas)]
    have hres_B : Measure.pi (fun _ : E_ext =>
        (volume : Measure (Fin M.dim → ℝ)).restrict (Metric.ball 0 r₀)) =
        μ_leb.restrict B_prod := by
      unfold μ_leb B_prod; exact (pi_restrict_eq_rc _ _).symm
    rw [hres_B]
    congr 1; funext y
    exact (ENNReal.ofReal_prod_of_nonneg fun x _ => hJ_nn (y x)).symm
  refine ⟨hW_meas, hB_meas, hlinv, hrinv, fun F hF => ?_⟩
  have hψ_prod_meas : Measurable ψ_prod :=
    measurable_pi_iff.mpr fun x => (hψ_i_meas x).comp (measurable_pi_apply x)
  have hexp_prod_meas : Measurable exp_prod :=
    (continuous_pi fun x => (hexp_cont.comp (continuous_apply x)).mul continuous_const).measurable
  have h1 : ∫ U in W_prod, F U ∂(M.productHaar E_ext) =
      ∫ U in W_prod, (F ∘ exp_prod) (ψ_prod U) ∂(M.productHaar E_ext) :=
    setIntegral_congr_fun hW_meas fun U hU => by
      dsimp only [Function.comp_apply]; rw [(hlinv U hU).2]
  rw [h1, ← integral_map hψ_prod_meas.aemeasurable (hF.comp hexp_prod_meas).aestronglyMeasurable,
    hmap_eq]
  have hJprod_meas : Measurable (fun y : E_ext → (Fin M.dim → ℝ) =>
      ENNReal.ofReal (∏ x : E_ext, J (y x))) :=
    ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod _ fun x _ => hJ_meas.comp (measurable_pi_apply x))
  rw [integral_withDensity_eq_integral_toReal_smul hJprod_meas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine setIntegral_congr_fun hB_meas fun y hy => ?_
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun x _ => hJ_nn (y x)), smul_eq_mul]
  have hprod_eq : (∏ x : E_ext, J (y x)) = c₀ ^ (Fintype.card E_ext) * ∏ x : E_ext, detJ (y x) := by
    have hfac : ∀ x : E_ext, J (y x) = c₀ * detJ (y x) := fun x => by
      dsimp only [J]
      rw [max_eq_right (hdet_pos (y x) (hy x (Set.mem_univ x))).le]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [hprod_eq]; ring

/-! ### 2. `b`-Independent `Z = √b y` Appendix D Bound with Automatic Integrability -/

/-- Exact Gaussian scaling equivalence: under `y ↦ √b • y`, `centeredGaussProb (Q_b)` pushes
forward identically to `centeredGaussProb (Q_1)` (`Q_b = b • Q_1`), so `Z = √b y` has
`b`-INDEPENDENT covariance ceiling `c_* = (holePrecLowerConst L)⁻¹`! -/
private lemma centeredGaussProb_scale_sqrt_map {D : ℕ}
    (Q1 : Matrix (Fin D) (Fin D) ℝ) (hQ1 : Q1.IsHermitian)
    {c1 b : ℝ} (hc1 : 0 < c1) (hb : 0 < b)
    (hlo1 : ∀ v : Fin D → ℝ, c1 * (∑ i : Fin D, v i ^ 2) ≤ dotProduct v (Q1 *ᵥ v)) :
    Measure.map (fun y : Fin D → ℝ => fun i => Real.sqrt b * y i)
      (centeredGaussProb (b • Q1)) = centeredGaussProb Q1 := by
  let Qb := b • Q1
  have hQb : Qb.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp only [Qb, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    have := congrFun (congrFun hQ1.eq i) j
    simpa [Matrix.conjTranspose_apply] using congrArg (b * ·) this
  have hlob : ∀ v : Fin D → ℝ, (b * c1) * (∑ i : Fin D, v i ^ 2) ≤ dotProduct v (Qb *ᵥ v) := by
    intro v
    have hdot : dotProduct v (Qb *ᵥ v) = b * dotProduct v (Q1 *ᵥ v) := by
      simp only [Qb, dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hdot, mul_assoc]; exact mul_le_mul_of_nonneg_left (hlo1 v) hb.le
  have hZ1_pos : 0 < gaussZ Q1 := (gaussZ_exact_formula Q1 hQ1 c1 hc1 hlo1).2.1
  have hZb_pos : 0 < gaussZ Qb := (gaussZ_exact_formula Qb hQb (b * c1) (mul_pos hb hc1) hlob).2.1
  let s : ℝ := Real.sqrt b
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hb
  have hs_sq : s ^ 2 = b := Real.sq_sqrt hb.le
  let f : (Fin D → ℝ) ≃ᵐ (Fin D → ℝ) :=
    { toFun := fun y i => s * y i
      invFun := fun z i => s⁻¹ * z i
      left_inv := fun y => funext fun i => by simp [hs_pos.ne']
      right_inv := fun z => funext fun i => by simp [hs_pos.ne']
      measurable_toFun := measurable_pi_iff.mpr fun i => measurable_const.mul (measurable_pi_apply i)
      measurable_invFun := measurable_pi_iff.mpr fun i => measurable_const.mul (measurable_pi_apply i) }
  have hgd_eq : ∀ z : Fin D → ℝ, gaussDensity Qb (f.symm z) = gaussDensity Q1 z := by
    intro z
    unfold gaussDensity
    congr 1; congr 1
    simp only [f, Qb, dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinv : s⁻¹ * (b * (Q1 i j * (s⁻¹ * z j))) = Q1 i j * z j := by
      have hb_eq : b = s * s := by rw [← sq, hs_sq]
      rw [hb_eq]; field_simp [hs_pos.ne']
    calc s⁻¹ * z i * (b * Q1 i j * (s⁻¹ * z j))
        = z i * (s⁻¹ * (b * (Q1 i j * (s⁻¹ * z j)))) := by ring
      _ = z i * (Q1 i j * z j) := by rw [hinv]
  -- Measure scaling `Measure.map f volume = (ENNReal.ofReal (s⁻¹ ^ D)) • volume`
  have hmap_vol : Measure.map f (volume : Measure (Fin D → ℝ)) =
      ENNReal.ofReal ((s⁻¹) ^ D) • (volume : Measure (Fin D → ℝ)) := by
    have hmul : ENNReal.ofReal (s ^ D) • Measure.map f (volume : Measure (Fin D → ℝ)) =
        (volume : Measure (Fin D → ℝ)) := by
      symm
      refine Measure.pi_eq (μ := fun _ : Fin D => (volume : Measure ℝ)) fun t ht => ?_
      rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply f.measurable (MeasurableSet.univ_pi ht)]
      have hpre : f ⁻¹' Set.univ.pi t = Set.univ.pi (fun i => (fun x : ℝ => s * x) ⁻¹' t i) := by
        ext y; simp [f]
      rw [hpre]
      change ENNReal.ofReal (s ^ D) * (Measure.pi fun _ : Fin D => (volume : Measure ℝ)) _ = _
      rw [Measure.pi_pi]
      have h1d : ∀ i : Fin D, (volume : Measure ℝ) ((fun x : ℝ => s * x) ⁻¹' t i) =
          ENNReal.ofReal s⁻¹ * volume (t i) := fun i => by
        rw [Real.volume_preimage_mul_left hs_pos.ne', abs_of_pos (inv_pos.mpr hs_pos)]
      simp_rw [h1d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← mul_assoc, ← ENNReal.ofReal_pow (inv_nonneg.mpr hs_pos.le),
        ← ENNReal.ofReal_mul (pow_nonneg hs_pos.le D)]
      have hone : s ^ D * (s⁻¹) ^ D = 1 := by rw [← mul_pow, mul_inv_cancel₀ hs_pos.ne', one_pow]
      rw [hone, ENNReal.ofReal_one, one_mul]
    calc Measure.map f (volume : Measure (Fin D → ℝ))
        = (1 : ℝ≥0∞) • Measure.map f (volume : Measure (Fin D → ℝ)) := (one_smul _ _).symm
      _ = (ENNReal.ofReal ((s⁻¹) ^ D) * ENNReal.ofReal (s ^ D)) •
            Measure.map f (volume : Measure (Fin D → ℝ)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hs_pos.le) D)]
          have hone : (s⁻¹) ^ D * s ^ D = 1 := by rw [← mul_pow, inv_mul_cancel₀ hs_pos.ne', one_pow]
          rw [hone, ENNReal.ofReal_one]
      _ = ENNReal.ofReal ((s⁻¹) ^ D) •
            (ENNReal.ofReal (s ^ D) • Measure.map f (volume : Measure (Fin D → ℝ))) :=
          mul_smul _ _ _
      _ = ENNReal.ofReal ((s⁻¹) ^ D) • (volume : Measure (Fin D → ℝ)) := by rw [hmul]
  have hZ_rel : gaussZ Qb = (s⁻¹) ^ D * gaussZ Q1 := by
    unfold gaussZ
    have h1 : (∫ y : Fin D → ℝ, gaussDensity Qb y) =
        ∫ z : Fin D → ℝ, gaussDensity Qb (f.symm z) ∂(Measure.map f volume) := by
      have hmeas_g : Measurable (fun z : Fin D → ℝ => gaussDensity Qb (f.symm z)) := by
        have hcont : Continuous (gaussDensity Qb) := by
          unfold gaussDensity dotProduct Matrix.mulVec
          exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
            (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
              continuous_const.mul (continuous_apply j))))
        exact hcont.measurable.comp f.symm.measurable
      rw [integral_map f.measurable.aemeasurable hmeas_g.aestronglyMeasurable]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp)
    rw [h1, hmap_vol, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall hgd_eq)
  -- Compare measures on every measurable set `S`
  ext S hS
  change (Measure.map f (centeredGaussProb Qb)) S = (centeredGaussProb Q1) S
  have hmeas_d1 : Measurable (fun z : Fin D → ℝ => ENNReal.ofReal (gaussDensity Q1 z / gaussZ Q1)) := by
    have hcont : Continuous (gaussDensity Q1) := by
      unfold gaussDensity dotProduct Matrix.mulVec
      exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_apply j))))
    exact ENNReal.measurable_ofReal.comp (hcont.measurable.div_const _)
  have hmeas_db : Measurable (fun y : Fin D → ℝ => ENNReal.ofReal (gaussDensity Qb y / gaussZ Qb)) := by
    have hcont : Continuous (gaussDensity Qb) := by
      unfold gaussDensity dotProduct Matrix.mulVec
      exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_apply j))))
    exact ENNReal.measurable_ofReal.comp (hcont.measurable.div_const _)
  unfold centeredGaussProb
  rw [Measure.map_apply f.measurable hS,
    withDensity_apply _ (f.measurable hS), withDensity_apply _ hS]
  rw [← lintegral_indicator (f.measurable hS), ← lintegral_indicator hS]
  have hpull : ∫⁻ y, (f ⁻¹' S).indicator (fun y => ENNReal.ofReal (gaussDensity Qb y / gaussZ Qb)) y =
      ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (gaussDensity Qb (f.symm z) / gaussZ Qb)) z
        ∂(Measure.map f volume) := by
    have hmeas_comp : Measurable (S.indicator
        (fun z => ENNReal.ofReal (gaussDensity Qb (f.symm z) / gaussZ Qb))) :=
      (hmeas_db.comp f.symm.measurable).indicator hS
    rw [lintegral_map hmeas_comp f.measurable]
    refine lintegral_congr fun y => ?_
    by_cases hy : f y ∈ S
    · have hy' : y ∈ f ⁻¹' S := hy
      rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy, f.symm_apply_apply]
    · have hy' : y ∉ f ⁻¹' S := hy
      rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]
  have hmeas_ind : Measurable (S.indicator
      fun z => ENNReal.ofReal (gaussDensity Qb (f.symm z) / gaussZ Qb)) :=
    (hmeas_db.comp f.symm.measurable).indicator hS
  rw [hpull, hmap_vol, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ hmeas_ind]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, hgd_eq z, hZ_rel,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsD_ne : (s⁻¹) ^ D ≠ 0 := pow_ne_zero D (inv_ne_zero hs_pos.ne')
    field_simp [hsD_ne, hZ1_pos.ne']
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]

/-- **`b`-Independent `Z = √b y` Appendix D Bound with Automatic Integrability (`[SharpO4 §5.4, App D]`):**
under `centeredGaussProb (holeExteriorTensorPrec fam h m d H_hole b)`, the rescaled field
`Z(y) := fun i => Real.sqrt b * y i` obeys `SharpO4ClusterBlockInputs.sharpO4_appD_gaussian_product`
with **`b`-INDEPENDENT covariance ceiling `c_* = (holePrecLowerConst L)⁻¹`** and **NO manual
product-integrability premise** (discharged automatically via `centeredGaussProb_appD_product_integrable`)! -/
public theorem exterior_scaled_Z_appD_bound {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (S4 : SharpO4ClusterBlockInputs)
    (h m d : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L))) {b : ℝ} (hb : 0 < b)
    {ιR : Type} [Fintype ιR]
    (I_supp : ιR → Finset (Fin (Fintype.card {x // x ∈ holeExteriorSites m L H_hole} * d)))
    (e_α : ιR → ℝ)
    (R_fac : ιR → (Fin (Fintype.card {x // x ∈ holeExteriorSites m L H_hole} * d) → ℝ) → ℝ)
    (ord_prod fail_prod score :
      (Fin (Fintype.card {x // x ∈ holeExteriorSites m L H_hole} * d) → ℝ) → ℝ)
    (E_fail : Set (Fin (Fintype.card {x // x ∈ holeExteriorSites m L H_hole} * d) → ℝ))
    (τ : ℝ) (n_fail : ℕ) (M_ord M_score : ℝ) :
    let D := Fintype.card {x // x ∈ holeExteriorSites m L H_hole} * d
    let Q := holeExteriorTensorPrec fam h m d H_hole b
    let c_star : ℝ := (holePrecLowerConst L)⁻¹
    let Z_of : (Fin D → ℝ) → (Fin D → ℝ) := fun y i => Real.sqrt b * y i
    (∀ α, 0 < e_α α ∧ e_α α ≤ 1) →
    (∀ i : Fin D, ∑ α ∈ Finset.univ.filter (fun α => i ∈ I_supp α), Real.sqrt (e_α α) ≤
      1 / (64 * c_star)) →
    (∀ α : ιR, (2 + 4 * c_star * ((I_supp α).card : ℝ)) * Real.sqrt (e_α α) ≤
      (1 / 4 : ℝ) * Real.log (1 / e_α α)) →
    MeasurableSet E_fail →
    (n_fail = 0 → E_fail = Set.univ) →
    0 ≤ τ →
    ((centeredGaussProb Q) E_fail).toReal ≤ Real.exp (-τ * (n_fail : ℝ)) →
    Measurable ord_prod →
    Measurable fail_prod →
    Measurable score →
    (∀ α, Measurable (R_fac α)) →
    (∀ y, (y ∈ E_fail → |fail_prod y| ≤ 1) ∧ (y ∉ E_fail → fail_prod y = 0)) →
    0 ≤ M_ord → 0 ≤ M_score →
    (∀ y, |ord_prod y| ≤ M_ord) →
    Integrable (fun y => (score y) ^ 4) (centeredGaussProb Q) →
    (∫ y, (score y) ^ 4 ∂(centeredGaussProb Q)) ^ (1 / 4 : ℝ) ≤ M_score →
    (∀ α y, |R_fac α y| ≤ Real.sqrt (e_α α) *
      Real.exp (2 * Real.sqrt (e_α α) * (1 + ∑ i ∈ I_supp α, (Z_of y i) ^ 2))) →
    Integrable (fun y => ord_prod y * fail_prod y * score y * ∏ α : ιR, R_fac α y)
      (centeredGaussProb Q) ∧
    |∫ y, (ord_prod y * fail_prod y * score y * ∏ α : ιR, R_fac α y) ∂(centeredGaussProb Q)| ≤
      M_ord * M_score * Real.exp (-(τ * (n_fail : ℝ)) / 2) *
        ∏ α : ιR, (e_α α) ^ (1 / 4 : ℝ) := by
  intro D Q c_star Z_of he_range hD1 hD2 hEfail_meas hEfail0 hτ hP_fail hord_meas hfail_meas
    hscore_meas hR_meas hfail_bd hMord hMscore hord_bd hscore_int hscore_L4 hR_env
  let Q1 := holeExteriorTensorPrec fam h m d H_hole 1
  have hQ_eq : Q = b • Q1 := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul]
    dsimp only [Q, Q1, holeExteriorTensorPrec]
    split_ifs <;> ring
  have hQ1p := holeExteriorTensorPrec_props hL fam hL_hist h m d H_hole one_pos
  have hQp := holeExteriorTensorPrec_props hL fam hL_hist h m d H_hole hb
  have : IsProbabilityMeasure (centeredGaussProb Q) := hQp.2.2.2.2.2
  have hc1_pos : 0 < holePrecLowerConst L := holePrecLowerConst_pos hL
  have hc_star_pos : 0 < c_star := inv_pos.mpr hc1_pos
  have hlo1 : ∀ v : Fin D → ℝ, holePrecLowerConst L * (∑ i, v i ^ 2) ≤ dotProduct v (Q1 *ᵥ v) := by
    intro v; simpa only [one_mul] using hQ1p.2.1 v
  -- Step 1: Scaling bijection `f : y ↦ √b • y` sending `centeredGaussProb Q` to `centeredGaussProb Q1`
  have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  let f : (Fin D → ℝ) ≃ᵐ (Fin D → ℝ) :=
    { toFun := Z_of
      invFun := fun z i => (Real.sqrt b)⁻¹ * z i
      left_inv := fun y => funext fun i => by simp [Z_of, hs_pos.ne']
      right_inv := fun z => funext fun i => by simp [Z_of, hs_pos.ne']
      measurable_toFun := measurable_pi_iff.mpr fun i => measurable_const.mul (measurable_pi_apply i)
      measurable_invFun := measurable_pi_iff.mpr fun i => measurable_const.mul (measurable_pi_apply i) }
  have hmap_Q1 : Measure.map f (centeredGaussProb Q) = centeredGaussProb Q1 := by
    rw [hQ_eq]
    exact centeredGaussProb_scale_sqrt_map Q1 hQ1p.1 hc1_pos hb hlo1
  -- Step 2: Automatic integrability via `centeredGaussProb_appD_product_integrable` on `Q1`!
  have hfail_all : ∀ z, |fail_prod (f.symm z)| ≤ 1 := fun z => by
    by_cases hz : f.symm z ∈ E_fail
    · exact (hfail_bd (f.symm z)).1 hz
    · rw [(hfail_bd (f.symm z)).2 hz, abs_zero]; exact zero_le_one
  have hsc4_Q1 : Integrable (fun z => (score (f.symm z)) ^ 4) (centeredGaussProb Q1) := by
    rw [← hmap_Q1]
    exact (integrable_map_measure ((hscore_meas.comp f.symm.measurable).pow_const 4).aestronglyMeasurable
      f.measurable.aemeasurable).mpr (by simpa [Function.comp_def] using hscore_int)
  have hint_Q1 : Integrable (fun z => ord_prod (f.symm z) * fail_prod (f.symm z) *
      score (f.symm z) * ∏ α : ιR, R_fac α (f.symm z)) (centeredGaussProb Q1) :=
    centeredGaussProb_appD_product_integrable Q1 hQ1p.1 (holePrecLowerConst L) hc1_pos hlo1
      I_supp e_α (fun α z => R_fac α (f.symm z))
      (fun z => ord_prod (f.symm z)) (fun z => fail_prod (f.symm z)) (fun z => score (f.symm z))
      M_ord hMord (fun α => (he_range α).1) hD1
      (hord_meas.comp f.symm.measurable) (hfail_meas.comp f.symm.measurable)
      (hscore_meas.comp f.symm.measurable) (fun α => (hR_meas α).comp f.symm.measurable)
      (fun z => hord_bd (f.symm z)) hfail_all hsc4_Q1
      (fun α z => by
        have h := hR_env α (f.symm z)
        have hZf : Z_of (f.symm z) = z := f.apply_symm_apply z
        rwa [hZf] at h)
  have hint_Q : Integrable (fun y => ord_prod y * fail_prod y * score y * ∏ α : ιR, R_fac α y)
      (centeredGaussProb Q) := by
    rw [← hmap_Q1] at hint_Q1
    have hmeas_prod : Measurable (fun z => ord_prod (f.symm z) * fail_prod (f.symm z) *
        score (f.symm z) * ∏ α : ιR, R_fac α (f.symm z)) :=
      (((hord_meas.comp f.symm.measurable).mul (hfail_meas.comp f.symm.measurable)).mul
        (hscore_meas.comp f.symm.measurable)).mul
        (Finset.measurable_prod _ fun α _ => (hR_meas α).comp f.symm.measurable)
    have hcomp := (integrable_map_measure hmeas_prod.aestronglyMeasurable
      f.measurable.aemeasurable).mp hint_Q1
    simpa [Function.comp_def] using hcomp
  -- Step 3: `b`-independent `HasLaw` for `Z_of` under `centeredGaussProb Q`
  have hlaw_Z : ∀ v : Fin D → ℝ, ∃ σsq : NNReal,
      (σsq : ℝ) ≤ c_star * ∑ i : Fin D, (v i) ^ 2 ∧
      HasLaw (fun y => ∑ i, v i * Z_of y i) (gaussianReal 0 σsq) (centeredGaussProb Q) := by
    intro v
    obtain ⟨σsq, hσ_le, hlaw⟩ :=
      holeExteriorTensorPrec_linear_hasLaw hL fam hL_hist h m d H_hole hb (fun i => Real.sqrt b * v i)
    refine ⟨σsq, ?_, ?_⟩
    · have hsum_sq : ∑ i : Fin D, (Real.sqrt b * v i) ^ 2 = b * ∑ i : Fin D, (v i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, Real.sq_sqrt hb.le]
      rw [hsum_sq] at hσ_le
      have heq : (b * holePrecLowerConst L)⁻¹ * (b * ∑ i : Fin D, (v i) ^ 2) =
          c_star * ∑ i : Fin D, (v i) ^ 2 := by
        dsimp only [c_star]; field_simp [hb.ne', hc1_pos.ne']
      linarith
    · convert hlaw using 1
      funext y; refine Finset.sum_congr rfl fun i _ => by dsimp only [Z_of]; ring
  exact ⟨hint_Q,
    S4.sharpO4_appD_gaussian_product D c_star hc_star_pos (Fin D → ℝ) (centeredGaussProb Q)
      Z_of hlaw_Z ιR I_supp e_α R_fac ord_prod fail_prod score E_fail τ n_fail M_ord M_score
      he_range hD1 hD2 hEfail_meas hEfail0 hτ hP_fail hord_meas hfail_meas hscore_meas hR_meas
      hfail_bd hMord hMscore hord_bd hscore_int hscore_L4 hR_env hint_Q⟩

/-! ### 3. Lifted Same-Family Split `X = (√c₀ d, ℓ d)` Derivation (`[SharpO4 §4, §5.8]`) -/

/-- Canonical torus projection `π : ℤ² → TorusSite m`. -/
def projTorusRC (m : ℕ) (v : LatticeSite) : TorusSite m :=
  ((v.1 : ZMod m), (v.2 : ZMod m))

private lemma projTorusRC_lift_add_scale (m : ℕ) [NeZero m] (y : TorusSite m) (k : LatticeSite) :
    projTorusRC m (latAdd (liftSite y) (latScale m k)) = y := by
  unfold projTorusRC latAdd latScale liftSite
  ext <;> simp

/-- **Lifted Same-Family Split `X = (√c₀ d, ℓ d)` Derivation (`[SharpO4 §4, §5.8]`):**
from a single infinite-lattice representation
- `X(0, u, v) = √c₀ (1{v = u + (1,0)} - 1{v = u})`,
- `X(1, u, v) = √c₀ (1{v = u + (0,1)} - 1{v = u})`,
- `X(j + 2, u, v) = ∑_{k : Fin 2} (ℓ j k (v - u - e_k) - ℓ j k (v - u))` (summable `ℓ`),
PROVES internally for EVERY `m ≥ 1` (including `m = 1` where residues coincide!):
1. Exact `ℤ²`-translation invariance `hX_shift` across ALL 4 slots;
2. Exact folded direct slots `‖∑_y torusXKer (0, x) y • (ρ(V y) - 1)‖_HS² = c₀ r_{x, e₁}²` and
   `‖∑_y torusXKer (1, x) y • (ρ(V y) - 1)‖_HS² = c₀ r_{x, e₂}²` (`hdirect`!);
3. Exact lifted auxiliary bond-difference convolution for `j : Fin 2`:
   `∑ y, (torusXKer (j + 2, x) y : ℂ) • (M.ρ (V y) - 1) = ∑ k : Fin 2, ∑' a : LatticeSite, (ℓ j k a : ℂ) • (M.ρ (V (x + projTorusRC m a + step_k)) - M.ρ (V (x + projTorusRC m a)))`! -/
public theorem lifted_split_X_derives_shift_and_direct (M : PCMGroupRep) {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h' m : ℕ) [NeZero m]
    {c0 : ℝ} (hc0 : 0 ≤ c0)
    (ell : Fin 2 → Fin 2 → LatticeSite → ℝ)
    (hell_summ : ∀ j k, Summable (fun a : LatticeSite => |ell j k a|))
    (hX_direct : ∀ (k : Fin 2) (u v : LatticeSite),
      fam.X_ker (h' + 1) (⟨k.1, by omega⟩, u) v =
        Real.sqrt c0 * ((if v = latAdd u (unitAxisStep k) then (1 : ℝ) else 0) -
                        (if v = u then (1 : ℝ) else 0)))
    (hX_aux : ∀ (j : Fin 2) (u v : LatticeSite),
      fam.X_ker (h' + 1) (⟨j.1 + 2, by omega⟩, u) v =
        ∑ k : Fin 2,
          (ell j k (v.1 - u.1 - (unitAxisStep k).1, v.2 - u.2 - (unitAxisStep k).2) -
           ell j k (v.1 - u.1, v.2 - u.2))) :
    (∀ (i : Fin 4) (u v a : LatticeSite),
      fam.X_ker (h' + 1) (i, latAdd u a) (latAdd v a) = fam.X_ker (h' + 1) (i, u) v) ∧
    (∀ (V : TorusConfig M m) (x : TorusSite m),
      frobNormSq (∑ y : TorusSite m, (torusXKer fam h' m (0, x) y : ℂ) • (M.ρ (V y) - 1)) =
        c0 * torusEdgeChord M V x (stepX m) ^ 2 ∧
      frobNormSq (∑ y : TorusSite m, (torusXKer fam h' m (1, x) y : ℂ) • (M.ρ (V y) - 1)) =
        c0 * torusEdgeChord M V x (stepY m) ^ 2) ∧
    (∀ (V : TorusConfig M m) (j : Fin 2) (x : TorusSite m),
      ∑ y : TorusSite m,
          (torusXKer fam h' m (⟨j.1 + 2, by omega⟩, x) y : ℂ) • (M.ρ (V y) - 1) =
        ∑ k : Fin 2, ∑' a : LatticeSite,
          (ell j k a : ℂ) •
            (M.ρ (V (x + projTorusRC m a + (if k = 0 then stepX m else stepY m))) -
             M.ρ (V (x + projTorusRC m a)))) := by
  -- Part 1: Exact `ℤ²`-translation invariance `hX_shift`
  have hshift : ∀ (i : Fin 4) (u v a : LatticeSite),
      fam.X_ker (h' + 1) (i, latAdd u a) (latAdd v a) = fam.X_ker (h' + 1) (i, u) v := by
    intro i u v a
    fin_cases i
    · change fam.X_ker (h' + 1) (⟨(0 : Fin 2).1, by omega⟩, latAdd u a) (latAdd v a) =
        fam.X_ker (h' + 1) (⟨(0 : Fin 2).1, by omega⟩, u) v
      rw [hX_direct 0 (latAdd u a) (latAdd v a), hX_direct 0 u v]
      have heq1 : (latAdd v a = latAdd (latAdd u a) (unitAxisStep 0)) ↔
          (v = latAdd u (unitAxisStep 0)) := by
        simp only [latAdd, Prod.ext_iff]; constructor <;> (rintro ⟨h₁, h₂⟩; exact ⟨by omega, by omega⟩)
      have heq2 : (latAdd v a = latAdd u a) ↔ (v = u) := by
        simp only [latAdd, Prod.ext_iff]; constructor <;> (rintro ⟨h₁, h₂⟩; exact ⟨by omega, by omega⟩)
      simp only [heq1, heq2]
    · change fam.X_ker (h' + 1) (⟨(1 : Fin 2).1, by omega⟩, latAdd u a) (latAdd v a) =
        fam.X_ker (h' + 1) (⟨(1 : Fin 2).1, by omega⟩, u) v
      rw [hX_direct 1 (latAdd u a) (latAdd v a), hX_direct 1 u v]
      have heq1 : (latAdd v a = latAdd (latAdd u a) (unitAxisStep 1)) ↔
          (v = latAdd u (unitAxisStep 1)) := by
        simp only [latAdd, Prod.ext_iff]; constructor <;> (rintro ⟨h₁, h₂⟩; exact ⟨by omega, by omega⟩)
      have heq2 : (latAdd v a = latAdd u a) ↔ (v = u) := by
        simp only [latAdd, Prod.ext_iff]; constructor <;> (rintro ⟨h₁, h₂⟩; exact ⟨by omega, by omega⟩)
      simp only [heq1, heq2]
    · change fam.X_ker (h' + 1) (⟨(0 : Fin 2).1 + 2, by omega⟩, latAdd u a) (latAdd v a) =
        fam.X_ker (h' + 1) (⟨(0 : Fin 2).1 + 2, by omega⟩, u) v
      rw [hX_aux 0 (latAdd u a) (latAdd v a), hX_aux 0 u v]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [latAdd]
      have s1 : v.1 + a.1 - (u.1 + a.1) - (unitAxisStep k).1 = v.1 - u.1 - (unitAxisStep k).1 := by ring
      have s2 : v.2 + a.2 - (u.2 + a.2) - (unitAxisStep k).2 = v.2 - u.2 - (unitAxisStep k).2 := by ring
      have s3 : v.1 + a.1 - (u.1 + a.1) = v.1 - u.1 := by ring
      have s4 : v.2 + a.2 - (u.2 + a.2) = v.2 - u.2 := by ring
      rw [s1, s2, s3, s4]
    · change fam.X_ker (h' + 1) (⟨(1 : Fin 2).1 + 2, by omega⟩, latAdd u a) (latAdd v a) =
        fam.X_ker (h' + 1) (⟨(1 : Fin 2).1 + 2, by omega⟩, u) v
      rw [hX_aux 1 (latAdd u a) (latAdd v a), hX_aux 1 u v]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [latAdd]
      have s1 : v.1 + a.1 - (u.1 + a.1) - (unitAxisStep k).1 = v.1 - u.1 - (unitAxisStep k).1 := by ring
      have s2 : v.2 + a.2 - (u.2 + a.2) - (unitAxisStep k).2 = v.2 - u.2 - (unitAxisStep k).2 := by ring
      have s3 : v.1 + a.1 - (u.1 + a.1) = v.1 - u.1 := by ring
      have s4 : v.2 + a.2 - (u.2 + a.2) = v.2 - u.2 := by ring
      rw [s1, s2, s3, s4]
  -- Entrywise folding helper on `ℂ` (zero `Matrix.linftyOpNormedRing` overhead!)
  have hfold_c : ∀ (i : Fin 4) (x : TorusSite m) (w : TorusSite m → ℂ),
      ∑ y : TorusSite m, (torusXKer fam h' m (i, x) y : ℂ) * w y =
        ∑' v : LatticeSite, (fam.X_ker (h' + 1) (i, liftSite x) v : ℂ) * w (projTorusRC m v) := by
    intro i x w
    have hm_op : 0 ≤ fam.m_op := fam.hm_op.le
    have hrow_abs : Summable (fun v : LatticeSite => |fam.X_ker (h' + 1) (i, liftSite x) v|) := by
      refine summable_of_sum_le (fun _ => abs_nonneg _) (c := fam.C_M) fun S => ?_
      have h1 := (fam.M_asym_bounds h').2.2.2.2.2.1 (i, liftSite x) S
      refine (Finset.sum_le_sum fun v _ => ?_).trans h1
      rw [fam.completion_4_8_V h']
      exact le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg hm_op (by positivity)))
    let C : ℝ := ∑ y : TorusSite m, ‖w y‖
    have hw_le : ∀ y : TorusSite m, ‖w y‖ ≤ C := fun y =>
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ y)
    have hC_summ : Summable (fun v : LatticeSite =>
        (fam.X_ker (h' + 1) (i, liftSite x) v : ℂ) * w (projTorusRC m v)) := by
      refine Summable.of_norm_bounded (hrow_abs.mul_right C) fun v => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hw_le _) (abs_nonneg _)
    have hcomp : Summable (fun p : TorusSite m × LatticeSite =>
        (fam.X_ker (h' + 1) (i, liftSite x) (torusLatticeEquiv m p) : ℂ) *
          w (projTorusRC m (torusLatticeEquiv m p))) :=
      (torusLatticeEquiv m).summable_iff.mpr hC_summ
    rw [← (torusLatticeEquiv m).tsum_eq]
    rw [Summable.tsum_prod' hcomp (fun y => hcomp.prod_factor y), tsum_fintype]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hproj : ∀ k : LatticeSite,
        projTorusRC m (torusLatticeEquiv m (y, k)) = y := fun k =>
      projTorusRC_lift_add_scale m y k
    simp_rw [hproj]
    have hX_y : Summable (fun k : LatticeSite =>
        fam.X_ker (h' + 1) (i, liftSite x) (latAdd (liftSite y) (latScale m k))) :=
      (((torusLatticeEquiv m).summable_iff.mpr hrow_abs).prod_factor y).of_abs
    have htsum_c : (torusXKer fam h' m (i, x) y : ℂ) =
        ∑' k : LatticeSite, (fam.X_ker (h' + 1) (i, liftSite x) (latAdd (liftSite y) (latScale m k)) : ℂ) := by
      unfold torusXKer; exact Complex.ofRealCLM.map_tsum hX_y
    rw [htsum_c, tsum_mul_right]; rfl
  -- Helper: `projTorusRC m (latAdd (liftSite x) (unitAxisStep k)) = x + step_k`
  have hproj_step : ∀ (x : TorusSite m) (k : Fin 2),
      projTorusRC m (latAdd (liftSite x) (unitAxisStep k)) =
        x + (if k = 0 then stepX m else stepY m) := by
    intro x k
    fin_cases k
    · ext <;> simp [projTorusRC, latAdd, liftSite, unitAxisStep, stepX]
    · ext <;> simp [projTorusRC, latAdd, liftSite, unitAxisStep, stepY]
  have hproj_self : ∀ x : TorusSite m, projTorusRC m (liftSite x) = x := fun x => by
    ext <;> simp [projTorusRC, liftSite]
  -- Part 2: Direct slots `0, 1`
  have hdir : ∀ (V : TorusConfig M m) (x : TorusSite m),
      frobNormSq (∑ y : TorusSite m, (torusXKer fam h' m (0, x) y : ℂ) • (M.ρ (V y) - 1)) =
        c0 * torusEdgeChord M V x (stepX m) ^ 2 ∧
      frobNormSq (∑ y : TorusSite m, (torusXKer fam h' m (1, x) y : ℂ) • (M.ρ (V y) - 1)) =
        c0 * torusEdgeChord M V x (stepY m) ^ 2 := by
    intro V x
    have hdir_k : ∀ k : Fin 2,
        ∑ y : TorusSite m,
            (torusXKer fam h' m (⟨k.1, by omega⟩, x) y : ℂ) • (M.ρ (V y) - 1) =
          (Real.sqrt c0 : ℂ) •
            (M.ρ (V (x + (if k = 0 then stepX m else stepY m))) - M.ρ (V x)) := by
      intro k
      ext r c
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hfold_c ⟨k.1, by omega⟩ x (fun y => (M.ρ (V y) - 1) r c)]
      simp_rw [hX_direct k (liftSite x)]
      have hsplit : (fun v : LatticeSite =>
          ((Real.sqrt c0 * ((if v = latAdd (liftSite x) (unitAxisStep k) then (1 : ℝ) else 0) -
            (if v = liftSite x then (1 : ℝ) else 0)) : ℝ) : ℂ) * (M.ρ (V (projTorusRC m v)) - 1) r c) =
          fun v =>
            (if v = latAdd (liftSite x) (unitAxisStep k) then
              (Real.sqrt c0 : ℂ) * (M.ρ (V (projTorusRC m v)) - 1) r c else 0) -
            (if v = liftSite x then
              (Real.sqrt c0 : ℂ) * (M.ρ (V (projTorusRC m v)) - 1) r c else 0) := by
        funext v; split_ifs <;> simp
      have hfin1 : Summable (fun v : LatticeSite =>
          if v = latAdd (liftSite x) (unitAxisStep k) then
            (Real.sqrt c0 : ℂ) * (M.ρ (V (projTorusRC m v)) - 1) r c else 0) :=
        summable_of_ne_finset_zero (s := {latAdd (liftSite x) (unitAxisStep k)}) fun v hv => by
          rw [ite_eq_right]; intro h; exact hv (Finset.mem_singleton.mpr h)
      have hfin2 : Summable (fun v : LatticeSite =>
          if v = liftSite x then
            (Real.sqrt c0 : ℂ) * (M.ρ (V (projTorusRC m v)) - 1) r c else 0) :=
        summable_of_ne_finset_zero (s := {liftSite x}) fun v hv => by
          rw [ite_eq_right]; intro h; exact hv (Finset.mem_singleton.mpr h)
      rw [hsplit, Summable.tsum_sub hfin1 hfin2, tsum_ite_eq, tsum_ite_eq,
        hproj_step x k, hproj_self x]
      simp [Matrix.sub_apply]; ring
    have hfrob_smul : ∀ (r : ℝ) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        frobNormSq ((r : ℂ) • A) = r ^ 2 * frobNormSq A := fun r A => by
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
        ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, sq]
    have hcd_sq : ∀ (st : TorusSite m),
        frobNormSq (M.ρ (V (x + st)) - M.ρ (V x)) = torusEdgeChord M V x st ^ 2 := fun st => by
      unfold torusEdgeChord PCMGroupRep.chordDist
      have hnn : 0 ≤ frobNormSq (M.ρ (V x) - M.ρ (V (x + st))) := by
        unfold frobNormSq frobInner Matrix.trace Matrix.diag
        rw [Complex.re_sum]
        refine Finset.sum_nonneg fun i _ => ?_
        rw [Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_nonneg fun j _ => ?_
        simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        nlinarith [sq_nonneg ((M.ρ (V x) - M.ρ (V (x + st))) j i).re,
          sq_nonneg ((M.ρ (V x) - M.ρ (V (x + st))) j i).im]
      rw [Real.sq_sqrt hnn]
      have hneg : M.ρ (V (x + st)) - M.ρ (V x) = -(M.ρ (V x) - M.ρ (V (x + st))) := by abel
      rw [hneg]
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_neg, neg_mul_neg]
    constructor
    · have h0 := hdir_k 0
      change frobNormSq (∑ y : TorusSite m,
        (torusXKer fam h' m (⟨(0 : Fin 2).1, by omega⟩, x) y : ℂ) • (M.ρ (V y) - 1)) = _
      rw [h0, ite_eq_left rfl, hfrob_smul, Real.sq_sqrt hc0, hcd_sq (stepX m)]
    · have h1 := hdir_k 1
      have hne : (1 : Fin 2) ≠ 0 := by decide
      change frobNormSq (∑ y : TorusSite m,
        (torusXKer fam h' m (⟨(1 : Fin 2).1, by omega⟩, x) y : ℂ) • (M.ρ (V y) - 1)) = _
      rw [h1, ite_eq_right hne, hfrob_smul, Real.sq_sqrt hc0, hcd_sq (stepY m)]
  -- Part 3: Lifted auxiliary bond-difference convolution for `j : Fin 2` (entrywise on `ℂ`!)
  have haux_conv : ∀ (V : TorusConfig M m) (j : Fin 2) (x : TorusSite m),
      ∑ y : TorusSite m,
          (torusXKer fam h' m (⟨j.1 + 2, by omega⟩, x) y : ℂ) • (M.ρ (V y) - 1) =
        ∑ k : Fin 2, ∑' a : LatticeSite,
          (ell j k a : ℂ) •
            (M.ρ (V (x + projTorusRC m a + (if k = 0 then stepX m else stepY m))) -
             M.ρ (V (x + projTorusRC m a))) := by
    intro V j x
    let sh1 : Fin 2 → LatticeSite ≃ LatticeSite := fun k =>
      { toFun := fun v => (v.1 - (liftSite x).1 - (unitAxisStep k).1,
          v.2 - (liftSite x).2 - (unitAxisStep k).2)
        invFun := fun a => (a.1 + (liftSite x).1 + (unitAxisStep k).1,
          a.2 + (liftSite x).2 + (unitAxisStep k).2)
        left_inv := fun v => by ext <;> simp <;> ring
        right_inv := fun a => by ext <;> simp <;> ring }
    let sh0 : LatticeSite ≃ LatticeSite :=
      { toFun := fun v => (v.1 - (liftSite x).1, v.2 - (liftSite x).2)
        invFun := fun a => (a.1 + (liftSite x).1, a.2 + (liftSite x).2)
        left_inv := fun v => by ext <;> simp
        right_inv := fun a => by ext <;> simp }
    have hMat_summ_rhs : ∀ k : Fin 2, Summable (fun a : LatticeSite =>
        (ell j k a : ℂ) •
          (M.ρ (V (x + projTorusRC m a + (if k = 0 then stepX m else stepY m))) -
           M.ρ (V (x + projTorusRC m a)))) := by
      intro k
      refine Pi.summable.mpr fun r => Pi.summable.mpr fun c => ?_
      let C : ℝ := 2 * ∑ y : TorusSite m, ‖M.ρ (V y) r c‖
      have hle_rc : ∀ y₁ y₂ : TorusSite m, ‖M.ρ (V y₁) r c - M.ρ (V y₂) r c‖ ≤ C := fun y₁ y₂ => by
        have h1 : ‖M.ρ (V y₁) r c‖ ≤ ∑ y : TorusSite m, ‖M.ρ (V y) r c‖ :=
          Finset.single_le_sum (f := fun y : TorusSite m => ‖M.ρ (V y) r c‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ y₁)
        have h2 : ‖M.ρ (V y₂) r c‖ ≤ ∑ y : TorusSite m, ‖M.ρ (V y) r c‖ :=
          Finset.single_le_sum (f := fun y : TorusSite m => ‖M.ρ (V y) r c‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ y₂)
        have htri := norm_sub_le (M.ρ (V y₁) r c) (M.ρ (V y₂) r c)
        dsimp only [C]; linarith
      refine Summable.of_norm_bounded ((hell_summ j k).mul_right C) fun a => ?_
      change ‖(ell j k a : ℂ) * (M.ρ (V _) r c - M.ρ (V _) r c)‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hle_rc _ _) (abs_nonneg _)
    ext r c
    rw [Matrix.sum_apply, Matrix.sum_apply]
    simp_rw [Matrix.smul_apply, smul_eq_mul]
    rw [hfold_c ⟨j.1 + 2, by omega⟩ x (fun y => (M.ρ (V y) - 1) r c)]
    simp_rw [hX_aux j (liftSite x)]
    let w : TorusSite m → ℂ := fun y => (M.ρ (V y) - 1) r c
    let C : ℝ := ∑ y : TorusSite m, ‖w y‖
    have hw_le : ∀ y : TorusSite m, ‖w y‖ ≤ C := fun y =>
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ y)
    have hs1 : ∀ k : Fin 2, Summable (fun v : LatticeSite =>
        (ell j k (sh1 k v) : ℂ) * w (projTorusRC m v)) := fun k => by
      refine Summable.of_norm_bounded (((sh1 k).summable_iff.mpr (hell_summ j k)).mul_right C) fun v => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hw_le _) (abs_nonneg _)
    have hs0 : ∀ k : Fin 2, Summable (fun v : LatticeSite =>
        (ell j k (sh0 v) : ℂ) * w (projTorusRC m v)) := fun k => by
      refine Summable.of_norm_bounded ((sh0.summable_iff.mpr (hell_summ j k)).mul_right C) fun v => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hw_le _) (abs_nonneg _)
    have hterm_eq : (fun v : LatticeSite =>
        ((∑ k : Fin 2,
          (ell j k (v.1 - (liftSite x).1 - (unitAxisStep k).1,
                    v.2 - (liftSite x).2 - (unitAxisStep k).2) -
           ell j k (v.1 - (liftSite x).1, v.2 - (liftSite x).2)) : ℝ) : ℂ) * w (projTorusRC m v)) =
        fun v => ∑ k : Fin 2,
          ((ell j k (sh1 k v) : ℂ) * w (projTorusRC m v) -
           (ell j k (sh0 v) : ℂ) * w (projTorusRC m v)) := by
      funext v
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_sub, sub_mul]; rfl
    rw [hterm_eq, Summable.tsum_finsetSum (fun k _ => (hs1 k).sub (hs0 k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have htsum_entry : (∑' a : LatticeSite,
        (ell j k a : ℂ) •
          (M.ρ (V (x + projTorusRC m a + (if k = 0 then stepX m else stepY m))) -
           M.ρ (V (x + projTorusRC m a)))) r c =
        ∑' a : LatticeSite, (ell j k a : ℂ) *
          ((M.ρ (V (x + projTorusRC m a + (if k = 0 then stepX m else stepY m))) - 1) r c -
           (M.ρ (V (x + projTorusRC m a)) - 1) r c) := by
      have hhas_r : HasSum
          (fun a : LatticeSite =>
            ((ell j k a : ℂ) •
              (M.ρ (V (x + projTorusRC m a + (if k = 0 then stepX m else stepY m))) -
               M.ρ (V (x + projTorusRC m a)))) r)
          ((∑' a : LatticeSite,
            (ell j k a : ℂ) •
              (M.ρ (V (x + projTorusRC m a + (if k = 0 then stepX m else stepY m))) -
               M.ρ (V (x + projTorusRC m a)))) r) := by
        have hcont_r : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A r) :=
          continuous_apply r
        exact (hMat_summ_rhs k).hasSum.map (Pi.evalAddMonoidHom (fun _ => Fin M.repDim → ℂ) r) hcont_r
      have hhas_rc := hhas_r.map (Pi.evalAddMonoidHom (fun _ => ℂ) c) (continuous_apply c)
      refine hhas_rc.tsum_eq.symm.trans (tsum_congr fun a => ?_)
      change (ell j k a : ℂ) *
        (M.ρ (V (x + projTorusRC m a + (if k = 0 then stepX m else stepY m))) r c -
         M.ρ (V (x + projTorusRC m a)) r c) = _
      simp [Matrix.sub_apply]
    rw [htsum_entry, Summable.tsum_sub (hs1 k) (hs0 k)]
    have h1_re : (∑' v : LatticeSite, (ell j k (sh1 k v) : ℂ) * w (projTorusRC m v)) =
        ∑' a : LatticeSite, (ell j k a : ℂ) *
          w (x + projTorusRC m a + (if k = 0 then stepX m else stepY m)) := by
      rw [← (sh1 k).symm.tsum_eq]
      refine tsum_congr fun a => ?_
      have hsh : sh1 k ((sh1 k).symm a) = a := (sh1 k).apply_symm_apply a
      rw [hsh]
      have hp : projTorusRC m ((sh1 k).symm a) =
          x + projTorusRC m a + (if k = 0 then stepX m else stepY m) := by
        fin_cases k <;> ext <;> simp [sh1, projTorusRC, liftSite, unitAxisStep, stepX, stepY] <;> ring
      rw [hp]
    have h0_re : (∑' v : LatticeSite, (ell j k (sh0 v) : ℂ) * w (projTorusRC m v)) =
        ∑' a : LatticeSite, (ell j k a : ℂ) * w (x + projTorusRC m a) := by
      rw [← sh0.symm.tsum_eq]
      refine tsum_congr fun a => ?_
      have hsh : sh0 (sh0.symm a) = a := sh0.apply_symm_apply a
      rw [hsh]
      have hp : projTorusRC m (sh0.symm a) = x + projTorusRC m a := by
        ext <;> simp [sh0, projTorusRC, liftSite] <;> ring
      rw [hp]
    rw [h1_re, h0_re]
    have hs1_a : Summable (fun a : LatticeSite => (ell j k a : ℂ) *
        w (x + projTorusRC m a + (if k = 0 then stepX m else stepY m))) := by
      refine Summable.of_norm_bounded ((hell_summ j k).mul_right C) fun a => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hw_le _) (abs_nonneg _)
    have hs0_a : Summable (fun a : LatticeSite =>
        (ell j k a : ℂ) * w (x + projTorusRC m a)) := by
      refine Summable.of_norm_bounded ((hell_summ j k).mul_right C) fun a => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hw_le _) (abs_nonneg _)
    rw [← Summable.tsum_sub hs1_a hs0_a]
    refine tsum_congr fun a => ?_
    dsimp only [w]; ring
  exact ⟨hshift, hdir, haux_conv⟩

end PCMMassGap
