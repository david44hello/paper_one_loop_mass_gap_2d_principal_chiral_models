-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.FrozenAngleChartsAndHoleResolvent30B
public import PCMMassGap.Proofs.OneStepKineticAndC8Norm30B
public import PCMMassGap.Proofs.ComponentReserveAndSlotVolume30B
public import PCMMassGap.Proofs.OldErrorC8AndFilteredReassembly30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Site Exterior Frozen-Angle Haar Chart, Exact Folded-Gram `F - E` Deficit & Final Unrooted Site-Hit Closure

Pure-Lean formalization (standard axioms `propext`, `Classical.choice`, `Quot.sound`) of three
concrete finite-torus bridges for `v1.tex §3` (`[SharpO4 §5.2, §5.7–5.8]`):

1. **Multi-Site Exterior Frozen-Angle Product-Haar Change of Variables
   (`exterior_frozen_angle_product_haar_chart`):**
   - Splits `M.productHaar (TorusSite n)` into `(M.productHaar H_sub).prod (M.productHaar E_ext)`
     for any hole set `H_hole : Finset (TorusSite n)` via `measurePreserving_piEquivPiSubtypeProd`.
   - Lifts `FrozenAngleChartsAndHoleResolvent30B.frozen_angle_left_haar_chart` simultaneously
     across ALL exterior sites `x : E_ext` around any frozen anchor `q0 : E_ext → M.G`, proving
     the exact multi-site pushforward density identity on `Measure.pi`, evenness of the product
     Jacobian `∏ x : E_ext, J (-y x) = ∏ x : E_ext, J (y x)`, and the exact Bochner integral
     change-of-variables formula on the product exterior chart `W_prod`!

2. **Exact Finite-Torus Folded Gram Identity & Non-Duplicating Same-Family `F - E` Deficit
   (`torusXKer_folded_gram_eq_torusK`, `same_family_folded_deficit_and_all_good_eq`):**
   - For any `ℤ²`-shift-invariant `X_ker` of `ScalarBlockOperatorFamily`, proves the exact
     finite-torus Gram identity `∑ e : Fin 4 × TorusSite m, torusXKer e x * torusXKer e y = torusK (h'+1) m x y`
     and its matrix-space quadratic form equality `E_X(V) = E_K(V)` (matching
     `ComponentReserveAndSlotVolume30B.all_good_torusK_small_ball_bound`).
   - Defines `retainedKineticEnergySplit30B` applying printed piecewise `S_t(r_e)` to the two
     direct orientations and bond masks ONLY to the two auxiliary orientations (zero duplication),
     proves the exact configuration-wise deficit identity
     `E_K(V) - E_split(V) = ∑_{r_e > t} (c₀ r_e² / 2 - d₀ t r_e) + (1 / 2) ∑_{i ∈ {2,3}, x} (1 - m) ‖(X V)_{i,x}‖²`,
     and identifies `E_split(V) = E_K(V) ≤ m² / (2 H) ≤ 4 m² / H` on all-good small-ball configs!

3. **Final Unrooted Site-Hit Bound on the Tagged Union at `B - 2`
   (`final_unrooted_site_hit_of_stage2`):**
   - Applies `OldErrorC8AndFilteredReassembly30B.stage1_seeded_to_stage2_site_hit_le` at exponent
     `B - 2` to the tagged union `ι_seed ⊕ ι_corr` of seeded labels and corrections (with
     unweighted majorants and additive loads), converting the Stage-2 rooted bound at exponent `B`
     directly into the unrooted final site-hit bound at exponent `B - 1` (`= 64 * d` for `B = 64 * d + 1`)!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory

/-! ### 1. Multi-Site Product `Measure.pi` Helpers & Exterior Frozen-Angle Haar Chart -/

private lemma lintegral_pi_prod_fin_ext {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] :
    ∀ {k : ℕ} (f : Fin k → α → ℝ≥0∞), (∀ j, Measurable (f j)) →
      ∫⁻ x : Fin k → α, (∏ j : Fin k, f j (x j)) ∂(Measure.pi fun _ : Fin k => μ) =
        ∏ j : Fin k, ∫⁻ y : α, f j y ∂μ
  | 0, _, _ => by
    have hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 => μ) :=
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
      funext p
      rw [Fin.prod_univ_succ]
      simp [e]
    rw [hrew]
    have hmeas2 : Measurable (fun z : Fin k → α => ∏ j : Fin k, f j.succ (z j)) :=
      Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    rw [lintegral_prod_mul (hf 0).aemeasurable hmeas2.aemeasurable,
      lintegral_pi_prod_fin_ext μ (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

private lemma pi_withDensity_eq_ext {ι α : Type*} [Fintype ι] [MeasurableSpace α]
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
  rw [hcomp, lintegral_pi_prod_fin_ext μ _ (fun j => hg.indicator (hs (eι j))),
    Equiv.prod_comp eι (fun i => ∫⁻ y : α, (s i).indicator g y ∂μ)]
  refine Finset.prod_congr rfl fun i _ => by rw [lintegral_indicator (hs i), ← withDensity_apply g (hs i)]

private lemma pi_restrict_eq_ext {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)]
    (W : ι → Set α) (_hW : ∀ i, MeasurableSet (W i)) :
    (Measure.pi μ).restrict (Set.univ.pi W) = Measure.pi (fun i => (μ i).restrict (W i)) := by
  symm
  refine Measure.pi_eq (μ := fun i => (μ i).restrict (W i)) fun s hs => ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => by rw [Measure.restrict_apply (hs i)]

private lemma pi_map_coord_eq_ext {ι α β : Type*} [Fintype ι]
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

/-- **Multi-Site Exterior Frozen-Angle Product-Haar Change of Variables (`[SharpO4 §5.2]`):**
for ANY torus size `n ≥ 1`, ANY hole set `H_hole : Finset (TorusSite n)` with exterior
`E_ext := {x : TorusSite n // x ∉ H_hole}` and hole `H_sub := {x : TorusSite n // x ∈ H_hole}`:
1. `M.productHaar (TorusSite n)` splits measure-preservingly into
   `(M.productHaar H_sub).prod (M.productHaar E_ext)`;
2. for ANY frozen exterior anchor `q0 : E_ext → M.G`, the product local exponential chart
   `U_ext ↦ (fun x => ψ (q0 x⁻¹ * U_ext x))` on `W_prod := Set.univ.pi (fun x => (q0 x • W₀))`
   pushes `(M.productHaar E_ext).restrict W_prod` to
   `((Measure.pi fun _ : E_ext => (volume : Measure (Fin M.dim → ℝ))).restrict B_prod).withDensity (∏ x, J (y x))`,
   with EVEN Jacobian product `∏ x, J (-y x) = ∏ x, J (y x)` and exact Bochner integral identity
   `∫ U_ext in W_prod, F U_ext ∂(M.productHaar E_ext) = ∫ y in B_prod, (∏ x, J (y x)) * F (fun x => q0 x * expMap (y x))`
   for EVERY measurable `F : (E_ext → M.G) → ℝ`! -/
public theorem exterior_frozen_angle_product_haar_chart (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (n : ℕ) [NeZero n] (H_hole : Finset (TorusSite n)) :
    let H_sub := {x : TorusSite n // x ∈ H_hole}
    let E_ext := {x : TorusSite n // x ∉ H_hole}
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : TorusSite n => M.G)
        (fun x => x ∈ H_hole))
      (M.productHaar (TorusSite n))
      ((M.productHaar H_sub).prod (M.productHaar E_ext)) ∧
    ∃ (r₀ : ℝ) (_ : 0 < r₀) (W₀ : Set M.G) (_ : IsOpen W₀) (_ : (1 : M.G) ∈ W₀)
      (ψ : M.G → (Fin M.dim → ℝ)) (expMap : (Fin M.dim → ℝ) → M.G)
      (J : (Fin M.dim → ℝ) → ℝ),
      Measurable ψ ∧ Continuous expMap ∧ Measurable J ∧ (∀ y, 0 ≤ J y) ∧
      (∀ y : E_ext → (Fin M.dim → ℝ), (∏ x : E_ext, J (-y x)) = ∏ x : E_ext, J (y x)) ∧
      (∀ (q0 : E_ext → M.G),
        let W_prod : Set (E_ext → M.G) :=
          Set.univ.pi (fun x : E_ext => (fun g => q0 x * g) '' W₀)
        let B_prod : Set (E_ext → (Fin M.dim → ℝ)) :=
          Set.univ.pi (fun _ : E_ext => Metric.ball (0 : Fin M.dim → ℝ) r₀)
        let ψ_prod : (E_ext → M.G) → (E_ext → (Fin M.dim → ℝ)) :=
          fun U x => ψ ((q0 x)⁻¹ * U x)
        let exp_prod : (E_ext → (Fin M.dim → ℝ)) → (E_ext → M.G) :=
          fun y x => q0 x * expMap (y x)
        let μ_leb : Measure (E_ext → (Fin M.dim → ℝ)) :=
          Measure.pi (fun _ : E_ext => (volume : Measure (Fin M.dim → ℝ)))
        MeasurableSet W_prod ∧ MeasurableSet B_prod ∧
        (∀ U ∈ W_prod, exp_prod (ψ_prod U) = U) ∧
        (∀ y ∈ B_prod, exp_prod y ∈ W_prod ∧ ψ_prod (exp_prod y) = y) ∧
        Measure.map ψ_prod ((M.productHaar E_ext).restrict W_prod) =
          (μ_leb.restrict B_prod).withDensity
            (fun y => ENNReal.ofReal (∏ x : E_ext, J (y x))) ∧
        (∀ F : (E_ext → M.G) → ℝ, Measurable F →
          ∫ U in W_prod, F U ∂(M.productHaar E_ext) =
            ∫ y in B_prod, (∏ x : E_ext, J (y x)) * F (exp_prod y) ∂μ_leb)) := by
  intro H_sub E_ext
  refine ⟨?_, ?_⟩
  · unfold PCMGroupRep.productHaar
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : TorusSite n => M.haarProb)
      (fun x => x ∈ H_hole)
  · obtain ⟨r₀, hr₀, W₀, hW₀_open, h1_W₀, ψ, expMap, c₀, hc₀,
      hψ_meas, hexp_cont, _hρ_exp, hdet_even, hchart⟩ :=
      frozen_angle_left_haar_chart M T hskew horth hexp hspan hclosed
    let J : (Fin M.dim → ℝ) → ℝ := fun y =>
      c₀ * max 0 ((dexpBasisMat T (∑ a : Fin M.dim, (y a : ℂ) • T a) 1).det)
    have hJ_nn : ∀ y, 0 ≤ J y := fun y => mul_nonneg hc₀.le (le_max_left _ _)
    have hJ_meas : Measurable J := by
      unfold J
      refine measurable_const.mul (measurable_const.max ?_)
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
          have hpow_cont : Continuous (fun y : Fin M.dim → ℝ =>
              (adBasisMat T (∑ c : Fin M.dim, (y c : ℂ) • T c)) ^ k) := had_cont.pow k
          exact ((continuous_apply b).comp ((continuous_apply a).comp hpow_cont)).measurable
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
              have h1 : ‖(1 : Matrix (Fin M.dim) (Fin M.dim) ℝ)‖ ≤ 1 := by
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
              exact h1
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
    have hJ_even : ∀ y : E_ext → (Fin M.dim → ℝ),
        (∏ x : E_ext, J (-y x)) = ∏ x : E_ext, J (y x) := fun y => by
      refine Finset.prod_congr rfl fun x _ => ?_
      dsimp only [J]
      have hneg : (∑ a : Fin M.dim, ((-y x) a : ℂ) • T a) =
          (∑ a : Fin M.dim, (-(y x a : ℂ)) • T a) := by
        refine Finset.sum_congr rfl fun a _ => by simp
      rw [hneg, hdet_even (y x)]
    refine ⟨r₀, hr₀, W₀, hW₀_open, h1_W₀, ψ, expMap, J, hψ_meas, hexp_cont, hJ_meas, hJ_nn,
      hJ_even, ?_⟩
    intro q0 W_prod B_prod ψ_prod exp_prod μ_leb
    have hW_meas_i : ∀ x : E_ext, MeasurableSet ((fun g => q0 x * g) '' W₀) :=
      fun x => (hchart (q0 x)).1.measurableSet
    have hW_meas : MeasurableSet W_prod := MeasurableSet.univ_pi hW_meas_i
    have hB_meas : MeasurableSet B_prod :=
      MeasurableSet.univ_pi fun _ => Metric.isOpen_ball.measurableSet
    have hlinv : ∀ U ∈ W_prod, exp_prod (ψ_prod U) = U := fun U hU => by
      funext x; exact (hchart (q0 x)).2.2.1 (U x) (hU x (Set.mem_univ x))
    have hrinv : ∀ y ∈ B_prod, exp_prod y ∈ W_prod ∧ ψ_prod (exp_prod y) = y := fun y hy => by
      refine ⟨fun x _ => ((hchart (q0 x)).2.2.2.1 (y x) (hy x (Set.mem_univ x))).1, ?_⟩
      funext x; exact ((hchart (q0 x)).2.2.2.1 (y x) (hy x (Set.mem_univ x))).2
    have hψ_i_meas : ∀ x : E_ext, Measurable (fun g : M.G => ψ ((q0 x)⁻¹ * g)) := fun x =>
      hψ_meas.comp (continuous_const.mul continuous_id).measurable
    have hmap_eq : Measure.map ψ_prod ((M.productHaar E_ext).restrict W_prod) =
        (μ_leb.restrict B_prod).withDensity
          (fun y => ENNReal.ofReal (∏ x : E_ext, J (y x))) := by
      have hres_G : (M.productHaar E_ext).restrict W_prod =
          Measure.pi (fun x : E_ext => M.haarProb.restrict ((fun g => q0 x * g) '' W₀)) := by
        unfold PCMGroupRep.productHaar W_prod
        exact pi_restrict_eq_ext (fun _ => M.haarProb) _ hW_meas_i
      have hsf_map : ∀ x : E_ext,
          SigmaFinite (Measure.map (fun g : M.G => ψ ((q0 x)⁻¹ * g))
            (M.haarProb.restrict ((fun g => q0 x * g) '' W₀))) := fun x => by
        rw [(hchart (q0 x)).2.2.2.2]
        have : IsFiniteMeasure (Measure.map (fun g : M.G => ψ ((q0 x)⁻¹ * g))
            (M.haarProb.restrict ((fun g => q0 x * g) '' W₀))) :=
          Measure.isFiniteMeasure_map _ _
        rw [← (hchart (q0 x)).2.2.2.2]
        infer_instance
      have hmap_pi : Measure.map ψ_prod ((M.productHaar E_ext).restrict W_prod) =
          Measure.pi (fun x : E_ext =>
            Measure.map (fun g : M.G => ψ ((q0 x)⁻¹ * g))
              (M.haarProb.restrict ((fun g => q0 x * g) '' W₀))) := by
        rw [hres_G]
        exact pi_map_coord_eq_ext _ _ hψ_i_meas
      rw [hmap_pi]
      have hcoord_eq : (fun x : E_ext =>
          Measure.map (fun g : M.G => ψ ((q0 x)⁻¹ * g))
            (M.haarProb.restrict ((fun g => q0 x * g) '' W₀))) =
          (fun _ : E_ext =>
            ((volume : Measure (Fin M.dim → ℝ)).restrict (Metric.ball 0 r₀)).withDensity
              (fun y => ENNReal.ofReal (J y))) := by
        funext x; exact (hchart (q0 x)).2.2.2.2
      rw [hcoord_eq]
      have hsf_wd : SigmaFinite
          (((volume : Measure (Fin M.dim → ℝ)).restrict (Metric.ball 0 r₀)).withDensity
            (fun y => ENNReal.ofReal (J y))) := by
        have hfin : IsFiniteMeasure
            (((volume : Measure (Fin M.dim → ℝ)).restrict (Metric.ball 0 r₀)).withDensity
              (fun y => ENNReal.ofReal (J y))) := by
          rw [← (hchart (1 : M.G)).2.2.2.2]
          exact Measure.isFiniteMeasure_map _ _
        exact inferInstance
      rw [pi_withDensity_eq_ext ((volume : Measure (Fin M.dim → ℝ)).restrict (Metric.ball 0 r₀))
        (fun y => ENNReal.ofReal (J y)) (ENNReal.measurable_ofReal.comp hJ_meas)]
      have hres_B : Measure.pi (fun _ : E_ext =>
          (volume : Measure (Fin M.dim → ℝ)).restrict (Metric.ball 0 r₀)) =
          μ_leb.restrict B_prod := by
        unfold μ_leb B_prod
        exact (pi_restrict_eq_ext _ _ (fun _ => Metric.isOpen_ball.measurableSet)).symm
      rw [hres_B]
      congr 1; funext y
      exact (ENNReal.ofReal_prod_of_nonneg fun x _ => hJ_nn (y x)).symm
    have hint_eq : ∀ F : (E_ext → M.G) → ℝ, Measurable F →
        ∫ U in W_prod, F U ∂(M.productHaar E_ext) =
          ∫ y in B_prod, (∏ x : E_ext, J (y x)) * F (exp_prod y) ∂μ_leb := by
      intro F hF
      have hψ_prod_meas : Measurable ψ_prod :=
        measurable_pi_iff.mpr fun x => (hψ_i_meas x).comp (measurable_pi_apply x)
      have hexp_prod_meas : Measurable exp_prod :=
        (continuous_pi fun x => continuous_const.mul (hexp_cont.comp (continuous_apply x))).measurable
      have hF_comp : AEStronglyMeasurable (F ∘ exp_prod)
          (Measure.map ψ_prod ((M.productHaar E_ext).restrict W_prod)) :=
        (hF.comp hexp_prod_meas).aestronglyMeasurable
      have h1 : ∫ U in W_prod, F U ∂(M.productHaar E_ext) =
          ∫ U in W_prod, (F ∘ exp_prod) (ψ_prod U) ∂(M.productHaar E_ext) := by
        refine setIntegral_congr_fun hW_meas fun U hU => ?_
        dsimp only [Function.comp_apply]
        rw [hlinv U hU]
      rw [h1, ← integral_map hψ_prod_meas.aemeasurable hF_comp, hmap_eq]
      have hJprod_meas : Measurable (fun y : E_ext → (Fin M.dim → ℝ) =>
          ENNReal.ofReal (∏ x : E_ext, J (y x))) :=
        ENNReal.measurable_ofReal.comp
          (Finset.measurable_prod _ fun x _ => hJ_meas.comp (measurable_pi_apply x))
      have hlt_top : ∀ᵐ y ∂(μ_leb.restrict B_prod),
          ENNReal.ofReal (∏ x : E_ext, J (y x)) < ∞ :=
        Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
      rw [integral_withDensity_eq_integral_toReal_smul hJprod_meas hlt_top]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only [Function.comp_apply]
      rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun x _ => hJ_nn (y x)), smul_eq_mul]
    exact ⟨hW_meas, hB_meas, hlinv, hrinv, hmap_eq, hint_eq⟩

/-! ### 2. Exact Finite-Torus Folded Gram Identity & Non-Duplicating Same-Family `F - E` Deficit -/

/-- **Exact Finite-Torus Folded Gram Identity (`X_{h'+1}^* X_{h'+1} = K_{h'+1}` on `TorusSite m`):**
whenever `fam.X_ker (h' + 1)` is `ℤ²`-translation-invariant, its periodization `torusXKer`
satisfies the exact finite-torus Gram identity
`∑ e : Fin 4 × TorusSite m, torusXKer fam h' m e x * torusXKer fam h' m e y = torusK fam (h' + 1) m x y`! -/
public theorem torusXKer_folded_gram_eq_torusK {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h' m : ℕ) [NeZero m]
    (hX_shift : ∀ (i : Fin 4) (u v a : LatticeSite),
      fam.X_ker (h' + 1) (i, latAdd u a) (latAdd v a) = fam.X_ker (h' + 1) (i, u) v)
    (x y : TorusSite m) :
    ∑ e : Fin 4 × TorusSite m, torusXKer fam h' m e x * torusXKer fam h' m e y =
      torusK fam (h' + 1) m x y := by
  have hm_op : 0 ≤ fam.m_op := fam.hm_op.le
  have hexp_ge1 : ∀ u v : LatticeSite,
      (1 : ℝ) ≤ Real.exp (fam.m_op * ((|u.1 - v.1| + |u.2 - v.2| : ℤ) : ℝ)) := fun u v =>
    Real.one_le_exp (mul_nonneg hm_op (by positivity))
  -- Step 1: Absolute summability of `(e_lat, k_y) ↦ X(e_lat, x) * X(e_lat, y + m k_y)`
  have hrow_abs : ∀ e : Fin 4 × LatticeSite,
      Summable (fun w : LatticeSite => |fam.X_ker (h' + 1) e w|) ∧
      ∑' w : LatticeSite, |fam.X_ker (h' + 1) e w| ≤ fam.C_M := by
    intro e
    have hS : ∀ S : Finset LatticeSite, ∑ w ∈ S, |fam.X_ker (h' + 1) e w| ≤ fam.C_M := fun S => by
      have h1 := (fam.M_asym_bounds h').2.2.2.2.2.1 e S
      refine (Finset.sum_le_sum fun w _ => ?_).trans h1
      rw [fam.completion_4_8_V h']
      exact le_mul_of_one_le_right (abs_nonneg _) (hexp_ge1 w e.2)
    have hs : Summable (fun w => |fam.X_ker (h' + 1) e w|) :=
      summable_of_sum_le (fun _ => abs_nonneg _) hS
    exact ⟨hs, hs.tsum_le_of_sum_le hS⟩
  have hcol_abs : ∀ w : LatticeSite,
      Summable (fun e : Fin 4 × LatticeSite => |fam.X_ker (h' + 1) e w|) ∧
      ∑' e : Fin 4 × LatticeSite, |fam.X_ker (h' + 1) e w| ≤ fam.C_M := by
    intro w
    have hS : ∀ S : Finset (Fin 4 × LatticeSite),
        ∑ e ∈ S, |fam.X_ker (h' + 1) e w| ≤ fam.C_M := fun S => by
      have h1 := (fam.M_asym_bounds h').2.2.2.2.1 w S
      refine (Finset.sum_le_sum fun e _ => ?_).trans h1
      rw [fam.completion_4_8_V h']
      exact le_mul_of_one_le_right (abs_nonneg _) (hexp_ge1 w e.2)
    have hs : Summable (fun e => |fam.X_ker (h' + 1) e w|) :=
      summable_of_sum_le (fun _ => abs_nonneg _) hS
    exact ⟨hs, hs.tsum_le_of_sum_le hS⟩
  have hX_summ_row : ∀ e : Fin 4 × TorusSite m, ∀ z : TorusSite m,
      Summable (fun k : LatticeSite =>
        fam.X_ker (h' + 1) (e.1, liftSite e.2) (latAdd (liftSite z) (latScale m k))) := by
    intro e z
    have hcomp := (torusLatticeEquiv m).summable_iff.mpr (hrow_abs (e.1, liftSite e.2)).1
    exact (hcomp.prod_factor z).of_abs
  -- Step 2: Expand each `torusXKer e x * torusXKer e y` as double `tsum` over `(k₁, k₂)`
  -- and reindex `k₂ = k₁ + l`, shifting the row anchor by `-m k₁` using `hX_shift`!
  let G : (Fin 4 × TorusSite m) × LatticeSite × LatticeSite → ℝ := fun p =>
    fam.X_ker (h' + 1) (p.1.1, liftSite p.1.2) (latAdd (liftSite x) (latScale m p.2.1)) *
    fam.X_ker (h' + 1) (p.1.1, liftSite p.1.2) (latAdd (liftSite y) (latScale m p.2.2))
  have hG_abs_summ : Summable (fun p => |G p|) := by
    have hle_e : ∀ e : Fin 4 × TorusSite m,
        Summable (fun kl : LatticeSite × LatticeSite => |G (e, kl)|) := by
      intro e
      have hsx : Summable (fun k : LatticeSite =>
          |fam.X_ker (h' + 1) (e.1, liftSite e.2) (latAdd (liftSite x) (latScale m k))|) :=
        ((torusLatticeEquiv m).summable_iff.mpr (hrow_abs (e.1, liftSite e.2)).1).prod_factor x
      have hsy : Summable (fun k : LatticeSite =>
          |fam.X_ker (h' + 1) (e.1, liftSite e.2) (latAdd (liftSite y) (latScale m k))|) :=
        ((torusLatticeEquiv m).summable_iff.mpr (hrow_abs (e.1, liftSite e.2)).1).prod_factor y
      have hmul := hsx.mul_of_nonneg hsy (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
      have hEq : (fun kl : LatticeSite × LatticeSite => |G (e, kl)|) =
          fun kl => |fam.X_ker (h' + 1) (e.1, liftSite e.2) (latAdd (liftSite x) (latScale m kl.1))| *
            |fam.X_ker (h' + 1) (e.1, liftSite e.2) (latAdd (liftSite y) (latScale m kl.2))| := by
        funext kl; exact abs_mul _ _
      rwa [hEq]
    refine summable_of_sum_le (fun _ => abs_nonneg _)
      (c := ∑ e : Fin 4 × TorusSite m, ∑' kl : LatticeSite × LatticeSite, |G (e, kl)|) fun S => ?_
    calc ∑ p ∈ S, |G p|
        ≤ ∑ p ∈ (Finset.univ : Finset (Fin 4 × TorusSite m)) ×ˢ S.image Prod.snd, |G p| := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp =>
            Finset.mem_product.mpr ⟨Finset.mem_univ p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩)
            (fun _ _ _ => abs_nonneg _)
      _ = ∑ e : Fin 4 × TorusSite m, ∑ kl ∈ S.image Prod.snd, |G (e, kl)| :=
          Finset.sum_product _ _ _
      _ ≤ ∑ e : Fin 4 × TorusSite m, ∑' kl : LatticeSite × LatticeSite, |G (e, kl)| :=
          Finset.sum_le_sum fun e _ => (hle_e e).sum_le_tsum _ (fun _ _ => abs_nonneg _)
  have hG_summ : Summable G := hG_abs_summ.of_abs
  -- Step 3: Bijection `(e, (k₁, k₂)) ↦ ((e.1, lift e.2 - m k₁), k₂ - k₁)`
  let φ : (Fin 4 × TorusSite m) × LatticeSite × LatticeSite ≃
      (Fin 4 × LatticeSite) × LatticeSite :=
    { toFun := fun p =>
        ((p.1.1, latAdd (liftSite p.1.2) (latScale m (-p.2.1.1, -p.2.1.2))),
         (p.2.2.1 - p.2.1.1, p.2.2.2 - p.2.1.2))
      invFun := fun q =>
        let z := (torusLatticeEquiv m).symm q.1.2
        ((q.1.1, z.1), ((-z.2.1, -z.2.2), (q.2.1 - z.2.1, q.2.2 - z.2.2)))
      left_inv := by
        rintro ⟨⟨i, u⟩, ⟨k₁, k₂⟩⟩
        have hz : (torusLatticeEquiv m).symm (latAdd (liftSite u) (latScale m (-k₁.1, -k₁.2))) =
            (u, (-k₁.1, -k₁.2)) :=
          (torusLatticeEquiv m).symm_apply_apply (u, (-k₁.1, -k₁.2))
        simp only [hz]
        ext <;> simp
      right_inv := by
        rintro ⟨⟨i, w⟩, l⟩
        have hw : latAdd (liftSite ((torusLatticeEquiv m).symm w).1)
            (latScale m ((torusLatticeEquiv m).symm w).2) = w :=
          (torusLatticeEquiv m).apply_symm_apply w
        have hnn : (- -((torusLatticeEquiv m).symm w).2.1,
            - -((torusLatticeEquiv m).symm w).2.2) = ((torusLatticeEquiv m).symm w).2 := by
          ext <;> simp
        refine Prod.ext (Prod.ext rfl ?_) ?_
        · dsimp only; rw [hnn, hw]
        · dsimp only; ext <;> ring }
  have hG_eq : ∀ p, G p =
      fam.X_ker (h' + 1) (φ p).1 (liftSite x) *
      fam.X_ker (h' + 1) (φ p).1 (latAdd (liftSite y) (latScale m (φ p).2)) := by
    rintro ⟨⟨i, u⟩, ⟨k₁, k₂⟩⟩
    dsimp only [G, φ]
    have hshift1 : fam.X_ker (h' + 1) (i, liftSite u) (latAdd (liftSite x) (latScale m k₁)) =
        fam.X_ker (h' + 1) (i, latAdd (liftSite u) (latScale m (-k₁.1, -k₁.2))) (liftSite x) := by
      have h := hX_shift i (liftSite u) (latAdd (liftSite x) (latScale m k₁))
        (latScale m (-k₁.1, -k₁.2))
      rw [← h]; congr 1
      ext <;> simp [latAdd, latScale]
    have hshift2 : fam.X_ker (h' + 1) (i, liftSite u) (latAdd (liftSite y) (latScale m k₂)) =
        fam.X_ker (h' + 1) (i, latAdd (liftSite u) (latScale m (-k₁.1, -k₁.2)))
          (latAdd (liftSite y) (latScale m (k₂.1 - k₁.1, k₂.2 - k₁.2))) := by
      have h := hX_shift i (liftSite u) (latAdd (liftSite y) (latScale m k₂))
        (latScale m (-k₁.1, -k₁.2))
      rw [← h]; congr 1
      ext <;> simp [latAdd, latScale] <;> ring
    rw [hshift1, hshift2]
    rfl
  -- Step 4: Evaluate LHS and RHS via `Equiv.tsum_eq φ`
  have hLHS : ∑ e : Fin 4 × TorusSite m, torusXKer fam h' m e x * torusXKer fam h' m e y =
      ∑' p, G p := by
    rw [Summable.tsum_prod' hG_summ (fun e => hG_summ.prod_factor e), tsum_fintype]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold torusXKer
    have hpe := hG_summ.prod_factor e
    rw [Summable.tsum_prod' hpe (fun k₁ => hpe.prod_factor k₁)]
    have hmul_r : (∑' k₁ : LatticeSite,
        fam.X_ker (h' + 1) (e.1, liftSite e.2) (latAdd (liftSite x) (latScale m k₁))) *
        (∑' k₂ : LatticeSite,
        fam.X_ker (h' + 1) (e.1, liftSite e.2) (latAdd (liftSite y) (latScale m k₂))) =
        ∑' k₁ : LatticeSite,
          fam.X_ker (h' + 1) (e.1, liftSite e.2) (latAdd (liftSite x) (latScale m k₁)) *
          (∑' k₂ : LatticeSite,
            fam.X_ker (h' + 1) (e.1, liftSite e.2) (latAdd (liftSite y) (latScale m k₂))) :=
      tsum_mul_right.symm
    rw [hmul_r]
    refine tsum_congr fun k₁ => tsum_mul_left.symm
  let H : (Fin 4 × LatticeSite) × LatticeSite → ℝ := fun q =>
    fam.X_ker (h' + 1) q.1 (liftSite x) *
    fam.X_ker (h' + 1) q.1 (latAdd (liftSite y) (latScale m q.2))
  have hH_summ : Summable H := by
    have h1 : Summable (H ∘ φ) := hG_summ.congr hG_eq
    exact φ.summable_iff.mp h1
  have htsum_H : ∑' p, G p = ∑' q, H q := by
    rw [← φ.tsum_eq H]
    exact tsum_congr hG_eq
  have hRHS : ∑' q, H q = torusK fam (h' + 1) m x y := by
    have hswap : Summable (fun q : LatticeSite × (Fin 4 × LatticeSite) => H (q.2, q.1)) :=
      (Equiv.prodComm _ _).summable_iff.mpr hH_summ
    rw [← (Equiv.prodComm (LatticeSite) (Fin 4 × LatticeSite)).tsum_eq H]
    change ∑' q : LatticeSite × (Fin 4 × LatticeSite), H (q.2, q.1) = _
    rw [Summable.tsum_prod' hswap (fun l => hswap.prod_factor l)]
    unfold torusK
    refine tsum_congr fun l => ?_
    exact fam.XstarX_eq_K (h' + 1) (liftSite x) (latAdd (liftSite y) (latScale m l))
  rw [hLHS, htsum_H, hRHS]

/-- Non-duplicating split retained kinetic energy on `TorusConfig M m` (`[SharpO4 §5.8]`,
`v1.tex:876–880`): uses the exact printed piecewise direct energy `printedDirectEnergy` on the
two direct orientations and applies `[0, 1]` bond masks ONLY to the two auxiliary orientations
`i ∈ {2, 3}` of `torusXKer`! -/
noncomputable def retainedKineticEnergySplit30B (M : PCMGroupRep) {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (c0 d0 : ℝ) (m h' : ℕ) [NeZero m]
    (t : ℝ) (maskAux : (Fin 2 × TorusSite m) → TorusConfig M m → ℝ)
    (V : TorusConfig M m) : ℝ :=
  printedDirectEnergy M c0 d0 m t V +
    (1 / 2 : ℝ) * ∑ e : Fin 2 × TorusSite m,
      maskAux e V *
        frobNormSq (∑ y : TorusSite m,
          (torusXKer fam h' m (⟨e.1.1 + 2, by omega⟩, e.2) y : ℂ) • (M.ρ (V y) - 1))

/-- **Exact Folded-Gram Matrix-Space Equality, Exact `F - E` Deficit & All-Good Small-Ball
Identification (`C_E = 4`):**
for any `ℤ²`-shift-invariant `X_ker` whose direct slots `0, 1` match `√c₀` times the horizontal
and vertical torus differences (`‖(X V)_{0, x}‖² = c₀ r_{x, e₁}²`, `‖(X V)_{1, x}‖² = c₀ r_{x, e₂}²`):
1. The full 4-slot matrix norm `(1/2) ∑_{e : Fin 4 × TorusSite m} ‖(torusXKer V)_e‖_HS²` equals
   the exact matrix-space `torusK` energy `E_K(V)` of `ComponentReserveAndSlotVolume30B`;
2. For EVERY configuration `V : TorusConfig M m`, the exact deficit `E_K(V) - E_split(V)` equals
   `∑_{r_e > t} (c₀ r_e² / 2 - d₀ t r_e) + (1 / 2) ∑_{e : Fin 2 × TorusSite m} (1 - maskAux e V) * ‖(X V)_{e.1+2, e.2}‖²`;
3. On any all-good configuration (`∀ e, r_e ≤ t` and `∀ e, maskAux e V = 1`), `E_split(V) = E_K(V)`
   IDENTICALLY, so on `torusMaxDistId M V ≤ H^{-1/2}` (`H > 0`),
   `E_split(V) ≤ (m : ℝ) ^ 2 / (2 * H) ≤ 4 * (m : ℝ) ^ 2 / H`! -/
public theorem same_family_folded_deficit_and_all_good_eq (M : PCMGroupRep) {L : ℕ}
    (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (c0 d0 : ℝ) (m h' : ℕ) [NeZero m] (t : ℝ)
    (hX_shift : ∀ (i : Fin 4) (u v a : LatticeSite),
      fam.X_ker (h' + 1) (i, latAdd u a) (latAdd v a) = fam.X_ker (h' + 1) (i, u) v)
    (hdirect : ∀ (V : TorusConfig M m) (x : TorusSite m),
      frobNormSq (∑ y : TorusSite m, (torusXKer fam h' m (0, x) y : ℂ) • (M.ρ (V y) - 1)) =
        c0 * torusEdgeChord M V x (stepX m) ^ 2 ∧
      frobNormSq (∑ y : TorusSite m, (torusXKer fam h' m (1, x) y : ℂ) • (M.ρ (V y) - 1)) =
        c0 * torusEdgeChord M V x (stepY m) ^ 2)
    (maskAux : (Fin 2 × TorusSite m) → TorusConfig M m → ℝ)
    (V : TorusConfig M m) :
    let E_K : ℝ := (1 / 2 : ℝ) * ∑ i : Fin M.repDim, ∑ j : Fin M.repDim,
      ((∑ Y : TorusSite m, ∑ Z : TorusSite m,
          ((M.ρ (V Y) - 1) i j).re * torusK fam (h' + 1) m Y Z * ((M.ρ (V Z) - 1) i j).re) +
       (∑ Y : TorusSite m, ∑ Z : TorusSite m,
          ((M.ρ (V Y) - 1) i j).im * torusK fam (h' + 1) m Y Z * ((M.ρ (V Z) - 1) i j).im))
    let E_X : ℝ := (1 / 2 : ℝ) * ∑ e : Fin 4 × TorusSite m,
      frobNormSq (∑ y : TorusSite m, (torusXKer fam h' m e y : ℂ) • (M.ρ (V y) - 1))
    let E_split := retainedKineticEnergySplit30B M fam c0 d0 m h' t maskAux V
    E_X = E_K ∧
    E_K - E_split =
      (∑ x : TorusSite m,
        ((if torusEdgeChord M V x (stepX m) ≤ t then (0 : ℝ)
          else (c0 / 2) * torusEdgeChord M V x (stepX m) ^ 2 -
            d0 * t * torusEdgeChord M V x (stepX m)) +
         (if torusEdgeChord M V x (stepY m) ≤ t then (0 : ℝ)
          else (c0 / 2) * torusEdgeChord M V x (stepY m) ^ 2 -
            d0 * t * torusEdgeChord M V x (stepY m)))) +
      (1 / 2 : ℝ) * ∑ e : Fin 2 × TorusSite m,
        (1 - maskAux e V) *
          frobNormSq (∑ y : TorusSite m,
            (torusXKer fam h' m (⟨e.1.1 + 2, by omega⟩, e.2) y : ℂ) • (M.ρ (V y) - 1)) ∧
    ((∀ x : TorusSite m, torusEdgeChord M V x (stepX m) ≤ t ∧
        torusEdgeChord M V x (stepY m) ≤ t) →
      (∀ e : Fin 2 × TorusSite m, maskAux e V = 1) →
      E_split = E_K ∧
      ∀ H : ℝ, 0 < H → torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
        E_split ≤ (m : ℝ) ^ 2 / (2 * H) ∧ E_split ≤ 4 * (m : ℝ) ^ 2 / H) := by
  intro E_K E_X E_split
  -- Step 1: `E_X = E_K` by expanding `frobNormSq` entrywise and applying `torusXKer_folded_gram_eq_torusK`
  have hEX_eq : E_X = E_K := by
    dsimp only [E_X, E_K]
    congr 1
    have hfrob_entry : ∀ e : Fin 4 × TorusSite m,
        frobNormSq (∑ y : TorusSite m, (torusXKer fam h' m e y : ℂ) • (M.ρ (V y) - 1)) =
          ∑ i : Fin M.repDim, ∑ j : Fin M.repDim,
            ((∑ Y : TorusSite m, ∑ Z : TorusSite m,
                ((M.ρ (V Y) - 1) i j).re * (torusXKer fam h' m e Y * torusXKer fam h' m e Z) *
                  ((M.ρ (V Z) - 1) i j).re) +
             (∑ Y : TorusSite m, ∑ Z : TorusSite m,
                ((M.ρ (V Y) - 1) i j).im * (torusXKer fam h' m e Y * torusXKer fam h' m e Z) *
                  ((M.ρ (V Z) - 1) i j).im)) := by
      intro e
      set A := ∑ y : TorusSite m, (torusXKer fam h' m e y : ℂ) • (M.ρ (V y) - 1)
      have hA_entry : ∀ i j : Fin M.repDim,
          (A i j).re = ∑ y : TorusSite m, torusXKer fam h' m e y * ((M.ρ (V y) - 1) i j).re ∧
          (A i j).im = ∑ y : TorusSite m, torusXKer fam h' m e y * ((M.ρ (V y) - 1) i j).im := by
        intro i j
        have hsum : A i j = ∑ y : TorusSite m, (torusXKer fam h' m e y : ℂ) * ((M.ρ (V y) - 1) i j) := by
          dsimp only [A]; simp [Matrix.sum_apply]
        rw [hsum, Complex.re_sum, Complex.im_sum]
        constructor <;> refine Finset.sum_congr rfl fun y _ => by simp
      have hfrob : frobNormSq A = ∑ i : Fin M.repDim, ∑ j : Fin M.repDim,
          ((A i j).re ^ 2 + (A i j).im ^ 2) := by
        unfold frobNormSq frobInner Matrix.trace Matrix.diag
        rw [Complex.re_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (starRingEnd ℂ (A i j) * A i j).re = _
        rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [hfrob]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [(hA_entry i j).1, (hA_entry i j).2]
      congr 1
      · rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Z _ => by ring
      · rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Z _ => by ring
    simp_rw [hfrob_entry]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Z _ => ?_
      have hpull : ∑ e : Fin 4 × TorusSite m,
          ((M.ρ (V Y) - 1) i j).re * (torusXKer fam h' m e Y * torusXKer fam h' m e Z) *
            ((M.ρ (V Z) - 1) i j).re =
          ((M.ρ (V Y) - 1) i j).re *
            (∑ e : Fin 4 × TorusSite m, torusXKer fam h' m e Y * torusXKer fam h' m e Z) *
            ((M.ρ (V Z) - 1) i j).re := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hpull, torusXKer_folded_gram_eq_torusK fam h' m hX_shift Y Z]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Z _ => ?_
      have hpull : ∑ e : Fin 4 × TorusSite m,
          ((M.ρ (V Y) - 1) i j).im * (torusXKer fam h' m e Y * torusXKer fam h' m e Z) *
            ((M.ρ (V Z) - 1) i j).im =
          ((M.ρ (V Y) - 1) i j).im *
            (∑ e : Fin 4 × TorusSite m, torusXKer fam h' m e Y * torusXKer fam h' m e Z) *
            ((M.ρ (V Z) - 1) i j).im := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hpull, torusXKer_folded_gram_eq_torusK fam h' m hX_shift Y Z]
  -- Step 2: Split `Fin 4` into direct `{0, 1}` + auxiliary `{2, 3}`
  have hEX_split : E_X =
      (∑ x : TorusSite m, ((c0 / 2) * torusEdgeChord M V x (stepX m) ^ 2 +
          (c0 / 2) * torusEdgeChord M V x (stepY m) ^ 2)) +
      (1 / 2 : ℝ) * ∑ e : Fin 2 × TorusSite m,
        frobNormSq (∑ y : TorusSite m,
          (torusXKer fam h' m (⟨e.1.1 + 2, by omega⟩, e.2) y : ℂ) • (M.ρ (V y) - 1)) := by
    dsimp only [E_X]
    rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    have haux : (∑ e : Fin 2 × TorusSite m,
        frobNormSq (∑ y : TorusSite m,
          (torusXKer fam h' m (⟨e.1.1 + 2, by omega⟩, e.2) y : ℂ) • (M.ρ (V y) - 1))) =
      (∑ x : TorusSite m,
        frobNormSq (∑ y : TorusSite m, (torusXKer fam h' m (2, x) y : ℂ) • (M.ρ (V y) - 1))) +
      (∑ x : TorusSite m,
        frobNormSq (∑ y : TorusSite m, (torusXKer fam h' m (3, x) y : ℂ) • (M.ρ (V y) - 1))) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]; rfl
    rw [haux]
    have h01 : (1 / 2 : ℝ) *
        ((∑ x : TorusSite m,
            frobNormSq (∑ y : TorusSite m, (torusXKer fam h' m (0, x) y : ℂ) • (M.ρ (V y) - 1))) +
         (∑ x : TorusSite m,
            frobNormSq (∑ y : TorusSite m, (torusXKer fam h' m (1, x) y : ℂ) • (M.ρ (V y) - 1)))) =
        ∑ x : TorusSite m, ((c0 / 2) * torusEdgeChord M V x (stepX m) ^ 2 +
          (c0 / 2) * torusEdgeChord M V x (stepY m) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [(hdirect V x).1, (hdirect V x).2]; ring
    linarith
  have hdef : E_K - E_split =
      (∑ x : TorusSite m,
        ((if torusEdgeChord M V x (stepX m) ≤ t then (0 : ℝ)
          else (c0 / 2) * torusEdgeChord M V x (stepX m) ^ 2 -
            d0 * t * torusEdgeChord M V x (stepX m)) +
         (if torusEdgeChord M V x (stepY m) ≤ t then (0 : ℝ)
          else (c0 / 2) * torusEdgeChord M V x (stepY m) ^ 2 -
            d0 * t * torusEdgeChord M V x (stepY m)))) +
      (1 / 2 : ℝ) * ∑ e : Fin 2 × TorusSite m,
        (1 - maskAux e V) *
          frobNormSq (∑ y : TorusSite m,
            (torusXKer fam h' m (⟨e.1.1 + 2, by omega⟩, e.2) y : ℂ) • (M.ρ (V y) - 1)) := by
    rw [← hEX_eq, hEX_split]
    dsimp only [E_split, retainedKineticEnergySplit30B, printedDirectEnergy]
    have hdir_sub :
        (∑ x : TorusSite m, ((c0 / 2) * torusEdgeChord M V x (stepX m) ^ 2 +
            (c0 / 2) * torusEdgeChord M V x (stepY m) ^ 2)) -
        (∑ x : TorusSite m,
          ((if torusEdgeChord M V x (stepX m) ≤ t then (c0 / 2) * torusEdgeChord M V x (stepX m) ^ 2
            else d0 * t * torusEdgeChord M V x (stepX m)) +
           (if torusEdgeChord M V x (stepY m) ≤ t then (c0 / 2) * torusEdgeChord M V x (stepY m) ^ 2
            else d0 * t * torusEdgeChord M V x (stepY m)))) =
        ∑ x : TorusSite m,
          ((if torusEdgeChord M V x (stepX m) ≤ t then (0 : ℝ)
            else (c0 / 2) * torusEdgeChord M V x (stepX m) ^ 2 -
              d0 * t * torusEdgeChord M V x (stepX m)) +
           (if torusEdgeChord M V x (stepY m) ≤ t then (0 : ℝ)
            else (c0 / 2) * torusEdgeChord M V x (stepY m) ^ 2 -
              d0 * t * torusEdgeChord M V x (stepY m))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    have haux_sub :
        (1 / 2 : ℝ) * (∑ e : Fin 2 × TorusSite m,
          frobNormSq (∑ y : TorusSite m,
            (torusXKer fam h' m (⟨e.1.1 + 2, by omega⟩, e.2) y : ℂ) • (M.ρ (V y) - 1))) -
        (1 / 2 : ℝ) * (∑ e : Fin 2 × TorusSite m,
          maskAux e V * frobNormSq (∑ y : TorusSite m,
            (torusXKer fam h' m (⟨e.1.1 + 2, by omega⟩, e.2) y : ℂ) • (M.ρ (V y) - 1))) =
        (1 / 2 : ℝ) * ∑ e : Fin 2 × TorusSite m,
          (1 - maskAux e V) * frobNormSq (∑ y : TorusSite m,
            (torusXKer fam h' m (⟨e.1.1 + 2, by omega⟩, e.2) y : ℂ) • (M.ρ (V y) - 1)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun e _ => by ring
    linarith
  refine ⟨hEX_eq, hdef, fun hgood_chords hgood_mask => ?_⟩
  have hdef0 : E_K - E_split = 0 := by
    rw [hdef]
    have h1 : (∑ x : TorusSite m,
        ((if torusEdgeChord M V x (stepX m) ≤ t then (0 : ℝ)
          else (c0 / 2) * torusEdgeChord M V x (stepX m) ^ 2 -
            d0 * t * torusEdgeChord M V x (stepX m)) +
         (if torusEdgeChord M V x (stepY m) ≤ t then (0 : ℝ)
          else (c0 / 2) * torusEdgeChord M V x (stepY m) ^ 2 -
            d0 * t * torusEdgeChord M V x (stepY m)))) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [ite_eq_left (hgood_chords x).1, ite_eq_left (hgood_chords x).2, add_zero]
    have h2 : ∑ e : Fin 2 × TorusSite m,
        (1 - maskAux e V) *
          frobNormSq (∑ y : TorusSite m,
            (torusXKer fam h' m (⟨e.1.1 + 2, by omega⟩, e.2) y : ℂ) • (M.ρ (V y) - 1)) = 0 := by
      refine Finset.sum_eq_zero fun e _ => by rw [hgood_mask e, sub_self, zero_mul]
    rw [h1, h2, mul_zero, add_zero]
  have hEq : E_split = E_K := by linarith
  refine ⟨hEq, fun H hH hV => ?_⟩
  rw [hEq]
  exact all_good_torusK_small_ball_bound M hL fam h' m hH V hV

/-! ### 3. Final Unrooted Site-Hit Bound on the Tagged Union at `B - 2` (`[SharpO4 §5.7–5.8]`) -/

/-- **Final Unrooted Site-Hit Closure on the Tagged Union (`ι_seed ⊕ ι_corr`):**
applying `OldErrorC8AndFilteredReassembly30B.stage1_seeded_to_stage2_site_hit_le` to the tagged
union `V_tag = V_seed.map inl ∪ V_corr.map inr` with unweighted majorants, additive loads, and
free exponent `B - 2` (`B = 64 * d + 1`), turns the Stage-2 rooted bound at exponent `B` directly
into the unrooted site-hit bound at exponent `B - 1` (`= 64 * d`) over all connected seeded
joined components! -/
public theorem final_unrooted_site_hit_of_stage2
    {ι_s ι_c σ : Type*} [DecidableEq ι_s] [DecidableEq ι_c] [DecidableEq σ]
    (V_s : Finset ι_s) (V_c : Finset ι_c)
    (supp_s : ι_s → Finset σ) (supp_c : ι_c → Finset σ)
    (s_s : ι_s → ℝ) (s_c : ι_c → ℝ)
    (m_s : ι_s → ℝ) (m_c : ι_c → ℝ)
    {K B bound : ℝ}
    (hs_s : ∀ i, 0 ≤ s_s i) (hs_c : ∀ i, 0 ≤ s_c i)
    (hcard_s : ∀ i, ((supp_s i).card : ℝ) ≤ K * s_s i)
    (hcard_c : ∀ i, ((supp_c i).card : ℝ) ≤ K * s_c i)
    (hm_s : ∀ i, 0 ≤ m_s i) (hm_c : ∀ i, 0 ≤ m_c i)
    (hstage2_rooted :
      let V_tag : Finset (ι_s ⊕ ι_c) :=
        V_s.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ V_c.map ⟨Sum.inr, Sum.inr_injective⟩
      let supp_tag : ι_s ⊕ ι_c → Finset σ := Sum.elim supp_s supp_c
      let s_tag : ι_s ⊕ ι_c → ℝ := Sum.elim s_s s_c
      let m_tag : ι_s ⊕ ι_c → ℝ := Sum.elim m_s m_c
      let isSeed : ι_s ⊕ ι_c → Bool := Sum.elim (fun _ => true) (fun _ => false)
      ∀ x : σ,
        ∑ i ∈ V_tag.filter (fun i => x ∈ supp_tag i),
          seededConnSubsetWeightSum supp_tag isSeed
            (fun k => m_tag k * Real.exp (B * s_tag k)) V_tag i ≤ bound) :
    let V_tag : Finset (ι_s ⊕ ι_c) :=
      V_s.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ V_c.map ⟨Sum.inr, Sum.inr_injective⟩
    let supp_tag : ι_s ⊕ ι_c → Finset σ := Sum.elim supp_s supp_c
    let s_tag : ι_s ⊕ ι_c → ℝ := Sum.elim s_s s_c
    let m_tag : ι_s ⊕ ι_c → ℝ := Sum.elim m_s m_c
    let isSeed : ι_s ⊕ ι_c → Bool := Sum.elim (fun _ => true) (fun _ => false)
    letI : DecidablePred (fun C : Finset (ι_s ⊕ ι_c) =>
        IsSuppConnected supp_tag C ∧ ∃ j ∈ C, isSeed j = true) := Classical.decPred _
    let V_final : Finset (Finset (ι_s ⊕ ι_c)) :=
      V_tag.powerset.filter fun C => IsSuppConnected supp_tag C ∧ ∃ j ∈ C, isSeed j = true
    (∀ C : Finset (ι_s ⊕ ι_c),
      0 ≤ (∑ i ∈ C, s_tag i) ∧
      0 ≤ (∏ i ∈ C, m_tag i) ∧
      ((C.biUnion supp_tag).card : ℝ) ≤ K * (∑ i ∈ C, s_tag i)) ∧
    (∀ x : σ, ∑ C ∈ V_final.filter (fun C => x ∈ C.biUnion supp_tag),
      (∏ i ∈ C, m_tag i) * Real.exp ((B - 1) * ∑ i ∈ C, s_tag i) ≤ bound) := by
  classical
  intro V_tag supp_tag s_tag m_tag isSeed V_final
  have hs_tag : ∀ u : ι_s ⊕ ι_c, 0 ≤ s_tag u := Sum.rec hs_s hs_c
  have hcard_tag : ∀ u : ι_s ⊕ ι_c, ((supp_tag u).card : ℝ) ≤ K * s_tag u :=
    Sum.rec hcard_s hcard_c
  have hm_tag : ∀ u : ι_s ⊕ ι_c, 0 ≤ m_tag u := Sum.rec hm_s hm_c
  have hB2 : (B - 2) + 2 = B := by ring
  have hB1 : (B - 2) + 1 = B - 1 := by ring
  have h := stage1_seeded_to_stage2_site_hit_le V_tag supp_tag s_tag isSeed m_tag
    (K := K) (B := B - 2) (bound := bound) hs_tag hcard_tag hm_tag
    (by simpa only [hB2] using hstage2_rooted)
  simpa only [hB1] using h

end PCMMassGap
