-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Prod
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.GroupObservationKernel
public import PCMMassGap.Proofs.TorusBlockKernels
public import PCMMassGap.Proofs.TorusZMatchingBridge
public import PCMMassGap.Proofs.CalibrationDrift30B
public import PCMMassGap.Proofs.MultiLayerLaplace30B
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Fixed-Tag Multi-Layer Partition Identity & Axiom-Free Doubled Bare-Torus Matching

Proves the exact fixed-tag partition identity (`v1.tex:1436–1520`) directly for the two-branch
projected + tagged multi-layer action `multiLayerTrueObsAction` and `multiLayerShiftedZ`, with
pure standard axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Simultaneous Left-Translation Invariance (`shiftedMultiLayerExp_mul_left`):**
   - For every fixed deterministic fallback tag array `tags` and every `g : M.G`, simultaneous
     left translation `cfg r x ↦ g * cfg r x` preserves `torusSqChordEnergy`, preserves
     `inObsTube`, and equivariantly translates both `spec.proj (blockMatrixMean ...)` and the
     fallback spin `blk (tags r Y)`, leaving `shiftedMultiLayerExp` strictly invariant.
2. **Unpinning Identity (`multiLayerShiftedZ_eq_unpinned`):**
   - Splitting off the top-origin spin `cfg 0 0` via `MeasurableEquiv.piEquivPiSubtypeProd`,
     bounded measurability of `exp (shiftedMultiLayerExp)`, Fubini, and `productHaar_map_mul_left`
     equates the origin-pinned integral `multiLayerShiftedZ` with the full unpinned `(s + 1)`-layer
     Haar integral `unpinnedMultiLayerShiftedZ`.
3. **Exact Inward Layer Integration (`multiLayerShiftedZ_eq_torusZ_mul_prod_obsZ`):**
   - Integrating out layers `r = 0, 1, ..., s - 1` successively from coarsest to finest using
     `integral_obsWeight_eq_obsZ` independently at each block site `Y` proves the EXACT identity
     `multiLayerShiftedZ M spec m s B_seq tags β = torusZ M (torusDim m L s) β * ∏ r : Fin s, (obsZ M (β + B_seq (s - 1 - r))) ^ ((torusDim m L r)^2)`
     for ALL `β : ℝ`, ALL `(m, s)`, ALL `B_seq`, and ALL deterministic tag arrays `tags`!
   - Corollary `normalizedMultiLayerLogZ_eq_log_torusZ`:
     `normalizedMultiLayerLogZ M spec m s B_seq tags β = Real.log (torusZ M (torusDim m L s) β)`
     identically for all `β : ℝ`.
   - Corollary `weighted_tag_mixture_multiLayerShiftedZ_eq`: summing over all tag arrays with
     block-weight product weights `∏ r, ∏ Y, spec.b_wt (tags r Y)` yields the exact same mass.
4. **Axiom-Free Doubled Bare-Torus `β⁻¹` Expansion & Exact `PT.A_val` Identification
   (`doubled_torusZ_laplace_inv_beta_axiom_free`, `doubled_pinnedTorus_A_val_eq_multilayer_gauss`):**
   - Because `4 * (torusDim m L r)^2 = (torusDim (2 * m) L r)^2`, EVERY `obsZ` normalizer factor
     AND EVERY `B_seq` shift cancels identically BEFORE any asymptotic limit, yielding the exact
     `β⁻¹` expansion of `4 * Real.log (torusZ M (m * L^s) β) - Real.log (torusZ M (2 * m * L^s) β)`
     and the exact identity `4 * PT.A_val (m * L^s) - PT.A_val (2 * m * L^s) = 4 * E_{Q_m}[J₂ - V₄/2] - E_{Q_{2m}}[J₂ - V₄/2]`
     without an outside Laplace input.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 0. Elementary Cast, Chord-Bound & Product-Haar Helpers -/

private def castTorusConfig {M : PCMGroupRep} {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    TorusConfig M n₁ ≃ᵐ TorusConfig M n₂ := by
  subst h; exact MeasurableEquiv.refl _

private lemma castTorusConfig_mp {M : PCMGroupRep} {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (h : n₁ = n₂) :
    MeasurePreserving (castTorusConfig (M := M) h)
      (M.productHaar (TorusSite n₁)) (M.productHaar (TorusSite n₂)) := by
  subst h; exact MeasurePreserving.id _

private lemma torusSqChordEnergy_cast {M : PCMGroupRep} {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (h : n₁ = n₂) (V : TorusConfig M n₁) :
    torusSqChordEnergy M (castTorusConfig h V) = torusSqChordEnergy M V := by
  subst h; rfl

private lemma oneLayerTrueObsAction_cast {M : PCMGroupRep} {L m₁ m₂ n₁ n₂ : ℕ}
    [NeZero m₁] [NeZero m₂] [NeZero n₁] [NeZero n₂]
    (spec : GroupObsSpec M L) (hm : m₁ = m₂) (hn : n₁ = n₂)
    (tag : TorusSite m₂ → Fin L × Fin L)
    (U : TorusConfig M n₁) (V : TorusConfig M m₁) :
    oneLayerTrueObsAction M spec m₂ n₂ tag (castTorusConfig hn U) (castTorusConfig hm V) =
      oneLayerTrueObsAction M spec m₁ n₁ (fun Y => tag (Equiv.cast (by rw [hm]) Y)) U V := by
  subst hm; subst hn; rfl

private lemma torusZ_eq_of_eq (M : PCMGroupRep) {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (h : n₁ = n₂) (β : ℝ) :
    torusZ M n₁ β = torusZ M n₂ β := by
  subst h; rfl

private lemma chordDist_sq_le_four_repDim_ft (M : PCMGroupRep) (u v : M.G) :
    M.chordDist u v ^ 2 ≤ 4 * (M.repDim : ℝ) := by
  have htr_id : ((1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ).trace).re = (M.repDim : ℝ) := by
    simp [Matrix.trace, Matrix.diag]
  have hf_u : frobNormSq (M.ρ u) = (M.repDim : ℝ) := by
    unfold frobNormSq frobInner; rw [M.ρ_unitary u, htr_id]
  have hf_v : frobNormSq (M.ρ v) = (M.repDim : ℝ) := by
    unfold frobNormSq frobInner; rw [M.ρ_unitary v, htr_id]
  have hf_add_nn : 0 ≤ frobNormSq (M.ρ u + M.ρ v) := by
    unfold frobNormSq frobInner
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg ((M.ρ u + M.ρ v) j i).re, sq_nonneg ((M.ρ u + M.ρ v) j i).im]
  have hpara : frobNormSq (M.ρ u - M.ρ v) + frobNormSq (M.ρ u + M.ρ v) =
      2 * frobNormSq (M.ρ u) + 2 * frobNormSq (M.ρ v) := by
    unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Complex.sub_re, Complex.sub_re, Complex.sub_re,
      Complex.add_re, Complex.add_re, Complex.add_re]
    ring
  have hf_nn : 0 ≤ frobNormSq (M.ρ u - M.ρ v) := by
    unfold frobNormSq frobInner
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg ((M.ρ u - M.ρ v) j i).re, sq_nonneg ((M.ρ u - M.ρ v) j i).im]
  unfold PCMGroupRep.chordDist
  rw [Real.sq_sqrt hf_nn]
  linarith

private lemma continuous_frobNormSq_ft {N : ℕ} :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => frobNormSq A) := by
  unfold frobNormSq frobInner
  have hct : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => Aᴴ) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  have htr : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A.trace) := by
    unfold Matrix.trace Matrix.diag
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
  exact Complex.continuous_re.comp (htr.comp (hct.matrix_mul continuous_id))

private lemma continuous_obsWeight_ft (M : PCMGroupRep) (b : ℝ) (u : M.G) :
    Continuous (obsWeight M b u) := by
  unfold obsWeight PCMGroupRep.chordDist
  exact Real.continuous_exp.comp (continuous_const.mul
    ((Real.continuous_sqrt.comp (continuous_frobNormSq_ft.comp
      (M.ρ_continuous.sub continuous_const))).pow 2))

private lemma torusZ_pos_ft (M : PCMGroupRep) (n : ℕ) [NeZero n] (β : ℝ) :
    0 < torusZ M n β := by
  have hcd_le := chordDist_sq_le_four_repDim_ft M
  have hcont_w : Continuous (torusBoltzmannWeight M n β) := by
    have hcont_cd : ∀ (st x : TorusSite n), Continuous (fun V : TorusConfig M n => torusEdgeChord M V x st) := by
      intro st x; unfold torusEdgeChord PCMGroupRep.chordDist
      exact Real.continuous_sqrt.comp (continuous_frobNormSq_ft.comp
        ((M.ρ_continuous.comp (continuous_apply x)).sub (M.ρ_continuous.comp (continuous_apply (x + st)))))
    unfold torusBoltzmannWeight torusSqChordEnergy
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun x _ => ?_))
    exact ((hcont_cd (stepX n) x).pow 2).add ((hcont_cd (stepY n) x).pow 2)
  have hint : Integrable (torusBoltzmannWeight M n β) (M.productHaar (TorusSite n)) :=
    hcont_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let M_lo : ℝ := -(|β| / 2) * ((n : ℝ) ^ 2 * (8 * (M.repDim : ℝ)))
  have hlo : ∀ V : TorusConfig M n, Real.exp M_lo ≤ torusBoltzmannWeight M n β V := by
    intro V
    unfold torusBoltzmannWeight
    refine Real.exp_le_exp.mpr ?_
    have he_nn : 0 ≤ torusSqChordEnergy M V :=
      Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have he_le : torusSqChordEnergy M V ≤ (n : ℝ) ^ 2 * (8 * (M.repDim : ℝ)) := by
      unfold torusSqChordEnergy torusEdgeChord
      calc ∑ x : TorusSite n, _
          ≤ ∑ _x : TorusSite n, (8 * (M.repDim : ℝ)) := Finset.sum_le_sum fun x _ => by
            have ha := hcd_le (V x) (V (x + stepX n))
            have hb := hcd_le (V x) (V (x + stepY n))
            linarith only [ha, hb]
        _ = (n : ℝ) ^ 2 * (8 * (M.repDim : ℝ)) := by simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
    have h1 : -(|β| / 2) ≤ -(β / 2) := by linarith only [le_abs_self β]
    have h2 := mul_le_mul_of_nonneg_right h1 he_nn
    have h3 := mul_le_mul_of_nonneg_left he_le (div_nonneg (abs_nonneg β) (by norm_num : (0 : ℝ) ≤ 2))
    dsimp only [M_lo]; linarith only [h2, h3]
  unfold torusZ
  calc 0 < Real.exp M_lo := Real.exp_pos M_lo
    _ = ∫ _V : TorusConfig M n, Real.exp M_lo ∂(M.productHaar (TorusSite n)) := by simp
    _ ≤ ∫ V : TorusConfig M n, torusBoltzmannWeight M n β V ∂(M.productHaar (TorusSite n)) :=
        integral_mono (integrable_const _) hint hlo

/-- Product integral identity on finite product Haar measure via induction on `Fin n`. -/
private lemma integral_productHaar_fin_prod (M : PCMGroupRep) :
    ∀ (n : ℕ) (f : Fin n → M.G → ℝ), (∀ i, Continuous (f i)) →
      (∫ V : Fin n → M.G, ∏ i : Fin n, f i (V i) ∂(M.productHaar (Fin n))) =
        ∏ i : Fin n, ∫ v : M.G, f i v ∂M.haarProb := by
  intro n
  induction n with
  | zero =>
    intro f _
    simp
  | succ n ih =>
    intro f hf_cont
    let e : (Fin (n + 1) → M.G) ≃ᵐ (M.G × (Fin n → M.G)) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => M.G) 0
    have hmp : MeasurePreserving e (M.productHaar (Fin (n + 1)))
        (M.haarProb.prod (M.productHaar (Fin n))) := by
      unfold PCMGroupRep.productHaar
      exact measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => M.haarProb) 0
    have hcont_prod : Continuous (fun V : Fin (n + 1) → M.G => ∏ i : Fin (n + 1), f i (V i)) :=
      continuous_finsetProd _ fun i _ => (hf_cont i).comp (continuous_apply i)
    have hint_orig : Integrable (fun V : Fin (n + 1) → M.G => ∏ i : Fin (n + 1), f i (V i))
        (M.productHaar (Fin (n + 1))) :=
      hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_p : Integrable (fun p : M.G × (Fin n → M.G) =>
        ∏ i : Fin (n + 1), f i (e.symm p i)) (M.haarProb.prod (M.productHaar (Fin n))) :=
      hmp.symm.integrable_comp_of_integrable hint_orig
    rw [← hmp.symm.integral_comp' (g := fun V => ∏ i : Fin (n + 1), f i (V i)),
      MeasureTheory.integral_prod _ hint_p, Fin.prod_univ_succ]
    have hpt : ∀ (v : M.G) (w : Fin n → M.G),
        (∏ i : Fin (n + 1), f i (e.symm (v, w) i)) =
          f 0 v * ∏ j : Fin n, f j.succ (w j) := by
      intro v w
      rw [Fin.prod_univ_succ]; simp [e]
    simp_rw [hpt, integral_const_mul, integral_mul_const, ih (fun j => f j.succ) (fun j => hf_cont j.succ)]

private lemma integral_productHaar_finset_prod (M : PCMGroupRep)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → M.G → ℝ) (hf_cont : ∀ i, Continuous (f i)) :
    (∫ V : ι → M.G, ∏ i : ι, f i (V i) ∂(M.productHaar ι)) =
      ∏ i : ι, ∫ v : M.G, f i v ∂M.haarProb := by
  let eqv := Fintype.equivFin ι
  let e : (Fin (Fintype.card ι) → M.G) ≃ᵐ (ι → M.G) :=
    { toFun := fun W i => W (eqv i)
      invFun := fun V k => V (eqv.symm k)
      left_inv := fun W => by funext k; simp
      right_inv := fun V => by funext i; simp
      measurable_toFun := Measurable.of_eval fun i => measurable_pi_apply (eqv i)
      measurable_invFun := Measurable.of_eval fun k => measurable_pi_apply (eqv.symm k) }
  have hmp : MeasurePreserving e (M.productHaar (Fin (Fintype.card ι))) (M.productHaar ι) := by
    refine ⟨e.measurable, ?_⟩
    symm; unfold PCMGroupRep.productHaar
    refine Measure.pi_eq fun S hS => ?_
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hS)]
    have hpre : e ⁻¹' Set.univ.pi S = Set.univ.pi (fun k : Fin (Fintype.card ι) => S (eqv.symm k)) := by
      ext W
      simp only [Set.mem_preimage, Set.mem_univ_pi, e]
      exact ⟨fun h k => by simpa using h (eqv.symm k), fun h i => by simpa using h (eqv i)⟩
    rw [hpre, Measure.pi_pi]
    exact (Equiv.prod_comp eqv.symm (fun i => M.haarProb (S i)))
  rw [← hmp.integral_comp' (g := fun V => ∏ i : ι, f i (V i))]
  have hrew : ∀ W : Fin (Fintype.card ι) → M.G,
      (∏ i : ι, f i (e W i)) = ∏ k : Fin (Fintype.card ι), f (eqv.symm k) (W k) := fun W =>
    (Equiv.prod_comp eqv.symm (fun i => f i (e W i))).symm.trans (Finset.prod_congr rfl fun k _ => by simp [e])
  simp_rw [hrew]
  rw [integral_productHaar_fin_prod M (Fintype.card ι) (fun k => f (eqv.symm k)) (fun k => hf_cont _)]
  exact Equiv.prod_comp eqv.symm (fun i => ∫ v : M.G, f i v ∂M.haarProb)

/-! ### 1. Simultaneous Left-Translation Invariance & Bounded Measurability -/

/-- Full unpinned product Haar measure on `(s + 1)`-layer configurations `MultiLayerTorusConfig M m L s`. -/
public noncomputable def unpinnedMultiLayerMeasure (M : PCMGroupRep) (m L : ℕ) [NeZero m] [NeZero L]
    (s : ℕ) : Measure (MultiLayerTorusConfig M m L s) :=
  Measure.pi fun r : Fin (s + 1) => M.productHaar (TorusSite (torusDim m L r.val))

public instance unpinnedMultiLayerMeasure_isProb (M : PCMGroupRep) (m L : ℕ) [NeZero m] [NeZero L]
    (s : ℕ) : IsProbabilityMeasure (unpinnedMultiLayerMeasure M m L s) := by
  unfold unpinnedMultiLayerMeasure
  infer_instance

/-- Unpinned `(s + 1)`-layer shifted partition integral. -/
public noncomputable def unpinnedMultiLayerShiftedZ (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) (B_seq : ℕ → ℝ)
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (β : ℝ) : ℝ :=
  ∫ cfg : MultiLayerTorusConfig M m L s,
    Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags cfg)
    ∂(unpinnedMultiLayerMeasure M m L s)

/-- `oneLayerTrueObsAction` is strictly invariant under simultaneous left translation `g * ·`
on both the fine and coarse torus layers. -/
public lemma oneLayerTrueObsAction_mul_left (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L) (m n : ℕ) [NeZero m] [NeZero n]
    (tag : TorusSite m → Fin L × Fin L) (g : M.G)
    (U : TorusConfig M n) (V : TorusConfig M m) :
    oneLayerTrueObsAction M spec m n tag (fun x => g * U x) (fun Y => g * V Y) =
      oneLayerTrueObsAction M spec m n tag U V := by
  classical
  unfold oneLayerTrueObsAction
  refine Finset.sum_congr rfl fun Y _ => ?_
  let blk := readTorusBlockGen m L n Y U
  let blk' := readTorusBlockGen m L n Y (fun x => g * U x)
  have hblk' : blk' = fun p => effectiveAct (QuotientGroup.mk (g, (1 : M.G))) (blk p) := by
    funext p
    change g * readTorusBlockGen m L n Y U p = g * readTorusBlockGen m L n Y U p * (1 : M.G)⁻¹
    rw [inv_one, mul_one]
  have htube_iff : inObsTube M spec blk' ↔ inObsTube M spec blk := by
    rw [hblk']
    exact inObsTube_effectiveAct M spec (QuotientGroup.mk (g, (1 : M.G))) blk
  by_cases ht : inObsTube M spec blk
  · have ht' : inObsTube M spec blk' := htube_iff.mpr ht
    simp only [blk, blk'] at ht ht' ⊢
    simp only [ht, ht', ↓reduceIte]
    have hmean : blockMatrixMean M spec (readTorusBlockGen m L n Y (fun x => g * U x)) =
        M.ρ g * blockMatrixMean M spec (readTorusBlockGen m L n Y U) * (M.ρ 1)ᴴ := by
      rw [show readTorusBlockGen m L n Y (fun x => g * U x) =
          fun p => effectiveAct (QuotientGroup.mk (g, (1 : M.G))) (readTorusBlockGen m L n Y U p) from hblk']
      exact blockMatrixMean_effectiveAct M spec (QuotientGroup.mk (g, (1 : M.G))) _ (g, 1) rfl
    have hproj : spec.proj (blockMatrixMean M spec (readTorusBlockGen m L n Y (fun x => g * U x))) =
        g * spec.proj (blockMatrixMean M spec (readTorusBlockGen m L n Y U)) := by
      rw [hmean, proj_equivariant_on_tube M spec g 1 _ ht, inv_one, mul_one]
    rw [hproj, chordDist_mul_left]
  · have ht' : ¬ inObsTube M spec blk' := fun h => ht (htube_iff.mp h)
    simp only [blk, blk'] at ht ht' ⊢
    simp only [ht, ht', ↓reduceIte]
    have hfb : readTorusBlockGen m L n Y (fun x => g * U x) (tag Y) =
        g * readTorusBlockGen m L n Y U (tag Y) := rfl
    rw [hfb, chordDist_mul_left]

/-- Simultaneous left-translation invariance of `shiftedMultiLayerExp` for every fixed tag array. -/
public lemma shiftedMultiLayerExp_mul_left (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) (B_seq : ℕ → ℝ)
    (β : ℝ) (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (g : M.G) (cfg : MultiLayerTorusConfig M m L s) :
    shiftedMultiLayerExp M spec m s B_seq β tags (fun r x => g * cfg r x) =
      shiftedMultiLayerExp M spec m s B_seq β tags cfg := by
  unfold shiftedMultiLayerExp
  have hfine : torusSqChordEnergy M (fun x => g * cfg (Fin.last s) x) =
      torusSqChordEnergy M (cfg (Fin.last s)) := by
    unfold torusSqChordEnergy torusEdgeChord
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [chordDist_mul_left, chordDist_mul_left]
  rw [hfine]
  congr 1
  refine Finset.sum_congr rfl fun r _ => by rw [oneLayerTrueObsAction_mul_left]

/-- Measurability of `shiftedMultiLayerExp` on full (unpinned) `MultiLayerTorusConfig`. -/
private lemma measurable_shiftedMultiLayerExp_full (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (B_seq : ℕ → ℝ)
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (β : ℝ) :
    Measurable (fun cfg : MultiLayerTorusConfig M m L s =>
      shiftedMultiLayerExp M spec m s B_seq β tags cfg) := by
  have hcd_cont : Continuous (fun p : M.G × M.G => M.chordDist p.1 p.2) := by
    unfold PCMGroupRep.chordDist
    exact Real.continuous_sqrt.comp (continuous_frobNormSq_ft.comp
      ((M.ρ_continuous.comp continuous_fst).sub (M.ρ_continuous.comp continuous_snd)))
  have hmeas_site : ∀ (r : Fin (s + 1)) (x : TorusSite (torusDim m L r.val)),
      Measurable (fun cfg : MultiLayerTorusConfig M m L s => cfg r x) := fun r x =>
    (measurable_pi_apply x).comp (measurable_pi_apply r)
  unfold shiftedMultiLayerExp
  refine (measurable_const.mul ?_).sub (Finset.measurable_sum _ fun r _ => measurable_const.mul ?_)
  · unfold torusSqChordEnergy torusEdgeChord
    refine Finset.measurable_sum _ fun x _ => Measurable.add ?_ ?_
    · exact (hcd_cont.measurable.comp ((hmeas_site _ _).prodMk (hmeas_site _ _))).pow_const 2
    · exact (hcd_cont.measurable.comp ((hmeas_site _ _).prodMk (hmeas_site _ _))).pow_const 2
  · unfold oneLayerTrueObsAction
    refine Finset.measurable_sum _ fun Y _ => ?_
    have hblk_m : Measurable (fun cfg : MultiLayerTorusConfig M m L s =>
        readTorusBlockGen (torusDim m L r.castSucc.val) L (torusDim m L r.succ.val) Y (cfg r.succ)) :=
      Measurable.of_eval fun p => hmeas_site r.succ _
    have htarget_m : Measurable (fun cfg : MultiLayerTorusConfig M m L s =>
        letI : DecidablePred (inObsTube M spec) := Classical.decPred _
        if inObsTube M spec (readTorusBlockGen (torusDim m L r.castSucc.val) L (torusDim m L r.succ.val) Y (cfg r.succ))
        then spec.proj (blockMatrixMean M spec
          (readTorusBlockGen (torusDim m L r.castSucc.val) L (torusDim m L r.succ.val) Y (cfg r.succ)))
        else readTorusBlockGen (torusDim m L r.castSucc.val) L (torusDim m L r.succ.val) Y (cfg r.succ) (tags r Y)) :=
      Measurable.ite (hblk_m (measurableSet_inObsTube M spec))
        (hproj_meas.comp hblk_m) ((measurable_pi_apply (tags r Y)).comp hblk_m)
    exact (hcd_cont.measurable.comp ((hmeas_site r.castSucc Y).prodMk htarget_m)).pow_const 2

/-- Uniform global upper bound on `shiftedMultiLayerExp` for ANY `β : ℝ`. -/
private lemma shiftedMultiLayerExp_bounded_above (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) (B_seq : ℕ → ℝ)
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (β : ℝ) :
    ∃ C_hi : ℝ, ∀ cfg : MultiLayerTorusConfig M m L s,
      shiftedMultiLayerExp M spec m s B_seq β tags cfg ≤ C_hi := by
  have hcd_le := chordDist_sq_le_four_repDim_ft M
  refine ⟨(|β| / 2) * ((torusDim m L (Fin.last s).val : ℝ) ^ 2 * (8 * (M.repDim : ℝ))) +
      ∑ r : Fin s, (|β + B_seq (s - 1 - r.val)| / 2) *
        ((torusDim m L r.castSucc.val : ℝ) ^ 2 * (4 * (M.repDim : ℝ))), fun cfg => ?_⟩
  unfold shiftedMultiLayerExp
  have h1 : -(β / 2) * torusSqChordEnergy M (cfg (Fin.last s)) ≤
      (|β| / 2) * ((torusDim m L (Fin.last s).val : ℝ) ^ 2 * (8 * (M.repDim : ℝ))) := by
    have he_nn : 0 ≤ torusSqChordEnergy M (cfg (Fin.last s)) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have he_le : torusSqChordEnergy M (cfg (Fin.last s)) ≤
        (torusDim m L (Fin.last s).val : ℝ) ^ 2 * (8 * (M.repDim : ℝ)) := by
      unfold torusSqChordEnergy torusEdgeChord
      calc ∑ x : TorusSite (torusDim m L (Fin.last s).val), _
          ≤ ∑ _x : TorusSite (torusDim m L (Fin.last s).val), (8 * (M.repDim : ℝ)) :=
            Finset.sum_le_sum fun x _ => by
              have ha := hcd_le (cfg (Fin.last s) x) (cfg (Fin.last s) (x + stepX _))
              have hb := hcd_le (cfg (Fin.last s) x) (cfg (Fin.last s) (x + stepY _))
              linarith only [ha, hb]
        _ = (torusDim m L (Fin.last s).val : ℝ) ^ 2 * (8 * (M.repDim : ℝ)) := by
            simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
    have hnb : -(β / 2) ≤ |β| / 2 := by linarith only [neg_le_abs β]
    have h1' := mul_le_mul_of_nonneg_right hnb he_nn
    have h2' := mul_le_mul_of_nonneg_left he_le (div_nonneg (abs_nonneg β) (by norm_num : (0 : ℝ) ≤ 2))
    linarith only [h1', h2']
  have h2 : -(∑ r : Fin s, ((β + B_seq (s - 1 - r.val)) / 2) *
        oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
          (tags r) (cfg r.succ) (cfg r.castSucc)) ≤
      ∑ r : Fin s, (|β + B_seq (s - 1 - r.val)| / 2) *
        ((torusDim m L r.castSucc.val : ℝ) ^ 2 * (4 * (M.repDim : ℝ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    have ha_nn : 0 ≤ oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
        (tags r) (cfg r.succ) (cfg r.castSucc) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have ha_le : oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
        (tags r) (cfg r.succ) (cfg r.castSucc) ≤
        (torusDim m L r.castSucc.val : ℝ) ^ 2 * (4 * (M.repDim : ℝ)) := by
      unfold oneLayerTrueObsAction
      calc ∑ Y : TorusSite (torusDim m L r.castSucc.val), _
          ≤ ∑ _Y : TorusSite (torusDim m L r.castSucc.val), (4 * (M.repDim : ℝ)) :=
            Finset.sum_le_sum fun Y _ => hcd_le _ _
        _ = (torusDim m L r.castSucc.val : ℝ) ^ 2 * (4 * (M.repDim : ℝ)) := by
            simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
    have hnb : -((β + B_seq (s - 1 - r.val)) / 2) ≤ |β + B_seq (s - 1 - r.val)| / 2 := by
      linarith only [neg_le_abs (β + B_seq (s - 1 - r.val))]
    have h1' := mul_le_mul_of_nonneg_right hnb ha_nn
    have h2' := mul_le_mul_of_nonneg_left ha_le
      (div_nonneg (abs_nonneg (β + B_seq (s - 1 - r.val))) (by norm_num : (0 : ℝ) ≤ 2))
    linarith only [h1', h2']
  linarith only [h1, h2]

/-! ### 2. Exact Unpinning Identity: `multiLayerShiftedZ = unpinnedMultiLayerShiftedZ` -/

private lemma productHaar_map_mul_left_ft (M : PCMGroupRep) (ι : Type*) [Fintype ι] (g : M.G) :
    Measure.map (fun (V : ι → M.G) (x : ι) => g * V x) (M.productHaar ι) = M.productHaar ι := by
  unfold PCMGroupRep.productHaar
  have hmeas_L : Measurable (fun (V : ι → M.G) (x : ι) => g * V x) :=
    Measurable.of_eval fun x => (measurable_const_mul g).comp (measurable_pi_apply x)
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas_L (MeasurableSet.univ_pi hs)]
  have hpre : (fun (V : ι → M.G) (x : ι) => g * V x) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun x => (fun v : M.G => g * v) ⁻¹' s x) := by
    ext V; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun x _ => ?_
  have hmap : Measure.map (fun v : M.G => g * v) M.haarProb = M.haarProb :=
    MeasureTheory.map_mul_left_eq_self M.haarProb g
  have h1 := congrArg (fun ν : Measure M.G => ν (s x)) hmap
  rwa [Measure.map_apply (measurable_const_mul g) (hs x)] at h1

/-- Exact unpinning identity (`v1.tex:1441`): for every fixed tag array `tags` and EVERY `β : ℝ`,
the top-origin-pinned integral `multiLayerShiftedZ` equals the full unpinned `(s + 1)`-layer Haar
integral `unpinnedMultiLayerShiftedZ`. -/
public theorem multiLayerShiftedZ_eq_unpinned (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (B_seq : ℕ → ℝ)
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (β : ℝ) :
    multiLayerShiftedZ M spec m s B_seq tags β =
      unpinnedMultiLayerShiftedZ M spec m s B_seq tags β := by
  classical
  let eCurry : (MultiLayerSite m L s → M.G) ≃ᵐ MultiLayerTorusConfig M m L s :=
    { toFun := fun f r x => f ⟨r, x⟩
      invFun := fun cfg p => cfg p.1 p.2
      left_inv := fun f => by funext ⟨r, x⟩; rfl
      right_inv := fun cfg => by funext r x; rfl
      measurable_toFun := Measurable.of_eval fun r => Measurable.of_eval fun x =>
        measurable_pi_apply (⟨r, x⟩ : MultiLayerSite m L s)
      measurable_invFun := Measurable.of_eval fun p =>
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1) }
  have hmp_curry : MeasurePreserving eCurry
      (M.productHaar (MultiLayerSite m L s)) (unpinnedMultiLayerMeasure M m L s) := by
    refine ⟨eCurry.measurable, ?_⟩
    have hsymm : Measure.map eCurry.symm (unpinnedMultiLayerMeasure M m L s) =
        M.productHaar (MultiLayerSite m L s) := by
      symm
      unfold PCMGroupRep.productHaar
      refine Measure.pi_eq fun T hT => ?_
      rw [Measure.map_apply eCurry.symm.measurable (MeasurableSet.univ_pi hT)]
      have hpre : eCurry.symm ⁻¹' Set.univ.pi T =
          Set.univ.pi (fun r : Fin (s + 1) =>
            Set.univ.pi (fun x : TorusSite (torusDim m L r.val) => T ⟨r, x⟩)) := by
        ext cfg
        exact ⟨fun h r _ x _ => h ⟨r, x⟩ (Set.mem_univ _),
               fun h ⟨r, x⟩ _ => h r (Set.mem_univ r) x (Set.mem_univ x)⟩
      rw [hpre, unpinnedMultiLayerMeasure, Measure.pi_pi]
      simp_rw [PCMGroupRep.productHaar, Measure.pi_pi]
      exact (Fintype.prod_sigma (fun p : MultiLayerSite m L s => M.haarProb (T p))).symm
    rw [← hsymm, Measure.map_map eCurry.measurable eCurry.symm.measurable]
    have hid : eCurry ∘ eCurry.symm = id := funext eCurry.right_inv
    rw [hid, Measure.map_id]
  let P : MultiLayerSite m L s → Prop := fun p => p.1 = 0 ∧ p.2 = 0
  let eSplit : (MultiLayerSite m L s → M.G) ≃ᵐ
      (({p : MultiLayerSite m L s // P p} → M.G) × (MultiLayerUnpinnedSite m L s → M.G)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : MultiLayerSite m L s => M.G) P
  have hmp_split : MeasurePreserving eSplit
      (M.productHaar (MultiLayerSite m L s))
      ((M.productHaar {p : MultiLayerSite m L s // P p}).prod
        (M.productHaar (MultiLayerUnpinnedSite m L s))) := by
    unfold PCMGroupRep.productHaar
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : MultiLayerSite m L s => M.haarProb) P
  let w : MultiLayerTorusConfig M m L s → ℝ := fun cfg =>
    Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags cfg)
  have hw_meas : Measurable w :=
    Real.continuous_exp.measurable.comp
      (measurable_shiftedMultiLayerExp_full M spec m s hproj_meas B_seq tags β)
  obtain ⟨C_hi, hChi⟩ := shiftedMultiLayerExp_bounded_above M spec m s B_seq tags β
  have hw_int : Integrable w (unpinnedMultiLayerMeasure M m L s) :=
    (integrable_const (Real.exp C_hi)).mono' hw_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun cfg => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (hChi cfg))
  have hmp_tot : MeasurePreserving (eSplit.symm.trans eCurry)
      ((M.productHaar {p : MultiLayerSite m L s // P p}).prod
        (M.productHaar (MultiLayerUnpinnedSite m L s)))
      (unpinnedMultiLayerMeasure M m L s) :=
    hmp_curry.comp hmp_split.symm
  have hint_prod : Integrable (fun q => w (eCurry (eSplit.symm q)))
      ((M.productHaar {p : MultiLayerSite m L s // P p}).prod
        (M.productHaar (MultiLayerUnpinnedSite m L s))) :=
    hmp_tot.integrable_comp_of_integrable hw_int
  symm
  unfold unpinnedMultiLayerShiftedZ
  change ∫ cfg, w cfg ∂(unpinnedMultiLayerMeasure M m L s) = _
  rw [← hmp_tot.integral_comp' (g := w)]
  change ∫ q, w (eCurry (eSplit.symm q)) ∂_ = _
  rw [MeasureTheory.integral_prod _ hint_prod]
  have hinner : ∀ p₀ : {p : MultiLayerSite m L s // P p} → M.G,
      ∫ cfg_unp : MultiLayerUnpinnedSite m L s → M.G,
        w (eCurry (eSplit.symm (p₀, cfg_unp)))
        ∂(M.productHaar (MultiLayerUnpinnedSite m L s)) =
      multiLayerShiftedZ M spec m s B_seq tags β := by
    intro p₀
    let g₀ : M.G := p₀ ⟨⟨0, 0⟩, ⟨rfl, rfl⟩⟩
    let Lmul : (MultiLayerUnpinnedSite m L s → M.G) → (MultiLayerUnpinnedSite m L s → M.G) :=
      fun cfg_unp p => g₀ * cfg_unp p
    have hLmul_mp : MeasurePreserving Lmul
        (M.productHaar (MultiLayerUnpinnedSite m L s))
        (M.productHaar (MultiLayerUnpinnedSite m L s)) :=
      ⟨Measurable.of_eval fun p => (measurable_const_mul g₀).comp (measurable_pi_apply p),
        productHaar_map_mul_left_ft M (MultiLayerUnpinnedSite m L s) g₀⟩
    have hLmul_me : MeasurableEmbedding Lmul := by
      let eqv : (MultiLayerUnpinnedSite m L s → M.G) ≃ᵐ (MultiLayerUnpinnedSite m L s → M.G) :=
        { toFun := Lmul
          invFun := fun cfg_unp p => g₀⁻¹ * cfg_unp p
          left_inv := fun cfg_unp => funext fun p => by simp [Lmul]
          right_inv := fun cfg_unp => funext fun p => by simp [Lmul]
          measurable_toFun :=
            Measurable.of_eval fun p => (measurable_const_mul g₀).comp (measurable_pi_apply p)
          measurable_invFun :=
            Measurable.of_eval fun p => (measurable_const_mul g₀⁻¹).comp (measurable_pi_apply p) }
      exact eqv.measurableEmbedding
    rw [← hLmul_mp.integral_comp hLmul_me (fun cfg_unp => w (eCurry (eSplit.symm (p₀, cfg_unp))))]
    unfold multiLayerShiftedZ
    refine integral_congr_ae (Filter.Eventually.of_forall fun cfg_unp => ?_)
    have hcfg : eCurry (eSplit.symm (p₀, Lmul cfg_unp)) =
        fun r x => g₀ * extendPinnedGroup cfg_unp r x := by
      funext r x
      dsimp only [eCurry, eSplit, Lmul, extendPinnedGroup, MeasurableEquiv.piEquivPiSubtypeProd]
      by_cases h : r = 0 ∧ x = 0
      · rcases h with ⟨rfl, rfl⟩
        simp [P, g₀, Equiv.piEquivPiSubtypeProd_symm_apply]
        split_ifs <;> simp_all
      · simp [P, h, Equiv.piEquivPiSubtypeProd_symm_apply]
    dsimp only [w]
    rw [hcfg, shiftedMultiLayerExp_mul_left]
  simp_rw [hinner]
  simp

/-! ### 3. Exact Inward Layer Integration: `multiLayerShiftedZ = torusZ * ∏ obsZ^(n_r^2)` -/

private lemma torusDim_succ_eq_mul_left (m L k : ℕ) :
    torusDim m L (k + 1) = torusDim (m * L) L k := by
  induction k with
  | zero => simp [torusDim]
  | succ k ih =>
    change torusDim m L (k + 1) * L = torusDim (m * L) L k * L
    rw [ih]

private lemma torusDim_eq_mul_pow_ft (m L k : ℕ) :
    torusDim m L k = m * L ^ k := by
  induction k with
  | zero => simp [torusDim]
  | succ k ih => simp only [torusDim, pow_succ]; rw [ih]; ring

/-- Exact inward layer-by-layer integration of `unpinnedMultiLayerShiftedZ` (induction on depth `s`). -/
public theorem unpinnedMultiLayerShiftedZ_eq_torusZ_mul_prod_obsZ
    (M : PCMGroupRep) {L : ℕ} [NeZero L] (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (B_seq : ℕ → ℝ) (β : ℝ) :
    ∀ (s : ℕ) (m : ℕ) [NeZero m]
      (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L),
      unpinnedMultiLayerShiftedZ M spec m s B_seq tags β =
        torusZ M (torusDim m L s) β *
          ∏ r : Fin s, (obsZ M (β + B_seq (s - 1 - r.val))) ^ ((torusDim m L r.castSucc.val) ^ 2) := by
  intro s
  induction s with
  | zero =>
    intro m _ tags
    let e0 : TorusConfig M m ≃ᵐ MultiLayerTorusConfig M m L 0 :=
      { toFun := fun V r => Fin.cases V (fun i => i.elim0) r
        invFun := fun cfg => cfg 0
        left_inv := fun _ => rfl
        right_inv := fun cfg => by
          funext r
          refine Fin.cases rfl (fun i => i.elim0) r
        measurable_toFun := Measurable.of_eval fun r =>
          Fin.cases measurable_id (fun i => i.elim0) r
        measurable_invFun := measurable_pi_apply 0 }
    have hmp0 : MeasurePreserving e0 (M.productHaar (TorusSite m))
        (unpinnedMultiLayerMeasure M m L 0) := by
      refine ⟨e0.measurable, ?_⟩
      symm; unfold unpinnedMultiLayerMeasure
      refine Measure.pi_eq fun S hS => ?_
      rw [Measure.map_apply e0.measurable (MeasurableSet.univ_pi hS)]
      have hpre : e0 ⁻¹' Set.univ.pi S = S 0 := by
        ext V
        constructor
        · intro h; exact h 0 (Set.mem_univ 0)
        · intro h r _; refine Fin.cases h (fun i => i.elim0) r
      rw [hpre, Fin.prod_univ_one]; rfl
    unfold unpinnedMultiLayerShiftedZ
    rw [← hmp0.integral_comp' (g := fun cfg => Real.exp (shiftedMultiLayerExp M spec m 0 B_seq β tags cfg))]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    unfold torusZ torusBoltzmannWeight shiftedMultiLayerExp
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    dsimp only
    have he00 : e0 V (Fin.last 0) = V := rfl
    rw [he00]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  | succ s ih =>
    intro m _ tags
    have : NeZero (m * L) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne L)⟩
    have hdim_succ : ∀ r : Fin (s + 1), torusDim (m * L) L r.val = torusDim m L r.succ.val :=
      fun r => (torusDim_succ_eq_mul_left m L r.val).symm
    let castLayer : ∀ r : Fin (s + 1),
        TorusConfig M (torusDim (m * L) L r.val) ≃ᵐ TorusConfig M (torusDim m L r.succ.val) :=
      fun r => castTorusConfig (hdim_succ r)
    let eStep : (TorusConfig M m × MultiLayerTorusConfig M (m * L) L s) ≃ᵐ
        MultiLayerTorusConfig M m L (s + 1) :=
      { toFun := fun p r => Fin.cases p.1 (fun r' => castLayer r' (p.2 r')) r
        invFun := fun cfg => (cfg 0, fun r' => (castLayer r').symm (cfg r'.succ))
        left_inv := fun ⟨V₀, cfg'⟩ => by
          ext : 1
          · rfl
          · funext r'
            exact (castLayer r').symm_apply_apply (cfg' r')
        right_inv := fun cfg => by
          funext r
          refine Fin.cases rfl (fun r' => (castLayer r').apply_symm_apply (cfg r'.succ)) r
        measurable_toFun := Measurable.of_eval fun r =>
          Fin.cases measurable_fst (fun r' => (castLayer r').measurable.comp
            ((measurable_pi_apply r').comp measurable_snd)) r
        measurable_invFun := (measurable_pi_apply 0).prodMk
          (Measurable.of_eval fun r' => (castLayer r').symm.measurable.comp
            (measurable_pi_apply r'.succ)) }
    have hmp_cast : ∀ r : Fin (s + 1),
        MeasurePreserving (castLayer r)
          (M.productHaar (TorusSite (torusDim (m * L) L r.val)))
          (M.productHaar (TorusSite (torusDim m L r.succ.val))) :=
      fun r => castTorusConfig_mp (hdim_succ r)
    have hmp_step : MeasurePreserving eStep
        ((M.productHaar (TorusSite m)).prod (unpinnedMultiLayerMeasure M (m * L) L s))
        (unpinnedMultiLayerMeasure M m L (s + 1)) := by
      refine ⟨eStep.measurable, ?_⟩
      symm
      change Measure.pi (fun r : Fin (s + 2) => M.productHaar (TorusSite (torusDim m L r.val))) = _
      refine Measure.pi_eq fun S hS => ?_
      rw [Measure.map_apply eStep.measurable (MeasurableSet.univ_pi hS)]
      let S0 : Set (TorusConfig M m) := S 0
      let Srest : Set (MultiLayerTorusConfig M (m * L) L s) :=
        Set.univ.pi (fun r' : Fin (s + 1) => (castLayer r') ⁻¹' S r'.succ)
      have hpre : eStep ⁻¹' Set.univ.pi S = S0 ×ˢ Srest := by
        ext ⟨V₀, cfg'⟩
        constructor
        · intro h
          refine ⟨h 0 (Set.mem_univ 0), fun r' _ => h r'.succ (Set.mem_univ r'.succ)⟩
        · rintro ⟨h0, h1⟩ r _
          refine Fin.cases h0 (fun r' => h1 r' (Set.mem_univ r')) r
      rw [hpre, Measure.prod_prod, Fin.prod_univ_succ]
      congr 1
      dsimp only [Srest]
      unfold unpinnedMultiLayerMeasure
      rw [Measure.pi_pi]
      refine Finset.prod_congr rfl fun r' _ => ?_
      have h1 := congrArg (fun ν => ν (S r'.succ)) (hmp_cast r').map_eq
      rwa [Measure.map_apply (castLayer r').measurable (hS r'.succ)] at h1
    let tags' : ∀ r : Fin s, TorusSite (torusDim (m * L) L r.castSucc.val) → Fin L × Fin L :=
      fun r Y => tags r.succ (Equiv.cast (by rw [hdim_succ r.castSucc]; rfl) Y)
    have hexp_split : ∀ (V₀ : TorusConfig M m) (cfg' : MultiLayerTorusConfig M (m * L) L s),
        shiftedMultiLayerExp M spec m (s + 1) B_seq β tags (eStep (V₀, cfg')) =
          -((β + B_seq s) / 2) *
            oneLayerTrueObsAction M spec m (torusDim m L 1) (tags 0) (castLayer 0 (cfg' 0)) V₀ +
          shiftedMultiLayerExp M spec (m * L) s B_seq β tags' cfg' := by
      intro V₀ cfg'
      unfold shiftedMultiLayerExp
      rw [Fin.sum_univ_succ]
      have hfine_eq : torusSqChordEnergy M (eStep (V₀, cfg') (Fin.last (s + 1))) =
          torusSqChordEnergy M (cfg' (Fin.last s)) := by
        have hl : Fin.last (s + 1) = (Fin.last s).succ := rfl
        rw [hl]
        exact torusSqChordEnergy_cast (hdim_succ (Fin.last s)) (cfg' (Fin.last s))
      have h0_val : oneLayerTrueObsAction M spec (torusDim m L (0 : Fin (s + 1)).castSucc.val)
            (torusDim m L (0 : Fin (s + 1)).succ.val) (tags 0)
            (eStep (V₀, cfg') (0 : Fin (s + 1)).succ) (eStep (V₀, cfg') (0 : Fin (s + 1)).castSucc) =
          oneLayerTrueObsAction M spec m (torusDim m L 1) (tags 0) (castLayer 0 (cfg' 0)) V₀ := rfl
      have htail_eq : ∀ r : Fin s,
          ((β + B_seq (s + 1 - 1 - r.succ.val)) / 2) *
            oneLayerTrueObsAction M spec (torusDim m L r.succ.castSucc.val) (torusDim m L r.succ.succ.val)
              (tags r.succ) (eStep (V₀, cfg') r.succ.succ) (eStep (V₀, cfg') r.succ.castSucc) =
          ((β + B_seq (s - 1 - r.val)) / 2) *
            oneLayerTrueObsAction M spec (torusDim (m * L) L r.castSucc.val) (torusDim (m * L) L r.succ.val)
              (tags' r) (cfg' r.succ) (cfg' r.castSucc) := by
        intro r
        have hidx : s + 1 - 1 - r.succ.val = s - 1 - r.val := by simp [Fin.val_succ]; omega
        rw [hidx]; congr 1
        exact oneLayerTrueObsAction_cast spec (hdim_succ r.castSucc) (hdim_succ r.succ)
          (tags r.succ) (cfg' r.succ) (cfg' r.castSucc)
      rw [hfine_eq, h0_val]
      simp_rw [htail_eq]
      have h0 : s + 1 - 1 - (0 : Fin (s + 1)).val = s := by simp
      rw [h0]; ring
    let w : MultiLayerTorusConfig M m L (s + 1) → ℝ := fun cfg =>
      Real.exp (shiftedMultiLayerExp M spec m (s + 1) B_seq β tags cfg)
    have hw_meas : Measurable w :=
      Real.continuous_exp.measurable.comp
        (measurable_shiftedMultiLayerExp_full M spec m (s + 1) hproj_meas B_seq tags β)
    obtain ⟨C_hi, hChi⟩ := shiftedMultiLayerExp_bounded_above M spec m (s + 1) B_seq tags β
    have hw_int : Integrable w (unpinnedMultiLayerMeasure M m L (s + 1)) :=
      (integrable_const (Real.exp C_hi)).mono' hw_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun cfg => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (hChi cfg))
    have hint_prod : Integrable (fun p => w (eStep p))
        ((M.productHaar (TorusSite m)).prod (unpinnedMultiLayerMeasure M (m * L) L s)) :=
      hmp_step.integrable_comp_of_integrable hw_int
    unfold unpinnedMultiLayerShiftedZ
    change ∫ cfg, w cfg ∂(unpinnedMultiLayerMeasure M m L (s + 1)) = _
    rw [← hmp_step.integral_comp' (g := w), MeasureTheory.integral_prod_symm _ hint_prod]
    have hinner : ∀ cfg' : MultiLayerTorusConfig M (m * L) L s,
        (∫ V₀ : TorusConfig M m, w (eStep (V₀, cfg')) ∂(M.productHaar (TorusSite m))) =
          Real.exp (shiftedMultiLayerExp M spec (m * L) s B_seq β tags' cfg') *
            (obsZ M (β + B_seq s)) ^ (m ^ 2) := by
      intro cfg'
      let target : TorusSite m → M.G := fun Y =>
        letI : DecidablePred (inObsTube M spec) := Classical.decPred _
        let blk := readTorusBlockGen m L (torusDim m L 1) Y (castLayer 0 (cfg' 0))
        if inObsTube M spec blk then spec.proj (blockMatrixMean M spec blk)
        else blk (tags 0 Y)
      have hpt : ∀ V₀ : TorusConfig M m,
          w (eStep (V₀, cfg')) =
            Real.exp (shiftedMultiLayerExp M spec (m * L) s B_seq β tags' cfg') *
              ∏ Y : TorusSite m, obsWeight M (β + B_seq s) (target Y) (V₀ Y) := by
        intro V₀
        dsimp only [w]
        rw [hexp_split V₀ cfg', Real.exp_add, mul_comm]
        congr 1
        unfold oneLayerTrueObsAction obsWeight
        rw [Finset.mul_sum, Real.exp_sum]
      simp_rw [hpt]
      rw [integral_const_mul]
      congr 1
      rw [integral_productHaar_finset_prod M (fun Y v => obsWeight M (β + B_seq s) (target Y) v)
        (fun Y => continuous_obsWeight_ft M (β + B_seq s) (target Y))]
      simp_rw [integral_obsWeight_eq_obsZ]
      simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
    simp_rw [hinner]
    rw [integral_mul_const]
    have hrec : ∫ cfg', Real.exp (shiftedMultiLayerExp M spec (m * L) s B_seq β tags' cfg')
        ∂(unpinnedMultiLayerMeasure M (m * L) L s) =
        unpinnedMultiLayerShiftedZ M spec (m * L) s B_seq tags' β := rfl
    rw [hrec, ih (m * L) tags', Fin.prod_univ_succ]
    rw [torusZ_eq_of_eq M (torusDim_succ_eq_mul_left m L s).symm β]
    have hprod_tail :
        (∏ r : Fin s, (obsZ M (β + B_seq (s - 1 - r.val))) ^ ((torusDim (m * L) L r.castSucc.val) ^ 2)) =
        ∏ r : Fin s, (obsZ M (β + B_seq (s + 1 - 1 - r.succ.val))) ^ ((torusDim m L r.succ.castSucc.val) ^ 2) := by
      refine Finset.prod_congr rfl fun r _ => ?_
      have h1 : s + 1 - 1 - r.succ.val = s - 1 - r.val := by simp [Fin.val_succ]; omega
      have h2 : torusDim m L r.succ.castSucc.val = torusDim (m * L) L r.castSucc.val := by
        change torusDim m L (r.val + 1) = torusDim (m * L) L r.val
        exact torusDim_succ_eq_mul_left m L r.val
      rw [h1, h2]
    rw [hprod_tail]
    have h0_idx : s + 1 - 1 - (0 : Fin (s + 1)).val = s := by simp
    have h0_dim : torusDim m L (0 : Fin (s + 1)).castSucc.val = m := rfl
    rw [h0_idx, h0_dim]; ring

/-- **Exact Fixed-Tag Multi-Layer Partition Identity (`v1.tex:1436–1490`):**
for EVERY eligible model `M`, `spec`, `(m, s)`, `B_seq`, deterministic fallback tag array `tags`,
and `β : ℝ`:
`multiLayerShiftedZ M spec m s B_seq tags β = torusZ M (torusDim m L s) β * ∏ r : Fin s, (obsZ M (β + B_seq (s - 1 - r))) ^ ((torusDim m L r)^2)`. -/
public theorem multiLayerShiftedZ_eq_torusZ_mul_prod_obsZ
    (M : PCMGroupRep) {L : ℕ} [NeZero L] (spec : GroupObsSpec M L)
    (m : ℕ) [NeZero m] (s : ℕ)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (B_seq : ℕ → ℝ)
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (β : ℝ) :
    multiLayerShiftedZ M spec m s B_seq tags β =
      torusZ M (torusDim m L s) β *
        ∏ r : Fin s, (obsZ M (β + B_seq (s - 1 - r.val))) ^ ((torusDim m L r.castSucc.val) ^ 2) := by
  rw [multiLayerShiftedZ_eq_unpinned M spec m s hproj_meas B_seq tags β]
  exact unpinnedMultiLayerShiftedZ_eq_torusZ_mul_prod_obsZ M spec hproj_meas B_seq β s m tags

/-- Exact log-normalizer identity: `normalizedMultiLayerLogZ M spec m s B_seq tags β` equals
`Real.log (torusZ M (torusDim m L s) β)` identically for ALL `β : ℝ`, ALL `B_seq`, and ALL `tags`! -/
public theorem normalizedMultiLayerLogZ_eq_log_torusZ
    (M : PCMGroupRep) {L : ℕ} [NeZero L] (spec : GroupObsSpec M L)
    (m : ℕ) [NeZero m] (s : ℕ)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (B_seq : ℕ → ℝ)
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (β : ℝ) :
    normalizedMultiLayerLogZ M spec m s B_seq tags β =
      Real.log (torusZ M (torusDim m L s) β) := by
  unfold normalizedMultiLayerLogZ
  rw [multiLayerShiftedZ_eq_torusZ_mul_prod_obsZ M spec m s hproj_meas B_seq tags β]
  have htz_pos : 0 < torusZ M (torusDim m L s) β := torusZ_pos_ft M (torusDim m L s) β
  have hprod_pos : 0 < ∏ r : Fin s, (obsZ M (β + B_seq (s - 1 - r.val))) ^ ((torusDim m L r.castSucc.val) ^ 2) :=
    Finset.prod_pos fun r _ => pow_pos (obsZ_pos M _) _
  rw [Real.log_mul htz_pos.ne' hprod_pos.ne',
    Real.log_prod (fun r _ => (pow_pos (obsZ_pos M _) _).ne')]
  simp_rw [Real.log_pow, Nat.cast_pow]
  ring

/-- Weighted random-tag mixture partition identity: summing `multiLayerShiftedZ` over all tag
arrays `tags` with total block-weight `∏ r, ∏ Y, spec.b_wt (tags r Y)` yields the exact same
`torusZ * ∏ obsZ^(n_r^2)` mass! -/
public theorem weighted_tag_mixture_multiLayerShiftedZ_eq
    (M : PCMGroupRep) {L : ℕ} [NeZero L] (spec : GroupObsSpec M L)
    (m : ℕ) [NeZero m] (s : ℕ)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (B_seq : ℕ → ℝ) (β : ℝ) :
    (∑ tags : (∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L),
      (∏ r : Fin s, ∏ Y : TorusSite (torusDim m L r.castSucc.val), spec.b_wt (tags r Y)) *
        multiLayerShiftedZ M spec m s B_seq tags β) =
      torusZ M (torusDim m L s) β *
        ∏ r : Fin s, (obsZ M (β + B_seq (s - 1 - r.val))) ^ ((torusDim m L r.castSucc.val) ^ 2) := by
  simp_rw [multiLayerShiftedZ_eq_torusZ_mul_prod_obsZ M spec m s hproj_meas B_seq _ β]
  rw [← Finset.sum_mul]
  have hwt_sum :
      (∑ tags : (∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L),
        ∏ r : Fin s, ∏ Y : TorusSite (torusDim m L r.castSucc.val), spec.b_wt (tags r Y)) = 1 := by
    rw [← Fintype.prod_sum (fun (r : Fin s) (t : TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L) =>
      ∏ Y : TorusSite (torusDim m L r.castSucc.val), spec.b_wt (t Y))]
    refine Finset.prod_eq_one fun r _ => ?_
    rw [← Fintype.prod_sum (fun (_Y : TorusSite (torusDim m L r.castSucc.val)) (p : Fin L × Fin L) => spec.b_wt p)]
    exact Finset.prod_eq_one fun _ _ => spec.hb_sum
  rw [hwt_sum, one_mul]

/-! ### 4. Axiom-Free Doubled Bare-Torus `β⁻¹` Expansion & Exact `PT.A_val` Identification -/

/-- **Axiom-Free Doubled Bare-Torus `β⁻¹` Expansion (`v1.tex:1490–1520`):**
combining `multiLayerShiftedZ_eq_torusZ_mul_prod_obsZ` with `multilayer_true_projected_laplace_inv_beta`
proves directly — with **no Laplace input** and **ZERO `obsZ` asymptotic** — that for ANY
eligible `M`, `spec`, `(m, s)`, and ANY fixed deterministic tag arrays `tags_m, tags_2m`:
`4 * Real.log (torusZ M (torusDim m L s) β) - Real.log (torusZ M (torusDim (2 * m) L s) β)`
has exact `log β` coefficient `+(3 * M.dim / 2)` and exact `β⁻¹` coefficient
`4 * E_{γ_{Q_m}}[J₂ - (1/2) V₄] - E_{γ_{Q_{2m}}}[J₂ - (1/2) V₄]`! -/
public theorem doubled_torusZ_laplace_inv_beta_axiom_free
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {L : ℕ} [NeZero L] (spec : GroupObsSpec M L)
    (m : ℕ) [NeZero m] (s : ℕ)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (B_seq : ℕ → ℝ)
    (tags_m : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (tags_2m : ∀ r : Fin s, TorusSite (torusDim (2 * m) L r.castSucc.val) → Fin L × Fin L)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    {Dm D2m : ℕ}
    (eIdx_m : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin Dm)
    (eIdx_2m : MultiLayerUnpinnedSite (2 * m) L s × Fin M.dim ≃ Fin D2m) :
    let Qm := multiLayerFullMatrix spec m s eIdx_m
    let Q2m := multiLayerFullMatrix spec (2 * m) s eIdx_2m
    let Xm : (Fin Dm → ℝ) → ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) →
        Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx_m (p, a))) r x : ℂ) • T a
    let X2m : (Fin D2m → ℝ) → ∀ r : Fin (s + 1), TorusSite (torusDim (2 * m) L r.val) →
        Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx_2m (p, a))) r x : ℂ) • T a
    let J2m : (Fin Dm → ℝ) → ℝ := fun z => -(M.cG / 24) * ∑ i : Fin Dm, z i ^ 2
    let J22m : (Fin D2m → ℝ) → ℝ := fun z => -(M.cG / 24) * ∑ i : Fin D2m, z i ^ 2
    let V4m : (Fin Dm → ℝ) → ℝ := fun z => multiLayerQuarticPoly M spec m s (Xm z)
    let V42m : (Fin D2m → ℝ) → ℝ := fun z => multiLayerQuarticPoly M spec (2 * m) s (X2m z)
    ∃ c_dbl : ℝ,
      ∀ ε > 0, ∃ β₀ : ℝ, 8 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
        |β * ((4 * Real.log (torusZ M (torusDim m L s) β) -
                Real.log (torusZ M (torusDim (2 * m) L s) β)) -
              (c_dbl + (3 * (M.dim : ℝ) / 2) * Real.log β)) -
          (4 * ((∫ z, J2m z ∂(centeredGaussProb Qm)) - (1 / 2 : ℝ) * (∫ z, V4m z ∂(centeredGaussProb Qm))) -
            ((∫ z, J22m z ∂(centeredGaussProb Q2m)) - (1 / 2 : ℝ) * (∫ z, V42m z ∂(centeredGaussProb Q2m))))| < ε := by
  intro Qm Q2m Xm X2m J2m J22m V4m V42m
  obtain ⟨c_m, hm⟩ := multilayer_true_projected_laplace_inv_beta M hM spec m s hproj_meas
    B_seq tags_m T hskew horth hexp hspan hclosed eIdx_m
  obtain ⟨c_2m, h2m⟩ := multilayer_true_projected_laplace_inv_beta M hM spec (2 * m) s hproj_meas
    B_seq tags_2m T hskew horth hexp hspan hclosed eIdx_2m
  have hdim_2m : ∀ k : ℕ, (torusDim (2 * m) L k : ℝ) = 2 * (torusDim m L k : ℝ) := fun k => by
    rw [torusDim_eq_mul_pow_ft, torusDim_eq_mul_pow_ft]; push_cast; ring
  have hD_diff : 4 * (Dm : ℝ) - (D2m : ℝ) = -3 * (M.dim : ℝ) := by
    have hcard : ∀ (m' : ℕ) [NeZero m'] {D' : ℕ}
        (e' : MultiLayerUnpinnedSite m' L s × Fin M.dim ≃ Fin D'),
        (D' : ℝ) = (M.dim : ℝ) *
          (((torusDim m' L (Fin.last s).val : ℝ) ^ 2 - 1) +
            ∑ r : Fin s, ((torusDim m' L r.castSucc.val : ℝ) ^ 2)) := by
      intro m' _ D' e'
      have hcard_D : D' = Fintype.card (MultiLayerUnpinnedSite m' L s) * M.dim := by
        simpa [Fintype.card_prod, Fintype.card_fin] using (Fintype.card_congr e').symm
      have hcard_sites : Fintype.card (MultiLayerUnpinnedSite m' L s) + 1 =
          Fintype.card (MultiLayerSite m' L s) := by
        have hcompl := Fintype.card_subtype_compl (fun p : MultiLayerSite m' L s => p.1 = 0 ∧ p.2 = 0)
        have hle := Fintype.card_subtype_le (fun p : MultiLayerSite m' L s => p.1 = 0 ∧ p.2 = 0)
        have h1 : Fintype.card { p : MultiLayerSite m' L s // p.1 = 0 ∧ p.2 = 0 } = 1 := by
          rw [Fintype.card_eq_one_iff]
          refine ⟨⟨⟨0, 0⟩, ⟨rfl, rfl⟩⟩, ?_⟩
          rintro ⟨⟨r, x⟩, hr, hx⟩
          dsimp only at hr hx; subst hr
          exact Subtype.ext (Sigma.ext rfl (heq_of_eq hx))
        change Fintype.card { p : MultiLayerSite m' L s // ¬ (p.1 = 0 ∧ p.2 = 0) } + 1 = _
        omega
      have hcard_all : (Fintype.card (MultiLayerSite m' L s) : ℝ) =
          (torusDim m' L (Fin.last s).val : ℝ) ^ 2 +
            ∑ r : Fin s, ((torusDim m' L r.castSucc.val : ℝ) ^ 2) := by
        rw [Fintype.card_sigma, Fin.sum_univ_castSucc]
        simp only [TorusSite, Fintype.card_prod, ZMod.card, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
        simp_rw [← sq]; ring
      have hcard_unp : (Fintype.card (MultiLayerUnpinnedSite m' L s) : ℝ) =
          ((torusDim m' L (Fin.last s).val : ℝ) ^ 2 - 1) +
            ∑ r : Fin s, ((torusDim m' L r.castSucc.val : ℝ) ^ 2) := by
        have h : (Fintype.card (MultiLayerUnpinnedSite m' L s) : ℝ) + 1 =
            (Fintype.card (MultiLayerSite m' L s) : ℝ) := by exact_mod_cast hcard_sites
        linarith
      rw [hcard_D, Nat.cast_mul, hcard_unp]; ring
    rw [hcard m eIdx_m, hcard (2 * m) eIdx_2m]
    have hsum_2m :
        (∑ r : Fin s, ((torusDim (2 * m) L r.castSucc.val : ℝ) ^ 2)) =
        4 * (∑ r : Fin s, ((torusDim m L r.castSucc.val : ℝ) ^ 2)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by rw [hdim_2m]; ring
    rw [hsum_2m, hdim_2m (Fin.last s).val]; ring
  have hlog_eq : ∀ β : ℝ,
      4 * Real.log (torusZ M (torusDim m L s) β) -
        Real.log (torusZ M (torusDim (2 * m) L s) β) =
      4 * Real.log (multiLayerShiftedZ M spec m s B_seq tags_m β) -
        Real.log (multiLayerShiftedZ M spec (2 * m) s B_seq tags_2m β) := by
    intro β
    rw [← normalizedMultiLayerLogZ_eq_log_torusZ M spec m s hproj_meas B_seq tags_m β,
      ← normalizedMultiLayerLogZ_eq_log_torusZ M spec (2 * m) s hproj_meas B_seq tags_2m β]
    unfold normalizedMultiLayerLogZ
    have hobs_cancel :
        (∑ r : Fin s, ((torusDim (2 * m) L r.castSucc.val : ℝ) ^ 2) *
          Real.log (obsZ M (β + B_seq (s - 1 - r.val)))) =
        4 * (∑ r : Fin s, ((torusDim m L r.castSucc.val : ℝ) ^ 2) *
          Real.log (obsZ M (β + B_seq (s - 1 - r.val)))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by rw [hdim_2m]; ring
    rw [hobs_cancel]; ring
  have hB_cancel :
      (∑ r : Fin s, B_seq (s - 1 - r.val) * ((M.dim : ℝ) * (torusDim (2 * m) L r.castSucc.val : ℝ) ^ 2)) =
      4 * (∑ r : Fin s, B_seq (s - 1 - r.val) * ((M.dim : ℝ) * (torusDim m L r.castSucc.val : ℝ) ^ 2)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by rw [hdim_2m]; ring
  refine ⟨4 * c_m - c_2m, fun ε hε => ?_⟩
  obtain ⟨β₁, hβ₁_8, hb1⟩ := hm (ε / 8) (by positivity)
  obtain ⟨β₂, hβ₂_8, hb2⟩ := h2m (ε / 2) (by positivity)
  refine ⟨max β₁ β₂, hβ₁_8.trans (le_max_left _ _), fun β hβ => ?_⟩
  have h1 := hb1 β (le_trans (le_max_left _ _) hβ)
  have h2 := hb2 β (le_trans (le_max_right _ _) hβ)
  rw [hlog_eq β]
  have hD2m : (D2m : ℝ) = 4 * (Dm : ℝ) + 3 * (M.dim : ℝ) := by linarith only [hD_diff]
  have hrew :
      β * ((4 * Real.log (multiLayerShiftedZ M spec m s B_seq tags_m β) -
            Real.log (multiLayerShiftedZ M spec (2 * m) s B_seq tags_2m β)) -
          ((4 * c_m - c_2m) + (3 * (M.dim : ℝ) / 2) * Real.log β)) -
        (4 * ((∫ z, J2m z ∂(centeredGaussProb Qm)) - (1 / 2 : ℝ) * (∫ z, V4m z ∂(centeredGaussProb Qm))) -
          ((∫ z, J22m z ∂(centeredGaussProb Q2m)) - (1 / 2 : ℝ) * (∫ z, V42m z ∂(centeredGaussProb Q2m)))) =
      4 * (β * (Real.log (multiLayerShiftedZ M spec m s B_seq tags_m β) -
            (c_m - ((Dm : ℝ) / 2) * Real.log β)) -
          ((∫ z, J2m z ∂(centeredGaussProb Qm)) - (1 / 2 : ℝ) * (∫ z, V4m z ∂(centeredGaussProb Qm)) -
            (1 / 2 : ℝ) * ∑ r : Fin s, B_seq (s - 1 - r.val) * ((M.dim : ℝ) * (torusDim m L r.castSucc.val : ℝ) ^ 2))) -
      (β * (Real.log (multiLayerShiftedZ M spec (2 * m) s B_seq tags_2m β) -
            (c_2m - ((D2m : ℝ) / 2) * Real.log β)) -
          ((∫ z, J22m z ∂(centeredGaussProb Q2m)) - (1 / 2 : ℝ) * (∫ z, V42m z ∂(centeredGaussProb Q2m)) -
            (1 / 2 : ℝ) * ∑ r : Fin s, B_seq (s - 1 - r.val) * ((M.dim : ℝ) * (torusDim (2 * m) L r.castSucc.val : ℝ) ^ 2))) := by
    rw [hB_cancel, hD2m]; ring
  rw [hrew]
  have htri := abs_sub
    (4 * (β * (Real.log (multiLayerShiftedZ M spec m s B_seq tags_m β) -
          (c_m - ((Dm : ℝ) / 2) * Real.log β)) -
        ((∫ z, J2m z ∂(centeredGaussProb Qm)) - (1 / 2 : ℝ) * (∫ z, V4m z ∂(centeredGaussProb Qm)) -
          (1 / 2 : ℝ) * ∑ r : Fin s, B_seq (s - 1 - r.val) * ((M.dim : ℝ) * (torusDim m L r.castSucc.val : ℝ) ^ 2))))
    (β * (Real.log (multiLayerShiftedZ M spec (2 * m) s B_seq tags_2m β) -
          (c_2m - ((D2m : ℝ) / 2) * Real.log β)) -
        ((∫ z, J22m z ∂(centeredGaussProb Q2m)) - (1 / 2 : ℝ) * (∫ z, V42m z ∂(centeredGaussProb Q2m)) -
          (1 / 2 : ℝ) * ∑ r : Fin s, B_seq (s - 1 - r.val) * ((M.dim : ℝ) * (torusDim (2 * m) L r.castSucc.val : ℝ) ^ 2)))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at htri
  linarith

/-- **Exact Identification of `4 * PT.A_val (m * L^s) - PT.A_val (2 * m * L^s)` with Multi-Layer
Gaussian Perturbation Expectation:**
for ANY `PT : PinnedTorusSystem M` and `4 ≤ m`, the doubled bare torus `β⁻¹` coefficient equals
`4 * E_{γ_{Q_m}}[J₂ - (1/2) V₄] - E_{γ_{Q_{2m}}}[J₂ - (1/2) V₄]` identically! -/
public theorem doubled_pinnedTorus_A_val_eq_multilayer_gauss
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (PT : PinnedTorusSystem M)
    {L : ℕ} [NeZero L] (spec : GroupObsSpec M L)
    (m : ℕ) [NeZero m] (hm : 4 ≤ m) (s : ℕ)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    {Dm D2m : ℕ}
    (eIdx_m : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin Dm)
    (eIdx_2m : MultiLayerUnpinnedSite (2 * m) L s × Fin M.dim ≃ Fin D2m) :
    let Qm := multiLayerFullMatrix spec m s eIdx_m
    let Q2m := multiLayerFullMatrix spec (2 * m) s eIdx_2m
    let Xm : (Fin Dm → ℝ) → ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) →
        Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx_m (p, a))) r x : ℂ) • T a
    let X2m : (Fin D2m → ℝ) → ∀ r : Fin (s + 1), TorusSite (torusDim (2 * m) L r.val) →
        Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx_2m (p, a))) r x : ℂ) • T a
    let J2m : (Fin Dm → ℝ) → ℝ := fun z => -(M.cG / 24) * ∑ i : Fin Dm, z i ^ 2
    let J22m : (Fin D2m → ℝ) → ℝ := fun z => -(M.cG / 24) * ∑ i : Fin D2m, z i ^ 2
    let V4m : (Fin Dm → ℝ) → ℝ := fun z => multiLayerQuarticPoly M spec m s (Xm z)
    let V42m : (Fin D2m → ℝ) → ℝ := fun z => multiLayerQuarticPoly M spec (2 * m) s (X2m z)
    4 * PT.A_val (m * L ^ s) - PT.A_val (2 * (m * L ^ s)) =
      4 * ((∫ z, J2m z ∂(centeredGaussProb Qm)) - (1 / 2 : ℝ) * (∫ z, V4m z ∂(centeredGaussProb Qm))) -
        ((∫ z, J22m z ∂(centeredGaussProb Q2m)) - (1 / 2 : ℝ) * (∫ z, V42m z ∂(centeredGaussProb Q2m))) := by
  intro Qm Q2m Xm X2m J2m J22m V4m V42m
  have hn_eq : torusDim m L s = m * L ^ s := torusDim_eq_mul_pow_ft m L s
  have h2n_eq : torusDim (2 * m) L s = 2 * (m * L ^ s) := by rw [torusDim_eq_mul_pow_ft]; ring
  let n : ℕ := m * L ^ s
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have hn4 : 4 ≤ n := hm.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow s _ hL1))
  have h2n4 : 4 ≤ 2 * n := by omega
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  let p0 : Fin L × Fin L := (⟨0, Nat.pos_of_ne_zero (NeZero.ne L)⟩, ⟨0, Nat.pos_of_ne_zero (NeZero.ne L)⟩)
  obtain ⟨c_dbl, hdbl⟩ := doubled_torusZ_laplace_inv_beta_axiom_free M hM spec m s hproj_meas
    (fun _ => 0) (fun _ _ => p0) (fun _ _ => p0) T hskew horth hexp hspan hclosed eIdx_m eIdx_2m
  let f : ℝ → ℝ := fun β => 4 * Real.log (torusZ M n β) - Real.log (torusZ M (2 * n) β)
  let c₁ : ℝ := 4 * PT.c_gauss n - PT.c_gauss (2 * n)
  let K : ℝ := -(3 * (M.dim : ℝ) / 2)
  let A₁ : ℝ := 4 * PT.A_val n - PT.A_val (2 * n)
  let A₂ : ℝ := 4 * ((∫ z, J2m z ∂(centeredGaussProb Qm)) - (1 / 2 : ℝ) * (∫ z, V4m z ∂(centeredGaussProb Qm))) -
    ((∫ z, J22m z ∂(centeredGaussProb Q2m)) - (1 / 2 : ℝ) * (∫ z, V42m z ∂(centeredGaussProb Q2m)))
  have h1 : ∀ δ > 0, ∃ β₀ > 0, ∀ β ≥ β₀, |β * (f β - (c₁ - K * Real.log β)) - A₁| < δ := by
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
      dsimp only [f, c₁, K, A₁]; push_cast; ring
    rw [hrew]
    have htri := abs_sub
      (4 * (β * (Real.log (torusZ M n β) -
            (PT.c_gauss n - (M.dim : ℝ) * ((n : ℝ) ^ 2 - 1) / 2 * Real.log β)) - PT.A_val n))
      (β * (Real.log (torusZ M (2 * n) β) -
            (PT.c_gauss (2 * n) - (M.dim : ℝ) * (((2 * n : ℕ) : ℝ) ^ 2 - 1) / 2 * Real.log β)) -
        PT.A_val (2 * n))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at htri
    linarith
  have h2 : ∀ δ > 0, ∃ β₀ > 0, ∀ β ≥ β₀, |β * (f β - (c_dbl - K * Real.log β)) - A₂| ≤ 0 + δ := by
    intro δ hδ
    obtain ⟨β₀, hβ₀_8, hbd⟩ := hdbl δ hδ
    refine ⟨β₀, by linarith, fun β hβ => ?_⟩
    have h := hbd β hβ
    have hf_eq : f β = 4 * Real.log (torusZ M (torusDim m L s) β) -
        Real.log (torusZ M (torusDim (2 * m) L s) β) := by
      dsimp only [f]
      rw [torusZ_eq_of_eq M hn_eq.symm β, torusZ_eq_of_eq M h2n_eq.symm β]
    rw [hf_eq]
    have hK : c_dbl - K * Real.log β = c_dbl + (3 * (M.dim : ℝ) / 2) * Real.log β := by
      dsimp only [K]; ring
    rw [hK, zero_add]
    exact h.le
  have hzero := (inv_beta_coeff_bound_of_asymp f c₁ c_dbl K A₁ A₂ 0 le_rfl h1 h2).2
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

end PCMMassGap
