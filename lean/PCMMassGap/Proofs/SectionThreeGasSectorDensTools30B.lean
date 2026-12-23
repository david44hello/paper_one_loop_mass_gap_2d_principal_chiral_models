-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorBase30B
public import PCMMassGap.Proofs.SectionThreeExtractList30B
import Mathlib

/-!
# Sector identity: bounded measurable functions

* `SeciBM`: a real function is measurable and bounded. The class is closed under finite sums and products, under
  selections by measurable sets, and under sums with a summable bound.
* `SeciMat`: a matrix function has bounded measurable entries.
* The lists, the compensator, the bond chords and the masks of a configuration belong to the class.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical

/-! ### 1. Bounded measurable functions -/

/-- A function is measurable and bounded. -/
def SeciBM {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) : Prop := Measurable f ∧ ∃ B, ∀ q, |f q| ≤ B

namespace SeciBM

variable {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}

lemma const (c : ℝ) : SeciBM fun _ : Ω => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma add (hf : SeciBM f) (hg : SeciBM g) : SeciBM fun q => f q + g q := by
  obtain ⟨h1, A, hA⟩ := hf
  obtain ⟨h2, B, hB⟩ := hg
  exact ⟨h1.add h2, A + B, fun q => (abs_add_le _ _).trans (add_le_add (hA q) (hB q))⟩

lemma neg (hf : SeciBM f) : SeciBM fun q => -f q := by
  obtain ⟨h1, A, hA⟩ := hf
  exact ⟨h1.neg, A, fun q => by rw [abs_neg]; exact hA q⟩

lemma sub (hf : SeciBM f) (hg : SeciBM g) : SeciBM fun q => f q - g q := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mul (hf : SeciBM f) (hg : SeciBM g) : SeciBM fun q => f q * g q := by
  obtain ⟨h1, A, hA⟩ := hf
  obtain ⟨h2, B, hB⟩ := hg
  exact ⟨h1.mul h2, A * B, fun q => by
    rw [abs_mul]
    exact mul_le_mul (hA q) (hB q) (abs_nonneg _) ((abs_nonneg _).trans (hA q))⟩

lemma const_mul (hf : SeciBM f) (c : ℝ) : SeciBM fun q => c * f q := (const c).mul hf

lemma div_const (hf : SeciBM f) (c : ℝ) : SeciBM fun q => f q / c := by
  simpa only [div_eq_mul_inv] using hf.mul (const c⁻¹)

lemma sum {ι : Type*} (S : Finset ι) {F : ι → Ω → ℝ} (h : ∀ i ∈ S, SeciBM (F i)) :
    SeciBM fun q => ∑ i ∈ S, F i q := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a S)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma prod {ι : Type*} (S : Finset ι) {F : ι → Ω → ℝ} (h : ∀ i ∈ S, SeciBM (F i)) :
    SeciBM fun q => ∏ i ∈ S, F i q := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using const 1
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a S)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Selection by a measurable condition. The first function is only tested where the condition holds. -/
lemma ite_of {p : Ω → Prop} {_ : ∀ q, Decidable (p q)} (hp : MeasurableSet {q | p q}) (hf : Measurable f)
    {B : ℝ} (hB : ∀ q, p q → |f q| ≤ B) (hg : SeciBM g) : SeciBM fun q => if p q then f q else g q := by
  obtain ⟨h2, A, hA⟩ := hg
  refine ⟨Measurable.ite hp hf h2, max B A, fun q => ?_⟩
  by_cases h : p q
  · simp only [h, ite_true]; exact (hB q h).trans (le_max_left _ _)
  · simp only [h, ite_false]; exact (hA q).trans (le_max_right _ _)

lemma ite {p : Ω → Prop} {_ : ∀ q, Decidable (p q)} (hp : MeasurableSet {q | p q}) (hf : SeciBM f)
    (hg : SeciBM g) : SeciBM fun q => if p q then f q else g q := by
  obtain ⟨h1, B, hB⟩ := hf
  exact ite_of hp h1 (fun q _ => hB q) hg

/-- Selection by a condition that does not depend on the point. -/
lemma ite_const (p : Prop) {_ : Decidable p} (hf : SeciBM f) (hg : SeciBM g) :
    SeciBM fun q => if p then f q else g q := by
  by_cases h : p
  · simpa only [h, ite_true] using hf
  · simpa only [h, ite_false] using hg

lemma sqrt (hf : SeciBM f) : SeciBM fun q => Real.sqrt (f q) := by
  obtain ⟨h1, A, hA⟩ := hf
  exact ⟨h1.sqrt, Real.sqrt A, fun q => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hA q))⟩

lemma exp (hf : SeciBM f) : SeciBM fun q => Real.exp (f q) := by
  obtain ⟨h1, A, hA⟩ := hf
  exact ⟨h1.exp, Real.exp A, fun q => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hA q))⟩

lemma smooth (hf : Measurable f) : SeciBM fun q => Real.smoothTransition (f q) :=
  ⟨Real.smoothTransition.continuous.measurable.comp hf, 1, fun q => by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _⟩

lemma comp {Ω' : Type*} [MeasurableSpace Ω'] (hf : SeciBM f) {u : Ω' → Ω} (hu : Measurable u) :
    SeciBM fun q => f (u q) := by
  obtain ⟨h1, A, hA⟩ := hf
  exact ⟨h1.comp hu, A, fun q => hA (u q)⟩

/-- Sums over the load with a summable bound. -/
lemma tsum {F : ℕ → Ω → ℝ} {N : ℕ → ℝ} (hN : Summable N) (h1 : ∀ s, Measurable (F s))
    (h2 : ∀ s q, |F s q| ≤ N s) : SeciBM fun q => ∑' s, F s q := by
  have h3 : ∀ q, Summable fun s => F s q := fun q =>
    Summable.of_norm_bounded hN fun s => by rw [Real.norm_eq_abs]; exact h2 s q
  refine ⟨measurable_of_tendsto_metrizable (f := fun (n : ℕ) q => ∑ s ∈ Finset.range n, F s q)
    (fun n => Finset.measurable_sum _ fun s _ => h1 s)
    (tendsto_pi_nhds.2 fun q => (h3 q).hasSum.tendsto_sum_nat), ∑' s, N s, fun q => ?_⟩
  rw [← Real.norm_eq_abs]
  exact tsum_of_norm_bounded hN.hasSum fun s => by rw [Real.norm_eq_abs]; exact h2 s q

/-- A continuous function on the group, read at a measurable spin. -/
lemma of_cont {M : PCMGroupRep} {φ : M.G → ℝ} (hφ : Continuous φ) {u : Ω → M.G} (hu : Measurable u) :
    SeciBM fun q => φ (u q) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  exact ⟨hφ.measurable.comp hu, B, fun q => by rw [← Real.norm_eq_abs]; exact hB _ (Set.mem_univ _)⟩

end SeciBM

/-! ### 2. Matrices -/

/-- The entries of a matrix function are bounded and measurable. -/
def SeciMat {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (A : Ω → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ i j, SeciBM (fun q => (A q i j).re) ∧ SeciBM fun q => (A q i j).im

namespace SeciMat

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {A B : Ω → Matrix (Fin N) (Fin N) ℂ}

lemma const (C : Matrix (Fin N) (Fin N) ℂ) : SeciMat fun _ : Ω => C := fun _ _ =>
  ⟨SeciBM.const _, SeciBM.const _⟩

lemma add (hA : SeciMat A) (hB : SeciMat B) : SeciMat fun q => A q + B q := fun i j => by
  simp only [Matrix.add_apply, Complex.add_re, Complex.add_im]
  exact ⟨(hA i j).1.add (hB i j).1, (hA i j).2.add (hB i j).2⟩

lemma sub (hA : SeciMat A) (hB : SeciMat B) : SeciMat fun q => A q - B q := fun i j => by
  simp only [Matrix.sub_apply, Complex.sub_re, Complex.sub_im]
  exact ⟨(hA i j).1.sub (hB i j).1, (hA i j).2.sub (hB i j).2⟩

lemma smul (hA : SeciMat A) (c : ℂ) : SeciMat fun q => c • A q := fun i j => by
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im]
  exact ⟨((hA i j).1.const_mul _).sub ((hA i j).2.const_mul _),
    ((hA i j).2.const_mul _).add ((hA i j).1.const_mul _)⟩

lemma sum {ι : Type*} (S : Finset ι) {F : ι → Ω → Matrix (Fin N) (Fin N) ℂ} (h : ∀ i ∈ S, SeciMat (F i)) :
    SeciMat fun q => ∑ i ∈ S, F i q := fun i j => by
  simp only [Matrix.sum_apply, Complex.re_sum, Complex.im_sum]
  exact ⟨SeciBM.sum S fun k hk => (h k hk i j).1, SeciBM.sum S fun k hk => (h k hk i j).2⟩

lemma inner (hA : SeciMat A) (hB : SeciMat B) : SeciBM fun q => frobInner (A q) (B q) := by
  have h1 : ∀ q, frobInner (A q) (B q) =
      ∑ i, ∑ j, ((A q j i).re * (B q j i).re + (A q j i).im * (B q j i).im) := fun q => by
    unfold frobInner
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h1]
  exact SeciBM.sum _ fun i _ => SeciBM.sum _ fun j _ =>
    ((hA j i).1.mul (hB j i).1).add ((hA j i).2.mul (hB j i).2)

lemma normSq (hA : SeciMat A) : SeciBM fun q => frobNormSq (A q) := hA.inner hA

/-- The representation matrix of a measurable spin. -/
lemma rho {M : PCMGroupRep} {u : Ω → M.G} (hu : Measurable u) : SeciMat fun q => M.ρ (u q) := fun i j => by
  have h1 : Continuous fun g : M.G => M.ρ g i j :=
    (continuous_apply j).comp ((continuous_apply i).comp M.ρ_continuous)
  exact ⟨SeciBM.of_cont (Complex.continuous_re.comp h1) hu, SeciBM.of_cont (Complex.continuous_im.comp h1) hu⟩

end SeciMat

/-! ### 3. Chords and masks -/

section Masks

variable {M : PCMGroupRep} {Ω : Type*} [MeasurableSpace Ω]

lemma seci_chord {u v : Ω → M.G} (hu : Measurable u) (hv : Measurable v) :
    SeciBM fun q => M.chordDist (u q) (v q) := by
  unfold PCMGroupRep.chordDist
  exact ((SeciMat.rho hu).sub (SeciMat.rho hv)).normSq.sqrt

lemma seci_bondChord {n : ℕ} [NeZero n] (e : TorusBond n) {u : Ω → TorusConfig M n} (hu : Measurable u) :
    SeciBM fun q => torusBondChord M n (u q) e := by
  unfold torusBondChord torusEdgeChord
  exact seci_chord ((measurable_pi_apply _).comp hu) ((measurable_pi_apply _).comp hu)

lemma seci_mask {n : ℕ} [NeZero n] (t R : ℝ) (e : TorusBond n) {u : Ω → TorusConfig M n} (hu : Measurable u) :
    MeasurableSet {q | printedBondMask M n t R (u q) e = true} := by
  unfold printedBondMask
  simp only [decide_eq_true_eq]
  have h1 : {q | ∀ f : TorusBond n, torusBondChord M n (u q) f ≤ t * Real.exp ((symmBondDist n e f : ℝ) / R)} =
      ⋂ f : TorusBond n, {q | torusBondChord M n (u q) f ≤ t * Real.exp ((symmBondDist n e f : ℝ) / R)} := by
    ext q; simp
  rw [h1]
  exact MeasurableSet.iInter fun f => measurableSet_le (seci_bondChord f hu).1 measurable_const

end Masks

/-! ### 4. Lists -/

section Lists

variable {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {σ : ℝ}

lemma seci_rel (x : LatticeSite) (a : Fin M.dim) : SeciBM fun q : LatticeSite → M.G => relCoord M T q x a :=
  ⟨Extract.measurable_relCoord T x (T a), _, fun q => Extract.abs_rel_le (M := M) (T a) x q⟩

lemma seci_compS : SeciBM (compS M T) := by
  unfold compS
  exact (SeciBM.sum _ fun e _ => SeciBM.sum _ fun a _ => by
    simp only [sq]; exact (seci_rel T e a).mul (seci_rel T e a)).const_mul _

lemma seci_packet (p : LatticeSite × LatticeSite) : SeciBM fun q => quadPacket M T q p := by
  unfold quadPacket
  exact ((SeciBM.sum _ fun g _ => SeciBM.sum _ fun a _ => (seci_rel T _ a).mul (seci_rel T _ a)).const_mul _).sub
    ((seci_compS T).const_mul _)

/-- A list with a mask that stops the path length is a finite sum. -/
lemma seci_color {R : ℕ} {mask : (LatticeSite → M.G) → ℝ → Prop} (hm : Extract.GoodMask M R mask) {n : ℕ}
    (c : ColorList M n σ) : SeciBM fun q => evalColor T c (mask q) q := by
  simp only [Extract.evalColor_eq_sum hm]
  exact SeciBM.sum _ fun p _ => (SeciBM.ite (hm.meas _) (SeciBM.prod _ fun i _ => seci_rel T _ _)
    (SeciBM.const 0)).const_mul _

lemma seci_quad {R : ℕ} {mask : (LatticeSite → M.G) → ℝ → Prop} (hm : Extract.GoodMask M R mask)
    (c : FullQuadCoeffSpace σ) : SeciBM fun q => evalQuad T c (mask q) q := by
  simp only [Extract.evalQuad_eq_sum hm]
  exact SeciBM.sum _ fun p _ => (SeciBM.ite (hm.meas _) (seci_packet T p) (SeciBM.const 0)).const_mul _

/-- The seven lists with their mask are bounded and measurable. -/
lemma seci_lists (P : CanonLists M σ) (b t : ℝ) (R : ℕ) :
    SeciBM fun q : LatticeSite → M.G => listsAt T P b (ballMask M t R q) q := by
  have hm := Extract.goodMask_ball (M := M) t R
  unfold listsAt
  exact (((((((seci_color T hm _).const_mul _).add (seci_quad T hm _)).add
    ((seci_color T hm _).const_mul _)).add (seci_color T hm _)).add
    ((seci_color T hm _).const_mul _)).add (seci_color T hm _)).add ((seci_quad T hm _).const_mul _)

end Lists

end PCMMassGap
