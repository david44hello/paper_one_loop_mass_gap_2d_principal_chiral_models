-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededMeas30B
public import PCMMassGap.Proofs.SectionThreeGasSectorDensParts30B
import Mathlib

/-!
# Section 3, families with seeds: the core and the letters are measurable

`v1.tex` lines 1060-1078, `[SharpO4, (C.1)]`. Every factor of the core and every letter is a measurable function of the frozen
spins and the field, for each output cutoff `τ`. The functions of the fine spins alone come first.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

/-- Product with a constant matrix. -/
lemma SeciMat.seem_mul_const {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {A : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hA : SeciMat A) (C : Matrix (Fin N) (Fin N) ℂ) : SeciMat fun q => A q * C := fun i j => by
  simp only [Matrix.mul_apply, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im]
  exact ⟨SeciBM.sum _ fun k _ => ((hA i k).1.mul (SeciBM.const _)).sub ((hA i k).2.mul (SeciBM.const _)),
    SeciBM.sum _ fun k _ => ((hA i k).1.mul (SeciBM.const _)).add ((hA i k).2.mul (SeciBM.const _))⟩

lemma seem_chordCut_cont (t : ℝ) : Continuous (chordCut t) := by
  unfold chordCut
  exact Real.smoothTransition.continuous.comp (by fun_prop)

lemma seem_edgeProf_cont (t : ℝ) : Continuous (edgeProf t) := by
  unfold edgeProf
  exact Real.smoothTransition.continuous.comp (by fun_prop)

lemma seem_obsProf_cont (W t : ℝ) : Continuous (obsProf W t) := by
  unfold obsProf
  exact Real.smoothTransition.continuous.comp (by fun_prop)

/-- The seven lists with any admitted mask are measurable. -/
lemma seem_lists {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {σ : ℝ}
    (P : CanonLists M σ) (b : ℝ) {R : ℕ} {mask : (LatticeSite → M.G) → ℝ → Prop} (hm : Extract.GoodMask M R mask) :
    Measurable fun q : LatticeSite → M.G => listsAt T P b (mask q) q := by
  unfold listsAt
  exact ((((((((seci_color T hm _).const_mul _).add (seci_quad T hm _)).add
    ((seci_color T hm _).const_mul _)).add (seci_color T hm _)).add
    ((seci_color T hm _).const_mul _)).add (seci_color T hm _)).add ((seci_quad T hm _).const_mul _)).1

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- The projection of a block mean is measurable. -/
abbrev SeemProj (𝒟 : GasData M σ) : Prop :=
  Measurable fun cfg : (Fin 𝒟.L × Fin 𝒟.L) → M.G => 𝒟.spec.proj (blockMatrixMean M 𝒟.spec cfg)

/-! ### 1. Observations -/

lemma seem_proj (hp : 𝒟.SeemProj) (Y : TorusSite m) :
    Measurable fun q : TorusConfig M (m * 𝒟.L) => 𝒟.model.spec.proj (𝒟.model.blockMean m q Y) :=
  hp.comp (measurable_readTorusBlock m 𝒟.L Y)

lemma seem_center (hp : 𝒟.SeemProj) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Y : TorusSite m) :
    Measurable fun q : TorusConfig M (m * 𝒟.L) => 𝒟.model.obsCenter m q tag Y := by
  unfold StepModel.obsCenter
  exact Measurable.ite (seci_tube Y) (seem_proj hp Y)
    ((measurable_pi_apply (tag Y)).comp (measurable_readTorusBlock m 𝒟.L Y))

lemma seem_blockMean (Y : TorusSite m) :
    SeciMat fun q : TorusConfig M (m * 𝒟.L) => 𝒟.model.blockMean m q Y := by
  unfold StepModel.blockMean blockMatrixMean
  exact SeciMat.sum _ fun p _ => (SeciMat.rho ((measurable_pi_apply p).comp (measurable_readTorusBlock m 𝒟.L Y))).smul _

lemma seem_projError (hp : 𝒟.SeemProj) (Y : TorusSite m) :
    SeciMat fun q : TorusConfig M (m * 𝒟.L) => 𝒟.model.projError m q Y := by
  unfold StepModel.projError
  exact (seem_blockMean Y).sub (SeciMat.rho (seem_proj hp Y))

lemma seem_obsStack (hp : 𝒟.SeemProj) (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (o : ObsRow m) : SeciMat fun q => 𝒟.model.obsStack m V q tag o := by
  unfold StepModel.obsStack
  exact ((SeciMat.const _).sub (SeciMat.rho (seem_center hp tag _))).smul _

lemma seem_freeNoise (hp : 𝒟.SeemProj) (V : TorusConfig M m) (Y : TorusSite m) :
    Measurable fun q : TorusConfig M (m * 𝒟.L) => 𝒟.freeNoise m V q Y := by
  unfold freeNoise
  refine Measurable.ite (seci_tube Y) (Measurable.mul ?_ ?_) measurable_const
  · exact (SeciBM.smooth ((measurable_const.sub ((seem_projError hp Y).normSq.1.div_const _)).div_const _)).1
  · exact (seem_obsProf_cont _ _).measurable.comp (seci_chord measurable_const (seem_proj hp Y)).1

/-! ### 2. Energy rows -/

lemma seem_rowF (τ : ℝ) (V : TorusConfig M m) (f : FineRow m 𝒟.L) :
    Measurable fun q => 𝒟.model.rowF m 𝒟.d0 𝒟.t τ V q f := by
  have hX := seci_fineStack (𝒟 := 𝒟) f
  have hc : SeciBM fun q => 𝒟.model.rowChord (𝒟.model.fineStack m q f) := by
    unfold StepModel.rowChord
    exact hX.normSq.sqrt.const_mul _
  unfold StepModel.rowF StepModel.rowEnergy
  refine ((SeciBM.sub ?_ ((SeciMat.const _).inner hX)).add (SeciBM.const _)).1
  exact SeciBM.ite_const _ (SeciBM.ite (measurableSet_le hc.1 measurable_const) (hX.normSq.div_const _)
    ((hc.const_mul _).div_const _)) (SeciBM.ite (seci_fineMask _ f) (hX.normSq.div_const _) (SeciBM.const 0))

lemma seem_rowB (hp : 𝒟.SeemProj) (τ : ℝ) (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (o : ObsRow m) : Measurable fun q => 𝒟.model.rowB m τ V q tag o := by
  unfold StepModel.rowB
  exact (((seem_obsStack hp V tag o).sub (SeciMat.const _)).normSq.div_const _).1

lemma seem_rowU (hp : 𝒟.SeemProj) (τ : ℝ) (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (E : CoarseRow m) : Measurable fun q => 𝒟.model.rowU m τ V q tag E := by
  unfold StepModel.rowU StepModel.adjOf
  exact ((SeciMat.const _).inner (((SeciMat.sum _ fun e _ => (seci_fineStack _).smul _).add
    (SeciMat.sum _ fun Y _ => (seem_obsStack hp V tag _).smul _)).sub (SeciMat.const _))).1

lemma seem_assigned (hp : 𝒟.SeemProj) (τ : ℝ) (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (Pt : Finset (Seed m 𝒟.L)) : Measurable fun q : TorusConfig M (m * 𝒟.L) =>
      𝒟.model.assignedRows m 𝒟.d0 𝒟.t τ 𝒟.R V q tag Pt := by
  unfold StepModel.assignedRows
  refine ((Finset.measurable_fun_sum _ fun f _ => ?_).add (Finset.measurable_fun_sum _ fun o _ => ?_)).add
    (Finset.measurable_fun_sum _ fun E _ => ?_)
  · exact Measurable.ite (MeasurableSet.const _) (seem_rowF τ V f) measurable_const
  · exact Measurable.ite (MeasurableSet.const _) (seem_rowB hp τ V tag o) measurable_const
  · exact Measurable.ite (MeasurableSet.const _)
      ((measurable_const.add (seem_rowU hp τ V tag E)).add measurable_const) measurable_const

/-- The vertex of a coarse row. -/
lemma seem_coarseVertex (hp : 𝒟.SeemProj) (V : TorusConfig M m) (E : CoarseRow m) :
    Measurable fun q : TorusConfig M (m * 𝒟.L) => 𝒟.b * frobInner (𝒟.model.coarseStack m V E)
      (∑ Y : TorusSite m, (𝒟.model.kerMc m Y E.2 : ℂ) •
        (((StepModel.rowWeight : ℝ) : ℂ) • 𝒟.model.projError m q (coarseTurn m E.1 Y))) :=
  (((SeciMat.const _).inner (SeciMat.sum _ fun _ _ => ((seem_projError hp _).smul _).smul _)).const_mul _).1

lemma seem_defect (hp : 𝒟.SeemProj) (τ : ℝ) (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (E : CoarseRow m) : Measurable fun q : TorusConfig M (m * 𝒟.L) => 𝒟.defectAt m τ V q tag E := by
  unfold defectAt
  exact (measurable_const.mul ((measurable_const.add (seem_rowU hp τ V tag E)).add measurable_const)).sub
    (seem_coarseVertex hp V E)

lemma seem_resF (V : TorusConfig M m) (f : FineRow m 𝒟.L) :
    Measurable fun q : TorusConfig M (m * 𝒟.L) => frobNormSq (𝒟.model.resF m V q f) := by
  unfold StepModel.resF
  exact (((seci_fineStack f).sub (SeciMat.const _)).seem_mul_const _).normSq.1

lemma seem_resO (hp : 𝒟.SeemProj) (V : TorusConfig M m) (o : ObsRow m) :
    Measurable fun q : TorusConfig M (m * 𝒟.L) => frobNormSq (𝒟.model.resO m V q o) := by
  unfold StepModel.resO
  exact (((((SeciMat.const _).sub (SeciMat.rho (seem_proj hp _))).smul _).sub (SeciMat.const _)).seem_mul_const
    _).normSq.1

/-! ### 3. Tails and gates -/

lemma seem_inTailAt (Pt : Finset (Seed m 𝒟.L)) (f : FineRow m 𝒟.L) (J : Finset (TorusSite (m * 𝒟.L)))
    (far : Bool) : Measurable fun q : TorusConfig M (m * 𝒟.L) => 𝒟.inTailAt m Pt q f J far := by
  unfold inTailAt pairPart
  refine Measurable.ite ((MeasurableSet.const _).inter ?_) (measurable_const.mul ?_) measurable_const
  · by_cases h3 : ∃ e, 𝒟.inSeed m Pt e ∧ SeedWithin m 𝒟.L 𝒟.R {fineTurn m 𝒟.L f.1 f.2.2} (.inl e)
    · simp only [h3, true_implies]
      exact seci_fineMask _ f
    · simp only [h3, false_implies]
      exact MeasurableSet.const _
  · exact Finset.measurable_fun_sum _ fun y _ => Finset.measurable_fun_sum _ fun z _ =>
      Measurable.ite (MeasurableSet.const _) (((seci_spin (𝒟 := 𝒟) (fineTurn m 𝒟.L f.1 y)).inner
        (seci_spin (𝒟 := 𝒟) (fineTurn m 𝒟.L f.1 z))).const_mul _).1 measurable_const

omit [NeZero m] in
lemma seem_latGate (Pt : Finset (Seed m 𝒟.L)) (x : TorusSite (m * 𝒟.L)) (X : Finset LatticeSite) :
    Measurable fun q : TorusConfig M (m * 𝒟.L) => 𝒟.latGate m Pt q x X := by
  unfold latGate latCut
  refine Measurable.ite (MeasurableSet.const _) (Measurable.ite
    (seci_anchor x (Extract.measurableSet_goodOn _ _)) measurable_const measurable_const) ?_
  exact Finset.measurable_fun_prod _ fun e _ => (seem_chordCut_cont _).measurable.comp
    (seci_chord (measurable_pi_apply (x + projTorus (m * 𝒟.L) e.1))
      (measurable_pi_apply (x + projTorus (m * 𝒟.L) (latBondTip e)))).1

lemma seem_torGate (Pt : Finset (Seed m 𝒟.L)) (X : Finset (TorusSite (m * 𝒟.L))) :
    Measurable fun q : TorusConfig M (m * 𝒟.L) => 𝒟.torGate m Pt q X := by
  unfold torGate torCut
  exact Measurable.ite (MeasurableSet.const _) (Measurable.ite (Extract.measurableSet_goodOnTorus _ _ _)
    measurable_const measurable_const) (Finset.measurable_fun_prod _ fun e _ =>
      (seem_chordCut_cont _).measurable.comp (seci_bondChord e measurable_id).1)

/-! ### 4. Linear rows of the angles -/

lemma seem_linRow {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → TorusSite (m * 𝒟.L) → Fin M.dim → ℝ}
    (hξ : ∀ x a, Measurable fun ω => ξ ω x a) (i : Row m 𝒟.L) (a : Fin M.dim) :
    Measurable fun ω => 𝒟.linRow m (ξ ω) i a := by
  rcases i with f | o
  · simp only [linRow, StepModel.linF]
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun y _ => measurable_const.mul (hξ _ a))
  · simp only [linRow, StepModel.linO]
    exact (measurable_const.mul (Finset.measurable_fun_sum _ fun y _ => measurable_const.mul (hξ _ a))).neg

lemma seem_stat (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (i : Row m 𝒟.L) (a : Fin M.dim) :
    Measurable fun u : TorusConfig M (m * 𝒟.L) => 𝒟.statRow m Pt V u i a := by
  unfold statRow
  exact Measurable.ite (MeasurableSet.const _) ((measurable_const.add
    (seem_linRow (fun x a => seem_holeAngle Pt V x a) i a)).add (seem_linRow (fun x a => seem_mean Pt V x a) i a))
    measurable_const

lemma seem_selSq (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) :
    Measurable fun ω : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L =>
      𝒟.model.selectedSquares m 𝒟.R V (𝒟.ang m Pt V ω.1 ω.2) Pt Pt := by
  unfold StepModel.selectedSquares
  refine (Finset.measurable_fun_sum _ fun f _ => ?_).add (Finset.measurable_fun_sum _ fun o _ => ?_)
  · exact Measurable.ite (MeasurableSet.const _) ((Finset.measurable_fun_sum _ fun a _ =>
      ((seem_linRow (seem_ang Pt V) (.inl f) a).add_const _).pow_const 2).div_const _) measurable_const
  · exact Measurable.ite (MeasurableSet.const _) ((Finset.measurable_fun_sum _ fun a _ =>
      ((seem_linRow (seem_ang Pt V) (.inr o) a).add_const _).pow_const 2).div_const _) measurable_const

lemma seem_cutOn (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (B : Finset (TorusSite (m * 𝒟.L))) :
    Measurable fun ω : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L => 𝒟.cutOn m B (𝒟.ang m Pt V ω.1 ω.2) := by
  unfold cutOn
  exact Finset.measurable_fun_prod _ fun x _ =>
    (seem_cut_cont _).measurable.comp (measurable_pi_iff.2 fun a => seem_ang Pt V x a)

/-! ### 5. The letters -/

/-- The vertices are measurable in the frozen spins and the field. -/
lemma seem_vertex (hp : 𝒟.SeemProj) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (i : StepModel.VacIdx m 𝒟.L) : Measurable fun ω : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L =>
      𝒟.vertexAt m V (𝒟.mean m Pt V ω.1) (𝒟.ang m Pt V ω.1 ω.2) (𝒟.spins m Pt V ω.1 ω.2) i := by
  have hq := seem_spins (𝒟 := 𝒟) Pt V
  have hmean : ∀ x a, Measurable fun ω : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L => 𝒟.mean m Pt V ω.1 x a :=
    fun x a => (seem_mean Pt V x a).comp measurable_fst
  rcases i with (f | o) | E | (f | o) | x | x
  · exact measurable_const.mul (((seem_resF V f).comp hq).sub (Finset.measurable_fun_sum _ fun a _ =>
      ((seem_linRow (seem_ang Pt V) (.inl f) a).add_const _).pow_const 2))
  · exact measurable_const.mul (((seem_resO hp V o).comp hq).sub (Finset.measurable_fun_sum _ fun a _ =>
      ((seem_linRow (seem_ang Pt V) (.inr o) a).add_const _).pow_const 2))
  · exact (seem_coarseVertex hp V E).comp hq
  · exact measurable_const.mul (Finset.measurable_fun_sum _ fun a _ =>
      ((seem_linRow hmean (.inl f) a).add_const _).pow_const 2)
  · exact measurable_const.mul (Finset.measurable_fun_sum _ fun a _ =>
      ((seem_linRow hmean (.inr o) a).add_const _).pow_const 2)
  · exact ((seem_lists 𝒟.T 𝒟.lists 𝒟.b (Extract.goodMask_const 𝒟.R)).comp (seci_anchor x)).comp hq
  · exact (Real.measurable_log.comp ((seem_haar_cont 𝒟.T).measurable.comp
      (measurable_pi_iff.2 fun a => seem_ang Pt V x a))).neg

/-- The linear letter. -/
lemma seem_lin (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (x : TorusSite (m * 𝒟.L)) :
    Measurable fun ω : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L => Real.sqrt 𝒟.b * ∑ a, ω.2 (x, a) *
      if x ∈ 𝒟.hole m Pt then 0 else 𝒟.gradRow m (𝒟.statRow m Pt V ω.1) x a := by
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun a _ =>
    ((seem_field (x, a)).comp measurable_snd).mul (Measurable.ite (MeasurableSet.const _) measurable_const ?_))
  unfold gradRow
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul ((seem_stat Pt V i a).comp measurable_fst)

/-- The quadratic letter. -/
lemma seem_quad (Pt : Finset (Seed m 𝒟.L)) (J : Finset (TorusSite (m * 𝒟.L))) :
    Measurable fun Z : Field M m 𝒟.L => 𝒟.quadAt m Pt Z J := by
  unfold quadAt
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun x _ => Finset.measurable_fun_sum _ fun y _ =>
    measurable_const.mul (Finset.measurable_fun_sum _ fun a _ => (seem_field (x, a)).mul (seem_field (y, a))))

/-- **Every letter is measurable**, if the winding labels of the state are measurable at the period `m L`. -/
lemma seem_atom (hp : 𝒟.SeemProj) (hS : InClass 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H 𝒟.S)
    (hn : LevelPeriod M 𝒟.L 𝒟.Cadm 𝒟.H (m * 𝒟.L)) (τ : ℝ) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (α : Atom m 𝒟.L) :
    Measurable fun ω : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L => 𝒟.atomVal m τ Pt V ω.1 tag ω.2 α := by
  have hq := seem_spins (𝒟 := 𝒟) Pt V
  have hcut := seem_cutOn (𝒟 := 𝒟) Pt V
  have hatt : ∀ B : Finset (TorusSite (m * 𝒟.L)), Measurable fun ω : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L =>
      𝒟.attach m Pt (𝒟.ang m Pt V ω.1 ω.2) B := fun B => hcut _
  cases α with
  | seed s => exact measurable_const
  | vac i => exact (Real.measurable_exp.comp ((hcut _).mul (seem_vertex hp Pt V i)).neg).sub_const 1
  | defect E =>
    exact (Real.measurable_exp.comp ((hcut _).mul ((seem_defect hp τ V tag E).comp hq)).neg).sub_const 1
  | inTail f J far =>
    exact (hatt _).mul ((Real.measurable_exp.comp ((seem_inTailAt Pt f J far).comp hq).neg).sub_const 1)
  | outTail E J far => exact measurable_const
  | theta x =>
    exact (hatt _).mul ((Real.measurable_exp.comp (((seem_latGate Pt x (latticeBall 1)).mul
      (((seci_compS 𝒟.T).1.comp (seci_anchor x)).const_mul 𝒟.S.theta)).comp hq).neg).sub_const 1)
  | oldB x X s =>
    refine (hatt _).mul ((Real.measurable_exp.comp (Measurable.neg ?_)).sub_const 1)
    exact Measurable.ite (MeasurableSet.const _) (((seem_latGate Pt x X.1).mul
      ((hS.err_reg.bulk_meas X.1 s).comp (seci_anchor x))).comp hq) measurable_const
  | oldW x X =>
    exact (hatt _).mul ((Real.measurable_exp.comp (((seem_torGate Pt X).mul
      (seem_tsum fun s => hS.err_reg.wind_meas (m * 𝒟.L) hn x X s)).comp hq).neg).sub_const 1)
  | lin x => exact (Real.measurable_exp.comp (seem_lin Pt V x).neg).sub_const 1
  | quad J => exact (Real.measurable_exp.comp ((seem_quad Pt J).comp measurable_snd)).sub_const 1
  | det J => exact measurable_const
  | edge e =>
    exact (((seem_edgeProf_cont _).measurable.comp (seci_bondChord e measurable_id).1).comp hq).sub_const 1
  | noise Y => exact ((seem_freeNoise hp V Y).comp hq).sub_const 1
  | chart x =>
    exact ((seem_cut_cont _).measurable.comp (measurable_pi_iff.2 fun a => seem_ang Pt V x a)).sub_const 1
  | covB x X D s g =>
    exact (hatt _).mul (Measurable.ite (MeasurableSet.const _) ((((hS.cov_reg.bulk_meas X.1 D.1 s).comp
      (seci_anchor x)).comp hq).div_const _) measurable_const)
  | covW X D =>
    exact (hatt _).mul ((seem_tsum fun s => hS.cov_reg.wind_meas (m * 𝒟.L) hn X D s).comp hq)

/-! ### 6. The core -/

/-- The test of the inventory at one bond. -/
lemma seem_test (e : TorusBond (m * 𝒟.L)) (cb : Finset (TorusBond (m * 𝒟.L))) :
    MeasurableSet {q : TorusConfig M (m * 𝒟.L) | e ∈ cb ↔ 𝒟.t < torusBondChord M (m * 𝒟.L) q e} := by
  have h2 : MeasurableSet {q : TorusConfig M (m * 𝒟.L) | 𝒟.t < torusBondChord M (m * 𝒟.L) q e} :=
    measurableSet_lt measurable_const (seci_bondChord e measurable_id).1
  by_cases he : e ∈ cb
  · simpa only [he, true_iff] using h2
  · simpa only [he, false_iff, Set.compl_def, Set.mem_ofPred_eq] using h2.compl

/-- **The core factor is measurable.** -/
lemma seem_core (hp : 𝒟.SeemProj) (τ : ℝ) (Pt : Finset (Seed m 𝒟.L)) (cb : Finset (TorusBond (m * 𝒟.L)))
    (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) :
    Measurable fun ω : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L => 𝒟.coreVal m τ Pt cb V ω.1 tag ω.2 := by
  have hq := seem_spins (𝒟 := 𝒟) Pt V
  have hedge : ∀ e : TorusBond (m * 𝒟.L), Measurable fun ω : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L =>
      edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) (𝒟.spins m Pt V ω.1 ω.2) e) := fun e =>
    ((seem_edgeProf_cont _).measurable.comp (seci_bondChord e measurable_id).1).comp hq
  have hobs : ∀ Y : TorusSite m, Measurable fun ω : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L =>
      obsProf 𝒟.W 𝒟.t (M.chordDist (V Y) (𝒟.model.obsCenter m (𝒟.spins m Pt V ω.1 ω.2) tag Y)) := fun Y =>
    ((seem_obsProf_cont _ _).measurable.comp (seci_chord measurable_const (seem_center hp tag Y)).1).comp hq
  unfold coreVal
  refine ((((Measurable.mul ?_ ?_).mul (seem_cutOn Pt V _)).mul measurable_const).mul measurable_const).mul
    (Real.measurable_exp.comp (Measurable.neg (((measurable_const.mul ((
      (seem_assigned hp τ V tag Pt).comp hq).sub (seem_selSq Pt V))).add (measurable_const.mul ?_)).add ?_)))
  · refine Finset.measurable_fun_prod _ fun e _ => Measurable.ite (MeasurableSet.const _) (Measurable.mul
      (measurable_const.sub (hedge e)) ?_) (Measurable.ite (MeasurableSet.const _) (hedge e) measurable_const)
    exact Measurable.ite (hq (seem_test e cb)) measurable_const measurable_const
  · exact Finset.measurable_fun_prod _ fun Y _ => Measurable.ite (MeasurableSet.const _)
      (measurable_const.sub (hobs Y)) (Measurable.ite (MeasurableSet.const _) (hobs Y) measurable_const)
  · exact Finset.measurable_fun_sum _ fun i _ => Measurable.ite (MeasurableSet.const _)
      (Finset.measurable_fun_sum _ fun a _ => ((seem_stat Pt V i a).comp measurable_fst).pow_const 2) measurable_const
  · exact Finset.measurable_fun_sum _ fun x _ => Measurable.ite (MeasurableSet.const _)
      (((seem_lists 𝒟.T 𝒟.lists 𝒟.b (Extract.goodMask_ball 𝒟.t 𝒟.R)).comp (seci_anchor x)).comp hq) measurable_const

end GasData

end PCMMassGap
