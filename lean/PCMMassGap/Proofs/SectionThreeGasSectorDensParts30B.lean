-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorBase30B
public import PCMMassGap.Proofs.SectionThreeGasSectorDensTools30B
import PCMMassGap.Proofs.SectionThreeGasSectorCoverSum30B
import PCMMassGap.Proofs.SectionThreeC8Calculus30B
import Mathlib

/-!
# Sector identity: the factors of the density are bounded and measurable

* `seci_prof`, `seci_test`: the opened partition of unity and the test of the bad input bonds.
* `seci_energy`: the energy rows and both tails.
* `seci_reg`: lists, affine remainder and old errors.
* `seci_cov`: the weight of an old covering label.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-! ### 1. The observation -/

/-- The tube is open, so it is measurable. -/
lemma seci_tube (Y : TorusSite m) :
    MeasurableSet {q : TorusConfig M (m * 𝒟.L) | inObsTube M 𝒟.spec (readTorusBlock m 𝒟.L Y q)} := by
  have h1 : {q : TorusConfig M (m * 𝒟.L) | inObsTube M 𝒟.spec (readTorusBlock m 𝒟.L Y q)} =
      readTorusBlock m 𝒟.L Y ⁻¹' {cfg | inObsTube M 𝒟.spec cfg} := rfl
  rw [h1]
  refine measurable_readTorusBlock m 𝒟.L Y (IsOpen.measurableSet ?_)
  have h2 : {cfg : (Fin 𝒟.L × Fin 𝒟.L) → M.G | inObsTube M 𝒟.spec cfg} =
      ⋃ g : M.G, {cfg | frobNormSq (blockMatrixMean M 𝒟.spec cfg - M.ρ g) < 𝒟.spec.δ ^ 2} := by
    ext cfg; simp [inObsTube]
  rw [h2]
  refine isOpen_iUnion fun g => isOpen_lt ?_ continuous_const
  have h3 : Continuous fun cfg : (Fin 𝒟.L × Fin 𝒟.L) → M.G => blockMatrixMean M 𝒟.spec cfg - M.ρ g := by
    unfold blockMatrixMean
    exact (continuous_finsetSum _ fun p _ =>
      (M.ρ_continuous.comp (continuous_apply p)).const_smul (𝒟.spec.b_wt p : ℂ)).sub continuous_const
  unfold frobNormSq frobInner
  exact Complex.continuous_re.comp ((h3.matrix_conjTranspose.matrix_mul h3).matrix_trace)

/-- The center of an observation is measurable. -/
lemma seci_center (h : 𝒟.SecOK) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Y : TorusSite m) :
    Measurable fun q : TorusConfig M (m * 𝒟.L) => 𝒟.model.obsCenter m q tag Y := by
  unfold StepModel.obsCenter
  exact Measurable.ite (seci_tube Y) (h.proj_meas.comp (measurable_readTorusBlock m 𝒟.L Y))
    ((measurable_pi_apply (tag Y)).comp (measurable_readTorusBlock m 𝒟.L Y))

lemma seci_gap (h : 𝒟.SecOK) (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Y : TorusSite m) :
    SeciBM fun q => 𝒟.secGap m V tag q Y := by
  unfold secGap
  exact seci_chord measurable_const (seci_center h tag Y)

/-! ### 2. The partition of unity and the test -/

lemma seci_edge (t : ℝ) (e : TorusBond (m * 𝒟.L)) :
    SeciBM fun q : TorusConfig M (m * 𝒟.L) => edgeProf t (torusBondChord M (m * 𝒟.L) q e) := by
  unfold edgeProf
  exact SeciBM.smooth ((measurable_const.sub (((seci_bondChord e measurable_id).1.pow_const 2).div_const _)).div_const _)

lemma seci_prof (h : 𝒟.SecOK) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) : SeciBM fun q => 𝒟.secProf m Pt V tag q := by
  unfold secProf
  refine (SeciBM.prod _ fun e _ => SeciBM.ite_const _ ((SeciBM.const 1).sub (seci_edge 𝒟.t e))
    (seci_edge 𝒟.t e)).mul (SeciBM.prod _ fun Y _ => ?_)
  have h1 : SeciBM fun q => obsProf 𝒟.W 𝒟.t (𝒟.secGap m V tag q Y) := by
    unfold obsProf
    exact SeciBM.smooth ((measurable_const.sub (((seci_gap h V tag Y).1.pow_const 2).div_const _)).div_const _)
  exact SeciBM.ite_const _ ((SeciBM.const 1).sub h1) h1

lemma seci_test (Pt : Finset (Seed m 𝒟.L)) (cb : Finset (TorusBond (m * 𝒟.L))) :
    MeasurableSet {q | 𝒟.SecTest m Pt cb q} := by
  have h1 : {q | 𝒟.SecTest m Pt cb q} = ⋂ e : TorusBond (m * 𝒟.L), ⋂ _ : 𝒟.inSeed m Pt e,
      {q | e ∈ cb ↔ 𝒟.t < torusBondChord M (m * 𝒟.L) q e} := by
    ext q; simp [SecTest]
  rw [h1]
  refine MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ => ?_
  have h2 : MeasurableSet {q : TorusConfig M (m * 𝒟.L) | 𝒟.t < torusBondChord M (m * 𝒟.L) q e} :=
    measurableSet_lt measurable_const (seci_bondChord e measurable_id).1
  by_cases he : e ∈ cb
  · simpa only [he, true_iff] using h2
  · simpa only [he, false_iff, Set.compl_def, Set.mem_ofPred_eq] using h2.compl

/-! ### 3. The energy -/

omit [NeZero m] in
/-- The matrix of one spin. -/
lemma seci_spin (x : TorusSite (m * 𝒟.L)) : SeciMat fun q : TorusConfig M (m * 𝒟.L) => M.ρ (q x) :=
  SeciMat.rho (measurable_pi_apply x)

omit [NeZero m] in
lemma seci_turn (g : Fin 8) :
    Measurable fun (q : TorusConfig M (m * 𝒟.L)) (y : TorusSite (m * 𝒟.L)) => q (fineTurn m 𝒟.L g y) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

lemma seci_fineMask (t : ℝ) (f : FineRow m 𝒟.L) : MeasurableSet {q | 𝒟.model.fineMask m t q f} := by
  unfold StepModel.fineMask
  exact seci_mask _ _ _ (seci_turn f.1)

lemma seci_fineStack (f : FineRow m 𝒟.L) :
    SeciMat fun q : TorusConfig M (m * 𝒟.L) => 𝒟.model.fineStack m q f := by
  unfold StepModel.fineStack
  exact (SeciMat.sum _ fun y _ => (seci_spin (𝒟 := 𝒟) (fineTurn m 𝒟.L f.1 y)).smul _).smul _

lemma seci_obsStack (h : 𝒟.SecOK) (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (o : ObsRow m) : SeciMat fun q => 𝒟.model.obsStack m V q tag o := by
  unfold StepModel.obsStack
  exact ((SeciMat.const _).sub (SeciMat.rho (seci_center h tag _))).smul _

lemma seci_rowF (V : TorusConfig M m) (f : FineRow m 𝒟.L) :
    SeciBM fun q => 𝒟.model.rowF m 𝒟.d0 𝒟.t 𝒟.t' V q f := by
  have hX := seci_fineStack (𝒟 := 𝒟) f
  have hc : SeciBM fun q => 𝒟.model.rowChord (𝒟.model.fineStack m q f) := by
    unfold StepModel.rowChord
    exact hX.normSq.sqrt.const_mul _
  unfold StepModel.rowF StepModel.rowEnergy
  refine (SeciBM.sub ?_ ((SeciMat.const _).inner hX)).add (SeciBM.const _)
  exact SeciBM.ite_const _ (SeciBM.ite (measurableSet_le hc.1 measurable_const) (hX.normSq.div_const _)
    ((hc.const_mul _).div_const _)) (SeciBM.ite (seci_fineMask _ f) (hX.normSq.div_const _) (SeciBM.const 0))

lemma seci_rows (h : 𝒟.SecOK) (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) :
    SeciBM fun q => 𝒟.secRows m V tag q := by
  unfold secRows
  refine ((SeciBM.sum _ fun f _ => seci_rowF V f).add (SeciBM.sum _ fun o _ => ?_)).add
    (SeciBM.sum _ fun E _ => ((SeciBM.const _).add ?_).add (SeciBM.const _))
  · unfold StepModel.rowB
    exact ((seci_obsStack h V tag o).sub (SeciMat.const _)).normSq.div_const _
  · unfold StepModel.rowU StepModel.adjOf
    exact (SeciMat.const _).inner (((SeciMat.sum _ fun e _ => (seci_fineStack _).smul _).add
      (SeciMat.sum _ fun Y _ => (seci_obsStack h V tag _).smul _)).sub (SeciMat.const _))

lemma seci_inTail (f : FineRow m 𝒟.L) (J : Finset (TorusSite (m * 𝒟.L))) (far : Bool) :
    SeciBM fun q => 𝒟.secInTail m q f J far := by
  unfold secInTail pairPart
  refine SeciBM.ite ((MeasurableSet.const _).inter (seci_fineMask _ f)) (SeciBM.const_mul ?_ _) (SeciBM.const 0)
  exact SeciBM.sum _ fun y _ => SeciBM.sum _ fun z _ => SeciBM.ite_const _
    (((seci_spin (𝒟 := 𝒟) (fineTurn m 𝒟.L f.1 y)).inner (seci_spin (𝒟 := 𝒟) (fineTurn m 𝒟.L f.1 z))).const_mul _)
    (SeciBM.const 0)

lemma seci_energy (h : 𝒟.SecOK) (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) :
    SeciBM fun q => 𝒟.secEnergy m V tag q := by
  unfold secEnergy
  exact (((seci_rows h V tag).const_mul _).add (SeciBM.sum _ fun f _ => SeciBM.sum _ fun J _ =>
    SeciBM.sum _ fun far _ => seci_inTail f J far)).sub (SeciBM.const _)

/-! ### 4. The regular part -/

omit [NeZero m] in
lemma seci_anchor (x : TorusSite (m * 𝒟.L)) :
    Measurable fun q : TorusConfig M (m * 𝒟.L) => anchoredCfg q x := Extract.measurable_anchored x

omit [NeZero m] in
lemma seci_oldB (h : 𝒟.SecOK) (x : TorusSite (m * 𝒟.L)) (X : LatSub (m * 𝒟.L)) (s : Fin (m * 𝒟.L)) :
    SeciBM fun q => 𝒟.secOldB m q x X s := by
  unfold secOldB
  refine SeciBM.ite_of (B := 𝒟.N.errB (X.1, (s : ℕ)))
    ((MeasurableSet.const _).inter (seci_anchor x (Extract.measurableSet_goodOn _ _)))
    ((h.state.err_reg.bulk_meas X.1 s).comp (seci_anchor x)) (fun q hq => ?_) (SeciBM.const 0)
  exact (h.norms.errB_bound X.1 s).abs_le (Extract.small_of_good h.t_pos hq.2)

lemma seci_oldW (h : 𝒟.SecOK) (hm : 𝒟.Period m) (x : TorusSite (m * 𝒟.L))
    (X : Finset (TorusSite (m * 𝒟.L))) : SeciBM fun q => 𝒟.secOldW m q x X := by
  have hn := h.period m hm
  have h1 : ∀ q, 𝒟.secOldW m q x X = ∑' s : ℕ, if GoodOnTorus M (m * 𝒟.L) 𝒟.t X q then
      𝒟.S.err.wind (m * 𝒟.L) x X s q else 0 := fun q => by
    unfold secOldW
    by_cases hX : GoodOnTorus M (m * 𝒟.L) 𝒟.t X q
    · simp only [hX, ite_true]
    · simp only [hX, ite_false, tsum_zero]
  simp only [h1]
  have h0 := fun s : ℕ => h.norms.errW_nonneg (m * 𝒟.L) x (X, s)
  refine SeciBM.tsum (N := fun s => 𝒟.N.errW (m * 𝒟.L) x (X, s)) ?_
    (fun s => Measurable.ite (Extract.measurableSet_goodOnTorus _ _ _) (h.state.err_reg.wind_meas _ hn x X s)
      measurable_const) fun s q => ?_
  · refine secv_summable (A := classExponent) (cap := errCap 𝒟.H) (by unfold classExponent; norm_num) h0
      (fun s => (abs_of_nonneg (h0 s)).le) fun Λ => ?_
    have h2 := h.norms.errW_sum _ hn x (Λ.image fun s => (X, s))
    rwa [Finset.sum_image fun s _ s' _ h => congrArg Prod.snd h] at h2
  · by_cases hX : GoodOnTorus M (m * 𝒟.L) 𝒟.t X q
    · simp only [hX, ite_true]
      refine (h.norms.errW_bound _ hn x X s).abs_le fun e h1 h2 => (hX e h1 h2).trans_lt ?_
      have h3 : 0 < terminalCutoff 𝒟.P 𝒟.H := h.t_pos
      show 𝒟.t < 4 * terminalCutoff 𝒟.P 𝒟.H
      unfold t
      linarith
    · simp only [hX, ite_false, abs_zero]
      exact h0 s

lemma seci_reg (h : 𝒟.SecOK) (hm : 𝒟.Period m) : SeciBM fun q => 𝒟.secReg m q := by
  unfold secReg
  refine (((SeciBM.sum _ fun x _ => ?_).add (SeciBM.sum _ fun x _ => ?_)).add
    (SeciBM.sum _ fun x _ => SeciBM.sum _ fun X _ => SeciBM.sum _ fun s _ => seci_oldB h x X s)).add
    (SeciBM.sum _ fun x _ => SeciBM.sum _ fun X _ => seci_oldW h hm x X)
  · unfold secList
    exact (seci_lists 𝒟.T 𝒟.lists 𝒟.b 𝒟.t 𝒟.R).comp (seci_anchor x)
  · unfold secTheta
    exact SeciBM.ite (seci_anchor x (Extract.measurableSet_goodOn _ _))
      (((seci_compS 𝒟.T).comp (seci_anchor x)).const_mul _) (SeciBM.const 0)

/-! ### 5. The covering labels -/

/-- The norms of the winding covering labels of one support and inventory are summable over the load. -/
lemma seci_covW_summable (h : 𝒟.SecOK) (hm : 𝒟.Period m) (X : Finset (TorusSite (m * 𝒟.L)))
    (D : Finset (TorusBond (m * 𝒟.L))) : Summable fun s : ℕ => 𝒟.N.covW (m * 𝒟.L) ((X, D), s) := by
  have hn := h.period m hm
  have h0 := fun s : ℕ => h.norms.covW_nonneg (m * 𝒟.L) ((X, D), s)
  rcases X.eq_empty_or_nonempty with hX | ⟨x, hx⟩
  · have h1 : ∀ s : ℕ, 𝒟.N.covW (m * 𝒟.L) ((X, D), s) = 0 := fun s => by
      refine h.norms.covW_zero _ X D s ?_
      by_contra hne
      exact (h.state.cov_reg.wind_shape _ hn X D s hne).2.2.1.ne_empty hX
    simp only [h1]
    exact summable_zero
  · refine secv_summable (A := classExponent) (cap := covCap 𝒟.P 𝒟.H) (by unfold classExponent; norm_num) h0
      (fun s => (abs_of_nonneg (h0 s)).le) fun Λ => ?_
    have h2 := h.norms.covW_sum _ hn x (Λ.image fun s => ((X, D), s))
    rw [Finset.filter_true_of_mem fun l hl => by
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hl; exact hx] at h2
    rwa [Finset.sum_image fun s _ s' _ h => congrArg Prod.snd h] at h2

lemma seci_cov (h : 𝒟.SecOK) (hm : 𝒟.Period m) (α : Atom m 𝒟.L) : SeciBM fun q => 𝒟.secCov m q α := by
  cases α with
  | covB x X D s g =>
    exact SeciBM.ite_const _ (SeciBM.div_const ⟨(h.state.cov_reg.bulk_meas X.1 D.1 s).comp (seci_anchor x), _,
      fun q => h.norms.covB_bound X.1 D.1 s (anchoredCfg q x)⟩ 8) (SeciBM.const 0)
  | covW X D =>
    exact SeciBM.tsum (seci_covW_summable h hm X D) (h.state.cov_reg.wind_meas _ (h.period m hm) X D)
      fun s q => h.norms.covW_bound _ (h.period m hm) X D s q
  | _ => exact SeciBM.const 0

/-- **The density of a sector is bounded and measurable.** -/
lemma seci_dens (h : 𝒟.SecOK) (hm : 𝒟.Period m) (Pt : Finset (Seed m 𝒟.L)) (C : Finset (Atom m 𝒟.L))
    (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) : SeciBM (𝒟.secDens m Pt C V tag) :=
  (((seci_prof h Pt V tag).mul (SeciBM.ite (seci_test Pt (covBonds C)) (SeciBM.const 1) (SeciBM.const 0))).mul
    ((seci_energy h V tag).add (seci_reg h hm)).neg.exp).mul (SeciBM.prod C fun α _ => seci_cov h hm α)

end GasData

end PCMMassGap
