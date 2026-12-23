-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorGood30B
public import PCMMassGap.Proofs.SectionThreeExtractList30B
import PCMMassGap.Proofs.SectionThreeExtractSplit30B
import PCMMassGap.Proofs.SectionThreeGasSectorCoverSum30B
import Mathlib

/-!
# Sector identity: bounded measurable factors

All functions of the fine spins in the density of a sector and in the letters are measurable and bounded for fixed
output spins. Continuous functions of the spins and of the projected means are bounded, since the group is compact.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

/-- A bounded measurable function. -/
def SecBdd {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) : Prop := Measurable f ∧ ∃ C : ℝ, ∀ ω, |f ω| ≤ C

namespace SecBdd

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {f g : Ω → ℝ}

lemma const (c : ℝ) : SecBdd fun _ : Ω => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma exists_nonneg (hf : SecBdd f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, |f ω| ≤ C := by
  obtain ⟨-, C, hC⟩ := hf
  exact ⟨|C|, abs_nonneg _, fun ω => (hC ω).trans (le_abs_self C)⟩

lemma add (hf : SecBdd f) (hg : SecBdd g) : SecBdd fun ω => f ω + g ω := by
  obtain ⟨A, hA⟩ := hf.2
  obtain ⟨B, hB⟩ := hg.2
  exact ⟨hf.1.add hg.1, A + B, fun ω => (abs_add_le _ _).trans (add_le_add (hA ω) (hB ω))⟩

lemma neg (hf : SecBdd f) : SecBdd fun ω => -f ω := by
  obtain ⟨A, hA⟩ := hf.2
  exact ⟨hf.1.neg, A, fun ω => by rw [abs_neg]; exact hA ω⟩

lemma sub (hf : SecBdd f) (hg : SecBdd g) : SecBdd fun ω => f ω - g ω := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mul (hf : SecBdd f) (hg : SecBdd g) : SecBdd fun ω => f ω * g ω := by
  obtain ⟨A, hA0, hA⟩ := hf.exists_nonneg
  obtain ⟨B, hB⟩ := hg.2
  exact ⟨hf.1.mul hg.1, A * B, fun ω => by
    rw [abs_mul]; exact mul_le_mul (hA ω) (hB ω) (abs_nonneg _) hA0⟩

lemma const_mul (c : ℝ) (hf : SecBdd f) : SecBdd fun ω => c * f ω := (const c).mul hf

lemma div_const (hf : SecBdd f) (c : ℝ) : SecBdd fun ω => f ω / c := by
  simpa only [div_eq_mul_inv] using hf.mul (const c⁻¹)

lemma pow (hf : SecBdd f) (k : ℕ) : SecBdd fun ω => f ω ^ k := by
  induction k with
  | zero => simpa using const (Ω := Ω) 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

lemma sum {ι : Type*} (s : Finset ι) {F : ι → Ω → ℝ} (hF : ∀ i ∈ s, SecBdd (F i)) :
    SecBdd fun ω => ∑ i ∈ s, F i ω := by
  induction s using Finset.induction_on with
  | empty => simpa using const (Ω := Ω) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma prod {ι : Type*} (s : Finset ι) {F : ι → Ω → ℝ} (hF : ∀ i ∈ s, SecBdd (F i)) :
    SecBdd fun ω => ∏ i ∈ s, F i ω := by
  induction s using Finset.induction_on with
  | empty => simpa using const (Ω := Ω) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma ite {p : Ω → Prop} {i : ∀ ω, Decidable (p ω)} (hp : MeasurableSet {ω | p ω}) (hf : SecBdd f)
    (hg : SecBdd g) : SecBdd fun ω => if p ω then f ω else g ω := by
  obtain ⟨A, hA0, hA⟩ := hf.exists_nonneg
  obtain ⟨B, hB0, hB⟩ := hg.exists_nonneg
  refine ⟨Measurable.ite hp hf.1 hg.1, A + B, fun ω => ?_⟩
  dsimp only
  split_ifs
  · linarith [hA ω]
  · linarith [hB ω]

/-- A condition that does not depend on the point. -/
lemma ite_const {p : Prop} {i : Decidable p} (hf : p → SecBdd f) (hg : ¬p → SecBdd g) :
    SecBdd fun ω => if p then f ω else g ω := by
  by_cases h : p
  · simpa only [h, ite_true] using hf h
  · simpa only [h, ite_false] using hg h

lemma exp (hf : SecBdd f) : SecBdd fun ω => Real.exp (f ω) := by
  obtain ⟨A, hA⟩ := hf.2
  exact ⟨hf.1.exp, Real.exp A, fun ω => by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 ((le_abs_self _).trans (hA ω))⟩

lemma comp (hf : SecBdd f) {φ : Ω' → Ω} (hφ : Measurable φ) : SecBdd fun ω => f (φ ω) :=
  ⟨hf.1.comp hφ, hf.2.imp fun _ hC ω => hC (φ ω)⟩

/-- A continuous function on a compact space. -/
lemma of_cont {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    {F : K → ℝ} (hF : Continuous F) : SecBdd F := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨hF.measurable, C, fun ω => hC ω (Set.mem_univ ω)⟩

/-- A function times a cutoff, if it is bounded where the cutoff does not vanish. -/
lemma cut_mul {χ v : Ω → ℝ} (hχ : SecBdd χ) (hv : Measurable v) {C : ℝ} (hC : ∀ ω, χ ω ≠ 0 → |v ω| ≤ C) :
    SecBdd fun ω => χ ω * v ω := by
  obtain ⟨A, hA0, hA⟩ := hχ.exists_nonneg
  refine ⟨hχ.1.mul hv, A * |C|, fun ω => ?_⟩
  dsimp only
  by_cases h : χ ω = 0
  · rw [h, zero_mul, abs_zero]; positivity
  · rw [abs_mul]
    exact mul_le_mul (hA ω) ((hC ω h).trans (le_abs_self C)) (abs_nonneg _) hA0

/-- A cutoff times an exponential. -/
lemma cut_mul_exp {χ v : Ω → ℝ} (hχ : SecBdd χ) (hv : Measurable v) {C : ℝ} (hC : ∀ ω, χ ω ≠ 0 → |v ω| ≤ C) :
    SecBdd fun ω => χ ω * Real.exp (v ω) :=
  cut_mul hχ hv.exp (C := Real.exp C) fun ω h => by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 ((le_abs_self _).trans (hC ω h))

/-- A letter `exp (-χ v) - 1`. -/
lemma letter {χ v : Ω → ℝ} (hχ : SecBdd χ) (hv : Measurable v) {C : ℝ} (hC : ∀ ω, χ ω ≠ 0 → |v ω| ≤ C) :
    SecBdd fun ω => Real.exp (-(χ ω * v ω)) - 1 := (cut_mul hχ hv hC).neg.exp.sub (const 1)

end SecBdd

/-! ### Continuity of the matrix functions -/

section Cont

variable {X : Type*} [TopologicalSpace X] {N : ℕ}

lemma sec_cont_inner {A B : X → Matrix (Fin N) (Fin N) ℂ} (hA : Continuous A) (hB : Continuous B) :
    Continuous fun x => frobInner (A x) (B x) := by
  unfold frobInner
  exact Complex.continuous_re.comp ((hA.matrix_conjTranspose.matrix_mul hB).matrix_trace)

lemma sec_cont_smul (c : ℂ) {A : X → Matrix (Fin N) (Fin N) ℂ} (hA : Continuous A) :
    Continuous fun x => c • A x := hA.const_smul c

lemma sec_cont_sub {A B : X → Matrix (Fin N) (Fin N) ℂ} (hA : Continuous A) (hB : Continuous B) :
    Continuous fun x => A x - B x := hA.sub hB

lemma sec_cont_add {A B : X → Matrix (Fin N) (Fin N) ℂ} (hA : Continuous A) (hB : Continuous B) :
    Continuous fun x => A x + B x := hA.add hB

lemma sec_cont_mmul {A B : X → Matrix (Fin N) (Fin N) ℂ} (hA : Continuous A) (hB : Continuous B) :
    Continuous fun x => A x * B x := hA.matrix_mul hB

/-- Evaluation at one site. -/
lemma sec_cont_at {ι G : Type*} [TopologicalSpace G] (i : ι) : Continuous fun q : ι → G => q i := continuous_apply i

lemma sec_cont_sq {A : X → Matrix (Fin N) (Fin N) ℂ} (hA : Continuous A) : Continuous fun x => frobNormSq (A x) :=
  sec_cont_inner hA hA

lemma sec_cont_rho (M : PCMGroupRep) {f : X → M.G} (hf : Continuous f) : Continuous fun x => M.ρ (f x) :=
  M.ρ_continuous.comp hf

lemma sec_cont_chord (M : PCMGroupRep) {f g : X → M.G} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => M.chordDist (f x) (g x) :=
  Real.continuous_sqrt.comp (sec_cont_sq ((sec_cont_rho M hf).sub (sec_cont_rho M hg)))

end Cont

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-! ### The spins and the centers -/

lemma sec_cont_bond (n : ℕ) [NeZero n] (e : TorusBond n) :
    Continuous fun q : TorusConfig M n => torusBondChord M n q e :=
  sec_cont_chord M (sec_cont_at _) (sec_cont_at _)

lemma sec_cont_fine (f : FineRow m 𝒟.L) : Continuous fun q : TorusConfig M (m * 𝒟.L) => 𝒟.model.fineStack m q f := by
  unfold StepModel.fineStack
  exact sec_cont_smul _ (continuous_finsetSum _ fun y _ => sec_cont_smul _ (sec_cont_rho M (sec_cont_at _)))

lemma sec_cont_mean (Y : TorusSite m) :
    Continuous fun q : TorusConfig M (m * 𝒟.L) => 𝒟.model.blockMean m q Y := by
  unfold StepModel.blockMean blockMatrixMean readTorusBlock
  exact continuous_finsetSum _ fun p _ => sec_cont_smul _ (sec_cont_rho M (sec_cont_at _))

/-- The projected means of all blocks. -/
noncomputable def secProj (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (q : TorusConfig M (m * 𝒟.L)) (Y : TorusSite m) :
    M.G := 𝒟.spec.proj (𝒟.model.blockMean m q Y)

lemma sec_meas_proj (h : 𝒟.SecOK) : Measurable (𝒟.secProj m) :=
  measurable_pi_iff.2 fun Y => h.proj_meas.comp (measurable_readTorusBlock m 𝒟.L Y)

lemma sec_tube_set (Y : TorusSite m) :
    MeasurableSet {q : TorusConfig M (m * 𝒟.L) | inObsTube M 𝒟.spec (readTorusBlock m 𝒟.L Y q)} := by
  have h1 : {q : TorusConfig M (m * 𝒟.L) | inObsTube M 𝒟.spec (readTorusBlock m 𝒟.L Y q)} =
      ⋃ g : M.G, {q | frobNormSq (𝒟.model.blockMean m q Y - M.ρ g) < 𝒟.spec.δ ^ 2} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    rfl
  rw [h1]
  refine (isOpen_iUnion fun g => ?_).measurableSet
  exact isOpen_lt (sec_cont_sq (sec_cont_sub (sec_cont_mean Y) continuous_const)) continuous_const

lemma sec_meas_center (h : 𝒟.SecOK) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) :
    Measurable fun (q : TorusConfig M (m * 𝒟.L)) (Y : TorusSite m) => 𝒟.model.obsCenter m q tag Y := by
  refine measurable_pi_iff.2 fun Y => ?_
  unfold StepModel.obsCenter
  exact Measurable.ite (sec_tube_set Y) (measurable_pi_iff.1 (sec_meas_proj h) Y)
    ((measurable_pi_apply (tag Y)).comp (measurable_readTorusBlock m 𝒟.L Y))

/-- Spins, centers and projected means together. -/
abbrev SecAll (𝒟 : GasData M σ) (m : ℕ) := TorusConfig M (m * 𝒟.L) × (TorusSite m → M.G) × (TorusSite m → M.G)

/-- A continuous function of the spins, the centers and the projected means is bounded and measurable. -/
lemma sec_bdd_all (h : 𝒟.SecOK) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) {F : 𝒟.SecAll m → ℝ} (hF : Continuous F) :
    SecBdd fun q : TorusConfig M (m * 𝒟.L) =>
      F (q, (fun Y => 𝒟.model.obsCenter m q tag Y), 𝒟.secProj m q) :=
  (SecBdd.of_cont hF).comp (measurable_id.prodMk ((sec_meas_center h tag).prodMk (sec_meas_proj h)))

lemma sec_bdd_chord (e : TorusBond (m * 𝒟.L)) :
    SecBdd fun q : TorusConfig M (m * 𝒟.L) => torusBondChord M (m * 𝒟.L) q e := SecBdd.of_cont (sec_cont_bond _ e)

lemma sec_chord_set (e : TorusBond (m * 𝒟.L)) (r : ℝ) :
    MeasurableSet {q : TorusConfig M (m * 𝒟.L) | torusBondChord M (m * 𝒟.L) q e ≤ r} :=
  measurableSet_le (sec_cont_bond _ e).measurable measurable_const

lemma sec_cont_edgeProf (t : ℝ) : Continuous (edgeProf t) := by
  unfold edgeProf
  exact Real.smoothTransition.continuous.comp (by fun_prop)

lemma sec_cont_chordCut (t : ℝ) : Continuous (chordCut t) := by
  unfold chordCut
  exact Real.smoothTransition.continuous.comp (by fun_prop)

lemma sec_cont_obsProf (W t : ℝ) : Continuous (obsProf W t) := by
  unfold obsProf
  exact Real.smoothTransition.continuous.comp (by fun_prop)

/-! ### The profiles -/

lemma sec_bdd_edge (e : TorusBond (m * 𝒟.L)) :
    SecBdd fun q : TorusConfig M (m * 𝒟.L) => edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e) :=
  SecBdd.of_cont ((sec_cont_edgeProf _).comp (sec_cont_bond _ e))

lemma sec_bdd_obs (h : 𝒟.SecOK) (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Y : TorusSite m) :
    SecBdd fun q : TorusConfig M (m * 𝒟.L) => obsProf 𝒟.W 𝒟.t (𝒟.secGap m V tag q Y) :=
  sec_bdd_all h tag (F := fun x => obsProf 𝒟.W 𝒟.t (M.chordDist (V Y) (x.2.1 Y)))
    ((sec_cont_obsProf _ _).comp (sec_cont_chord M continuous_const
      ((sec_cont_at Y).comp (continuous_fst.comp continuous_snd))))

lemma sec_test_set (e : TorusBond (m * 𝒟.L)) (cb : Finset (TorusBond (m * 𝒟.L))) :
    MeasurableSet {q : TorusConfig M (m * 𝒟.L) | e ∈ cb ↔ 𝒟.t < torusBondChord M (m * 𝒟.L) q e} := by
  have h1 : MeasurableSet {q : TorusConfig M (m * 𝒟.L) | 𝒟.t < torusBondChord M (m * 𝒟.L) q e} :=
    measurableSet_lt measurable_const (sec_cont_bond _ e).measurable
  by_cases he : e ∈ cb
  · simpa only [he, true_iff] using h1
  · have h2 : {q : TorusConfig M (m * 𝒟.L) | e ∈ cb ↔ 𝒟.t < torusBondChord M (m * 𝒟.L) q e} =
        {q | 𝒟.t < torusBondChord M (m * 𝒟.L) q e}ᶜ := by
      ext q; simp [he]
    rw [h2]; exact h1.compl

lemma sec_bdd_freeNoise (h : 𝒟.SecOK) (V : TorusConfig M m) (Y : TorusSite m) :
    SecBdd fun q : TorusConfig M (m * 𝒟.L) => 𝒟.freeNoise m V q Y := by
  unfold freeNoise
  refine SecBdd.ite (sec_tube_set Y) ?_ (SecBdd.const 0)
  have hc : Continuous fun x : 𝒟.SecAll m => 𝒟.model.blockMean m x.1 Y - M.ρ (x.2.2 Y) :=
    sec_cont_sub ((sec_cont_mean Y).comp continuous_fst)
      (sec_cont_rho M ((sec_cont_at Y).comp (continuous_snd.comp continuous_snd)))
  refine SecBdd.mul ?_ ?_
  · exact sec_bdd_all h (fun _ => (⟨0, NeZero.pos _⟩, ⟨0, NeZero.pos _⟩)) (F := fun x => Real.smoothTransition
      ((9 / 16 - frobNormSq (𝒟.model.blockMean m x.1 Y - M.ρ (x.2.2 Y)) / 𝒟.spec.δ ^ 2) / (5 / 16)))
      (Real.smoothTransition.continuous.comp
        ((continuous_const.sub ((sec_cont_sq hc).div_const _)).div_const _))
  · exact sec_bdd_all h (fun _ => (⟨0, NeZero.pos _⟩, ⟨0, NeZero.pos _⟩))
      (F := fun x => obsProf 𝒟.W 𝒟.t (M.chordDist (V Y) (x.2.2 Y)))
      ((sec_cont_obsProf _ _).comp (sec_cont_chord M continuous_const
        ((sec_cont_at Y).comp (continuous_snd.comp continuous_snd))))

/-! ### The rows -/

lemma sec_mask_set (n : ℕ) [NeZero n] (t R : ℝ) (φ : TorusSite n → TorusSite n) (e : TorusBond n) :
    MeasurableSet {q : TorusConfig M n | printedBondMask M n t R (fun y => q (φ y)) e = true} := by
  have h1 : {q : TorusConfig M n | printedBondMask M n t R (fun y => q (φ y)) e = true} =
      ⋂ f : TorusBond n, {q | torusBondChord M n (fun y => q (φ y)) f ≤
        t * Real.exp ((symmBondDist n e f : ℝ) / R)} := by
    ext q; simp [printedBondMask]
  rw [h1]
  refine MeasurableSet.iInter fun f => measurableSet_le (Continuous.measurable ?_) measurable_const
  exact sec_cont_chord M (sec_cont_at _) (sec_cont_at _)

lemma sec_bdd_rowF (V : TorusConfig M m) (f : FineRow m 𝒟.L) :
    SecBdd fun q : TorusConfig M (m * 𝒟.L) => 𝒟.model.rowF m 𝒟.d0 𝒟.t 𝒟.t' V q f := by
  have hX := sec_cont_fine (𝒟 := 𝒟) f
  have hc : Continuous fun q : TorusConfig M (m * 𝒟.L) => 𝒟.model.rowChord (𝒟.model.fineStack m q f) :=
    continuous_const.mul (Real.continuous_sqrt.comp (sec_cont_sq hX))
  unfold StepModel.rowF StepModel.rowEnergy
  refine SecBdd.add (SecBdd.sub ?_ (SecBdd.of_cont (sec_cont_inner continuous_const hX))) (SecBdd.const _)
  refine SecBdd.ite_const (fun _ => SecBdd.ite (measurableSet_le hc.measurable measurable_const)
    (SecBdd.of_cont ((sec_cont_sq hX).div_const _)) (SecBdd.of_cont ((continuous_const.mul hc).div_const _)))
    fun _ => SecBdd.ite (sec_mask_set _ _ _ _ _) (SecBdd.of_cont ((sec_cont_sq hX).div_const _)) (SecBdd.const 0)

omit [NeZero m] in
lemma sec_cont_obsStack (V : TorusConfig M m) (o : ObsRow m) :
    Continuous fun x : 𝒟.SecAll m => ((StepModel.rowWeight : ℝ) : ℂ) • (M.ρ (V (coarseTurn m o.1 o.2)) -
      M.ρ (x.2.1 (coarseTurn m o.1 o.2))) :=
  sec_cont_smul _ (sec_cont_sub continuous_const (sec_cont_rho M
    ((sec_cont_at _).comp (continuous_fst.comp continuous_snd))))

lemma sec_bdd_rowB (h : 𝒟.SecOK) (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (o : ObsRow m) :
    SecBdd fun q : TorusConfig M (m * 𝒟.L) => 𝒟.model.rowB m 𝒟.t' V q tag o :=
  sec_bdd_all h tag (F := fun x => frobNormSq (((StepModel.rowWeight : ℝ) : ℂ) •
      (M.ρ (V (coarseTurn m o.1 o.2)) - M.ρ (x.2.1 (coarseTurn m o.1 o.2))) -
        𝒟.model.wOf m (𝒟.model.zeta m 𝒟.t' V) o) / 2)
    ((sec_cont_sq (sec_cont_sub (sec_cont_obsStack V o) continuous_const)).div_const _)

lemma sec_bdd_rowU (h : 𝒟.SecOK) (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (E : CoarseRow m) :
    SecBdd fun q : TorusConfig M (m * 𝒟.L) => 𝒟.model.rowU m 𝒟.t' V q tag E := by
  refine sec_bdd_all h tag (F := fun x => frobInner (𝒟.model.zeta m 𝒟.t' V E)
    (((∑ e : Fin 4 × TorusSite (m * 𝒟.L), (𝒟.model.kerMf m e E.2 : ℂ) • 𝒟.model.fineStack m x.1 (E.1, e)) +
      ∑ Y : TorusSite m, (𝒟.model.kerMc m Y E.2 : ℂ) • (((StepModel.rowWeight : ℝ) : ℂ) •
        (M.ρ (V (coarseTurn m E.1 Y)) - M.ρ (x.2.1 (coarseTurn m E.1 Y))))) - 𝒟.model.coarseStack m V E)) ?_
  exact sec_cont_inner continuous_const (sec_cont_sub (sec_cont_add (continuous_finsetSum _ fun e _ =>
    sec_cont_smul _ ((sec_cont_fine (𝒟 := 𝒟) (E.1, e)).comp continuous_fst)) (continuous_finsetSum _ fun Y _ =>
      sec_cont_smul _ (sec_cont_obsStack V (E.1, Y)))) continuous_const)

lemma sec_bdd_assigned (h : 𝒟.SecOK) (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (Pt : Finset (Seed m 𝒟.L)) : SecBdd fun q : TorusConfig M (m * 𝒟.L) =>
      𝒟.model.assignedRows m 𝒟.d0 𝒟.t 𝒟.t' 𝒟.R V q tag Pt := by
  unfold StepModel.assignedRows
  refine ((SecBdd.sum _ fun f _ => ?_).add (SecBdd.sum _ fun o _ => ?_)).add (SecBdd.sum _ fun E _ => ?_)
  · exact SecBdd.ite_const (fun _ => sec_bdd_rowF V f) fun _ => SecBdd.const 0
  · exact SecBdd.ite_const (fun _ => sec_bdd_rowB h V tag o) fun _ => SecBdd.const 0
  · exact SecBdd.ite_const (fun _ => ((SecBdd.const _).add (sec_bdd_rowU h V tag E)).add (SecBdd.const _))
      fun _ => SecBdd.const 0

/-- The vertex of a coarse row without its cutoff. -/
lemma sec_bdd_coarseVertex (h : 𝒟.SecOK) (V : TorusConfig M m) (E : CoarseRow m) :
    SecBdd fun q : TorusConfig M (m * 𝒟.L) => 𝒟.b * frobInner (𝒟.model.coarseStack m V E)
      (∑ Y : TorusSite m, (𝒟.model.kerMc m Y E.2 : ℂ) •
        (((StepModel.rowWeight : ℝ) : ℂ) • 𝒟.model.projError m q (coarseTurn m E.1 Y))) := by
  refine sec_bdd_all h (fun _ => (⟨0, NeZero.pos _⟩, ⟨0, NeZero.pos _⟩)) (F := fun x => 𝒟.b *
    frobInner (𝒟.model.coarseStack m V E) (∑ Y : TorusSite m, (𝒟.model.kerMc m Y E.2 : ℂ) •
      (((StepModel.rowWeight : ℝ) : ℂ) • (𝒟.model.blockMean m x.1 (coarseTurn m E.1 Y) -
        M.ρ (x.2.2 (coarseTurn m E.1 Y)))))) ?_
  exact continuous_const.mul (sec_cont_inner continuous_const (continuous_finsetSum _ fun Y _ =>
    sec_cont_smul _ (sec_cont_smul _ (sec_cont_sub ((sec_cont_mean _).comp continuous_fst)
      (sec_cont_rho M ((sec_cont_at _).comp (continuous_snd.comp continuous_snd)))))))

lemma sec_bdd_defect (h : 𝒟.SecOK) (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (E : CoarseRow m) : SecBdd fun q : TorusConfig M (m * 𝒟.L) => 𝒟.defectAt m 𝒟.t' V q tag E := by
  unfold defectAt
  exact (((SecBdd.const _).add (sec_bdd_rowU h V tag E)).add (SecBdd.const _)).const_mul _ |>.sub
    (sec_bdd_coarseVertex h V E)

lemma sec_bdd_resF (V : TorusConfig M m) (f : FineRow m 𝒟.L) :
    SecBdd fun q : TorusConfig M (m * 𝒟.L) => frobNormSq (𝒟.model.resF m V q f) := by
  refine SecBdd.of_cont (sec_cont_sq ?_)
  unfold StepModel.resF
  exact sec_cont_mmul (sec_cont_sub (sec_cont_fine f) continuous_const) continuous_const

lemma sec_bdd_resO (h : 𝒟.SecOK) (V : TorusConfig M m) (o : ObsRow m) :
    SecBdd fun q : TorusConfig M (m * 𝒟.L) => frobNormSq (𝒟.model.resO m V q o) := by
  refine sec_bdd_all h (fun _ => (⟨0, NeZero.pos _⟩, ⟨0, NeZero.pos _⟩)) (F := fun x => frobNormSq
    ((((StepModel.rowWeight : ℝ) : ℂ) • (M.ρ (V (coarseTurn m o.1 o.2)) - M.ρ (x.2.2 (coarseTurn m o.1 o.2))) -
      𝒟.model.wOf m (𝒟.model.coarseStack m V) o) * (M.ρ (V (coarseTurn m o.1 o.2)))ᴴ)) ?_
  exact sec_cont_sq (sec_cont_mmul (sec_cont_sub (sec_cont_smul _ (sec_cont_sub continuous_const
    (sec_cont_rho M ((sec_cont_at _).comp (continuous_snd.comp continuous_snd))))) continuous_const) continuous_const)

/-! ### The tails -/

lemma sec_bdd_pair (k₁ k₂ : TorusSite (m * 𝒟.L) → ℝ) (site φ : TorusSite (m * 𝒟.L) → TorusSite (m * 𝒟.L))
    (J : Finset (TorusSite (m * 𝒟.L))) :
    SecBdd fun q : TorusConfig M (m * 𝒟.L) => pairPart k₁ k₂ site (fun y => M.ρ (q (φ y))) J := by
  unfold pairPart
  refine SecBdd.sum _ fun y _ => SecBdd.sum _ fun z _ => SecBdd.ite_const (fun _ => SecBdd.const_mul _ ?_)
    fun _ => SecBdd.const 0
  exact SecBdd.of_cont (sec_cont_inner (sec_cont_rho M (sec_cont_at _)) (sec_cont_rho M (sec_cont_at _)))

lemma sec_bdd_inTailAt (Pt : Finset (Seed m 𝒟.L)) (f : FineRow m 𝒟.L) (J : Finset (TorusSite (m * 𝒟.L)))
    (far : Bool) : SecBdd fun q : TorusConfig M (m * 𝒟.L) => 𝒟.inTailAt m Pt q f J far := by
  unfold inTailAt
  refine SecBdd.ite ?_ ((sec_bdd_pair _ _ _ _ J).const_mul _) (SecBdd.const 0)
  by_cases h2 : 2 ≤ (f.2.1 : ℕ)
  · by_cases h3 : ∃ e, 𝒟.inSeed m Pt e ∧ SeedWithin m 𝒟.L 𝒟.R {fineTurn m 𝒟.L f.1 f.2.2} (.inl e)
    · simp only [h2, h3, true_and, true_implies]
      exact sec_mask_set (M := M) _ _ _ (fineTurn m 𝒟.L f.1) _
    · simp [h2, h3]
  · simp [h2]

/-! ### Lists and errors -/

omit [NeZero m] in
lemma sec_meas_anchor (x : TorusSite (m * 𝒟.L)) :
    Measurable fun q : TorusConfig M (m * 𝒟.L) => anchoredCfg q x :=
  measurable_pi_iff.2 fun z => measurable_pi_apply (x + projTorus (m * 𝒟.L) z)

lemma sec_bdd_coord (x : TorusSite (m * 𝒟.L)) (z : LatticeSite) (a : Fin M.dim) :
    SecBdd fun q : TorusConfig M (m * 𝒟.L) => relCoord M 𝒟.T (anchoredCfg q x) z a := by
  refine SecBdd.of_cont ?_
  unfold relCoord anchoredCfg
  exact sec_cont_inner continuous_const (sec_cont_sub (sec_cont_mmul (sec_cont_rho M (sec_cont_at _))
    (sec_cont_rho M (sec_cont_at _)).matrix_conjTranspose) continuous_const)

lemma sec_bdd_compS (x : TorusSite (m * 𝒟.L)) :
    SecBdd fun q : TorusConfig M (m * 𝒟.L) => compS M 𝒟.T (anchoredCfg q x) := by
  unfold compS
  exact (SecBdd.sum _ fun e _ => SecBdd.sum _ fun a _ => (sec_bdd_coord x e a).pow 2).const_mul _

lemma sec_bdd_packet (x : TorusSite (m * 𝒟.L)) (rs : LatticeSite × LatticeSite) :
    SecBdd fun q : TorusConfig M (m * 𝒟.L) => quadPacket M 𝒟.T (anchoredCfg q x) rs := by
  unfold quadPacket
  exact ((SecBdd.sum _ fun g _ => SecBdd.sum _ fun a _ =>
    (sec_bdd_coord x _ a).mul (sec_bdd_coord x _ a)).const_mul _).sub ((sec_bdd_compS x).const_mul _)

lemma sec_bdd_lists {mask : (LatticeSite → M.G) → ℝ → Prop} (hm : Extract.GoodMask M 𝒟.R mask)
    (x : TorusSite (m * 𝒟.L)) : SecBdd fun q : TorusConfig M (m * 𝒟.L) =>
      listsAt 𝒟.T 𝒟.lists 𝒟.b (mask (anchoredCfg q x)) (anchoredCfg q x) := by
  have hset : ∀ u : ℝ, MeasurableSet {q : TorusConfig M (m * 𝒟.L) | mask (anchoredCfg q x) u} := fun u =>
    sec_meas_anchor x (hm.meas u)
  have hcol : ∀ {n : ℕ} (c : ColorList M n σ), SecBdd fun q : TorusConfig M (m * 𝒟.L) =>
      evalColor 𝒟.T c (mask (anchoredCfg q x)) (anchoredCfg q x) := by
    intro n c
    simp_rw [Extract.evalColor_eq_sum hm]
    exact SecBdd.sum _ fun p _ => SecBdd.const_mul _ (SecBdd.ite (hset _)
      (SecBdd.prod _ fun i _ => sec_bdd_coord x _ _) (SecBdd.const 0))
  have hquad : ∀ c : FullQuadCoeffSpace σ, SecBdd fun q : TorusConfig M (m * 𝒟.L) =>
      evalQuad 𝒟.T c (mask (anchoredCfg q x)) (anchoredCfg q x) := by
    intro c
    simp_rw [Extract.evalQuad_eq_sum hm]
    exact SecBdd.sum _ fun p _ => SecBdd.const_mul _ (SecBdd.ite (hset _) (sec_bdd_packet x p) (SecBdd.const 0))
  unfold listsAt
  exact (((((((hcol _).const_mul _).add (hquad _)).add ((hcol _).const_mul _)).add (hcol _)).add
    ((hcol _).const_mul _)).add (hcol _)).add ((hquad _).const_mul _)

lemma sec_good_set (x : TorusSite (m * 𝒟.L)) (r : ℝ) (X : Finset LatticeSite) :
    MeasurableSet {q : TorusConfig M (m * 𝒟.L) | GoodOn M r X (anchoredCfg q x)} := by
  have h1 : {q : TorusConfig M (m * 𝒟.L) | GoodOn M r X (anchoredCfg q x)} =
      ⋂ e ∈ (X ×ˢ (Finset.univ : Finset Bool)).filter (fun e : LatticeBond => latBondTip e ∈ X),
        {q | latBondChord M (anchoredCfg q x) e ≤ r} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨fun hg e he => hg e he.1 he.2, fun hg e h1 h2 => hg e ⟨h1, h2⟩⟩
  rw [h1]
  refine Finset.measurableSet_biInter _ fun e _ => measurableSet_le (Continuous.measurable ?_) measurable_const
  exact sec_cont_chord M (sec_cont_at _) (sec_cont_at _)

lemma sec_goodTorus_set (r : ℝ) (X : Finset (TorusSite (m * 𝒟.L))) :
    MeasurableSet {q : TorusConfig M (m * 𝒟.L) | GoodOnTorus M (m * 𝒟.L) r X q} := by
  have h1 : {q : TorusConfig M (m * 𝒟.L) | GoodOnTorus M (m * 𝒟.L) r X q} =
      ⋂ e ∈ Finset.univ.filter (fun e : TorusBond (m * 𝒟.L) => bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X),
        {q | torusBondChord M (m * 𝒟.L) q e ≤ r} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hg e he => hg e he.1 he.2, fun hg e h1 h2 => hg e ⟨h1, h2⟩⟩
  rw [h1]
  exact Finset.measurableSet_biInter _ fun e _ => sec_chord_set e r

/-- Where the smooth cutoff of a chord does not vanish, the chord is below `4 t`. -/
lemma sec_chordCut_lt {t r : ℝ} (ht : 0 < t) (h : chordCut t r ≠ 0) : r < 4 * t := by
  by_contra hc
  refine h ?_
  unfold chordCut
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
  have h1 : 4 ≤ r ^ 2 / t ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [not_lt.1 hc]
  linarith

/-- The gate of a lattice graph is bounded, and where it does not vanish the graph is regular. -/
lemma sec_bdd_latGate (h : 𝒟.SecOK) (Pt : Finset (Seed m 𝒟.L)) (x : TorusSite (m * 𝒟.L)) (X : Finset LatticeSite) :
    (SecBdd fun q : TorusConfig M (m * 𝒟.L) => 𝒟.latGate m Pt q x X) ∧
      ∀ q, 𝒟.latGate m Pt q x X ≠ 0 → SmallOn M (4 * 𝒟.t) X (anchoredCfg q x) := by
  constructor
  · unfold latGate
    refine SecBdd.ite_const (fun _ => SecBdd.ite (sec_good_set x _ X) (SecBdd.const 1) (SecBdd.const 0)) fun _ => ?_
    unfold latCut
    refine SecBdd.prod _ fun e _ => SecBdd.of_cont ((sec_cont_chordCut _).comp ?_)
    exact sec_cont_chord M (sec_cont_at _) (sec_cont_at _)
  · intro q hq e h1 h2
    have ht := h.t_pos
    unfold latGate at hq
    split_ifs at hq with hs hg
    · linarith [hg e h1 h2]
    · exact absurd rfl hq
    · unfold latCut at hq
      rw [Finset.prod_ne_zero_iff] at hq
      exact sec_chordCut_lt ht (hq e (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, Finset.mem_univ _⟩, h2⟩))

lemma sec_bdd_torGate (h : 𝒟.SecOK) (Pt : Finset (Seed m 𝒟.L)) (X : Finset (TorusSite (m * 𝒟.L))) :
    (SecBdd fun q : TorusConfig M (m * 𝒟.L) => 𝒟.torGate m Pt q X) ∧
      ∀ q, 𝒟.torGate m Pt q X ≠ 0 → SmallOnTorus M (m * 𝒟.L) (4 * 𝒟.t) X q := by
  constructor
  · unfold torGate
    refine SecBdd.ite_const (fun _ => SecBdd.ite (sec_goodTorus_set _ X) (SecBdd.const 1) (SecBdd.const 0)) fun _ => ?_
    unfold torCut
    exact SecBdd.prod _ fun e _ => SecBdd.of_cont ((sec_cont_chordCut _).comp (sec_cont_bond _ e))
  · intro q hq e h1 h2
    have ht := h.t_pos
    unfold torGate at hq
    split_ifs at hq with hs hg
    · linarith [hg e h1 h2]
    · exact absurd rfl hq
    · unfold torCut at hq
      rw [Finset.prod_ne_zero_iff] at hq
      exact sec_chordCut_lt ht (hq e (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩))

/-- The value of a regular function is at most its norm. -/
lemma sec_c8_le {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {S : Type*} {dist : S → ℝ} {t : ℝ}
    {dom : Set (S → M.G)} {f : (S → M.G) → ℝ} {K : ℝ} (h : C8Bound M T dist t dom f K) {q : S → M.G}
    (hq : q ∈ dom) : |f q| ≤ K := by
  have h1 := (h 0 (fun i => i.elim0) (fun i => i.elim0) q hq).2 (by norm_num)
  rw [iteratedFDeriv_zero_apply] at h1
  have h2 : moveCfg M T (fun i : Fin 0 => i.elim0) 0 q = q := by
    funext x
    unfold moveCfg
    have : (fun a => ∑ i : Fin 0, (0 : Fin 0 → ℝ) i * (i.elim0 : S → Fin M.dim → ℝ) x a) = 0 := by
      funext a; simp
    rw [this, expG_zero, one_mul]
  rwa [h2] at h1

lemma sec_bdd_oldB (h : 𝒟.SecOK) (Pt : Finset (Seed m 𝒟.L)) (x : TorusSite (m * 𝒟.L)) (X : Finset LatticeSite)
    (s : ℕ) : SecBdd fun q : TorusConfig M (m * 𝒟.L) =>
      𝒟.latGate m Pt q x X * 𝒟.S.err.bulk X s (anchoredCfg q x) := by
  obtain ⟨h1, h2⟩ := sec_bdd_latGate h Pt x X
  exact SecBdd.cut_mul h1 ((h.state.err_reg.bulk_meas X s).comp (sec_meas_anchor x)) fun q hq =>
    sec_c8_le (h.norms.errB_bound X s) (h2 q hq)

/-- A series of bounded measurable functions with a summable bound. -/
lemma sec_bdd_tsum {Ω : Type*} [MeasurableSpace Ω] {F : ℕ → Ω → ℝ} {N : ℕ → ℝ} (hF : ∀ s, Measurable (F s))
    (hN : Summable N) (hb : ∀ s ω, |F s ω| ≤ N s) : SecBdd fun ω => ∑' s, F s ω := by
  have hs : ∀ ω, Summable fun s => F s ω := fun ω => Summable.of_norm_bounded hN fun s => hb s ω
  refine ⟨?_, ∑' s, N s, fun ω => ?_⟩
  · refine measurable_of_tendsto_metrizable (f := fun n ω => ∑ s ∈ Finset.range n, F s ω)
      (fun n => Finset.measurable_sum _ fun s _ => hF s) (tendsto_pi_nhds.2 fun ω => ?_)
    exact (hs ω).hasSum.tendsto_sum_nat
  · exact (norm_tsum_le_tsum_norm (hs ω).norm).trans ((hs ω).norm.tsum_le_tsum (fun s => hb s ω) hN)

lemma sec_bdd_oldW (h : 𝒟.SecOK) (hm : 𝒟.Period m) (Pt : Finset (Seed m 𝒟.L)) (x : TorusSite (m * 𝒟.L))
    (X : Finset (TorusSite (m * 𝒟.L))) : SecBdd fun q : TorusConfig M (m * 𝒟.L) =>
      𝒟.torGate m Pt q X * ∑' s : ℕ, 𝒟.S.err.wind (m * 𝒟.L) x X s q := by
  obtain ⟨h1, h2⟩ := sec_bdd_torGate h Pt X
  obtain ⟨A, hA0, hA⟩ := h1.exists_nonneg
  have hp := h.period m hm
  have hsum : Summable fun s : ℕ => 𝒟.N.errW (m * 𝒟.L) x (X, s) := by
    refine secv_summable (A := classExponent) (cap := errCap 𝒟.H) (N := fun s => 𝒟.N.errW (m * 𝒟.L) x (X, s))
      (by norm_num [classExponent]) (fun s => h.norms.errW_nonneg _ _ _)
      (fun s => (abs_of_nonneg (h.norms.errW_nonneg _ _ _)).le) fun Λ => ?_
    have h3 := h.norms.errW_sum (m * 𝒟.L) hp x (Λ.map ⟨fun s : ℕ => (X, s), fun a b hab => (Prod.ext_iff.1 hab).2⟩)
    rw [Finset.sum_map] at h3
    exact h3
  simp_rw [← tsum_mul_left]
  refine sec_bdd_tsum (N := fun s => A * 𝒟.N.errW (m * 𝒟.L) x (X, s))
    (fun s => h1.1.mul (h.state.err_reg.wind_meas (m * 𝒟.L) hp x X s)) (hsum.mul_left A) fun s q => ?_
  by_cases hq : 𝒟.torGate m Pt q X = 0
  · rw [hq, zero_mul, abs_zero]
    exact mul_nonneg hA0 (h.norms.errW_nonneg _ _ _)
  · rw [abs_mul]
    exact mul_le_mul (hA q) (sec_c8_le (h.norms.errW_bound (m * 𝒟.L) hp x X s) (h2 q hq)) (abs_nonneg _) hA0

lemma sec_bdd_cov (h : 𝒟.SecOK) (hm : 𝒟.Period m) (α : Atom m 𝒟.L) :
    SecBdd fun q : TorusConfig M (m * 𝒟.L) => 𝒟.secCov m q α := by
  have hp := h.period m hm
  cases α with
  | covB x X D s g =>
    refine SecBdd.ite_const (fun _ => SecBdd.div_const ?_ _) fun _ => SecBdd.const 0
    exact ⟨(h.state.cov_reg.bulk_meas X.1 D.1 s).comp (sec_meas_anchor x), _,
      fun q => h.norms.covB_bound X.1 D.1 s _⟩
  | covW X D =>
    change SecBdd fun q => ∑' s : ℕ, 𝒟.S.cov.wind (m * 𝒟.L) X D s q
    by_cases hX : X.Nonempty
    · obtain ⟨x, hx⟩ := hX
      have hsum : Summable fun s : ℕ => 𝒟.N.covW (m * 𝒟.L) ((X, D), s) := by
        refine secv_summable (A := classExponent) (cap := covCap 𝒟.P 𝒟.H)
          (N := fun s => 𝒟.N.covW (m * 𝒟.L) ((X, D), s))
          (by norm_num [classExponent]) (fun s => h.norms.covW_nonneg _ _)
          (fun s => (abs_of_nonneg (h.norms.covW_nonneg _ _)).le) fun Λ => ?_
        have h3 := h.norms.covW_sum (m * 𝒟.L) hp x
          (Λ.map ⟨fun s : ℕ => ((X, D), s), fun a b hab => (Prod.ext_iff.1 hab).2⟩)
        rw [Finset.filter_true_of_mem fun l hl => by
          obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hl
          exact hx, Finset.sum_map] at h3
        exact h3
      exact sec_bdd_tsum (fun s => h.state.cov_reg.wind_meas (m * 𝒟.L) hp X D s) hsum
        fun s q => h.norms.covW_bound (m * 𝒟.L) hp X D s q
    · have h0 : ∀ s, 𝒟.S.cov.wind (m * 𝒟.L) X D s = 0 := fun s => by
        by_contra hne
        exact hX (h.state.cov_reg.wind_shape (m * 𝒟.L) hp X D s hne).2.2.1
      have h1 : (fun q : TorusConfig M (m * 𝒟.L) => ∑' s : ℕ, 𝒟.S.cov.wind (m * 𝒟.L) X D s q) = fun _ => 0 := by
        funext q
        simp [h0]
      rw [h1]
      exact SecBdd.const 0
  | _ => exact SecBdd.const 0

end GasData

end PCMMassGap
