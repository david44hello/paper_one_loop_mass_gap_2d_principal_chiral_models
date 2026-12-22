-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactCore30B
import Mathlib

/-!
# Section 3, the gas of one step: measurability of the letters and of the core

All data (output spins, frozen spins, Gaussian field) may depend on a parameter in a measurable way.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-! ### 1. Matrix valued functions -/

/-- Entrywise measurable matrix function. -/
def exa_MM {Ω : Type*} [MeasurableSpace Ω] {A : Type*} {R : Type*} [MeasurableSpace R] (F : Ω → Matrix A A R) : Prop :=
  ∀ i j, Measurable fun ω => F ω i j

section Mat

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {F G : Ω → Matrix (Fin N) (Fin N) ℂ}

lemma exa_MM.const (A : Matrix (Fin N) (Fin N) ℂ) : exa_MM fun _ : Ω => A := fun _ _ => measurable_const

lemma exa_MM.add (hF : exa_MM F) (hG : exa_MM G) : exa_MM fun ω => F ω + G ω := fun i j => (hF i j).add (hG i j)

lemma exa_MM.sub (hF : exa_MM F) (hG : exa_MM G) : exa_MM fun ω => F ω - G ω := fun i j => (hF i j).sub (hG i j)

lemma exa_MM.smul (c : ℂ) (hF : exa_MM F) : exa_MM fun ω => c • F ω := fun i j => (hF i j).const_mul c

lemma exa_MM.smul' {c : Ω → ℝ} (hc : Measurable c) (hF : exa_MM F) : exa_MM fun ω => (c ω : ℂ) • F ω := fun i j =>
  (Complex.measurable_ofReal.comp hc).mul (hF i j)

lemma exa_MM.conjTranspose (hF : exa_MM F) : exa_MM fun ω => (F ω)ᴴ := fun i j =>
  Complex.continuous_conj.measurable.comp (hF j i)

lemma exa_MM.mul (hF : exa_MM F) (hG : exa_MM G) : exa_MM fun ω => F ω * G ω := fun i j => by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (hF i k).mul (hG k j)

lemma exa_MM.sum {κ : Type*} (S : Finset κ) {F : κ → Ω → Matrix (Fin N) (Fin N) ℂ} (h : ∀ k ∈ S, exa_MM (F k)) :
    exa_MM fun ω => ∑ k ∈ S, F k ω := fun i j => by
  simp only [Matrix.sum_apply]
  exact Finset.measurable_sum _ fun k hk => h k hk i j

lemma exa_MM.ite {p : Ω → Prop} (hp : MeasurableSet {ω | p ω}) (hF : exa_MM F) (hG : exa_MM G) :
    exa_MM fun ω => if p ω then F ω else G ω := fun i j => by
  have h : (fun ω => (if p ω then F ω else G ω) i j) = fun ω => if p ω then F ω i j else G ω i j := by
    funext ω; split_ifs <;> rfl
  rw [h]
  exact Measurable.ite hp (hF i j) (hG i j)

lemma exa_MM.frobInner (hF : exa_MM F) (hG : exa_MM G) :
    Measurable fun ω => PCMMassGap.frobInner (F ω) (G ω) := by
  unfold PCMMassGap.frobInner Matrix.trace
  simp only [Matrix.diag_apply]
  exact Complex.measurable_re.comp (Finset.measurable_sum _ fun i _ => (hF.conjTranspose.mul hG) i i)

lemma exa_MM.frobNormSq (hF : exa_MM F) : Measurable fun ω => PCMMassGap.frobNormSq (F ω) := hF.frobInner hF

lemma exa_mm_rho {M : PCMGroupRep} {g : Ω → M.G} (hg : Measurable g) : exa_MM fun ω => M.ρ (g ω) := fun i j =>
  ((M.ρ_continuous.matrix_elem i j).measurable).comp hg

/-- Entries of the differential of the exponential. -/
lemma exa_dexp_meas {d : ℕ} {A : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : exa_MM A) :
    exa_MM fun ω => dexpSeries d (A ω) 1 := by
  intro a b
  letI := Matrix.linftyOpNormedRing (n := Fin d) (α := ℝ)
  letI := Matrix.linftyOpNormedAlgebra (n := Fin d) (R := ℝ) (α := ℝ)
  have hpow : ∀ k : ℕ, exa_MM fun ω => A ω ^ k := by
    intro k
    induction k with
    | zero => intro i j; simp only [pow_zero]; exact measurable_const
    | succ k ih =>
      intro i j
      simp only [pow_succ, Matrix.mul_apply]
      exact Finset.measurable_sum _ fun l _ => (ih i l).mul (hA l j)
  have hlim : ∀ ω, Filter.Tendsto (fun N => (∑ k ∈ Finset.range N,
      ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • A ω ^ k) a b) Filter.atTop (nhds (dexpSeries d (A ω) 1 a b)) := by
    intro ω
    have hsumm : Summable fun k : ℕ => ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • A ω ^ k := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_norm_bounded (g := fun k : ℕ => ‖A ω‖ ^ (k + 1) / ((k + 1).factorial : ℝ))
        ((summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial ‖A ω‖)) fun k => ?_
      rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast, div_mul_eq_mul_div, one_mul]
      have h1 : ((k + 1).factorial : ℝ) ≤ ((k + 1 + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ _)
      exact div_le_div₀ (by positivity) (norm_pow_le' _ (Nat.succ_pos _)) (by positivity) h1
    have heval_cont : Continuous (fun B : Matrix (Fin d) (Fin d) ℝ => B a b) := by
      refine Metric.continuous_iff.mpr fun B ε hε => ⟨ε, hε, fun B' hB' => ?_⟩
      rw [dist_eq_norm] at hB' ⊢
      have hle : ‖(B' - B) a b‖ ≤ ‖B' - B‖ := by
        have h1 : ‖(B' - B) a b‖ ≤ ∑ c : Fin d, ‖(B' - B) a c‖ :=
          Finset.single_le_sum (f := fun c => ‖(B' - B) a c‖) (fun c _ => norm_nonneg _) (Finset.mem_univ b)
        have h2 : ∑ c : Fin d, ‖(B' - B) a c‖ ≤ ‖B' - B‖ := by
          rw [Matrix.linfty_opNorm_def]
          have hsup : (∑ c : Fin d, ‖(B' - B) a c‖₊) ≤
              Finset.univ.sup (fun r : Fin d => ∑ c : Fin d, ‖(B' - B) r c‖₊) :=
            Finset.le_sup (f := fun r : Fin d => ∑ c : Fin d, ‖(B' - B) r c‖₊) (Finset.mem_univ a)
          simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.mpr hsup
        linarith
      simpa [Matrix.sub_apply] using lt_of_le_of_lt hle hB'
    exact heval_cont.continuousAt.tendsto.comp hsumm.hasSum.tendsto_sum_nat
  refine measurable_of_tendsto_metrizable (fun N => ?_) (tendsto_pi_nhds.mpr hlim)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.measurable_sum _ fun k _ => (hpow k a b).const_mul _

lemma exa_det_meas {d : ℕ} {A : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : exa_MM A) : Measurable fun ω => (A ω).det := by
  simp only [Matrix.det_apply]
  exact Finset.measurable_sum _ fun s _ => (Finset.measurable_prod _ fun i _ => hA _ _).const_smul _

end Mat

/-! ### 2. Rows of a step -/

/-- Measurability of the parts of a step that are not explicit: the projection of the block means, and the old
labels. -/
structure exa_MeasHyp {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] : Prop where
  proj : Measurable fun cfg : (Fin 𝒟.L × Fin 𝒟.L) → M.G => 𝒟.spec.proj (blockMatrixMean M 𝒟.spec cfg)
  err : ∀ X k, Measurable (𝒟.S.err.bulk X k)
  errW : ∀ x X k, Measurable (𝒟.S.err.wind (m * 𝒟.L) x X k)
  cov : ∀ X D k, Measurable (𝒟.S.cov.bulk X D k)
  covW : ∀ X D k, Measurable (𝒟.S.cov.wind (m * 𝒟.L) X D k)
  exp : Continuous (expG M 𝒟.T)

section Rows

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m] {Ω : Type*} [MeasurableSpace Ω]
  {V : Ω → TorusConfig M m} (hV : ∀ Y, Measurable fun ω => V ω Y) {q : Ω → TorusConfig M (m * 𝒟.L)}
  (hq : ∀ x, Measurable fun ω => q ω x)

include hV in
lemma exa_m_coarseStack (E : CoarseRow m) : exa_MM fun ω => 𝒟.model.coarseStack m (V ω) E := by
  unfold StepModel.coarseStack
  exact (exa_MM.sum _ fun Y _ => (exa_mm_rho (hV _)).smul _).smul _

include hq in
lemma exa_m_fineStack (f : FineRow m 𝒟.L) : exa_MM fun ω => 𝒟.model.fineStack m (q ω) f := by
  unfold StepModel.fineStack
  exact (exa_MM.sum _ fun Y _ => (exa_mm_rho (hq _)).smul _).smul _

lemma exa_m_nuOf {ζ : Ω → CoarseRow m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hζ : ∀ E, exa_MM fun ω => ζ ω E)
    (f : FineRow m 𝒟.L) : exa_MM fun ω => 𝒟.model.nuOf m (ζ ω) f := by
  unfold StepModel.nuOf
  exact exa_MM.sum _ fun Y _ => (hζ _).smul _

lemma exa_m_wOf {ζ : Ω → CoarseRow m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hζ : ∀ E, exa_MM fun ω => ζ ω E)
    (o : ObsRow m) : exa_MM fun ω => 𝒟.model.wOf m (ζ ω) o := by
  unfold StepModel.wOf
  exact exa_MM.sum _ fun Y _ => (hζ _).smul _

lemma exa_m_adjOf {A : Ω → FineRow m 𝒟.L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    {B : Ω → ObsRow m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hA : ∀ f, exa_MM fun ω => A ω f)
    (hB : ∀ o, exa_MM fun ω => B ω o) (E : CoarseRow m) : exa_MM fun ω => 𝒟.model.adjOf m (A ω) (B ω) E := by
  unfold StepModel.adjOf
  exact (exa_MM.sum _ fun Y _ => (hA _).smul _).add (exa_MM.sum _ fun Y _ => (hB _).smul _)

include hq in
lemma exa_m_read (Y : TorusSite m) : Measurable fun ω => readTorusBlock m 𝒟.L Y (q ω) :=
  measurable_pi_iff.2 fun p => hq _

include hq in
lemma exa_m_blockMean (Y : TorusSite m) : exa_MM fun ω => 𝒟.model.blockMean m (q ω) Y := by
  unfold StepModel.blockMean blockMatrixMean
  exact exa_MM.sum _ fun p _ => (exa_mm_rho (hq _)).smul _

variable (hM : exa_MeasHyp 𝒟 m)

include hq hM in
lemma exa_m_proj (Y : TorusSite m) : Measurable fun ω => 𝒟.spec.proj (𝒟.model.blockMean m (q ω) Y) :=
  hM.proj.comp (exa_m_read hq Y)

include hq hM in
lemma exa_m_projError (Y : TorusSite m) : exa_MM fun ω => 𝒟.model.projError m (q ω) Y :=
  (exa_m_blockMean hq Y).sub (exa_mm_rho (exa_m_proj hq hM Y))

include hq in
lemma exa_m_tube (Y : TorusSite m) : MeasurableSet {ω | inObsTube M 𝒟.spec (readTorusBlock m 𝒟.L Y (q ω))} := by
  have hcont : Continuous fun cfg : (Fin 𝒟.L × Fin 𝒟.L) → M.G => blockMatrixMean M 𝒟.spec cfg := by
    unfold blockMatrixMean
    refine continuous_finsetSum _ fun p _ => ?_
    have h1 : Continuous fun cfg : (Fin 𝒟.L × Fin 𝒟.L) → M.G => M.ρ (cfg p) :=
      M.ρ_continuous.comp (continuous_apply p)
    exact h1.const_smul (𝒟.spec.b_wt p : ℂ)
  have hfrob : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => frobNormSq A) := by
    unfold frobNormSq frobInner
    exact Complex.continuous_re.comp ((continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_trace)
  have hopen : IsOpen {cfg : (Fin 𝒟.L × Fin 𝒟.L) → M.G | inObsTube M 𝒟.spec cfg} := by
    have : {cfg : (Fin 𝒟.L × Fin 𝒟.L) → M.G | inObsTube M 𝒟.spec cfg} =
        ⋃ g : M.G, {cfg | frobNormSq (blockMatrixMean M 𝒟.spec cfg - M.ρ g) < 𝒟.spec.δ ^ 2} := by
      ext cfg; simp [inObsTube]
    rw [this]
    exact isOpen_iUnion fun g => isOpen_lt (hfrob.comp (hcont.sub continuous_const)) continuous_const
  exact (exa_m_read hq Y) hopen.measurableSet

include hV hq in
lemma exa_m_resF (f : FineRow m 𝒟.L) : exa_MM fun ω => 𝒟.model.resF m (V ω) (q ω) f := by
  unfold StepModel.resF
  exact ((exa_m_fineStack hq f).sub (exa_m_nuOf (fun E => exa_m_coarseStack hV E) f)).mul
    (exa_mm_rho (hV _)).conjTranspose

include hV hq hM in
lemma exa_m_resO (o : ObsRow m) : exa_MM fun ω => 𝒟.model.resO m (V ω) (q ω) o := by
  unfold StepModel.resO
  exact ((((exa_mm_rho (hV _)).sub (exa_mm_rho (exa_m_proj hq hM _))).smul _).sub
    (exa_m_wOf (fun E => exa_m_coarseStack hV E) o)).mul (exa_mm_rho (hV _)).conjTranspose

include hV hM in
lemma exa_m_affRow (i : GasData.Row m 𝒟.L) (a : Fin M.dim) : Measurable fun ω => 𝒟.affRow m (V ω) i a := by
  rcases i with f | o
  · exact (exa_MM.const _).frobInner (exa_m_resF hV (q := fun ω => StepModel.baseCfg m (V ω)) (fun x => hV _) f)
  · exact (exa_MM.const _).frobInner (exa_m_resO hV (q := fun ω => StepModel.baseCfg m (V ω)) (fun x => hV _) hM o)

lemma exa_m_linRow {ξ : Ω → TorusSite (m * 𝒟.L) → Fin M.dim → ℝ} (hξ : ∀ x a, Measurable fun ω => ξ ω x a)
    (i : GasData.Row m 𝒟.L) (a : Fin M.dim) : Measurable fun ω => 𝒟.linRow m (ξ ω) i a := by
  simp only [exa_linRow_eq]
  exact Finset.measurable_sum _ fun x _ => (hξ x a).const_mul _

lemma exa_m_gradRow {w : Ω → GasData.Row m 𝒟.L → Fin M.dim → ℝ} (hw : ∀ i a, Measurable fun ω => w ω i a)
    (x : TorusSite (m * 𝒟.L)) (a : Fin M.dim) : Measurable fun ω => 𝒟.gradRow m (w ω) x a :=
  Finset.measurable_sum _ fun i _ => (hw i a).const_mul _

lemma exa_smooth_meas : Measurable Real.smoothTransition := Real.smoothTransition.continuous.measurable

lemma exa_m_angleCut {d : ℕ} {ρ : ℝ} {ξ : Ω → Fin d → ℝ} (hξ : ∀ a, Measurable fun ω => ξ ω a) :
    Measurable fun ω => StepModel.angleCut ρ (ξ ω) := by
  unfold StepModel.angleCut
  exact exa_smooth_meas.comp (measurable_const.sub ((Finset.measurable_sum _ fun a _ => (hξ a).pow_const 2).div_const _))

variable {u : Ω → TorusConfig M (m * 𝒟.L)} (hu : ∀ x, Measurable fun ω => u ω x)
  {Z : Ω → GasData.Field M m 𝒟.L} (hZ : ∀ p, Measurable fun ω => Z ω p) (Pt : Finset (Seed m 𝒟.L))

include hV hu in
lemma exa_m_holeAngle (x : TorusSite (m * 𝒟.L)) (a : Fin M.dim) :
    Measurable fun ω => 𝒟.holeAngle m Pt (V ω) (u ω) x a := by
  unfold GasData.holeAngle
  by_cases hx : x ∈ 𝒟.hole m Pt
  · simp only [hx, if_true]
    have hg : Measurable fun ω => u ω x * (V ω (blockOfFine m 𝒟.L x))⁻¹ := (hu x).mul (hV _).inv
    have hψ : ∀ a, Measurable fun ω => 𝒟.chart.psi (u ω x * (V ω (blockOfFine m 𝒟.L x))⁻¹) a := fun a =>
      (measurable_pi_apply a).comp (𝒟.chart.psi_meas.comp hg)
    unfold GasData.frzAngle
    exact Measurable.ite (hg 𝒟.chart.W₀_open.measurableSet) ((exa_m_angleCut hψ).mul (hψ a)) measurable_const
  · simp only [hx, if_false]; exact measurable_const

include hV hu hM in
lemma exa_m_selAff (i : GasData.Row m 𝒟.L) (a : Fin M.dim) :
    Measurable fun ω => if 𝒟.selRow m Pt i then
      𝒟.affRow m (V ω) i a + 𝒟.linRow m (𝒟.holeAngle m Pt (V ω) (u ω)) i a else 0 := by
  by_cases h : 𝒟.selRow m Pt i
  · simp only [h, if_true]
    exact (exa_m_affRow hV hM i a).add (exa_m_linRow (fun x a => exa_m_holeAngle hV hu Pt x a) i a)
  · simp only [h, if_false]; exact measurable_const

include hV hu hM in
lemma exa_m_mean (x : TorusSite (m * 𝒟.L)) (a : Fin M.dim) :
    Measurable fun ω => 𝒟.mean m Pt (V ω) (u ω) x a := by
  unfold GasData.mean
  exact (Finset.measurable_sum _ fun y _ =>
    (exa_m_gradRow (fun i a => exa_m_selAff hV hM hu Pt i a) y a).const_mul _).neg

include hV hu hM in
lemma exa_m_statRow (i : GasData.Row m 𝒟.L) (a : Fin M.dim) :
    Measurable fun ω => 𝒟.statRow m Pt (V ω) (u ω) i a := by
  unfold GasData.statRow
  by_cases h : 𝒟.selRow m Pt i
  · simp only [h, if_true]
    exact ((exa_m_affRow hV hM i a).add (exa_m_linRow (fun x a => exa_m_holeAngle hV hu Pt x a) i a)).add
      (exa_m_linRow (fun x a => exa_m_mean hV hM hu Pt x a) i a)
  · simp only [h, if_false]; exact measurable_const

include hV hu hM hZ in
lemma exa_m_ang (x : TorusSite (m * 𝒟.L)) (a : Fin M.dim) :
    Measurable fun ω => 𝒟.ang m Pt (V ω) (u ω) (Z ω) x a := by
  unfold GasData.ang
  by_cases h : x ∈ 𝒟.hole m Pt
  · simp only [h, if_true]; exact exa_m_holeAngle hV hu Pt x a
  · simp only [h, if_false]; exact (exa_m_mean hV hM hu Pt x a).add ((hZ _).const_mul _)

include hV hu hM hZ in
lemma exa_m_spins (x : TorusSite (m * 𝒟.L)) : Measurable fun ω => 𝒟.spins m Pt (V ω) (u ω) (Z ω) x := by
  unfold GasData.spins
  by_cases h : x ∈ 𝒟.hole m Pt
  · simp only [h, if_true]; exact hu x
  · simp only [h, if_false]
    exact (hM.exp.measurable.comp (measurable_pi_iff.2 fun a => exa_m_ang hV hM hu hZ Pt x a)).mul (hV _)

lemma exa_m_cutOn {ξ : Ω → TorusSite (m * 𝒟.L) → Fin M.dim → ℝ} (hξ : ∀ x a, Measurable fun ω => ξ ω x a)
    (B : Finset (TorusSite (m * 𝒟.L))) : Measurable fun ω => 𝒟.cutOn m B (ξ ω) :=
  Finset.measurable_prod _ fun x _ => exa_m_angleCut (hξ x)

/-! ### 3. Masks and energy rows -/

lemma exa_m_chord {n : ℕ} [NeZero n] {q : Ω → TorusConfig M n} (hq : ∀ x, Measurable fun ω => q ω x) (e : TorusBond n) :
    Measurable fun ω => torusBondChord M n (q ω) e := measurable_chordDist_cov M (hq _) (hq _)

lemma exa_m_mask {n : ℕ} [NeZero n] {q : Ω → TorusConfig M n} (hq : ∀ x, Measurable fun ω => q ω x) (t R : ℝ)
    (e : TorusBond n) : MeasurableSet {ω | printedBondMask M n t R (q ω) e = true} := by
  simp only [printedBondMask, decide_eq_true_eq]
  rw [show {ω | ∀ f, torusBondChord M n (q ω) f ≤ t * Real.exp ((symmBondDist n e f : ℝ) / R)} =
    ⋂ f, {ω | torusBondChord M n (q ω) f ≤ t * Real.exp ((symmBondDist n e f : ℝ) / R)} by ext; simp]
  exact MeasurableSet.iInter fun f => measurableSet_le (exa_m_chord hq f) measurable_const

lemma exa_m_rowChord {X : Ω → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hX : exa_MM X) :
    Measurable fun ω => 𝒟.model.rowChord (X ω) := (hX.frobNormSq.sqrt).const_mul _

lemma exa_m_rowEnergy {X : Ω → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hX : exa_MM X) (d0 t : ℝ) (p : Prop)
    {r : Ω → Prop} (hr : MeasurableSet {ω | r ω}) : Measurable fun ω => 𝒟.model.rowEnergy d0 t p (r ω) (X ω) := by
  unfold StepModel.rowEnergy
  by_cases hp : p
  · simp only [hp, if_true]
    exact Measurable.ite (measurableSet_le (exa_m_rowChord hX) measurable_const) (hX.frobNormSq.div_const _)
      (((exa_m_rowChord hX).const_mul _).div_const _)
  · simp only [hp, if_false]
    exact Measurable.ite hr (hX.frobNormSq.div_const _) measurable_const

include hV in
lemma exa_m_coarseMask (τ : ℝ) (E : CoarseRow m) : MeasurableSet {ω | 𝒟.model.coarseMask m τ (V ω) E} :=
  exa_m_mask (q := fun ω y => V ω (coarseTurn m E.1 y)) (fun y => hV _) _ _ _

include hq in
lemma exa_m_fineMask (t : ℝ) (f : FineRow m 𝒟.L) : MeasurableSet {ω | 𝒟.model.fineMask m t (q ω) f} :=
  exa_m_mask (q := fun ω y => q ω (fineTurn m 𝒟.L f.1 y)) (fun y => hq _) _ _ _

include hV in
lemma exa_m_zeta (τ : ℝ) (E : CoarseRow m) : exa_MM fun ω => 𝒟.model.zeta m τ (V ω) E := by
  have hX := exa_m_coarseStack (𝒟 := 𝒟) hV E
  unfold StepModel.zeta
  by_cases hE : (E.2.1 : ℕ) < 2
  · simp only [hE, if_true]
    exact exa_MM.ite (measurableSet_le (exa_m_rowChord hX) measurable_const) hX
      (hX.smul' ((exa_m_rowChord hX).const_div _))
  · simp only [hE, if_false]
    exact exa_MM.ite (exa_m_coarseMask hV τ E) hX (exa_MM.const _)

include hq hM in
lemma exa_m_obsCenter (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Y : TorusSite m) :
    Measurable fun ω => 𝒟.model.obsCenter m (q ω) tag Y := by
  unfold StepModel.obsCenter
  exact Measurable.ite (exa_m_tube hq Y) (exa_m_proj hq hM Y) (hq _)

include hV hq hM in
lemma exa_m_obsStack (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (o : ObsRow m) :
    exa_MM fun ω => 𝒟.model.obsStack m (V ω) (q ω) tag o := by
  unfold StepModel.obsStack
  exact ((exa_mm_rho (hV _)).sub (exa_mm_rho (exa_m_obsCenter hq hM tag _))).smul _

include hV hq in
lemma exa_m_rowF (d0 t τ : ℝ) (f : FineRow m 𝒟.L) : Measurable fun ω => 𝒟.model.rowF m d0 t τ (V ω) (q ω) f := by
  have hX := exa_m_fineStack hq f
  have hν := exa_m_nuOf (𝒟 := 𝒟) (fun E => exa_m_zeta (𝒟 := 𝒟) hV τ E) f
  unfold StepModel.rowF
  exact ((exa_m_rowEnergy hX _ _ _ (exa_m_fineMask hq t f)).sub (hν.frobInner hX)).add (hν.frobNormSq.div_const _)

include hV hq hM in
lemma exa_m_rowB (τ : ℝ) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (o : ObsRow m) :
    Measurable fun ω => 𝒟.model.rowB m τ (V ω) (q ω) tag o := by
  unfold StepModel.rowB
  exact ((exa_m_obsStack hV hq hM tag o).sub (exa_m_wOf (fun E => exa_m_zeta hV τ E) o)).frobNormSq.div_const _

include hV in
lemma exa_m_rowC (d0 τ : ℝ) (E : CoarseRow m) : Measurable fun ω => 𝒟.model.rowC m d0 τ (V ω) E := by
  have hX := exa_m_coarseStack (𝒟 := 𝒟) hV E
  have hζ := exa_m_zeta (𝒟 := 𝒟) hV τ E
  unfold StepModel.rowC
  exact ((hζ.frobInner hX).sub (hζ.frobNormSq.div_const _)).sub (exa_m_rowEnergy hX _ _ _ (exa_m_coarseMask hV τ E))

include hV hq hM in
lemma exa_m_rowU (τ : ℝ) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (E : CoarseRow m) :
    Measurable fun ω => 𝒟.model.rowU m τ (V ω) (q ω) tag E := by
  unfold StepModel.rowU
  exact (exa_m_zeta hV τ E).frobInner ((exa_m_adjOf (fun f => exa_m_fineStack hq f)
    (fun o => exa_m_obsStack hV hq hM tag o) E).sub (exa_m_coarseStack hV E))

include hV in
lemma exa_m_rowN (τ : ℝ) (E : CoarseRow m) : Measurable fun ω => 𝒟.model.rowN m τ (V ω) E := by
  have hζ := fun E => exa_m_zeta (𝒟 := 𝒟) hV τ E
  unfold StepModel.rowN
  exact ((hζ E).frobInner ((hζ E).sub (exa_m_adjOf (fun f => exa_m_nuOf hζ f) (fun o => exa_m_wOf hζ o) E))).div_const _

end Rows

end PCMMassGap
