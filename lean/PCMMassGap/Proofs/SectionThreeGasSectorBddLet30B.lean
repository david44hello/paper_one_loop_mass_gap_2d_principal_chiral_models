-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorBdd30B
public import PCMMassGap.Proofs.SectionThreeGasSectorExp30B
public import PCMMassGap.Proofs.SectionThreeGasSectorChangeMeas30B
import Mathlib

/-!
# Sector identity: the core and the letters are bounded

For fixed output spins the core factor and all letters except the linear and the quadratic ones are bounded functions
of the frozen spins and the field. Where a cutoff of the angles does not vanish, the angles may be replaced by
clamped ones.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical

/-- A letter whose exponent agrees with a bounded function where the cutoff does not vanish. -/
lemma SecBdd.letter_congr {Ω : Type*} [MeasurableSpace Ω] {χ v v' : Ω → ℝ} (hχ : SecBdd χ) (hv : SecBdd v')
    (h : ∀ ω, χ ω ≠ 0 → v ω = v' ω) : SecBdd fun ω => Real.exp (-(χ ω * v ω)) - 1 := by
  have h1 : (fun ω => Real.exp (-(χ ω * v ω)) - 1) = fun ω => Real.exp (-(χ ω * v' ω)) - 1 := by
    funext ω
    by_cases h0 : χ ω = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [h ω h0]
  rw [h1]
  exact (hχ.mul hv).neg.exp.sub (SecBdd.const 1)

/-! ### The Haar density in the chart -/

/-- The Haar density is continuous. -/
lemma sec_haar_cont {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Continuous fun w : Fin M.dim → ℝ => (dexpBasisMat T (∑ a : Fin M.dim, (w a : ℂ) • T a) 1).det := by
  have hA : Continuous fun w : Fin M.dim → ℝ => adBasisMat T (∑ a : Fin M.dim, (w a : ℂ) • T a) := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    unfold adBasisMat matAd
    have hX : Continuous fun w : Fin M.dim → ℝ => ∑ c : Fin M.dim, (w c : ℂ) • T c :=
      continuous_finsetSum _ fun c _ => (Complex.continuous_ofReal.comp (continuous_apply c)).smul continuous_const
    exact sec_cont_inner continuous_const ((hX.matrix_mul continuous_const).sub (continuous_const.matrix_mul hX))
  have hS : Continuous fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ => dexpSeries M.dim A 1 := by
    let _ := Matrix.linftyOpNormedRing (n := Fin M.dim) (α := ℝ)
    let _ := Matrix.linftyOpNormedAlgebra (n := Fin M.dim) (R := ℝ) (α := ℝ)
    have : CompleteSpace (Matrix (Fin M.dim) (Fin M.dim) ℝ) := FiniteDimensional.complete ℝ _
    unfold dexpSeries
    rw [continuous_iff_continuousAt]
    intro A₀
    have hball : ContinuousOn (fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ =>
        ∑' k : ℕ, ((-(1 : ℝ)) ^ k / ((k + 1).factorial : ℝ)) • A ^ k) (Metric.ball 0 (‖A₀‖ + 1)) := by
      refine continuousOn_tsum (u := fun k => ((‖A₀‖ + 1) ^ k * (‖(1 : Matrix (Fin M.dim) (Fin M.dim) ℝ)‖ + 1)) /
        (k.factorial : ℝ)) (fun k => ((continuous_pow k).const_smul ((-(1 : ℝ)) ^ k / ((k + 1).factorial : ℝ))).continuousOn) ?_ fun k A hA => ?_
      · have h1 := (Real.summable_pow_div_factorial (‖A₀‖ + 1)).mul_right
          (‖(1 : Matrix (Fin M.dim) (Fin M.dim) ℝ)‖ + 1)
        refine h1.congr fun k => by ring
      · rw [mem_ball_zero_iff] at hA
        have h1 : ‖A ^ k‖ ≤ (‖A₀‖ + 1) ^ k * (‖(1 : Matrix (Fin M.dim) (Fin M.dim) ℝ)‖ + 1) := by
          have h0 := norm_nonneg (1 : Matrix (Fin M.dim) (Fin M.dim) ℝ)
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp
          · refine (norm_pow_le' A hk).trans ?_
            refine (pow_le_pow_left₀ (norm_nonneg _) hA.le k).trans (le_mul_of_one_le_right (by positivity) ?_)
            linarith
        have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
        have hf' : (k.factorial : ℝ) ≤ (k + 1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ k)
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos (hf.trans_le hf'), one_div_mul_eq_div]
        exact div_le_div₀ (by positivity) h1 hf hf'
    exact hball.continuousAt (Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith))
  exact (hS.comp hA).matrix_det

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- The logarithm of the Haar density is bounded on half of the chart. -/
lemma sec_haar_log : ∃ C : ℝ, ∀ y : Fin M.dim → ℝ, ∑ a, y a ^ 2 ≤ 𝒟.chart.r₀ ^ 2 / 2 →
    |Real.log (𝒟.secHaar y)| ≤ C := by
  have hr := 𝒟.chart.r₀_pos
  let K : Set (Fin M.dim → ℝ) := {y | ∑ a, y a ^ 2 ≤ 𝒟.chart.r₀ ^ 2 / 2}
  have hball : ∀ y ∈ K, y ∈ Metric.ball (0 : Fin M.dim → ℝ) 𝒟.chart.r₀ := by
    intro y hy
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
    intro a
    have h2 : y a ^ 2 ≤ ∑ b, y b ^ 2 := Finset.single_le_sum (fun b _ => sq_nonneg (y b)) (Finset.mem_univ a)
    rw [Real.norm_eq_abs]
    refine abs_lt_of_sq_lt_sq ?_ hr.le
    have h3 : ∑ b, y b ^ 2 ≤ 𝒟.chart.r₀ ^ 2 / 2 := hy
    nlinarith [sq_pos_of_pos hr]
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ (Metric.isBounded_ball.subset hball)
    exact isClosed_le (continuous_finsetSum _ fun a _ => (continuous_apply a).pow 2) continuous_const
  have hcont : ContinuousOn (fun y => Real.log (𝒟.secHaar y)) K := by
    refine ContinuousOn.log (sec_haar_cont 𝒟.T).continuousOn fun y hy => ?_
    exact (𝒟.chart.det_pos y (hball y hy)).ne'
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  exact ⟨C, fun y hy => hC y hy⟩

/-! ### Angles and spins -/

/-- Frozen spins and field together. -/
abbrev SecPt (𝒟 : GasData M σ) (m : ℕ) := TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L

omit [NeZero m] in
lemma sec_meas_field (p : TorusSite (m * 𝒟.L) × Fin M.dim) : Measurable fun Z : Field M m 𝒟.L => Z p := by
  fun_prop

lemma sec_meas_ang (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (x : TorusSite (m * 𝒟.L)) (a : Fin M.dim) :
    Measurable fun ω : 𝒟.SecPt m => 𝒟.ang m Pt V ω.1 ω.2 x a := by
  unfold ang
  by_cases h : x ∈ 𝒟.hole m Pt
  · simp only [h, ite_true]
    exact (𝒟.sech_meas_holeAngle m Pt V x a).comp measurable_fst
  · simp only [h, ite_false]
    exact ((𝒟.sech_meas_mean m Pt V x a).comp measurable_fst).add
      (measurable_const.mul ((sec_meas_field (x, a)).comp measurable_snd))

lemma sec_meas_spins (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) :
    Measurable fun ω : 𝒟.SecPt m => 𝒟.spins m Pt V ω.1 ω.2 := by
  refine measurable_pi_iff.2 fun x => ?_
  unfold spins
  by_cases h : x ∈ 𝒟.hole m Pt
  · simp only [h, ite_true]
    exact (measurable_pi_apply x).comp measurable_fst
  · simp only [h, ite_false]
    exact (𝒟.chart.exp_cont.measurable.comp (measurable_pi_iff.2 fun a => sec_meas_ang Pt V x a)).mul_const _

/-- The bound of the angles where the cutoffs do not vanish. -/
noncomputable def secCap (𝒟 : GasData M σ) : ℝ := 2 * (𝒟.R * 𝒟.t)

lemma sec_coord_le {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {ξ : Fin d → ℝ} (h : StepModel.angleCut ρ ξ ≠ 0) (a : Fin d) :
    |ξ a| ≤ 2 * ρ := by
  have h1 := sec_angleCut_lt hρ h
  have h2 : ξ a ^ 2 ≤ ∑ b, ξ b ^ 2 := Finset.single_le_sum (fun b _ => sq_nonneg (ξ b)) (Finset.mem_univ a)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  nlinarith

lemma sec_cut_le {d : ℕ} (ρ : ℝ) (ξ : Fin d → ℝ) : |StepModel.angleCut ρ ξ| ≤ 1 := by
  unfold StepModel.angleCut
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

lemma sec_holeAngle_le (h : 𝒟.SecOK) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (x : TorusSite (m * 𝒟.L)) (a : Fin M.dim) :
    |𝒟.holeAngle m Pt V u x a| ≤ 𝒟.secCap := by
  have hRt := mul_pos h.R_pos h.t_pos
  unfold holeAngle frzAngle secCap
  split_ifs
  · set ψ := 𝒟.chart.psi (u x * (V (blockOfFine m 𝒟.L x))⁻¹)
    by_cases h0 : StepModel.angleCut (𝒟.R * 𝒟.t / 2) ψ = 0
    · rw [h0, zero_mul, abs_zero]; positivity
    · rw [abs_mul]
      have h1 := sec_coord_le (by positivity) h0 a
      have h2 := sec_cut_le (𝒟.R * 𝒟.t / 2) ψ
      nlinarith [abs_nonneg (ψ a), abs_nonneg (StepModel.angleCut (𝒟.R * 𝒟.t / 2) ψ)]
  · rw [abs_zero]; positivity
  · rw [abs_zero]; positivity

lemma sec_bdd_holeAngle (h : 𝒟.SecOK) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (x : TorusSite (m * 𝒟.L))
    (a : Fin M.dim) : SecBdd fun u : TorusConfig M (m * 𝒟.L) => 𝒟.holeAngle m Pt V u x a :=
  ⟨𝒟.sech_meas_holeAngle m Pt V x a, _, fun u => sec_holeAngle_le h Pt V u x a⟩

lemma sec_bdd_linRow {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → TorusSite (m * 𝒟.L) → Fin M.dim → ℝ}
    (hξ : ∀ x a, SecBdd fun ω => ξ ω x a) (i : Row m 𝒟.L) (a : Fin M.dim) :
    SecBdd fun ω => 𝒟.linRow m (ξ ω) i a := by
  simp_rw [sec_linRow_eq]
  exact SecBdd.sum _ fun x _ => (hξ x a).const_mul _

lemma sec_bdd_mean (h : 𝒟.SecOK) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (x : TorusSite (m * 𝒟.L))
    (a : Fin M.dim) : SecBdd fun u : TorusConfig M (m * 𝒟.L) => 𝒟.mean m Pt V u x a := by
  unfold mean gradRow
  refine (SecBdd.sum _ fun y _ => SecBdd.const_mul _ (SecBdd.sum _ fun i _ => SecBdd.const_mul _ ?_)).neg
  exact SecBdd.ite_const (fun _ => (SecBdd.const _).add (sec_bdd_linRow (fun x a => sec_bdd_holeAngle h Pt V x a) i a))
    fun _ => SecBdd.const 0

lemma sec_bdd_stat (h : 𝒟.SecOK) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (i : Row m 𝒟.L)
    (a : Fin M.dim) : SecBdd fun u : TorusConfig M (m * 𝒟.L) => 𝒟.statRow m Pt V u i a := by
  unfold statRow
  exact SecBdd.ite_const (fun _ => ((SecBdd.const _).add
    (sec_bdd_linRow (fun x a => sec_bdd_holeAngle h Pt V x a) i a)).add
      (sec_bdd_linRow (fun x a => sec_bdd_mean h Pt V x a) i a)) fun _ => SecBdd.const 0

/-! ### Clamped angles -/

/-- The angles, clamped to `[-K, K]`. -/
noncomputable def secClamp (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (ω : 𝒟.SecPt m) (x : TorusSite (m * 𝒟.L)) (a : Fin M.dim) : ℝ :=
  max (-𝒟.secCap) (min 𝒟.secCap (𝒟.ang m Pt V ω.1 ω.2 x a))

lemma sec_cap_pos (h : 𝒟.SecOK) : 0 < 𝒟.secCap := by
  have := mul_pos h.R_pos h.t_pos
  unfold secCap; positivity

lemma sec_bdd_clamp (h : 𝒟.SecOK) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (x : TorusSite (m * 𝒟.L))
    (a : Fin M.dim) : SecBdd fun ω : 𝒟.SecPt m => 𝒟.secClamp m Pt V ω x a := by
  have hc := sec_cap_pos h
  refine ⟨measurable_const.max (measurable_const.min (sec_meas_ang Pt V x a)), 𝒟.secCap, fun ω => ?_⟩
  unfold secClamp
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma sec_clamp_eq {Pt : Finset (Seed m 𝒟.L)} {V : TorusConfig M m} {ω : 𝒟.SecPt m} {x : TorusSite (m * 𝒟.L)}
    {a : Fin M.dim} (h : |𝒟.ang m Pt V ω.1 ω.2 x a| ≤ 𝒟.secCap) :
    𝒟.secClamp m Pt V ω x a = 𝒟.ang m Pt V ω.1 ω.2 x a := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold secClamp
  rw [min_eq_right h2, max_eq_right h1]

lemma sec_bdd_cutOn (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (B : Finset (TorusSite (m * 𝒟.L))) :
    SecBdd fun ω : 𝒟.SecPt m => 𝒟.cutOn m B (𝒟.ang m Pt V ω.1 ω.2) := by
  unfold cutOn
  refine SecBdd.prod _ fun x _ => ⟨?_, 1, fun ω => sec_cut_le _ _⟩
  exact (sech_meas_cut _).measurable.comp (measurable_pi_iff.2 fun a => sec_meas_ang Pt V x a)

lemma sec_bdd_attach (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (B : Finset (TorusSite (m * 𝒟.L))) :
    SecBdd fun ω : 𝒟.SecPt m => 𝒟.attach m Pt (𝒟.ang m Pt V ω.1 ω.2) B := sec_bdd_cutOn Pt V _

/-- Where the cutoff of a region does not vanish, the clamped angles of its sites are the angles. -/
lemma sec_clamp_on (h : 𝒟.SecOK) {Pt : Finset (Seed m 𝒟.L)} {V : TorusConfig M m} {ω : 𝒟.SecPt m}
    {B : Finset (TorusSite (m * 𝒟.L))} (hB : 𝒟.cutOn m B (𝒟.ang m Pt V ω.1 ω.2) ≠ 0)
    {x : TorusSite (m * 𝒟.L)} (hx : x ∈ B) (a : Fin M.dim) :
    𝒟.secClamp m Pt V ω x a = 𝒟.ang m Pt V ω.1 ω.2 x a := by
  unfold cutOn at hB
  rw [Finset.prod_ne_zero_iff] at hB
  exact sec_clamp_eq (sec_coord_le (mul_pos h.R_pos h.t_pos) (hB x hx) a)

/-- A row that reads only sites with unclamped angles. -/
lemma sec_linRow_congr {ξ ξ' : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ} (i : Row m 𝒟.L)
    (h : ∀ x, 𝒟.rowMat m i x ≠ 0 → ∀ a, ξ x a = ξ' x a) (a : Fin M.dim) :
    𝒟.linRow m ξ i a = 𝒟.linRow m ξ' i a := by
  rw [sec_linRow_eq, sec_linRow_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hk : 𝒟.rowMat m i x = 0
  · rw [hk, zero_mul, zero_mul]
  · rw [h x hk a]

/-- The sites read by a row lie in the cutoff region of its block. -/
lemma sec_read_ball (h : 𝒟.SecOK) {i : Row m 𝒟.L} {x : TorusSite (m * 𝒟.L)} (hx : 𝒟.rowMat m i x ≠ 0) :
    x ∈ 𝒟.blockBall m (StepModel.vacAnchor m (.inl i)) (2 * 𝒟.R) := by
  obtain ⟨z, hz, hd⟩ := sec_rowMat_supp h hx
  have hr := SecOK.range_le (𝒟 := 𝒟)
  have hR := h.R_pos
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, z, ?_, ?_⟩
  · rcases i with f | o
    · rw [Finset.mem_singleton.1 hz]; rfl
    · have h1 : blockOfFine m 𝒟.L z = coarseTurn m o.1 o.2 := mem_blockSites.1 hz
      rw [h1]
      exact (blockOf_corner _).symm
  · rw [torusL1Dist_symm, torusL1Dist_eq_cast] at hd
    have h1 : ((torusSiteDist (m * 𝒟.L) z x : ℕ) : ℝ) ≤ ((2 * 𝒟.R : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h1

/-! ### The letters -/

variable (h : 𝒟.SecOK) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
  (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)

include h

/-- The smooth letters are bounded. -/
lemma sec_bdd_vac (i : StepModel.VacIdx m 𝒟.L) :
    SecBdd fun ω : 𝒟.SecPt m => 𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 (.vac i) := by
  have hq := sec_meas_spins Pt V
  change SecBdd fun ω : 𝒟.SecPt m => Real.exp (-(𝒟.cutOn m (𝒟.blockBall m (StepModel.vacAnchor m i) (2 * 𝒟.R))
    (𝒟.ang m Pt V ω.1 ω.2) * 𝒟.vertexAt m V (𝒟.mean m Pt V ω.1) (𝒟.ang m Pt V ω.1 ω.2)
      (𝒟.spins m Pt V ω.1 ω.2) i)) - 1
  have hcut := sec_bdd_cutOn Pt V (𝒟.blockBall m (StepModel.vacAnchor m i) (2 * 𝒟.R))
  have hcl : ∀ i : Row m 𝒟.L, ∀ a, SecBdd fun ω : 𝒟.SecPt m => 𝒟.linRow m (𝒟.secClamp m Pt V ω) i a :=
    fun i a => sec_bdd_linRow (fun x a => sec_bdd_clamp h Pt V x a) i a
  have hread : ∀ (i : Row m 𝒟.L) (ω : 𝒟.SecPt m), 𝒟.cutOn m (𝒟.blockBall m (StepModel.vacAnchor m (.inl i))
      (2 * 𝒟.R)) (𝒟.ang m Pt V ω.1 ω.2) ≠ 0 → ∀ a,
      𝒟.linRow m (𝒟.ang m Pt V ω.1 ω.2) i a = 𝒟.linRow m (𝒟.secClamp m Pt V ω) i a :=
    fun i ω h0 a => sec_linRow_congr i (fun x hx a => (sec_clamp_on h h0 (sec_read_ball h hx) a).symm) a
  rcases i with (f | o) | E | (f | o) | x | x
  · refine SecBdd.letter_congr hcut (v' := fun ω => 𝒟.b / 2 * (frobNormSq (𝒟.model.resF m V
      (𝒟.spins m Pt V ω.1 ω.2) f) - ∑ a, (𝒟.linRow m (𝒟.secClamp m Pt V ω) (.inl f) a + 𝒟.model.affF m V f a) ^ 2))
      ?_ fun ω h0 => ?_
    · exact (((sec_bdd_resF V f).comp hq).sub (SecBdd.sum _ fun a _ =>
        ((hcl (.inl f) a).add (SecBdd.const _)).pow 2)).const_mul _
    · unfold vertexAt
      dsimp only
      congr 2
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hread (.inl f) ω h0 a]
      rfl
  · refine SecBdd.letter_congr hcut (v' := fun ω => 𝒟.b / 2 * (frobNormSq (𝒟.model.resO m V
      (𝒟.spins m Pt V ω.1 ω.2) o) - ∑ a, (𝒟.linRow m (𝒟.secClamp m Pt V ω) (.inr o) a + 𝒟.model.affO m V o a) ^ 2))
      ?_ fun ω h0 => ?_
    · exact (((sec_bdd_resO h V o).comp hq).sub (SecBdd.sum _ fun a _ =>
        ((hcl (.inr o) a).add (SecBdd.const _)).pow 2)).const_mul _
    · unfold vertexAt
      dsimp only
      congr 2
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hread (.inr o) ω h0 a]
      rfl
  · exact SecBdd.letter_congr hcut ((sec_bdd_coarseVertex h V E).comp hq) fun ω _ => rfl
  · refine SecBdd.letter_congr hcut (v' := fun ω => 𝒟.b / 2 *
      ∑ a, (𝒟.linRow m (𝒟.mean m Pt V ω.1) (.inl f) a + 𝒟.model.affF m V f a) ^ 2) ?_ fun ω _ => rfl
    exact (SecBdd.sum _ fun a _ => (((sec_bdd_linRow (fun x a => sec_bdd_mean h Pt V x a) (.inl f) a).comp
      measurable_fst).add (SecBdd.const _)).pow 2).const_mul _
  · refine SecBdd.letter_congr hcut (v' := fun ω => 𝒟.b / 2 *
      ∑ a, (𝒟.linRow m (𝒟.mean m Pt V ω.1) (.inr o) a + 𝒟.model.affO m V o a) ^ 2) ?_ fun ω _ => rfl
    exact (SecBdd.sum _ fun a _ => (((sec_bdd_linRow (fun x a => sec_bdd_mean h Pt V x a) (.inr o) a).comp
      measurable_fst).add (SecBdd.const _)).pow 2).const_mul _
  · exact SecBdd.letter_congr hcut ((sec_bdd_lists (Extract.goodMask_const 𝒟.R) x).comp hq) fun ω _ => rfl
  · obtain ⟨C, hC⟩ := sec_haar_log (𝒟 := 𝒟)
    let S : (Fin M.dim → ℝ) → Prop := fun y => ∑ a, y a ^ 2 ≤ 𝒟.chart.r₀ ^ 2 / 2
    have hm : Measurable fun ω : 𝒟.SecPt m => 𝒟.ang m Pt V ω.1 ω.2 x :=
      measurable_pi_iff.2 fun a => sec_meas_ang Pt V x a
    have hS : MeasurableSet {y | S y} :=
      (isClosed_le (continuous_finsetSum _ fun a _ => (continuous_apply a).pow 2) continuous_const).measurableSet
    have hv : SecBdd fun y : Fin M.dim → ℝ => if S y then -Real.log (𝒟.secHaar y) else 0 := by
      refine ⟨Measurable.ite hS (Real.measurable_log.comp (sec_haar_cont 𝒟.T).measurable).neg measurable_const,
        |C|, fun y => ?_⟩
      dsimp only
      split_ifs with hy
      · rw [abs_neg]; exact (hC y hy).trans (le_abs_self C)
      · rw [abs_zero]; exact abs_nonneg _
    refine SecBdd.letter_congr hcut (hv.comp hm) fun ω h0 => ?_
    have hx : x ∈ 𝒟.blockBall m (blockOfFine m 𝒟.L x) (2 * 𝒟.R) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, x, rfl, by rw [torusSiteDist_self]; exact Nat.zero_le _⟩
    unfold cutOn at h0
    rw [Finset.prod_ne_zero_iff] at h0
    have h1 := sec_angleCut_lt (mul_pos h.R_pos h.t_pos) (h0 x hx)
    have h2 := h.ball
    have h3 := mul_pos h.R_pos h.t_pos
    refine (ite_eq_left (show S (𝒟.ang m Pt V ω.1 ω.2 x) from h1.le.trans ?_)).symm
    nlinarith

/-- Every letter except the linear and the quadratic ones is bounded, and so are the covering labels. -/
lemma sec_bdd_atom (hm : 𝒟.Period m) (α : Atom m 𝒟.L) (hl : ∀ x, α ≠ .lin x) (hqd : ∀ J, α ≠ .quad J) :
    SecBdd fun ω : 𝒟.SecPt m => 𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 α := by
  have hq := sec_meas_spins Pt V
  have hatt := sec_bdd_attach (𝒟 := 𝒟) Pt V
  cases α with
  | seed s => exact SecBdd.const 1
  | vac i => exact sec_bdd_vac h Pt V tag i
  | defect E => exact SecBdd.letter_congr (sec_bdd_cutOn Pt V _) ((sec_bdd_defect h V tag E).comp hq) fun ω _ => rfl
  | inTail f J far => exact (hatt _).mul (((sec_bdd_inTailAt Pt f J far).comp hq).neg.exp.sub (SecBdd.const 1))
  | outTail E J far => exact SecBdd.const _
  | theta x =>
    exact (hatt _).mul (((((sec_bdd_latGate h Pt x (latticeBall 1)).1.mul
      ((sec_bdd_compS x).const_mul 𝒟.S.theta)).comp hq).neg.exp).sub (SecBdd.const 1))
  | oldB x X s =>
    refine (hatt _).mul ((SecBdd.neg ?_).exp.sub (SecBdd.const 1))
    exact SecBdd.ite_const (fun _ => (sec_bdd_oldB h Pt x X.1 s).comp hq) fun _ => SecBdd.const 0
  | oldW x X => exact (hatt _).mul (((sec_bdd_oldW h hm Pt x X).comp hq).neg.exp.sub (SecBdd.const 1))
  | lin x => exact absurd rfl (hl x)
  | quad J => exact absurd rfl (hqd J)
  | det J => exact SecBdd.const _
  | edge e => exact ((sec_bdd_edge e).comp hq).sub (SecBdd.const 1)
  | noise Y => exact ((sec_bdd_freeNoise h V Y).comp hq).sub (SecBdd.const 1)
  | chart x =>
    refine SecBdd.sub ⟨?_, 1, fun ω => sec_cut_le _ _⟩ (SecBdd.const 1)
    exact (sech_meas_cut _).measurable.comp (measurable_pi_iff.2 fun a => sec_meas_ang Pt V x a)
  | covB x X D s g => exact (hatt _).mul ((sec_bdd_cov h hm (.covB x X D s g)).comp hq)
  | covW X D => exact (hatt _).mul ((sec_bdd_cov h hm (.covW X D)).comp hq)

/-! ### The core -/

omit h in
/-- The selected squares as one sum over the rows. -/
lemma sec_selSq_eq (ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) :
    𝒟.model.selectedSquares m 𝒟.R V ξ Pt Pt = ∑ i : Row m 𝒟.L,
      if 𝒟.near m Pt 5 (rowCell i) ∧ 𝒟.selRow m Pt i then
        (∑ a, (𝒟.linRow m ξ i a + 𝒟.affRow m V i a) ^ 2) / 2 else 0 := by
  rw [Fintype.sum_sum_type]
  unfold StepModel.selectedSquares
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun f _ => sec_ite_eq Iff.rfl rfl rfl)
    (Finset.sum_congr rfl fun o _ => sec_ite_eq Iff.rfl rfl rfl)

/-- **The core factor is bounded.** -/
lemma sec_bdd_core (cb : Finset (TorusBond (m * 𝒟.L))) :
    SecBdd fun ω : 𝒟.SecPt m => 𝒟.coreVal m 𝒟.t' Pt cb V ω.1 tag ω.2 := by
  have hq := sec_meas_spins Pt V
  set B : Finset (TorusSite (m * 𝒟.L)) := Finset.univ.filter fun x => 𝒟.near m Pt 24 {x} with hB
  let sq : 𝒟.SecPt m → ℝ := fun ω => 𝒟.model.selectedSquares m 𝒟.R V (𝒟.secClamp m Pt V ω) Pt Pt
  have hsq : SecBdd sq := by
    simp only [sq, sec_selSq_eq]
    refine SecBdd.sum _ fun i _ => SecBdd.ite_const (fun _ => SecBdd.div_const (SecBdd.sum _ fun a _ => ?_) _)
      fun _ => SecBdd.const 0
    exact ((sec_bdd_linRow (fun x a => sec_bdd_clamp h Pt V x a) i a).add (SecBdd.const _)).pow 2
  have hsq_eq : ∀ ω : 𝒟.SecPt m, 𝒟.attach m Pt (𝒟.ang m Pt V ω.1 ω.2) B ≠ 0 →
      𝒟.model.selectedSquares m 𝒟.R V (𝒟.ang m Pt V ω.1 ω.2) Pt Pt = sq ω := by
    intro ω h0
    simp only [sq, sec_selSq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 𝒟.near m Pt 5 (rowCell i) ∧ 𝒟.selRow m Pt i
    · rw [ite_eq_left hi, ite_eq_left hi]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sec_linRow_congr i (fun x hx a => ?_) a]
      by_cases hh : x ∈ 𝒟.hole m Pt
      · refine (sec_clamp_eq ?_).symm
        have h1 : 𝒟.ang m Pt V ω.1 ω.2 x a = 𝒟.holeAngle m Pt V ω.1 x a := by unfold ang; exact ite_eq_left hh
        rw [h1]
        exact sec_holeAngle_le h Pt V ω.1 x a
      · refine (sec_clamp_on h h0 (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hh⟩) a).symm
        obtain ⟨z, hz, hd⟩ := sec_rowMat_supp h hx
        obtain ⟨s, hs, y, hy, w, hw, hyw⟩ := hi.1
        have hR := h.R_ge
        have hL := h.L_pos
        have hr := SecOK.range_le (𝒟 := 𝒟)
        have hzy : torusL1Dist (m * 𝒟.L) z y ≤ 4 * 𝒟.L := by
          rcases i with f | o
          · rw [Finset.mem_singleton.1 hz, Finset.mem_singleton.1 hy, torusL1Dist_self]; positivity
          · exact sec_block_dist ((mem_blockSites.1 hz).trans (mem_blockSites.1 hy).symm)
        refine ⟨s, hs, x, Finset.mem_singleton_self x, w, hw, ?_⟩
        have t1 := torusL1Dist_tri (m * 𝒟.L) x z w
        have t2 := torusL1Dist_tri (m * 𝒟.L) z y w
        linarith
    · rw [ite_eq_right hi, ite_eq_right hi]
  -- the exponent without the selected squares
  let E : 𝒟.SecPt m → ℝ := fun ω => -(𝒟.b * 𝒟.model.assignedRows m 𝒟.d0 𝒟.t 𝒟.t' 𝒟.R V (𝒟.spins m Pt V ω.1 ω.2) tag Pt +
    𝒟.b / 2 * (∑ i : Row m 𝒟.L, if 𝒟.near m Pt 8 (rowCell i) then ∑ a, 𝒟.statRow m Pt V ω.1 i a ^ 2 else 0) +
    ∑ x : TorusSite (m * 𝒟.L), if 𝒟.near m Pt 14 {x} then 𝒟.secList m (𝒟.spins m Pt V ω.1 ω.2) x else 0)
  have hE : SecBdd E := by
    refine (((((sec_bdd_assigned h V tag Pt).comp hq).const_mul _).add (SecBdd.const_mul _
      (SecBdd.sum _ fun i _ => SecBdd.ite_const (fun _ => SecBdd.sum _ fun a _ =>
        ((sec_bdd_stat h Pt V i a).comp measurable_fst).pow 2) fun _ => SecBdd.const 0))).add
      (SecBdd.sum _ fun x _ => SecBdd.ite_const (fun _ => ?_) fun _ => SecBdd.const 0)).neg
    exact (sec_bdd_lists (Extract.goodMask_ball 𝒟.t 𝒟.R) x).comp hq
  have hdef : SecBdd fun q : TorusConfig M (m * 𝒟.L) => 𝒟.secCoreDef m Pt cb V tag q := by
    unfold secCoreDef
    refine SecBdd.mul (SecBdd.prod _ fun e _ => ?_) (SecBdd.prod _ fun Y _ => ?_)
    · refine SecBdd.ite_const (fun _ => ((SecBdd.const 1).sub (sec_bdd_edge e)).mul ?_) fun _ =>
        SecBdd.ite_const (fun _ => sec_bdd_edge e) fun _ => SecBdd.const 1
      exact SecBdd.ite (sec_test_set e cb) (SecBdd.const 1) (SecBdd.const 0)
    · exact SecBdd.ite_const (fun _ => (SecBdd.const 1).sub (sec_bdd_obs h V tag Y)) fun _ =>
        SecBdd.ite_const (fun _ => sec_bdd_obs h V tag Y) fun _ => SecBdd.const 1
  have hform : (fun ω : 𝒟.SecPt m => 𝒟.coreVal m 𝒟.t' Pt cb V ω.1 tag ω.2) = fun ω =>
      𝒟.secCoreDef m Pt cb V tag (𝒟.spins m Pt V ω.1 ω.2) *
        (𝒟.attach m Pt (𝒟.ang m Pt V ω.1 ω.2) B * Real.exp (𝒟.b * sq ω)) *
        ((𝒟.secNorm ^ (𝒟.hole m Pt).card)⁻¹ *
          Real.exp ((M.dim : ℝ) / 2 * ∑ x, (𝒟.detLead m Pt x - 𝒟.detLead m ∅ x))) * Real.exp (E ω) := by
    funext ω
    have h1 : 𝒟.coreVal m 𝒟.t' Pt cb V ω.1 tag ω.2 =
        𝒟.secCoreDef m Pt cb V tag (𝒟.spins m Pt V ω.1 ω.2) * 𝒟.attach m Pt (𝒟.ang m Pt V ω.1 ω.2) B *
          (𝒟.secNorm ^ (𝒟.hole m Pt).card)⁻¹ *
          Real.exp ((M.dim : ℝ) / 2 * ∑ x, (𝒟.detLead m Pt x - 𝒟.detLead m ∅ x)) *
          Real.exp (-(𝒟.b * (𝒟.model.assignedRows m 𝒟.d0 𝒟.t 𝒟.t' 𝒟.R V (𝒟.spins m Pt V ω.1 ω.2) tag Pt -
              𝒟.model.selectedSquares m 𝒟.R V (𝒟.ang m Pt V ω.1 ω.2) Pt Pt) +
            𝒟.b / 2 * (∑ i : Row m 𝒟.L, if 𝒟.near m Pt 8 (rowCell i) then
              ∑ a, 𝒟.statRow m Pt V ω.1 i a ^ 2 else 0) +
            ∑ x : TorusSite (m * 𝒟.L), if 𝒟.near m Pt 14 {x} then
              𝒟.secList m (𝒟.spins m Pt V ω.1 ω.2) x else 0)) := rfl
    rw [h1]
    by_cases h0 : 𝒟.attach m Pt (𝒟.ang m Pt V ω.1 ω.2) B = 0
    · rw [h0]; ring
    · rw [hsq_eq ω h0]
      have h2 : Real.exp (-(𝒟.b * (𝒟.model.assignedRows m 𝒟.d0 𝒟.t 𝒟.t' 𝒟.R V (𝒟.spins m Pt V ω.1 ω.2) tag Pt -
              sq ω) + 𝒟.b / 2 * (∑ i : Row m 𝒟.L, if 𝒟.near m Pt 8 (rowCell i) then
              ∑ a, 𝒟.statRow m Pt V ω.1 i a ^ 2 else 0) +
            ∑ x : TorusSite (m * 𝒟.L), if 𝒟.near m Pt 14 {x} then
              𝒟.secList m (𝒟.spins m Pt V ω.1 ω.2) x else 0)) = Real.exp (𝒟.b * sq ω) * Real.exp (E ω) := by
        rw [← Real.exp_add]; congr 1; simp only [E]; ring
      rw [h2]; ring
  rw [hform]
  exact (((hdef.comp hq).mul ((sec_bdd_attach Pt V B).mul (hsq.const_mul _).exp)).mul (SecBdd.const _)).mul hE.exp

end GasData

end PCMMassGap
