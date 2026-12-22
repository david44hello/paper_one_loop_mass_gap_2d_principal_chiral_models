-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactSpin30B
public import PCMMassGap.Proofs.SectionThreeExtractList30B
public import PCMMassGap.Proofs.SectionThreeCoverTorus30B
import Mathlib

/-!
# Section 3, the gas of one step: multiplication of all spins by fixed elements, angles and core

The output spins and the frozen spins are multiplied by `g` from the left and by `h` from the right, and the field is
turned by the adjoint action of `g`. Then all angles are turned by the adjoint action of `g`, and the fine spins are
multiplied by `g` and `h`. The core factor does not change (`exa_core_two`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical Extract

section Gas

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m] (g h : M.G)

/-! ### 1. Angles and spins -/

lemma exa_angleCut_ad (hT : IsLieFrame M 𝒟.T) (ρ : ℝ) (ξ : Fin M.dim → ℝ) :
    StepModel.angleCut ρ (exa_ad 𝒟.T g ξ) = StepModel.angleCut ρ ξ := by
  unfold StepModel.angleCut
  rw [exa_ad_sq hT]

lemma exa_angleCut_ne {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {ξ : Fin d → ℝ} (hc : StepModel.angleCut ρ ξ ≠ 0) :
    ∑ a, ξ a ^ 2 ≤ 2 * ρ ^ 2 := by
  by_contra hn
  push Not at hn
  refine hc (Real.smoothTransition.zero_of_nonpos ?_)
  rw [sub_nonpos, le_div_iff₀ (by positivity)]
  exact hn.le

/-- Facts on the scales that the left and right multiplications need. -/
structure exa_Spin (𝒟 : GasData M σ) : Prop where
  frame : IsLieFrame M 𝒟.T
  rt : 0 < 𝒟.R * 𝒟.t
  chart : 4 * (𝒟.R * 𝒟.t) ^ 2 < 𝒟.chart.r₀ ^ 2
  tube : ∀ y : Fin M.dim → ℝ, ∑ a, y a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2 →
    frobNormSq (M.ρ (expG M 𝒟.T y) - 1) ≤ 𝒟.spec.δ ^ 2 / 2

variable (hs : exa_Spin 𝒟)
include hs

lemma exa_psi_two {w : M.G} (hw : w ∈ 𝒟.chart.W₀)
    (hc : StepModel.angleCut (𝒟.R * 𝒟.t / 2) (𝒟.chart.psi w) ≠ 0) :
    g * w * g⁻¹ ∈ 𝒟.chart.W₀ ∧ 𝒟.chart.psi (g * w * g⁻¹) = exa_ad 𝒟.T g (𝒟.chart.psi w) := by
  have h1 := exa_angleCut_ne (half_pos hs.rt) hc
  have h2 := hs.chart
  have hr := 𝒟.chart.r₀_pos
  have h3 : exa_ad 𝒟.T g (𝒟.chart.psi w) ∈ Metric.ball (0 : Fin M.dim → ℝ) 𝒟.chart.r₀ := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
    intro a
    rw [Real.norm_eq_abs]
    refine abs_lt_of_sq_lt_sq ?_ hr.le
    have h4 : exa_ad 𝒟.T g (𝒟.chart.psi w) a ^ 2 ≤ ∑ b, exa_ad 𝒟.T g (𝒟.chart.psi w) b ^ 2 :=
      Finset.single_le_sum (f := fun b => exa_ad 𝒟.T g (𝒟.chart.psi w) b ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ a)
    rw [exa_ad_sq hs.frame] at h4
    nlinarith [sq_nonneg (𝒟.R * 𝒟.t)]
  have h5 := 𝒟.chart.psi_exp _ h3
  rwa [exa_ad_exp hs.frame, (𝒟.chart.exp_psi w hw).2] at h5

/-- The angle of a frozen spin is turned. -/
lemma exa_frz_two (u v : M.G) : 𝒟.frzAngle (g * u * h) (g * v * h) = exa_ad 𝒟.T g (𝒟.frzAngle u v) := by
  have e : g * u * h * (g * v * h)⁻¹ = g * (u * v⁻¹) * g⁻¹ := by group
  set w := u * v⁻¹ with hw
  have hform : ∀ u v : M.G, 𝒟.frzAngle u v = if u * v⁻¹ ∈ 𝒟.chart.W₀ then
      StepModel.angleCut (𝒟.R * 𝒟.t / 2) (𝒟.chart.psi (u * v⁻¹)) • 𝒟.chart.psi (u * v⁻¹) else 0 := fun u v => by
    funext a
    unfold GasData.frzAngle
    split_ifs <;> rfl
  rw [hform, hform, e, ← hw]
  by_cases hc : w ∈ 𝒟.chart.W₀ ∧ StepModel.angleCut (𝒟.R * 𝒟.t / 2) (𝒟.chart.psi w) ≠ 0
  · obtain ⟨h1, h2⟩ := exa_psi_two g hs hc.1 hc.2
    rw [ite_eq_left h1, ite_eq_left hc.1, h2, exa_angleCut_ad g hs.frame, map_smul]
  · have hR : (if w ∈ 𝒟.chart.W₀ then
        StepModel.angleCut (𝒟.R * 𝒟.t / 2) (𝒟.chart.psi w) • 𝒟.chart.psi w else 0) = 0 := by
      split_ifs with h1
      · have h2 : StepModel.angleCut (𝒟.R * 𝒟.t / 2) (𝒟.chart.psi w) = 0 := by
          by_contra h3; exact hc ⟨h1, h3⟩
        rw [h2, zero_smul]
      · rfl
    rw [hR, map_zero]
    split_ifs with h1
    · by_cases h2 : StepModel.angleCut (𝒟.R * 𝒟.t / 2) (𝒟.chart.psi (g * w * g⁻¹)) = 0
      · rw [h2, zero_smul]
      · exfalso
        obtain ⟨h3, h4⟩ := exa_psi_two g⁻¹ hs h1 h2
        have h5 : g⁻¹ * (g * w * g⁻¹) * g⁻¹⁻¹ = w := by group
        rw [h5] at h3 h4
        refine hc ⟨h3, ?_⟩
        rwa [h4, exa_angleCut_ad _ hs.frame]
    · rfl

variable (P : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (Z : GasData.Field M m 𝒟.L)

lemma exa_holeAngle_two (x : TorusSite (m * 𝒟.L)) :
    𝒟.holeAngle m P (exa_two g h V) (exa_two g h u) x = exa_ad 𝒟.T g (𝒟.holeAngle m P V u x) := by
  have hform : ∀ (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)), 𝒟.holeAngle m P V u x =
      if x ∈ 𝒟.hole m P then 𝒟.frzAngle (u x) (V (blockOfFine m 𝒟.L x)) else 0 := fun V u => by
    funext a
    unfold GasData.holeAngle
    split_ifs <;> rfl
  rw [hform, hform]
  split_ifs
  · exact exa_frz_two g h hs _ _
  · rw [map_zero]

lemma exa_affRow_two (i : GasData.Row m 𝒟.L) : 𝒟.affRow m (exa_two g h V) i = exa_ad 𝒟.T g (𝒟.affRow m V i) := by
  rcases i with f | o
  · exact exa_affF_two 𝒟.model m g h V hs.frame f
  · exact exa_affO_two 𝒟.model m g h V hs.frame o

omit hs in
lemma exa_linRow_ad (ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) (i : GasData.Row m 𝒟.L) :
    𝒟.linRow m (fun x => exa_ad 𝒟.T g (ξ x)) i = exa_ad 𝒟.T g (𝒟.linRow m ξ i) := by
  rcases i with f | o
  · exact exa_linF_ad 𝒟.model m g 𝒟.T ξ f
  · exact exa_linO_ad m g 𝒟.T ξ o

omit hs in
lemma exa_gradRow_ad (w : GasData.Row m 𝒟.L → Fin M.dim → ℝ) (x : TorusSite (m * 𝒟.L)) :
    𝒟.gradRow m (fun i => exa_ad 𝒟.T g (w i)) x = exa_ad 𝒟.T g (𝒟.gradRow m w x) := by
  have hform : ∀ w : GasData.Row m 𝒟.L → Fin M.dim → ℝ, 𝒟.gradRow m w x = ∑ i, 𝒟.rowMat m i x • w i := fun w => by
    funext a
    simp only [GasData.gradRow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hform, hform, map_sum]
  simp only [map_smul]

lemma exa_mean_two (x : TorusSite (m * 𝒟.L)) :
    𝒟.mean m P (exa_two g h V) (exa_two g h u) x = exa_ad 𝒟.T g (𝒟.mean m P V u x) := by
  have hform : ∀ (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)), 𝒟.mean m P V u x =
      -∑ y, 𝒟.winCov m P x y • 𝒟.gradRow m (fun i => if 𝒟.selRow m P i then
        𝒟.affRow m V i + 𝒟.linRow m (𝒟.holeAngle m P V u) i else 0) y := fun V u => by
    funext a
    simp only [GasData.mean, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 2
    funext y
    congr 2
    funext i a
    split_ifs <;> rfl
  have hrow : ∀ i, (if 𝒟.selRow m P i then 𝒟.affRow m (exa_two g h V) i +
      𝒟.linRow m (𝒟.holeAngle m P (exa_two g h V) (exa_two g h u)) i else 0) =
      exa_ad 𝒟.T g (if 𝒟.selRow m P i then 𝒟.affRow m V i + 𝒟.linRow m (𝒟.holeAngle m P V u) i else 0) := fun i => by
    rw [show 𝒟.holeAngle m P (exa_two g h V) (exa_two g h u) = fun x => exa_ad 𝒟.T g (𝒟.holeAngle m P V u x) from
      funext (exa_holeAngle_two g h hs P V u), exa_linRow_ad, exa_affRow_two g h hs]
    split_ifs
    · rw [map_add]
    · rw [map_zero]
  rw [hform, hform]
  simp only [hrow]
  rw [map_neg, map_sum]
  simp only [exa_gradRow_ad, map_smul]

lemma exa_statRow_two (i : GasData.Row m 𝒟.L) :
    𝒟.statRow m P (exa_two g h V) (exa_two g h u) i = exa_ad 𝒟.T g (𝒟.statRow m P V u i) := by
  have hform : ∀ (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)), 𝒟.statRow m P V u i =
      if 𝒟.selRow m P i then 𝒟.affRow m V i + 𝒟.linRow m (𝒟.holeAngle m P V u) i +
        𝒟.linRow m (𝒟.mean m P V u) i else 0 := fun V u => by
    funext a
    unfold GasData.statRow
    split_ifs <;> rfl
  rw [hform, hform, show 𝒟.holeAngle m P (exa_two g h V) (exa_two g h u) =
      fun x => exa_ad 𝒟.T g (𝒟.holeAngle m P V u x) from funext (exa_holeAngle_two g h hs P V u),
    show 𝒟.mean m P (exa_two g h V) (exa_two g h u) =
      fun x => exa_ad 𝒟.T g (𝒟.mean m P V u x) from funext (exa_mean_two g h hs P V u), exa_linRow_ad,
    exa_linRow_ad, exa_affRow_two g h hs]
  split_ifs
  · rw [map_add, map_add]
  · rw [map_zero]

lemma exa_ang_two (x : TorusSite (m * 𝒟.L)) :
    𝒟.ang m P (exa_two g h V) (exa_two g h u) (exa_rot 𝒟.T g Z) x = exa_ad 𝒟.T g (𝒟.ang m P V u Z x) := by
  have hform : ∀ (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (Z : GasData.Field M m 𝒟.L),
      𝒟.ang m P V u Z x = if x ∈ 𝒟.hole m P then 𝒟.holeAngle m P V u x
        else 𝒟.mean m P V u x + Real.sqrt 𝒟.b⁻¹ • fun a => Z (x, a) := fun V u Z => by
    funext a
    unfold GasData.ang
    split_ifs <;> rfl
  rw [hform, hform, exa_rot_apply, exa_holeAngle_two g h hs, exa_mean_two g h hs]
  split_ifs
  · rfl
  · rw [map_add, map_smul]

lemma exa_spins_two : 𝒟.spins m P (exa_two g h V) (exa_two g h u) (exa_rot 𝒟.T g Z) =
    exa_two g h (𝒟.spins m P V u Z) := by
  funext x
  have h1 := exa_ang_two g h hs P V u Z x
  unfold exa_two at h1 ⊢
  unfold GasData.spins
  rw [h1]
  by_cases hx : x ∈ 𝒟.hole m P
  · simp only [ite_eq_left hx]
  · simp only [ite_eq_right hx]
    rw [exa_ad_exp hs.frame]; group

lemma exa_cutOn_two (B : Finset (TorusSite (m * 𝒟.L))) (ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) :
    𝒟.cutOn m B (fun x => exa_ad 𝒟.T g (ξ x)) = 𝒟.cutOn m B ξ :=
  Finset.prod_congr rfl fun _ _ => exa_angleCut_ad g hs.frame _ _

/-! ### 2. The tube -/

/-- **Small angles keep the block means inside the tube.** -/
lemma exa_tube_of_cut {B : Finset (TorusSite (m * 𝒟.L))} (hB : 𝒟.cutOn m B (𝒟.ang m P V u Z) ≠ 0)
    {Y : TorusSite m} (hY : ∀ x, blockOfFine m 𝒟.L x = Y → x ∈ B ∧ x ∉ 𝒟.hole m P) :
    exa_InTube 𝒟.model m (𝒟.spins m P V u Z) Y := by
  refine ⟨V Y, ?_⟩
  set y : Fin 𝒟.L × Fin 𝒟.L → Fin M.dim → ℝ := fun p => 𝒟.ang m P V u Z (vac_pt m 𝒟.L Y p) with hy
  have h1 : ∀ p, M.ρ (readTorusBlock m 𝒟.L Y (𝒟.spins m P V u Z) p) = M.ρ (expG M 𝒟.T (y p)) * M.ρ (V Y) := by
    intro p
    have h2 : readTorusBlock m 𝒟.L Y (𝒟.spins m P V u Z) p = 𝒟.spins m P V u Z (vac_pt m 𝒟.L Y p) := rfl
    have h3 := hY _ (vac_blockOf_pt Y p)
    rw [h2]
    unfold GasData.spins
    rw [ite_eq_right h3.2, vac_blockOf_pt, map_mul]
  have h4 : blockMatrixMean M 𝒟.spec (readTorusBlock m 𝒟.L Y (𝒟.spins m P V u Z)) - M.ρ (V Y) =
      1 * (∑ p : Fin 𝒟.L × Fin 𝒟.L, (𝒟.spec.b_wt p : ℂ) • (M.ρ (expG M 𝒟.T (y p)) - 1)) * M.ρ (V Y) := by
    have h5 : ∑ p : Fin 𝒟.L × Fin 𝒟.L, (𝒟.spec.b_wt p : ℂ) • M.ρ (V Y) = M.ρ (V Y) := by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, 𝒟.spec.hb_sum, Complex.ofReal_one, one_smul]
    unfold blockMatrixMean
    conv_lhs => rw [← h5]
    rw [← Finset.sum_sub_distrib, one_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [h1, Matrix.smul_mul, sub_mul, one_mul, smul_sub]
  have h6 : frobNormSq (blockMatrixMean M 𝒟.spec (readTorusBlock m 𝒟.L Y (𝒟.spins m P V u Z)) - M.ρ (V Y)) ≤
      𝒟.spec.δ ^ 2 / 2 := by
    rw [h4, exa_norm_two _ _ _ (by simp) (exa_uni' _)]
    refine exa_norm_mean_le _ _ (fun p _ => 𝒟.spec.hb_nonneg p) 𝒟.spec.hb_sum _ fun p _ => hs.tube _ ?_
    refine exa_angleCut_ne hs.rt fun h0 => hB ?_
    exact Finset.prod_eq_zero (hY _ (vac_blockOf_pt Y p)).1 h0
  have h7 := pow_pos 𝒟.spec.hδ_pos 2
  exact h6.trans_lt (half_lt_self h7)

/-! ### 3. The core -/

lemma exa_ballMask_two (t : ℝ) (R : ℕ) (q : LatticeSite → M.G) :
    ballMask M t R (exa_two g h q) = ballMask M t R q := by
  funext r
  exact propext ((goodMask_ball (M := M) t R).spin r g h q)

omit hs in
lemma exa_listsAt_two {σ : ℝ} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T)
    {l : CanonLists M σ} (hl : l.IsInvariant T) (b : ℝ) {R : ℕ} {mask : (LatticeSite → M.G) → ℝ → Prop}
    (hm : GoodMask M R mask) (q : LatticeSite → M.G) :
    listsAt T l b (mask (exa_two g h q)) (exa_two g h q) = listsAt T l b (mask q) q := by
  unfold listsAt
  have hc := fun {n : ℕ} {c : ColorList M n σ} (hc : c.IsInvariant T) => evalColor_spin' hT hm hc g h q
  have hq := fun c : FullQuadCoeffSpace σ => evalQuad_spin' hT hm c g h q
  unfold exa_two
  obtain ⟨h1, h2, h3, h4, h5⟩ := hl
  rw [hc h1, hc h2, hc h3, hc h4, hc h5, hq, hq]

variable (hinv : 𝒟.lists.IsInvariant 𝒟.T)
include hinv

/-- **The core factor does not change.** -/
theorem exa_core_two (τ : ℝ) (Cp : Finset (Seed m 𝒟.L)) (cb : Finset (TorusBond (m * 𝒟.L)))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) :
    exa_core 𝒟 m τ P Cp cb (exa_two g h V) (exa_two g h u) tag (exa_rot 𝒟.T g Z) =
      exa_core 𝒟 m τ P Cp cb V u tag Z := by
  have hang : 𝒟.ang m P (exa_two g h V) (exa_two g h u) (exa_rot 𝒟.T g Z) =
      fun x => exa_ad 𝒟.T g (𝒟.ang m P V u Z x) := funext (exa_ang_two g h hs P V u Z)
  have hE : ∀ e, exa_coreE 𝒟 m Cp cb (exa_two g h (𝒟.spins m P V u Z)) e =
      exa_coreE 𝒟 m Cp cb (𝒟.spins m P V u Z) e := fun e => by
    unfold exa_coreE; rw [exa_bondChord_two]
  have hO : ∀ Y, exa_coreO 𝒟 m Cp (exa_two g h V) (exa_two g h (𝒟.spins m P V u Z)) tag Y =
      exa_coreO 𝒟 m Cp V (𝒟.spins m P V u Z) tag Y := fun Y => by
    unfold exa_coreO
    rw [exa_obsCenter_two, show exa_two g h V Y = g * V Y * h from rfl, exa_chord_two]
  have hX : exa_coreX 𝒟 m τ P Cp (exa_two g h V) (exa_two g h u) tag (exa_rot 𝒟.T g Z) =
      exa_coreX 𝒟 m τ P Cp V u tag Z := by
    unfold exa_coreX
    rw [exa_spins_two g h hs, hang, exa_assigned_two]
    have h1 : 𝒟.model.selectedSquares m 𝒟.R (exa_two g h V) (fun x => exa_ad 𝒟.T g (𝒟.ang m P V u Z x)) P Cp =
        𝒟.model.selectedSquares m 𝒟.R V (𝒟.ang m P V u Z) P Cp := by
      unfold StepModel.selectedSquares
      have hf : ∀ f, ∑ a, (𝒟.model.linF m (fun x => exa_ad 𝒟.T g (𝒟.ang m P V u Z x)) f a +
          𝒟.model.affF m (exa_two g h V) f a) ^ 2 =
          ∑ a, (𝒟.model.linF m (𝒟.ang m P V u Z) f a + 𝒟.model.affF m V f a) ^ 2 := fun f => by
        have e1 := exa_affF_two 𝒟.model m g h V hs.frame f
        have e2 := exa_ad_sq hs.frame g (𝒟.model.linF m (𝒟.ang m P V u Z) f + 𝒟.model.affF m V f)
        rw [exa_linF_ad, e1]
        rw [map_add] at e2
        exact e2
      have ho : ∀ o, ∑ a, (StepModel.linO (M := M) (L := 𝒟.L) m (fun x => exa_ad 𝒟.T g (𝒟.ang m P V u Z x)) o a +
          𝒟.model.affO m (exa_two g h V) o a) ^ 2 =
          ∑ a, (StepModel.linO (M := M) (L := 𝒟.L) m (𝒟.ang m P V u Z) o a + 𝒟.model.affO m V o a) ^ 2 := fun o => by
        have e1 := exa_affO_two 𝒟.model m g h V hs.frame o
        have e2 := exa_ad_sq hs.frame g (StepModel.linO (M := M) (L := 𝒟.L) m (𝒟.ang m P V u Z) o + 𝒟.model.affO m V o)
        rw [exa_linO_ad, e1]
        rw [map_add] at e2
        exact e2
      simp only [hf, ho]
    have h2 : ∀ i, ∑ a, 𝒟.statRow m P (exa_two g h V) (exa_two g h u) i a ^ 2 = ∑ a, 𝒟.statRow m P V u i a ^ 2 :=
      fun i => by rw [exa_statRow_two g h hs, exa_ad_sq hs.frame]
    have h3 : ∀ x, listsAt 𝒟.T 𝒟.lists 𝒟.b (ballMask M 𝒟.t 𝒟.R (anchoredCfg (exa_two g h (𝒟.spins m P V u Z)) x))
        (anchoredCfg (exa_two g h (𝒟.spins m P V u Z)) x) =
        listsAt 𝒟.T 𝒟.lists 𝒟.b (ballMask M 𝒟.t 𝒟.R (anchoredCfg (𝒟.spins m P V u Z) x))
          (anchoredCfg (𝒟.spins m P V u Z) x) := fun x =>
      exa_listsAt_two g h hs.frame hinv 𝒟.b (goodMask_ball 𝒟.t 𝒟.R) (anchoredCfg (𝒟.spins m P V u Z) x)
    simp only [h1, h2, h3]
  unfold exa_core
  rw [hX, exa_spins_two g h hs, hang]
  simp only [hE, hO]
  unfold GasData.attach
  rw [exa_cutOn_two g hs]

end Gas

end PCMMassGap
