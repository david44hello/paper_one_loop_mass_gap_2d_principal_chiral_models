-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasOldInt30B
public import PCMMassGap.Proofs.SectionThreeGasOldLog30B
public import PCMMassGap.Proofs.SectionThreeGasOldGuard30B
public import PCMMassGap.Proofs.SectionThreeGasSpins30B
public import PCMMassGap.Proofs.SectionThreeGasHitsFam30B
import Mathlib

/-!
# Section 3, the gas of one step: from pointwise bounds to the integrated old error

* `old_exp_sm`: the letter `exp(-F) - 1` from the bounds of `F`.
* `old_chordCut_one`, `old_angleCut_one`: on the Gaussian guard all cutoffs of an old letter are one, also for moved output spins.
* `old_core`: a letter with a sharp bound on the guard and its envelope everywhere. The envelope outside the guard is paid by the
  second moment of the field.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

/-! ### 1. Tools -/

/-- The letter `exp(-F) - 1`. -/
theorem old_exp_sm : ∃ C ρ : ℝ, 1 ≤ C ∧ 0 < ρ ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → ℝ)
    (x : E) (S : ℝ), 0 ≤ S → S ≤ ρ → OldSm F x S → OldSm (fun θ => Real.exp (-F θ) - 1) x (C * S) := by
  have h1 : ContDiffOn ℝ 8 (fun y : ℝ => Real.exp (-y) - 1) (Metric.ball 0 1) :=
    ((Real.contDiff_exp.comp contDiff_neg).sub contDiff_const).contDiffOn
  obtain ⟨C, ρ, hC, hρ, -, -, h⟩ := old_sm_lin one_pos h1 (by simp)
  refine ⟨C, ρ / 2, hC, by positivity, fun {E} _ _ F x S hS hSρ hF => ?_⟩
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ ρ / 2 → OldSm (fun θ => Real.exp (-F θ) - 1) x (C * (S + δ)) := fun δ hδ hδρ =>
    h F x (S + δ) (by linarith) (by linarith) (hF.mono (by linarith))
  refine ⟨(key (ρ / 2) (by positivity) le_rfl).1, fun i hi => le_of_forall_pos_le_add fun ε hε => ?_⟩
  have h2 := (key (min (ρ / 2) (ε / C)) (by positivity) (min_le_left _ _)).2 i hi
  have h3 : C * min (ρ / 2) (ε / C) ≤ ε := by
    calc C * min (ρ / 2) (ε / C) ≤ C * (ε / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = ε := by field_simp
  linarith

lemma old_eval {r : ℕ} {h : (Fin r → ℝ) → ℝ} {S : ℝ} (hh : OldSm h 0 S) (hr : r ≤ 8) :
    |iteratedFDeriv ℝ r h 0 (fun i => Pi.single i 1)| ≤ S := by
  rw [← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)).trans
    (hh.2 r hr)
  rw [Pi.norm_single]; simp

lemma old_angleCut_one {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {ξ : Fin d → ℝ} (h : ∑ a, ξ a ^ 2 ≤ ρ ^ 2) :
    StepModel.angleCut ρ ξ = 1 := by
  unfold StepModel.angleCut
  refine Real.smoothTransition.one_of_one_le ?_
  have : (∑ a, ξ a ^ 2) / ρ ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact h
  linarith

lemma old_chordCut_one {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (h : r ≤ t / 2) : chordCut t r = 1 := by
  unfold chordCut
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : r ^ 2 / t ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hr h 2]
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- The domain of a winding error is open along moved spins. -/
lemma old_small_open {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hexp : Continuous (expG M T)) {n : ℕ} [NeZero n] (ρ : ℝ) (X : Finset (TorusSite n)) (r : ℕ)
    (v : Fin r → TorusSite n → Fin M.dim → ℝ) (V : TorusConfig M n) (hV : V ∈ {V | SmallOnTorus M n ρ X V}) :
    ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), moveCfg M T v θ V ∈ {V | SmallOnTorus M n ρ X V} := by
  have hmove : ∀ x, Continuous fun θ : Fin r → ℝ => moveCfg M T v θ V x := fun x => by
    unfold moveCfg
    exact (hexp.comp (by fun_prop)).mul continuous_const
  have hchord : ∀ e : TorusBond n, Continuous fun θ : Fin r → ℝ => torusBondChord M n (moveCfg M T v θ V) e :=
    fun e => hit_chord_cont M (hmove _) (hmove _)
  refine eventually_all.2 fun e => ?_
  by_cases h : bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X
  · have h0 : torusBondChord M n (moveCfg M T v 0 V) e < ρ := by
      rw [moveCfg_zero]; exact hV e h.1 h.2
    filter_upwards [(hchord e).continuousAt.eventually_lt continuousAt_const h0] with θ hθ _ _ using hθ
  · exact Eventually.of_forall fun θ h1 h2 => absurd ⟨h1, h2⟩ h

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

lemma old_not_cov {α : Atom m 𝒟.L} (h : α.IsOld) : ¬α.IsCov := by
  cases α <;> first | exact not_false | exact absurd h not_false

lemma old_not_seed {α : Atom m 𝒟.L} (h : α.IsOld) (s : Seed m 𝒟.L) : α ≠ .seed s := by
  rintro rfl; exact h

lemma old_pat {α : Atom m 𝒟.L} (h : α.IsOld) : patOf ({α} : Finset (Atom m 𝒟.L)) = ∅ :=
  Finset.filter_eq_empty_iff.2 fun s _ hs => old_not_seed h s (Finset.mem_singleton.mp hs).symm

lemma old_adm {α : Atom m 𝒟.L} (h : α.IsOld) : 𝒟.Adm m {α} := by
  refine ⟨fun β hβ => ?_, fun β hβ hc => ?_, fun β hβ γ hγ hc => ?_, fun e he => ?_⟩
  · rw [Finset.mem_singleton.mp hβ, old_pat h]
    cases α <;> first | trivial | exact absurd h not_false
  · rw [Finset.mem_singleton.mp hβ] at hc; exact absurd hc (old_not_cov h)
  · rw [Finset.mem_singleton.mp hβ] at hc; exact absurd hc (old_not_cov h)
  · exfalso
    unfold covBonds at he
    rw [Finset.singleton_biUnion] at he
    cases α <;> first | exact absurd he (Finset.notMem_empty e) | exact absurd h not_false

/-- The weight of a single old error as a mean over the field. -/
lemma old_phi_eq {α : Atom m 𝒟.L} (h : α.IsOld) (τ : ℝ) (V : TorusConfig M m)
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) :
    𝒟.phi m τ {α} V = ∫ Z, 𝒟.atomVal m τ ∅ V (fun _ => 1) tag Z α ∂(𝒟.law m ∅) := by
  rw [hit_phi_eq τ (old_adm h) (old_pat h)]
  have h1 : ∀ tag', (∫ Z, ∏ β ∈ ({α} : Finset (Atom m 𝒟.L)), 𝒟.atomVal m τ ∅ V (fun _ => 1) tag' Z β ∂(𝒟.law m ∅)) =
      ∫ Z, 𝒟.atomVal m τ ∅ V (fun _ => 1) tag Z α ∂(𝒟.law m ∅) := fun tag' => by
    refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
    simp only [Finset.prod_singleton]
    cases α with
    | oldB x X s => simp only [atomVal]
    | oldW x X => simp only [atomVal]
    | _ => exact absurd h not_false
  simp_rw [h1]
  rw [← Finset.sum_mul, sum_tag_weights, one_mul]

lemma old_growth {α : Atom m 𝒟.L} (h : α.IsOld) : 𝒟.growth m α = 0 := by
  cases α <;> first | rfl | exact absurd h not_false

/-- A letter with an envelope is continuous in the Gaussian field. -/
lemma old_letter_cont {α : Atom m 𝒟.L} (hL : 𝒟.LetterBound m α) (hp : 0 < 𝒟.p) {V : TorusConfig M m}
    (hV : SmallOnTorus M m (4 * 𝒟.t') (𝒟.supp m α) V) (u : TorusConfig M (m * 𝒟.L))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) : Continuous fun Z => 𝒟.atomVal m (4 * 𝒟.t') ∅ V u tag Z α := by
  let e : Fin (Fintype.card (TorusSite (m * 𝒟.L) × Fin M.dim)) ≃ TorusSite (m * 𝒟.L) × Fin M.dim :=
    (Fintype.equivFin _).symm
  let z : Fin (Fintype.card (TorusSite (m * 𝒟.L) × Fin M.dim)) → Field M m 𝒟.L := fun i =>
    EuclideanSpace.single (e i) (1 : ℝ)
  have hz : ∀ i x, ∑ a, z i (x, a) ^ 2 ≤ 1 := by
    intro i x
    have h1 : ∑ q, z i q ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq]; simp [z]
    rw [← h1, Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun x => ∑ a, z i (x, a) ^ 2)
      (fun x _ => Finset.sum_nonneg fun a _ => sq_nonneg _) (Finset.mem_univ x)
  have hB : 1 ≤ 𝒟.p * max 1 𝒟.p⁻¹ := by
    calc 1 = 𝒟.p * 𝒟.p⁻¹ := (mul_inv_cancel₀ hp.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hp.le
  rw [continuous_iff_continuousAt]
  intro Z₀
  have h := (hL.2 (max 1 𝒟.p⁻¹) (le_max_left _ _) _ (fun _ _ _ => 0) z
    (fun i Y _ => by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]; positivity)
    (fun i x _ => (hz i x).trans (one_le_pow₀ hB)) V hV u tag Z₀).1.continuousAt
  have hmove : ∀ θ, moveCfg M 𝒟.T (fun (_ : Fin (Fintype.card (TorusSite (m * 𝒟.L) × Fin M.dim))) _ _ => 0) θ V
      = V := fun θ => by
    funext x
    have h0 : (fun a : Fin M.dim => ∑ i, θ i * (0 : ℝ)) = 0 := by funext a; simp
    unfold moveCfg
    rw [h0, expG_zero, one_mul]
  simp only [hmove] at h
  let co : Field M m 𝒟.L → Fin (Fintype.card (TorusSite (m * 𝒟.L) × Fin M.dim)) → ℝ := fun Z i =>
    Z (e i) - Z₀ (e i)
  have hco : Continuous co := by fun_prop
  have hco0 : co Z₀ = 0 := by funext i; simp [co]
  have hsum : ∀ Z, Z₀ + ∑ i, co Z i • z i = Z := by
    intro Z
    ext q
    have h1 : (∑ i, co Z i • z i) q = ∑ i, co Z i * z i q := by simp
    rw [PiLp.add_apply, h1]
    rw [Finset.sum_eq_single (e.symm q) (fun i _ hi => by
      have h2 : q ≠ e i := fun h => hi (by rw [h, Equiv.symm_apply_apply])
      simp [z, h2]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [z, co]
  have h3 : ContinuousAt (fun Z => 𝒟.atomVal m (4 * 𝒟.t') ∅ V u tag (Z₀ + ∑ i, co Z i • z i) α) Z₀ :=
    ContinuousAt.comp (f := co)
      (g := fun θ => 𝒟.atomVal m (4 * 𝒟.t') ∅ V u tag (Z₀ + ∑ i, θ i • z i) α) (by rw [hco0]; exact h)
      hco.continuousAt
  simpa only [hsum] using h3

/-! ### 2. The integrated letter -/

/-- **From pointwise bounds to the integral.** -/
theorem old_core (hT : IsLieFrame M 𝒟.T) (ht' : 0 < 𝒟.t') (hp : 0 < 𝒟.p) {α : Atom m 𝒟.L} (hold : α.IsOld)
    (hL : 𝒟.LetterBound m α) (O : TorusSite m) (B : Finset (TorusSite (m * 𝒟.L))) {c₁ b Kc Kg Kz Kv : ℝ} (hc₁ : 0 < c₁)
    (hKg : 0 ≤ Kg) (hKz : 0 ≤ Kz) (hKc : 0 ≤ Kc) (hKv : 0 ≤ Kv) (hb : 1 ≤ b)
    (hbd : ∀ Y ∈ 𝒟.supp m α, (1 + (torusSiteDist m O Y : ℝ)) ^ 8 ≤ b) (hbK : b ^ 8 * (𝒟.maj m α / 2) ≤ Kc)
    (hcov : ∀ y, 𝒟.winCov m ∅ y y ≤ Kv)
    (hguard : ∀ V ∈ {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.supp m α) V}, ∀ r : ℕ, r ≤ 8 →
      ∀ v : Fin r → TorusSite m → Fin M.dim → ℝ,
        (∀ i, DirectionLe (fun Y => (torusSiteDist m O Y : ℝ)) 𝒟.t' (v i)) → ∀ u tag Z, (1 + oldSq B Z) ≤ c₁ * 𝒟.p →
        OldSm (fun θ : Fin r → ℝ => 𝒟.atomVal m (4 * 𝒟.t') ∅ (moveCfg M 𝒟.T v θ V) u tag Z α) 0
          (Kg + Kz * ((1 + oldSq B Z) / 𝒟.p))) :
    C8Bound M 𝒟.T (fun Y => (torusSiteDist m O Y : ℝ)) 𝒟.t' {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.supp m α) V}
      (𝒟.phi m (4 * 𝒟.t') {α}) (Kg + (Kz + Kc / c₁) * ((1 + B.card * (M.dim * Kv)) / 𝒟.p)) := by
  have hprob : IsProbabilityMeasure (𝒟.law m ∅) := by unfold law; infer_instance
  let tag₀ : TorusSite m → Fin 𝒟.L × Fin 𝒟.L := fun _ => (⟨0, NeZero.pos _⟩, ⟨0, NeZero.pos _⟩)
  let G : TorusConfig M m → Field M m 𝒟.L → ℝ := fun V Z => 𝒟.atomVal m (4 * 𝒟.t') ∅ V (fun _ => 1) tag₀ Z α
  let κ : Field M m 𝒟.L → ℝ := fun Z => Kg + (Kz + Kc / c₁) * ((1 + oldSq B Z) / 𝒟.p)
  obtain ⟨hmom1, hmom2⟩ := old_moment 𝒟 m hKv hcov B
  have hsq0 : ∀ Z : Field M m 𝒟.L, 0 ≤ oldSq B Z := fun Z => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hKcc : 0 ≤ Kc / c₁ := by positivity
  have hG : ∀ Z, C8Bound M 𝒟.T (fun Y => (torusSiteDist m O Y : ℝ)) 𝒟.t'
      {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.supp m α) V} (fun V => G V Z) (κ Z) := by
    intro Z r v hv V hV
    have h := hL.2 b hb r v (fun _ => 0) (fun i Y hY => (hv i Y).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hbd Y hY) ht'.le) 2)) (fun i x _ => by
        simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
        positivity) V hV (fun _ => 1) tag₀ Z
    simp only [smul_zero, Finset.sum_const_zero, add_zero, old_growth hold, zero_mul, Real.exp_zero, mul_one] at h
    refine ⟨h.1, fun hr => ?_⟩
    have hζ : 0 ≤ (1 + oldSq B Z) / 𝒟.p := div_nonneg (by linarith [hsq0 Z]) hp.le
    by_cases hg : (1 + oldSq B Z) ≤ c₁ * 𝒟.p
    · refine (old_eval (hguard V hV r hr v hv (fun _ => 1) tag₀ Z hg) hr).trans ?_
      simp only [κ]
      have := mul_nonneg hKcc hζ
      rw [add_mul]; linarith
    · refine (h.2 hr).trans (hbK.trans ?_)
      push Not at hg
      have h1 : c₁ ≤ (1 + oldSq B Z) / 𝒟.p := by rw [le_div_iff₀ hp]; exact hg.le
      have h2 : Kc ≤ Kc / c₁ * ((1 + oldSq B Z) / 𝒟.p) := by
        calc Kc = Kc / c₁ * c₁ := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 hKcc
      simp only [κ]
      have := mul_nonneg hKz hζ
      rw [add_mul]; linarith
  have hκint : Integrable κ (𝒟.law m ∅) :=
    (integrable_const _).add ((((integrable_const _).add hmom1).div_const _).const_mul _)
  have hmain := old_integral hT ht' Finset.univ (fun Y _ => Nat.cast_nonneg _)
    (fun r v V hV => hit_dom_open (𝒟.supp m α) r v V hV) hG (fun Z q q' h => by
      rw [show q = q' from funext fun x => h x (Finset.mem_univ x)])
    (fun V hV => (old_letter_cont hL hp hV _ _).aestronglyMeasurable) hκint
  refine (hmain.weaken (fun _ h => h) ?_).congr (funext fun V => old_phi_eq hold _ V tag₀)
  have h3 : ∫ Z, κ Z ∂(𝒟.law m ∅) = Kg + (Kz + Kc / c₁) * ((1 + ∫ Z, oldSq B Z ∂(𝒟.law m ∅)) / 𝒟.p) := by
    have hone : Integrable (fun _ : Field M m 𝒟.L => (1 : ℝ)) (𝒟.law m ∅) := integrable_const _
    have hKgi : Integrable (fun _ : Field M m 𝒟.L => Kg) (𝒟.law m ∅) := integrable_const _
    have hsum : Integrable (fun Z : Field M m 𝒟.L => 1 + oldSq B Z) (𝒟.law m ∅) := hone.add hmom1
    have hi : Integrable (fun Z : Field M m 𝒟.L => (Kz + Kc / c₁) * ((1 + oldSq B Z) / 𝒟.p)) (𝒟.law m ∅) :=
      (hsum.div_const _).const_mul _
    have e1 : ∫ Z, (1 + oldSq B Z) ∂(𝒟.law m ∅) = 1 + ∫ Z, oldSq B Z ∂(𝒟.law m ∅) := by
      rw [integral_add hone hmom1, integral_const]; simp
    have e2 : ∫ Z, (Kz + Kc / c₁) * ((1 + oldSq B Z) / 𝒟.p) ∂(𝒟.law m ∅) =
        (Kz + Kc / c₁) * ((1 + ∫ Z, oldSq B Z ∂(𝒟.law m ∅)) / 𝒟.p) := by
      rw [integral_const_mul, integral_div, e1]
    have e3 : ∫ Z, κ Z ∂(𝒟.law m ∅) = ∫ _Z : Field M m 𝒟.L, Kg ∂(𝒟.law m ∅) +
        ∫ Z, (Kz + Kc / c₁) * ((1 + oldSq B Z) / 𝒟.p) ∂(𝒟.law m ∅) := integral_add hKgi hi
    rw [e3, e2, integral_const]; simp
  rw [h3]
  gcongr

end GasData

end PCMMassGap
