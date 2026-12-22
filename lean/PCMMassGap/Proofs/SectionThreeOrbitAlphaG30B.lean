-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaG130B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaG230B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, invariance under constant shifts

The first order of the anchored logarithm vanishes. So the second order does not change when a constant is added to the field: the
anchored logarithm does not change when all coarse spins are multiplied by `exp(g w)` from the right, and this replaces the field `Y`
by `Y + w` up to order `g`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Filter

/-- Size of a family of bounded degree. -/
lemma alp_ev_bound {Λ : Type} {A B : ℝ} {w : Λ → ℝ} {P : Fam Λ} (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x) (h : P.NormLe A w B) {k : ℕ}
    (hlen : ∀ i, P.a i ≠ 0 → (P.m i).length ≤ k) {ζ : Λ → ℝ} {S : ℝ} (hS : 1 ≤ S) (hζ : ∀ x, |ζ x| ≤ S * w x) :
    ‖P.ev ζ‖ ≤ S ^ k * B := by
  have h1 : ∀ i, pairNorm A (P.term ζ i) ≤ S ^ k * (pairNorm A (P.a i) * mprod w (P.m i)) := fun i => by
    by_cases h0 : P.a i = 0
    · have h1 : P.term ζ i = 0 := by unfold Fam.term; rw [h0, smul_zero]
      rw [h1, h0, pairNorm_zero, zero_mul, mul_zero]
    · refine (Fam.pairNorm_term_le hA hζ i).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hS (hlen i h0))
        (mul_nonneg (pairNorm_nonneg hA _) (mprod_nonneg hw _))
  refine (norm_le_pairNorm hA _).trans (pairNorm_tsum_le_of_sum_le hA fun F => ?_)
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h F) (pow_nonneg (zero_le_one.trans hS) k)

lemma alp_mprod_tendsto {Λ ι : Type} {l : Filter ι} {f : ι → Λ → ℝ} {ζ : Λ → ℝ} (h : ∀ x, Tendsto (fun i => f i x) l (𝓝 (ζ x)))
    (m : List Λ) : Tendsto (fun i => mprod (f i) m) l (𝓝 (mprod ζ m)) := by
  induction m with
  | nil => simp only [mprod_nil]; exact tendsto_const_nhds
  | cons x m ih => simp only [mprod_cons]; exact (h x).mul ih

/-- A family of bounded degree is continuous along bounded fields that converge at every letter. -/
lemma alp_ev_tendsto {Λ ι : Type} {l : Filter ι} {A B : ℝ} {w : Λ → ℝ} {P : Fam Λ} (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x)
    (h : P.NormLe A w B) {k : ℕ} (hlen : ∀ i, P.a i ≠ 0 → (P.m i).length ≤ k) {f : ι → Λ → ℝ} {ζ : Λ → ℝ} {S : ℝ} (hS : 1 ≤ S)
    (hf : ∀ᶠ i in l, ∀ x, |f i x| ≤ S * w x) (hlim : ∀ x, Tendsto (fun i => f i x) l (𝓝 (ζ x))) :
    Tendsto (fun i => P.ev (f i)) l (𝓝 (P.ev ζ)) := by
  refine tendsto_tsum_of_dominated_convergence (bound := fun i => S ^ k * (pairNorm A (P.a i) * mprod w (P.m i)))
    ((h.summable hA hw).mul_left _) (fun i => (alp_mprod_tendsto hlim (P.m i)).smul_const (P.a i)) (hf.mono fun j hj i => ?_)
  refine (norm_le_pairNorm hA _).trans ?_
  by_cases h0 : P.a i = 0
  · have h1 : P.term (f j) i = 0 := by unfold Fam.term; rw [h0, smul_zero]
    rw [h1, h0, pairNorm_zero, zero_mul, mul_zero]
  · refine (Fam.pairNorm_term_le hA hj i).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hS (hlen i h0))
      (mul_nonneg (pairNorm_nonneg hA _) (mprod_nonneg hw _))

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ}

/-- **The anchored logarithm does not change** when all coarse spins are multiplied by one group element from the right. -/
lemma alp_anchorLog_right (H : TorCtx M T L fam spec τ) (hσ : 0 ≤ σ) (h : ℕ) {l : CanonLists M σ} (hl : l.IsInvariant T) :
    ∃ r₂ : ℝ, 0 < r₂ ∧ ∀ (m : ℕ) [NeZero m] (Y Y' : TorusSite m → Fin M.dim → ℝ) (w : M.G) (R g r₁ : ℝ), 0 < g → r₁ ≤ r₂ →
      (∀ x a, |Y x a| ≤ R) → g * R ≤ r₁ →
      (∀ x, expG M T (fun a => g * Y' x a) = expG M T (fun a => g * Y x a) * w) →
      (fullModel T fam spec h l).anchorLog m r₁ g Y' = (fullModel T fam spec h l).anchorLog m r₁ g Y := by
  obtain ⟨r₂, hr₂, htube⟩ := exists_tube (spec := spec) h H.toStepCtx
  refine ⟨r₂, hr₂, fun m _ Y Y' w R g r₁ hg hr₁ hY hgR hYY => ?_⟩
  -- the vertices at one anchor
  have h1 : ∀ (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)), (∀ p, |g * Z p| ≤ r₁) → ∀ O : TorusSite m,
      anchorAt m (fullModel T fam spec h l) (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y' x a) Z O =
        anchorAt m (fullModel T fam spec h l) (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z O := fun Z hZ O => by
    rw [anchorAt_aFun H.frame H.six h l m hg Y' Z O, anchorAt_aFun H.frame H.six h l m hg Y Z O]
    have hsm := fun x => small_shFld (L := L) hg hgR hY hZ (cen O) x
    have h2 : TwoSided T 1 w (fun x => g * shFld L (cen O) (zFld (L := L) Y Z) x)
        (fun x => g * shFld L (cen O) (zFld (L := L) Y' Z) x) := by
      refine ⟨fun Y₀ => ?_, fun x a => ?_⟩
      · have h3 := congrArg M.ρ (hYY (projTorus m (latAdd Y₀ (cen O))))
        rw [map_mul, H.frame.rho_expG_eq, H.frame.rho_expG_eq] at h3
        rw [map_one, one_mul]
        exact h3
      · rw [adAct_one _ H.frame]; rfl
    obtain ⟨e1, e2, e3⟩ := parts_two_sided h H.toStepCtx h2 ⟨r₁, hsm⟩ (htube _ fun x => (hsm x).trans hr₁) hσ hl
    unfold aFun
    rw [e1, e2, e3]
  have h2 : ∀ (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)), (∀ p, |g * Z p| ≤ r₁) →
      (fullModel T fam spec h l).totalVertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y' x a) Z =
        (fullModel T fam spec h l).totalVertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z := fun Z hZ => by
    rw [totalVertex_eq, totalVertex_eq]
    exact Finset.sum_congr rfl fun O _ => h1 Z hZ O
  have hm : MeasurableSet {Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) | ∀ p, |g * Z p| ≤ r₁} := by
    have : {Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) | ∀ p, |g * Z p| ≤ r₁} = ⋂ p, {Z | |g * Z p| ≤ r₁} := by
      ext Z; simp
    rw [this]
    exact MeasurableSet.iInter fun p => measurableSet_le ((measurable_coord p).const_mul g).abs measurable_const
  unfold StepModel.anchorLog
  refine intervalIntegral.integral_congr fun lam _ => ?_
  have e1 : ∫ Z in {Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) | ∀ p, |g * Z p| ≤ r₁},
      (fullModel T fam spec h l).anchorVertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y' x a) Z *
        Real.exp (-lam * (fullModel T fam spec h l).totalVertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y' x a) Z)
          ∂((fullModel T fam spec h l).law m) =
      ∫ Z in {Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) | ∀ p, |g * Z p| ≤ r₁},
        (fullModel T fam spec h l).anchorVertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z *
          Real.exp (-lam * (fullModel T fam spec h l).totalVertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z)
            ∂((fullModel T fam spec h l).law m) :=
    setIntegral_congr_fun hm fun Z hZ => by
      have e : (fullModel T fam spec h l).anchorVertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y' x a) Z =
          (fullModel T fam spec h l).anchorVertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z := h1 Z hZ 0
      simp only [e, h2 Z hZ]
  have e2 : ∫ Z in {Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) | ∀ p, |g * Z p| ≤ r₁},
      Real.exp (-lam * (fullModel T fam spec h l).totalVertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y' x a) Z)
          ∂((fullModel T fam spec h l).law m) =
      ∫ Z in {Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) | ∀ p, |g * Z p| ≤ r₁},
          Real.exp (-lam * (fullModel T fam spec h l).totalVertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z)
            ∂((fullModel T fam spec h l).law m) :=
    setIntegral_congr_fun hm fun Z hZ => by simp only [h2 Z hZ]
  exact congrArg₂ (· / ·) e1 e2

set_option maxHeartbeats 800000 in
/-- **Constant shifts.** -/
theorem alp_shift (H : TorCtx M T L fam spec τ) (hσ : 0 < σ) {β B r : ℝ} (hB : 0 ≤ B) (hr : 0 < r) {s : DI M L σ β}
    {V : Fin 4 → Fam (Leg M.dim)} (hV : VertexOrders M T fam spec s τ B r V) (hl : s.l.IsInvariant T)
    {Y : CLeg M.dim → ℝ} (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) (w : Fin M.dim → ℝ) :
    ((kFam L (planeCov fam s.h) V 2).ev fun y => Y y + w y.2).1 = ((kFam L (planeCov fam s.h) V 2).ev Y).1 := by
  obtain ⟨R, hR⟩ := hY
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR (0, ⟨0, M.dim_pos⟩))
  set W : ℝ := ∑ a, |w a| with hW
  have hwW : ∀ a, |w a| ≤ W := fun a => Finset.single_le_sum (f := fun a => |w a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set R₀ : ℝ := R + W + 1 with hR₀
  have hR₀1 : 1 ≤ R₀ := by rw [hR₀]; linarith
  have hR₀0 : 0 < R₀ := by linarith
  set P := kFam L (planeCov fam s.h) V with hP
  obtain ⟨B', c, hB', hc, hcmp⟩ := exists_torus_coef (σ := σ) (β := β) H hB (r := r) hR₀1
  obtain ⟨r₀, hr₀, hexp⟩ := anchorLog_expansion (σ := σ) (β := β) H.toStepCtx hσ.le H.hhist H.proj hR₀0 hB hr
  obtain ⟨r₂, hr₂, hright⟩ := alp_anchorLog_right H hσ.le s.h hl
  set r₁ := min r₀ r₂ with hr₁
  have hr₁0 : 0 < r₁ := lt_min hr₀ hr₂
  -- size of the coefficients on the plane
  obtain ⟨BP, hBP, hPn⟩ := exists_kFam_norm (σ := σ) (β := β) H.toStepCtx (B := B) (ρ := 0) le_rfl
    (by have := H.τ_pos; linarith)
  have hPN := fun k => hPn s V hV.norm (fun j i => by have := (hV.len j i).1; omega) k
  have hlen : ∀ k i, (P k).a i ≠ 0 → ((P k).m i).length ≤ k + 2 := fun k i hi => (kFam_length (planeCov fam s.h) hV.len k i hi).1
  have hcw : ∀ y : CLeg M.dim, cwt 0 y = 1 := fun y => by unfold cwt; simp
  have hcw0 : ∀ y : CLeg M.dim, 0 ≤ cwt 0 y := fun y => (cwt_pos 0 y).le
  -- one torus
  have htor : ∀ (m : ℕ) [NeZero m] (Y : TorusSite m → Fin M.dim → ℝ), (∀ x a, |Y x a| ≤ R) →
      |((P 2).ev fun y => yFld Y y + w y.2).1 - ((P 2).ev (yFld Y)).1| ≤ 2 * (B' * Real.exp (-c * m)) := by
    intro m _ Y hY
    obtain ⟨C', g₁, hC', hg₁, hexpm⟩ := hexp s V hV r₁ hr₁0 (min_le_left _ _) m
    set e : ℕ → (TorusSite m → Fin M.dim → ℝ) → ℝ := fun k Y =>
      expCoef ((fullModel T fam spec s.h s.l).law m) (vCo (L := L) V Y) (wCo (L := L) V Y) k with he
    have hlog := fun x => alp_log_prod H.frame (Y x) w
    choose y hy1 hy2 using hlog
    let Y' : ℝ → TorusSite m → Fin M.dim → ℝ := fun g x => y x g
    have hY'lim : ∀ x a, Tendsto (fun g => Y' g x a) (𝓝[>] 0) (𝓝 (Y x a + w a)) := fun x a => tendsto_pi_nhds.mp (hy2 x) a
    have hYR : ∀ x a, |Y x a| ≤ R₀ := fun x a => (hY x a).trans (by rw [hR₀]; linarith)
    have hev1 : ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ x a, |Y' g x a| ≤ R₀ := by
      refine eventually_all.mpr fun x => eventually_all.mpr fun a => ?_
      have h1 : |Y x a + w a| < R₀ := by
        have := abs_add_le (Y x a) (w a)
        have := hY x a
        have := hwW a
        rw [hR₀]; linarith
      exact ((hY'lim x a).abs.eventually_lt_const h1).mono fun g hg => hg.le
    have hev2 : ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ x, expG M T (fun a => g * Y' g x a) =
        expG M T (fun a => g * Y x a) * expG M T fun a => g * w a := eventually_all.mpr hy1
    set g₂ : ℝ := min (min g₁ 1) (r₁ / R₀) with hg₂
    have hg₂0 : 0 < g₂ := lt_min (lt_min hg₁ one_pos) (div_pos hr₁0 hR₀0)
    have hev3 : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ∈ Set.Ioo 0 g₂ := Ioo_mem_nhdsGT hg₂0
    -- bound of the coefficients on the torus
    set E : ℝ := ∑ k ∈ Finset.range 5, (R₀ ^ (k + 2) * BP + B') with hE
    have hterm : ∀ k ∈ Finset.range 5, 0 ≤ R₀ ^ (k + 2) * BP + B' := fun k _ => by positivity
    have heb : ∀ k < 5, ∀ Y : TorusSite m → Fin M.dim → ℝ, (∀ x a, |Y x a| ≤ R₀) → |e k Y| ≤ E := fun k hk Y hY => by
      have h1 := hcmp s V hV m Y hY k
      have h2 := (norm_fst_le _).trans (alp_ev_bound s.hA hcw0 (hPN k) (hlen k) hR₀1 (ζ := yFld Y) fun y => by
        rw [hcw, mul_one]; exact hY _ _)
      rw [Real.norm_eq_abs] at h2
      have h3 : Real.exp (-c * m) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith)
      have h4 : |e k Y| ≤ R₀ ^ (k + 2) * BP + B' := by
        have h5 : e k Y = (e k Y - ((P k).ev (yFld Y)).1) + ((P k).ev (yFld Y)).1 := by ring
        rw [h5]
        refine (abs_add_le _ _).trans ?_
        have h6 : B' * Real.exp (-c * m) ≤ B' := mul_le_of_le_one_right hB' h3
        exact (add_le_add (h1.trans h6) h2).trans (by linarith)
      exact h4.trans (Finset.single_le_sum hterm (Finset.mem_range.mpr hk))
    have hE0 : 0 ≤ E := Finset.sum_nonneg hterm
    -- the second orders are close for small `g`
    have hclose : ∀ᶠ g in 𝓝[>] (0 : ℝ), |((P 2).ev (yFld (Y' g))).1 - ((P 2).ev (yFld Y)).1| ≤
        2 * (B' * Real.exp (-c * m)) + (2 * C' + 4 * E) * g := by
      filter_upwards [hev1, hev2, hev3] with g h1 h2 h3
      have hg : 0 < g := h3.1
      have hgg1 : g ≤ g₁ := (h3.2.le.trans (min_le_left _ _)).trans (min_le_left _ _)
      have hg1 : g ≤ 1 := (h3.2.le.trans (min_le_left _ _)).trans (min_le_right _ _)
      have hgR : g * R₀ ≤ r₁ := by have := h3.2.le.trans (min_le_right _ _); rwa [le_div_iff₀ hR₀0] at this
      have h4 := hexpm (Y' g) h1 g hg hgg1
      have h5 := hexpm Y hYR g hg hgg1
      rw [hright m Y (Y' g) (expG M T fun a => g * w a) R₀ g r₁ hg (min_le_right _ _) hYR hgR h2] at h4
      have e4 : ∀ f : ℕ → ℝ, ∑ k ∈ Finset.Icc 1 4, f k = f 1 + f 2 + f 3 + f 4 := fun f => by
        rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        ring
      rw [e4] at h4 h5
      have z1 : e 1 (Y' g) = 0 := alp_first H hσ hB hr hV hl m (Y' g)
      have z2 : e 1 Y = 0 := alp_first H hσ hB hr hV hl m Y
      change |_ - (g ^ 1 * e 1 (Y' g) + g ^ 2 * e 2 (Y' g) + g ^ 3 * e 3 (Y' g) + g ^ 4 * e 4 (Y' g))| ≤ _ at h4
      change |_ - (g ^ 1 * e 1 Y + g ^ 2 * e 2 Y + g ^ 3 * e 3 Y + g ^ 4 * e 4 Y)| ≤ _ at h5
      rw [z1] at h4
      rw [z2] at h5
      have b3 := abs_le.mp (heb 3 (by norm_num) (Y' g) h1)
      have b3' := abs_le.mp (heb 3 (by norm_num) Y hYR)
      have b4 := abs_le.mp (heb 4 (by norm_num) (Y' g) h1)
      have b4' := abs_le.mp (heb 4 (by norm_num) Y hYR)
      have hd3 : |g * (e 3 (Y' g) - e 3 Y)| ≤ g * (2 * E) := by
        rw [abs_mul, abs_of_pos hg]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [b3.1, b3'.2], by linarith [b3.2, b3'.1]⟩) hg.le
      have hd4 : |g ^ 2 * (e 4 (Y' g) - e 4 Y)| ≤ g * (2 * E) := by
        rw [abs_mul, abs_of_pos (by positivity)]
        refine mul_le_mul (by nlinarith) (abs_le.mpr ⟨by linarith [b4.1, b4'.2], by linarith [b4.2, b4'.1]⟩) (abs_nonneg _) hg.le
      have h6 : |e 2 (Y' g) - e 2 Y| ≤ (2 * C' + 4 * E) * g := by
        set X := (fullModel T fam spec s.h s.l).anchorLog m r₁ g Y
        have h7 : g ^ 2 * (e 2 (Y' g) - e 2 Y) = (X - (g ^ 1 * 0 + g ^ 2 * e 2 Y + g ^ 3 * e 3 Y + g ^ 4 * e 4 Y)) -
            (X - (g ^ 1 * 0 + g ^ 2 * e 2 (Y' g) + g ^ 3 * e 3 (Y' g) + g ^ 4 * e 4 (Y' g))) -
              g ^ 2 * (g * (e 3 (Y' g) - e 3 Y)) - g ^ 2 * (g ^ 2 * (e 4 (Y' g) - e 4 Y)) := by ring
        have hg2 : 0 < g ^ 2 := by positivity
        have h8 : g ^ 2 * |e 2 (Y' g) - e 2 Y| ≤ g ^ 2 * ((2 * C' + 4 * E) * g) := by
          rw [← abs_of_pos hg2, ← abs_mul, abs_of_pos hg2, h7]
          refine (abs_sub _ _).trans ?_
          have t1 := (abs_sub ((X - (g ^ 1 * 0 + g ^ 2 * e 2 Y + g ^ 3 * e 3 Y + g ^ 4 * e 4 Y)) -
            (X - (g ^ 1 * 0 + g ^ 2 * e 2 (Y' g) + g ^ 3 * e 3 (Y' g) + g ^ 4 * e 4 (Y' g)))) (g ^ 2 * (g * (e 3 (Y' g) - e 3 Y))))
          have t2 := (abs_sub (X - (g ^ 1 * 0 + g ^ 2 * e 2 Y + g ^ 3 * e 3 Y + g ^ 4 * e 4 Y))
            (X - (g ^ 1 * 0 + g ^ 2 * e 2 (Y' g) + g ^ 3 * e 3 (Y' g) + g ^ 4 * e 4 (Y' g))))
          have t3 : |g ^ 2 * (g * (e 3 (Y' g) - e 3 Y))| ≤ g ^ 2 * (g * (2 * E)) := by
            rw [abs_mul, abs_of_pos hg2]; exact mul_le_mul_of_nonneg_left hd3 hg2.le
          have t4 : |g ^ 2 * (g ^ 2 * (e 4 (Y' g) - e 4 Y))| ≤ g ^ 2 * (g * (2 * E)) := by
            rw [abs_mul, abs_of_pos hg2]; exact mul_le_mul_of_nonneg_left hd4 hg2.le
          have t5 : C' * g ^ 5 ≤ g ^ 2 * (C' * g) := by
            have : g ^ 5 ≤ g ^ 3 := pow_le_pow_of_le_one hg.le hg1 (by norm_num)
            calc _ ≤ C' * g ^ 3 := mul_le_mul_of_nonneg_left this hC'
              _ = _ := by ring
          linarith
        exact le_of_mul_le_mul_left h8 hg2
      have h9 := hcmp s V hV m (Y' g) h1 2
      have h10 := hcmp s V hV m Y hYR 2
      change |e 2 (Y' g) - _| ≤ _ at h9
      change |e 2 Y - _| ≤ _ at h10
      rw [abs_le] at h6 h9 h10 ⊢
      constructor <;> linarith [h6.1, h6.2, h9.1, h9.2, h10.1, h10.2]
    -- the limit
    have hl1 : Tendsto (fun g => |((P 2).ev (yFld (Y' g))).1 - ((P 2).ev (yFld Y)).1|) (𝓝[>] 0)
        (𝓝 |((P 2).ev fun y => yFld Y y + w y.2).1 - ((P 2).ev (yFld Y)).1|) := by
      have h1 := alp_ev_tendsto (l := 𝓝[>] (0 : ℝ)) s.hA hcw0 (hPN 2) (hlen 2) (f := fun g => yFld (Y' g))
        (ζ := fun y => yFld Y y + w y.2) hR₀1 (hev1.mono fun g hg y => by rw [hcw, mul_one]; exact hg _ _)
        fun y => hY'lim (projTorus m y.1) y.2
      exact (((continuous_fst.tendsto _).comp h1).sub_const _).abs
    have hl2 : Tendsto (fun g : ℝ => 2 * (B' * Real.exp (-c * m)) + (2 * C' + 4 * E) * g) (𝓝[>] 0)
        (𝓝 (2 * (B' * Real.exp (-c * m)) + (2 * C' + 4 * E) * 0)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds
    have := le_of_tendsto_of_tendsto hl1 hl2 hclose
    rwa [mul_zero, add_zero] at this
  -- large tori
  let Yn : ∀ n : ℕ, TorusSite (n + 4) → Fin M.dim → ℝ := fun n => restr (n + 4) Y
  have hlim : ∀ y, ∀ᶠ n in atTop, yFld (Yn n) y = Y y := fun y => (yFld_restr Y y.1).mono fun n hn => hn y.2
  have h1 := kFam_tendsto H.toStepCtx hV 2 (Yn := fun n => yFld (Yn n)) (R := R) (fun n y => hR _) hlim
  have h2 := kFam_tendsto H.toStepCtx hV 2 (Yn := fun n y => yFld (Yn n) y + w y.2) (Y := fun y => Y y + w y.2) (R := R + W)
    (fun n y => (abs_add_le _ _).trans (add_le_add (hR _) (hwW _))) fun y => (hlim y).mono fun n hn => by rw [hn]
  have h3 := (h2.sub h1).abs
  have h4 : Tendsto (fun n : ℕ => 2 * (B' * Real.exp (-c * (n + 4 : ℕ)))) atTop (𝓝 (2 * (B' * 0))) := by
    refine (Tendsto.const_mul _ ?_).const_mul _
    refine Real.tendsto_exp_atBot.comp ?_
    exact Tendsto.const_mul_atTop_of_neg (by linarith) (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4))
  have h5 := le_of_tendsto_of_tendsto' h3 h4 fun n => htor (n + 4) (Yn n) fun x a => hR _
  rw [mul_zero, mul_zero] at h5
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h5)

end PCMMassGap
