-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitInvP30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaDLap30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, the partition function in the chart of the step

`ald_left`: the integral of `exp(-totalVertex)` over small fluctuations through the order `g²`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β : ℝ}
  {s : DI M L σ β} {B r : ℝ}

/-- A finite field is bounded. -/
lemma ald_bdd {κ ι : Type} [Fintype κ] [Fintype ι] (Y : κ → ι → ℝ) (x : κ) (a : ι) : |Y x a| ≤ ∑ x, ∑ a, |Y x a| :=
  (Finset.single_le_sum (f := fun a => |Y x a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (f := fun x => ∑ a, |Y x a|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ x))

/-- The Gaussian law has all moments of the size with a small Gaussian weight. -/
lemma ald_int (H : TorCtx M T L fam spec τ) (h : ℕ) (l : CanonLists M σ) (m : ℕ) [NeZero m] {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (k : ℕ) :
    Integrable (fun Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) =>
      zN (L := L) R₀ Z ^ k * Real.exp (holePrecLowerConst L / 8 * ∑ p, Z p ^ 2)) ((fullModel T fam spec h l).law m) := by
  set c := holePrecLowerConst L with hc
  have hc0 : 0 < c := holePrecLowerConst_pos H.six
  have hcoord : ∀ p, Measurable fun Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) => Z p := measurable_coord
  have hqm : Measurable fun Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) => c / 8 * ∑ p, Z p ^ 2 :=
    (Finset.measurable_sum _ fun p _ => (hcoord p).pow_const 2).const_mul _
  obtain ⟨C₁, hC₁⟩ := zN_pow_le (M := M) (L := L) (m := m) hR₀ (show 0 < c / 8 by positivity) k
  have h1 := (isPrec_colorCov H.six fam H.hhist h m M.dim).integrable_exp_sq (a := c / 4) (by linarith)
  rw [← law_full (T := T) (fam := fam) (spec := spec) h l m] at h1
  refine (h1.const_mul C₁).mono' (((measurable_zN R₀).pow_const k).mul
    (Real.measurable_exp.comp hqm)).aestronglyMeasurable (Filter.Eventually.of_forall fun Z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_zN hR₀ Z)) k) (Real.exp_pos _).le)]
  calc _ ≤ (C₁ * Real.exp (c / 8 * ∑ p, Z p ^ 2)) * Real.exp (c / 8 * ∑ p, Z p ^ 2) :=
        mul_le_mul_of_nonneg_right (hC₁ Z) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Off a region of small angles the fluctuation is large. -/
lemma ald_far {m : ℕ} [NeZero m] {R₀ g ρ : ℝ} (hR₀ : 0 ≤ R₀) (hg : 0 < g) (hρ : 0 < ρ)
    {Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)} (hZ : ¬ ∀ p, |g * Z p| ≤ ρ) :
    1 ≤ (1 / ρ) * (g * zN (L := L) R₀ Z) := by
  simp only [not_forall, not_le] at hZ
  obtain ⟨p, hp⟩ := hZ
  rw [abs_mul, abs_of_pos hg] at hp
  have h1 : |Z p| ≤ zN (L := L) R₀ Z := by
    have := Finset.single_le_sum (f := fun p => |Z p|) (fun p _ => abs_nonneg _) (Finset.mem_univ p)
    change _ ≤ R₀ + 1 + _
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hg.le
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hρ]
  linarith

lemma ald_box_meas {m : ℕ} [NeZero m] (g ρ : ℝ) :
    MeasurableSet {Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) | ∀ p, |g * Z p| ≤ ρ} := by
  have : {Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) | ∀ p, |g * Z p| ≤ ρ} =
      ⋂ p, {Z | |g * Z p| ≤ ρ} := by ext Z; simp
  rw [this]
  exact MeasurableSet.iInter fun p => measurableSet_le ((measurable_coord p).const_mul g).abs measurable_const

/-- **The partition function of the step through order two.** -/
theorem ald_left (H : TorCtx M T L fam spec τ) (hσ : 0 ≤ σ) (hB : 0 ≤ B) (hr : 0 < r)
    {V₀ : Fin 4 → Fam (Leg M.dim)} (hV₀ : VertexOrders M T fam spec s τ B r V₀) (m : ℕ) [NeZero m]
    (Y : TorusSite m → Fin M.dim → ℝ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r₁, 0 < r₁ → r₁ ≤ r₀ → ∃ C' g₀ : ℝ, 0 < g₀ ∧ ∀ g, 0 < g → g ≤ g₀ →
      |∫ Z in {Z | ∀ p, |g * Z p| ≤ r₁},
          Real.exp (-(fullModel T fam spec s.h s.l).totalVertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z)
            ∂((fullModel T fam spec s.h s.l).law m) -
        (1 - g * ∫ Z, wCo (L := L) V₀ Y 0 Z ∂((fullModel T fam spec s.h s.l).law m) +
          g ^ 2 * ((∫ Z, wCo (L := L) V₀ Y 0 Z ^ 2 ∂((fullModel T fam spec s.h s.l).law m)) / 2 -
            ∫ Z, wCo (L := L) V₀ Y 1 Z ∂((fullModel T fam spec s.h s.l).law m)))| ≤ C' * g ^ 3 := by
  have hτ := H.τ_pos
  set c := holePrecLowerConst L with hc
  have hc0 : 0 < c := holePrecLowerConst_pos H.six
  obtain ⟨G, hG, hGs⟩ := exists_zQ_sum (M := M) (L := L) hτ
  refine ⟨min r (min 1 (c / (16 * (B * G + 1)))), lt_min hr (lt_min one_pos (by positivity)), fun r₁ hr₁ hr₁0 => ?_⟩
  set R₀ : ℝ := ∑ x, ∑ a, |Y x a| + 1 with hR₀'
  have hR₀ : 0 < R₀ := by
    have : 0 ≤ ∑ x, ∑ a, |Y x a| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hY : ∀ x a, |Y x a| ≤ R₀ := fun x a => (ald_bdd Y x a).trans (by linarith)
  obtain ⟨hV, hcount⟩ := hV₀.core hτ.le
  set V : Fin 4 → Fam (Leg M.dim) := fun j => (V₀ j).core with hVdef
  have hwco : wCo (L := L) (m := m) V₀ Y = wCo (L := L) V Y := by
    funext j Z; unfold wCo; rw [hVdef]; simp only [Fam.core_ev]
  rw [hwco]
  have hr₁r : r₁ ≤ r := hr₁0.trans (min_le_left _ _)
  have hr₁1 : r₁ ≤ 1 := hr₁0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₁c : 2 * B * r₁ * G ≤ c / 8 := by
    have h1 : r₁ ≤ c / (16 * (B * G + 1)) := hr₁0.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg hB hG]
  set 𝒮 := fullModel T fam spec s.h s.l with h𝒮
  set μ := 𝒮.law m with hμ
  have hμ' : μ = _ := law_full (T := T) (fam := fam) (spec := spec) s.h s.l m
  have : IsProbabilityMeasure μ := by rw [hμ']; infer_instance
  set n : ℝ := ((Fintype.card (TorusSite m) : ℕ) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set C : ℝ := 3 * (n * B) + n * (2 * B * R₀ ^ 2 + B) with hC
  have hC0 : 0 ≤ C := by positivity
  have hnB0 : 0 ≤ n * B := by positivity
  have hnR0 : 0 ≤ n * (2 * B * R₀ ^ 2 + B) := by positivity
  have hnBC : n * B ≤ C := by rw [hC]; linarith
  set g₀ : ℝ := min 1 (r₁ / R₀) with hg₀
  have hg₀0 : 0 < g₀ := lt_min one_pos (div_pos hr₁ hR₀)
  let N : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) → ℝ := zN (L := L) R₀
  let q : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) → ℝ := fun Z => c / 8 * ∑ p, Z p ^ 2
  have hN1 : ∀ Z, 1 ≤ N Z := fun Z => one_le_zN hR₀.le Z
  have hN0 : ∀ Z, 0 ≤ N Z := fun Z => zero_le_one.trans (hN1 Z)
  have hcoef : ∀ j Z, |wCo (L := L) V Y j Z| ≤ n * B * N Z ^ 7 := fun j Z => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _O : TorusSite m, B * N Z ^ 7 := Finset.sum_le_sum fun O _ =>
          hV.bd.coef_le hB hτ.le hR₀.le hY Z (cen O) j
      _ = n * B * N Z ^ 7 := by simp [hn]; ring
  have hwm : ∀ j, AEStronglyMeasurable (wCo (L := L) V Y j) μ := fun j => (Finset.measurable_sum _ fun O _ =>
    measurable_ev hτ.le hV.bd hcount hR₀.le hY j (cen O)).aestronglyMeasurable
  obtain ⟨C', -, hmain⟩ := ald_second (μ := μ) (N := N) (q := q) (a := wCo (L := L) V Y 0) (b := wCo (L := L) V Y 1)
    (k := 7) (C := C) (R := 1 / r₁) hN1
    (fun Z => mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => sq_nonneg _))
    (fun k => ald_int H s.h s.l m hR₀.le k) (measurable_zN R₀).aestronglyMeasurable hC0 (by positivity) (hwm 0) (hwm 1)
    (fun Z => (hcoef 0 Z).trans (mul_le_mul_of_nonneg_right hnBC (pow_nonneg (hN0 Z) 7)))
    (fun Z => (hcoef 1 Z).trans (mul_le_mul_of_nonneg_right hnBC (pow_nonneg (hN0 Z) 7)))
  refine ⟨C', g₀, hg₀0, fun g hg hgg => ?_⟩
  have hg1 : g ≤ 1 := hgg.trans (min_le_left _ _)
  have hgR : g * R₀ ≤ r₁ := by
    have := hgg.trans (min_le_right _ _)
    rwa [le_div_iff₀ hR₀] at this
  have h2 : ∀ Z, 𝒮.totalVertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z = ∑ O : TorusSite m,
      aFun M T fam spec s.h s.l g (shFld L (cen O) (zFld (L := L) Y Z)) := fun Z => by
    rw [totalVertex_eq]
    exact Finset.sum_congr rfl fun O _ => anchorAt_aFun H.frame H.six s.h s.l m hg Y Z O
  refine hmain g hg hg1 _ _ (ald_box_meas g r₁) (Finset.measurable_sum _ fun i _ =>
    measurable_vertex s.h s.l m H.frame hσ H.proj _ _ i).aestronglyMeasurable (fun Z hZ => ald_far hR₀.le hg hr₁ hZ)
    (fun Z hZ => ?_) fun Z hZ => ?_
  · -- the expansion
    have h3 : ∑ j : Fin 4, g ^ ((j : ℕ) + 1) * wCo (L := L) V Y j Z = ∑ O : TorusSite m, ∑ j : Fin 4,
        g ^ ((j : ℕ) + 1) * ((V j).ev (shFld L (cen O) (zFld (L := L) Y Z))).1 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by unfold wCo; rw [Finset.mul_sum]
    have h4 : |𝒮.totalVertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z -
        ∑ j : Fin 4, g ^ ((j : ℕ) + 1) * wCo (L := L) V Y j Z| ≤ n * B * (g ^ 5 * N Z ^ 7) := by
      rw [h2, h3, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _O : TorusSite m, B * (g ^ 5 * N Z ^ 7) := Finset.sum_le_sum fun O _ =>
            hV.anchor_exp hτ.le hR₀.le hg hg1 hY Z (cen O) fun x =>
              (small_shFld hg hgR hY hZ (cen O) x).trans hr₁r
        _ = n * B * (g ^ 5 * N Z ^ 7) := by simp [hn]; ring
    rw [Fin.sum_univ_four] at h4
    norm_num at h4
    set w := 𝒮.totalVertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z
    have h5 := hcoef 2 Z
    have h6 := hcoef 3 Z
    set P := N Z ^ 7
    have hP : 0 ≤ P := pow_nonneg (hN0 Z) 7
    have hK : 0 ≤ n * B * P := by positivity
    have g5 : g ^ 5 ≤ g ^ 3 := pow_le_pow_of_le_one hg.le hg1 (by norm_num)
    have g4 : g ^ 4 ≤ g ^ 3 := pow_le_pow_of_le_one hg.le hg1 (by norm_num)
    have g3 : 0 ≤ g ^ 3 := by positivity
    have e1 : |g ^ 3 * wCo (L := L) V Y 2 Z| ≤ g ^ 3 * (n * B * P) := by
      rw [abs_mul, abs_of_nonneg g3]; exact mul_le_mul_of_nonneg_left h5 g3
    have e2 : |g ^ 4 * wCo (L := L) V Y 3 Z| ≤ g ^ 3 * (n * B * P) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul g4 h6 (abs_nonneg _) g3
    have e3 : n * B * (g ^ 5 * P) ≤ g ^ 3 * (n * B * P) := by
      calc _ = g ^ 5 * (n * B * P) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right g5 hK
    have e4 : 3 * (g ^ 3 * (n * B * P)) ≤ C * (g ^ 3 * P) := by
      have : 0 ≤ n * (2 * B * R₀ ^ 2 + B) * (g ^ 3 * P) := by positivity
      rw [hC]; linarith
    refine le_trans ?_ e4
    rw [abs_le] at h4 e1 e2 ⊢
    constructor <;> linarith [h4.1, h4.2, e1.1, e1.2, e2.1, e2.2]
  · -- the bound
    rw [h2]
    have h3 : ∀ O : TorusSite m, |aFun M T fam spec s.h s.l g (shFld L (cen O) (zFld (L := L) Y Z))| ≤
        2 * B * r₁ * zQ (L := L) τ Z O + (2 * B * R₀ ^ 2 + B) := fun O => by
      set S := R₀ + Real.sqrt (zQ (L := L) τ Z O) with hS
      have hS0 : 0 ≤ S := add_nonneg hR₀.le (Real.sqrt_nonneg _)
      set t := min r₁ (g * S) with ht
      have ht0 : 0 ≤ t := le_min hr₁.le (mul_nonneg hg.le hS0)
      have hsm := small_shFld hg hgR hY hZ (cen O)
      have h4 := hV.size _ g t hg hg1 ht0 ((min_le_left _ _).trans hr₁1)
        (fun x => (hsm x).trans hr₁r) (fun x => by
          have hw1 := one_le_lwt (d := M.dim) L hτ.le 0 x
          rw [ht, min_mul_of_nonneg _ _ (zero_le_one.trans hw1)]
          refine le_min ((hsm x).trans (le_mul_of_one_le_right hr₁.le hw1)) ?_
          rw [abs_mul, abs_of_pos hg, mul_assoc]
          exact mul_le_mul_of_nonneg_left (zFld_weight hτ.le hR₀.le hY Z O x) hg.le)
        (bdd_shFld hR₀.le hY Z (cen O))
      have h5 : |aFun M T fam spec s.h s.l g (shFld L (cen O) (zFld (L := L) Y Z))| ≤
          B * ((g ^ 2)⁻¹ * t ^ 3) + B * t := (norm_fst_le (vFun M T fam spec s g _)).trans h4
      have h6 : (g ^ 2)⁻¹ * t ^ 3 ≤ r₁ * S ^ 2 := by
        have h7 : t ^ 3 ≤ r₁ * (g * S) ^ 2 := by
          calc t ^ 3 = t * t ^ 2 := by ring
            _ ≤ r₁ * (g * S) ^ 2 := mul_le_mul (min_le_left _ _)
                (pow_le_pow_left₀ ht0 (min_le_right _ _) 2) (by positivity) hr₁.le
        rw [inv_mul_le_iff₀ (by positivity)]
        calc _ ≤ _ := h7
          _ = _ := by ring
      have h8 : S ^ 2 ≤ 2 * R₀ ^ 2 + 2 * zQ (L := L) τ Z O := by
        have h9 := Real.sq_sqrt (zQ_nonneg (L := L) (τ := τ) Z O)
        rw [hS]
        nlinarith [sq_nonneg (R₀ - Real.sqrt (zQ (L := L) τ Z O))]
      have h10 : B * ((g ^ 2)⁻¹ * t ^ 3) ≤ B * (r₁ * (2 * R₀ ^ 2 + 2 * zQ (L := L) τ Z O)) :=
        mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left h8 hr₁.le)) hB
      have h11 : B * t ≤ B := mul_le_of_le_one_right hB ((min_le_left _ _).trans hr₁1)
      have h12 : B * (r₁ * (2 * R₀ ^ 2)) ≤ 2 * B * R₀ ^ 2 := by
        have : B * R₀ ^ 2 * r₁ ≤ B * R₀ ^ 2 := mul_le_of_le_one_right (by positivity) hr₁1
        linarith
      calc _ ≤ _ := h5
        _ ≤ B * (r₁ * (2 * R₀ ^ 2 + 2 * zQ (L := L) τ Z O)) + B := add_le_add h10 h11
        _ = B * (r₁ * (2 * R₀ ^ 2)) + 2 * B * r₁ * zQ (L := L) τ Z O + B := by ring
        _ ≤ _ := by linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun O _ => h3 O).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have h13 : 2 * B * r₁ * ∑ O : TorusSite m, zQ (L := L) τ Z O ≤ q Z := by
      calc _ ≤ 2 * B * r₁ * (G * ∑ p, Z p ^ 2) := mul_le_mul_of_nonneg_left (hGs m Z) (by positivity)
        _ = (2 * B * r₁ * G) * ∑ p, Z p ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hr₁c (Finset.sum_nonneg fun p _ => sq_nonneg _)
    refine add_le_add h13 ?_
    change n * (2 * B * R₀ ^ 2 + B) ≤ C
    rw [hC]; linarith

end PCMMassGap
