-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitStationary30B
import Mathlib

/-!
# Section 3, the canonical orbit: orders of vanishing

`UO D w k f`: at fields in `D` that are at most `r` everywhere and at most `s` times the weight, `|f| ≤ C s ^ k`, uniformly
in the index. `UOM` is the same for matrices. The rules are used to find the lowest order of the vertices.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-- Uniform vanishing of order `k` at fields in `D`. -/
def UO {Λ Y : Type} (D : (Λ → ℝ) → Prop) (w : Y → Λ → ℝ) (k : ℕ) (f : Y → (Λ → ℝ) → ℝ) : Prop :=
  ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r ≤ 1 ∧ ∀ y (ζ : Λ → ℝ) (s : ℝ), D ζ → 0 ≤ s → s ≤ 1 →
    (∀ l, |ζ l| ≤ r) → (∀ l, |ζ l| ≤ s * w y l) → |f y ζ| ≤ C * s ^ k

/-- Uniform vanishing of all entries. -/
def UOM {Λ Y : Type} {N : ℕ} (D : (Λ → ℝ) → Prop) (w : Y → Λ → ℝ) (k : ℕ)
    (F : Y → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ j : MatIdx N, UO D w k fun y ζ => matCoord (F y ζ) j

namespace UO

variable {Λ X Y : Type} {D : (Λ → ℝ) → Prop} {w : Y → Λ → ℝ} {k k' : ℕ} {f g : Y → (Λ → ℝ) → ℝ}

lemma congr (h : UO D w k f) (hfg : ∀ y ζ, D ζ → (∀ l, |ζ l| ≤ 1) → f y ζ = g y ζ) : UO D w k g := by
  obtain ⟨C, r, hC, hr, hr1, h1⟩ := h
  exact ⟨C, r, hC, hr, hr1, fun y ζ s hD hs hs1 h2 h3 => by
    rw [← hfg y ζ hD fun l => (h2 l).trans hr1]; exact h1 y ζ s hD hs hs1 h2 h3⟩

lemma subset {D' : (Λ → ℝ) → Prop} (h : UO D w k f) (hD : ∀ ζ, D' ζ → D ζ) : UO D' w k f := by
  obtain ⟨C, r, hC, hr, hr1, h1⟩ := h
  exact ⟨C, r, hC, hr, hr1, fun y ζ s hD' => h1 y ζ s (hD ζ hD')⟩

lemma mono (h : UO D w k f) (hk : k' ≤ k) : UO D w k' f := by
  obtain ⟨C, r, hC, hr, hr1, h1⟩ := h
  exact ⟨C, r, hC, hr, hr1, fun y ζ s hD hs hs1 h2 h3 => (h1 y ζ s hD hs hs1 h2 h3).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs hs1 hk) hC)⟩

lemma add (hf : UO D w k f) (hg : UO D w k g) : UO D w k fun y ζ => f y ζ + g y ζ := by
  obtain ⟨C, r, hC, hr, hr1, h1⟩ := hf
  obtain ⟨C', r', hC', hr', _, h1'⟩ := hg
  refine ⟨C + C', min r r', add_nonneg hC hC', lt_min hr hr', (min_le_left _ _).trans hr1,
    fun y ζ s hD hs hs1 h2 h3 => ?_⟩
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add (h1 y ζ s hD hs hs1 (fun l => (h2 l).trans (min_le_left _ _)) h3)
    (h1' y ζ s hD hs hs1 (fun l => (h2 l).trans (min_le_right _ _)) h3)

lemma const (c : ℝ) : UO D w 0 fun _ _ => c :=
  ⟨|c|, 1, abs_nonneg c, one_pos, le_rfl, fun _ _ _ _ _ _ _ _ => by simp⟩

lemma zero (k : ℕ) : UO D w k fun _ _ => 0 :=
  ⟨0, 1, le_rfl, one_pos, le_rfl, fun _ _ _ _ _ _ _ _ => by simp⟩

lemma mul (hf : UO D w k f) (hg : UO D w k' g) : UO D w (k + k') fun y ζ => f y ζ * g y ζ := by
  obtain ⟨C, r, hC, hr, hr1, h1⟩ := hf
  obtain ⟨C', r', hC', hr', _, h1'⟩ := hg
  refine ⟨C * C', min r r', mul_nonneg hC hC', lt_min hr hr', (min_le_left _ _).trans hr1,
    fun y ζ s hD hs hs1 h2 h3 => ?_⟩
  rw [abs_mul]
  calc _ ≤ (C * s ^ k) * (C' * s ^ k') := mul_le_mul
        (h1 y ζ s hD hs hs1 (fun l => (h2 l).trans (min_le_left _ _)) h3)
        (h1' y ζ s hD hs hs1 (fun l => (h2 l).trans (min_le_right _ _)) h3) (abs_nonneg _)
        (mul_nonneg hC (pow_nonneg hs _))
    _ = _ := by rw [pow_add]; ring

lemma smul (c : ℝ) (hf : UO D w k f) : UO D w k fun y ζ => c * f y ζ := by
  have := (const (D := D) (w := w) c).mul hf
  rwa [zero_add] at this

lemma neg (hf : UO D w k f) : UO D w k fun y ζ => -f y ζ :=
  (hf.smul (-1)).congr fun y ζ _ _ => by ring

lemma sub (hf : UO D w k f) (hg : UO D w k g) : UO D w k fun y ζ => f y ζ - g y ζ :=
  (hf.add hg.neg).congr fun y ζ _ _ => by ring

lemma fsum {κ : Type} (S : Finset κ) {f : κ → Y → (Λ → ℝ) → ℝ} (h : ∀ j ∈ S, UO D w k (f j)) :
    UO D w k fun y ζ => ∑ j ∈ S, f j y ζ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (zero k).congr fun y ζ _ _ => by rw [Finset.sum_empty]
  | insert j S hj ih =>
    exact ((h j (Finset.mem_insert_self j S)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).congr
      fun y ζ _ _ => by rw [Finset.sum_insert hj]

lemma fprod {κ : Type} (S : Finset κ) {f : κ → Y → (Λ → ℝ) → ℝ} (h : ∀ j ∈ S, UO D w 1 (f j)) :
    UO D w S.card fun y ζ => ∏ j ∈ S, f j y ζ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (const 1).congr fun y ζ _ _ => by rw [Finset.prod_empty]
  | insert j S hj ih =>
    rw [Finset.card_insert_of_notMem hj, add_comm]
    exact ((h j (Finset.mem_insert_self j S)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).congr
      fun y ζ _ _ => by rw [Finset.prod_insert hj]

/-- Sum against a kernel, with a change of the weight. -/
lemma ksum {κ : Type} {w' : X → Λ → ℝ} {f : X → (Λ → ℝ) → ℝ} (hf : UO D w' k f) (hw' : ∀ x l, 1 ≤ w' x l)
    (t : Y → κ → X) (a : Y → κ → ℝ) (c : Y → κ → ℝ) (hc1 : ∀ y j, 1 ≤ c y j)
    (hc : ∀ y j l, w y l ≤ c y j * w' (t y j) l) {K : ℝ}
    (hK : ∀ y (S : Finset κ), ∑ j ∈ S, |a y j| * c y j ^ k ≤ K) :
    UO D w k fun y ζ => ∑' j, a y j * f (t y j) ζ := by
  obtain ⟨C, r, hC, hr, hr1, h1⟩ := hf
  refine ⟨C * |K|, r, by positivity, hr, hr1, fun y ζ s hD hs hs1 h2 h3 => ?_⟩
  -- the bound of one term also holds if `c s` is larger than one
  have hterm : ∀ j, |f (t y j) ζ| ≤ C * (c y j * s) ^ k := fun j => by
    have hcs : 0 ≤ c y j * s := mul_nonneg (zero_le_one.trans (hc1 y j)) hs
    rcases le_total (c y j * s) 1 with hle | hge
    · refine h1 _ ζ _ hD hcs hle h2 fun l => (h3 l).trans ?_
      calc s * w y l ≤ s * (c y j * w' (t y j) l) := mul_le_mul_of_nonneg_left (hc y j l) hs
        _ = _ := by ring
    · have h4 := h1 (t y j) ζ 1 hD zero_le_one le_rfl h2 fun l => by
        rw [one_mul]; exact ((h2 l).trans hr1).trans (hw' _ l)
      rw [one_pow, mul_one] at h4
      exact h4.trans (le_mul_of_one_le_right hC (one_le_pow₀ hge))
  have hs' : Summable fun j => |a y j| * c y j ^ k := summable_of_sum_le
    (fun j => mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans (hc1 y j)) _)) (hK y)
  have h5 : ∀ j, ‖a y j * f (t y j) ζ‖ ≤ (|a y j| * c y j ^ k) * (C * s ^ k) := fun j => by
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ |a y j| * (C * (c y j * s) ^ k) := mul_le_mul_of_nonneg_left (hterm j) (abs_nonneg _)
      _ = _ := by rw [mul_pow]; ring
  refine (tsum_of_norm_bounded (hs'.mul_right _).hasSum h5).trans ?_
  rw [tsum_mul_right]
  calc _ ≤ |K| * (C * s ^ k) := mul_le_mul_of_nonneg_right
        ((Real.tsum_le_of_sum_le (fun j => mul_nonneg (abs_nonneg _)
          (pow_nonneg (zero_le_one.trans (hc1 y j)) _)) (hK y)).trans (le_abs_self K)) (by positivity)
    _ = _ := by ring

/-- Change of the index with a bounded change of the weight. -/
lemma move {w' : X → Λ → ℝ} {f : X → (Λ → ℝ) → ℝ} (hf : UO D w' k f) (hw' : ∀ x l, 1 ≤ w' x l)
    (θ : Y → X) {c : ℝ} (hc1 : 1 ≤ c) (hc : ∀ y l, w y l ≤ c * w' (θ y) l) :
    UO D w k fun y => f (θ y) := by
  refine (ksum (κ := Unit) hf hw' (fun y _ => θ y) (fun _ _ => 1) (fun _ _ => c) (fun _ _ => hc1)
    (fun y _ l => hc y l) (K := c ^ k) fun y S => ?_).congr fun y ζ _ _ => by simp [tsum_fintype]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => by positivity).trans
    (by simp)

/-- A function with a uniform expansion that vanishes at zero is of order one. -/
lemma of_UT {Φ : Frame X Λ} {F : X → (Λ → ℝ) → RPair} (h : UT Φ 6 F) (h0 : ∀ x, F x (fun _ => 0) = 0)
    (θ : Y → X) (hw : ∀ y l, w y l ≤ Φ.w (θ y) l) : UO D w 1 fun y ζ => (F (θ y) ζ).1 := by
  obtain ⟨B, r, hB, hr, hr1, h1⟩ := h
  refine ⟨((6 : ℕ) + 1) * B, r, by positivity, hr, hr1, fun y ζ s _ hs hs1 h2 h3 => ?_⟩
  rw [pow_one]
  refine (norm_fst_le (F (θ y) ζ)).trans ?_
  exact (h1 (θ y)).norm_le_of_zero (Φ.hA _) (fun l => zero_le_one.trans (Φ.hw _ l)) hr.le (h0 _) hs hs1 h2
    fun l => (h3 l).trans (mul_le_mul_of_nonneg_left (hw y l) hs)

/-- A function with a uniform expansion is bounded. -/
lemma bdd_of_UT {Φ : Frame X Λ} {F : X → (Λ → ℝ) → RPair} (h : UT Φ 6 F)
    (θ : Y → X) (hw : ∀ y l, w y l ≤ Φ.w (θ y) l) : UO D w 0 fun y ζ => (F (θ y) ζ).1 := by
  obtain ⟨B, r, hB, hr, hr1, h1⟩ := h
  refine ⟨((6 : ℕ) + 2) * B, r, by positivity, hr, hr1, fun y ζ s _ hs hs1 h2 h3 => ?_⟩
  rw [pow_zero, mul_one]
  refine (norm_fst_le (F (θ y) ζ)).trans ?_
  obtain ⟨P, hP⟩ := h1 (θ y)
  exact hP.norm_le (Φ.hA _) (fun l => zero_le_one.trans (Φ.hw _ l)) hs hs1 h2
    fun l => (h3 l).trans (mul_le_mul_of_nonneg_left (hw y l) hs)

end UO

namespace UOM

variable {Λ X Y : Type} {N : ℕ} {D : (Λ → ℝ) → Prop} {w : Y → Λ → ℝ} {k k' : ℕ}
  {F G : Y → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ}

lemma congr (h : UOM D w k F) (hFG : ∀ y ζ, D ζ → (∀ l, |ζ l| ≤ 1) → F y ζ = G y ζ) : UOM D w k G :=
  fun j => (h j).congr fun y ζ h1 h2 => by rw [hFG y ζ h1 h2]

lemma mono (h : UOM D w k F) (hk : k' ≤ k) : UOM D w k' F := fun j => (h j).mono hk

lemma const (A : Matrix (Fin N) (Fin N) ℂ) : UOM D w 0 fun _ _ => A := fun j => UO.const _

lemma add (hF : UOM D w k F) (hG : UOM D w k G) : UOM D w k fun y ζ => F y ζ + G y ζ := fun j =>
  ((hF j).add (hG j)).congr fun y ζ _ _ => by rw [UM.matCoord_add]

lemma sub (hF : UOM D w k F) (hG : UOM D w k G) : UOM D w k fun y ζ => F y ζ - G y ζ := fun j =>
  ((hF j).sub (hG j)).congr fun y ζ _ _ => by rw [UM.matCoord_sub]

lemma smul (c : ℝ) (hF : UOM D w k F) : UOM D w k fun y ζ => (c : ℂ) • F y ζ := fun j =>
  ((hF j).smul c).congr fun y ζ _ _ => by rw [UM.matCoord_smul]

lemma conjTranspose (hF : UOM D w k F) : UOM D w k fun y ζ => (F y ζ)ᴴ := by
  rintro ⟨i, j, b⟩
  exact ((hF (j, i, b)).smul (if b then -1 else 1)).congr fun y ζ _ _ => by
    rw [UM.matCoord_conjTranspose]

lemma mul (hF : UOM D w k F) (hG : UOM D w k' G) : UOM D w (k + k') fun y ζ => F y ζ * G y ζ := by
  rintro ⟨i, j, b⟩
  cases b
  · refine (UO.fsum Finset.univ fun l _ => ((hF (i, l, false)).mul (hG (l, j, false))).sub
      ((hF (i, l, true)).mul (hG (l, j, true)))).congr fun y ζ _ _ => ?_
    rw [UM.matCoord_mul_re]
  · refine (UO.fsum Finset.univ fun l _ => ((hF (i, l, false)).mul (hG (l, j, true))).add
      ((hF (i, l, true)).mul (hG (l, j, false)))).congr fun y ζ _ _ => ?_
    rw [UM.matCoord_mul_im]

lemma frobInner (hF : UOM D w k F) (hG : UOM D w k' G) :
    UO D w (k + k') fun y ζ => PCMMassGap.frobInner (F y ζ) (G y ζ) :=
  (UO.fsum Finset.univ fun j _ => (hF j).mul (hG j)).congr fun y ζ _ _ => by
    rw [UM.frobInner_eq_matCoord]

lemma fsum {κ : Type} (S : Finset κ) {F : κ → Y → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ i ∈ S, UOM D w k (F i)) : UOM D w k fun y ζ => ∑ i ∈ S, F i y ζ := fun j => by
  have hs : ∀ (W : κ → Matrix (Fin N) (Fin N) ℂ),
      matCoord (∑ i ∈ S, W i) j = ∑ i ∈ S, matCoord (W i) j := fun W => by
    classical
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; unfold matCoord; split_ifs <;> simp
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, UM.matCoord_add,
        ih fun i hi' => h i (Finset.mem_insert_of_mem hi')]
  exact (UO.fsum S fun i hi => h i hi j).congr fun y ζ _ _ => (hs _).symm

lemma ksM {κ : Type} {w' : X → Λ → ℝ} {F : X → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ} (hF : UOM D w' k F)
    (hw' : ∀ x l, 1 ≤ w' x l) (t : Y → κ → X) (a : Y → κ → ℝ) (c : Y → κ → ℝ)
    (hc1 : ∀ y j, 1 ≤ c y j) (hc : ∀ y j l, w y l ≤ c y j * w' (t y j) l) {K : ℝ}
    (hK : ∀ y (S : Finset κ), ∑ j ∈ S, |a y j| * c y j ^ k ≤ K) :
    UOM D w k fun y ζ => PCMMassGap.ksM (a y) fun j => F (t y j) ζ := fun i =>
  ((hF i).ksum hw' t a c hc1 hc hK).congr fun y ζ _ _ => by rw [matCoord_ksM]

lemma move {w' : X → Λ → ℝ} {F : X → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ} (hF : UOM D w' k F)
    (hw' : ∀ x l, 1 ≤ w' x l) (θ : Y → X) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ y l, w y l ≤ c * w' (θ y) l) : UOM D w k fun y => F (θ y) := fun i =>
  (hF i).move hw' θ hc1 hc

/-- Lie algebra elements. -/
lemma lieElt {d : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ) {v : Fin d → Y → (Λ → ℝ) → ℝ}
    (hv : ∀ a, UO D w k (v a)) : UOM D w k fun y ζ => PCMMassGap.lieElt T fun a => v a y ζ := by
  have h : ∀ a : Fin d, UOM D w k fun y ζ => ((v a y ζ : ℝ) : ℂ) • T a := fun a j =>
    ((hv a).mul (UO.const (matCoord (T a) j))).congr fun y ζ _ _ => by rw [UM.matCoord_smul]
  exact fsum Finset.univ fun a _ => h a

end UOM

/-! ### First-order expansion of smooth maps -/

/-- First-order Taylor formula with a uniform quadratic error. -/
lemma taylor_one {σ : Type} [Fintype σ] {G : (σ → ℝ) → ℝ} (hG : ContDiffAt ℝ 2 G 0) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ (x : σ → ℝ) (s : ℝ), 0 ≤ s → s ≤ r → (∀ i, |x i| ≤ s) →
      |G x - G 0 - fderiv ℝ G 0 x| ≤ C * s ^ 2 := by
  have hcont : ContinuousAt (iteratedFDeriv ℝ 2 G) 0 := hG.continuousAt_iteratedFDeriv le_rfl
  set C := ‖iteratedFDeriv ℝ 2 G 0‖ + 1 with hC
  have hbd : ∀ᶠ x in nhds (0 : σ → ℝ), ‖iteratedFDeriv ℝ 2 G x‖ < C :=
    hcont.norm.eventually_lt continuousAt_const (by rw [hC]; linarith)
  have hsm : ∀ᶠ x in nhds (0 : σ → ℝ), ContDiffAt ℝ 2 G x := hG.eventually (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hbd.and hsm)
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  refine ⟨C, ε / 2, hC0, half_pos hε, fun x s hs hsε hx => ?_⟩
  have hxs : ‖x‖ ≤ s := (pi_norm_le_iff_of_nonneg hs).mpr fun i => by simpa using hx i
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (0 : σ → ℝ) + t • x ∈ Metric.ball (0 : σ → ℝ) ε := by
    intro t ht
    rw [zero_add, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have : t * ‖x‖ ≤ 1 * s := mul_le_mul ht.2 hxs (norm_nonneg _) zero_le_one
    linarith
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (f := G) (x := 0) (y := x)
    fun t ht => by exact_mod_cast (hball _ (hmem t ht)).2
  rw [zero_add] at htay
  have h2 : ∑ k ∈ Finset.range (1 + 1), (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k G 0 (fun _ => x) =
      G 0 + fderiv ℝ G 0 x := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [h2] at htay
  have h3 : G x - G 0 - fderiv ℝ G 0 x = ((1 : ℕ).factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
      (1 - t) ^ 1 • iteratedFDeriv ℝ (1 + 1) G (0 + t • x) (fun _ => x) := by
    conv_lhs => rw [htay]
    ring
  rw [h3]
  have hint : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ 1 •
      iteratedFDeriv ℝ (1 + 1) G (0 + t • x) (fun _ => x)‖ ≤ C * s ^ 2 * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith [ht.2]) _)]
    have h4 : (1 - t) ^ 1 ≤ 1 := by rw [pow_one]; linarith [ht.1]
    have h5 : ‖iteratedFDeriv ℝ (1 + 1) G (0 + t • x) (fun _ => x)‖ ≤ C * s ^ 2 := by
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul (hball _ (hmem t ht')).1.le (pow_le_pow_left₀ (norm_nonneg _) hxs _)
        (pow_nonneg (norm_nonneg _) _) hC0
    calc _ ≤ 1 * (C * s ^ 2) := mul_le_mul h4 h5 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  simpa using hint

/-- First-order expansion of the exponential. -/
lemma expMat_first_order {d N : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ) (j : MatIdx N) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ (x : Fin d → ℝ) (s : ℝ), 0 ≤ s → s ≤ r → (∀ i, |x i| ≤ s) →
      |matCoord (expMat T x - 1 - lieElt T x) j| ≤ C * s ^ 2 := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin d → ℝ => matCoord (expMat T x) j := by
    let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
    let _ := Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℝ) (α := ℂ)
    have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin d → ℝ => expMat T x j.1 j.2.1 :=
      (contDiff_entry j.1 j.2.1).comp (contDiff_expMat T)
    unfold matCoord
    split_ifs
    · exact Complex.imCLM.contDiff.comp h1
    · exact Complex.reCLM.contDiff.comp h1
  obtain ⟨C, r, hC, hr, h⟩ := taylor_one (hsm.contDiffAt.of_le
    (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top))
  refine ⟨C, r, hC, hr, fun x s hs hsr hx => ?_⟩
  -- the derivative at zero
  have hder : fderiv ℝ (fun x : Fin d → ℝ => matCoord (expMat T x) j) 0 x = matCoord (lieElt T x) j := by
    have h1 : HasFDerivAt (fun x : Fin d → ℝ => matCoord (expMat T x) j)
        (fderiv ℝ (fun x : Fin d → ℝ => matCoord (expMat T x) j) 0) ((0 : ℝ) • x) := by
      rw [zero_smul]
      exact ((hsm.differentiable (by simp)).differentiableAt).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => t • x) x 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
    have h2 := h1.comp_hasDerivAt (0 : ℝ) hline
    have h3 : HasDerivAt (fun t : ℝ => matCoord (expMat T (t • x)) j) (matCoord (lieElt T x) j) 0 := by
      let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
      let _ := Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℝ) (α := ℂ)
      let f : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℝ :=
        { toFun := fun A => matCoord A j
          map_add' := fun A B => UM.matCoord_add A B j
          map_smul' := fun c A => by
            have : c • A = (c : ℂ) • A := by ext i k; simp
            rw [this, UM.matCoord_smul]; rfl }
      exact (LinearMap.toContinuousLinearMap f).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_expMat T x)
    exact h2.unique h3
  have h4 := h x s hs hsr hx
  rw [hder, expMat_zero] at h4
  rw [UM.matCoord_sub, UM.matCoord_sub]
  exact h4

end PCMMassGap
