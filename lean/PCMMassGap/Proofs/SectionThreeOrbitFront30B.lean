-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitProj30B
import Mathlib

/-!
# Section 3, the canonical orbit: expansions that are uniform in an index set

`UT Φ J F` says that all functions `F x`, `x : X`, have Taylor expansions through order `J` with one constant and
one radius. The frame `Φ` gives the pair parameter and the weight for each index. The index contains the
depth, the lists and the site, so every estimate built with these rules is uniform in all of them.
`UM` is the same for functions with values in pairs of complex matrices.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-- The pair parameter and the weight at each index. -/
structure Frame (X Λ : Type) where
  A : X → ℝ
  w : X → Λ → ℝ
  hA : ∀ x, 0 ≤ A x
  hw : ∀ x l, 1 ≤ w x l

/-- Uniform Taylor expansion. -/
def UT {X Λ : Type} (Φ : Frame X Λ) (J : ℕ) (F : X → (Λ → ℝ) → RPair) : Prop :=
  ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ r ≤ 1 ∧ ∀ x, Tay (Φ.A x) (Φ.w x) J r B (F x)

namespace UT

variable {X Y Λ : Type} {Φ : Frame X Λ} {Ψ : Frame Y Λ} {J : ℕ} {F G : X → (Λ → ℝ) → RPair}

lemma congr (h : UT Φ J F) (hFG : ∀ x ζ, F x ζ = G x ζ) : UT Φ J G := by
  have : F = G := funext fun x => funext fun ζ => hFG x ζ
  rwa [← this]

/-- Restriction to a part of the index set. -/
lemma comap (h : UT Φ J F) (θ : Y → X) (hA : ∀ y, Ψ.A y = Φ.A (θ y))
    (hw : ∀ y, Ψ.w y = Φ.w (θ y)) : UT Ψ J fun y => F (θ y) := by
  obtain ⟨B, r, hB, hr, hr1, h1⟩ := h
  exact ⟨B, r, hB, hr, hr1, fun y => by rw [hA, hw]; exact h1 (θ y)⟩

lemma const {c : X → RPair} {K : ℝ} (hc : ∀ x, pairNorm (Φ.A x) (c x) ≤ K) :
    UT Φ J fun x _ => c x :=
  ⟨|K|, 1, abs_nonneg K, one_pos, le_rfl, fun x =>
    Tay.const (Φ.hA x) ((hc x).trans (le_abs_self K))⟩

lemma const_diag (c : ℝ) : UT Φ J fun _ _ => (c, c) :=
  const (K := |c|) fun x => (pairNorm_diag c).le

lemma leg {l : X → Λ} {K : ℝ} (hJ : 1 ≤ J) (hl : ∀ x, Φ.w x (l x) ≤ K) :
    UT Φ J fun x ζ => (ζ (l x), ζ (l x)) :=
  ⟨|K|, 1, abs_nonneg K, one_pos, le_rfl, fun x =>
    ⟨_, TayAt.leg (fun y => zero_le_one.trans (Φ.hw x y)) hJ ((hl x).trans (le_abs_self K))⟩⟩

lemma mul (hF : UT Φ J F) (hG : UT Φ J G) : UT Φ J fun x ζ => F x ζ * G x ζ := by
  obtain ⟨B, r, hB, hr, hr1, h1⟩ := hF
  obtain ⟨B', r', hB', hr', _, h2⟩ := hG
  refine ⟨TayAt.mulConst J * (B * B'), min r r', by unfold TayAt.mulConst; positivity,
    lt_min hr hr', (min_le_left _ _).trans hr1, fun x => ?_⟩
  exact ((h1 x).mono le_rfl (min_le_left _ _)).mul (Φ.hA x) (Φ.hw x)
    ((h2 x).mono le_rfl (min_le_right _ _))

lemma add (hF : UT Φ J F) (hG : UT Φ J G) : UT Φ J fun x ζ => F x ζ + G x ζ := by
  obtain ⟨B, r, hB, hr, hr1, h1⟩ := hF
  obtain ⟨B', r', hB', hr', _, h2⟩ := hG
  refine ⟨B + B', min r r', add_nonneg hB hB', lt_min hr hr', (min_le_left _ _).trans hr1,
    fun x => ?_⟩
  exact ((h1 x).mono le_rfl (min_le_left _ _)).add (Φ.hA x) (Φ.hw x) ((min_le_left _ _).trans hr1)
    ((h2 x).mono le_rfl (min_le_right _ _))

/-- Product with a bounded coefficient. -/
lemma cmul {c : X → RPair} {K : ℝ} (hc : ∀ x, pairNorm (Φ.A x) (c x) ≤ K) (hF : UT Φ J F) :
    UT Φ J fun x ζ => c x * F x ζ := (const hc).mul hF

lemma rmul (c : ℝ) (hF : UT Φ J F) : UT Φ J fun x ζ => (c, c) * F x ζ := (const_diag c).mul hF

lemma neg (hF : UT Φ J F) : UT Φ J fun x ζ => -F x ζ :=
  (hF.rmul (-1)).congr fun x ζ => by ext <;> simp

lemma sub (hF : UT Φ J F) (hG : UT Φ J G) : UT Φ J fun x ζ => F x ζ - G x ζ :=
  (hF.add hG.neg).congr fun x ζ => (sub_eq_add_neg _ _).symm

lemma fsum {κ : Type} [Fintype κ] {F : κ → X → (Λ → ℝ) → RPair} (h : ∀ k, UT Φ J (F k)) :
    UT Φ J fun x ζ => ∑ k, F k x ζ := by
  classical
  have key : ∀ S : Finset κ, UT Φ J fun x ζ => ∑ k ∈ S, F k x ζ := fun S => by
    induction S using Finset.induction_on with
    | empty => exact (const_diag 0).congr fun x ζ => by rw [Finset.sum_empty]; rfl
    | insert k S hk ih => exact ((h k).add ih).congr fun x ζ => by rw [Finset.sum_insert hk]
  exact key Finset.univ

lemma fprod {κ : Type} [Fintype κ] {F : κ → X → (Λ → ℝ) → RPair} (h : ∀ k, UT Φ J (F k)) :
    UT Φ J fun x ζ => ∏ k, F k x ζ := by
  classical
  have key : ∀ S : Finset κ, UT Φ J fun x ζ => ∏ k ∈ S, F k x ζ := fun S => by
    induction S using Finset.induction_on with
    | empty => exact (const_diag 1).congr fun x ζ => by rw [Finset.prod_empty]; rfl
    | insert k S hk ih => exact ((h k).mul ih).congr fun x ζ => by rw [Finset.prod_insert hk]
  exact key Finset.univ

/-- Sum against a kernel, with a change of the anchor in every term. The number `c x k` bounds the change
of the weight. -/
lemma ksum {κ : Type} {F : Y → (Λ → ℝ) → RPair} (hF : UT Ψ J F) (t : X → κ → Y) (a : X → κ → RPair)
    (c : X → κ → ℝ) (hA : ∀ x k, Ψ.A (t x k) = Φ.A x) (hc1 : ∀ x k, 1 ≤ c x k)
    (hc : ∀ x k l, Φ.w x l ≤ c x k * Ψ.w (t x k) l) {K : ℝ}
    (hK : ∀ x (S : Finset κ), ∑ k ∈ S, pairNorm (Φ.A x) (a x k) * c x k ^ (J + 1) ≤ K) :
    UT Φ J fun x ζ => ∑' k, a x k * F (t x k) ζ := by
  obtain ⟨B, r, hB, hr, hr1, h1⟩ := hF
  refine ⟨(2 * J + 3) * B * |K|, r, by positivity, hr, hr1, fun x => ?_⟩
  refine Tay.ksum (Φ.hA x) (Φ.hw x) hr1 (b := fun k => (2 * J + 3) * c x k ^ (J + 1) * B)
    (fun k => ?_) fun S => ?_
  · have h2 := h1 (t x k)
    rw [hA x k] at h2
    exact h2.reweight (Φ.hA x) (Ψ.hw _) (Φ.hw x) hr1 (hc1 x k) (hc x k)
  · calc ∑ k ∈ S, pairNorm (Φ.A x) (a x k) * ((2 * J + 3) * c x k ^ (J + 1) * B)
        = (2 * J + 3) * B * ∑ k ∈ S, pairNorm (Φ.A x) (a x k) * c x k ^ (J + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (2 * J + 3) * B * |K| :=
          mul_le_mul_of_nonneg_left ((hK x S).trans (le_abs_self K)) (by positivity)

/-- Composition with a function of finitely many variables that has a Taylor polynomial. -/
lemma comp {σ : Type} [Fintype σ] {G : (σ → ℝ) → ℝ} (hG : HasPoly J G)
    {F : σ → X → (Λ → ℝ) → RPair} (hF : ∀ i, UT Φ J (F i)) (h0 : ∀ i x, F i x (fun _ => 0) = 0) :
    UT Φ J fun x ζ => (G fun i => (F i x ζ).1, G fun i => (F i x ζ).2) := by
  choose B r hB hr hr1 h1 using hF
  -- a common constant and a common radius
  set B₀ : ℝ := ∑ i, B i with hB₀
  have hB₀0 : 0 ≤ B₀ := Finset.sum_nonneg fun i _ => hB i
  obtain ⟨r₀, hr₀, hr₀1, hr₀le⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ i, r₀ ≤ r i := by
    have key : ∀ S : Finset σ, ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ i ∈ S, r₀ ≤ r i := fun S => by
      classical
      induction S using Finset.induction_on with
      | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
      | insert i S _ ih =>
        obtain ⟨r₁, h2, h3, h4⟩ := ih
        refine ⟨min r₁ (r i), lt_min h2 (hr i), (min_le_left _ _).trans h3, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h4 j hj)
    obtain ⟨r₀, h2, h3, h4⟩ := key Finset.univ
    exact ⟨r₀, h2, h3, fun i => h4 i (Finset.mem_univ i)⟩
  obtain ⟨B', r', hB', hr', hr'r, h2⟩ := Tay.comp hG hB₀0 hr₀ hr₀1
  refine ⟨B', r', hB', hr', hr'r.trans hr₀1, fun x => ?_⟩
  refine h2 (Φ.hA x) (Φ.hw x) (fun i => F i x) (fun i => ?_) fun i => h0 i x
  exact (h1 i x).mono (Finset.single_le_sum (f := B) (fun i _ => hB i) (Finset.mem_univ i))
    (hr₀le i)

end UT

/-! ### Matrices -/

/-- Uniform Taylor expansion of all matrix entries, for pairs of matrices. -/
def UM {X Λ : Type} (Φ : Frame X Λ) (J : ℕ) {N : ℕ}
    (F : X → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ k : MatIdx N, UT Φ J fun x ζ => (matCoord (F x ζ).1 k, matCoord (F x ζ).2 k)

namespace UM

variable {X Y Λ : Type} {Φ : Frame X Λ} {Ψ : Frame Y Λ} {J N : ℕ}
  {F G : X → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ}

lemma congr (h : UM Φ J F) (hFG : ∀ x ζ, F x ζ = G x ζ) : UM Φ J G := by
  have : F = G := funext fun x => funext fun ζ => hFG x ζ
  rwa [← this]

lemma comap (h : UM Φ J F) (θ : Y → X) (hA : ∀ y, Ψ.A y = Φ.A (θ y))
    (hw : ∀ y, Ψ.w y = Φ.w (θ y)) : UM Ψ J fun y => F (θ y) := fun k => (h k).comap θ hA hw

lemma const (C : Matrix (Fin N) (Fin N) ℂ) : UM Φ J fun _ _ => (C, C) := fun k =>
  UT.const_diag (matCoord C k)

lemma matCoord_add (A B : Matrix (Fin N) (Fin N) ℂ) (k : MatIdx N) :
    matCoord (A + B) k = matCoord A k + matCoord B k := by
  unfold matCoord; split_ifs <;> simp

lemma matCoord_sub (A B : Matrix (Fin N) (Fin N) ℂ) (k : MatIdx N) :
    matCoord (A - B) k = matCoord A k - matCoord B k := by
  unfold matCoord; split_ifs <;> simp

lemma matCoord_smul (c : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) (k : MatIdx N) :
    matCoord ((c : ℂ) • A) k = c * matCoord A k := by
  unfold matCoord; split_ifs <;> simp

lemma matCoord_conjTranspose (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) (b : Bool) :
    matCoord Aᴴ (i, j, b) = (if b then -1 else 1) * matCoord A (j, i, b) := by
  unfold matCoord; cases b <;> simp

lemma matCoord_mul_re (A B : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    matCoord (A * B) (i, j, false) = ∑ l, (matCoord A (i, l, false) * matCoord B (l, j, false) -
      matCoord A (i, l, true) * matCoord B (l, j, true)) := by
  unfold matCoord; simp [Matrix.mul_apply]

lemma matCoord_mul_im (A B : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    matCoord (A * B) (i, j, true) = ∑ l, (matCoord A (i, l, false) * matCoord B (l, j, true) +
      matCoord A (i, l, true) * matCoord B (l, j, false)) := by
  unfold matCoord; simp [Matrix.mul_apply]

lemma frobInner_eq_matCoord (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A B = ∑ k : MatIdx N, matCoord A k * matCoord B k := by
  rw [frobInner_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp [matCoord]; ring

lemma add (hF : UM Φ J F) (hG : UM Φ J G) :
    UM Φ J fun x ζ => ((F x ζ).1 + (G x ζ).1, (F x ζ).2 + (G x ζ).2) := fun k =>
  ((hF k).add (hG k)).congr fun x ζ => by ext <;> simp [matCoord_add]

lemma sub (hF : UM Φ J F) (hG : UM Φ J G) :
    UM Φ J fun x ζ => ((F x ζ).1 - (G x ζ).1, (F x ζ).2 - (G x ζ).2) := fun k =>
  ((hF k).sub (hG k)).congr fun x ζ => by ext <;> simp [matCoord_sub]

lemma smul (c : ℝ) (hF : UM Φ J F) :
    UM Φ J fun x ζ => ((c : ℂ) • (F x ζ).1, (c : ℂ) • (F x ζ).2) := fun k =>
  ((hF k).rmul c).congr fun x ζ => by
    ext <;> simp only [Prod.fst_mul, Prod.snd_mul, matCoord_smul]

lemma conjTranspose (hF : UM Φ J F) : UM Φ J fun x ζ => ((F x ζ).1ᴴ, (F x ζ).2ᴴ) := by
  rintro ⟨i, j, b⟩
  exact ((hF (j, i, b)).rmul (if b then -1 else 1)).congr fun x ζ => by
    ext <;> simp only [Prod.fst_mul, Prod.snd_mul, matCoord_conjTranspose]

lemma mul (hF : UM Φ J F) (hG : UM Φ J G) :
    UM Φ J fun x ζ => ((F x ζ).1 * (G x ζ).1, (F x ζ).2 * (G x ζ).2) := by
  rintro ⟨i, j, b⟩
  cases b
  · refine (UT.fsum fun l : Fin N => ((hF (i, l, false)).mul (hG (l, j, false))).sub
      ((hF (i, l, true)).mul (hG (l, j, true)))).congr fun x ζ => ?_
    ext <;> simp [matCoord_mul_re, Prod.fst_sum, Prod.snd_sum]
  · refine (UT.fsum fun l : Fin N => ((hF (i, l, false)).mul (hG (l, j, true))).add
      ((hF (i, l, true)).mul (hG (l, j, false)))).congr fun x ζ => ?_
    ext <;> simp [matCoord_mul_im, Prod.fst_sum, Prod.snd_sum]

lemma frobInner (hF : UM Φ J F) (hG : UM Φ J G) :
    UT Φ J fun x ζ => (PCMMassGap.frobInner (F x ζ).1 (G x ζ).1,
      PCMMassGap.frobInner (F x ζ).2 (G x ζ).2) := by
  refine (UT.fsum fun k : MatIdx N => (hF k).mul (hG k)).congr fun x ζ => ?_
  ext <;> simp [frobInner_eq_matCoord, Prod.fst_sum, Prod.snd_sum]

end UM

end PCMMassGap
