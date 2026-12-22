-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitSlotsLead30B
import Mathlib

/-!
# Section 3, the canonical orbit: the vertex coefficients as functions of the lists

`v1.tex` lines 1190-1216. A change of the lists of order `j + 1` or more changes the vertex coefficient of this order by the leading parts of
the lists, and does not change the lower ones.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Orders at small couplings -/

/-- Order `k` as the coupling tends to zero. -/
def slt_O (k : ℕ) (f : ℝ → ℝ) : Prop := ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t ≤ t₀ → |f t| ≤ C * t ^ k

namespace slt_O

variable {k k' : ℕ} {f g : ℝ → ℝ}

lemma congr (h : slt_O k f) (hfg : ∀ t, 0 < t → g t = f t) : slt_O k g := by
  obtain ⟨C, t₀, ht₀, h1⟩ := h
  exact ⟨C, t₀, ht₀, fun t ht htt => by rw [hfg t ht]; exact h1 t ht htt⟩

lemma mono (h : slt_O k f) (hk : k' ≤ k) : slt_O k' f := by
  obtain ⟨C, t₀, ht₀, h1⟩ := h
  refine ⟨|C|, min t₀ 1, lt_min ht₀ one_pos, fun t ht htt => ?_⟩
  refine (h1 t ht (htt.trans (min_le_left _ _))).trans ?_
  exact mul_le_mul (le_abs_self C) (pow_le_pow_of_le_one ht.le (htt.trans (min_le_right _ _)) hk) (pow_nonneg ht.le _) (abs_nonneg C)

lemma add (hf : slt_O k f) (hg : slt_O k g) : slt_O k fun t => f t + g t := by
  obtain ⟨C, t₀, ht₀, h1⟩ := hf
  obtain ⟨C', t₀', ht₀', h1'⟩ := hg
  refine ⟨C + C', min t₀ t₀', lt_min ht₀ ht₀', fun t ht htt => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h1 t ht (htt.trans (min_le_left _ _))) (h1' t ht (htt.trans (min_le_right _ _))))

lemma neg (hf : slt_O k f) : slt_O k fun t => -f t := by
  obtain ⟨C, t₀, ht₀, h1⟩ := hf
  exact ⟨C, t₀, ht₀, fun t ht htt => by rw [abs_neg]; exact h1 t ht htt⟩

lemma sub (hf : slt_O k f) (hg : slt_O k g) : slt_O k fun t => f t - g t := (hf.add hg.neg).congr fun t _ => sub_eq_add_neg _ _

lemma zero (k : ℕ) : slt_O k fun _ => 0 := ⟨0, 1, one_pos, fun t _ _ => by simp⟩

end slt_O

/-- A function of the field of order `n + 1` beyond its homogeneous part of degree `n`, at the field `g ζ` with a power of `g` in front. -/
lemma slt_term {Λ : Type} {E Ld : (Λ → ℝ) → ℝ} {n : ℕ} (h : UO (fun _ => True) w1 (n + 1) fun (_ : Unit) ζ => E ζ - Ld ζ)
    (hL : ∀ t ζ, Ld (fun x => t * ζ x) = t ^ n * Ld ζ) {ζ : Λ → ℝ} (hζ : ∃ R : ℝ, ∀ x, |ζ x| ≤ R) :
    slt_O (n + 1) fun g => E (fun x => g * ζ x) - g ^ n * Ld ζ := by
  obtain ⟨C, r, hC, hr, hr1, h1⟩ := h
  obtain ⟨R, hR⟩ := hζ
  have hS : 0 < |R| + 1 := by positivity
  refine ⟨C * (|R| + 1) ^ (n + 1), r / (|R| + 1), div_pos hr hS, fun g hg hgr => ?_⟩
  have h2 : g * (|R| + 1) ≤ r := (le_div_iff₀ hS).mp hgr
  have h3 : ∀ x, |g * ζ x| ≤ g * (|R| + 1) := fun x => by
    rw [abs_mul, abs_of_pos hg]
    exact mul_le_mul_of_nonneg_left ((hR x).trans ((le_abs_self R).trans (by linarith))) hg.le
  have h4 := h1 () (fun x => g * ζ x) (g * (|R| + 1)) trivial (by positivity) (h2.trans hr1) (fun x => (h3 x).trans h2)
    fun x => by unfold w1; rw [mul_one]; exact h3 x
  change |E (fun x => g * ζ x) - Ld fun x => g * ζ x| ≤ _ at h4
  rw [hL] at h4
  refine h4.trans (le_of_eq ?_)
  rw [mul_pow]; ring

/-- The same with a factor `g ^ m` or `g⁻²` in front. -/
lemma slt_term_mul {f : ℝ → ℝ} {n : ℕ} {c : ℝ} (h : slt_O (n + 1) fun g => f g - g ^ n * c) (m : ℕ) :
    slt_O (n + m + 1) fun g => g ^ m * f g - g ^ (n + m) * c := by
  obtain ⟨C, t₀, ht₀, h1⟩ := h
  refine ⟨C, t₀, ht₀, fun t ht htt => ?_⟩
  have e : t ^ m * f t - t ^ (n + m) * c = t ^ m * (f t - t ^ n * c) := by rw [pow_add]; ring
  change |t ^ m * f t - t ^ (n + m) * c| ≤ _
  rw [e, abs_mul, abs_of_pos (pow_pos ht m)]
  calc _ ≤ t ^ m * (C * t ^ (n + 1)) := mul_le_mul_of_nonneg_left (h1 t ht htt) (pow_pos ht m).le
    _ = _ := by rw [show n + m + 1 = m + (n + 1) by omega, pow_add]; ring

lemma slt_term_div {f : ℝ → ℝ} {n : ℕ} {c : ℝ} (h : slt_O (n + 2 + 1) fun g => f g - g ^ (n + 2) * c) :
    slt_O (n + 1) fun g => (g ^ 2)⁻¹ * f g - g ^ n * c := by
  obtain ⟨C, t₀, ht₀, h1⟩ := h
  refine ⟨C, t₀, ht₀, fun t ht htt => ?_⟩
  have ht2 : 0 < t ^ 2 := pow_pos ht 2
  have e : (t ^ 2)⁻¹ * f t - t ^ n * c = (t ^ 2)⁻¹ * (f t - t ^ (n + 2) * c) := by
    rw [mul_sub, pow_add]; field_simp
  change |(t ^ 2)⁻¹ * f t - t ^ n * c| ≤ _
  rw [e, abs_mul, abs_of_pos (inv_pos.mpr ht2)]
  calc _ ≤ (t ^ 2)⁻¹ * (C * t ^ (n + 2 + 1)) := mul_le_mul_of_nonneg_left (h1 t ht htt) (inv_pos.mpr ht2).le
    _ = _ := by rw [show n + 2 + 1 = 2 + (n + 1) by omega, pow_add t 2]; field_simp

/-- One slot of order `k` in the vertex coefficient of order `j + 1`. -/
lemma slt_slot {D : ℝ → ℝ} {k j : ℕ} {δ : ℝ} (h : slt_O (k + 1) fun g => D g - g ^ k * δ) (h0 : k < j + 1 → ∀ g, D g = 0) :
    slt_O (j + 2) fun g => D g - if k = j + 1 then g ^ (j + 1) * δ else 0 := by
  rcases lt_trichotomy k (j + 1) with hk | hk | hk
  · refine (slt_O.zero (j + 2)).congr fun g _ => ?_
    rw [h0 hk, ite_eq_right hk.ne, sub_zero]
  · subst hk
    refine h.congr fun g _ => ?_
    rw [ite_eq_left rfl]
  · have h1 : slt_O k fun g => g ^ k * δ := ⟨|δ|, 1, one_pos, fun t ht _ => by
      rw [abs_mul, abs_of_pos (pow_pos ht k), mul_comm]⟩
    refine (((h.mono (Nat.le_succ k)).add h1).mono (show j + 2 ≤ k by omega)).congr fun g _ => ?_
    rw [ite_eq_right hk.ne']; ring

/-! ### 2. Values of the vertex coefficients -/

section Vertex

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ}

/-- Leading part of the lists of order `j + 1` and degree `n`. -/
noncomputable def slt_lam (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (l : CanonLists M σ) (j : Fin 4) (n : ℕ)
    (ζ : Leg M.dim → ℝ) : ℝ :=
  if (j : ℕ) = 1 ∧ n = 4 then slt_lc fam h l.P4 ζ else
  if (j : ℕ) = 1 ∧ n = 2 then slt_lq fam h l.I2 ζ else
  if (j : ℕ) = 2 ∧ n = 5 then slt_lc fam h l.P5 ζ else
  if (j : ℕ) = 2 ∧ n = 3 then slt_lc fam h l.I3 ζ else
  if (j : ℕ) = 3 ∧ n = 6 then slt_lc fam h l.P6 ζ else
  if (j : ℕ) = 3 ∧ n = 4 then slt_lc fam h l.I4 ζ else
  if (j : ℕ) = 3 ∧ n = 2 then slt_lq fam h l.J2 ζ else 0

omit [NeZero L] in
lemma slt_lam_smul (h : ℕ) (l : CanonLists M σ) (j : Fin 4) (n : ℕ) (t : ℝ) (ζ : Leg M.dim → ℝ) :
    slt_lam fam h l j n (fun x => t * ζ x) = t ^ n * slt_lam fam h l j n ζ := by
  unfold slt_lam
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · rw [slt_lc_smul, h1.2]
  · rw [slt_lq_smul, h2.2]
  · rw [slt_lc_smul, h3.2]
  · rw [slt_lc_smul, h4.2]
  · rw [slt_lc_smul, h5.2]
  · rw [slt_lc_smul, h6.2]
  · rw [slt_lq_smul, h7.2]
  · rw [mul_zero]

/-- The lists of order below `j + 1` agree. -/
def slt_low (j : Fin 4) (l l₀ : CanonLists M σ) : Prop :=
  (2 ≤ (j : ℕ) → l.P4 = l₀.P4 ∧ l.I2 = l₀.I2) ∧ (3 ≤ (j : ℕ) → l.P5 = l₀.P5 ∧ l.I3 = l₀.I3)

/-- A color list at the fine spins, summed over one block. -/
noncomputable def slt_ec (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (spec : GroupObsSpec M L) (h : ℕ) {n : ℕ} (c : ColorList M n σ) (ζ : Leg M.dim → ℝ) : ℝ :=
  ∑ p : Fin L × Fin L, evalColor T c (fun _ => True) (pCfg M T fam spec h ζ (bSite L 0 p))

/-- A list of packets at the fine spins, summed over one block. -/
noncomputable def slt_eq (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (spec : GroupObsSpec M L) (h : ℕ) (c : FullQuadCoeffSpace σ) (ζ : Leg M.dim → ℝ) : ℝ :=
  ∑ p : Fin L × Fin L, evalQuad T c (fun _ => True) (pCfg M T fam spec h ζ (bSite L 0 p))

/-- The contributions of the seven lists to the anchored vertex. -/
lemma slt_aFun_sub (h : ℕ) (l l₀ : CanonLists M σ) (g : ℝ) (ζ : Leg M.dim → ℝ) :
    aFun M T fam spec h l g ζ - aFun M T fam spec h l₀ g ζ =
      ((g ^ 2)⁻¹ * slt_ec T fam spec h l.P4 (fun x => g * ζ x) - (g ^ 2)⁻¹ * slt_ec T fam spec h l₀.P4 fun x => g * ζ x) +
      (g ^ 0 * slt_eq T fam spec h l.I2 (fun x => g * ζ x) - g ^ 0 * slt_eq T fam spec h l₀.I2 fun x => g * ζ x) +
      ((g ^ 2)⁻¹ * slt_ec T fam spec h l.P5 (fun x => g * ζ x) - (g ^ 2)⁻¹ * slt_ec T fam spec h l₀.P5 fun x => g * ζ x) +
      (slt_ec T fam spec h l.I3 (fun x => g * ζ x) - slt_ec T fam spec h l₀.I3 fun x => g * ζ x) +
      ((g ^ 2)⁻¹ * slt_ec T fam spec h l.P6 (fun x => g * ζ x) - (g ^ 2)⁻¹ * slt_ec T fam spec h l₀.P6 fun x => g * ζ x) +
      (slt_ec T fam spec h l.I4 (fun x => g * ζ x) - slt_ec T fam spec h l₀.I4 fun x => g * ζ x) +
      (g ^ 2 * slt_eq T fam spec h l.J2 (fun x => g * ζ x) - g ^ 2 * slt_eq T fam spec h l₀.J2 fun x => g * ζ x) := by
  unfold aFun pE pI pJ slt_ec slt_eq
  simp only [Finset.sum_add_distrib]
  ring

section Slot

variable (H : StepCtx M T L fam spec τ) (hσ : 0 ≤ σ) (h : ℕ) {ζ : Leg M.dim → ℝ} (hζ : ∃ R : ℝ, ∀ x, |ζ x| ≤ R) (j : ℕ)

include H hσ hζ

/-- A color list with the factor `g⁻²`. -/
lemma slt_slotE {n : ℕ} (c c₀ : ColorList M (n + 2) σ) (h0 : n < j + 1 → c = c₀) : slt_O (j + 2) fun g =>
    ((g ^ 2)⁻¹ * slt_ec T fam spec h c (fun x => g * ζ x) - (g ^ 2)⁻¹ * slt_ec T fam spec h c₀ fun x => g * ζ x) -
      if n = j + 1 then g ^ (j + 1) * (slt_lc fam h c ζ - slt_lc fam h c₀ ζ) else 0 := by
  have h1 : ∀ c : ColorList M (n + 2) σ, slt_O (n + 1) fun g =>
      (g ^ 2)⁻¹ * slt_ec T fam spec h c (fun x => g * ζ x) - g ^ n * slt_lc fam h c ζ := fun c =>
    slt_term_div (slt_term (slt_lc_order (T := T) (spec := spec) h H hσ c) (fun t ζ => slt_lc_smul h c t ζ) hζ)
  refine slt_slot (D := fun g => (g ^ 2)⁻¹ * slt_ec T fam spec h c (fun x => g * ζ x) -
    (g ^ 2)⁻¹ * slt_ec T fam spec h c₀ fun x => g * ζ x) (((h1 c).sub (h1 c₀)).congr fun g _ => ?_) fun hk g => ?_
  · ring
  · change _ - _ = _
    rw [h0 hk, sub_self]

/-- A color list without factor. -/
lemma slt_slotI {n : ℕ} (c c₀ : ColorList M n σ) (h0 : n < j + 1 → c = c₀) : slt_O (j + 2) fun g =>
    (slt_ec T fam spec h c (fun x => g * ζ x) - slt_ec T fam spec h c₀ fun x => g * ζ x) -
      if n = j + 1 then g ^ (j + 1) * (slt_lc fam h c ζ - slt_lc fam h c₀ ζ) else 0 := by
  have h1 : ∀ c : ColorList M n σ, slt_O (n + 1) fun g =>
      slt_ec T fam spec h c (fun x => g * ζ x) - g ^ n * slt_lc fam h c ζ := fun c =>
    slt_term (slt_lc_order (T := T) (spec := spec) h H hσ c) (fun t ζ => slt_lc_smul h c t ζ) hζ
  refine slt_slot (D := fun g => slt_ec T fam spec h c (fun x => g * ζ x) -
    slt_ec T fam spec h c₀ fun x => g * ζ x) (((h1 c).sub (h1 c₀)).congr fun g _ => ?_) fun hk g => ?_
  · ring
  · change _ - _ = _
    rw [h0 hk, sub_self]

/-- A list of packets with the factor `g ^ m`. -/
lemma slt_slotQ (m : ℕ) (c c₀ : FullQuadCoeffSpace σ) (h0 : 2 + m < j + 1 → c = c₀) : slt_O (j + 2) fun g =>
    (g ^ m * slt_eq T fam spec h c (fun x => g * ζ x) - g ^ m * slt_eq T fam spec h c₀ fun x => g * ζ x) -
      if 2 + m = j + 1 then g ^ (j + 1) * (slt_lq fam h c ζ - slt_lq fam h c₀ ζ) else 0 := by
  have h1 : ∀ c : FullQuadCoeffSpace σ, slt_O (2 + m + 1) fun g =>
      g ^ m * slt_eq T fam spec h c (fun x => g * ζ x) - g ^ (2 + m) * slt_lq fam h c ζ := fun c =>
    slt_term_mul (slt_term (slt_lq_order (T := T) (spec := spec) h H hσ c) (fun t ζ => slt_lq_smul h c t ζ) hζ) m
  refine slt_slot (D := fun g => g ^ m * slt_eq T fam spec h c (fun x => g * ζ x) -
    g ^ m * slt_eq T fam spec h c₀ fun x => g * ζ x) (((h1 c).sub (h1 c₀)).congr fun g _ => ?_) fun hk g => ?_
  · ring
  · change _ - _ = _
    rw [h0 hk, sub_self]

end Slot

/-- **The vertex coefficient of order `j + 1`** changes by the leading parts of the lists of this order. Lower ones do not change. -/
theorem slt_vertex (H : StepCtx M T L fam spec τ) (hσ : 0 ≤ σ) (h : ℕ) {j : Fin 4} {l l₀ : CanonLists M σ}
    (hlow : slt_low j l l₀) {v v₀ : Fin 4 → ℝ} {ζ : Leg M.dim → ℝ} (hζ : ∃ R : ℝ, ∀ x, |ζ x| ≤ R)
    (hv : slt_O 5 fun g => aFun M T fam spec h l g ζ - ∑ i : Fin 4, g ^ ((i : ℕ) + 1) * v i)
    (hv₀ : slt_O 5 fun g => aFun M T fam spec h l₀ g ζ - ∑ i : Fin 4, g ^ ((i : ℕ) + 1) * v₀ i) :
    (∀ i < j, v i = v₀ i) ∧
      v j - v₀ j = ∑ n ∈ Finset.range 7, (slt_lam fam h l j n ζ - slt_lam fam h l₀ j n ζ) := by
  set Δ : ℝ := ∑ n ∈ Finset.range 7, (slt_lam fam h l j n ζ - slt_lam fam h l₀ j n ζ) with hΔ
  -- the difference of the two vertices
  have key : slt_O ((j : ℕ) + 2) fun g => (aFun M T fam spec h l g ζ - aFun M T fam spec h l₀ g ζ) - g ^ ((j : ℕ) + 1) * Δ := by
    have hj4 : ¬ 4 < (j : ℕ) + 1 := by have := j.2; omega
    have p4 := slt_slotE H hσ h hζ j (n := 2) l.P4 l₀.P4 fun hk => (hlow.1 (by omega)).1
    have i2 := slt_slotQ H hσ h hζ j 0 l.I2 l₀.I2 fun hk => (hlow.1 (by omega)).2
    have p5 := slt_slotE H hσ h hζ j (n := 3) l.P5 l₀.P5 fun hk => (hlow.2 (by omega)).1
    have i3 := slt_slotI H hσ h hζ j l.I3 l₀.I3 fun hk => (hlow.2 (by omega)).2
    have p6 := slt_slotE H hσ h hζ j (n := 4) l.P6 l₀.P6 fun hk => absurd hk hj4
    have i4 := slt_slotI H hσ h hζ j l.I4 l₀.I4 fun hk => absurd hk hj4
    have j2 := slt_slotQ H hσ h hζ j 2 l.J2 l₀.J2 fun hk => absurd hk hj4
    refine ((((((p4.add i2).add p5).add i3).add p6).add i4).add j2).congr fun g _ => ?_
    have hD : g ^ ((j : ℕ) + 1) * Δ = (if 2 = (j : ℕ) + 1 then g ^ ((j : ℕ) + 1) * (slt_lc fam h l.P4 ζ - slt_lc fam h l₀.P4 ζ) else 0) +
        (if 2 + 0 = (j : ℕ) + 1 then g ^ ((j : ℕ) + 1) * (slt_lq fam h l.I2 ζ - slt_lq fam h l₀.I2 ζ) else 0) +
        (if 3 = (j : ℕ) + 1 then g ^ ((j : ℕ) + 1) * (slt_lc fam h l.P5 ζ - slt_lc fam h l₀.P5 ζ) else 0) +
        (if 3 = (j : ℕ) + 1 then g ^ ((j : ℕ) + 1) * (slt_lc fam h l.I3 ζ - slt_lc fam h l₀.I3 ζ) else 0) +
        (if 4 = (j : ℕ) + 1 then g ^ ((j : ℕ) + 1) * (slt_lc fam h l.P6 ζ - slt_lc fam h l₀.P6 ζ) else 0) +
        (if 4 = (j : ℕ) + 1 then g ^ ((j : ℕ) + 1) * (slt_lc fam h l.I4 ζ - slt_lc fam h l₀.I4 ζ) else 0) +
        (if 2 + 2 = (j : ℕ) + 1 then g ^ ((j : ℕ) + 1) * (slt_lq fam h l.J2 ζ - slt_lq fam h l₀.J2 ζ) else 0) := by
      rw [hΔ]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      unfold slt_lam
      fin_cases j <;> norm_num <;> ring
    rw [slt_aFun_sub, hD]
    ring
  have h2 : slt_O ((j : ℕ) + 2) fun g => ∑ i : Fin 4, g ^ ((i : ℕ) + 1) * (v i - v₀ i) - g ^ ((j : ℕ) + 1) * Δ := by
    have hj : (j : ℕ) + 2 ≤ 5 := by have := j.2; omega
    refine (key.sub ((hv.sub hv₀).mono hj)).congr fun g _ => ?_
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  obtain ⟨C, t₀, ht₀, h3⟩ := h2
  set c : ℕ → ℝ := fun i => if hi : 1 ≤ i ∧ i ≤ 4 then
    (v ⟨i - 1, by omega⟩ - v₀ ⟨i - 1, by omega⟩) - (if i = (j : ℕ) + 1 then Δ else 0) else 0 with hc
  have h4 := coeffs_zero_of_order (J := 4) (k := (j : ℕ) + 2) c ht₀ (C := C) fun t ht htt => by
    refine (le_of_eq (congrArg abs ?_)).trans (h3 t ht htt)
    rw [Finset.sum_range_succ', Finset.sum_range]
    have h0 : c 0 = 0 := by simp [hc]
    have h5 : ∀ i : Fin 4, c ((i : ℕ) + 1) = (v i - v₀ i) - if i = j then Δ else 0 := fun i => by
      simp only [hc]
      rw [dite_eq_left (show 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ 4 from ⟨by omega, by omega⟩)]
      congr 1
      by_cases hij : i = j
      · rw [ite_eq_left hij, ite_eq_left (by rw [hij])]
      · rw [ite_eq_right hij, ite_eq_right fun he => hij (Fin.ext (by omega))]
    rw [h0, mul_zero, add_zero]
    simp only [h5]
    have h6 : ∀ i : Fin 4, t ^ ((i : ℕ) + 1) * ((v i - v₀ i) - if i = j then Δ else 0) =
        t ^ ((i : ℕ) + 1) * (v i - v₀ i) - if i = j then t ^ ((j : ℕ) + 1) * Δ else 0 := fun i => by
      split_ifs with hij
      · rw [hij]; ring
      · ring
    simp only [h6]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j)]
  have h7 : ∀ i : Fin 4, (i : ℕ) ≤ j → (v i - v₀ i) - (if (i : ℕ) + 1 = (j : ℕ) + 1 then Δ else 0) = 0 := fun i hi => by
    have h8 := h4 ((i : ℕ) + 1) (by omega) (by have := i.2; omega)
    simp only [hc] at h8
    rwa [dite_eq_left (show 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ 4 from ⟨by omega, by have := i.2; omega⟩)] at h8
  refine ⟨fun i hi => ?_, ?_⟩
  · have hi' : (i : ℕ) < j := hi
    have h8 := h7 i hi'.le
    rw [ite_eq_right (by omega), sub_zero] at h8
    exact sub_eq_zero.mp h8
  · have h8 := h7 j le_rfl
    rw [ite_eq_left rfl] at h8
    exact sub_eq_zero.mp h8

end Vertex

end PCMMassGap
