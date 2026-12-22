-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumCanon30B
public import PCMMassGap.Proofs.SectionThreeVacuumMatch30B
public import PCMMassGap.Proofs.SectionThreeVacuumAnchor30B
public import PCMMassGap.Proofs.SectionThreeVacuumKin30B
import Mathlib

/-!
# Section 3, the vacuum part: the canonical form in the coupling

* `fnP`, `fnI`, `fnJ`, `fnK`: the four parts of the canonical form at the spins `exp(u)`: the lists with the factor `b`,
  without a factor, with the factor `b⁻¹`, and the kinetic energy.
* `canonT`, `canon_identity`: the coefficients through order four, and the remainder as a sum of eight Taylor remainders.
* `list_expansion`: the canonical form has an expansion with polynomial coefficients on every torus.
* `list_vs_full`: kinetic energy and lists with cut kernels and paths are this expansion, with eight derivatives.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical Filter

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {σ : ℝ}

/-! ### 1. The four parts -/

/-- The lists with the factor `b`. -/
noncomputable def fnP (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (P : CanonLists M σ) (mask : ℝ → Prop)
    (u : LatticeSite → Fin M.dim → ℝ) : ℝ :=
  evalColor T P.P4 mask (expU M T u) + evalColor T P.P5 mask (expU M T u) + evalColor T P.P6 mask (expU M T u)

/-- The lists without a factor. -/
noncomputable def fnI (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (P : CanonLists M σ) (mask : ℝ → Prop)
    (u : LatticeSite → Fin M.dim → ℝ) : ℝ :=
  evalQuad T P.I2 mask (expU M T u) + evalColor T P.I3 mask (expU M T u) + evalColor T P.I4 mask (expU M T u)

/-- The list with the factor `b⁻¹`. -/
noncomputable def fnJ (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (P : CanonLists M σ) (mask : ℝ → Prop)
    (u : LatticeSite → Fin M.dim → ℝ) : ℝ := evalQuad T P.J2 mask (expU M T u)

/-- The kinetic energy. -/
noncomputable def fnK {L : ℕ} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (μ : LatticeSite × LatticeSite → Prop)
    (u : LatticeSite → Fin M.dim → ℝ) : ℝ := latSum T (kinC M fam h μ) kinB kinX u

lemma listsAt_expU (P : CanonLists M σ) (b : ℝ) (mask : ℝ → Prop) (u : LatticeSite → Fin M.dim → ℝ) :
    listsAt T P b mask (expU M T u) = b * fnP T P mask u + fnI T P mask u + b⁻¹ * fnJ T P mask u := by
  unfold listsAt fnP fnI fnJ; ring

/-- A function on a torus with a cap that vanishes at zero, also to first order if `two` holds. -/
structure PartCap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : ℝ) (two : Prop) (f : E → ℝ) : Prop where
  cap : JetCap K f
  zero : ∀ y, tayl 0 f y = 0
  one : two → ∀ y, tayl 1 f y = 0

section Part

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : E → ℝ} {K K' : ℝ} {two : Prop}

lemma PartCap.add (h : PartCap K two f) (h' : PartCap K' two f') : PartCap (K + K') two fun y => f y + f' y :=
  ⟨h.cap.add h'.cap, fun y => by rw [tayl_add h.cap.1 h'.cap.1, h.zero, h'.zero, add_zero],
    fun ht y => by rw [tayl_add h.cap.1 h'.cap.1, h.one ht, h'.one ht, add_zero]⟩

lemma PartCap.mono (h : PartCap K two f) (hK : K ≤ K') : PartCap K' two f := ⟨h.cap.mono hK, h.zero, h.one⟩

lemma PartCap.congr (h : PartCap K two f) (hf : f' = f) : PartCap K two f' := hf ▸ h

end Part

section Caps

variable {m : ℕ} [NeZero m]

lemma latSum_part {n : ℕ} (hn : 2 ≤ n) {I : Type*} {c : I → ℝ} {b : I → Fin n → TestIdx M}
    {x : I → Fin n → LatticeSite} {C B : ℝ} (hC : ∀ b : Fin n → TestIdx M, JetCap C (monoA T b)) (hC0 : 0 ≤ C)
    (hc : Summable fun i => |c i|) (hB : ∑' i, |c i| ≤ B) :
    PartCap (C * B) True fun Y : TorusSite m → Fin M.dim → ℝ => latSum T c b x (perU Y) :=
  ⟨latSum_cap hC hC0 hc hB, fun Y => (latSum_low hc Y).1 (by omega), fun _ Y => (latSum_low hc Y).2 hn⟩

/-- **Bounds of the lists at every period.** -/
theorem exists_list_caps (hT : IsLieFrame M T) (hσ : 0 < σ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (B : ℝ), 0 ≤ B →
    ∀ P : CanonLists M σ, P.CapLe B → ∀ (mask : ℝ → Prop) (r : ℝ), 0 ≤ r → (∀ u, mask u → r ≤ u) →
    ∀ (m : ℕ) [NeZero m],
      PartCap (C * B * Real.exp (-(σ / 2 * r))) True (fun Y : TorusSite m → Fin M.dim → ℝ => fnP T P mask (perU Y)) ∧
      PartCap (C * B * Real.exp (-(σ / 2 * r))) True (fun Y : TorusSite m → Fin M.dim → ℝ => fnI T P mask (perU Y)) ∧
      PartCap (C * B * Real.exp (-(σ / 2 * r))) True (fun Y : TorusSite m → Fin M.dim → ℝ => fnJ T P mask (perU Y)) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_mono_cap T
  obtain ⟨C₂, hC₂, h2⟩ := exists_quadC_sum M hσ
  have hC10 : 0 ≤ C₁ := by linarith
  refine ⟨3 * (C₁ * C₂), by nlinarith, fun B hB P hP mask r hr hm m _ => ?_⟩
  set e := Real.exp (-(σ / 2 * r)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hBe : 0 ≤ C₁ * (B * e) := by positivity
  have hcol : ∀ {n : ℕ} (c : ColorList M n σ), 2 ≤ n → n ≤ 6 → weightedL1Norm c ≤ B →
      PartCap (C₁ * C₂ * (B * e)) True
        fun Y : TorusSite m → Fin M.dim → ℝ => evalColor T c mask (expU M T (perU Y)) := fun c hn hn6 hc => by
    obtain ⟨h3, h4⟩ := colC_sum hσ c hr hm
    refine PartCap.congr (PartCap.mono (latSum_part hn (h1 _ hn6) hC10 h3
      (h4.trans (mul_le_mul_of_nonneg_right hc he0.le))) ?_) (funext fun Y => evalColor_expU hT c mask (perU Y))
    nlinarith
  have hquad : ∀ c : FullQuadCoeffSpace σ, weightedL1Norm c ≤ B →
      PartCap (C₁ * C₂ * (B * e)) True
        fun Y : TorusSite m → Fin M.dim → ℝ => evalQuad T c mask (expU M T (perU Y)) := fun c hc => by
    obtain ⟨h3, h4⟩ := h2 c mask r hm
    refine PartCap.congr (PartCap.mono (latSum_part le_rfl (h1 2 (by norm_num)) hC10 h3
      (h4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by linarith)) he0.le)))
      (le_of_eq (by ring))) (funext fun Y => evalQuad_expU hT hσ c mask (perU Y))
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hP
  have hD : 0 ≤ C₁ * C₂ * (B * e) := by positivity
  refine ⟨((hcol P.P4 (by norm_num) (by norm_num) p1).add (hcol P.P5 (by norm_num) (by norm_num) p3)).add
    (hcol P.P6 (by norm_num) (by norm_num) p5) |>.mono (by linarith), ?_, (hquad P.J2 p7).mono (by linarith)⟩
  exact ((hquad P.I2 p2).add (hcol P.I3 (by norm_num) (by norm_num) p4)).add
    (hcol P.I4 (by norm_num) (by norm_num) p6) |>.mono (by linarith)

/-- **Bounds of the kinetic energy at every period.** -/
theorem exists_kin_caps {L : ℕ} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (h : ℕ) (μ : LatticeSite × LatticeSite → Prop) (r : ℝ), (∀ p, μ p → r ≤ latNorm p.1 + latNorm p.2) →
    ∀ (m : ℕ) [NeZero m], PartCap (C * Real.exp (-(fam.m_op * r))) True
      fun Y : TorusSite m → Fin M.dim → ℝ => fnK T fam h μ (perU Y) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_mono_cap T
  obtain ⟨C₂, hC₂, h2⟩ := exists_kinC_sum fam M
  refine ⟨C₁ * C₂, by nlinarith, fun h μ r hμ m _ => ?_⟩
  obtain ⟨h3, h4⟩ := h2 h μ r hμ
  exact (latSum_part le_rfl (h1 2 (by norm_num)) (by linarith) h3 h4).mono (le_of_eq (by ring))

/-! ### 2. Splitting off long paths -/

lemma color_split (hT : IsLieFrame M T) (hσ : 0 < σ) {n : ℕ} (c : ColorList M n σ) {a : ℝ} (ha : 0 ≤ a)
    (Y : TorusSite m → Fin M.dim → ℝ) : evalColor T c (fun _ => True) (expU M T (perU Y)) =
      evalColor T c (fun u => u ≤ a) (expU M T (perU Y)) + evalColor T c (fun u => a < u) (expU M T (perU Y)) := by
  have hs : ∀ mask : ℝ → Prop, Summable fun p => |colC c mask p| := fun mask =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => by
      unfold colC; split_ifs
      · refine le_mul_of_one_le_right (abs_nonneg _) (Extract.one_le_pathWeight hσ ?_)
        linarith [Extract.one_le_pathParam p.2]
      · rw [abs_zero]
        have h1 := Extract.one_le_pathWeight hσ (by linarith [Extract.one_le_pathParam p.2] : 0 ≤ pathParam p.2)
        positivity) c.summable
  rw [evalColor_expU hT, evalColor_expU hT, evalColor_expU hT, ← latSum_add (hs _) (hs _)]
  congr 1
  funext p
  unfold colC
  rw [ite_eq_left trivial]
  rcases le_or_gt (pathParam p.2) a with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
  · rw [ite_eq_right (not_le.mpr h), ite_eq_left h, zero_add]

lemma quad_split (hT : IsLieFrame M T) (hσ : 0 < σ) (c : FullQuadCoeffSpace σ) {a : ℝ} (ha : 0 ≤ a)
    (Y : TorusSite m → Fin M.dim → ℝ) : evalQuad T c (fun _ => True) (expU M T (perU Y)) =
      evalQuad T c (fun u => u ≤ a) (expU M T (perU Y)) + evalQuad T c (fun u => a < u) (expU M T (perU Y)) := by
  obtain ⟨C, -, h⟩ := exists_quadC_sum M hσ
  have hpar : ∀ p : LatticeSite × LatticeSite, 0 ≤ Extract.pairPar p := fun p => by
    rw [Extract.pairPar_eq]; have := Extract.latNorm_nonneg p.1; have := Extract.latNorm_nonneg p.2; linarith
  have h0 := (h c (fun u => 0 ≤ u) 0 fun u hu => hu).1
  have hs : ∀ mask : ℝ → Prop, Summable fun i => |quadC M c mask i| := fun mask =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => by
      unfold quadC
      rw [abs_mul, abs_mul, ite_eq_left (hpar i.1)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _) h0
  rw [evalQuad_expU hT hσ, evalQuad_expU hT hσ, evalQuad_expU hT hσ, ← latSum_add (hs _) (hs _)]
  congr 1
  funext i
  unfold quadC
  rw [ite_eq_left trivial, ← add_mul]
  congr 1
  rcases le_or_gt (Extract.pairPar i.1) a with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
  · rw [ite_eq_right (not_le.mpr h), ite_eq_left h, zero_add]

lemma kin_split_far {L : ℕ} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (μ : LatticeSite × LatticeSite → Prop)
    (Y : TorusSite m → Fin M.dim → ℝ) :
    fnK T fam h (fun _ => True) (perU Y) = fnK T fam h μ (perU Y) + fnK T fam h (fun p => ¬μ p) (perU Y) := by
  obtain ⟨C, -, hsum⟩ := exists_kinC_sum fam M
  have hs : ∀ μ, Summable fun i => |kinC M fam h μ i| := fun μ => (hsum h μ 0 fun p _ =>
    add_nonneg (Extract.latNorm_nonneg _) (Extract.latNorm_nonneg _)).1
  unfold fnK
  rw [← latSum_add (hs _) (hs _)]
  congr 1
  funext i
  unfold kinC
  rw [ite_eq_left trivial]
  by_cases h : μ i.2
  · rw [ite_eq_left h, ite_eq_right (not_not.mpr h), add_zero]
  · rw [ite_eq_right h, ite_eq_left h, zero_add]

end Caps

/-! ### 3. The coefficients -/

/-- The coefficients of the canonical form from those of its parts. -/
def canonT (al ka : ℝ) (K P I J : ℕ → ℝ) : Fin 5 → ℝ :=
  ![al * K 0 + al * P 0 + I 0 + P 2, al * K 1 + P 3 + al * P 1 + I 1,
    al * K 2 + ka * K 0 + P 4 + al * P 2 + ka * P 0 + I 2 + J 0,
    al * K 3 + ka * K 1 + P 5 + al * P 3 + ka * P 1 + I 3 + J 1,
    al * K 4 + ka * K 2 + P 6 + al * P 4 + ka * P 2 + I 4 + J 2 - al * J 0]

/-- **The remainder is a sum of remainders of the parts.** -/
lemma canon_identity {al ka g γ : ℝ} (hg : g ≠ 0) (K P I J : ℕ → ℝ) (hP0 : P 0 = 0) (hP1 : P 1 = 0) (hJ0 : J 0 = 0)
    (vK vP vI vJ : ℝ) :
    (al + ka * g ^ 2) * vK + (((g ^ 2)⁻¹ + al + ka * g ^ 2) * vP + vI + γ * vJ) -
        ∑ k : Fin 5, canonT al ka K P I J k * g ^ (k : ℕ) =
      al * (vK - ∑ k ∈ Finset.range 5, g ^ k * K k) + ka * g ^ 2 * (vK - ∑ k ∈ Finset.range 3, g ^ k * K k) +
      (g ^ 2)⁻¹ * (vP - ∑ k ∈ Finset.range 7, g ^ k * P k) + al * (vP - ∑ k ∈ Finset.range 5, g ^ k * P k) +
      ka * g ^ 2 * (vP - ∑ k ∈ Finset.range 3, g ^ k * P k) + (vI - ∑ k ∈ Finset.range 5, g ^ k * I k) +
      γ * (vJ - ∑ k ∈ Finset.range 3, g ^ k * J k) + (γ - g ^ 2) * (g * J 1 + g ^ 2 * J 2) := by
  simp only [Fin.sum_univ_five, Finset.sum_range_succ, Finset.sum_range_zero, canonT, hP0, hP1, hJ0]
  simp only [Matrix.cons_val]
  norm_num
  field_simp
  ring

/-- The inverse of the coupling after the step. -/
lemma inv_beta {al ka g A : ℝ} (hA : |al| + |ka| ≤ A) (hg : 0 < g) (hg1 : g ≤ 1) (hgA : g ^ 2 * A ≤ 1 / 2) :
    |((g ^ 2)⁻¹ + al + ka * g ^ 2)⁻¹| ≤ 2 * g ^ 2 ∧
      |((g ^ 2)⁻¹ + al + ka * g ^ 2)⁻¹ - g ^ 2| ≤ 2 * A * g ^ 4 := by
  set δ : ℝ := al * g ^ 2 + ka * g ^ 4 with hδ
  have hg2 : 0 < g ^ 2 := by positivity
  have hg21 : g ^ 2 ≤ 1 := pow_le_one₀ hg.le hg1
  have h1 : |δ| ≤ g ^ 2 * A := by
    have h2 : |δ| ≤ |al| * g ^ 2 + |ka| * g ^ 4 := by
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_pos hg2, abs_of_pos (by positivity : 0 < g ^ 4)]
    have h3 : |ka| * g ^ 4 ≤ |ka| * g ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    nlinarith
  have h4 := abs_le.mp (h1.trans hgA)
  have h5 : (0 : ℝ) < 1 + δ := by linarith
  have h6 : ((g ^ 2)⁻¹ + al + ka * g ^ 2)⁻¹ = g ^ 2 / (1 + δ) := by
    rw [inv_eq_one_div, div_eq_div_iff (by
      have : (g ^ 2)⁻¹ + al + ka * g ^ 2 = (g ^ 2)⁻¹ * (1 + δ) := by rw [hδ]; field_simp; ring
      rw [this]; positivity) h5.ne', hδ]
    field_simp
    ring
  rw [h6]
  constructor
  · rw [abs_of_pos (by positivity), div_le_iff₀ h5]; nlinarith
  · have h7 : g ^ 2 / (1 + δ) - g ^ 2 = -(g ^ 2 * δ / (1 + δ)) := by field_simp; ring
    rw [h7, abs_neg, abs_div, abs_of_pos h5, div_le_iff₀ h5, abs_mul, abs_of_pos hg2]
    have h8 : 0 ≤ A := by linarith [abs_nonneg al, abs_nonneg ka]
    calc g ^ 2 * |δ| ≤ g ^ 2 * (g ^ 2 * A) := mul_le_mul_of_nonneg_left h1 hg2.le
      _ = A * g ^ 4 := by ring
      _ ≤ 2 * A * g ^ 4 * (1 + δ) := by nlinarith [mul_nonneg h8 (by positivity : 0 ≤ g ^ 4)]

lemma abs_eight_le (a b c d e f h i : ℝ) : |a + b + c + d + e + f + h + i| ≤
    |a| + |b| + |c| + |d| + |e| + |f| + |h| + |i| := by
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  exact abs_add_le _ _

/-- The remainder is of order five, if the remainders of the parts have their orders. -/
lemma canon_rem_le {al ka g A γ : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) (ha : |al| ≤ A) (hk : |ka| ≤ A)
    (i1 : |γ| ≤ 2 * g ^ 2) (i2 : |γ - g ^ 2| ≤ 2 * A * g ^ 4) (K P I J : ℕ → ℝ) (hP0 : P 0 = 0) (hP1 : P 1 = 0)
    (hJ0 : J 0 = 0) (vK vP vI vJ : ℝ) {C₁ C₂ C₃ C₄ C₅ C₆ C₇ : ℝ}
    (e1 : |vK - ∑ k ∈ Finset.range 5, g ^ k * K k| ≤ C₁ * g ^ 5)
    (e2 : |vK - ∑ k ∈ Finset.range 3, g ^ k * K k| ≤ C₂ * g ^ 3)
    (e3 : |vP - ∑ k ∈ Finset.range 7, g ^ k * P k| ≤ C₃ * g ^ 7)
    (e4 : |vP - ∑ k ∈ Finset.range 5, g ^ k * P k| ≤ C₄ * g ^ 5)
    (e5 : |vP - ∑ k ∈ Finset.range 3, g ^ k * P k| ≤ C₅ * g ^ 3)
    (e6 : |vI - ∑ k ∈ Finset.range 5, g ^ k * I k| ≤ C₆ * g ^ 5)
    (e7 : |vJ - ∑ k ∈ Finset.range 3, g ^ k * J k| ≤ C₇ * g ^ 3) :
    |(al + ka * g ^ 2) * vK + (((g ^ 2)⁻¹ + al + ka * g ^ 2) * vP + vI + γ * vJ) -
        ∑ k : Fin 5, canonT al ka K P I J k * g ^ (k : ℕ)| ≤
      (A * C₁ + A * C₂ + C₃ + A * C₄ + A * C₅ + C₆ + 2 * C₇ + 2 * A * (|J 1| + |J 2|)) * g ^ 5 := by
  rw [canon_identity hg0.ne' K P I J hP0 hP1 hJ0 vK vP vI vJ]
  have hA0 : 0 ≤ A := (abs_nonneg _).trans ha
  have hg2 : 0 < g ^ 2 := by positivity
  generalize vK - ∑ k ∈ Finset.range 5, g ^ k * K k = x₁ at e1 ⊢
  generalize vK - ∑ k ∈ Finset.range 3, g ^ k * K k = x₂ at e2 ⊢
  generalize vP - ∑ k ∈ Finset.range 7, g ^ k * P k = x₃ at e3 ⊢
  generalize vP - ∑ k ∈ Finset.range 5, g ^ k * P k = x₄ at e4 ⊢
  generalize vP - ∑ k ∈ Finset.range 3, g ^ k * P k = x₅ at e5 ⊢
  generalize vI - ∑ k ∈ Finset.range 5, g ^ k * I k = x₆ at e6 ⊢
  generalize vJ - ∑ k ∈ Finset.range 3, g ^ k * J k = x₇ at e7 ⊢
  generalize J 1 = J₁
  generalize J 2 = J₂
  have t1 : |al * x₁| ≤ A * (C₁ * g ^ 5) := by rw [abs_mul]; exact mul_le_mul ha e1 (abs_nonneg _) hA0
  have t2 : |ka * g ^ 2 * x₂| ≤ A * g ^ 2 * (C₂ * g ^ 3) := by
    rw [abs_mul, abs_mul, abs_of_pos hg2]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hk hg2.le) e2 (abs_nonneg _) (by positivity)
  have t3 : |(g ^ 2)⁻¹ * x₃| ≤ (g ^ 2)⁻¹ * (C₃ * g ^ 7) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hg2)]
    exact mul_le_mul_of_nonneg_left e3 (inv_nonneg.mpr hg2.le)
  have t4 : |al * x₄| ≤ A * (C₄ * g ^ 5) := by rw [abs_mul]; exact mul_le_mul ha e4 (abs_nonneg _) hA0
  have t5 : |ka * g ^ 2 * x₅| ≤ A * g ^ 2 * (C₅ * g ^ 3) := by
    rw [abs_mul, abs_mul, abs_of_pos hg2]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hk hg2.le) e5 (abs_nonneg _) (by positivity)
  have t7 : |γ * x₇| ≤ 2 * g ^ 2 * (C₇ * g ^ 3) := by
    rw [abs_mul]; exact mul_le_mul i1 e7 (abs_nonneg _) (by positivity)
  have t8 : |(γ - g ^ 2) * (g * J₁ + g ^ 2 * J₂)| ≤ 2 * A * g ^ 4 * (g * (|J₁| + |J₂|)) := by
    rw [abs_mul]
    refine mul_le_mul i2 ?_ (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hg0, abs_of_pos hg2]
    have : g ^ 2 * |J₂| ≤ g * |J₂| := mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
    linarith
  have r3 : (g ^ 2)⁻¹ * (C₃ * g ^ 7) = C₃ * g ^ 5 := by field_simp
  rw [r3] at t3
  refine (abs_eight_le _ _ _ _ _ _ _ _).trans ?_
  calc _ ≤ A * (C₁ * g ^ 5) + A * g ^ 2 * (C₂ * g ^ 3) + C₃ * g ^ 5 + A * (C₄ * g ^ 5) + A * g ^ 2 * (C₅ * g ^ 3) +
        C₆ * g ^ 5 + 2 * g ^ 2 * (C₇ * g ^ 3) + 2 * A * g ^ 4 * (g * (|J₁| + |J₂|)) := by
        linarith only [t1, t2, t3, t4, t5, e6, t7, t8]
    _ = _ := by ring

/-! ### 4. The expansion on a torus -/

namespace VacData

variable (𝒟 : VacData M σ) (m : ℕ) [NeZero m]

/-- Kinetic energy with complete kernels on a torus. -/
noncomputable def parK (Y : TorusSite m → Fin M.dim → ℝ) : ℝ := fnK 𝒟.T 𝒟.fam (𝒟.h + 1) (fun _ => True) (perU Y)
/-- Complete lists with the factor `b` on a torus. -/
noncomputable def parP (Y : TorusSite m → Fin M.dim → ℝ) : ℝ := fnP 𝒟.T 𝒟.lists' (fun _ => True) (perU Y)
/-- Complete lists without a factor on a torus. -/
noncomputable def parI (Y : TorusSite m → Fin M.dim → ℝ) : ℝ := fnI 𝒟.T 𝒟.lists' (fun _ => True) (perU Y)
/-- Complete list with the factor `b⁻¹` on a torus. -/
noncomputable def parJ (Y : TorusSite m → Fin M.dim → ℝ) : ℝ := fnJ 𝒟.T 𝒟.lists' (fun _ => True) (perU Y)

/-- The coefficients of the canonical form at a field. -/
noncomputable def canonV (Y : TorusSite m → Fin M.dim → ℝ) : Fin 5 → ℝ :=
  canonT 𝒟.al 𝒟.ka (fun k => tayl k (𝒟.parK m) Y) (fun k => tayl k (𝒟.parP m) Y) (fun k => tayl k (𝒟.parI m) Y)
    fun k => tayl k (𝒟.parJ m) Y

lemma canonForm_eq (hT : IsLieFrame M 𝒟.T) (g : ℝ) (Y : TorusSite m → Fin M.dim → ℝ) :
    𝒟.canonForm m g Y = (𝒟.al + 𝒟.ka * g ^ 2) * 𝒟.parK m (g • Y) +
      (((g ^ 2)⁻¹ + 𝒟.al + 𝒟.ka * g ^ 2) * 𝒟.parP m (g • Y) + 𝒟.parI m (g • Y) +
        ((g ^ 2)⁻¹ + 𝒟.al + 𝒟.ka * g ^ 2)⁻¹ * 𝒟.parJ m (g • Y)) := by
  have h1 := kinAnchor_expU (𝒟 := 𝒟) hT m (g • Y)
  have h2 : anchoredCfg (fun x => expG M 𝒟.T ((g • Y) x)) 0 = expU M 𝒟.T (perU (g • Y)) := by
    funext z
    change expG M 𝒟.T ((g • Y) (0 + projTorus m z)) = expG M 𝒟.T ((g • Y) (projTorus m z))
    rw [zero_add]
  have h3 := listsAt_expU (T := 𝒟.T) 𝒟.lists' ((g ^ 2)⁻¹ + 𝒟.al + 𝒟.ka * g ^ 2) (fun _ => True) (perU (g • Y))
  rw [← h2] at h3
  unfold parK parP parI parJ fnK
  rw [← h1, ← h3]
  rfl

/-- **The expansion of the canonical form.** -/
theorem canon_expands (hT : IsLieFrame M 𝒟.T) {Λ : ℝ} (hK : PartCap Λ True (𝒟.parK m)) (hP : PartCap Λ True (𝒟.parP m))
    (hI : PartCap Λ True (𝒟.parI m)) (hJ : PartCap Λ True (𝒟.parJ m)) (Y : TorusSite m → Fin M.dim → ℝ) :
    ExpandsTo (fun g => 𝒟.canonForm m g Y) (𝒟.canonV m Y) := by
  set A : ℝ := |𝒟.al| + |𝒟.ka| with hA
  have hA0 : 0 ≤ A := by positivity
  have b : ∀ {f : (TorusSite m → Fin M.dim → ℝ) → ℝ}, JetCap Λ f → ∀ N ≤ 8, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ g : ℝ in nhdsWithin 0 (Set.Ioi 0),
        |f (g • Y) - ∑ k ∈ Finset.range N, g ^ k * tayl k f Y| ≤ C * g ^ N := fun hf N hN => by
    obtain ⟨C, hC, h1⟩ := (taylor_isBigO hf hN Y).exists_pos
    refine ⟨C, hC.le, ?_⟩
    filter_upwards [h1.bound, eventually_mem_nhdsWithin] with g hg hg0
    have hg0' : 0 < g := hg0
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hg
  obtain ⟨C₁, p1, e1⟩ := b hK.cap 5 (by norm_num)
  obtain ⟨C₂, p2, e2⟩ := b hK.cap 3 (by norm_num)
  obtain ⟨C₃, p3, e3⟩ := b hP.cap 7 (by norm_num)
  obtain ⟨C₄, p4, e4⟩ := b hP.cap 5 (by norm_num)
  obtain ⟨C₅, p5, e5⟩ := b hP.cap 3 (by norm_num)
  obtain ⟨C₆, p6, e6⟩ := b hI.cap 5 (by norm_num)
  obtain ⟨C₇, p7, e7⟩ := b hJ.cap 3 (by norm_num)
  have hbig : (fun g : ℝ => 𝒟.canonForm m g Y - ∑ k : Fin 5, 𝒟.canonV m Y k * g ^ (k : ℕ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun g : ℝ => g ^ 5 := by
    refine Asymptotics.IsBigO.of_bound (A * C₁ + A * C₂ + C₃ + A * C₄ + A * C₅ + C₆ + 2 * C₇ +
      2 * A * (|tayl 1 (𝒟.parJ m) Y| + |tayl 2 (𝒟.parJ m) Y|)) ?_
    have hz : Tendsto (fun g : ℝ => g) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hsmall : ∀ᶠ g : ℝ in nhdsWithin 0 (Set.Ioi 0), g < (2 * A + 1)⁻¹ :=
      hz.eventually (gt_mem_nhds (by positivity))
    filter_upwards [eventually_mem_nhdsWithin, hz.eventually (gt_mem_nhds zero_lt_one), hsmall, e1, e2, e3, e4, e5, e6,
      e7] with g hg hg1 hgA e1 e2 e3 e4 e5 e6 e7
    have hg0 : 0 < g := hg
    have hgA' : g ^ 2 * A ≤ 1 / 2 := by
      have h1 : g * (2 * A + 1) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hgA.le (by positivity : (0 : ℝ) ≤ 2 * A + 1)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      nlinarith [mul_nonneg hg0.le hA0]
    obtain ⟨i1, i2⟩ := inv_beta (al := 𝒟.al) (ka := 𝒟.ka) le_rfl hg0 hg1.le hgA'
    have ha : |𝒟.al| ≤ A := by have := abs_nonneg 𝒟.ka; linarith
    have hk : |𝒟.ka| ≤ A := by have := abs_nonneg 𝒟.al; linarith
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), 𝒟.canonForm_eq m hT]
    exact canon_rem_le hg0 hg1.le ha hk i1 i2 (fun k => tayl k (𝒟.parK m) Y) (fun k => tayl k (𝒟.parP m) Y)
      (fun k => tayl k (𝒟.parI m) Y) (fun k => tayl k (𝒟.parJ m) Y) (hP.zero Y) (hP.one trivial Y) (hJ.zero Y) _ _ _ _
      e1 e2 e3 e4 e5 e6 e7
  exact hbig.trans_isLittleO (Asymptotics.isLittleO_pow_pow (by norm_num : 4 < 5) |>.mono nhdsWithin_le_nhds)

/-- The coefficients are polynomials in the fields. -/
lemma canonV_poly (k : Fin 5) : ∃ p : MvPolynomial (TorusSite m × Fin M.dim) ℝ, p.totalDegree ≤ 16 ∧
    ∀ Y : TorusSite m → Fin M.dim → ℝ, p.eval (fun q => Y q.1 q.2) = 𝒟.canonV m Y k := by
  choose pK dK eK using fun k => tayl_poly k (𝒟.parK m)
  choose pP dP eP using fun k => tayl_poly k (𝒟.parP m)
  choose pI dI eI using fun k => tayl_poly k (𝒟.parI m)
  choose pJ dJ eJ using fun k => tayl_poly k (𝒟.parJ m)
  have hC : ∀ (a : ℝ) (p : MvPolynomial (TorusSite m × Fin M.dim) ℝ), p.totalDegree ≤ 16 →
      (MvPolynomial.C a * p).totalDegree ≤ 16 := fun a p hp => by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]; exact hp
  have hA : ∀ p q : MvPolynomial (TorusSite m × Fin M.dim) ℝ, p.totalDegree ≤ 16 → q.totalDegree ≤ 16 →
      (p + q).totalDegree ≤ 16 := fun p q hp hq => (MvPolynomial.totalDegree_add _ _).trans (max_le hp hq)
  have hK : ∀ k ≤ 16, (pK k).totalDegree ≤ 16 := fun k hk => (dK k).trans hk
  have hP : ∀ k ≤ 16, (pP k).totalDegree ≤ 16 := fun k hk => (dP k).trans hk
  have hI : ∀ k ≤ 16, (pI k).totalDegree ≤ 16 := fun k hk => (dI k).trans hk
  have hJ : ∀ k ≤ 16, (pJ k).totalDegree ≤ 16 := fun k hk => (dJ k).trans hk
  let al := 𝒟.al
  let ka := 𝒟.ka
  fin_cases k
  · refine ⟨MvPolynomial.C al * pK 0 + MvPolynomial.C al * pP 0 + pI 0 + pP 2, ?_, fun Y => ?_⟩
    · exact hA _ _ (hA _ _ (hA _ _ (hC _ _ (hK 0 (by norm_num))) (hC _ _ (hP 0 (by norm_num)))) (hI 0 (by norm_num)))
        (hP 2 (by norm_num))
    · simp only [map_add, map_mul, MvPolynomial.eval_C, eK, eP, eI]; rfl
  · refine ⟨MvPolynomial.C al * pK 1 + pP 3 + MvPolynomial.C al * pP 1 + pI 1, ?_, fun Y => ?_⟩
    · exact hA _ _ (hA _ _ (hA _ _ (hC _ _ (hK 1 (by norm_num))) (hP 3 (by norm_num))) (hC _ _ (hP 1 (by norm_num))))
        (hI 1 (by norm_num))
    · simp only [map_add, map_mul, MvPolynomial.eval_C, eK, eP, eI]; rfl
  · refine ⟨MvPolynomial.C al * pK 2 + MvPolynomial.C ka * pK 0 + pP 4 + MvPolynomial.C al * pP 2 +
      MvPolynomial.C ka * pP 0 + pI 2 + pJ 0, ?_, fun Y => ?_⟩
    · exact hA _ _ (hA _ _ (hA _ _ (hA _ _ (hA _ _ (hA _ _ (hC _ _ (hK 2 (by norm_num))) (hC _ _ (hK 0 (by norm_num))))
        (hP 4 (by norm_num))) (hC _ _ (hP 2 (by norm_num)))) (hC _ _ (hP 0 (by norm_num)))) (hI 2 (by norm_num)))
        (hJ 0 (by norm_num))
    · simp only [map_add, map_mul, MvPolynomial.eval_C, eK, eP, eI, eJ]; rfl
  · refine ⟨MvPolynomial.C al * pK 3 + MvPolynomial.C ka * pK 1 + pP 5 + MvPolynomial.C al * pP 3 +
      MvPolynomial.C ka * pP 1 + pI 3 + pJ 1, ?_, fun Y => ?_⟩
    · exact hA _ _ (hA _ _ (hA _ _ (hA _ _ (hA _ _ (hA _ _ (hC _ _ (hK 3 (by norm_num))) (hC _ _ (hK 1 (by norm_num))))
        (hP 5 (by norm_num))) (hC _ _ (hP 3 (by norm_num)))) (hC _ _ (hP 1 (by norm_num)))) (hI 3 (by norm_num)))
        (hJ 1 (by norm_num))
    · simp only [map_add, map_mul, MvPolynomial.eval_C, eK, eP, eI, eJ]; rfl
  · refine ⟨MvPolynomial.C al * pK 4 + MvPolynomial.C ka * pK 2 + pP 6 + MvPolynomial.C al * pP 4 +
      MvPolynomial.C ka * pP 2 + pI 4 + pJ 2 + MvPolynomial.C (-al) * pJ 0, ?_, fun Y => ?_⟩
    · exact hA _ _ (hA _ _ (hA _ _ (hA _ _ (hA _ _ (hA _ _ (hA _ _ (hC _ _ (hK 4 (by norm_num)))
        (hC _ _ (hK 2 (by norm_num)))) (hP 6 (by norm_num))) (hC _ _ (hP 4 (by norm_num)))) (hC _ _ (hP 2 (by norm_num))))
        (hI 4 (by norm_num))) (hJ 2 (by norm_num))) (hC _ _ (hJ 0 (by norm_num)))
    · simp only [map_add, map_mul, MvPolynomial.eval_C, eK, eP, eI, eJ]
      change _ = al * _ + ka * _ + _ + al * _ + ka * _ + _ + _ - al * _
      ring

end VacData

/-! ### 5. Short and long parts -/

/-- Bounds of the parts with short paths, and of the parts with long paths. -/
structure VacData.Parts4 (𝒟 : VacData M σ) (Λ η : ℝ) (m : ℕ) [NeZero m] : Prop where
  K : PartCap Λ True fun Y : TorusSite m → Fin M.dim → ℝ => fnK 𝒟.T 𝒟.fam (𝒟.h + 1) (nearPair 𝒟.R') (perU Y)
  K' : PartCap (Λ * η) True fun Y : TorusSite m → Fin M.dim → ℝ =>
    fnK 𝒟.T 𝒟.fam (𝒟.h + 1) (fun p => ¬nearPair 𝒟.R' p) (perU Y)
  P : PartCap Λ True fun Y : TorusSite m → Fin M.dim → ℝ => fnP 𝒟.T 𝒟.lists' (fun u => u ≤ 𝒟.R') (perU Y)
  P' : PartCap (Λ * η) True fun Y : TorusSite m → Fin M.dim → ℝ => fnP 𝒟.T 𝒟.lists' (fun u => 𝒟.R' < u) (perU Y)
  I : PartCap Λ True fun Y : TorusSite m → Fin M.dim → ℝ => fnI 𝒟.T 𝒟.lists' (fun u => u ≤ 𝒟.R') (perU Y)
  I' : PartCap (Λ * η) True fun Y : TorusSite m → Fin M.dim → ℝ => fnI 𝒟.T 𝒟.lists' (fun u => 𝒟.R' < u) (perU Y)
  J : PartCap Λ True fun Y : TorusSite m → Fin M.dim → ℝ => fnJ 𝒟.T 𝒟.lists' (fun u => u ≤ 𝒟.R') (perU Y)
  J' : PartCap (Λ * η) True fun Y : TorusSite m → Fin M.dim → ℝ => fnJ 𝒟.T 𝒟.lists' (fun u => 𝒟.R' < u) (perU Y)

/-- The bounds hold with constants that are uniform in the depth and in `H'`. -/
theorem exists_parts4 {hM : IsSimpleNonAbelianModel M} {K : O4Consts} {d0 : ℝ} {L₀ : ℕ} (hT : IsLieFrame M T)
    (hσ : 0 < σ) {fr : VacFrame M} (hfr : fr.Ok hM T K d0 L₀) {B : ℝ} (hB : 1 ≤ B) : ∃ Λ c : ℝ, 1 ≤ Λ ∧ 0 < c ∧
    ∀ (Cadm P H' : ℝ) (h : ℕ) (b : ℝ) (lists lists' : CanonLists M σ) (al ka : ℝ),
      (fr.data Cadm P H' h b lists lists' al ka).Depth B → ∀ (m : ℕ) [NeZero m],
        (fr.data Cadm P H' h b lists lists' al ka).Parts4 Λ
          (Real.exp (-(c * (fr.data Cadm P H' h b lists lists' al ka).R'))) m := by
  have hTe : fr.T = T := hfr.T_eq
  obtain ⟨C, hC, hlist⟩ := exists_list_caps (T := fr.T) (hTe ▸ hT) hσ
  obtain ⟨C', hC', hkin⟩ := exists_kin_caps fr.T fr.fam
  have hm := fr.fam.hm_op
  refine ⟨C * B + C', min (σ / 2) fr.fam.m_op, by nlinarith, lt_min (half_pos hσ) hm, ?_⟩
  intro Cadm P H' h b lists lists' al ka hD m _
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka
  have hcap : 𝒟.lists'.CapLe B := hD.cap'
  have hRn : (0 : ℝ) ≤ 𝒟.R' := Nat.cast_nonneg _
  have hCB : 0 ≤ C * B := by positivity
  set c := min (σ / 2) fr.fam.m_op with hc
  have hx : ∀ {a : ℝ}, c ≤ a → Real.exp (-(a * 𝒟.R')) ≤ Real.exp (-(c * 𝒟.R')) := fun ha =>
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ha hRn))
  have hl1 : C * B * Real.exp (-(σ / 2 * 0)) ≤ C * B + C' := by
    rw [mul_zero, neg_zero, Real.exp_zero, mul_one]; linarith
  have hl2 : C * B * Real.exp (-(σ / 2 * 𝒟.R')) ≤ (C * B + C') * Real.exp (-(c * 𝒟.R')) :=
    mul_le_mul (by linarith) (hx (min_le_left _ _)) (Real.exp_pos _).le (by linarith)
  have hk1 : C' * Real.exp (-(fr.fam.m_op * 0)) ≤ C * B + C' := by
    rw [mul_zero, neg_zero, Real.exp_zero, mul_one]; linarith
  have hk2 : C' * Real.exp (-(fr.fam.m_op * 𝒟.R')) ≤ (C * B + C') * Real.exp (-(c * 𝒟.R')) :=
    mul_le_mul (by linarith) (hx (min_le_right _ _)) (Real.exp_pos _).le (by linarith)
  -- lengths are not negative, so a condition `u ≤ R` may be joined with `0 ≤ u`
  have hpos : ∀ u : LatticeSite → Fin M.dim → ℝ,
      fnP fr.T 𝒟.lists' (fun u => u ≤ 𝒟.R') u = fnP fr.T 𝒟.lists' (fun u => 0 ≤ u ∧ u ≤ 𝒟.R') u ∧
      fnI fr.T 𝒟.lists' (fun u => u ≤ 𝒟.R') u = fnI fr.T 𝒟.lists' (fun u => 0 ≤ u ∧ u ≤ 𝒟.R') u ∧
      fnJ fr.T 𝒟.lists' (fun u => u ≤ 𝒟.R') u = fnJ fr.T 𝒟.lists' (fun u => 0 ≤ u ∧ u ≤ 𝒟.R') u := fun u => by
    have e1 : ∀ {n : ℕ} (c : ColorList M n σ) q, evalColor fr.T c (fun u => u ≤ 𝒟.R') q =
        evalColor fr.T c (fun u => 0 ≤ u ∧ u ≤ 𝒟.R') q := fun c q => by
      unfold evalColor
      refine tsum_congr fun p => ?_
      have h0 : (0 : ℝ) ≤ pathParam p.2 := by linarith [Extract.one_le_pathParam p.2]
      simp only [h0, true_and]
    have e2 : ∀ (c : FullQuadCoeffSpace σ) q, evalQuad fr.T c (fun u => u ≤ 𝒟.R') q =
        evalQuad fr.T c (fun u => 0 ≤ u ∧ u ≤ 𝒟.R') q := fun c q => by
      unfold evalQuad
      refine tsum_congr fun p => ?_
      have h0 : (0 : ℝ) ≤ 1 + ((|p.1.1| + |p.1.2| + |p.2.1| + |p.2.2| : ℤ) : ℝ) := by positivity
      simp only [h0, true_and]
    unfold fnP fnI fnJ
    exact ⟨by rw [e1, e1, e1], by rw [e2, e1, e1], by rw [e2]⟩
  obtain ⟨p1, p2, p3⟩ := hlist B (by linarith) 𝒟.lists' hcap (fun u => 0 ≤ u ∧ u ≤ 𝒟.R') 0 le_rfl (fun u hu => hu.1) m
  obtain ⟨p1', p2', p3'⟩ := hlist B (by linarith) 𝒟.lists' hcap (fun u => 𝒟.R' < u) 𝒟.R' hRn (fun u hu => hu.le) m
  have k1 := hkin (𝒟.h + 1) (nearPair 𝒟.R') 0 (fun p _ =>
    add_nonneg (Extract.latNorm_nonneg _) (Extract.latNorm_nonneg _)) m
  have k2 := hkin (𝒟.h + 1) (fun p => ¬nearPair 𝒟.R' p) 𝒟.R' (fun p hp => by
    have h1 := Extract.latNorm_nonneg p.1
    have h2 := Extract.latNorm_nonneg p.2
    by_contra h3
    push Not at h3
    refine hp ⟨?_, ?_⟩
    · rw [Extract.mem_ball]
      have : latNorm p.1 ≤ 𝒟.R' := by linarith
      rw [Extract.latNorm_eq_len] at this; exact_mod_cast this
    · rw [Extract.mem_ball]
      have : latNorm p.2 ≤ 𝒟.R' := by linarith
      rw [Extract.latNorm_eq_len] at this; exact_mod_cast this) m
  exact ⟨k1.mono hk1, k2.mono hk2, (p1.mono hl1).congr (funext fun Y => (hpos _).1), p1'.mono hl2,
    (p2.mono hl1).congr (funext fun Y => (hpos _).2.1), p2'.mono hl2,
    (p3.mono hl1).congr (funext fun Y => (hpos _).2.2), p3'.mono hl2⟩

namespace VacData

variable {𝒟 : VacData M σ} {m : ℕ} [NeZero m]

lemma parK_split : 𝒟.parK m = fun Y => fnK 𝒟.T 𝒟.fam (𝒟.h + 1) (nearPair 𝒟.R') (perU Y) +
    fnK 𝒟.T 𝒟.fam (𝒟.h + 1) (fun p => ¬nearPair 𝒟.R' p) (perU Y) :=
  funext fun Y => kin_split_far 𝒟.T 𝒟.fam (𝒟.h + 1) (nearPair 𝒟.R') Y

lemma parP_split (hT : IsLieFrame M 𝒟.T) (hσ : 0 < σ) : 𝒟.parP m = fun Y =>
    fnP 𝒟.T 𝒟.lists' (fun u => u ≤ 𝒟.R') (perU Y) + fnP 𝒟.T 𝒟.lists' (fun u => 𝒟.R' < u) (perU Y) := by
  funext Y
  unfold parP fnP
  rw [color_split hT hσ _ (Nat.cast_nonneg 𝒟.R'), color_split hT hσ _ (Nat.cast_nonneg 𝒟.R'),
    color_split hT hσ _ (Nat.cast_nonneg 𝒟.R')]
  ring

lemma parI_split (hT : IsLieFrame M 𝒟.T) (hσ : 0 < σ) : 𝒟.parI m = fun Y =>
    fnI 𝒟.T 𝒟.lists' (fun u => u ≤ 𝒟.R') (perU Y) + fnI 𝒟.T 𝒟.lists' (fun u => 𝒟.R' < u) (perU Y) := by
  funext Y
  unfold parI fnI
  rw [quad_split hT hσ _ (Nat.cast_nonneg 𝒟.R'), color_split hT hσ _ (Nat.cast_nonneg 𝒟.R'),
    color_split hT hσ _ (Nat.cast_nonneg 𝒟.R')]
  ring

lemma parJ_split (hT : IsLieFrame M 𝒟.T) (hσ : 0 < σ) : 𝒟.parJ m = fun Y =>
    fnJ 𝒟.T 𝒟.lists' (fun u => u ≤ 𝒟.R') (perU Y) + fnJ 𝒟.T 𝒟.lists' (fun u => 𝒟.R' < u) (perU Y) := by
  funext Y
  unfold parJ fnJ
  exact quad_split hT hσ _ (Nat.cast_nonneg 𝒟.R') Y

/-- **The expansion at every field.** -/
theorem Parts4.expands {Λ η : ℝ} (h : 𝒟.Parts4 Λ η m) (hT : IsLieFrame M 𝒟.T) (hσ : 0 < σ)
    (Y : TorusSite m → Fin M.dim → ℝ) : ExpandsTo (fun g => 𝒟.canonForm m g Y) (𝒟.canonV m Y) :=
  𝒟.canon_expands m hT ((h.K.add h.K').congr parK_split) ((h.P.add h.P').congr (parP_split hT hσ))
    ((h.I.add h.I').congr (parI_split hT hσ)) ((h.J.add h.J').congr (parJ_split hT hσ)) Y

lemma Parts4.canonV_zero {Λ η : ℝ} (h : 𝒟.Parts4 Λ η m) (hT : IsLieFrame M 𝒟.T) (hσ : 0 < σ) (k : Fin 5) :
    𝒟.canonV m 0 k = 0 := by
  have key : ∀ {f : (TorusSite m → Fin M.dim → ℝ) → ℝ} {Λ' : ℝ}, PartCap Λ' True f → ∀ k, tayl k f 0 = 0 := by
    intro f Λ' hf k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact hf.zero 0
    · have h1 := tayl_smul k f 0 0
      rwa [zero_smul, zero_pow (by omega), zero_mul] at h1
  have kK := key ((h.K.add h.K').congr parK_split)
  have kP := key ((h.P.add h.P').congr (parP_split hT hσ))
  have kI := key ((h.I.add h.I').congr (parI_split hT hσ))
  have kJ := key ((h.J.add h.J').congr (parJ_split hT hσ))
  unfold canonV
  simp only [kK, kP, kI, kJ]
  fin_cases k <;> simp [canonT]

end VacData

/-- The expansion of the canonical form exists on every torus. -/
theorem list_expansion (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    VacRegime M hM T K d0 σ fun 𝒟 _ => ∀ (m : ℕ) [NeZero m], 4 ≤ m → ∃ c, 𝒟.ListExp m c := by
  refine VacRegime.of_frame 0 fun fr hfr B hB => ⟨0, 0, fun Cadm P _ _ ε _ => ?_⟩
  obtain ⟨Λ, c₀, -, -, hparts⟩ := exists_parts4 (σ := σ) hT hσ hfr hB
  refine Eventually.of_forall fun H' h b lists lists' al ka hD m _ _ => ?_
  have hp := hparts Cadm P H' h b lists lists' al ka hD m
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka
  have hTe : 𝒟.T = T := hfr.T_eq
  choose c hc1 hc2 using 𝒟.canonV_poly m
  refine ⟨c, hc1, fun Y => ?_⟩
  simp only [hc2]
  exact hp.expands (hTe ▸ hT) hσ Y

/-! ### 6. Eight derivatives -/

section Jets

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The remainder of a function with a small long part. -/
lemma bracket_jet {f fs ft : E → ℝ} {Λ η : ℝ} (hf : f = fun Y => fs Y + ft Y) (hs : JetCap Λ fs)
    (ht : JetCap (Λ * η) ft) (L : E' →L[ℝ] E) (hL : ‖L‖ ≤ 1) {N : ℕ} (hN : N ≤ 7) {g ρ : ℝ} (hg : 0 < g)
    (hg1 : g ≤ 1) (hρ : 1 ≤ ρ) (hgρ : g * ρ ≤ 1) {D : Set E'} (hD : ∀ y ∈ D, ‖y‖ ≤ ρ) :
    JetLe D (Λ * ρ ^ 7 * (9 * g ^ N + 7 * η)) fun y => fs (g • L y) - ∑ k ∈ Finset.range N, g ^ k * tayl k f (L y) := by
  have hΛ := hs.nonneg
  have hΛη := ht.nonneg
  have h1 := taylor_jet (hs.comp L hL) (N := N) (by omega) hg hg1 hρ hgρ hD
  have h2 : JetLe D (∑ k ∈ Finset.range N, |-g ^ k| * (Λ * η * ρ ^ k)) fun y =>
      ∑ k ∈ Finset.range N, -g ^ k * tayl k (fun z => ft (L z)) y :=
    JetLe.sum _ fun k hk => (tayl_jet (ht.comp L hL) (by have := Finset.mem_range.mp hk; omega) hρ hD).const_mul _
  refine ((h1.add h2).mono ?_).congr fun y => ?_
  · have h3 : ρ ^ N ≤ ρ ^ 7 := pow_le_pow_right₀ hρ hN
    have h4 : ∑ k ∈ Finset.range N, |-g ^ k| * (Λ * η * ρ ^ k) ≤ 7 * (Λ * η * ρ ^ 7) := by
      calc _ ≤ ∑ _k ∈ Finset.range N, Λ * η * ρ ^ 7 := Finset.sum_le_sum fun k hk => by
            have hk' := Finset.mem_range.mp hk
            rw [abs_neg, abs_of_nonneg (by positivity)]
            calc g ^ k * (Λ * η * ρ ^ k) ≤ 1 * (Λ * η * ρ ^ 7) :=
                  mul_le_mul (pow_le_one₀ hg.le hg1) (mul_le_mul_of_nonneg_left
                    (pow_le_pow_right₀ hρ (by omega)) hΛη) (by positivity) zero_le_one
              _ = _ := one_mul _
        _ = N * (Λ * η * ρ ^ 7) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity)
    have h5 : 9 * Λ * (g ^ N * ρ ^ N) ≤ 9 * Λ * (g ^ N * ρ ^ 7) := by gcongr
    calc _ ≤ 9 * Λ * (g ^ N * ρ ^ 7) + 7 * (Λ * η * ρ ^ 7) := add_le_add h5 h4
      _ = _ := by ring
  · have h3 : ∀ k, tayl k f (L y) = tayl k (fun z => fs (L z)) y + tayl k (fun z => ft (L z)) y := fun k => by
      rw [tayl_comp hs.1, tayl_comp ht.1, hf, tayl_add hs.1 ht.1]
    simp only [h3, map_smul]
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
    congr 1
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring

end Jets

namespace VacData

/-- A field on the ball, extended by zero and read on the torus, as a linear map. -/
noncomputable def ballL (𝒟 : VacData M σ) (m : ℕ) [NeZero m] :
    ({x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) →L[ℝ] (TorusSite m → Fin M.dim → ℝ) :=
  ContinuousLinearMap.pi fun x => if h : cellLift x ∈ 𝒟.ball then ContinuousLinearMap.proj ⟨cellLift x, h⟩ else 0

variable {𝒟 : VacData M σ} {m : ℕ} [NeZero m]

lemma ballL_apply (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) (x : TorusSite m) :
    𝒟.ballL m y x = 𝒟.extBall y (cellLift x) := by
  unfold ballL extBall
  rw [ContinuousLinearMap.pi_apply]
  split_ifs with h
  · rfl
  · rfl

lemma ballL_norm : ‖𝒟.ballL m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun x => ?_
  rw [ballL_apply]
  unfold extBall
  split_ifs with h
  · exact norm_le_pi_norm y ⟨_, h⟩
  · rw [norm_zero]; exact norm_nonneg y

lemma extTor_eq (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) :
    𝒟.extTor m y = fun p : TorusSite m × Fin M.dim => 𝒟.ballL m y p.1 p.2 := by
  funext p; rw [ballL_apply]; rfl

/-- On the ball the field is the field on the torus. -/
lemma perU_ballL (hm : 2 ^ 20 * (𝒟.R' + 1) ≤ m) (g : ℝ) (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) {x : LatticeSite}
    (hx : x ∈ 𝒟.ball) : expU M 𝒟.T (perU (g • 𝒟.ballL m y)) x = 𝒟.expCfg g (𝒟.extBall y) x := by
  have h1 : cellLift (projTorus m x) = x := cellLift_proj
    ((ball_fits hm).small _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem hx))
  change expG M 𝒟.T ((g • 𝒟.ballL m y) (projTorus m x)) = expG M 𝒟.T fun a => g * 𝒟.extBall y x a
  congr 1
  funext a
  rw [Pi.smul_apply, ballL_apply, h1]; rfl

/-- **The canonical form with cut kernels against its expansion, with eight derivatives.** -/
theorem Parts4.jet {Λ η : ℝ} (hΛ : 1 ≤ Λ) (hη : 0 ≤ η) (h : 𝒟.Parts4 Λ η m) (hT : IsLieFrame M 𝒟.T) (hσ : 0 < σ)
    (hinv : 𝒟.lists'.IsInvariant 𝒟.T) (hR : 1 ≤ 𝒟.R') (hm : 2 ^ 20 * (𝒟.R' + 1) ≤ m) {B : ℝ} (hB : 1 ≤ B)
    (hal : |𝒟.al| ≤ B) (hka : |𝒟.ka| ≤ B) (hb : 1 ≤ 𝒟.b) (hbB : 4 * B ≤ 𝒟.b) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hgρ : 𝒟.g * ρ ≤ 1) {D : Set ({x // x ∈ 𝒟.ball} → Fin M.dim → ℝ)} (hD : ∀ y ∈ D, ‖y‖ ≤ ρ)
    {c : Fin 5 → MvPolynomial (TorusSite m × Fin M.dim) ℝ} (hc : 𝒟.ListExp m c) :
    JetLe D (Λ * ρ ^ 7 * (44 * (1 + B) * (𝒟.g ^ 5 + η * 𝒟.b))) fun y =>
      (𝒟.al + 𝒟.ka / 𝒟.b) * 𝒟.kinBall (𝒟.expCfg 𝒟.g (𝒟.extBall y)) +
        𝒟.listBall (𝒟.expCfg 𝒟.g (𝒟.extBall y)) - 𝒟.expValue m c y := by
  have hb0 : 0 < 𝒟.b := by linarith
  have hg2 : 𝒟.g ^ 2 = 𝒟.b⁻¹ := by unfold g; exact Real.sq_sqrt (inv_nonneg.mpr hb0.le)
  have hg : 0 < 𝒟.g := Real.sqrt_pos.mpr (inv_pos.mpr hb0)
  have hg1 : 𝒟.g ≤ 1 := by
    refine (sq_le_one_iff₀ hg.le).mp ?_
    rw [hg2]; exact inv_le_one_of_one_le₀ hb
  have hg2' : (𝒟.g ^ 2)⁻¹ = 𝒟.b := by rw [hg2, inv_inv]
  have hβ : 𝒟.b' = (𝒟.g ^ 2)⁻¹ + 𝒟.al + 𝒟.ka * 𝒟.g ^ 2 := by rw [hg2', hg2]; rfl
  have hgA : 𝒟.g ^ 2 * (2 * B) ≤ 1 / 2 := by
    rw [hg2, inv_mul_le_iff₀ hb0]; linarith
  obtain ⟨i1, i2⟩ := inv_beta (al := 𝒟.al) (ka := 𝒟.ka) (by linarith : |𝒟.al| + |𝒟.ka| ≤ 2 * B) hg hg1 hgA
  rw [← hβ] at i1 i2
  set L := 𝒟.ballL m with hLdef
  have hL : ‖L‖ ≤ 1 := ballL_norm
  -- the coefficients
  have hcoef : ∀ (Y : TorusSite m → Fin M.dim → ℝ) k, (c k).eval (fun p => Y p.1 p.2) = 𝒟.canonV m Y k := fun Y k =>
    congrFun ((hc.2 Y).unique (h.expands hT hσ Y)) k
  have hval : ∀ y, 𝒟.expValue m c y = ∑ k : Fin 5, 𝒟.canonV m (L y) k * 𝒟.g ^ (k : ℕ) := fun y => by
    unfold expValue
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := hcoef 0 k
    rw [h.canonV_zero hT hσ k] at h1
    have h2 : (c k).eval 0 = 0 := h1
    rw [h2, sub_zero, extTor_eq, hcoef]
  -- the two energies on the torus
  have hKb : ∀ y, 𝒟.kinBall (𝒟.expCfg 𝒟.g (𝒟.extBall y)) =
      fnK 𝒟.T 𝒟.fam (𝒟.h + 1) (nearPair 𝒟.R') (perU (𝒟.g • L y)) := fun y => by
    rw [← (kinBall_exact 𝒟).1 _ _ fun x hx => perU_ballL hm 𝒟.g y hx]
    exact kinBall_expU hT rfl _
  have hLb : ∀ y, 𝒟.listBall (𝒟.expCfg 𝒟.g (𝒟.extBall y)) =
      𝒟.b' * fnP 𝒟.T 𝒟.lists' (fun u => u ≤ 𝒟.R') (perU (𝒟.g • L y)) +
        fnI 𝒟.T 𝒟.lists' (fun u => u ≤ 𝒟.R') (perU (𝒟.g • L y)) +
        𝒟.b'⁻¹ * fnJ 𝒟.T 𝒟.lists' (fun u => u ≤ 𝒟.R') (perU (𝒟.g • L y)) := fun y => by
    rw [← (listBall_exact 𝒟 hT hinv hR).1 _ _ fun x hx => perU_ballL hm 𝒟.g y hx]
    exact listsAt_expU _ _ _ _
  -- the eight remainders
  have b : ∀ {f fs ft : (TorusSite m → Fin M.dim → ℝ) → ℝ}, f = (fun Y => fs Y + ft Y) → PartCap Λ True fs →
      PartCap (Λ * η) True ft → ∀ N ≤ 7, JetLe D (Λ * ρ ^ 7 * (9 * 𝒟.g ^ N + 7 * η)) fun y =>
        fs (𝒟.g • L y) - ∑ k ∈ Finset.range N, 𝒟.g ^ k * tayl k f (L y) := fun hf hs ht N hN =>
    bracket_jet hf hs.cap ht.cap L hL hN hg hg1 hρ hgρ hD
  have hPsum := (h.P.add h.P').congr (parP_split hT hσ)
  have hJsum := (h.J.add h.J').congr (parJ_split hT hσ)
  have j1 := (b parK_split h.K h.K' 5 (by norm_num)).const_mul 𝒟.al
  have j2 := (b parK_split h.K h.K' 3 (by norm_num)).const_mul (𝒟.ka * 𝒟.g ^ 2)
  have j3 := (b (parP_split hT hσ) h.P h.P' 7 le_rfl).const_mul (𝒟.g ^ 2)⁻¹
  have j4 := (b (parP_split hT hσ) h.P h.P' 5 (by norm_num)).const_mul 𝒟.al
  have j5 := (b (parP_split hT hσ) h.P h.P' 3 (by norm_num)).const_mul (𝒟.ka * 𝒟.g ^ 2)
  have j6 := b (parI_split hT hσ) h.I h.I' 5 (by norm_num)
  have j7 := (b (parJ_split hT hσ) h.J h.J' 3 (by norm_num)).const_mul 𝒟.b'⁻¹
  have hJc : JetCap (Λ + Λ * η) fun y => 𝒟.parJ m (L y) := hJsum.cap.comp L hL
  have t1 := (tayl_jet hJc (k := 1) (by norm_num) hρ hD).const_mul 𝒟.g
  have t2 := (tayl_jet hJc (k := 2) (by norm_num) hρ hD).const_mul (𝒟.g ^ 2)
  have j8 := (t1.add t2).const_mul (𝒟.b'⁻¹ - 𝒟.g ^ 2)
  have hall := ((((((j1.add j2).add j3).add j4).add j5).add j6).add j7).add j8
  refine (hall.mono ?_).congr fun y => ?_
  · -- sizes
    have hΛ0 : 0 ≤ Λ := by linarith
    have hB0 : 0 ≤ B := by linarith
    have hg20 : 0 < 𝒟.g ^ 2 := by positivity
    have hg21 : 𝒟.g ^ 2 ≤ 1 := pow_le_one₀ hg.le hg1
    have hηb : η ≤ η * 𝒟.b := le_mul_of_one_le_right hη hb
    set G := 𝒟.g ^ 5 with hG
    have hG0 : 0 ≤ G := by positivity
    set R := Λ * ρ ^ 7 with hRdef
    have hR0 : 0 ≤ R := by positivity
    set θ := η * 𝒟.b with hθ
    have hθ0 : 0 ≤ θ := by positivity
    have s1 : |𝒟.al| * (R * (9 * 𝒟.g ^ 5 + 7 * η)) ≤ B * (R * (9 * G + 7 * θ)) := by
      refine mul_le_mul hal (mul_le_mul_of_nonneg_left ?_ hR0) (by positivity) hB0
      linarith
    have s2 : |𝒟.ka * 𝒟.g ^ 2| * (R * (9 * 𝒟.g ^ 3 + 7 * η)) ≤ B * (R * (9 * G + 7 * θ)) := by
      rw [abs_mul, abs_of_pos hg20]
      calc |𝒟.ka| * 𝒟.g ^ 2 * (R * (9 * 𝒟.g ^ 3 + 7 * η)) ≤ B * 𝒟.g ^ 2 * (R * (9 * 𝒟.g ^ 3 + 7 * η)) := by gcongr
        _ = B * (R * (9 * G + 7 * (𝒟.g ^ 2 * η))) := by rw [hG]; ring
        _ ≤ B * (R * (9 * G + 7 * θ)) := by
            have : 𝒟.g ^ 2 * η ≤ θ := (mul_le_of_le_one_left hη hg21).trans hηb
            gcongr
    have s3 : |(𝒟.g ^ 2)⁻¹| * (R * (9 * 𝒟.g ^ 7 + 7 * η)) = R * (9 * G + 7 * θ) := by
      rw [abs_of_pos (inv_pos.mpr hg20)]
      have h1 : (𝒟.g ^ 2)⁻¹ * 𝒟.g ^ 7 = G := by rw [hG]; field_simp
      have h2 : (𝒟.g ^ 2)⁻¹ * η = θ := by rw [hg2', hθ]; ring
      calc _ = R * (9 * ((𝒟.g ^ 2)⁻¹ * 𝒟.g ^ 7) + 7 * ((𝒟.g ^ 2)⁻¹ * η)) := by ring
        _ = _ := by rw [h1, h2]
    have s6 : R * (9 * 𝒟.g ^ 5 + 7 * η) ≤ R * (9 * G + 7 * θ) := by
      refine mul_le_mul_of_nonneg_left ?_ hR0; linarith
    have s7 : |𝒟.b'⁻¹| * (R * (9 * 𝒟.g ^ 3 + 7 * η)) ≤ 2 * (R * (9 * G + 7 * θ)) := by
      calc |𝒟.b'⁻¹| * (R * (9 * 𝒟.g ^ 3 + 7 * η)) ≤ 2 * 𝒟.g ^ 2 * (R * (9 * 𝒟.g ^ 3 + 7 * η)) := by gcongr
        _ = 2 * (R * (9 * G + 7 * (𝒟.g ^ 2 * η))) := by rw [hG]; ring
        _ ≤ 2 * (R * (9 * G + 7 * θ)) := by
            have : 𝒟.g ^ 2 * η ≤ θ := (mul_le_of_le_one_left hη hg21).trans hηb
            gcongr
    have s8 : |𝒟.b'⁻¹ - 𝒟.g ^ 2| * (|𝒟.g| * ((Λ + Λ * η) * ρ ^ 1) + |𝒟.g ^ 2| * ((Λ + Λ * η) * ρ ^ 2)) ≤
        8 * B * (R * (G + θ)) := by
      rw [abs_of_pos hg, abs_of_pos hg20]
      have h1 : ρ ^ 1 ≤ ρ ^ 7 := pow_le_pow_right₀ hρ (by norm_num)
      have h2 : ρ ^ 2 ≤ ρ ^ 7 := pow_le_pow_right₀ hρ (by norm_num)
      have h3 : 𝒟.g ^ 2 ≤ 𝒟.g := by nlinarith
      have h4 : 0 ≤ Λ + Λ * η := by positivity
      have h5 : 𝒟.g * ((Λ + Λ * η) * ρ ^ 1) + 𝒟.g ^ 2 * ((Λ + Λ * η) * ρ ^ 2) ≤ 2 * 𝒟.g * ((Λ + Λ * η) * ρ ^ 7) := by
        have h6 : 𝒟.g * ((Λ + Λ * η) * ρ ^ 1) ≤ 𝒟.g * ((Λ + Λ * η) * ρ ^ 7) := by gcongr
        have h7 : 𝒟.g ^ 2 * ((Λ + Λ * η) * ρ ^ 2) ≤ 𝒟.g * ((Λ + Λ * η) * ρ ^ 7) := by gcongr
        linarith
      calc _ ≤ 2 * (2 * B) * 𝒟.g ^ 4 * (2 * 𝒟.g * ((Λ + Λ * η) * ρ ^ 7)) :=
            mul_le_mul i2 h5 (by positivity) (by positivity)
        _ = 8 * B * (R * (G + G * η)) := by rw [hG, hRdef]; ring
        _ ≤ 8 * B * (R * (G + θ)) := by
            have hG1 : G ≤ 1 := pow_le_one₀ hg.le hg1
            have : G * η ≤ θ := (mul_le_of_le_one_left hη hG1).trans hηb
            gcongr
    rw [s3]
    have hRG : 0 ≤ R * G := by positivity
    have hRθ : 0 ≤ R * θ := by positivity
    have hBG : 0 ≤ B * (R * G) := by positivity
    have hBθ : 0 ≤ B * (R * θ) := by positivity
    linarith only [s1, s2, s6, s7, s8, s1, hRG, hRθ, hBG, hBθ]
  · -- the identity
    have hid := canon_identity (al := 𝒟.al) (ka := 𝒟.ka) (γ := 𝒟.b'⁻¹) hg.ne' (fun k => tayl k (𝒟.parK m) (L y))
      (fun k => tayl k (𝒟.parP m) (L y)) (fun k => tayl k (𝒟.parI m) (L y)) (fun k => tayl k (𝒟.parJ m) (L y))
      (hPsum.zero _) (hPsum.one trivial _) (hJsum.zero _)
      (fnK 𝒟.T 𝒟.fam (𝒟.h + 1) (nearPair 𝒟.R') (perU (𝒟.g • L y)))
      (fnP 𝒟.T 𝒟.lists' (fun u => u ≤ 𝒟.R') (perU (𝒟.g • L y)))
      (fnI 𝒟.T 𝒟.lists' (fun u => u ≤ 𝒟.R') (perU (𝒟.g • L y)))
      (fnJ 𝒟.T 𝒟.lists' (fun u => u ≤ 𝒟.R') (perU (𝒟.g • L y)))
    have hkb : 𝒟.ka / 𝒟.b = 𝒟.ka * 𝒟.g ^ 2 := by rw [hg2]; rfl
    rw [hval, hKb, hLb, hkb]
    rw [← hβ] at hid
    unfold canonV
    rw [hid, tayl_comp hJsum.cap.1, tayl_comp hJsum.cap.1]

end VacData

/-- **The canonical form at the coupling of the step.** Kinetic energy and lists with cut kernels and paths are
the expansion of the canonical form. -/
theorem list_vs_full (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    VacRegime M hM T K d0 σ fun 𝒟 _ => ∃ m₁ : ℕ, ∀ (m : ℕ) [NeZero m], m₁ ≤ m → ∀ c, 𝒟.ListExp m c →
      JetLe 𝒟.jetDom (𝒟.H' ^ (-(21 / 10 : ℝ))) fun y =>
        (𝒟.al + 𝒟.ka / 𝒟.b) * 𝒟.kinBall (𝒟.expCfg 𝒟.g (𝒟.extBall y)) +
          𝒟.listBall (𝒟.expCfg 𝒟.g (𝒟.extBall y)) - 𝒟.expValue m c y := by
  refine VacRegime.of_frame 0 fun fr hfr B hB => ⟨0, 0, fun Cadm P _ hP ε _ => ?_⟩
  obtain ⟨Λ, c₀, hΛ, hc₀, hparts⟩ := exists_parts4 (σ := σ) hT hσ hfr hB
  have e1 := eventually_polylog_mul_le (2 * (352 * (Λ * (1 + B)))) 14 P (show (-(5 / 2) : ℝ) < -(21 / 10) by norm_num)
  have e2 := eventually_polylog_mul_le (2 * (176 * (Λ * (1 + B)))) 14 P (show (-4 : ℝ) < -(21 / 10) by norm_num)
  have e3 := eventually_polylog_mul_le 2 2 P (show (-(1 / 2) : ℝ) < 0 by norm_num)
  filter_upwards [nums_of_frame (σ := σ) hfr hB Cadm hP, e1, e2, e3, eventually_exp_rad_le 1 hc₀ 5,
    eventually_ge_atTop (8 * B)] with H' hnum e1 e2 e3 e4 e5 h b lists lists' al ka hD
  have hN := hnum h b lists lists' al ka hD
  have hp := fun m [NeZero m] => hparts Cadm P H' h b lists lists' al ka hD m
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka
  have hTe : 𝒟.T = T := hfr.T_eq
  have hH1 := hN.one_le_H'
  have hH0 : 0 < 𝒟.H' := by linarith
  have hR1 : (1 : ℝ) ≤ 𝒟.R' := by exact_mod_cast hN.one_le_R'
  have hpn := hN.one_le_pn
  have e1' : 2 * (352 * (Λ * (1 + B))) * ((𝒟.R' : ℝ) ^ 14 * 𝒟.pn ^ 14) * 𝒟.H' ^ (-(5 / 2) : ℝ) ≤
      𝒟.H' ^ (-(21 / 10) : ℝ) := e1
  have e2' : 2 * (176 * (Λ * (1 + B))) * ((𝒟.R' : ℝ) ^ 14 * 𝒟.pn ^ 14) * 𝒟.H' ^ (-4 : ℝ) ≤
      𝒟.H' ^ (-(21 / 10) : ℝ) := e2
  have e3' : 2 * ((𝒟.R' : ℝ) ^ 2 * 𝒟.pn ^ 2) * 𝒟.H' ^ (-(1 / 2) : ℝ) ≤ 1 := by
    have h1 : 2 * ((𝒟.R' : ℝ) ^ 2 * 𝒟.pn ^ 2) * 𝒟.H' ^ (-(1 / 2) : ℝ) ≤ 𝒟.H' ^ (0 : ℝ) := e3
    rwa [Real.rpow_zero] at h1
  have e4' : 1 * Real.exp (-(c₀ * 𝒟.R')) ≤ 𝒟.H' ^ (-5 : ℝ) := e4
  have e5' : 8 * B ≤ 𝒟.H' := e5
  rw [one_mul] at e4'
  have hb0 : 0 < 𝒟.b := by linarith [hN.b_one]
  have hg0 : 0 ≤ 𝒟.g := Real.sqrt_nonneg _
  have hgle : 𝒟.g ≤ 3 / 2 * 𝒟.H' ^ (-(1 / 2) : ℝ) := by
    have h0 : 0 ≤ 𝒟.H' ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hH0.le _
    refine (sq_le_sq₀ hg0 (by positivity)).mp ?_
    have h1 : 𝒟.g ^ 2 = 𝒟.b⁻¹ := by unfold VacData.g; exact Real.sq_sqrt (inv_nonneg.mpr hb0.le)
    have h2 : (𝒟.H' ^ (-(1 / 2) : ℝ)) ^ 2 = 𝒟.H'⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le, ← Real.rpow_neg_one]; congr 1; norm_num
    rw [h1, mul_pow, h2]
    have h3 : 𝒟.b⁻¹ ≤ (𝒟.H' / 2)⁻¹ := inv_anti₀ (by positivity) hN.b_ge
    refine h3.trans ?_
    rw [inv_div, div_eq_mul_inv]
    have : 0 ≤ 𝒟.H'⁻¹ := by positivity
    nlinarith
  have hrad : 1 ≤ 𝒟.jetRad := by
    unfold VacData.jetRad; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR1) hpn
  have hpn2 : 𝒟.pn ≤ 𝒟.pn ^ 2 := by nlinarith
  refine ⟨2 ^ 20 * (𝒟.R' + 1), fun m _ hm c hc => ?_⟩
  have hjet := (hp m).jet hΛ (Real.exp_pos _).le (hTe ▸ hT) hσ hD.inv' hN.one_le_R' hm hB hD.al_le hD.ka_le hN.b_one
    (by linarith [hN.b_ge]) hrad ?_ (D := 𝒟.jetDom) (fun y hy => hy.1.le) hc
  · refine hjet.mono ?_
    set η := Real.exp (-(c₀ * 𝒟.R')) with hη
    have hη0 : 0 < η := Real.exp_pos _
    have g5 : 𝒟.g ^ 5 ≤ 8 * 𝒟.H' ^ (-(5 / 2) : ℝ) := by
      have h0 : 0 ≤ 𝒟.H' ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hH0.le _
      have h2 : (𝒟.H' ^ (-(1 / 2) : ℝ)) ^ 5 = 𝒟.H' ^ (-(5 / 2) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le]; congr 1; norm_num
      calc 𝒟.g ^ 5 ≤ (3 / 2 * 𝒟.H' ^ (-(1 / 2) : ℝ)) ^ 5 := pow_le_pow_left₀ hg0 hgle 5
        _ = (3 / 2) ^ 5 * 𝒟.H' ^ (-(5 / 2) : ℝ) := by rw [mul_pow, h2]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hH0.le _)
    have hηb : η * 𝒟.b ≤ 4 * 𝒟.H' ^ (-4 : ℝ) := by
      have h2 : 𝒟.H' ^ (-5 : ℝ) * 𝒟.H' = 𝒟.H' ^ (-4 : ℝ) := by
        rw [← Real.rpow_add_one hH0.ne']; congr 1; norm_num
      calc η * 𝒟.b ≤ 𝒟.H' ^ (-5 : ℝ) * (4 * 𝒟.H') :=
            mul_le_mul e4' hN.b_le hb0.le (Real.rpow_nonneg hH0.le _)
        _ = 4 * (𝒟.H' ^ (-5 : ℝ) * 𝒟.H') := by ring
        _ = _ := by rw [h2]
    have hρ7 : 𝒟.jetRad ^ 7 ≤ (𝒟.R' : ℝ) ^ 14 * 𝒟.pn ^ 14 := by
      unfold VacData.jetRad
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hpn (by norm_num)) (by positivity)
    set Q := (𝒟.R' : ℝ) ^ 14 * 𝒟.pn ^ 14 with hQ
    have hQ0 : 0 ≤ Q := by have := hN.pn_pos; positivity
    have hx1 : 0 ≤ 𝒟.H' ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg hH0.le _
    have hx2 : 0 ≤ 𝒟.H' ^ (-4 : ℝ) := Real.rpow_nonneg hH0.le _
    calc Λ * 𝒟.jetRad ^ 7 * (44 * (1 + B) * (𝒟.g ^ 5 + η * 𝒟.b))
        ≤ Λ * Q * (44 * (1 + B) * (8 * 𝒟.H' ^ (-(5 / 2) : ℝ) + 4 * 𝒟.H' ^ (-4 : ℝ))) := by
          gcongr
      _ = 1 / 2 * (2 * (352 * (Λ * (1 + B))) * Q * 𝒟.H' ^ (-(5 / 2) : ℝ)) +
          1 / 2 * (2 * (176 * (Λ * (1 + B))) * Q * 𝒟.H' ^ (-4 : ℝ)) := by ring
      _ ≤ 1 / 2 * 𝒟.H' ^ (-(21 / 10) : ℝ) + 1 / 2 * 𝒟.H' ^ (-(21 / 10) : ℝ) := by linarith
      _ = 𝒟.H' ^ (-(21 / 10) : ℝ) := by ring
      _ = 𝒟.H' ^ (-(21 / 10 : ℝ)) := rfl
  · unfold VacData.jetRad
    have hR2 : (0 : ℝ) ≤ (𝒟.R' : ℝ) ^ 2 := by positivity
    have h0 : 0 ≤ 𝒟.H' ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hH0.le _
    calc 𝒟.g * ((𝒟.R' : ℝ) ^ 2 * 𝒟.pn) ≤ (3 / 2 * 𝒟.H' ^ (-(1 / 2) : ℝ)) * ((𝒟.R' : ℝ) ^ 2 * 𝒟.pn ^ 2) :=
          mul_le_mul hgle (mul_le_mul_of_nonneg_left hpn2 hR2) (mul_nonneg hR2 hN.pn_pos.le) (by positivity)
      _ ≤ 2 * ((𝒟.R' : ℝ) ^ 2 * 𝒟.pn ^ 2) * 𝒟.H' ^ (-(1 / 2) : ℝ) := by
          have : 0 ≤ ((𝒟.R' : ℝ) ^ 2 * 𝒟.pn ^ 2) * 𝒟.H' ^ (-(1 / 2) : ℝ) := by positivity
          linarith
      _ ≤ 1 := e3'

end PCMMassGap
