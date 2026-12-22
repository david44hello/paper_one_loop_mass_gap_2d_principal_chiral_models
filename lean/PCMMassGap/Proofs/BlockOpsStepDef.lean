-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsBump

/-!
# Block operators, step 1a: the recursion of the precisions on a complex strip (`[SharpO4, (4.1) and Lemma A.1]`)

`K'(p)⁻¹ = 1 + L⁻² ∑ |b(k_l)|² / K(k_l)`: definitions, the invariant class, and the quotient with the principal alias separated.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

/-! ### The recursion -/

/-- One step `(4.1)` of the recursion. At the zeros of `K` the value is zero. -/
noncomputable def stepZ (prof : SmoothL5Profile1D) (L : ℕ) (K : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  open scoped Classical in
  if ∃ l ∈ box L, K (ali L z l) = 0 then 0 else (1 + (1 / (L : ℂ) ^ 2) * ∑ l ∈ box L, betaZ prof L (ali L z l) / K (ali L z l))⁻¹

/-- The precisions of all depths. -/
noncomputable def KZ (prof : SmoothL5Profile1D) (L : ℕ) : ℕ → ℂ × ℂ → ℂ
  | 0 => lapZ
  | h + 1 => stepZ prof L (KZ prof L h)

/-- The quotient `K'(L z) / K(z)` in the symbol of the conditional mean, with its continuation to the zeros of `K`. -/
noncomputable def ratZ (prof : SmoothL5Profile1D) (L : ℕ) (K : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  open scoped Classical in
  if K z = 0 then (L : ℂ) ^ 2 / betaZ prof L z else stepZ prof L K (L * z.1, L * z.2) / K z

/-- **The invariant class of precisions.** -/
structure KClass (δ CZ c : ℝ) (K : ℂ × ℂ → ℂ) : Prop where
  per1 : ∀ z, K (z.1 + 2 * Real.pi, z.2) = K z
  per2 : ∀ z, K (z.1, z.2 + 2 * Real.pi) = K z
  even1 : ∀ z, K (-z.1, z.2) = K z
  even2 : ∀ z, K (z.1, -z.2) = K z
  conj : ∀ z, K ((starRingEnd ℂ) z.1, (starRingEnd ℂ) z.2) = (starRingEnd ℂ) (K z)
  diff : DifferentiableOn ℂ K (strip δ)
  near : ∀ z ∈ strip δ, ‖K z - lapZ z‖ ≤ CZ * rr z ^ 2
  lower : ∀ p : ℝ × ℝ, c * lapR p ≤ (K (p.1, p.2)).re

/-! ### Separation of the principal alias -/

/-- The momentum `z / L`. -/
noncomputable def dv (L : ℕ) (z : ℂ × ℂ) : ℂ × ℂ := (z.1 / L, z.2 / L)

/-- The sum over the nonprincipal aliases. -/
noncomputable def SigZ (prof : SmoothL5Profile1D) (L : ℕ) (K : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  (1 / (L : ℂ) ^ 2) * ∑ l ∈ (box L).erase (0, 0), betaZ prof L (ali L z l) / K (ali L z l)

/-- The denominator after the separation of the principal alias: `K'(z) = L² K(z/L) / F(z)`. -/
noncomputable def FZ (prof : SmoothL5Profile1D) (L : ℕ) (K : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  betaZ prof L (dv L z) + (L : ℂ) ^ 2 * K (dv L z) * (1 + SigZ prof L K z)

/-- The box `|Re z_i| ≤ X`, `|Im z_i| ≤ Y`. -/
def Cell (X Y : ℝ) (z : ℂ × ℂ) : Prop := (|z.1.re| ≤ X ∧ |z.2.re| ≤ X) ∧ |z.1.im| ≤ Y ∧ |z.2.im| ≤ Y

lemma Cell.mono {X Y X' Y' : ℝ} {z : ℂ × ℂ} (h : Cell X Y z) (hX : X ≤ X') (hY : Y ≤ Y') : Cell X' Y' z :=
  ⟨⟨h.1.1.trans hX, h.1.2.trans hX⟩, h.2.1.trans hY, h.2.2.trans hY⟩

lemma ali_zero (L : ℕ) (z : ℂ × ℂ) : ali L z (0, 0) = dv L z := by simp [ali, dv]

lemma ali_im {L : ℕ} (z : ℂ × ℂ) (l : ℕ × ℕ) : (ali L z l).1.im = z.1.im / L ∧ (ali L z l).2.im = z.2.im / L := by
  constructor
  · rw [ali, show (z.1 + 2 * Real.pi * l.1) / L = (z.1 + ((2 * Real.pi * l.1 : ℝ) : ℂ)) / ((L : ℝ) : ℂ) by push_cast; ring,
      Complex.div_ofReal_im]
    simp
  · rw [ali, show (z.2 + 2 * Real.pi * l.2) / L = (z.2 + ((2 * Real.pi * l.2 : ℝ) : ℂ)) / ((L : ℝ) : ℂ) by push_cast; ring,
      Complex.div_ofReal_im]
    simp

lemma dv_im {L : ℕ} (z : ℂ × ℂ) : (dv L z).1.im = z.1.im / L ∧ (dv L z).2.im = z.2.im / L := by
  rw [← ali_zero]; exact ali_im z _

lemma ns_dv (L : ℕ) (z : ℂ × ℂ) : ns (dv L z) = ns z / (L : ℝ) ^ 2 := by
  simp only [ns, dv, norm_div, Complex.norm_natCast, div_pow]; ring

lemma mem_box_zero {L : ℕ} (hL : L ≠ 0) : ((0, 0) : ℕ × ℕ) ∈ box L := by
  simp [box, Nat.pos_of_ne_zero hL]

/-- The recursion with the principal alias separated. -/
lemma stepZ_eq {prof : SmoothL5Profile1D} {L : ℕ} (hL : L ≠ 0) {K : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (h : ∀ l ∈ box L, l ≠ (0, 0) → K (ali L z l) ≠ 0) :
    stepZ prof L K z = (L : ℂ) ^ 2 * K (dv L z) / FZ prof L K z := by
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  by_cases h0 : K (dv L z) = 0
  · rw [stepZ, ite_eq_left ⟨(0, 0), mem_box_zero hL, by rw [ali_zero, h0]⟩, h0, mul_zero, zero_div]
  · have h1 : ¬∃ l ∈ box L, K (ali L z l) = 0 := by
      rintro ⟨l, hl, h2⟩
      by_cases hl0 : l = (0, 0)
      · subst hl0; rw [ali_zero] at h2; exact h0 h2
      · exact h l hl hl0 h2
    have h2 : 1 + (1 / (L : ℂ) ^ 2) * ∑ l ∈ box L, betaZ prof L (ali L z l) / K (ali L z l) =
        FZ prof L K z / ((L : ℂ) ^ 2 * K (dv L z)) := by
      rw [← Finset.add_sum_erase _ _ (mem_box_zero hL), ali_zero, FZ, SigZ]
      field_simp; ring
    rw [stepZ, ite_eq_right h1, h2, inv_div]

/-! ### Large block sizes -/

/-- The lower bounds for the block size used in the estimates of one step. -/
structure Large (δ CZ c : ℝ) (L : ℕ) : Prop where
  ten : 10 ≤ L
  width : 1 / (10 * (L : ℝ)) ≤ δ / 8
  lip : (96 + 1024 * CZ) / (δ / 4) * (1 / (5 * (L : ℝ))) ≤ c * (7 / 20) * (1 / (4 * CZ))
  sum : 16 * CZ / c ≤ (L : ℝ) ^ 2
  near : 7424 * CZ ≤ (L : ℝ) ^ 2

lemma eventually_large {δ CZ c : ℝ} (hδ : 0 < δ) (hCZ : 0 < CZ) (hc : 0 < c) : ∀ᶠ L : ℕ in atTop, Large δ CZ c L := by
  have h1 : ∀ t : ℝ, ∀ᶠ L : ℕ in atTop, t ≤ L := fun t => tendsto_natCast_atTop_atTop.eventually_ge_atTop t
  have hpos : 0 < c * (7 / 20) * (1 / (4 * CZ)) := by positivity
  filter_upwards [eventually_ge_atTop 10, h1 (8 / (10 * δ)), h1 ((96 + 1024 * CZ) / (δ / 4) / 5 / (c * (7 / 20) * (1 / (4 * CZ)))),
    h1 (16 * CZ / c), h1 (7424 * CZ)] with L a1 a2 a3 a4 a5
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := by linarith
  have hsq : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  refine ⟨a1, ?_, ?_, a4.trans hsq, a5.trans hsq⟩
  · rw [div_le_iff₀ (by positivity)] at a2 ⊢
    nlinarith
  · rw [div_le_iff₀ hpos] at a3
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith

end BKer

end PCMMassGap
