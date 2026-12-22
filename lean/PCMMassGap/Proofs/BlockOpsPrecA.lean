-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsStep
public import PCMMassGap.Proofs.BlockOpsPi

/-!
# Block operators, step 1f: the precisions and the conditional means as kernels (`[SharpO4, Lemma 4.1]`)

The kernels of the symbols of step 1d. The symbol of `P_h` is `b(-z) K_{h+1}(L z) / K_h(z)`. The history bound comes from `h` applications of the
contraction to the pair of depths `(j, 0)`. Constants and affine functions are reproduced because the symbol of `P_h` vanishes to second order at the
nonzero aliases of zero.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

variable {prof : SmoothL5Profile1D}

/-- Reflection of the first coordinate. -/
def refl1 (f : BKer) : BKer :=
  ⟨fun x => f (-x.1, x.2), ((Equiv.neg ℤ).prodCongr (Equiv.refl ℤ)).summable_iff.2 f.summ⟩

lemma sym_refl1 (f : BKer) (p : ℝ × ℝ) : sym (refl1 f) p = sym f (-p.1, p.2) := by
  rw [sym_eq, sym_eq, ← ((Equiv.neg ℤ).prodCongr (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun x => ?_
  have h1 : refl1 f (((Equiv.neg ℤ).prodCongr (Equiv.refl ℤ)) x) = f x := by
    change f (- -x.1, x.2) = f x; rw [neg_neg]
  rw [h1]; congr 1
  simp only [chr, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.neg_apply, Equiv.refl_apply]
  congr 2; push_cast; ring

/-- The numerical constants of one step, at one block size. -/
structure Good (prof : SmoothL5Profile1D) (δ CZ c C4 : ℝ) (L : ℕ) : Prop where
  ten : 10 ≤ L
  big : C4 ≤ L
  inv : ∀ K, KClass δ CZ c K → KClass δ CZ c (stepZ prof L K)
  con : ∀ K K', KClass δ CZ c K → KClass δ CZ c K' → ∀ N : ℝ, 0 ≤ N → (∀ z ∈ strip δ, ‖K z - K' z‖ ≤ N * rr z ^ 2) →
    (∀ z ∈ strip δ, ‖stepZ prof L K z - stepZ prof L K' z‖ ≤ C4 / (L : ℝ) ^ 2 * N * rr z ^ 2) ∧
      ∀ z ∈ strip (δ / L), ‖ratZ prof L K z - ratZ prof L K' z‖ ≤ C4 * (L : ℝ) ^ 2 * N
  rat : ∀ K, KClass δ CZ c K → DifferentiableOn ℂ (ratZ prof L K) (strip (δ / L)) ∧
    ∀ z ∈ strip (δ / L), ‖ratZ prof L K z‖ ≤ C4 * (L : ℝ) ^ 2

namespace Good

variable {δ CZ c C4 : ℝ} {L : ℕ} (H : Good prof δ CZ c C4 L) (h0 : KClass δ CZ c lapZ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hCZ : 0 < CZ) (hc : 0 < c)
  (hC4 : 0 < C4)

include H h0 in
lemma cls (h : ℕ) : KClass δ CZ c (KZ prof L h) := by
  induction h with
  | zero => exact h0
  | succ h ih => exact H.inv _ ih

include H in
lemma L0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L from lt_of_lt_of_le (by norm_num) H.ten)

include H in
lemma Lne : L ≠ 0 := by have := H.ten; omega

include H h0 hCZ hC4 in
/-- The history bound of the symbols. -/
lemma hist (h j : ℕ) : ∀ z ∈ strip δ, ‖KZ prof L (j + h) z - KZ prof L h z‖ ≤ CZ * (1 / (L : ℝ)) ^ h * rr z ^ 2 := by
  have hL0 := H.L0
  induction h with
  | zero =>
    intro z hz
    rw [pow_zero, mul_one]
    exact (H.cls h0 (j + 0)).near z hz
  | succ h ih =>
    intro z hz
    refine ((H.con _ _ (H.cls h0 (j + h)) (H.cls h0 h) (CZ * (1 / (L : ℝ)) ^ h) (by positivity) ih).1 z hz).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : C4 / (L : ℝ) ^ 2 ≤ 1 / L := by
      rw [div_le_div_iff₀ (by positivity) hL0]; nlinarith [H.big]
    calc _ ≤ 1 / (L : ℝ) * (CZ * (1 / (L : ℝ)) ^ h) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by rw [pow_succ]; ring

omit H in
lemma class_neg_conj {K : ℂ × ℂ → ℂ} (hK : KClass δ CZ c K) (z : ℂ × ℂ) :
    K (-(starRingEnd ℂ) z.1, -(starRingEnd ℂ) z.2) = (starRingEnd ℂ) (K z) := by
  rw [← hK.conj, ← hK.even1 ((starRingEnd ℂ) z.1, (starRingEnd ℂ) z.2), ← hK.even2 (-(starRingEnd ℂ) z.1, (starRingEnd ℂ) z.2)]

include H in
lemma rat_neg_conj {K : ℂ × ℂ → ℂ} (hK : KClass δ CZ c K) (z : ℂ × ℂ) :
    ratZ prof L K (-(starRingEnd ℂ) z.1, -(starRingEnd ℂ) z.2) = (starRingEnd ℂ) (ratZ prof L K z) := by
  have h1 := class_neg_conj hK z
  have h2 := class_neg_conj (H.inv _ hK) (L * z.1, L * z.2)
  have h3 : ((L : ℂ) * -(starRingEnd ℂ) z.1, (L : ℂ) * -(starRingEnd ℂ) z.2) =
      (-(starRingEnd ℂ) ((L : ℂ) * z.1), -(starRingEnd ℂ) ((L : ℂ) * z.2)) := by
    simp
  have h4 : betaZ prof L (-(starRingEnd ℂ) z.1, -(starRingEnd ℂ) z.2) = (starRingEnd ℂ) (betaZ prof L z) := by
    simp only [betaZ, bZ_neg, bZ_conj, map_mul, map_pow]
  simp only [ratZ, h1, h3, h2, h4, map_eq_zero]
  split_ifs <;> simp

include H in
lemma rat_per {K : ℂ × ℂ → ℂ} (hK : KClass δ CZ c K) :
    (∀ z, ratZ prof L K (z.1 + 2 * Real.pi, z.2) = ratZ prof L K z) ∧ ∀ z, ratZ prof L K (z.1, z.2 + 2 * Real.pi) = ratZ prof L K z := by
  have hS := H.inv _ hK
  constructor
  · intro z
    have h := per_int hS.per1 hS.per2 L 0 (L * z.1, L * z.2)
    have e : ((L : ℂ) * z.1 + 2 * Real.pi * (L : ℤ), (L : ℂ) * z.2 + 2 * Real.pi * (0 : ℤ)) = ((L : ℂ) * (z.1 + 2 * Real.pi), (L : ℂ) * z.2) := by
      ext <;> push_cast <;> ring
    rw [e] at h
    simp only [ratZ, hK.per1, betaZ_per1, h]
  · intro z
    have h := per_int hS.per1 hS.per2 0 L (L * z.1, L * z.2)
    have e : ((L : ℂ) * z.1 + 2 * Real.pi * (0 : ℤ), (L : ℂ) * z.2 + 2 * Real.pi * (L : ℤ)) = ((L : ℂ) * z.1, (L : ℂ) * (z.2 + 2 * Real.pi)) := by
      ext <;> push_cast <;> ring
    rw [e] at h
    simp only [ratZ, hK.per2, betaZ_per2, h]

include H in
/-- `K_h (z) ratZ (z) = K_{h+1} (L z)`. -/
lemma K_mul_rat {K : ℂ × ℂ → ℂ} (z : ℂ × ℂ) : K z * ratZ prof L K z = stepZ prof L K (L * z.1, L * z.2) := by
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast H.Lne
  by_cases h : K z = 0
  · have h1 : ∃ l ∈ box L, K (ali L ((L : ℂ) * z.1, (L : ℂ) * z.2) l) = 0 := by
      refine ⟨(0, 0), mem_box_zero H.Lne, ?_⟩
      rw [ali_zero, dv]; simpa [mul_div_cancel_left₀ _ hLc] using h
    rw [h, zero_mul, stepZ, ite_eq_left h1]
  · rw [ratZ, ite_eq_right h, mul_div_cancel₀ _ h]

/-! ### Real momenta -/

omit H in
include hc in
lemma K_real {K : ℂ × ℂ → ℂ} (hK : KClass δ CZ c K) (p : ℝ × ℝ) : ∃ k : ℝ, K ((p.1 : ℂ), (p.2 : ℂ)) = k ∧ c * lapR p ≤ k ∧ 0 ≤ k := by
  have h1 := hK.conj ((p.1 : ℂ), (p.2 : ℂ))
  simp only [Complex.conj_ofReal] at h1
  have h2 := Complex.conj_eq_iff_im.1 h1.symm
  refine ⟨(K ((p.1 : ℂ), (p.2 : ℂ))).re, Complex.ext (by simp) (by simp [h2]), hK.lower p, ?_⟩
  exact (mul_nonneg hc.le (lapR_nonneg p)).trans (hK.lower p)

omit H in
lemma lapR_eq_zero {p : ℝ × ℝ} (h : lapR p = 0) : ∃ k1 k2 : ℤ, p.1 = 2 * Real.pi * k1 ∧ p.2 = 2 * Real.pi * k2 := by
  have h1 := Real.cos_le_one p.1
  have h2 := Real.cos_le_one p.2
  unfold lapR at h
  obtain ⟨k1, hk1⟩ := (Real.cos_eq_one_iff p.1).1 (by linarith)
  obtain ⟨k2, hk2⟩ := (Real.cos_eq_one_iff p.2).1 (by linarith)
  exact ⟨k1, k2, by rw [← hk1]; ring, by rw [← hk2]; ring⟩

omit H in
include hc hδ in
/-- The zeros of the precision at real momenta are the periods. -/
lemma K_zero_iff {K : ℂ × ℂ → ℂ} (hK : KClass δ CZ c K) (p : ℝ × ℝ) : K ((p.1 : ℂ), (p.2 : ℂ)) = 0 ↔ lapR p = 0 := by
  obtain ⟨k, hk, h1, _⟩ := K_real hc hK p
  constructor
  · intro h
    rw [hk, Complex.ofReal_eq_zero] at h
    rw [h] at h1
    have := lapR_nonneg p
    nlinarith
  · intro h
    have h2 := hK.near ((p.1 : ℂ), (p.2 : ℂ)) ⟨by simpa using hδ, by simpa using hδ⟩
    rw [lapZ_ofReal, rr_ofReal, h] at h2
    simpa using h2

include H hc hδ in
/-- `I - Q P = K'` at real momenta, in terms of the symbols. -/
lemma QP_sym {K : ℂ × ℂ → ℂ} (hK : KClass δ CZ c K) (p : ℝ × ℝ) :
    1 - (1 / (L : ℂ) ^ 2) * ∑ l ∈ box L, betaZ prof L (ali L ((p.1 : ℂ), (p.2 : ℂ)) l) * ratZ prof L K (ali L ((p.1 : ℂ), (p.2 : ℂ)) l) =
      stepZ prof L K ((p.1 : ℂ), (p.2 : ℂ)) := by
  have hL0 := H.L0
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast H.Lne
  have hS := H.inv _ hK
  let P : ℕ × ℕ → ℝ × ℝ := fun l => ((p.1 + 2 * Real.pi * l.1) / L, (p.2 + 2 * Real.pi * l.2) / L)
  have eP : ∀ l, ali L ((p.1 : ℂ), (p.2 : ℂ)) l = (((P l).1 : ℂ), ((P l).2 : ℂ)) := fun l => by simp [ali, P]
  -- the step at the aliases
  have hst : ∀ l, stepZ prof L K ((L : ℂ) * (ali L ((p.1 : ℂ), (p.2 : ℂ)) l).1, (L : ℂ) * (ali L ((p.1 : ℂ), (p.2 : ℂ)) l).2) =
      stepZ prof L K ((p.1 : ℂ), (p.2 : ℂ)) := fun l => by
    have h := per_int hS.per1 hS.per2 l.1 l.2 ((p.1 : ℂ), (p.2 : ℂ))
    rw [← h]; congr 1
    ext <;> simp only [ali] <;> push_cast <;> field_simp
  by_cases hz : ∃ l ∈ box L, K (ali L ((p.1 : ℂ), (p.2 : ℂ)) l) = 0
  · obtain ⟨l0, hl0, h0⟩ := hz
    have hs0 : stepZ prof L K ((p.1 : ℂ), (p.2 : ℂ)) = 0 := by rw [stepZ, ite_eq_left ⟨l0, hl0, h0⟩]
    have hu : ∀ l ∈ box L, K (ali L ((p.1 : ℂ), (p.2 : ℂ)) l) = 0 → l = l0 := fun l hl h => by
      rw [eP] at h h0
      obtain ⟨a1, a2, ha1, ha2⟩ := lapR_eq_zero ((K_zero_iff hδ hc hK (P l)).1 h)
      obtain ⟨b1, b2, hb1, hb2⟩ := lapR_eq_zero ((K_zero_iff hδ hc hK (P l0)).1 h0)
      simp only [box, Finset.mem_product, Finset.mem_range] at hl hl0
      have key : ∀ (t : ℝ) (i j : ℕ) (a b : ℤ), i < L → j < L → (t + 2 * Real.pi * i) / L = 2 * Real.pi * a →
          (t + 2 * Real.pi * j) / L = 2 * Real.pi * b → i = j := fun t i j a b hi hj h1 h2 => by
        rw [div_eq_iff hL0.ne'] at h1 h2
        have h3 : 2 * Real.pi * ((i : ℝ) - j) = 2 * Real.pi * (L * ((a : ℝ) - b)) := by linarith
        have h4 : (i : ℝ) - j = L * ((a : ℝ) - b) := mul_left_cancel₀ (by positivity) h3
        have h5 : (i : ℤ) - j = L * (a - b) := by exact_mod_cast h4
        have h6 := Int.eq_zero_of_abs_lt_dvd ⟨a - b, h5⟩ (by rw [abs_lt]; constructor <;> omega)
        omega
      exact Prod.ext (key p.1 _ _ a1 b1 hl.1 hl0.1 ha1 hb1) (key p.2 _ _ a2 b2 hl.2 hl0.2 ha2 hb2)
    have hβ : betaZ prof L (ali L ((p.1 : ℂ), (p.2 : ℂ)) l0) = 1 := by
      rw [eP] at h0 ⊢
      obtain ⟨b1, b2, hb1, hb2⟩ := lapR_eq_zero ((K_zero_iff hδ hc hK (P l0)).1 h0)
      have h := per_int (betaZ_per1 (prof := prof) (L := L)) betaZ_per2 b1 b2 (0, 0)
      have e : (((P l0).1 : ℂ), ((P l0).2 : ℂ)) = ((0 : ℂ) + 2 * Real.pi * b1, (0 : ℂ) + 2 * Real.pi * b2) := by
        rw [hb1, hb2]; ext <;> push_cast <;> ring
      rw [e, h, betaZ, bZ_zero H.ten]; norm_num
    rw [Finset.sum_eq_single l0, hs0, hβ, ratZ, ite_eq_left h0, hβ]
    · field_simp; ring
    · intro l hl hne
      have h1 : K (ali L ((p.1 : ℂ), (p.2 : ℂ)) l) ≠ 0 := fun h => hne (hu l hl h)
      rw [ratZ, ite_eq_right h1, hst, hs0, zero_div, mul_zero]
    · intro h; exact absurd hl0 h
  · have hne : ∀ l ∈ box L, K (ali L ((p.1 : ℂ), (p.2 : ℂ)) l) ≠ 0 := fun l hl h => hz ⟨l, hl, h⟩
    have h1 : ∀ l ∈ box L, betaZ prof L (ali L ((p.1 : ℂ), (p.2 : ℂ)) l) * ratZ prof L K (ali L ((p.1 : ℂ), (p.2 : ℂ)) l) =
        betaZ prof L (ali L ((p.1 : ℂ), (p.2 : ℂ)) l) / K (ali L ((p.1 : ℂ), (p.2 : ℂ)) l) * stepZ prof L K ((p.1 : ℂ), (p.2 : ℂ)) := fun l hl => by
      rw [ratZ, ite_eq_right (hne l hl), hst]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    have h2 : ∀ l : ℕ × ℕ, ∃ t : ℝ, betaZ prof L (ali L ((p.1 : ℂ), (p.2 : ℂ)) l) / K (ali L ((p.1 : ℂ), (p.2 : ℂ)) l) = t ∧ 0 ≤ t := fun l => by
      obtain ⟨a, ha, ha0⟩ := Ctx.beta_real (prof := prof) (L := L) (P l)
      obtain ⟨b, hb, _, hb0⟩ := K_real hc hK (P l)
      exact ⟨a / b, by rw [eP, ha, hb]; push_cast; rfl, by positivity⟩
    choose t ht ht0 using h2
    have h3 : 0 ≤ ∑ l ∈ box L, t l := Finset.sum_nonneg fun l _ => ht0 l
    have h4 : (1 : ℂ) + (1 / (L : ℂ) ^ 2) * ∑ l ∈ box L, betaZ prof L (ali L ((p.1 : ℂ), (p.2 : ℂ)) l) / K (ali L ((p.1 : ℂ), (p.2 : ℂ)) l) ≠ 0 := by
      simp only [ht]
      have h5 : (1 : ℝ) + 1 / (L : ℝ) ^ 2 * ∑ l ∈ box L, t l ≠ 0 := by positivity
      intro h6
      refine h5 (Complex.ofReal_injective ?_)
      rw [Complex.ofReal_zero, ← h6]; push_cast; rfl
    have h5 : stepZ prof L K ((p.1 : ℂ), (p.2 : ℂ)) =
        (1 + (1 / (L : ℂ) ^ 2) * ∑ l ∈ box L, betaZ prof L (ali L ((p.1 : ℂ), (p.2 : ℂ)) l) / K (ali L ((p.1 : ℂ), (p.2 : ℂ)) l))⁻¹ := by
      rw [stepZ, ite_eq_right hz]
    rw [h5, ← mul_assoc]
    generalize (1 / (L : ℂ) ^ 2) * ∑ l ∈ box L, betaZ prof L (ali L ((p.1 : ℂ), (p.2 : ℂ)) l) / K (ali L ((p.1 : ℂ), (p.2 : ℂ)) l) = T at h4 ⊢
    field_simp; ring

end Good

end BKer

end PCMMassGap
