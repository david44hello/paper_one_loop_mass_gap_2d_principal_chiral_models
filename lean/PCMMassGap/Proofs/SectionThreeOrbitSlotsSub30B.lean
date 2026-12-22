-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitSlotsDef30B
public import PCMMassGap.Proofs.SectionThreeOrbitLists30B
public import PCMMassGap.Proofs.SectionThreeCommon30B
import Mathlib

/-!
# Section 3, the canonical orbit: substitution in a color list

`v1.tex` lines 1190-1225, `[SharpO4, Lemma B.1]`. The substituted list `slt_col fam h c` is the value of a color list with the
coefficients `slc_sub` (`slc_value`). They are a polynomial of degree `n ≤ 6` in the kernel. The kernels `P_h + t (P_(h+1) - P_h)` satisfy
`[SharpO4, (B.5)]` for `|t| ≤ const L^(h-2)` (`slc_b5`), so interpolation in `t` gives the change between the depths `h` and `h + 1`
(`slc_interp`, `slc_sub_interp`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Interpolation -/

lemma slc_poly (p : Polynomial ℝ) (s₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ s₀ → |p.eval s - p.eval 0| ≤ C * s := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := s₀)).exists_bound_of_continuousOn
    (f := fun s => p.divX.eval s) p.divX.continuous.continuousOn
  refine ⟨|C|, abs_nonneg _, fun s hs hs' => ?_⟩
  have h1 : p.eval s = p.divX.eval s * s + p.coeff 0 := by
    conv_lhs => rw [← Polynomial.divX_mul_X_add p]
    simp
  have h2 : p.eval s - p.eval 0 = p.divX.eval s * s := by
    rw [h1, ← Polynomial.coeff_zero_eq_eval_zero]; ring
  rw [h2, abs_mul, abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_right ((hC s ⟨hs, hs'⟩).trans (le_abs_self C)) hs

/-- Change of a product of at most six affine functions between `0` and `1`, from its values at the seven points `j / s`. -/
lemma slc_interp (s₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∃ w : Fin 7 → ℝ, (∀ j, |w j| ≤ C * s) ∧
    ∀ n : ℕ, n ≤ 6 → ∀ a b : Fin n → ℝ,
      ∏ i, (a i + b i) - ∏ i, a i = ∑ j : Fin 7, w j * ∏ i, (a i + (j : ℕ) / s * b i) := by
  classical
  let v : Fin 7 → ℝ := fun j => ((j : ℕ) : ℝ)
  have hv : Set.InjOn v (Finset.univ : Finset (Fin 7)) := fun i _ j _ hij => Fin.ext (Nat.cast_injective hij)
  let ℓ : Fin 7 → Polynomial ℝ := fun j => Lagrange.basis Finset.univ v j
  choose C hC0 hC using fun j => slc_poly (ℓ j) s₀
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hC0 j, fun s hs hs' =>
    ⟨fun j => (ℓ j).eval s - (ℓ j).eval 0, fun j => (hC j s hs.le hs').trans ?_, fun n hn a b => ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ j)) hs.le
  · let q : Polynomial ℝ := ∏ i, (Polynomial.C (b i / s) * Polynomial.X + Polynomial.C (a i))
    have hq : ∀ x : ℝ, q.eval x = ∏ i, (a i + x / s * b i) := fun x => by
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    have hdeg : q.degree < (Finset.univ : Finset (Fin 7)).card := by
      have h1 : q.degree ≤ ∑ _i : Fin n, (1 : WithBot ℕ) :=
        (Polynomial.degree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => Polynomial.degree_linear_le)
      refine h1.trans_lt ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast (show n < 7 by omega)
    have hL := Lagrange.eq_interpolate hv hdeg
    have he : ∀ x : ℝ, q.eval x = ∑ j, q.eval (v j) * (ℓ j).eval x := fun x => by
      conv_lhs => rw [hL]
      rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun j _ => by rw [Polynomial.eval_mul, Polynomial.eval_C]
    have h1 : q.eval s = ∏ i, (a i + b i) := by
      rw [hq]; exact Finset.prod_congr rfl fun i _ => by rw [div_self hs.ne', one_mul]
    have h0 : q.eval 0 = ∏ i, a i := by
      rw [hq]; exact Finset.prod_congr rfl fun i _ => by rw [zero_div, zero_mul, add_zero]
    rw [← h1, ← h0, he s, he 0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hq (v j)]; ring

/-! ### 2. Kernels between two depths -/

/-- The kernels on the line through `P₀` and `P₁`. -/
def slc_lin (P₀ P₁ : LatticeSite → LatticeSite → ℝ) (t : ℝ) (x z : LatticeSite) : ℝ := P₀ x z + t * (P₁ x z - P₀ x z)

lemma slc_dist {L : ℕ} (hL : 1 ≤ L) (x δ z : LatticeSite) (hδ : |(δ.1 : ℝ)| + |(δ.2 : ℝ)| ≤ 2) :
    siteDistToCoarse L x z ≤ siteDistToCoarse L (x.1 + δ.1, x.2 + δ.2) z + 2 := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have h : ∀ a d y : ℤ, |((a : ℝ) - blockCenterOffset L) / L - y| ≤
      |(((a + d : ℤ) : ℝ) - blockCenterOffset L) / L - y| + |(d : ℝ)| := fun a d y => by
    have h1 : ((a : ℝ) - blockCenterOffset L) / L - y =
        ((((a + d : ℤ) : ℝ) - blockCenterOffset L) / L - y) + -((d : ℝ) / L) := by push_cast; ring
    rw [h1]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_neg, abs_div, abs_of_pos hL0]
    exact div_le_self (abs_nonneg _) hLr
  unfold siteDistToCoarse
  linarith [h x.1 δ.1 z.1, h x.2 δ.2 z.2]

lemma slc_shift {L : ℕ} (hL : 1 ≤ L) {m H : ℝ} (hm : 0 ≤ m) {g : LatticeSite → LatticeSite → ℝ}
    (hg : ∀ x, ∀ S : Finset LatticeSite, ∑ z ∈ S, |g x z| * Real.exp (m * siteDistToCoarse L x z) ≤ H)
    (x δ : LatticeSite) (hδ : |(δ.1 : ℝ)| + |(δ.2 : ℝ)| ≤ 2) (S : Finset LatticeSite) :
    ∑ z ∈ S, |g (x.1 + δ.1, x.2 + δ.2) z| * Real.exp (m * siteDistToCoarse L x z) ≤ Real.exp (2 * m) * H := by
  refine le_trans (Finset.sum_le_sum fun z _ => ?_)
    ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left (hg (x.1 + δ.1, x.2 + δ.2) S) (Real.exp_pos (2 * m)).le))
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left (slc_dist hL x δ z hδ) hm]

/-- The kernels on the line satisfy `[SharpO4, (B.5)]` for small `t`. -/
lemma slc_b5 {L : ℕ} (hL : 1 ≤ L) {m H K₁ K₂ t : ℝ} (hm : 0 ≤ m) {P₀ P₁ : LatticeSite → LatticeSite → ℝ}
    (h0 : SatisfiesAppB5 L m K₁ K₂ P₀)
    (hg : ∀ x, ∀ S : Finset LatticeSite, ∑ z ∈ S, |P₁ x z - P₀ x z| * Real.exp (m * siteDistToCoarse L x z) ≤ H)
    (ht : |t| * (4 * Real.exp (2 * m) * H) ≤ 1 / (L : ℝ) ^ 2) :
    SatisfiesAppB5 L m (K₁ + 1) (K₂ + 1) (slc_lin P₀ P₁ t) := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hH : 0 ≤ H := by simpa using hg 0 ∅
  let g : LatticeSite → LatticeSite → ℝ := fun x z => P₁ x z - P₀ x z
  have hsh := slc_shift hL hm (g := g) hg
  have hL2 : 1 / (L : ℝ) ^ 2 ≤ 1 / L := by
    refine one_div_le_one_div_of_le hL0 ?_
    nlinarith
  have hstep : ∀ δ ∈ ({(1, 0), (0, 1)} : Finset LatticeSite), |(δ.1 : ℝ)| + |(δ.2 : ℝ)| ≤ 1 := fun δ hδ => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hδ
    rcases hδ with rfl | rfl <;> simp
  have hzero : ∀ (x : LatticeSite) (S : Finset LatticeSite),
      ∑ z ∈ S, |g x z| * Real.exp (m * siteDistToCoarse L x z) ≤ Real.exp (2 * m) * H := fun x S => by
    simpa using hsh x (0, 0) (by simp) S
  have hE : 0 ≤ Real.exp (2 * m) * H := mul_nonneg (Real.exp_pos _).le hH
  constructor
  · intro x δ hδ S
    have hd := hstep δ hδ
    have h1 := h0.1 x δ hδ S
    have h2 := hsh x δ (by linarith) S
    have h3 := hzero x S
    calc _ ≤ ∑ z ∈ S, (|P₀ (x.1 + δ.1, x.2 + δ.2) z - P₀ x z| * Real.exp (m * siteDistToCoarse L x z) +
          |t| * (|g (x.1 + δ.1, x.2 + δ.2) z| * Real.exp (m * siteDistToCoarse L x z)) +
          |t| * (|g x z| * Real.exp (m * siteDistToCoarse L x z))) := by
          refine Finset.sum_le_sum fun z _ => ?_
          have h : |slc_lin P₀ P₁ t (x.1 + δ.1, x.2 + δ.2) z - slc_lin P₀ P₁ t x z| ≤
              |P₀ (x.1 + δ.1, x.2 + δ.2) z - P₀ x z| + |t| * |g (x.1 + δ.1, x.2 + δ.2) z| + |t| * |g x z| := by
            have e : slc_lin P₀ P₁ t (x.1 + δ.1, x.2 + δ.2) z - slc_lin P₀ P₁ t x z =
                (P₀ (x.1 + δ.1, x.2 + δ.2) z - P₀ x z) + t * g (x.1 + δ.1, x.2 + δ.2) z + -(t * g x z) := by
              unfold slc_lin; ring
            rw [e, ← abs_mul, ← abs_mul, ← abs_neg (t * g x z)]
            exact abs_add_three _ _ _
          refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans (le_of_eq ?_)
          ring
      _ ≤ K₁ / L + |t| * (Real.exp (2 * m) * H) + |t| * (Real.exp (2 * m) * H) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          exact add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
      _ ≤ (K₁ + 1) / L := by
          have := mul_nonneg (abs_nonneg t) hE
          rw [add_div]; linarith
  · intro x δ₁ hδ₁ δ₂ hδ₂ S
    have hd₁ := hstep δ₁ hδ₁
    have hd₂ := hstep δ₂ hδ₂
    have h1 := h0.2 x δ₁ hδ₁ δ₂ hδ₂ S
    have h2 := hsh x δ₁ (by linarith) S
    have h3 := hsh x δ₂ (by linarith) S
    have h4 := hzero x S
    have h5 := hsh x (δ₁.1 + δ₂.1, δ₁.2 + δ₂.2) (by
      push_cast
      linarith [abs_add_le (δ₁.1 : ℝ) δ₂.1, abs_add_le (δ₁.2 : ℝ) δ₂.2]) S
    simp only [← add_assoc] at h5
    calc _ ≤ ∑ z ∈ S, (|(P₀ (x.1 + δ₁.1 + δ₂.1, x.2 + δ₁.2 + δ₂.2) z - P₀ (x.1 + δ₁.1, x.2 + δ₁.2) z) -
              (P₀ (x.1 + δ₂.1, x.2 + δ₂.2) z - P₀ x z)| * Real.exp (m * siteDistToCoarse L x z) +
          |t| * (|g (x.1 + δ₁.1 + δ₂.1, x.2 + δ₁.2 + δ₂.2) z| * Real.exp (m * siteDistToCoarse L x z)) +
          |t| * (|g (x.1 + δ₁.1, x.2 + δ₁.2) z| * Real.exp (m * siteDistToCoarse L x z)) +
          |t| * (|g (x.1 + δ₂.1, x.2 + δ₂.2) z| * Real.exp (m * siteDistToCoarse L x z)) +
          |t| * (|g x z| * Real.exp (m * siteDistToCoarse L x z))) := by
          refine Finset.sum_le_sum fun z _ => ?_
          generalize hu : (x.1 + δ₁.1 + δ₂.1, x.2 + δ₁.2 + δ₂.2) = u
          generalize hu₁ : (x.1 + δ₁.1, x.2 + δ₁.2) = u₁
          generalize hu₂ : (x.1 + δ₂.1, x.2 + δ₂.2) = u₂
          have h : |(slc_lin P₀ P₁ t u z - slc_lin P₀ P₁ t u₁ z) - (slc_lin P₀ P₁ t u₂ z - slc_lin P₀ P₁ t x z)| ≤
              |(P₀ u z - P₀ u₁ z) - (P₀ u₂ z - P₀ x z)| + |t| * |g u z| + |t| * |g u₁ z| + |t| * |g u₂ z| +
                |t| * |g x z| := by
            have e : (slc_lin P₀ P₁ t u z - slc_lin P₀ P₁ t u₁ z) - (slc_lin P₀ P₁ t u₂ z - slc_lin P₀ P₁ t x z) =
                ((P₀ u z - P₀ u₁ z) - (P₀ u₂ z - P₀ x z)) + t * g u z + -(t * g u₁ z) + -(t * g u₂ z) + t * g x z := by
              unfold slc_lin; ring
            rw [e]
            simp only [← abs_mul]
            rw [← abs_neg (t * g u₁ z), ← abs_neg (t * g u₂ z)]
            refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
            refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
            exact abs_add_three _ _ _
          refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans (le_of_eq ?_)
          ring
      _ ≤ K₂ / (L : ℝ) ^ 2 + |t| * (Real.exp (2 * m) * H) + |t| * (Real.exp (2 * m) * H) +
            |t| * (Real.exp (2 * m) * H) + |t| * (Real.exp (2 * m) * H) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          have ht0 := abs_nonneg t
          exact add_le_add (add_le_add (add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h5 ht0))
            (mul_le_mul_of_nonneg_left h2 ht0)) (mul_le_mul_of_nonneg_left h3 ht0)) (mul_le_mul_of_nonneg_left h4 ht0)
      _ ≤ (K₂ + 1) / (L : ℝ) ^ 2 := by
          rw [add_div]; linarith

/-! ### 3. The substitution in a color list -/

section Sub

variable {M : PCMGroupRep} {n L : ℕ} {σ θ : ℝ} {P : LatticeSite → LatticeSite → ℝ}

/-- One color multi-index of a list. -/
def slc_slice (c : ColorList M n σ) (a : Fin n → Fin M.dim) : FullPathCoeffSpace n σ :=
  ⟨fun r => c.coeff (a, r), c.summable.comp_injective (Prod.mk_right_injective a)⟩

/-- Coefficients of the substituted color list. -/
noncomputable def slc_sub (L : ℕ) (P : LatticeSite → LatticeSite → ℝ) (c : ColorList M n σ)
    (p : (Fin n → Fin M.dim) × (Fin n → LatticeSite)) : ℝ :=
  fullHigherSubstCoeff L n P (0, 0) (fun _ => slc_slice c p.1) p.2

/-- The substitution with the kernel `P` converges and contracts by `θ`. -/
structure SlcOp (L n : ℕ) (σ θ : ℝ) (P : LatticeSite → LatticeSite → ℝ) : Prop where
  summ : ∀ o ∈ blockAnchorSites L (0, 0), ∀ (c : FullPathCoeffSpace n σ) (u : Fin n → LatticeSite),
    Summable fun r => |c.coeff r * higherSubstKernel n P (0, 0) o r u|
  bd : ∀ (c : FullPathCoeffSpace n σ) (S : Finset (Fin n → LatticeSite)),
    ∑ u ∈ S, |fullHigherSubstCoeff L n P (0, 0) (fun _ => c) u| * pathWeight σ (pathParam u) ≤ θ * weightedL1Norm c

lemma slc_norm_slices (c : ColorList M n σ) : ∑ a, weightedL1Norm (slc_slice c a) = weightedL1Norm c := by
  unfold weightedL1Norm
  rw [c.summable.tsum_prod, tsum_fintype]; rfl

lemma SlcOp.color (H : SlcOp L n σ θ P) (c : ColorList M n σ) (S : Finset ((Fin n → Fin M.dim) × (Fin n → LatticeSite))) :
    ∑ p ∈ S, |slc_sub L P c p| * pathWeight σ (pathParam p.2) ≤ θ * weightedL1Norm c := by
  classical
  have hsub : S ⊆ (Finset.univ : Finset (Fin n → Fin M.dim)) ×ˢ S.image Prod.snd := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
    mul_nonneg (abs_nonneg _) (pathWeight_pathParam_pos σ p.2).le).trans ?_
  rw [Finset.sum_product, ← slc_norm_slices c, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => H.bd (slc_slice c a) _

lemma SlcOp.sub (H : SlcOp L n σ θ P) (c c' : ColorList M n σ) (p : (Fin n → Fin M.dim) × (Fin n → LatticeSite)) :
    slc_sub L P (c - c') p = slc_sub L P c p - slc_sub L P c' p := by
  unfold slc_sub fullHigherSubstCoeff
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun o ho => ?_
  rw [← (H.summ o ho (slc_slice c p.1) p.2).of_abs.tsum_sub (H.summ o ho (slc_slice c' p.1) p.2).of_abs]
  refine tsum_congr fun r => ?_
  change (c.coeff (p.1, r) + -c'.coeff (p.1, r)) * _ = c.coeff (p.1, r) * _ - c'.coeff (p.1, r) * _
  ring

/-- Change of the substituted list along the line of kernels. -/
lemma slc_sub_interp {P₀ P₁ : LatticeSite → LatticeSite → ℝ} {θ₀ θ₁ s : ℝ} (hn : n ≤ 6) (H₀ : SlcOp L n σ θ₀ P₀)
    (H₁ : SlcOp L n σ θ₁ P₁) (Ht : ∀ j : Fin 7, SlcOp L n σ θ (slc_lin P₀ P₁ ((j : ℕ) / s))) {w : Fin 7 → ℝ}
    (hw : ∀ n : ℕ, n ≤ 6 → ∀ a b : Fin n → ℝ,
      ∏ i, (a i + b i) - ∏ i, a i = ∑ j : Fin 7, w j * ∏ i, (a i + (j : ℕ) / s * b i))
    (c : ColorList M n σ) (p : (Fin n → Fin M.dim) × (Fin n → LatticeSite)) :
    slc_sub L P₁ c p - slc_sub L P₀ c p = ∑ j : Fin 7, w j * slc_sub L (slc_lin P₀ P₁ ((j : ℕ) / s)) c p := by
  unfold slc_sub fullHigherSubstCoeff
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun o ho => ?_
  have h1 := (H₁.summ o ho (slc_slice c p.1) p.2).of_abs.hasSum.sub (H₀.summ o ho (slc_slice c p.1) p.2).of_abs.hasSum
  have h2 := hasSum_sum (s := (Finset.univ : Finset (Fin 7))) fun j _ =>
    ((Ht j).summ o ho (slc_slice c p.1) p.2).of_abs.hasSum.mul_left (w j)
  refine h1.unique ?_
  convert h2 using 2 with r
  have h3 := hw n hn (fun i => substKerDiff P₀ o (r i) (0 + (p.2 i).1, 0 + (p.2 i).2))
    fun i => substKerDiff P₁ o (r i) (0 + (p.2 i).1, 0 + (p.2 i).2) - substKerDiff P₀ o (r i) (0 + (p.2 i).1, 0 + (p.2 i).2)
  have h4 : higherSubstKernel n P₁ (0, 0) o r p.2 - higherSubstKernel n P₀ (0, 0) o r p.2 =
      ∑ j : Fin 7, w j * higherSubstKernel n (slc_lin P₀ P₁ ((j : ℕ) / s)) (0, 0) o r p.2 := by
    unfold higherSubstKernel
    refine Eq.trans ?_ (h3.trans (Finset.sum_congr rfl fun j _ => ?_))
    · congr 1
      exact Finset.prod_congr rfl fun i _ => by ring
    · congr 1
      exact Finset.prod_congr rfl fun i _ => by unfold substKerDiff slc_lin; ring
  rw [← mul_sub, h4, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A list with given coefficients. -/
def slc_mk {e : (Fin n → Fin M.dim) × (Fin n → LatticeSite) → ℝ} {N : ℝ}
    (he : ∀ S, ∑ p ∈ S, |e p| * pathWeight σ (pathParam p.2) ≤ N) : ColorList M n σ :=
  ⟨e, summable_of_sum_le (fun p => mul_nonneg (abs_nonneg _) (pathWeight_pathParam_pos σ p.2).le) he⟩

end Sub

/-! ### 4. The value of the substituted list -/

section Value

lemma slc_prod {X : Type} : ∀ {n : ℕ} (f : Fin n → X → ℝ), (∀ i, Summable fun x => |f i x|) →
    (Summable fun x : Fin n → X => |∏ i, f i (x i)|) ∧ ∑' x : Fin n → X, ∏ i, f i (x i) = ∏ i, ∑' x, f i x := by
  intro n
  induction n with
  | zero => exact fun f _ => ⟨(hasSum_fintype _).summable, by rw [tsum_fintype]; simp⟩
  | succ n ih =>
    intro f hf
    obtain ⟨h1, h2⟩ := ih (fun i => f i.succ) fun i => hf i.succ
    have h3 : Summable fun p : X × (Fin n → X) => |f 0 p.1| * |∏ i, f i.succ (p.2 i)| :=
      (hf 0).mul_of_nonneg h1 (fun _ => abs_nonneg _) fun _ => abs_nonneg _
    have he : ∀ p : X × (Fin n → X), ∏ i, f i (Fin.consEquiv (fun _ => X) p i) = f 0 p.1 * ∏ i, f i.succ (p.2 i) := fun p => by
      rw [Fin.prod_univ_succ]; rfl
    constructor
    · refine ((Fin.consEquiv fun _ : Fin (n + 1) => X).summable_iff).mp (h3.congr fun p => ?_)
      rw [Function.comp_apply, he, abs_mul]
    · rw [← (Fin.consEquiv fun _ : Fin (n + 1) => X).tsum_eq, Fin.prod_univ_succ, ← h2]
      simp only [he]
      exact ((hf 0).of_abs.tsum_mul_tsum h1.of_abs (h3.congr fun p => (abs_mul _ _).symm).of_abs).symm

lemma slc_comm {α β γ : Type} [Fintype α] {Φ : α → β → γ → ℝ} (hs : ∀ a, Summable fun p : β × γ => Φ a p.1 p.2) :
    (Summable fun p : α × γ => ∑' b, Φ p.1 b p.2) ∧
      ∑' q : α × β, ∑' g, Φ q.1 q.2 g = ∑' p : α × γ, ∑' b, Φ p.1 b p.2 := by
  have hfin : ∀ {ι : Type} (F : α × ι → ℝ), (∀ a, Summable fun i => F (a, i)) → Summable F := fun F hF =>
    ((summable_prod_of_nonneg fun p => abs_nonneg (F p)).mpr ⟨fun a => (hF a).abs, (hasSum_fintype _).summable⟩).of_abs
  have h1 : Summable fun q : α × β => ∑' g, Φ q.1 q.2 g := hfin _ fun a => (hs a).prod
  have h2 : Summable fun p : α × γ => ∑' b, Φ p.1 b p.2 := hfin _ fun a => ((Equiv.prodComm γ β).summable_iff.mpr (hs a)).prod
  refine ⟨h2, ?_⟩
  rw [h1.tsum_prod, h2.tsum_prod]
  exact tsum_congr fun a => ((hs a).tsum_comm).symm

lemma slc_line {L : ℕ} (f : ℤ → ℝ) : ∑ i : Fin L, f (i.val : ℤ) = ∑ z ∈ Finset.Ico (0 : ℤ) L, f z := by
  refine Finset.sum_nbij (fun i : Fin L => (i.val : ℤ)) (fun i _ => ?_) (fun i _ j _ h => ?_) (fun z hz => ?_) fun i _ => rfl
  · exact Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast i.isLt⟩
  · exact Fin.ext (Int.ofNat.inj h)
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hz
    exact ⟨⟨z.toNat, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by simp [h1]⟩

lemma slc_block (L : ℕ) (f : LatticeSite → ℝ) :
    ∑ p : Fin L × Fin L, f (bSite L 0 p) = ∑ o ∈ blockAnchorSites L (0, 0), f o := by
  unfold blockAnchorSites
  simp only [mul_zero, zero_add, mul_one]
  rw [Finset.sum_product, Fintype.sum_prod_type, ← slc_line fun z => ∑ y ∈ Finset.Ico (0 : ℤ) L, f (z, y)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← slc_line fun y => f (i.val, y)]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  unfold bSite latAdd latScale
  simp

variable {M : PCMGroupRep} {n L : ℕ} {σ : ℝ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)

lemma slc_row (x : LatticeSite) : Summable (fun z => |fam.P h x z|) ∧ ∑' z, |fam.P h x z| ≤ fam.C0 := by
  have h1 : ∀ S : Finset LatticeSite, ∑ z ∈ S, |fam.P h x z| ≤ fam.C0 := fun S =>
    (Finset.sum_le_sum fun z _ => le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg fam.hm_op.le
      (add_nonneg (abs_nonneg _) (abs_nonneg _))))).trans ((fam.P_row_bounds h).1 x S)
  exact ⟨summable_of_sum_le (fun _ => abs_nonneg _) h1, Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) h1⟩

/-- One factor of the substituted product. -/
lemma slc_factor {Y : CLeg M.dim → ℝ} {R : ℝ} (hR : ∀ y, |Y y| ≤ R) (o r : LatticeSite) (a : Fin M.dim) :
    (Summable fun z => |substKerDiff (fam.P h) o r z * Y (z, a)|) ∧
      ∑' z, |substKerDiff (fam.P h) o r z * Y (z, a)| ≤ 2 * fam.C0 * R ∧
      ∑' z, substKerDiff (fam.P h) o r z * Y (z, a) = slt_dif fam h Y o r a := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR (0, a))
  obtain ⟨s1, b1⟩ := slc_row fam h (o.1 + r.1, o.2 + r.2)
  obtain ⟨s0, b0⟩ := slc_row fam h o
  have hle : ∀ z, |substKerDiff (fam.P h) o r z * Y (z, a)| ≤
      (|fam.P h (o.1 + r.1, o.2 + r.2) z| + |fam.P h o z|) * R := fun z => by
    rw [abs_mul]
    exact mul_le_mul (abs_sub _ _) (hR _) (abs_nonneg _) (by positivity)
  have hs := (s1.add s0).mul_right R
  have hs' := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hs
  have hY : ∀ x, Summable fun z => fam.P h x z * Y (z, a) := fun x =>
    (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR _) (abs_nonneg _)) ((slc_row fam h x).1.mul_right R)).of_abs
  refine ⟨hs', (hs'.tsum_le_tsum hle hs).trans ?_, ?_⟩
  · rw [tsum_mul_right, s1.tsum_add s0]
    exact mul_le_mul_of_nonneg_right (by linarith) hR0
  · unfold slt_dif slt_fld latAdd
    rw [← (hY _).tsum_sub (hY _)]
    exact tsum_congr fun z => by unfold substKerDiff; ring

/-- **Value of the substituted list.** -/
lemma slc_value (hσ : 0 ≤ σ) (c : ColorList M n σ) {Y : CLeg M.dim → ℝ}
    (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) :
    slt_col fam h c Y = ∑' p : (Fin n → Fin M.dim) × (Fin n → LatticeSite), slc_sub L (fam.P h) c p * ∏ i, Y (p.2 i, p.1 i) := by
  obtain ⟨R, hR⟩ := hY
  let Φ : LatticeSite → (Fin n → Fin M.dim) → (Fin n → LatticeSite) → (Fin n → LatticeSite) → ℝ := fun o a r u =>
    c.coeff (a, r) * ∏ i, (substKerDiff (fam.P h) o (r i) (u i) * Y (u i, a i))
  have hp := fun (o : LatticeSite) (a : Fin n → Fin M.dim) (r : Fin n → LatticeSite) =>
    slc_prod (fun i z => substKerDiff (fam.P h) o (r i) z * Y (z, a i)) fun i => (slc_factor fam h hR o (r i) (a i)).1
  have hpa := fun (o : LatticeSite) (a : Fin n → Fin M.dim) (r : Fin n → LatticeSite) =>
    slc_prod (fun i z => |substKerDiff (fam.P h) o (r i) z * Y (z, a i)|) fun i => by
      simpa only [abs_abs] using (slc_factor fam h hR o (r i) (a i)).1
  have hc : ∀ a, Summable fun r => |c.coeff (a, r)| := fun a =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun r => le_mul_of_one_le_right (abs_nonneg _) (by
      have h1 := pathParam_ge_one r
      unfold pathWeight
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg hσ (by linarith))) (one_le_pow₀ (by linarith))))
      (slc_slice c a).summable
  have hs : ∀ o a, Summable fun p : (Fin n → LatticeSite) × (Fin n → LatticeSite) => Φ o a p.1 p.2 := fun o a => by
    refine ((summable_prod_of_nonneg fun p => abs_nonneg _).mpr ⟨fun r => ?_, ?_⟩).of_abs
    · refine ((hp o a r).1.mul_left |c.coeff (a, r)|).congr fun u => ?_
      exact (abs_mul _ _).symm
    · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) (fun r => ?_)
        ((hc a).mul_right ((2 * fam.C0 * R) ^ n))
      have h1 : ∀ u : Fin n → LatticeSite, |Φ o a r u| =
          |c.coeff (a, r)| * ∏ i, |substKerDiff (fam.P h) o (r i) (u i) * Y (u i, a i)| := fun u => by
        change |_ * _| = _
        rw [abs_mul, Finset.abs_prod]
      change ∑' u, |Φ o a r u| ≤ _
      simp only [h1]
      rw [tsum_mul_left, (hpa o a r).2]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Finset.prod_le_prod₀ (fun i _ => tsum_nonneg fun _ => abs_nonneg _) fun i _ =>
        (slc_factor fam h hR o (r i) (a i)).2.1).trans (le_of_eq ?_)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcm := fun o => slc_comm (hs o)
  have hR' : ∀ o (p : (Fin n → Fin M.dim) × (Fin n → LatticeSite)), ∑' r, Φ o p.1 r p.2 =
      (∑' r, (slc_slice c p.1).coeff r * higherSubstKernel n (fam.P h) (0, 0) o r p.2) * ∏ i, Y (p.2 i, p.1 i) := fun o p => by
    rw [← tsum_mul_right]
    refine tsum_congr fun r => ?_
    change c.coeff (p.1, r) * _ = c.coeff (p.1, r) * _ * _
    unfold higherSubstKernel
    simp only [zero_add, Prod.mk.eta]
    rw [Finset.prod_mul_distrib]; ring
  unfold slt_col
  rw [slc_block L fun o => ∑' q : (Fin n → Fin M.dim) × (Fin n → LatticeSite), c.coeff q * ∏ i, slt_dif fam h Y o (q.2 i) (q.1 i)]
  have h1 : ∀ o, (∑' q : (Fin n → Fin M.dim) × (Fin n → LatticeSite), c.coeff q * ∏ i, slt_dif fam h Y o (q.2 i) (q.1 i)) =
      ∑' p : (Fin n → Fin M.dim) × (Fin n → LatticeSite), ∑' r, Φ o p.1 r p.2 := fun o => by
    rw [← (hcm o).2]
    refine tsum_congr fun q => ?_
    change _ = ∑' u, c.coeff (q.1, q.2) * _
    rw [tsum_mul_left, (hp o q.1 q.2).2]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (slc_factor fam h hR o (q.2 i) (q.1 i)).2.2.symm
  simp only [h1]
  rw [← Summable.tsum_finsetSum fun o _ => (hcm o).1]
  refine tsum_congr fun p => ?_
  unfold slc_sub fullHigherSubstCoeff
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun o _ => hR' o p

end Value

end PCMMassGap
