-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsPos
public import PCMMassGap.Proofs.BlockOpsBuild
public import PCMMassGap.Proofs.BlockOpsBump

/-!
# Block operators, step 6: the conditional covariance (`[SharpO4, (4.4)]`)

`S_h = K_h + Q* Q` commutes with the translations by `L`. So it is a matrix over the kernel ring, with the sites of one block as indices. Its symbol
is at least `c_L > 0`, and the inverse is the adjugate over the determinant. All constants may depend on `L`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

variable {prof : SmoothL5Profile1D} {K π : ℕ → ℕ → BKer}

/-- The precision `K_h + Q* Q` as a matrix over the coarse kernel ring: the entry `(r, r')` is the kernel `y ↦ S (r, L y + r')`. -/
noncomputable def covS (prof : SmoothL5Profile1D) (L : ℕ) (k : BKer) : Matrix (Fin L × Fin L) (Fin L × Fin L) BKer := Matrix.of fun r r' =>
  dn L (sh (((r.1 : ℕ) : ℤ) - ((r'.1 : ℕ) : ℤ), ((r.2 : ℕ) : ℤ) - ((r'.2 : ℕ) : ℤ)) * k) +
    cst (bk prof L (((r.1 : ℕ) : ℤ), ((r.2 : ℕ) : ℤ)) * bk prof L (((r'.1 : ℕ) : ℤ), ((r'.2 : ℕ) : ℤ)))

/-! ### The sites of one block -/

section Block

variable {L : ℕ}

/-- The site of the block at the origin. -/
def oh_site (r : Fin L × Fin L) : LatticeSite := (((r.1 : ℕ) : ℤ), ((r.2 : ℕ) : ℤ))

lemma oh_covS_apply (k : BKer) (r s : Fin L × Fin L) :
    covS prof L k r s = dn L (sh (oh_site r - oh_site s) * k) + cst (bk prof L (oh_site r) * bk prof L (oh_site s)) := rfl

lemma oh_site_eq {r s : Fin L × Fin L} {y : LatticeSite} (h : pos L y = oh_site r - oh_site s) : r = s ∧ y = 0 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [pos, oh_site, Prod.fst_sub, Prod.snd_sub] at h1 h2
  have key : ∀ (a b : Fin L) (t : ℤ), (L : ℤ) * t = ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) → a = b ∧ t = 0 := fun a b t ht => by
    have ha := a.2
    have hb := b.2
    have h3 : t = 0 := by
      by_contra h0
      rcases lt_or_gt_of_ne h0 with h4 | h4
      · have : (L : ℤ) * t ≤ (L : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · have : (L : ℤ) * 1 ≤ (L : ℤ) * t := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    subst h3
    exact ⟨Fin.ext (by omega), rfl⟩
  obtain ⟨a1, a2⟩ := key _ _ _ h1
  obtain ⟨b1, b2⟩ := key _ _ _ h2
  exact ⟨Prod.ext a1 b1, Prod.ext a2 b2⟩

lemma oh_dn_sh (hL : L ≠ 0) (r s : Fin L × Fin L) : dn L (sh (oh_site r - oh_site s)) = if r = s then 1 else 0 := by
  ext y
  rw [dn_apply hL, sh_apply]
  by_cases h : r = s
  · subst h
    rw [ite_eq_left rfl, one_apply, sub_self]
    have : pos L y = 0 ↔ y = 0 := ⟨fun h => (oh_site_eq (r := r) (s := r) (by rw [h, sub_self])).2, fun h => by rw [h, pos_zero]⟩
    simp only [this]
  · rw [ite_eq_right h, ite_eq_right fun h1 => h (oh_site_eq h1).1, zero_apply]

/-- The weights are nonnegative. -/
lemma oh_bk_eq (hL : 10 ≤ L) (r : Fin L × Fin L) : bk prof L (oh_site r) = nw prof L r.1 * nw prof L r.2 := by
  have h1 := r.1.2
  have h2 := r.2.2
  change blockAvgKernel prof L 0 (oh_site r) = _
  have h3 : (∑ s₁ ∈ Finset.range L, ∑ s₂ ∈ Finset.range L, blockWeight1D prof L s₁ * blockWeight1D prof L s₂) =
      bsum prof L * bsum prof L := by rw [bsum, Finset.sum_mul_sum]
  simp only [blockAvgKernel, oh_site, Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add, sub_zero, Int.toNat_natCast, blockAvgWeight, h3]
  rw [ite_eq_left ⟨by omega, by omega, by omega, by omega⟩, nw, nw, div_mul_div_comm]

lemma oh_bk_nonneg (hL : 10 ≤ L) (r : Fin L × Fin L) : 0 ≤ bk prof L (oh_site r) := by
  rw [oh_bk_eq hL]; exact mul_nonneg (nw_nonneg hL _) (nw_nonneg hL _)

lemma oh_bk_sum (hL : 10 ≤ L) : ∑ r : Fin L × Fin L, bk prof L (oh_site r) = 1 := by
  simp only [oh_bk_eq hL]
  rw [Fintype.sum_prod_type]
  change ∑ i : Fin L, ∑ j : Fin L, nw prof L i * nw prof L j = 1
  rw [← Finset.sum_mul_sum, Fin.sum_univ_eq_sum_range (fun i => nw prof L i), nw_sum hL, one_mul]

lemma oh_bk_off {x : LatticeSite} (hx : ∀ r : Fin L × Fin L, oh_site r ≠ x) : bk prof L x = 0 := by
  change blockAvgKernel prof L 0 x = 0
  simp only [blockAvgKernel, Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add]
  refine ite_eq_right fun h => ?_
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact hx (⟨x.1.toNat, by omega⟩, ⟨x.2.toNat, by omega⟩) (Prod.ext (Int.toNat_of_nonneg h1) (Int.toNat_of_nonneg h3))

/-! ### The quadratic form of the symbol -/

/-- The aliases of `p`. -/
noncomputable def oh_al (L : ℕ) (p : ℝ × ℝ) (l : ℕ × ℕ) : ℝ × ℝ := ((p.1 + 2 * Real.pi * l.1) / L, (p.2 + 2 * Real.pi * l.2) / L)

/-- The transform of a vector on the block. -/
noncomputable def oh_ft (q : ℝ × ℝ) (v : Fin L × Fin L → ℂ) : ℂ := ∑ r, (starRingEnd ℂ) (chr q (oh_site r)) * v r

lemma oh_chr_sub (q : ℝ × ℝ) (x y : LatticeSite) : chr q (x - y) = chr q x * (starRingEnd ℂ) (chr q y) := by
  rw [sub_eq_add_neg, chr_add, chr_neg]

lemma oh_sym_covS (hL : L ≠ 0) (k : BKer) (p : ℝ × ℝ) (r s : Fin L × Fin L) : sym (covS prof L k r s) p =
    (1 / (L : ℂ) ^ 2) * ∑ l ∈ box L, chr (oh_al L p l) (oh_site r) * (starRingEnd ℂ) (chr (oh_al L p l) (oh_site s)) * sym k (oh_al L p l) +
      (bk prof L (oh_site r) : ℂ) * bk prof L (oh_site s) := by
  rw [oh_covS_apply, sym_add, sym_cst, sym_dn hL, Complex.ofReal_mul]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sym_mul, ← oh_chr_sub]; congr 1
  exact sym_sh _ _

/-- The symbol of `covS` as a sum of squares. -/
lemma oh_form (hL : L ≠ 0) {k : BKer} (hk : star k = k) (p : ℝ × ℝ) (v : Fin L × Fin L → ℂ) :
    star v ⬝ᵥ (((covS prof L k).map fun f => sym f p) *ᵥ v) =
      (((1 / (L : ℝ) ^ 2) * ∑ l ∈ box L, (sym k (oh_al L p l)).re * ‖oh_ft (oh_al L p l) v‖ ^ 2 +
        ‖∑ r, (bk prof L (oh_site r) : ℂ) * v r‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ) z * z := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  have h2 : ∀ l, (((sym k (oh_al L p l)).re * ‖oh_ft (oh_al L p l) v‖ ^ 2 : ℝ) : ℂ) =
      ∑ r, ∑ s, star (v r) * (chr (oh_al L p l) (oh_site r) * (starRingEnd ℂ) (chr (oh_al L p l) (oh_site s)) * sym k (oh_al L p l)) * v s := fun l => by
    rw [Complex.ofReal_mul, sym_re_eq hk, h1, oh_ft, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, Complex.conj_conj, Complex.star_def]; ring
  have h3 : ((‖∑ r, (bk prof L (oh_site r) : ℂ) * v r‖ ^ 2 : ℝ) : ℂ) =
      ∑ r, ∑ s, star (v r) * ((bk prof L (oh_site r) : ℂ) * bk prof L (oh_site s)) * v s := by
    rw [h1, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, Complex.conj_ofReal, Complex.star_def]; ring
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, h3]
  simp only [h2]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, oh_sym_covS hL, Pi.star_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    push_cast; ring
  · ring

/-- The inversion formula on the block. -/
lemma oh_inv (hL : L ≠ 0) (p : ℝ × ℝ) (v : Fin L × Fin L → ℂ) (r : Fin L × Fin L) :
    v r = (1 / (L : ℂ) ^ 2) * ∑ l ∈ box L, chr (oh_al L p l) (oh_site r) * oh_ft (oh_al L p l) v := by
  have h1 : ∀ s, (1 / (L : ℂ) ^ 2) * ∑ l ∈ box L, chr (oh_al L p l) (oh_site r - oh_site s) = if r = s then 1 else 0 := fun s => by
    have h2 := sym_dn hL (sh (oh_site r - oh_site s)) p
    rw [oh_dn_sh hL] at h2
    have h3 : sym (if r = s then 1 else 0) p = if r = s then (1 : ℂ) else 0 := by
      split_ifs
      · exact sym_one p
      · exact sym_zero p
    rw [← h3, h2]; congr 1
    exact Finset.sum_congr rfl fun l _ => (sym_sh _ _).symm
  calc v r = ∑ s, (if r = s then (1 : ℂ) else 0) * v s := by simp
    _ = ∑ s, (1 / (L : ℂ) ^ 2) * ∑ l ∈ box L, chr (oh_al L p l) (oh_site r - oh_site s) * v s :=
        Finset.sum_congr rfl fun s _ => by rw [← h1, mul_assoc, Finset.sum_mul]
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [oh_ft, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by rw [oh_chr_sub]; ring

lemma oh_pow_sub_one {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) : ‖z ^ n - 1‖ ≤ n * ‖z - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc ‖z ^ (n + 1) - 1‖ = ‖z ^ n * (z - 1) + (z ^ n - 1)‖ := by congr 1; ring
      _ ≤ ‖z ^ n * (z - 1)‖ + ‖z ^ n - 1‖ := norm_add_le _ _
      _ ≤ ‖z - 1‖ + n * ‖z - 1‖ := by rw [norm_mul, norm_pow, hz, one_pow, one_mul]; linarith
      _ = _ := by push_cast; ring

lemma oh_chr_site (q : ℝ × ℝ) (r : Fin L × Fin L) : ‖chr q (oh_site r) - 1‖ ≤ L * (dZ q.1 + dZ q.2) := by
  set z1 := Complex.exp (Complex.I * (q.1 : ℂ)) with hz1
  set z2 := Complex.exp (Complex.I * (q.2 : ℂ)) with hz2
  have n1 : ‖z1‖ = 1 := by rw [hz1, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have n2 : ‖z2‖ = 1 := by rw [hz2, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have h1 : chr q (oh_site r) = z1 ^ (r.1 : ℕ) * z2 ^ (r.2 : ℕ) := by
    rw [hz1, hz2, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, chr]; congr 1
    simp only [oh_site]; push_cast; ring
  have l1 : ((r.1 : ℕ) : ℝ) ≤ L := by exact_mod_cast r.1.2.le
  have l2 : ((r.2 : ℕ) : ℝ) ≤ L := by exact_mod_cast r.2.2.le
  have d1 : ‖z1 - 1‖ = dZ q.1 := rfl
  have d2 : ‖z2 - 1‖ = dZ q.2 := rfl
  calc ‖chr q (oh_site r) - 1‖ = ‖z1 ^ (r.1 : ℕ) * (z2 ^ (r.2 : ℕ) - 1) + (z1 ^ (r.1 : ℕ) - 1)‖ := by rw [h1]; congr 1; ring
    _ ≤ ‖z1 ^ (r.1 : ℕ) * (z2 ^ (r.2 : ℕ) - 1)‖ + ‖z1 ^ (r.1 : ℕ) - 1‖ := norm_add_le _ _
    _ ≤ (r.2 : ℕ) * dZ q.2 + (r.1 : ℕ) * dZ q.1 := by
        rw [norm_mul, norm_pow, n1, one_pow, one_mul, ← d1, ← d2]
        exact add_le_add (oh_pow_sub_one n2 _) (oh_pow_sub_one n1 _)
    _ ≤ L * dZ q.2 + L * dZ q.1 :=
        add_le_add (mul_le_mul_of_nonneg_right l2 (dZ_nonneg _)) (mul_le_mul_of_nonneg_right l1 (dZ_nonneg _))
    _ = _ := by ring

lemma oh_chr_diff (q : ℝ × ℝ) (r s : Fin L × Fin L) : ‖chr q (oh_site r) - chr q (oh_site s)‖ ^ 2 ≤ 8 * (L : ℝ) ^ 2 * lapR q := by
  have h1 : ‖chr q (oh_site r) - chr q (oh_site s)‖ ≤ 2 * L * (dZ q.1 + dZ q.2) := by
    calc _ = ‖(chr q (oh_site r) - 1) - (chr q (oh_site s) - 1)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith [oh_chr_site q r, oh_chr_site q s])
  have h2 : lapR q = dZ q.1 ^ 2 + dZ q.2 ^ 2 := by rw [dZ_ofReal, dZ_ofReal, lapR]
  rw [h2]
  calc _ ≤ (2 * L * (dZ q.1 + dZ q.2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = 4 * (L : ℝ) ^ 2 * (dZ q.1 + dZ q.2) ^ 2 := by ring
    _ ≤ 4 * (L : ℝ) ^ 2 * (2 * (dZ q.1 ^ 2 + dZ q.2 ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (dZ q.1 - dZ q.2)]) (by positivity)
    _ = _ := by ring

/-- The form of the Laplacian controls the differences inside the block. -/
lemma oh_osc (hL : L ≠ 0) (p : ℝ × ℝ) (v : Fin L × Fin L → ℂ) (r s : Fin L × Fin L) :
    ‖v r - v s‖ ^ 2 ≤ 8 * (L : ℝ) ^ 2 * ((1 / (L : ℝ) ^ 2) * ∑ l ∈ box L, lapR (oh_al L p l) * ‖oh_ft (oh_al L p l) v‖ ^ 2) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have h1 : v r - v s = (1 / (L : ℂ) ^ 2) * ∑ l ∈ box L, (chr (oh_al L p l) (oh_site r) - chr (oh_al L p l) (oh_site s)) * oh_ft (oh_al L p l) v := by
    rw [oh_inv hL p v r, oh_inv hL p v s, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [sub_mul]
  have h2 : ‖v r - v s‖ ≤ (1 / (L : ℝ) ^ 2) * ∑ l ∈ box L, ‖chr (oh_al L p l) (oh_site r) - chr (oh_al L p l) (oh_site s)‖ * ‖oh_ft (oh_al L p l) v‖ := by
    rw [h1, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) (by positivity)
    exact Finset.sum_congr rfl fun l _ => norm_mul _ _
  have h3 : ((box L).card : ℝ) = (L : ℝ) ^ 2 := by simp [box, sq]
  calc _ ≤ ((1 / (L : ℝ) ^ 2) * ∑ l ∈ box L, ‖chr (oh_al L p l) (oh_site r) - chr (oh_al L p l) (oh_site s)‖ * ‖oh_ft (oh_al L p l) v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ ≤ (1 / (L : ℝ) ^ 2) ^ 2 * ((L : ℝ) ^ 2 * ∑ l ∈ box L, (‖chr (oh_al L p l) (oh_site r) - chr (oh_al L p l) (oh_site s)‖ * ‖oh_ft (oh_al L p l) v‖) ^ 2) := by
        rw [mul_pow, ← h3]
        exact mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (by positivity)
    _ ≤ (1 / (L : ℝ) ^ 2) ^ 2 * ((L : ℝ) ^ 2 * ∑ l ∈ box L, 8 * (L : ℝ) ^ 2 * (lapR (oh_al L p l) * ‖oh_ft (oh_al L p l) v‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (by positivity)) (by positivity)
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (oh_chr_diff _ r s) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; field_simp

/-- The constant of the lower bound at one block size. -/
noncomputable def oh_cL (c : ℝ) (L : ℕ) : ℝ := ((L : ℝ) ^ 2 * (2 + 16 * (L : ℝ) ^ 2 / c))⁻¹

lemma oh_cL_pos {c : ℝ} (hc : 0 < c) (hL : L ≠ 0) : 0 < oh_cL c L := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  unfold oh_cL; positivity

/-- The symbol of `covS` is bounded below as a form. -/
lemma oh_form_lower (hL : 10 ≤ L) {k : BKer} (hk : star k = k) {c : ℝ} (hc : 0 < c) (hkc : ∀ p, c * lapR p ≤ (sym k p).re) (p : ℝ × ℝ)
    (v : Fin L × Fin L → ℂ) :
    oh_cL c L * ∑ r, ‖v r‖ ^ 2 ≤ (star v ⬝ᵥ (((covS prof L k).map fun f => sym f p) *ᵥ v)).re := by
  have hL' : L ≠ 0 := by omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL'
  rw [oh_form hL' hk, Complex.ofReal_re]
  set E : ℝ := (1 / (L : ℝ) ^ 2) * ∑ l ∈ box L, lapR (oh_al L p l) * ‖oh_ft (oh_al L p l) v‖ ^ 2 with hE
  set mm : ℂ := ∑ r, (bk prof L (oh_site r) : ℂ) * v r with hm
  have h1 : c * E ≤ (1 / (L : ℝ) ^ 2) * ∑ l ∈ box L, (sym k (oh_al L p l)).re * ‖oh_ft (oh_al L p l) v‖ ^ 2 := by
    rw [hE, mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (by positivity)
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hkc _) (by positivity)
  have hE0 : 0 ≤ E := by
    have r0 : Fin L × Fin L := (⟨0, by omega⟩, ⟨0, by omega⟩)
    have h2 := (sq_nonneg _).trans (oh_osc hL' p v r0 r0)
    exact nonneg_of_mul_nonneg_right h2 (by positivity)
  have h2 : ∀ r, ‖v r - mm‖ ≤ Real.sqrt (8 * (L : ℝ) ^ 2 * E) := fun r => by
    have h3 : v r - mm = ∑ s, (bk prof L (oh_site s) : ℂ) * (v r - v s) := by
      have h4 : ∑ s : Fin L × Fin L, (bk prof L (oh_site s) : ℂ) = 1 := by exact_mod_cast oh_bk_sum (prof := prof) hL
      simp only [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h4, one_mul]
    rw [h3]
    calc _ ≤ ∑ s, bk prof L (oh_site s) * Real.sqrt (8 * (L : ℝ) ^ 2 * E) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (oh_bk_nonneg hL s)]
          exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (oh_osc hL' p v r s)) (oh_bk_nonneg hL s)
      _ = _ := by rw [← Finset.sum_mul, oh_bk_sum hL, one_mul]
  have h3 : ∀ r, ‖v r‖ ^ 2 ≤ 2 * ‖mm‖ ^ 2 + 16 * (L : ℝ) ^ 2 * E := fun r => by
    have h4 : ‖v r‖ ≤ ‖mm‖ + ‖v r - mm‖ := by simpa using norm_add_le mm (v r - mm)
    have h5 : ‖v r - mm‖ ^ 2 ≤ 8 * (L : ℝ) ^ 2 * E := by
      have := pow_le_pow_left₀ (norm_nonneg _) (h2 r) 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    nlinarith [sq_nonneg (‖mm‖ - ‖v r - mm‖)]
  have h4 : ∑ r, ‖v r‖ ^ 2 ≤ (L : ℝ) ^ 2 * (2 * ‖mm‖ ^ 2 + 16 * (L : ℝ) ^ 2 * E) := by
    refine (Finset.sum_le_sum fun r _ => h3 r).trans (le_of_eq ?_)
    simp [sq]
    ring
  have h5 : 2 * ‖mm‖ ^ 2 + 16 * (L : ℝ) ^ 2 * E ≤ (2 + 16 * (L : ℝ) ^ 2 / c) * (c * E + ‖mm‖ ^ 2) := by
    have : (2 + 16 * (L : ℝ) ^ 2 / c) * (c * E + ‖mm‖ ^ 2) = 2 * ‖mm‖ ^ 2 + 16 * (L : ℝ) ^ 2 * E + (2 * (c * E) + 16 * (L : ℝ) ^ 2 / c * ‖mm‖ ^ 2) := by
      field_simp; ring
    rw [this]
    have : 0 ≤ 2 * (c * E) + 16 * (L : ℝ) ^ 2 / c * ‖mm‖ ^ 2 := by positivity
    linarith
  have h6 : 0 < (L : ℝ) ^ 2 * (2 + 16 * (L : ℝ) ^ 2 / c) := by positivity
  rw [oh_cL, inv_mul_le_iff₀ h6, mul_assoc]
  exact h4.trans (mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (by positivity))

end Block

/-- A Hermitian matrix with the lower bound `c` has a determinant at least `c ^ n`. -/
lemma oh_det_ge {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (h : ∀ v : n → ℂ, c * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (A *ᵥ v)).re) : c ^ Fintype.card n ≤ A.det.re := by
  have h1 : ∀ i, c ≤ hA.eigenvalues i := fun i => by
    have h2 := h (hA.eigenvectorBasis i)
    have h3 : ∑ j, ‖(hA.eigenvectorBasis i) j‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hA.eigenvectorBasis.orthonormal.1 i, one_pow]
    rw [h3, mul_one] at h2
    rw [hA.eigenvalues_eq]; exact h2
  rw [hA.det_eq_prod_eigenvalues]
  have h2 : (∏ i, ((hA.eigenvalues i : ℝ) : ℂ)).re = ∏ i, hA.eigenvalues i := by rw [← Complex.ofReal_prod, Complex.ofReal_re]
  refine le_of_le_of_eq ?_ h2.symm
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hc.le) fun i _ => h1 i

lemma oh_covS_herm {L : ℕ} {k : BKer} (hk : star k = k) : (covS prof L k)ᴴ = covS prof L k := by
  ext1 r s
  rw [Matrix.conjTranspose_apply, oh_covS_apply, oh_covS_apply, star_add, star_cst, star_dn, star_mul, star_sh, hk, neg_sub, mul_comm k,
    mul_comm (bk prof L (oh_site s))]

/-- The symbol of the determinant is bounded below, uniformly in the depth. -/
theorem covS_det_pos (hK : PrecData prof K π) : ∀ᶠ L in atTop, ∃ c > 0, ∀ h p, c ≤ (sym (covS prof L (K L h)).det p).re := by
  obtain ⟨c, hc, h1⟩ := hK.K_lower
  filter_upwards [h1, hK.K_star, eventually_ge_atTop 10] with L h1 h2 hL
  refine ⟨oh_cL c L ^ Fintype.card (Fin L × Fin L), pow_pos (oh_cL_pos hc (by omega)) _, fun h p => ?_⟩
  have h3 : sym (covS prof L (K L h)).det p = ((covS prof L (K L h)).map fun f => sym f p).det := (symHom p).map_det _
  rw [h3]
  refine oh_det_ge ?_ (oh_cL_pos hc (by omega)) fun v => oh_form_lower hL (h2 h) hc (h1 h) p v
  ext1 r s
  rw [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, Complex.star_def, ← sym_star, ← Matrix.conjTranspose_apply,
    oh_covS_herm (h2 h)]

/-! ### Families at one block size -/

/-- The families of kernels with a common exponential moment for all depths. They form a ring. -/
def covFam : Subring (ℕ → BKer) where
  carrier := {F | ∃ a > 0, ∃ C, ∀ h, Bd a C (F h)}
  zero_mem' := ⟨1, one_pos, 0, fun _ => Bd.zero 1⟩
  one_mem' := ⟨1, one_pos, |1|, fun _ => Bd.cst 1 1⟩
  add_mem' := by
    rintro F G ⟨a, ha, C, hF⟩ ⟨b, hb, C', hG⟩
    exact ⟨min a b, lt_min ha hb, C + C', fun h => ((hF h).mono (min_le_left _ _) le_rfl).add ((hG h).mono (min_le_right _ _) le_rfl)⟩
  mul_mem' := by
    rintro F G ⟨a, ha, C, hF⟩ ⟨b, hb, C', hG⟩
    exact ⟨min a b, lt_min ha hb, C * C', fun h =>
      ((hF h).mono (min_le_left _ _) le_rfl).mul ((hG h).mono (min_le_right _ _) le_rfl) (lt_min ha hb).le⟩
  neg_mem' := by
    rintro F ⟨a, ha, C, hF⟩
    exact ⟨a, ha, C, fun h => (hF h).neg⟩

section Families

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma covFam_det {M : Matrix n n (ℕ → BKer)} (hM : ∀ i j, M i j ∈ covFam) : M.det ∈ covFam := by
  rw [Matrix.det_apply]
  refine Subring.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (Subring.prod_mem _ fun i _ => hM _ _) _

lemma covFam_adjugate {M : Matrix n n (ℕ → BKer)} (hM : ∀ i j, M i j ∈ covFam) (i j : n) : M.adjugate i j ∈ covFam := by
  rw [Matrix.adjugate_apply]
  refine covFam_det fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · exact hM _ _

lemma covFam_common {ι : Type*} [Finite ι] {F : ι → ℕ → BKer} (hF : ∀ i, F i ∈ covFam) : ∃ a > 0, ∃ C, 0 ≤ C ∧ ∀ i h, Bd a C (F i h) := by
  choose a ha C hC using hF
  obtain ⟨a0, ha0, hle⟩ : ∃ a0 > 0, ∀ i, a0 ≤ a i := by
    cases isEmpty_or_nonempty ι
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min a
      exact ⟨a i, ha i, hi⟩
  obtain ⟨M, hM⟩ := (Set.finite_range C).bddAbove
  exact ⟨a0, ha0, max M 0, le_max_right _ _, fun i h => (hC i h).mono (hle i) ((hM ⟨i, rfl⟩).trans (le_max_left _ _))⟩

/-- The inverse of a Hermitian matrix of kernels, if the symbol of the determinant is bounded below. -/
lemma covFam_inverse {S : ℕ → Matrix n n BKer} (hS : ∀ i j, (fun h => S h i j) ∈ covFam) (hs : ∀ h, (S h)ᴴ = S h) {c : ℝ} (hc : 0 < c)
    (hp : ∀ h p, c ≤ (sym (S h).det p).re) :
    ∃ G : ℕ → Matrix n n BKer, (∃ a > 0, ∃ C, 0 ≤ C ∧ ∀ i j h, Bd a C (G h i j)) ∧ (∀ h, S h * G h = 1) ∧ ∀ h, (G h)ᴴ = G h := by
  let M : Matrix n n (ℕ → BKer) := Matrix.of fun i j h => S h i j
  have hdet : ∀ h, M.det h = (S h).det := fun h => RingHom.map_det (Pi.evalRingHom (fun _ => BKer) h) M
  have hadj : ∀ h i j, M.adjugate i j h = (S h).adjugate i j := fun h i j =>
    congrFun (congrFun (RingHom.map_adjugate (Pi.evalRingHom (fun _ => BKer) h) M) i) j
  obtain ⟨a, ha, C, h1⟩ := covFam_det (M := M) hS
  have h2 : ∀ h, Bd a C (S h).det := fun h => hdet h ▸ h1 h
  obtain ⟨a', ha', -, C', h3⟩ := oa_inverse_one ha hc (oa_le_of_bd ha (h2 0) (hp 0))
  choose g hg hgs hgi using fun h => h3 _ (h2 h) (by rw [← Matrix.det_conjTranspose, hs h]) (hp h)
  have hgF : g ∈ covFam := ⟨a', ha', C', hg⟩
  obtain ⟨b, hb, B, hB0, hB⟩ := covFam_common (F := fun q : n × n => g * M.adjugate q.1 q.2)
    fun q => mul_mem hgF (covFam_adjugate (M := M) hS q.1 q.2)
  refine ⟨fun h => g h • (S h).adjugate, ⟨b, hb, B, hB0, fun i j h => ?_⟩, fun h => ?_, fun h => ?_⟩
  · have := hB (i, j) h
    rwa [Pi.mul_apply, hadj] at this
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, hgi, one_smul]
  · rw [Matrix.conjTranspose_smul, hgs, Matrix.adjugate_conjTranspose, hs]

end Families

/-! ### From the matrix to the lattice -/

section Lattice

variable {L : ℕ}

lemma bd_dn (hL : L ≠ 0) {a C : ℝ} {f : BKer} (ha : 0 ≤ a) (h : Bd a C f) : Bd a C (dn L f) := fun S => by
  have : NeZero L := ⟨hL⟩
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hL
  refine (Finset.sum_le_sum fun y _ => ?_).trans ((Finset.sum_map S ⟨pos L, pos_injective L⟩ fun x => |f x| * Real.exp (a * nrm x)).symm.trans_le (h _))
  rw [dn_apply hL]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ha)) (abs_nonneg _)
  change nrm y ≤ nrm (pos L y)
  rw [nrm_pos]
  exact le_mul_of_one_le_left (nrm_nonneg _) h1

/-- Every site is a site of exactly one block. -/
lemma site_bijective (hL : L ≠ 0) : Function.Bijective fun q : (Fin L × Fin L) × LatticeSite => pos L q.2 + oh_site q.1 := by
  have hL0 : (0 : ℤ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  constructor
  · rintro ⟨r, a⟩ ⟨s, b⟩ h
    have h1 : pos L (a - b) = oh_site s - oh_site r := by
      rw [pos_sub, sub_eq_sub_iff_add_eq_add]
      exact h.trans (add_comm _ _)
    obtain ⟨h2, h3⟩ := oh_site_eq h1
    rw [h2, sub_eq_zero.1 h3]
  · intro x
    have key : ∀ t : ℤ, (t % L).toNat < L := fun t => (Int.toNat_lt (Int.emod_nonneg t hL0.ne')).2 (Int.emod_lt_of_pos t hL0)
    have key2 : ∀ t : ℤ, (L : ℤ) * (t / L) + ((t % L).toNat : ℤ) = t := fun t => by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg t hL0.ne'), Int.mul_ediv_add_emod]
    exact ⟨((⟨_, key x.1⟩, ⟨_, key x.2⟩), (x.1 / L, x.2 / L)), Prod.ext (key2 x.1) (key2 x.2)⟩

/-- Coordinates: the site in the block, and the block. -/
noncomputable def siteEquiv (hL : L ≠ 0) : (Fin L × Fin L) × LatticeSite ≃ LatticeSite := Equiv.ofBijective _ (site_bijective hL)

lemma siteEquiv_apply (hL : L ≠ 0) (r : Fin L × Fin L) (a : LatticeSite) : siteEquiv hL (r, a) = pos L a + oh_site r := rfl

lemma nrm_site_sub (r s : Fin L × Fin L) : nrm (oh_site r - oh_site s) ≤ 2 * L := by
  have key : ∀ i j : Fin L, |(((i : ℕ) : ℤ) : ℝ) - (((j : ℕ) : ℤ) : ℝ)| ≤ L := fun i j => by
    have h1 : ((i : ℕ) : ℝ) ≤ L := by exact_mod_cast i.2.le
    have h2 : ((j : ℕ) : ℝ) ≤ L := by exact_mod_cast j.2.le
    have h3 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    rw [abs_le]; push_cast; constructor <;> linarith
  have h1 := key r.1 s.1
  have h2 := key r.2 s.2
  simp only [nrm, oh_site, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  linarith

/-- A sum over the lattice as a finite sum of products of kernels. -/
lemma tsum_site (hL : L ≠ 0) {φ ψ : LatticeSite → ℝ} {D E : Fin L × Fin L → BKer} {a b : LatticeSite}
    (hφ : ∀ t c, φ (pos L c + oh_site t) = D t (c - a)) (hψ : ∀ t c, ψ (pos L c + oh_site t) = E t (b - c)) :
    ∑' z, φ z * ψ z = (∑ t, D t * E t) (b - a) := by
  have h1 : ∀ t, Summable fun c => D t (c - a) * E t (b - c) := fun t => summable_mul_row (D t) (E t) a b
  have h2 : Summable fun q : (Fin L × Fin L) × LatticeSite => D q.1 (q.2 - a) * E q.1 (b - q.2) := by
    refine Summable.of_abs ?_
    refine (summable_prod_of_nonneg (f := fun q : (Fin L × Fin L) × LatticeSite => |D q.1 (q.2 - a) * E q.1 (b - q.2)|)
      fun _ => abs_nonneg _).2 ⟨fun t => (h1 t).abs, ?_⟩
    exact (hasSum_fintype fun t => ∑' c, |D t (c - a) * E t (b - c)|).summable
  have h3 : ∀ q, φ (siteEquiv hL q) * ψ (siteEquiv hL q) = D q.1 (q.2 - a) * E q.1 (b - q.2) := by
    rintro ⟨t, c⟩
    rw [siteEquiv_apply, hφ, hψ]
  rw [← (siteEquiv hL).tsum_eq fun z => φ z * ψ z, tsum_congr h3, h2.tsum_prod, tsum_fintype, sum_apply]
  exact Finset.sum_congr rfl fun t _ => tsum_mul_row (D t) (E t) a b

lemma bk_site (r : Fin L × Fin L) (y : LatticeSite) : bk prof L (pos L y + oh_site r) = if y = 0 then bk prof L (oh_site r) else 0 := by
  split_ifs with h
  · rw [h, pos_zero, zero_add]
  · exact oh_bk_off fun s hs => h (oh_site_eq (r := s) (s := r) (by rw [hs, add_sub_cancel_right])).2

/-- The matrix of `Q* Q`. -/
lemma blockAvg_star_mul (r t : Fin L × Fin L) (a c : LatticeSite) :
    ∑' w, blockAvgKernel prof L w (pos L a + oh_site r) * blockAvgKernel prof L w (pos L c + oh_site t) =
      cst (bk prof L (oh_site r) * bk prof L (oh_site t)) (c - a) := by
  have h1 : ∀ (s : Fin L × Fin L) (w y : LatticeSite), blockAvgKernel prof L w (pos L y + oh_site s) = if y - w = 0 then bk prof L (oh_site s) else 0 :=
    fun s w y => by rw [blockAvg_eq, ← bk_site, pos_sub]; congr 1; abel
  simp only [h1]
  rw [tsum_eq_single a fun w hw => by rw [ite_eq_right (sub_ne_zero.2 hw.symm), zero_mul], sub_self, ite_eq_left rfl, cst_apply]
  split_ifs
  · rfl
  · rw [mul_zero]

end Lattice

/-- **The covariance.** -/
theorem exists_cov (hK : PrecData prof K π) : ∀ᶠ L in atTop, ∃ mC Cc Ck, CovData prof L (K L) mC Cc Ck := by
  obtain ⟨a, ha, C, hub⟩ := hK.K_ub
  filter_upwards [hub, hK.K_star, covS_det_pos hK, eventually_ne_zero] with L hub hst ⟨c, hc, hdet⟩ hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  obtain ⟨G, ⟨b, hb, B, hB0, hB⟩, hG, hGs⟩ := covFam_inverse (S := fun h => covS prof L (K L h))
    (fun r s => ⟨a, ha, _, fun h => (bd_dn hL ha.le ((Bd.sh a (oh_site r - oh_site s)).mul (hub.1 h) ha.le)).add
      (Bd.cst a (bk prof L (oh_site r) * bk prof L (oh_site s)))⟩) (fun h => oh_covS_herm (hst h)) hc hdet
  let e := siteEquiv hL
  let Ck : ℕ → LatticeSite → LatticeSite → ℝ := fun h x y => G h (e.symm x).1 (e.symm y).1 ((e.symm y).2 - (e.symm x).2)
  have hCk : ∀ h r s u v, Ck h (pos L u + oh_site r) (pos L v + oh_site s) = G h r s (v - u) := fun h r s u v => by
    simp only [Ck, ← siteEquiv_apply hL, e, Equiv.symm_apply_apply]
  have hsurj : ∀ x, ∃ r u, x = pos L u + oh_site r := fun x => ⟨(e.symm x).1, (e.symm x).2, (e.apply_symm_apply x).symm⟩
  refine ⟨b / L, B * Real.exp (2 * b), Ck, div_pos hb hL0, by positivity, fun h x y => ?_, fun h x y => ?_, fun h x y => ?_⟩
  · obtain ⟨r, u, rfl⟩ := hsurj x
    obtain ⟨s, v, rfl⟩ := hsurj y
    rw [hCk, hCk, ← hGs h, Matrix.conjTranspose_apply, star_apply, neg_sub, hGs h]
  · obtain ⟨r, u, rfl⟩ := hsurj x
    obtain ⟨s, v, rfl⟩ := hsurj y
    rw [tsum_site hL (D := fun t => dn L (sh (oh_site r - oh_site t) * K L h)) (E := fun t => G h t s) (a := u) (b := v)
        (fun t w => by rw [dn_apply hL, sh_mul_apply, pos_sub]; congr 1; abel) (fun t w => hCk h t s w v),
      tsum_site hL (D := fun t => cst (bk prof L (oh_site r) * bk prof L (oh_site t))) (E := fun t => G h t s) (a := u) (b := v)
        (fun t w => blockAvg_star_mul r t u w) (fun t w => hCk h t s w v), ← add_apply, ← Finset.sum_add_distrib]
    have h1 : ∑ t, (dn L (sh (oh_site r - oh_site t) * K L h) * G h t s + cst (bk prof L (oh_site r) * bk prof L (oh_site t)) * G h t s) =
        (1 : Matrix (Fin L × Fin L) (Fin L × Fin L) BKer) r s := by
      rw [← hG h, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun t _ => by rw [oh_covS_apply, add_mul]
    have h2 : pos L u + oh_site r = pos L v + oh_site s ↔ r = s ∧ u = v :=
      ((siteEquiv hL).injective.eq_iff (a := (r, u)) (b := (s, v))).trans Prod.mk_inj
    rw [h1, Matrix.one_apply]
    by_cases hrs : r = s
    · rw [ite_eq_left hrs, one_apply]
      exact if_congr (by rw [h2, sub_eq_zero]; exact ⟨fun h => ⟨hrs, h.symm⟩, fun h => h.2.symm⟩) rfl rfl
    · rw [ite_eq_right hrs, zero_apply, ite_eq_right fun h => hrs (h2.1 h).1]
  · obtain ⟨r, u, rfl⟩ := hsurj x
    obtain ⟨s, v, rfl⟩ := hsurj y
    rw [hCk]
    refine ((hB r s h).toPt (v - u)).trans ?_
    have h1 : nrm (pos L u + oh_site r - (pos L v + oh_site s)) ≤ L * nrm (v - u) + 2 * L := by
      rw [show pos L u + oh_site r - (pos L v + oh_site s) = pos L (-(v - u)) + (oh_site r - oh_site s) by rw [neg_sub, pos_sub]; abel]
      refine (nrm_add_le _ _).trans (add_le_add (le_of_eq ?_) (nrm_site_sub r s))
      rw [nrm_pos, nrm_neg]
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB0
    have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hb hL0).le
    have h3 : b / L * (L * nrm (v - u) + 2 * L) = b * nrm (v - u) + 2 * b := by field_simp
    rw [neg_mul]
    linarith

end BKer

end PCMMassGap
