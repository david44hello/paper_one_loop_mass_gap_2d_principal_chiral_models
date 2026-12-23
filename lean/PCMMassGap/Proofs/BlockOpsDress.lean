-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsPos

/-!
# Block operators, step 5: the curl term and the square root (`[SharpO4, p. 37]`)

With `Δ = det b` the inverse of `β + λ β c* c β` is `b - λ Δ (Δ + λ K)⁻¹ c* c`, because `Δ (c β c*) = K`. The root of a positive two by two matrix
`M` is `(M + √det M) / √(tr M + 2 √det M)`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

variable {prof : SmoothL5Profile1D} {K π : ℕ → ℕ → BKer} {b β : ℕ → ℕ → Matrix (Fin 2) (Fin 2) BKer} {w : ℕ → ℕ → Fin 2 → BKer}

/-! ### Matrix algebra over a commutative ring -/

section Alg

variable {R : Type*} [CommRing R]

lemma og_det_smul_inv {b β : Matrix (Fin 2) (Fin 2) R} (h : b * β = 1) : b.det • β = b.adjugate := by
  have h1 : b.adjugate * (b * β) = b.adjugate := by rw [h, Matrix.mul_one]
  rwa [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at h1

/-- A rank one change of a two by two matrix and its inverse. -/
lemma og_rank_one {b β : Matrix (Fin 2) (Fin 2) R} {c : Matrix (Fin 1) (Fin 2) R} {e : Matrix (Fin 2) (Fin 1) R} {k l g : R} (h : b * β = 1)
    (hk : c * β * e = k • (1 : Matrix (Fin 1) (Fin 1) R)) (hg : l - g - g * l * k = 0) :
    (b - g • (e * c)) * (β + l • (β * e * (c * β))) = 1 := by
  have h1 : b * (β * e * (c * β)) = e * (c * β) := by
    rw [Matrix.mul_assoc β, ← Matrix.mul_assoc b, h, Matrix.one_mul]
  have h2 : e * c * (β * e * (c * β)) = k • (e * (c * β)) := by
    rw [Matrix.mul_assoc e, ← Matrix.mul_assoc c, ← Matrix.mul_assoc c, hk, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, h, h1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, h2,
    Matrix.mul_assoc e c β, smul_smul, smul_smul]
  have h3 : (l - g - g * l * k) • (e * (c * β)) = 0 := by rw [hg, zero_smul]
  rw [sub_smul, sub_smul] at h3
  rw [← sub_eq_zero, ← h3]; abel

/-- Cayley and Hamilton for a two by two matrix, in the form of the square root. -/
lemma og_root_sq {M : Matrix (Fin 2) (Fin 2) R} {r g : R} (hr : r * r = M 0 0 * M 1 1 - M 0 1 * M 1 0)
    (hg : g * g * (M 0 0 + M 1 1 + (r + r)) = 1) : (g • (M + r • 1)) * (g • (M + r • 1)) = M := by
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination g * g * hr + M 0 0 * hg
  · linear_combination M 0 1 * hg
  · linear_combination M 1 0 * hg
  · linear_combination g * g * hr + M 1 1 * hg

end Alg

/-! ### Symbols -/

lemma og_re_mul {f : BKer} (hf : star f = f) (g : BKer) (p : ℝ × ℝ) : (sym (f * g) p).re = (sym f p).re * (sym g p).re := by
  rw [sym_mul, Complex.mul_re, sym_im_eq_zero hf, zero_mul, sub_zero]

lemma og_re_add (f g : BKer) (p : ℝ × ℝ) : (sym (f + g) p).re = (sym f p).re + (sym g p).re := by rw [sym_add, Complex.add_re]

lemma og_re_sub (f g : BKer) (p : ℝ × ℝ) : (sym (f - g) p).re = (sym f p).re - (sym g p).re := by rw [sym_sub, Complex.sub_re]

lemma og_re_cst (r : ℝ) (p : ℝ × ℝ) : (sym (cst r) p).re = r := by rw [sym_cst, Complex.ofReal_re]

lemma og_re_star_mul (f : BKer) (p : ℝ × ℝ) : 0 ≤ (sym (star f * f) p).re := by
  rw [sym_mul, sym_star, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]; exact Complex.normSq_nonneg _

/-- The symbols of a uniform family are bounded. -/
lemma og_ub_bound {F : ℕ → ℕ → BKer} (hF : UB F) : ∃ C > 0, ∀ᶠ L in atTop, ∀ h p, (sym (F L h) p).re ≤ C := by
  obtain ⟨a, ha, C, hC⟩ := hF
  refine ⟨max C 1, by positivity, hC.mono fun L hL h p => ?_⟩
  exact ((Complex.re_le_norm _).trans (norm_sym_le ((hL.1 h).mono ha.le le_rfl) p)).trans (le_max_left _ _)

/-- The inverse of a symbol in `(0, C]` is at least `1 / C`. -/
lemma og_inv_lower {f g : BKer} {C : ℝ} {p : ℝ × ℝ} (hf : star f = f) (hfg : f * g = 1) (h0 : 0 < (sym f p).re) (hC : (sym f p).re ≤ C) :
    1 / C ≤ (sym g p).re := by
  have h1 : (sym f p).re * (sym g p).re = 1 := by rw [← og_re_mul hf, hfg, sym_one, Complex.one_re]
  rw [show (sym g p).re = 1 / (sym f p).re by field_simp; linarith]
  exact one_div_le_one_div_of_le h0 hC

lemma og_lamAt_ub (lam : ℝ) : UB fun _ h => lamAt lam h := by
  refine ((UB.cst lam).zeroCase ⟨1, one_pos, _, Bd.zero 1⟩).congr (Eventually.of_forall fun L h => ?_)
  unfold lamAt; split_ifs <;> simp [cst_zero]

lemma og_curl_ub (i j : Fin 2) : UB fun _ _ => (Cmᴴ * Cm) i j := by
  have h : ∀ j, UB fun _ _ => Cm 0 j := fun j => by
    fin_cases j
    · simpa [Cm] using (UB.dd 1).neg
    · simpa [Cm] using UB.dd 0
  simpa [Matrix.mul_apply] using (h i).star.mul (h j)

lemma og_star_det {b : Matrix (Fin 2) (Fin 2) BKer} (hb : bᴴ = b) :
    star (b 0 0 * b 1 1 - b 0 1 * b 1 0) = b 0 0 * b 1 1 - b 0 1 * b 1 0 := by
  have h : ∀ i j, star (b i j) = b j i := fun i j => by rw [← Matrix.conjTranspose_apply, hb]
  rw [star_sub, star_mul, star_mul, h, h, h, h]; ring

lemma og_star_tr {b : Matrix (Fin 2) (Fin 2) BKer} (hb : bᴴ = b) : star (b 0 0 + b 1 1) = b 0 0 + b 1 1 := by
  have h : ∀ i j, star (b i j) = b j i := fun i j => by rw [← Matrix.conjTranspose_apply, hb]
  rw [star_add, h, h]

/-- `Δ (c β c*) = K`. -/
lemma og_curl_quad {b β : Matrix (Fin 2) (Fin 2) BKer} {K : BKer} (h : b * β = 1)
    (hK : Dmᴴ * (b * Dm) = K • (1 : Matrix (Fin 1) (Fin 1) BKer)) : b.det * (Cm * β * Cmᴴ) 0 0 = K := by
  have h1 : b.det * (Cm * β * Cmᴴ) 0 0 = (Cm * b.adjugate * Cmᴴ) 0 0 := by
    rw [← og_det_smul_inv h, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  have h2 : (Dmᴴ * (b * Dm)) 0 0 = K := by rw [hK]; simp
  rw [h1, ← h2, Matrix.adjugate_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Cm, Dm]
  ring

/-- The dressed edge operator, uniformly positive. -/
theorem exists_dressed (hK : PrecData prof K π) (hb : LiftData K b β w) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ bt : ℕ → ℕ → Matrix (Fin 2) (Fin 2) BKer, (∀ i j, UB fun L h => bt L h i j) ∧ (∀ L, bt L 0 = 1) ∧
      (∀ᶠ L in atTop, ∀ h, (bt L h)ᴴ = bt L h ∧ bt L h * drs lam β L h = 1 ∧ drs lam β L h * bt L h = 1) ∧
      (∃ c > 0, ∀ᶠ L in atTop, ∀ h p, c ≤ (sym (bt L h 0 0 + bt L h 1 1) p).re) ∧
      (∃ c > 0, ∀ᶠ L in atTop, ∀ h p, c ≤ (sym (bt L h 0 0 * bt L h 1 1 - bt L h 0 1 * bt L h 1 0) p).re) := by
  obtain ⟨c1, hc1, hdet⟩ := hb.b_det
  obtain ⟨c2, hc2, htr⟩ := hb.b_tr
  obtain ⟨c3, hc3, hKl⟩ := hK.K_lower
  -- the determinant `Δ` and the sum `Δ + λ K`
  let Δ : ℕ → ℕ → BKer := fun L h => b L h 0 0 * b L h 1 1 - b L h 0 1 * b L h 1 0
  let F : ℕ → ℕ → BKer := fun L h => Δ L h + lamAt lam h * K L h
  have hΔ : UB Δ := ((hb.b_ub 0 0).mul (hb.b_ub 1 1)).sub ((hb.b_ub 0 1).mul (hb.b_ub 1 0))
  have hF : UB F := hΔ.add ((og_lamAt_ub lam).mul hK.K_ub)
  have hl0 : ∀ h : ℕ, 0 ≤ (if h = 0 then 0 else lam) := fun h => by split_ifs <;> simp [hlam]
  have hFl : ∀ᶠ L in atTop, ∀ h p, c1 ≤ (sym (F L h) p).re := by
    filter_upwards [hdet, hKl] with L h1 h2 h p
    have h3 : 0 ≤ (sym (K L h) p).re :=
      (mul_nonneg hc3.le (by unfold lapR; linarith [Real.cos_le_one p.1, Real.cos_le_one p.2])).trans (h2 h p)
    simp only [F, lamAt]
    rw [og_re_add, og_re_mul (star_cst _), og_re_cst]
    exact (h1 h p).trans (le_add_of_nonneg_right (mul_nonneg (hl0 h) h3))
  have hFs : ∀ᶠ L in atTop, ∀ h, star (F L h) = F L h := by
    filter_upwards [hb.b_herm, hK.K_star] with L h1 h2 h
    simp only [F, Δ, lamAt]
    rw [star_add, og_star_det (h1 h), star_mul, star_cst, h2, mul_comm (K L h)]
  obtain ⟨G, hG, hFG⟩ := exists_inverse_ub hF ⟨hFs, c1, hc1, hFl⟩
  obtain ⟨C1, hC1, hFu⟩ := og_ub_bound hF
  obtain ⟨C2, hC2, hΔu⟩ := og_ub_bound hΔ
  let bt : ℕ → ℕ → Matrix (Fin 2) (Fin 2) BKer := fun L h => b L h - (lamAt lam h * Δ L h * G L h) • (Cmᴴ * Cm)
  have hmul : ∀ᶠ L in atTop, ∀ h, bt L h * drs lam β L h = 1 := by
    filter_upwards [hb.b_mul, hb.div, hFG] with L h1 h2 h3 h
    have h4 := og_curl_quad (h1 h) (h2 h)
    have h5 : Cm * β L h * Cmᴴ = ((Cm * β L h * Cmᴴ) 0 0) • (1 : Matrix (Fin 1) (Fin 1) BKer) := by
      ext1 i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
    refine og_rank_one (h1 h) h5 ?_
    have h6 := (h3 h).1
    rw [Matrix.det_fin_two] at h4
    simp only [F, Δ] at h6 ⊢
    linear_combination (-lamAt lam h) * h6 - lamAt lam h * lamAt lam h * G L h * h4
  have hherm : ∀ᶠ L in atTop, ∀ h, (bt L h)ᴴ = bt L h := by
    filter_upwards [hb.b_herm, hFG] with L h1 h2 h
    simp only [bt]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h1, star_mul,
      star_mul, (h2 h).2, og_star_det (h1 h), lamAt, star_cst]
    congr 2; ring
  -- `det b̃ = Δ² (Δ + λ K)⁻¹`
  have hdt : ∀ᶠ L in atTop, ∀ h, bt L h 0 0 * bt L h 1 1 - bt L h 0 1 * bt L h 1 0 = Δ L h * (Δ L h * G L h) := by
    filter_upwards [hb.div, hFG] with L h1 h2 h
    have h3 : (Dmᴴ * (b L h * Dm)) 0 0 = K L h := by rw [h1]; simp
    have h4 := (h2 h).1
    simp only [F] at h4
    rw [← h3] at h4
    simp only [bt, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Cm, Dm] at h4 ⊢
    simp only [Δ] at h4 ⊢
    linear_combination -(b L h 0 0 * b L h 1 1 - b L h 0 1 * b L h 1 0) * h4
  have hdl : ∀ᶠ L in atTop, ∀ h p, c1 * (c1 * (1 / C1)) ≤ (sym (bt L h 0 0 * bt L h 1 1 - bt L h 0 1 * bt L h 1 0) p).re := by
    filter_upwards [hdt, hb.b_herm, hdet, hFs, hFl, hFu, hFG] with L h1 h2 h3 h4 h5 h6 h7 h p
    have h8 := og_inv_lower (h4 h) (h7 h).1 (hc1.trans_le (h5 h p)) (h6 h p)
    have h9 := h3 h p
    rw [h1, og_re_mul (og_star_det (h2 h)), og_re_mul (og_star_det (h2 h))]
    have h10 : c1 * (1 / C1) ≤ (sym (Δ L h) p).re * (sym (G L h) p).re := mul_le_mul h9 h8 (by positivity) (hc1.le.trans h9)
    exact mul_le_mul h9 h10 (by positivity) (hc1.le.trans h9)
  refine ⟨bt, fun i j => ?_, fun L => ?_, ?_, ⟨c1 * (c1 * (1 / C1)) * (1 / C2 * c2), by positivity, ?_⟩,
    ⟨c1 * (c1 * (1 / C1)), by positivity, hdl⟩⟩
  · simp only [bt, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hb.b_ub i j).sub ((((og_lamAt_ub lam).mul hΔ).mul hG).mul (og_curl_ub i j))
  · simp only [bt, lamAt, ite_true, cst_zero, zero_mul, zero_smul, sub_zero]; exact hb.b_zero L
  · filter_upwards [hmul, hherm] with L h1 h2 h
    exact ⟨h2 h, h1 h, mul_eq_one_comm.1 (h1 h)⟩
  -- `tr b̃ = det b̃ tr (β + λ β c* c β)` and `tr β = det β tr b`
  · filter_upwards [hmul, hherm, hdl, hb.b_mul, hb.β_mul, hb.b_herm, hb.β_herm, hdet, hΔu, htr] with L h1 h2 h3 h4 h4' h5 h6 h7 h8 h9 h p
    have e1 := og_det_smul_inv (h1 h)
    have e2 := og_det_smul_inv (h4' h)
    have e3 : (β L h * Cmᴴ) = (Cm * β L h)ᴴ := by rw [Matrix.conjTranspose_mul, h6]
    rw [Matrix.det_fin_two, Matrix.adjugate_fin_two] at e1 e2
    have t1 : bt L h 0 0 + bt L h 1 1 = (bt L h 0 0 * bt L h 1 1 - bt L h 0 1 * bt L h 1 0) *
        (drs lam β L h 0 0 + drs lam β L h 1 1) := by
      have a1 := congrFun (congrFun e1 0) 0
      have a2 := congrFun (congrFun e1 1) 1
      simp at a1 a2
      linear_combination -a1 - a2
    have t2 : β L h 0 0 + β L h 1 1 = (β L h 0 0 * β L h 1 1 - β L h 0 1 * β L h 1 0) * (b L h 0 0 + b L h 1 1) := by
      have a1 := congrFun (congrFun e2 0) 0
      have a2 := congrFun (congrFun e2 1) 1
      simp at a1 a2
      linear_combination -a1 - a2
    have t3 : drs lam β L h 0 0 + drs lam β L h 1 1 = β L h 0 0 + β L h 1 1 + lamAt lam h *
        (star ((Cm * β L h) 0 0) * (Cm * β L h) 0 0 + star ((Cm * β L h) 0 1) * (Cm * β L h) 0 1) := by
      simp only [drs, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e3]
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
      ring
    have t4 : (b L h 0 0 * b L h 1 1 - b L h 0 1 * b L h 1 0) * (β L h 0 0 * β L h 1 1 - β L h 0 1 * β L h 1 0) = 1 := by
      rw [← Matrix.det_fin_two, ← Matrix.det_fin_two, ← Matrix.det_mul, h4, Matrix.det_one]
    have t5 := og_inv_lower (og_star_det (h5 h)) t4 (hc1.trans_le (h7 h p)) (h8 h p)
    rw [t1, og_re_mul (og_star_det (h2 h)), t3, og_re_add, t2, og_re_mul (og_star_det (h6 h)), lamAt, og_re_mul (star_cst _), og_re_cst,
      og_re_add (star ((Cm * β L h) 0 0) * (Cm * β L h) 0 0)]
    have t6 := mul_nonneg (hl0 h) (add_nonneg (og_re_star_mul ((Cm * β L h) 0 0) p) (og_re_star_mul ((Cm * β L h) 0 1) p))
    have t7 := mul_le_mul t5 (h9 h p) hc2.le ((by positivity : 0 ≤ 1 / C2).trans t5)
    have t8 : 0 ≤ c1 * (c1 * (1 / C1)) := by positivity
    exact mul_le_mul (h3 h p) (t7.trans (le_add_of_nonneg_right t6)) (by positivity) (t8.trans (h3 h p))

/-- The square root of a uniformly positive two by two matrix. -/
theorem exists_matrix_root {M : ℕ → ℕ → Matrix (Fin 2) (Fin 2) BKer} (hM : ∀ i j, UB fun L h => M L h i j)
    (hs : ∀ᶠ L in atTop, ∀ h, (M L h)ᴴ = M L h)
    (ht : ∃ c > 0, ∀ᶠ L in atTop, ∀ h p, c ≤ (sym (M L h 0 0 + M L h 1 1) p).re)
    (hd : ∃ c > 0, ∀ᶠ L in atTop, ∀ h p, c ≤ (sym (M L h 0 0 * M L h 1 1 - M L h 0 1 * M L h 1 0) p).re) :
    ∃ S : ℕ → ℕ → Matrix (Fin 2) (Fin 2) BKer, (∀ i j, UB fun L h => S L h i j) ∧
      ∀ᶠ L in atTop, ∀ h, (S L h)ᴴ = S L h ∧ S L h * S L h = M L h := by
  obtain ⟨c1, hc1, ht⟩ := ht
  obtain ⟨c2, hc2, hd⟩ := hd
  obtain ⟨r, hr, ⟨hr1, c3, hc3, hr2⟩, hr3⟩ := exists_root_ub (((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0)))
    ⟨hs.mono fun L h1 h => og_star_det (h1 h), c2, hc2, hd⟩
  obtain ⟨s, hs0, ⟨hs1, c4, hc4, hs2⟩, hs3⟩ := exists_root_ub (((hM 0 0).add (hM 1 1)).add (hr.add hr))
    ⟨by
      filter_upwards [hs, hr1] with L h1 h2 h
      rw [star_add, star_add (r L h), h2, og_star_tr (h1 h)], c1, hc1, by
      filter_upwards [ht, hr2] with L h1 h2 h p
      rw [og_re_add, og_re_add (r L h)]
      linarith [h1 h p, h2 h p]⟩
  obtain ⟨g, hg, hg1⟩ := exists_inverse_ub hs0 ⟨hs1, c4, hc4, hs2⟩
  refine ⟨fun L h => g L h • (M L h + r L h • 1), fun i j => ?_, ?_⟩
  · simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    refine hg.mul ((hM i j).add (hr.mul ?_))
    by_cases hij : i = j
    · subst hij; simpa using UB.one
    · simpa [Matrix.one_apply_ne hij] using UB.zero
  · filter_upwards [hs, hr3, hs3, hg1] with L h1 h2 h3 h4 h
    refine ⟨?_, og_root_sq (h2 h).1 ?_⟩
    · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, h1, (h4 h).2, (h2 h).2]
    · rw [← (h3 h).1]
      linear_combination (s L h * g L h + 1) * (h4 h).1

/-- **The dressed edge operator with the root of `b̃ - c₀`.** -/
theorem exists_dress (hK : PrecData prof K π) (hb : LiftData K b β w) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ c0 bt ell, DressData lam c0 β bt ell := by
  obtain ⟨bt, hbt, h0, hinv, ⟨c1, hc1, htr⟩, c2, hc2, hdet⟩ := exists_dressed hK hb hlam
  obtain ⟨C, hC, hup⟩ := og_ub_bound ((hbt 0 0).add (hbt 1 1))
  obtain ⟨c0, hc0, k1, k2, k3⟩ : ∃ c0 > 0, c0 ≤ 1 / 2 ∧ c0 ≤ c1 / 4 ∧ c0 ≤ c2 / (2 * C) :=
    ⟨min (1 / 2) (min (c1 / 4) (c2 / (2 * C))), by positivity, by simp, by simp, by simp⟩
  have k4 : c0 * C ≤ c2 / 2 := by
    calc c0 * C ≤ c2 / (2 * C) * C := mul_le_mul_of_nonneg_right k3 hC.le
      _ = c2 / 2 := by field_simp
  have hone : ∀ i j : Fin 2, UB fun _ _ => (1 : Matrix (Fin 2) (Fin 2) BKer) i j := fun i j => by
    by_cases hij : i = j
    · subst hij; simpa using UB.one
    · simpa [Matrix.one_apply_ne hij] using UB.zero
  obtain ⟨S, hS, hS1⟩ := exists_matrix_root (M := fun L h => bt L h - cst c0 • 1)
    (fun i j => by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (hbt i j).sub ((UB.cst c0).mul (hone i j)))
    (by
      filter_upwards [hinv] with L h1 h
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, (h1 h).1, star_cst])
    ⟨c1 / 2, by positivity, by
      filter_upwards [htr] with L h1 h p
      have h2 : (bt L h - cst c0 • 1) 0 0 + (bt L h - cst c0 • 1) 1 1 = bt L h 0 0 + bt L h 1 1 - (cst c0 + cst c0) := by
        simp; ring
      rw [h2, og_re_sub, og_re_add (cst c0), og_re_cst]
      linarith [h1 h p]⟩
    ⟨c2 / 2, by positivity, by
      filter_upwards [hdet, hup] with L h1 h2 h p
      have h3 : (bt L h - cst c0 • 1) 0 0 * (bt L h - cst c0 • 1) 1 1 - (bt L h - cst c0 • 1) 0 1 * (bt L h - cst c0 • 1) 1 0 =
          bt L h 0 0 * bt L h 1 1 - bt L h 0 1 * bt L h 1 0 - cst c0 * (bt L h 0 0 + bt L h 1 1) + cst c0 * cst c0 := by
        simp; ring
      rw [h3, og_re_add _ (cst c0 * cst c0), og_re_sub, og_re_mul (star_cst _), og_re_mul (star_cst _), og_re_cst]
      nlinarith [h1 h p, mul_le_mul_of_nonneg_left (h2 h p) hc0.le, mul_pos hc0 hc0]⟩
  refine ⟨c0, bt, fun L h => if h = 0 then cst (Real.sqrt (1 - c0)) • 1 else S L h, ?_⟩
  exact {
    hc0 := hc0
    hc1 := by linarith
    bt_ub := hbt
    ell_ub := fun i j => by
      have h1 : ∃ a > 0, ∃ C, Bd a C ((cst (Real.sqrt (1 - c0)) • (1 : Matrix (Fin 2) (Fin 2) BKer)) i j) := by
        by_cases hij : i = j
        · subst hij; exact ⟨1, one_pos, _, by simpa using Bd.cst 1 (Real.sqrt (1 - c0))⟩
        · exact ⟨1, one_pos, 0, by simpa [Matrix.one_apply_ne hij] using Bd.zero 1⟩
      refine ((hS i j).zeroCase h1).congr (Eventually.of_forall fun L h => ?_)
      split_ifs <;> rfl
    bt_mul := hinv.mono fun L h1 h => (h1 h).2.1
    mul_bt := hinv.mono fun L h1 h => (h1 h).2.2
    ell_zero := fun L => by simp
    ell_sq := by
      filter_upwards [hS1] with L h1 h
      by_cases h2 : h = 0
      · subst h2
        have h3 : cst (Real.sqrt (1 - c0)) * cst (Real.sqrt (1 - c0)) = 1 - cst c0 := by
          rw [← cst_mul, Real.mul_self_sqrt (by linarith), cst_sub, cst_one]
        simp only [ite_true]
        rw [h0, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_cst, Matrix.smul_mul, Matrix.one_mul, smul_smul, h3, sub_smul,
          one_smul]
      · simp only [h2, ite_false]
        rw [(h1 h).1, (h1 h).2] }

end BKer

end PCMMassGap
