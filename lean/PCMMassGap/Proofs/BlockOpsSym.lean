-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsData

/-!
# Block operators, tool 1: the symbol

The symbol at real momenta is a ring homomorphism, it determines the kernel, and the two sampling maps act on it by `p ↦ L p` and by the mean over
the aliases.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

variable {f g : BKer} {a C : ℝ}

/-- The character of the lattice at the momentum `p`. -/
noncomputable def chr (p : ℝ × ℝ) (x : LatticeSite) : ℂ := Complex.exp (Complex.I * ((p.1 * x.1 + p.2 * x.2 : ℝ) : ℂ))

lemma sym_eq (f : BKer) (p : ℝ × ℝ) : sym f p = ∑' x, (f x : ℂ) * chr p x := rfl

@[simp] lemma norm_chr (p : ℝ × ℝ) (x : LatticeSite) : ‖chr p x‖ = 1 := by
  rw [chr, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

lemma chr_add (p : ℝ × ℝ) (x y : LatticeSite) : chr p (x + y) = chr p x * chr p y := by
  rw [chr, chr, chr, ← Complex.exp_add]; congr 1
  push_cast [Prod.fst_add, Prod.snd_add]; ring

lemma chr_zero (p : ℝ × ℝ) : chr p 0 = 1 := by simp [chr]

lemma chr_neg (p : ℝ × ℝ) (x : LatticeSite) : chr p (-x) = (starRingEnd ℂ) (chr p x) := by
  rw [chr, chr, ← Complex.exp_conj]; congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast [Prod.fst_neg, Prod.snd_neg]; ring

lemma norm_term (f : BKer) (p : ℝ × ℝ) (x : LatticeSite) : ‖(f x : ℂ) * chr p x‖ = |f x| := by
  rw [norm_mul, norm_chr, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma summable_sym (f : BKer) (p : ℝ × ℝ) : Summable fun x => (f x : ℂ) * chr p x :=
  Summable.of_norm (f.summ.congr fun x => (norm_term f p x).symm)

lemma norm_sym_le (h : Bd 0 C f) (p : ℝ × ℝ) : ‖sym f p‖ ≤ C := by
  have h1 : ∑' x, |f x| ≤ C := by simpa using h.tsum_le
  exact (tsum_of_norm_bounded f.summ.hasSum fun x => (norm_term f p x).le).trans h1

lemma sym_add (f g : BKer) (p : ℝ × ℝ) : sym (f + g) p = sym f p + sym g p := by
  rw [sym_eq, sym_eq, sym_eq, ← (summable_sym f p).tsum_add (summable_sym g p)]
  exact tsum_congr fun x => by rw [add_apply]; push_cast; ring

lemma sym_mul (f g : BKer) (p : ℝ × ℝ) : sym (f * g) p = sym f p * sym g p := by
  have hs : Summable fun q : LatticeSite × LatticeSite => (f q.1 : ℂ) * g (q.2 - q.1) * chr p q.2 := by
    refine Summable.of_norm ((summable_pair f g).congr fun q => ?_)
    rw [norm_mul, norm_mul, norm_chr, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  calc sym (f * g) p = ∑' x, ∑' z, (f z : ℂ) * g (x - z) * chr p x := tsum_congr fun x => by
        rw [mul_apply, Complex.ofReal_tsum, ← tsum_mul_right]
        exact tsum_congr fun z => by rw [Complex.ofReal_mul]; rfl
    _ = ∑' z, ∑' x, (f z : ℂ) * g (x - z) * chr p x :=
        Summable.tsum_comm (f := fun z x => (f z : ℂ) * g (x - z) * chr p x) hs
    _ = ∑' z, (f z : ℂ) * chr p z * sym g p := tsum_congr fun z => by
        rw [sym_eq, ← tsum_mul_left, ← (Equiv.addRight z).tsum_eq]
        refine tsum_congr fun x => ?_
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
        rw [chr_add]; ring
    _ = _ := by rw [tsum_mul_right]; rfl

lemma sym_sh (v : LatticeSite) (p : ℝ × ℝ) : sym (sh v) p = Complex.exp (Complex.I * ((p.1 * v.1 + p.2 * v.2 : ℝ) : ℂ)) := by
  rw [sym_eq, tsum_eq_single v fun x hx => by simp [sh_apply, hx]]
  simp [sh_apply, chr]

lemma sym_one (p : ℝ × ℝ) : sym 1 p = 1 := by
  rw [← sh_zero, sym_sh]; simp

lemma sym_zero (p : ℝ × ℝ) : sym 0 p = 0 := by simp [sym_eq]

lemma sym_cst (r : ℝ) (p : ℝ × ℝ) : sym (cst r) p = r := by
  rw [sym_eq, tsum_eq_single 0 fun x hx => by simp [cst_apply, hx]]
  simp [cst_apply, chr_zero]

lemma sym_neg (f : BKer) (p : ℝ × ℝ) : sym (-f) p = -sym f p := by
  rw [eq_neg_iff_add_eq_zero, ← sym_add, neg_add_cancel, sym_zero]

lemma sym_sub (f g : BKer) (p : ℝ × ℝ) : sym (f - g) p = sym f p - sym g p := by
  rw [sub_eq_add_neg, sym_add, sym_neg, sub_eq_add_neg]

/-- The symbol at a fixed momentum as a ring homomorphism. -/
noncomputable def symHom (p : ℝ × ℝ) : BKer →+* ℂ where
  toFun f := sym f p
  map_one' := sym_one p
  map_mul' f g := sym_mul f g p
  map_zero' := sym_zero p
  map_add' f g := sym_add f g p

lemma symHom_apply (f : BKer) (p : ℝ × ℝ) : symHom p f = sym f p := rfl

lemma sym_sum {ι : Type*} (s : Finset ι) (F : ι → BKer) (p : ℝ × ℝ) : sym (∑ i ∈ s, F i) p = ∑ i ∈ s, sym (F i) p :=
  map_sum (symHom p) F s

lemma sym_pow (f : BKer) (k : ℕ) (p : ℝ × ℝ) : sym (f ^ k) p = sym f p ^ k := map_pow (symHom p) f k

lemma sym_star (f : BKer) (p : ℝ × ℝ) : sym (star f) p = (starRingEnd ℂ) (sym f p) := by
  rw [sym_eq, sym_eq, Complex.conj_tsum, ← (Equiv.neg LatticeSite).tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [Equiv.neg_apply, star_apply, neg_neg]
  rw [chr_neg, map_mul, Complex.conj_ofReal]

/-- A symmetric kernel has a real symbol. -/
lemma sym_im_eq_zero (h : star f = f) (p : ℝ × ℝ) : (sym f p).im = 0 := by
  have h1 := sym_star f p
  rw [h] at h1
  exact Complex.conj_eq_iff_im.1 h1.symm

lemma sym_re_eq (h : star f = f) (p : ℝ × ℝ) : (((sym f p).re : ℝ) : ℂ) = sym f p :=
  Complex.ext (by simp) (by simp [sym_im_eq_zero h p])

lemma sym_dd (k : Fin 2) (p : ℝ × ℝ) : sym (dd k) p = Complex.exp (Complex.I * ((if k = 0 then p.1 else p.2 : ℝ) : ℂ)) - 1 := by
  rw [dd, sym_sub, sym_one, sym_sh]
  fin_cases k <;> simp [unitAxisStep]

lemma sym_star_dd_mul (k : Fin 2) (p : ℝ × ℝ) :
    sym (star (dd k) * dd k) p = ((2 - 2 * Real.cos (if k = 0 then p.1 else p.2) : ℝ) : ℂ) := by
  rw [sym_mul, sym_star, sym_dd]
  set t : ℝ := if k = 0 then p.1 else p.2
  rw [map_sub, map_one, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have h1 : Complex.exp (-Complex.I * t) * Complex.exp (Complex.I * t) = 1 := by rw [← Complex.exp_add]; simp
  have h2 : Complex.exp (Complex.I * t) + Complex.exp (-Complex.I * t) = 2 * Complex.cos t := by
    rw [Complex.cos]; ring_nf
  push_cast
  linear_combination h1 - h2

lemma sym_lap (p : ℝ × ℝ) : sym lap p = lapR p := by
  rw [lap, sym_sum, Fin.sum_univ_two, sym_star_dd_mul, sym_star_dd_mul, lapR]
  simp

/-! ### Fourier coefficients -/

open MeasureTheory in
/-- One period of the momenta. -/
noncomputable def perM : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)

open MeasureTheory in
instance : IsFiniteMeasure perM := ⟨by simp [perM]⟩

open MeasureTheory in
lemma perM_univ : (perM.prod perM).real Set.univ = (2 * Real.pi) ^ 2 := by
  have h1 : perM.real Set.univ = 2 * Real.pi := by
    simp only [perM, Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
    rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
  rw [← Set.univ_prod_univ, measureReal_prod_prod, h1, sq]

open MeasureTheory in
lemma integral_perM (n : ℤ) : ∫ t, Complex.exp (Complex.I * ((t * n : ℝ) : ℂ)) ∂perM = if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [perM, ← intervalIntegral.integral_of_le hle]
  by_cases hn : n = 0
  · subst hn; simp; ring
  · rw [ite_eq_right hn]
    have hc : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hn)
    have h1 : (fun t : ℝ => Complex.exp (Complex.I * ((t * n : ℝ) : ℂ))) = fun t : ℝ => Complex.exp (Complex.I * n * t) := by
      funext t; congr 1; push_cast; ring
    rw [h1, integral_exp_mul_complex hc, div_eq_zero_iff]
    left
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n, by push_cast; ring⟩

lemma continuous_chr (x : LatticeSite) : Continuous fun p : ℝ × ℝ => chr p x := by
  unfold chr; fun_prop

open MeasureTheory in
lemma integral_chr (x : LatticeSite) : ∫ p, chr p x ∂(perM.prod perM) = if x = 0 then (((2 * Real.pi) ^ 2 : ℝ) : ℂ) else 0 := by
  have h1 : (fun p : ℝ × ℝ => chr p x) = fun p : ℝ × ℝ =>
      Complex.exp (Complex.I * ((p.1 * x.1 : ℝ) : ℂ)) * Complex.exp (Complex.I * ((p.2 * x.2 : ℝ) : ℂ)) := by
    funext p; rw [chr, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [h1, integral_prod_mul (fun t : ℝ => Complex.exp (Complex.I * ((t * x.1 : ℝ) : ℂ)))
    (fun t : ℝ => Complex.exp (Complex.I * ((t * x.2 : ℝ) : ℂ))), integral_perM, integral_perM]
  by_cases h2 : x.1 = 0 <;> by_cases h3 : x.2 = 0 <;> simp [h2, h3, Prod.ext_iff, sq]

open MeasureTheory in
/-- The values of the kernel are the Fourier coefficients of the symbol. -/
lemma integral_sym (f : BKer) (y : LatticeSite) :
    ∫ p, sym f p * chr p (-y) ∂(perM.prod perM) = (((2 * Real.pi) ^ 2 * f y : ℝ) : ℂ) := by
  have h1 : ∀ p, sym f p * chr p (-y) = ∑' x, (f x : ℂ) * chr p (x - y) := fun p => by
    rw [sym_eq, ← tsum_mul_right]
    exact tsum_congr fun x => by rw [sub_eq_add_neg, chr_add]; ring
  simp only [h1]
  have hint : ∀ x, Integrable (fun p => (f x : ℂ) * chr p (x - y)) (perM.prod perM) := fun x =>
    Integrable.of_bound (C := |f x|) ((continuous_const.mul (continuous_chr _)).aestronglyMeasurable)
      (Eventually.of_forall fun p => (by rw [norm_mul, norm_chr, mul_one, Complex.norm_real, Real.norm_eq_abs]))
  have hsum : Summable fun x => ∫ p, ‖(f x : ℂ) * chr p (x - y)‖ ∂(perM.prod perM) := by
    refine (f.summ.mul_left ((2 * Real.pi) ^ 2)).congr fun x => ?_
    have : ∀ p, ‖(f x : ℂ) * chr p (x - y)‖ = |f x| := fun p => by
      rw [norm_mul, norm_chr, mul_one, Complex.norm_real, Real.norm_eq_abs]
    simp only [this, integral_const, smul_eq_mul, perM_univ]
  rw [← integral_tsum_of_summable_integral_norm hint hsum, tsum_eq_single y]
  · rw [integral_const_mul, integral_chr, sub_self, ite_eq_left rfl]; push_cast; ring
  · intro x hx
    rw [integral_const_mul, integral_chr, ite_eq_right (sub_ne_zero.2 hx), mul_zero]

open MeasureTheory in
/-- A kernel is bounded by the supremum of its symbol. -/
lemma abs_le_of_sym {B : ℝ} (h : ∀ p, ‖sym f p‖ ≤ B) (x : LatticeSite) : |f x| ≤ B := by
  have h1 := norm_integral_le_of_norm_le_const (μ := perM.prod perM) (f := fun p => sym f p * chr p (-x)) (C := B)
    (Eventually.of_forall fun p => by rw [norm_mul, norm_chr, mul_one]; exact h p)
  rw [integral_sym, perM_univ, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi) ^ 2), mul_comm B] at h1
  exact le_of_mul_le_mul_left h1 (by positivity)

/-- The symbol determines the kernel. -/
theorem sym_injective : Function.Injective sym := by
  intro f g h
  rw [← sub_eq_zero]
  ext x
  have h1 := abs_le_of_sym (f := f - g) (B := 0) (fun p => by rw [sym_sub, h, sub_self, norm_zero]) x
  exact abs_nonpos_iff.1 h1

lemma sym_ext (h : ∀ p, sym f p = sym g p) : f = g := sym_injective (funext h)

/-! ### The two scales -/

lemma chr_pos (L : ℕ) (p : ℝ × ℝ) (y : LatticeSite) : chr p (pos L y) = chr (L * p.1, L * p.2) y := by
  rw [chr, chr]; congr 2; simp only [pos]; push_cast; ring

lemma sym_up {L : ℕ} (hL : L ≠ 0) (F : BKer) (p : ℝ × ℝ) : sym (up L F) p = sym F (L * p.1, L * p.2) := by
  rw [sym_eq, sym_eq, ← (@pos_injective L ⟨hL⟩).tsum_eq]
  · exact tsum_congr fun y => by rw [up_pos hL, chr_pos]
  · intro z hz
    by_contra h
    exact hz (by simp only [up_off hL F fun y hy => h ⟨y, hy⟩, Complex.ofReal_zero, zero_mul])

/-- The sum of the characters of a cyclic group. -/
lemma sum_root {L : ℕ} (hL : L ≠ 0) (n : ℤ) :
    ∑ l ∈ Finset.range L, Complex.exp (Complex.I * ((2 * Real.pi * l / L * n : ℝ) : ℂ)) = if (L : ℤ) ∣ n then (L : ℂ) else 0 := by
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  set q : ℂ := Complex.exp (Complex.I * ((2 * Real.pi / L * n : ℝ) : ℂ)) with hq
  have h1 : ∀ l : ℕ, Complex.exp (Complex.I * ((2 * Real.pi * l / L * n : ℝ) : ℂ)) = q ^ l := fun l => by
    rw [hq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp only [h1]
  have hqL : q ^ L = 1 := by
    rw [hq, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨n, by push_cast; field_simp⟩
  have hq1 : q = 1 ↔ (L : ℤ) ∣ n := by
    rw [hq, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h2 : ((2 * Real.pi / L * n : ℝ) : ℂ) = ((k * (2 * Real.pi) : ℝ) : ℂ) := by
        have h3 : Complex.I * ((2 * Real.pi / L * n : ℝ) : ℂ) = Complex.I * ((k * (2 * Real.pi) : ℝ) : ℂ) := by
          rw [hk]; push_cast; ring
        exact mul_left_cancel₀ Complex.I_ne_zero h3
      have h3 : 2 * Real.pi / L * n = k * (2 * Real.pi) := by exact_mod_cast h2
      have hL1 : (L : ℝ) ≠ 0 := by exact_mod_cast hL
      have hpi := Real.pi_pos.ne'
      field_simp at h3
      exact_mod_cast (by linarith : (n : ℝ) = L * k)
    · rintro ⟨k, rfl⟩
      exact ⟨k, by push_cast; field_simp⟩
  split_ifs with h
  · rw [hq1.2 h]; simp
  · have h2 := mul_neg_geom_sum q L
    rw [hqL, sub_self] at h2
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd (hq1.1 (sub_eq_zero.1 h3).symm) h
    · exact h3

/-- The symbol of the restriction to the sublattice: the mean over the aliases. -/
theorem sym_dn {L : ℕ} (hL : L ≠ 0) (f : BKer) (p : ℝ × ℝ) :
    sym (dn L f) p = (1 / (L : ℂ) ^ 2) * ∑ l ∈ Finset.range L ×ˢ Finset.range L,
      sym f ((p.1 + 2 * Real.pi * l.1) / L, (p.2 + 2 * Real.pi * l.2) / L) := by
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  have hL1 : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  have h1 : ∀ (l : ℕ × ℕ) (x : LatticeSite), chr ((p.1 + 2 * Real.pi * l.1) / L, (p.2 + 2 * Real.pi * l.2) / L) x =
      chr (p.1 / L, p.2 / L) x * (Complex.exp (Complex.I * ((2 * Real.pi * l.1 / L * x.1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * l.2 / L * x.2 : ℝ) : ℂ))) := fun l x => by
    rw [chr, chr, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : ∑ l ∈ Finset.range L ×ˢ Finset.range L, sym f ((p.1 + 2 * Real.pi * l.1) / L, (p.2 + 2 * Real.pi * l.2) / L) =
      ∑' x : LatticeSite, (f x : ℂ) * (chr (p.1 / L, p.2 / L) x *
        ((if (L : ℤ) ∣ x.1 then (L : ℂ) else 0) * (if (L : ℤ) ∣ x.2 then (L : ℂ) else 0))) := by
    simp only [sym_eq]
    rw [← Summable.tsum_finsetSum fun l _ => summable_sym f _]
    refine tsum_congr fun x => ?_
    simp only [h1]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_product, ← sum_root hL, ← sum_root hL, Finset.sum_mul_sum]
  rw [h2, ← tsum_mul_left, sym_eq]
  symm
  rw [← (@pos_injective L ⟨hL⟩).tsum_eq]
  · refine tsum_congr fun y => ?_
    have h5 : (L : ℤ) ∣ (pos L y).1 := ⟨y.1, rfl⟩
    have h6 : (L : ℤ) ∣ (pos L y).2 := ⟨y.2, rfl⟩
    rw [dn_apply hL, chr_pos, ite_eq_left h5, ite_eq_left h6]
    rw [show ((L : ℝ) * (p.1 / L, p.2 / L).1, (L : ℝ) * (p.1 / L, p.2 / L).2) = p by ext <;> simp <;> field_simp]
    field_simp
  · intro x hx
    by_contra h
    refine hx ?_
    by_cases h3 : (L : ℤ) ∣ x.1
    · by_cases h4 : (L : ℤ) ∣ x.2
      · obtain ⟨u, hu⟩ := h3
        obtain ⟨v, hv⟩ := h4
        exact absurd ⟨(u, v), Prod.ext hu.symm hv.symm⟩ h
      · simp [h4]
    · simp [h3]

/-- The symbol is Lipschitz, with a constant given by the exponential moment. -/
lemma sym_lipschitz (ha : 0 < a) (h : Bd a C f) (p p' : ℝ × ℝ) : ‖sym f p - sym f p'‖ ≤ C / a * (|p.1 - p'.1| + |p.2 - p'.2|) := by
  have h1 : ∀ x, ‖(f x : ℂ) * chr p x - (f x : ℂ) * chr p' x‖ ≤
      |f x| * Real.exp (a * nrm x) * ((|p.1 - p'.1| + |p.2 - p'.2|) / a) := fun x => by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h2 : chr p x - chr p' x = chr p' x * (Complex.exp (Complex.I * (((p.1 - p'.1) * x.1 + (p.2 - p'.2) * x.2 : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, chr, chr, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [h2, norm_mul, norm_chr, one_mul]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs]
    have h3 : |(p.1 - p'.1) * x.1 + (p.2 - p'.2) * x.2| ≤ (|p.1 - p'.1| + |p.2 - p'.2|) * nrm x := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, nrm]
      nlinarith [abs_nonneg (p.1 - p'.1), abs_nonneg (p.2 - p'.2), abs_nonneg (x.1 : ℝ), abs_nonneg (x.2 : ℝ)]
    have h4 : a * nrm x ≤ Real.exp (a * nrm x) := by linarith [Real.add_one_le_exp (a * nrm x)]
    refine h3.trans ?_
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (|p.1 - p'.1| + |p.2 - p'.2|) / a by positivity)
    calc _ = (|p.1 - p'.1| + |p.2 - p'.2|) / a * (a * nrm x) := by field_simp
      _ ≤ _ := h5.trans (le_of_eq (mul_comm _ _))
  rw [sym_eq, sym_eq, ← (summable_sym f p).tsum_sub (summable_sym f p')]
  refine (tsum_of_norm_bounded (h.summable.mul_right _).hasSum h1).trans ?_
  rw [tsum_mul_right]
  calc _ ≤ C * ((|p.1 - p'.1| + |p.2 - p'.2|) / a) := mul_le_mul_of_nonneg_right h.tsum_le (by positivity)
    _ = _ := by ring

end BKer

end PCMMassGap
