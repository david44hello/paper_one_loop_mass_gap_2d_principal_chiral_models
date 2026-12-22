-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsStrip

/-!
# Block operators, tool 3: inverse and square root of a positive symbol

If a symmetric kernel has a symbol at least `c > 0`, then its inverse and its square root are kernels with exponential moments, with constants that
depend on `a, C, c` only. For a family the history factor is kept.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

/-! ### Tilted kernels -/

lemma oa_abs_exp_sub_one (t : ℝ) : |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  have h1 := Real.add_one_le_exp t
  have h2 := Real.add_one_le_exp (-t)
  have h3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have h0 := Real.exp_pos t
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith)]
    nlinarith
  · have h4 : Real.exp t ≤ 1 := by rw [Real.exp_le_one_iff]; exact ht
    have h5 : 1 ≤ Real.exp (-t) := by rw [Real.one_le_exp_iff]; linarith
    rw [abs_of_nonpos ht, abs_of_nonpos (by linarith)]
    nlinarith

/-- The kernel `f (x) exp (η . x)` has a symbol close to the one of `f`. -/
lemma oa_tilt {a a' C : ℝ} {f : BKer} (ha : 0 < a) (h0 : 0 ≤ a') (ha' : a' ≤ a / 2) (h : Bd a C f) (η : ℝ × ℝ)
    (h1 : |η.1| ≤ a') (h2 : |η.2| ≤ a') : ∃ g : BKer, (∀ x : LatticeSite, g x = f x * Real.exp (η.1 * x.1 + η.2 * x.2)) ∧
      ∀ p, ‖sym g p - sym f p‖ ≤ 2 * a' / a * C := by
  have ht : ∀ x : LatticeSite, |η.1 * x.1 + η.2 * x.2| ≤ a' * nrm x := fun x => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, nrm, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  have hs : Summable fun x : LatticeSite => |f x * Real.exp (η.1 * x.1 + η.2 * x.2)| := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => ?_) h.summable
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
    refine (le_abs_self _).trans ((ht x).trans (mul_le_mul_of_nonneg_right (by linarith) (nrm_nonneg x)))
  refine ⟨⟨_, hs⟩, fun x => rfl, fun p => ?_⟩
  set g : BKer := ⟨_, hs⟩ with hg
  have hgx : ∀ x : LatticeSite, g x = f x * Real.exp (η.1 * x.1 + η.2 * x.2) := fun x => rfl
  have h3 : ∀ x, ‖(g x : ℂ) * chr p x - (f x : ℂ) * chr p x‖ ≤ 2 * a' / a * (|f x| * Real.exp (a * nrm x)) := fun x => by
    rw [← sub_mul, norm_mul, norm_chr, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hgx,
      show f x * Real.exp (η.1 * x.1 + η.2 * x.2) - f x = f x * (Real.exp (η.1 * x.1 + η.2 * x.2) - 1) by ring, abs_mul]
    have hn := nrm_nonneg x
    have h4 := oa_abs_exp_sub_one (η.1 * x.1 + η.2 * x.2)
    have h5 : |η.1 * x.1 + η.2 * x.2| * Real.exp |η.1 * x.1 + η.2 * x.2| ≤ a' * nrm x * Real.exp (a / 2 * nrm x) :=
      mul_le_mul (ht x) (Real.exp_le_exp.2 ((ht x).trans (mul_le_mul_of_nonneg_right ha' hn))) (Real.exp_pos _).le (by positivity)
    have h6 : a / 2 * nrm x ≤ Real.exp (a / 2 * nrm x) := by linarith [Real.add_one_le_exp (a / 2 * nrm x)]
    have h7 : Real.exp (a * nrm x) = Real.exp (a / 2 * nrm x) * Real.exp (a / 2 * nrm x) := by
      rw [← Real.exp_add]; congr 1; ring
    have h8 : a' * nrm x * Real.exp (a / 2 * nrm x) ≤ 2 * a' / a * Real.exp (a * nrm x) := by
      rw [h7, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      calc a' * nrm x = 2 * a' / a * (a / 2 * nrm x) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
    calc _ ≤ |f x| * (2 * a' / a * Real.exp (a * nrm x)) := mul_le_mul_of_nonneg_left (h4.trans (h5.trans h8)) (abs_nonneg _)
      _ = _ := by ring
  rw [sym_eq, sym_eq, ← (summable_sym g p).tsum_sub (summable_sym f p)]
  refine (tsum_of_norm_bounded (h.summable.mul_left _).hasSum h3).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h.tsum_le (by positivity)

/-- The tilt is multiplicative. -/
lemma oa_tilt_pow {f g : BKer} (η : ℝ × ℝ) (h : ∀ x : LatticeSite, g x = f x * Real.exp (η.1 * x.1 + η.2 * x.2)) (n : ℕ) :
    ∀ x : LatticeSite, (g ^ n) x = (f ^ n) x * Real.exp (η.1 * x.1 + η.2 * x.2) := by
  induction n with
  | zero =>
    intro x
    rw [pow_zero, pow_zero, one_apply]
    split_ifs with hx
    · subst hx; simp
    · simp
  | succ n ih =>
    intro x
    rw [pow_succ, pow_succ, mul_apply, mul_apply, ← tsum_mul_right]
    refine tsum_congr fun z => ?_
    have h1 : Real.exp (η.1 * x.1 + η.2 * x.2) =
        Real.exp (η.1 * z.1 + η.2 * z.2) * Real.exp (η.1 * (x - z).1 + η.2 * (x - z).2) := by
      rw [← Real.exp_add]; congr 1; push_cast [Prod.fst_sub, Prod.snd_sub]; ring
    rw [ih, h, h1]
    generalize Real.exp (η.1 * z.1 + η.2 * z.2) = e1
    generalize Real.exp (η.1 * (x - z).1 + η.2 * (x - z).2) = e2
    ring

/-- Powers of a kernel whose symbol is below `θ` decay exponentially with the factor of the `n`-th power. -/
lemma oa_pow_pt {a a' C θ θ' : ℝ} {f : BKer} (ha : 0 < a) (h0 : 0 ≤ a') (ha' : a' ≤ a / 2) (h : Bd a C f)
    (hθ : ∀ p, ‖sym f p‖ ≤ θ) (hθ' : θ + 2 * a' / a * C ≤ θ') (n : ℕ) : Pt a' (θ' ^ n) (f ^ n) := by
  intro x
  let sg : ℝ → ℝ := fun t => if 0 ≤ t then a' else -a'
  have hsg : ∀ t, |sg t| ≤ a' := fun t => by simp only [sg]; split_ifs <;> simp [abs_of_nonneg h0]
  have hsg' : ∀ t, sg t * t = a' * |t| := fun t => by
    simp only [sg]; split_ifs with ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg (not_le.1 ht)]; ring
  obtain ⟨g, hg, hg'⟩ := oa_tilt ha h0 ha' h (sg x.1, sg x.2) (hsg _) (hsg _)
  have h1 : ∀ p, ‖sym (g ^ n) p‖ ≤ θ' ^ n := fun p => by
    rw [sym_pow, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ n
    have h2 := norm_add_le (sym g p - sym f p) (sym f p)
    rw [sub_add_cancel] at h2
    linarith [hg' p, hθ p]
  have h2 := abs_le_of_sym h1 x
  rw [oa_tilt_pow _ hg n x, abs_mul, abs_of_pos (Real.exp_pos _)] at h2
  have h3 : sg x.1 * x.1 + sg x.2 * x.2 = a' * nrm x := by rw [hsg', hsg', nrm]; ring
  simp only [h3] at h2
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h2

/-! ### Power series in a kernel -/

/-- The sum of a power series in a kernel, when its powers decay with the factor `θ ^ n`. -/
lemma oa_series {a' θ U : ℝ} {f : BKer} {u : ℕ → ℝ} (h0 : 0 < a') (hf : ∀ n, Pt a' (θ ^ n) (f ^ n))
    (hu : HasSum (fun n => |u n| * θ ^ n) U) : ∃ g : BKer, Pt a' U g ∧ ∀ p, HasSum (fun n => (u n : ℂ) * sym f p ^ n) (sym g p) := by
  have h1 : ∀ x n, ‖u n * (f ^ n) x‖ ≤ |u n| * θ ^ n * Real.exp (-(a' * nrm x)) := fun x n => by
    rw [Real.norm_eq_abs, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf n x) (abs_nonneg _)
  have h2 : ∀ x, |∑' n, u n * (f ^ n) x| ≤ U * Real.exp (-(a' * nrm x)) := fun x =>
    tsum_of_norm_bounded (hu.mul_right _) (h1 x)
  have h3 := (summable_exp h0).1
  let g : BKer := ⟨fun x => ∑' n, u n * (f ^ n) x, Summable.of_nonneg_of_le (fun _ => abs_nonneg _) h2 (h3.mul_left U)⟩
  refine ⟨g, h2, fun p => ?_⟩
  have h4 : Summable fun q : ℕ × LatticeSite => ((u q.1 * (f ^ q.1) q.2 : ℝ) : ℂ) * chr p q.2 := by
    have hn : ∀ n, 0 ≤ |u n| * θ ^ n := fun n => mul_nonneg (abs_nonneg _) (hf n).nonneg
    refine Summable.of_norm_bounded (hu.summable.mul_of_nonneg h3 hn fun _ => (Real.exp_pos _).le) fun q => ?_
    rw [norm_mul, norm_chr, mul_one, Complex.norm_real]
    exact h1 q.2 q.1
  have h5 : ∀ n, ∑' x, ((u n * (f ^ n) x : ℝ) : ℂ) * chr p x = (u n : ℂ) * sym f p ^ n := fun n => by
    rw [← sym_pow, sym_eq, ← tsum_mul_left]
    exact tsum_congr fun x => by push_cast; ring
  have h6 : sym g p = ∑' n, (u n : ℂ) * sym f p ^ n := by
    calc sym g p = ∑' x, ∑' n, ((u n * (f ^ n) x : ℝ) : ℂ) * chr p x := tsum_congr fun x => by
          rw [tsum_mul_right, ← Complex.ofReal_tsum]; rfl
      _ = ∑' n, ∑' x, ((u n * (f ^ n) x : ℝ) : ℂ) * chr p x :=
          (Summable.tsum_comm (f := fun n x => ((u n * (f ^ n) x : ℝ) : ℂ) * chr p x) h4)
      _ = _ := tsum_congr h5
  rw [h6]
  refine Summable.hasSum ?_
  have h7 := h4.prod
  exact h7.congr fun n => h5 n

/-- A function with a power series of radius one, applied to `1 - f / M` for a kernel `f` with symbol between `c` and `M`. -/
lemma oa_calculus {a c M : ℝ} (ha : 0 < a) (hc : 0 < c) (hcM : c ≤ M) (u : ℕ → ℝ) (φ : ℝ → ℝ)
    (hu : ∀ t : ℝ, 0 ≤ t → t < 1 → Summable fun n => |u n| * t ^ n) (hφ : ∀ t : ℝ, 0 ≤ t → t < 1 → HasSum (fun n => u n * t ^ n) (φ t)) :
    ∃ a' > 0, a' ≤ a ∧ ∃ C', ∀ f : BKer, Bd a M f → star f = f → (∀ p, c ≤ (sym f p).re) →
      ∃ g : BKer, Bd a' C' g ∧ star g = g ∧ ∀ p, sym g p = (φ (1 - (sym f p).re / M) : ℝ) := by
  have hM : 0 < M := hc.trans_le hcM
  have hcM' : c / M ≤ 1 := (div_le_one hM).2 hcM
  have hcM0 : 0 < c / M := by positivity
  set θ : ℝ := 1 - c / M / 2 with hθ
  obtain ⟨U, hU⟩ := hu θ (by linarith) (by linarith)
  set b : ℝ := a * (c / M) / 8 with hb
  have hb0 : 0 < b := by positivity
  have hb2 : b ≤ a / 2 := by rw [hb]; nlinarith
  refine ⟨b / 2, by positivity, by linarith, U * expSum (b - b / 2), fun f hf hs hp => ?_⟩
  set r : BKer := 1 - cst M⁻¹ * f with hr
  have hrB : Bd a 2 r := by
    have h1 : Bd a 1 (1 : BKer) := by simpa [cst_one] using Bd.cst a 1
    refine (h1.sub ((Bd.cst a M⁻¹).mul hf ha.le)).mono le_rfl ?_
    rw [abs_of_pos (inv_pos.2 hM), inv_mul_cancel₀ hM.ne']; norm_num
  have hrs : ∀ p, sym r p = ((1 - (sym f p).re / M : ℝ) : ℂ) := fun p => by
    rw [hr, sym_sub, sym_one, sym_mul, sym_cst, ← sym_re_eq hs p]; push_cast; simp only [Complex.ofReal_re]; ring
  have hup : ∀ p, (sym f p).re ≤ M := fun p =>
    (Complex.re_le_norm _).trans (norm_sym_le (hf.mono ha.le le_rfl) p)
  have ht0 : ∀ p, 0 ≤ 1 - (sym f p).re / M := fun p => by
    have := (div_le_one hM).2 (hup p); linarith
  have ht1 : ∀ p, 1 - (sym f p).re / M ≤ 1 - c / M := fun p => by
    have := div_le_div_of_nonneg_right (hp p) hM.le; linarith
  have hrn : ∀ p, ‖sym r p‖ ≤ 1 - c / M := fun p => by
    rw [hrs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht0 p)]; exact ht1 p
  have hpow := oa_pow_pt (θ' := θ) ha hb0.le hb2 hrB hrn (by rw [hθ, hb]; field_simp; linarith)
  obtain ⟨g, hg, hg'⟩ := oa_series hb0 hpow hU
  have hgs : ∀ p, sym g p = (φ (1 - (sym f p).re / M) : ℝ) := fun p => by
    refine (hg' p).unique ?_
    have h1 := Complex.hasSum_ofReal.2 (hφ _ (ht0 p) ((ht1 p).trans_lt (by linarith)))
    refine h1.congr_fun fun n => ?_
    rw [hrs]; push_cast; ring
  refine ⟨g, hg.toBd (by linarith), sym_ext fun p => ?_, hgs⟩
  rw [sym_star, hgs, Complex.conj_ofReal]

/-! ### Single kernels -/

lemma oa_inverse_one {a c M : ℝ} (ha : 0 < a) (hc : 0 < c) (hcM : c ≤ M) : ∃ a' > 0, a' ≤ a ∧ ∃ C', ∀ f : BKer, Bd a M f →
    star f = f → (∀ p, c ≤ (sym f p).re) → ∃ g : BKer, Bd a' C' g ∧ star g = g ∧ f * g = 1 := by
  have hM : 0 < M := hc.trans_le hcM
  obtain ⟨a', h1, h2, C', h⟩ := oa_calculus ha hc hcM (fun _ => 1) (fun t => (1 - t)⁻¹)
    (fun t h0 h1 => by simpa using summable_geometric_of_lt_one h0 h1) (fun t h0 h1 => by simpa using hasSum_geometric_of_lt_one h0 h1)
  refine ⟨a', h1, h2, |M⁻¹| * C', fun f hf hs hp => ?_⟩
  obtain ⟨g, hg, hgs, hgp⟩ := h f hf hs hp
  refine ⟨cst M⁻¹ * g, (Bd.cst a' _).mul hg h1.le, by rw [star_mul, star_cst, hgs, mul_comm], sym_ext fun p => ?_⟩
  have h3 : (sym f p).re ≠ 0 := (hc.trans_le (hp p)).ne'
  rw [sym_mul, sym_mul, sym_cst, hgp, sym_one, ← sym_re_eq hs p, Complex.ofReal_re, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_one]
  congr 1
  rw [sub_sub_cancel]
  field_simp

/-- The coefficients of `√(1 - t)`. -/
noncomputable def oa_rootCoef (n : ℕ) : ℝ := Ring.choose (1 / 2 : ℝ) n * (-1) ^ n

lemma oa_rootCoef_spec {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    (Summable fun n => |oa_rootCoef n| * t ^ n) ∧ HasSum (fun n => oa_rootCoef n * t ^ n) (Real.sqrt (1 - t)) := by
  have hs := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := 1 / 2)
  have hmem : -t ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, enorm_neg, Real.enorm_eq_ofReal h0]
    exact ENNReal.ofReal_lt_one.2 h1
  constructor
  · have h2 := (binomialSeries ℝ (1 / 2 : ℝ)).summable_norm_apply (x := -t) (by
      refine Metric.eball_subset_eball binomialSeries_radius_ge_one hmem)
    refine h2.congr fun n => ?_
    rw [binomialSeries_apply]
    simp [oa_rootCoef, abs_mul, abs_of_nonneg h0]
  · have h2 := hs.hasSum hmem
    rw [zero_add, ← sub_eq_add_neg, ← Real.sqrt_eq_rpow] at h2
    refine h2.congr_fun fun n => ?_
    rw [binomialSeries_apply]
    simp only [oa_rootCoef, List.ofFn_const, List.prod_replicate, smul_eq_mul]
    rw [neg_pow t n]; ring

lemma oa_root_one {a c M : ℝ} (ha : 0 < a) (hc : 0 < c) (hcM : c ≤ M) : ∃ a' > 0, a' ≤ a ∧ ∃ C', ∀ f : BKer, Bd a M f →
    star f = f → (∀ p, c ≤ (sym f p).re) → ∃ g : BKer, Bd a' C' g ∧ star g = g ∧ g * g = f ∧ ∀ p, Real.sqrt c ≤ (sym g p).re := by
  have hM : 0 < M := hc.trans_le hcM
  obtain ⟨a', h1, h2, C', h⟩ := oa_calculus ha hc hcM oa_rootCoef (fun t => Real.sqrt (1 - t))
    (fun t h0 h1 => (oa_rootCoef_spec h0 h1).1) (fun t h0 h1 => (oa_rootCoef_spec h0 h1).2)
  refine ⟨a', h1, h2, |Real.sqrt M| * C', fun f hf hs hp => ?_⟩
  obtain ⟨g, hg, hgs, hgp⟩ := h f hf hs hp
  have h3 : ∀ p, sym (cst (Real.sqrt M) * g) p = (Real.sqrt (sym f p).re : ℝ) := fun p => by
    rw [sym_mul, sym_cst, hgp, ← Complex.ofReal_mul, ← Real.sqrt_mul hM.le]
    congr 3
    field_simp; ring
  refine ⟨cst (Real.sqrt M) * g, (Bd.cst a' _).mul hg h1.le, by rw [star_mul, star_cst, hgs, mul_comm], sym_ext fun p => ?_, fun p => ?_⟩
  · rw [sym_mul, h3, ← Complex.ofReal_mul, Real.mul_self_sqrt (hc.le.trans (hp p)), sym_re_eq hs]
  · rw [h3, Complex.ofReal_re]; exact Real.sqrt_le_sqrt (hp p)

/-! ### Families -/

/-- The lower bound of the symbol is below the moment bound. -/
lemma oa_le_of_bd {a C c : ℝ} {f : BKer} (ha : 0 < a) (hf : Bd a C f) (hp : ∀ p, c ≤ (sym f p).re) : c ≤ C :=
  (hp 0).trans ((Complex.re_le_norm _).trans (norm_sym_le (hf.mono ha.le le_rfl) 0))

/-- **Inverse of a positive symbol.** -/
theorem exists_inverse {a C c : ℝ} (ha : 0 < a) (hc : 0 < c) : ∃ a' > 0, ∃ C', ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → ∀ F : ℕ → BKer, HBd ρ a C F →
    (∀ h, star (F h) = F h) → (∀ h p, c ≤ (sym (F h) p).re) →
    ∃ G : ℕ → BKer, HBd ρ a' C' G ∧ ∀ h, F h * G h = 1 ∧ star (G h) = G h := by
  by_cases hcC : c ≤ C
  swap
  · exact ⟨1, one_pos, 0, fun ρ _ _ F hF _ hp => absurd (oa_le_of_bd ha (hF.1 0) (hp 0)) hcC⟩
  obtain ⟨a', h1, h2, K, h⟩ := oa_inverse_one ha hc hcC
  refine ⟨a', h1, |K| + K * C * K, fun ρ hρ _ F hF hs hp => ?_⟩
  choose G hG hGs hGi using fun n => h (F n) (hF.1 n) (hs n) (hp n)
  have hK := (hG 0).nonneg
  have hC := (hF.1 0).nonneg
  refine ⟨G, ⟨fun n => (hG n).mono le_rfl ?_, fun n n' hn => ?_⟩, fun n => ⟨hGi n, hGs n⟩⟩
  · have : 0 ≤ K * C * K := by positivity
    linarith [le_abs_self K]
  · have h3 : G n' - G n = -(G n * (F n' - F n) * G n') := by linear_combination G n * hGi n' - G n' * hGi n
    rw [h3]
    refine ((((hG n).mul ((hF.2 n n' hn).mono h2 le_rfl) h1.le).mul (hG n') h1.le).neg).mono le_rfl ?_
    have h4 : 0 ≤ |K| * ρ ^ n := by positivity
    nlinarith

/-- **Square root of a positive symbol.** -/
theorem exists_root {a C c : ℝ} (ha : 0 < a) (hc : 0 < c) : ∃ a' > 0, ∃ C', ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → ∀ F : ℕ → BKer, HBd ρ a C F →
    (∀ h, star (F h) = F h) → (∀ h p, c ≤ (sym (F h) p).re) →
    ∃ S : ℕ → BKer, HBd ρ a' C' S ∧ ∀ h, S h * S h = F h ∧ star (S h) = S h ∧ ∀ p, Real.sqrt c ≤ (sym (S h) p).re := by
  by_cases hcC : c ≤ C
  swap
  · exact ⟨1, one_pos, 0, fun ρ _ _ F hF _ hp => absurd (oa_le_of_bd ha (hF.1 0) (hp 0)) hcC⟩
  obtain ⟨b, h1, h2, K, h⟩ := oa_root_one ha hc hcC
  have hc' : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  obtain ⟨a', h3, h4, K', h'⟩ := oa_inverse_one (M := |K| + |K| + Real.sqrt c) h1 hc' (by linarith [abs_nonneg K])
  refine ⟨a', h3, |K| + C * |K'|, fun ρ hρ _ F hF hs hp => ?_⟩
  choose S hS hSs hSi hSp using fun n => h (F n) (hF.1 n) (hs n) (hp n)
  have hC := (hF.1 0).nonneg
  refine ⟨S, ⟨fun n => (hS n).mono h4 ?_, fun n n' hn => ?_⟩, fun n => ⟨hSi n, hSs n, hSp n⟩⟩
  · have : 0 ≤ C * |K'| := by positivity
    linarith [le_abs_self K]
  · obtain ⟨R, hR, -, hRi⟩ := h' (S n + S n') (((hS n).add (hS n')).mono le_rfl (by linarith [le_abs_self K]))
      (by rw [star_add, hSs, hSs]) (fun p => by rw [sym_add, Complex.add_re]; linarith [hSp n p, hSp n' p])
    have h5 : S n' - S n = (F n' - F n) * R := by linear_combination (S n - S n') * hRi + R * hSi n' - R * hSi n
    rw [h5]
    refine ((hF.2 n n' hn).mono (h4.trans h2) le_rfl).mul hR h3.le |>.mono le_rfl ?_
    have h6 : 0 ≤ |K| * ρ ^ n := by positivity
    have h7 : C * ρ ^ n * K' ≤ C * ρ ^ n * |K'| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    nlinarith

/-- A family has a symbol bounded below by a positive constant. -/
def UPos (F : ℕ → ℕ → BKer) : Prop := (∀ᶠ L in atTop, ∀ h, star (F L h) = F L h) ∧ ∃ c > 0, ∀ᶠ L in atTop, ∀ h p, c ≤ (sym (F L h) p).re

theorem exists_inverse_ub {F : ℕ → ℕ → BKer} (hF : UB F) (hp : UPos F) :
    ∃ G, UB G ∧ ∀ᶠ L in atTop, ∀ h, F L h * G L h = 1 ∧ star (G L h) = G L h := by
  classical
  obtain ⟨a, ha, C, hF⟩ := hF
  obtain ⟨hs, c, hc, hp⟩ := hp
  obtain ⟨a', ha', C', h⟩ := exists_inverse (C := C) ha hc
  have h1 : ∀ᶠ L : ℕ in atTop, ∃ G : ℕ → BKer, HBd (1 / (L : ℝ)) a' C' G ∧ ∀ h, F L h * G h = 1 ∧ star (G h) = G h := by
    filter_upwards [hF, hs, hp] with L h1 h2 h3
    exact h _ (inv_nat_mem L).1 (inv_nat_mem L).2 (F L) h1 h2 h3
  obtain ⟨G, hG⟩ := h1.choice
  exact ⟨G, ⟨a', ha', C', hG.mono fun L h => h.1⟩, hG.mono fun L h => h.2⟩

theorem exists_root_ub {F : ℕ → ℕ → BKer} (hF : UB F) (hp : UPos F) :
    ∃ S, UB S ∧ UPos S ∧ ∀ᶠ L in atTop, ∀ h, S L h * S L h = F L h ∧ star (S L h) = S L h := by
  classical
  obtain ⟨a, ha, C, hF⟩ := hF
  obtain ⟨hs, c, hc, hp⟩ := hp
  obtain ⟨a', ha', C', h⟩ := exists_root (C := C) ha hc
  have h1 : ∀ᶠ L : ℕ in atTop, ∃ S : ℕ → BKer, HBd (1 / (L : ℝ)) a' C' S ∧
      ∀ h, S h * S h = F L h ∧ star (S h) = S h ∧ ∀ p, Real.sqrt c ≤ (sym (S h) p).re := by
    filter_upwards [hF, hs, hp] with L h1 h2 h3
    exact h _ (inv_nat_mem L).1 (inv_nat_mem L).2 (F L) h1 h2 h3
  obtain ⟨S, hS⟩ := h1.choice
  exact ⟨S, ⟨a', ha', C', hS.mono fun L h => h.1⟩,
    ⟨hS.mono fun L h n => (h.2 n).2.1, Real.sqrt c, Real.sqrt_pos.2 hc, hS.mono fun L h n => (h.2 n).2.2⟩,
    hS.mono fun L h n => ⟨(h.2 n).1, (h.2 n).2.1⟩⟩

end BKer

end PCMMassGap
