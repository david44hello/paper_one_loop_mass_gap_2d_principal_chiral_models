-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.TransverseBoundRows

/-!
# The directions `√w(k) ψ φ_k` form an admissible family

Centered differences and endpoint averages act on real Fourier modes by bounded multipliers. With
the expansion of the cutoff `ψ` and the sampling bound this gives all properties collected in the
structure `Fam` for the directions of `v1.tex:310`, with an absolute constant.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-- The component of a frequency in direction `μ`. -/
def tbK (k : ℤ × ℤ) (μ : Fin 2) : ℝ := if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)

/-- The sign in the derivative of a real mode. -/
def tbSgn (σ : Bool) : ℝ := if σ then 1 else -1

lemma tbSgn_sq (σ : Bool) : tbSgn σ ^ 2 = 1 := by cases σ <;> simp [tbSgn]

lemma abs_tbSgn (σ : Bool) : |tbSgn σ| = 1 := by cases σ <;> simp [tbSgn]

lemma abs_tbK_le (k : ℤ × ℤ) (μ : Fin 2) : 2 * Real.pi * |tbK k μ| ≤ norm2Pi k := by
  unfold tbK; split_ifs
  · exact (two_pi_abs_coord_le k).1
  · exact (two_pi_abs_coord_le k).2

lemma tbArg_half {S : ℕ} (hS : (S : ℝ) ≠ 0) (k : ℤ × ℤ) (x y : ℝ) :
    tbArg k (x + (2 * (S : ℝ))⁻¹) y = tbArg k x y + Real.pi * tbK k 0 / S ∧
    tbArg k (x - (2 * (S : ℝ))⁻¹) y = tbArg k x y - Real.pi * tbK k 0 / S ∧
    tbArg k x (y + (2 * (S : ℝ))⁻¹) = tbArg k x y + Real.pi * tbK k 1 / S ∧
    tbArg k x (y - (2 * (S : ℝ))⁻¹) = tbArg k x y - Real.pi * tbK k 1 / S := by
  unfold tbArg tbK
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · simp; field_simp; try ring

/-- The centered difference of a real mode. -/
lemma tbCd_mode {S : ℕ} (hS : (S : ℝ) ≠ 0) (σ : Bool) (k : ℤ × ℤ) (μ : Fin 2) (x y : ℝ) :
    tbCd S (tbMode σ k) μ x y =
      2 * S * Real.sin (Real.pi * tbK k μ / S) * tbSgn σ * tbMode (!σ) k x y := by
  obtain ⟨h1, h2, h3, h4⟩ := tbArg_half hS k x y
  unfold tbCd tbMode
  fin_cases μ
  · simp only [Fin.zero_eta, ite_true, h1, h2]
    cases σ <;> simp [tbSgn, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub] <;> ring
  · simp only [Fin.mk_one, one_ne_zero, ite_false, h3, h4]
    cases σ <;> simp [tbSgn, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub] <;> ring

/-- The endpoint average of a real mode. -/
lemma tbAv_mode {S : ℕ} (hS : (S : ℝ) ≠ 0) (σ : Bool) (k : ℤ × ℤ) (μ : Fin 2) (x y : ℝ) :
    tbAv S (tbMode σ k) μ x y = Real.cos (Real.pi * tbK k μ / S) * tbMode σ k x y := by
  obtain ⟨h1, h2, h3, h4⟩ := tbArg_half hS k x y
  unfold tbAv tbMode
  fin_cases μ
  · simp only [Fin.zero_eta, ite_true, h1, h2]
    cases σ <;> simp [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub] <;> ring
  · simp only [Fin.mk_one, one_ne_zero, ite_false, h3, h4]
    cases σ <;> simp [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub] <;> ring

/-- The multiplier of the centered difference is at most the frequency. -/
lemma abs_cd_mult_le {S : ℕ} (hS : (0 : ℝ) < S) (k : ℤ × ℤ) (μ : Fin 2) :
    |2 * S * Real.sin (Real.pi * tbK k μ / S)| ≤ norm2Pi k := by
  have h1 : |Real.sin (Real.pi * tbK k μ / S)| ≤ |Real.pi * tbK k μ / S| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (S : ℝ))]
  calc 2 * (S : ℝ) * |Real.sin (Real.pi * tbK k μ / S)| ≤ 2 * S * |Real.pi * tbK k μ / S| :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * Real.pi * |tbK k μ| := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hS]; field_simp
    _ ≤ _ := abs_tbK_le k μ

/-- The multiplier of the endpoint average is close to one. -/
lemma abs_av_mult_le {S : ℕ} (hS : (0 : ℝ) < S) (k : ℤ × ℤ) (μ : Fin 2) :
    |Real.cos (Real.pi * tbK k μ / S) - 1| ≤ norm2Pi k ^ 2 / S ^ 2 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * tbK k μ / S)
  have h2 := Real.cos_le_one (Real.pi * tbK k μ / S)
  have h3 : |Real.pi * tbK k μ| ≤ norm2Pi k := by
    have := abs_tbK_le k μ
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have h0 : 0 ≤ Real.pi * |tbK k μ| := by have := Real.pi_pos; positivity
    linarith
  have h4 : (Real.pi * tbK k μ) ^ 2 ≤ norm2Pi k ^ 2 := sq_le_sq.mpr (h3.trans (le_abs_self _))
  have h5 : (Real.pi * tbK k μ / S) ^ 2 ≤ norm2Pi k ^ 2 / S ^ 2 := by
    rw [div_pow]; exact div_le_div_of_nonneg_right h4 (by positivity)
  have h6 := sq_nonneg (Real.pi * tbK k μ / S)
  rw [abs_le]; constructor <;> linarith

/-- The centered difference of a trigonometric sum. -/
lemma tbCd_tbSum {S : ℕ} (hS : (S : ℝ) ≠ 0) (D : Finset (ℤ × ℤ)) (s : ℤ × ℤ) (a : ℤ × ℤ → Bool → ℝ)
    (μ : Fin 2) (x y : ℝ) :
    tbCd S (tbSum D s a) μ x y =
      tbSum D s (fun n σ => 2 * S * Real.sin (Real.pi * tbK (n + s) μ / S) * tbSgn (!σ) * a n (!σ)) x y := by
  have h1 : tbSum D s a = fun x y => ∑ q ∈ D ×ˢ (Finset.univ : Finset Bool),
      a q.1 q.2 * tbMode q.2 (q.1 + s) x y := by
    funext x y; unfold tbSum; rw [Finset.sum_product]
  rw [h1, tbCd_sum]
  unfold tbSum
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp_rw [tbCd_mode hS]
  rw [Fintype.sum_bool, Fintype.sum_bool]
  simp only [Bool.not_true, Bool.not_false]
  ring

/-- The endpoint average of a trigonometric sum, minus the sum. -/
lemma tbAv_tbSum {S : ℕ} (hS : (S : ℝ) ≠ 0) (D : Finset (ℤ × ℤ)) (s : ℤ × ℤ) (a : ℤ × ℤ → Bool → ℝ)
    (μ : Fin 2) (x y : ℝ) :
    tbAv S (tbSum D s a) μ x y - tbSum D s a x y =
      tbSum D s (fun n σ => (Real.cos (Real.pi * tbK (n + s) μ / S) - 1) * a n σ) x y := by
  have h1 : tbSum D s a = fun x y => ∑ q ∈ D ×ˢ (Finset.univ : Finset Bool),
      a q.1 q.2 * tbMode q.2 (q.1 + s) x y := by
    funext x y; unfold tbSum; rw [Finset.sum_product]
  rw [h1, tbAv_sum]
  dsimp only
  rw [← Finset.sum_sub_distrib]
  unfold tbSum
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [tbAv_mode hS]; ring

namespace TBCell

variable {M : PCMGroupRep} (X : TBCell M)

lemma S_real_pos : (0 : ℝ) < X.S := by exact_mod_cast X.S_pos

lemma R_mul_abs (t : ℝ) : (X.R : ℝ) * |t| = |(X.R : ℝ) * t| := by rw [abs_mul, abs_of_pos X.R_pos]

/-- Finite combinations of cell bounded functions. -/
lemma CellBd.sum {X : TBCell M} {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    {f : ι → Fin 2 → ℝ → ℝ → ℝ} {N O : ι → Fin X.L × Fin X.L → ℝ}
    (h : ∀ i ∈ s, X.CellBd (f i) (N i) (O i)) :
    X.CellBd (fun μ x y => ∑ i ∈ s, d i * f i μ x y) (fun c => ∑ i ∈ s, |d i| * N i c)
      (fun c => ∑ i ∈ s, |d i| * O i c) := by
  have hR := X.R_pos
  have hdiff : ∀ (u v : ι → ℝ) (K : ι → ℝ), (∀ i ∈ s, |u i - v i| ≤ K i) →
      |∑ i ∈ s, d i * u i - ∑ i ∈ s, d i * v i| ≤ ∑ i ∈ s, |d i| * K i := by
    intro u v K hK
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left (hK i hi) (abs_nonneg _)
  have hstep : ∀ (u v : ι → ℝ) (K : ι → ℝ), (∀ i ∈ s, (X.R : ℝ) * |u i - v i| ≤ K i) →
      (X.R : ℝ) * |∑ i ∈ s, d i * u i - ∑ i ∈ s, d i * v i| ≤ ∑ i ∈ s, |d i| * K i := by
    intro u v K hK
    have h1 := hdiff u v (fun i => (X.R : ℝ)⁻¹ * K i) fun i hi => by
      rw [le_inv_mul_iff₀ hR]; exact hK i hi
    have h2 := mul_le_mul_of_nonneg_left h1 hR.le
    refine h2.trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  refine ⟨fun c => Finset.sum_nonneg fun i hi => mul_nonneg (abs_nonneg _) ((h i hi).N0 c),
    fun c => Finset.sum_nonneg fun i hi => mul_nonneg (abs_nonneg _) ((h i hi).O0 c), ?_, ?_, ?_, ?_⟩
  · intro c μ x y h1 h2 h3 h4
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((h i hi).val c μ x y h1 h2 h3 h4) (abs_nonneg _)
  · exact fun c μ x y h1 h2 h3 h4 => hdiff _ _ _ fun i hi => (h i hi).osc c μ x y h1 h2 h3 h4
  · exact fun c μ x y h1 h2 h3 h4 => hstep _ _ _ fun i hi => (h i hi).stepx c μ x y h1 h2 h3 h4
  · exact fun c μ x y h1 h2 h3 h4 => hstep _ _ _ fun i hi => (h i hi).stepy c μ x y h1 h2 h3 h4

/-- Two components with separate bounds. -/
lemma CellBd.pair {X : TBCell M} {f : Fin 2 → ℝ → ℝ → ℝ} {N O : Fin 2 → Fin X.L × Fin X.L → ℝ}
    (h : ∀ μ, X.CellBd (fun _ => f μ) (N μ) (O μ)) :
    X.CellBd f (fun c => ∑ μ, N μ c) (fun c => ∑ μ, O μ c) := by
  have hN : ∀ μ c, N μ c ≤ ∑ μ, N μ c := fun μ c =>
    Finset.single_le_sum (f := fun μ => N μ c) (fun ν _ => (h ν).N0 c) (Finset.mem_univ μ)
  have hO : ∀ μ c, O μ c ≤ ∑ μ, O μ c := fun μ c =>
    Finset.single_le_sum (f := fun μ => O μ c) (fun ν _ => (h ν).O0 c) (Finset.mem_univ μ)
  exact ⟨fun c => Finset.sum_nonneg fun μ _ => (h μ).N0 c,
    fun c => Finset.sum_nonneg fun μ _ => (h μ).O0 c,
    fun c μ x y h1 h2 h3 h4 => ((h μ).val c μ x y h1 h2 h3 h4).trans (hN μ c),
    fun c μ x y h1 h2 h3 h4 => ((h μ).osc c μ x y h1 h2 h3 h4).trans (hO μ c),
    fun c μ x y h1 h2 h3 h4 => ((h μ).stepx c μ x y h1 h2 h3 h4).trans (hO μ c),
    fun c μ x y h1 h2 h3 h4 => ((h μ).stepy c μ x y h1 h2 h3 h4).trans (hO μ c)⟩

/-- The lattice increments of a function on a cell are values of its centered difference. -/
lemma step_eq (g : ℝ → ℝ → ℝ) (c : Fin X.L × Fin X.L) (x y : ℝ) :
    (X.R : ℝ) * (g ((c.1.1 : ℝ) / (X.L : ℝ) + (x + 1 / X.R) / X.L) ((c.2.1 : ℝ) / (X.L : ℝ) + y / X.L) -
        g ((c.1.1 : ℝ) / (X.L : ℝ) + x / X.L) ((c.2.1 : ℝ) / (X.L : ℝ) + y / X.L)) =
      (X.L : ℝ)⁻¹ * tbCd X.S g 0 ((c.1.1 : ℝ) / (X.L : ℝ) + (x + 1 / (2 * X.R)) / X.L)
        ((c.2.1 : ℝ) / (X.L : ℝ) + y / X.L) ∧
    (X.R : ℝ) * (g ((c.1.1 : ℝ) / (X.L : ℝ) + x / X.L) ((c.2.1 : ℝ) / (X.L : ℝ) + (y + 1 / X.R) / X.L) -
        g ((c.1.1 : ℝ) / (X.L : ℝ) + x / X.L) ((c.2.1 : ℝ) / (X.L : ℝ) + y / X.L)) =
      (X.L : ℝ)⁻¹ * tbCd X.S g 1 ((c.1.1 : ℝ) / (X.L : ℝ) + x / X.L)
        ((c.2.1 : ℝ) / (X.L : ℝ) + (y + 1 / (2 * X.R)) / X.L) := by
  have hR := X.R_pos.ne'; have hL := X.L_pos.ne'
  unfold tbCd
  rw [X.S_cast]
  have e1 : ∀ t u : ℝ, u / (X.L : ℝ) + (t + 1 / (2 * X.R)) / X.L + (2 * ((X.R : ℝ) * X.L))⁻¹ =
      u / (X.L : ℝ) + (t + 1 / X.R) / X.L := by intro t u; field_simp; ring
  have e2 : ∀ t u : ℝ, u / (X.L : ℝ) + (t + 1 / (2 * X.R)) / X.L - (2 * ((X.R : ℝ) * X.L))⁻¹ =
      u / (X.L : ℝ) + t / X.L := by intro t u; field_simp; ring
  simp only [ite_true, one_ne_zero, ite_false, e1, e2]
  constructor <;> field_simp

/-- A single real mode of frequency at most `κ L` on the cells. -/
lemma mode_cell (σ : Bool) {k : ℤ × ℤ} {κ : ℝ} (hk : norm2Pi k ≤ κ * X.L) :
    X.CellBd (fun _ => tbMode σ k) (fun _ => 1) (fun _ => 2 * κ) := by
  have hL := X.L_pos
  have hn := norm2Pi_nonneg k
  have hκ : 0 ≤ κ := by
    by_contra h; push Not at h; nlinarith
  have hlip : ∀ s t : ℝ, |(if σ then Real.sin s else Real.cos s) - (if σ then Real.sin t else Real.cos t)| ≤
      |s - t| := by
    intro s t
    split_ifs
    · exact Real.abs_sin_sub_sin_le s t
    · exact Real.abs_cos_sub_cos_le s t
  have hstep : ∀ μ x y, |(X.L : ℝ)⁻¹ * tbCd X.S (tbMode σ k) μ x y| ≤ 2 * κ := by
    intro μ x y
    rw [tbCd_mode X.S_ne, abs_mul, abs_of_pos (inv_pos.mpr hL), abs_mul, abs_mul, abs_tbSgn, mul_one,
      inv_mul_le_iff₀ hL]
    have h1 := mul_le_mul (abs_cd_mult_le X.S_real_pos k μ) (abs_tbMode_le_one (!σ) k x y)
      (abs_nonneg _) hn
    nlinarith
  refine ⟨fun _ => zero_le_one, fun _ => by positivity, fun c μ x y _ _ _ _ => abs_tbMode_le_one σ k _ _,
    ?_, ?_, ?_⟩
  · intro c μ x y h1 h2 h3 h4
    unfold tbMode
    refine (hlip _ _).trans ?_
    have e1 : tbArg k ((c.1.1 : ℝ) / (X.L : ℝ) + x / X.L) ((c.2.1 : ℝ) / (X.L : ℝ) + y / X.L) -
        tbArg k ((c.1.1 : ℝ) / (X.L : ℝ)) ((c.2.1 : ℝ) / (X.L : ℝ)) =
        (2 * Real.pi * (k.1 : ℝ)) * (x / X.L) + (2 * Real.pi * (k.2 : ℝ)) * (y / X.L) := by
      unfold tbArg; ring
    rw [e1]
    obtain ⟨k1, k2⟩ := two_pi_abs_coord_le k
    have hpi := Real.pi_pos
    refine (abs_add_le _ _).trans ?_
    have e2 : ∀ (q : ℤ) (t : ℝ), 2 * Real.pi * |(q : ℝ)| ≤ norm2Pi k → 0 ≤ t → t ≤ 1 →
        |2 * Real.pi * (q : ℝ) * (t / X.L)| ≤ κ := by
      intro q t hq ht0 ht1
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
        abs_of_nonneg (by positivity : 0 ≤ t / (X.L : ℝ))]
      have h5 : t / (X.L : ℝ) ≤ 1 / X.L := div_le_div_of_nonneg_right ht1 hL.le
      calc _ ≤ (κ * X.L) * (1 / X.L) := mul_le_mul (hq.trans hk) h5 (by positivity) (by positivity)
        _ = κ := by field_simp
    have := e2 k.1 x k1 h1 h2; have := e2 k.2 y k2 h3 h4
    linarith
  · intro c μ x y _ _ _ _
    rw [X.R_mul_abs, (X.step_eq (tbMode σ k) c x y).1]; exact hstep 0 _ _
  · intro c μ x y _ _ _ _
    rw [X.R_mul_abs, (X.step_eq (tbMode σ k) c x y).2]; exact hstep 1 _ _

/-- A trigonometric sum of band at most `κ L` on the cells, with Parseval square sums. -/
theorem tbSum_cell (D : Finset (ℤ × ℤ)) (s : ℤ × ℤ) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hD : ∀ n ∈ D, norm2Pi (n + s) ≤ κ * X.L) (a : ℤ × ℤ → Bool → ℝ) :
    ∃ N O : Fin X.L × Fin X.L → ℝ, X.CellBd (fun _ => tbSum D s a) N O ∧
      ∑ c, N c ^ 2 ≤ 64 * (X.L : ℝ) ^ 2 * ∑ n ∈ D, ∑ σ : Bool, a n σ ^ 2 ∧
      ∑ c, O c ^ 2 ≤ 576 * κ ^ 2 * (X.L : ℝ) ^ 2 * ∑ n ∈ D, ∑ σ : Bool, a n σ ^ 2 := by
  have hL := X.L_pos
  have hR := X.R_pos
  set Z : ℝ := ∑ n ∈ D, ∑ σ : Bool, a n σ ^ 2 with hZ
  obtain ⟨A, Ao, hA0, hAo0, hA, hAo, hA2, hAo2⟩ := tbSum_majorant X.hL D s hκ0 hκ1 hD a
  let b : Fin 2 → ℤ × ℤ → Bool → ℝ := fun μ n σ =>
    (X.L : ℝ)⁻¹ * (2 * X.S * Real.sin (Real.pi * tbK (n + s) μ / X.S) * tbSgn (!σ) * a n (!σ))
  have hb : ∀ μ, ∑ n ∈ D, ∑ σ : Bool, b μ n σ ^ 2 ≤ κ ^ 2 * Z := by
    intro μ
    rw [hZ, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have h1 : ((X.L : ℝ)⁻¹ * (2 * X.S * Real.sin (Real.pi * tbK (n + s) μ / X.S))) ^ 2 ≤ κ ^ 2 := by
      rw [sq_le_sq, abs_mul, abs_of_pos (inv_pos.mpr hL), abs_of_nonneg hκ0, inv_mul_le_iff₀ hL]
      exact ((abs_cd_mult_le X.S_real_pos (n + s) μ).trans (hD n hn)).trans_eq (mul_comm _ _)
    rw [Fintype.sum_bool, Fintype.sum_bool]
    have e : ∀ σ, b μ n σ ^ 2 =
        ((X.L : ℝ)⁻¹ * (2 * X.S * Real.sin (Real.pi * tbK (n + s) μ / X.S))) ^ 2 * a n (!σ) ^ 2 := by
      intro σ
      have := tbSgn_sq (!σ)
      dsimp only [b]
      calc _ = ((X.L : ℝ)⁻¹ * (2 * X.S * Real.sin (Real.pi * tbK (n + s) μ / X.S))) ^ 2 *
            tbSgn (!σ) ^ 2 * a n (!σ) ^ 2 := by ring
        _ = _ := by rw [this, mul_one]
    rw [e, e]
    simp only [Bool.not_true, Bool.not_false]
    nlinarith [mul_le_mul_of_nonneg_right h1 (add_nonneg (sq_nonneg (a n true)) (sq_nonneg (a n false)))]
  have hbsum : ∀ μ x y, tbSum D s (b μ) x y = (X.L : ℝ)⁻¹ * tbCd X.S (tbSum D s a) μ x y := by
    intro μ x y
    rw [tbCd_tbSum X.S_ne]
    unfold tbSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by dsimp only [b]; ring
  obtain ⟨B0, _, hB00, _, hB0, _, hB02, _⟩ := tbSum_majorant X.hL D s hκ0 hκ1 hD (b 0)
  obtain ⟨B1, _, hB10, _, hB1, _, hB12, _⟩ := tbSum_majorant X.hL D s hκ0 hκ1 hD (b 1)
  have hR1 : (0 : ℝ) < 1 / (2 * X.R) := by positivity
  have hhalf : (1 : ℝ) / X.R = 1 / (2 * X.R) + 1 / (2 * X.R) := by field_simp; norm_num
  refine ⟨A, fun c => Ao c + B0 c + B1 c, ⟨hA0, fun c => add_nonneg (add_nonneg (hAo0 c) (hB00 c)) (hB10 c),
    ?_, ?_, ?_, ?_⟩, hA2, ?_⟩
  · intro c μ x y h1 h2 h3 h4
    exact hA c x y (abs_le.mpr ⟨by linarith, h2⟩) (abs_le.mpr ⟨by linarith, h4⟩)
  · intro c μ x y h1 h2 h3 h4
    have := hAo c x y (abs_le.mpr ⟨by linarith, h2⟩) (abs_le.mpr ⟨by linarith, h4⟩)
    have := hB00 c; have := hB10 c
    linarith
  · intro c μ x y h1 h2 h3 h4
    rw [X.R_mul_abs, (X.step_eq (tbSum D s a) c x y).1, ← hbsum 0]
    have := hB0 c (x + 1 / (2 * X.R)) y (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, h4⟩)
    have := hAo0 c; have := hB10 c
    linarith
  · intro c μ x y h1 h2 h3 h4
    rw [X.R_mul_abs, (X.step_eq (tbSum D s a) c x y).2, ← hbsum 1]
    have := hB1 c x (y + 1 / (2 * X.R)) (abs_le.mpr ⟨by linarith, h2⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    have := hAo0 c; have := hB00 c
    linarith
  · have h1 : ∑ c, (Ao c + B0 c + B1 c) ^ 2 ≤ 3 * (∑ c, Ao c ^ 2 + ∑ c, B0 c ^ 2 + ∑ c, B1 c ^ 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ => by
        nlinarith [sq_nonneg (Ao c - B0 c), sq_nonneg (Ao c - B1 c), sq_nonneg (B0 c - B1 c)]
    have k0 := hB02.trans (mul_le_mul_of_nonneg_left (hb 0) (by positivity))
    have k1 := hB12.trans (mul_le_mul_of_nonneg_left (hb 1) (by positivity))
    refine h1.trans ?_
    nlinarith

end TBCell

end PCMMassGap
