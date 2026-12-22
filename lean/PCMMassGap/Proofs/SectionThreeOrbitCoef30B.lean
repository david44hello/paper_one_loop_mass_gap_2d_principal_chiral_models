-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitLowE30B
import Mathlib

/-!
# Section 3, the canonical orbit: the coefficients of the anchored vertex, order by order

The orders of vanishing determine which Taylor coefficients are zero. The remaining ones are collected in four families
`V 0, ..., V 3`: the coefficient of `g ^ (j + 1)` of the anchored vertex at coupling `b = g⁻²` and field `g ζ`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-- A polynomial of order `k` at zero has no coefficients below `k`. -/
lemma coeffs_zero_of_order {J k : ℕ} (c : ℕ → ℝ) {C t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : ∀ t, 0 < t → t ≤ t₀ → |∑ j ∈ Finset.range (J + 1), t ^ j * c j| ≤ C * t ^ k) :
    ∀ j, j < k → j ≤ J → c j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjk hjJ
    set S : ℝ := ∑ i ∈ Finset.range (J + 1), |c i| with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
    -- the coefficient is smaller than every multiple of `t`
    have h1 : ∀ t, 0 < t → t ≤ min t₀ 1 → |c j| ≤ (|C| + S) * t := by
      intro t ht htt
      have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
      have h2 := h t ht (htt.trans (min_le_left _ _))
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hjJ))] at h2
      set R := ∑ i ∈ (Finset.range (J + 1)).erase j, t ^ i * c i with hR
      have h3 : |R| ≤ S * t ^ (j + 1) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [hS, Finset.sum_mul]
        refine le_trans (Finset.sum_le_sum fun i hi => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j _) fun i _ _ => by positivity)
        obtain ⟨hij, hi⟩ := Finset.mem_erase.mp hi
        rcases Nat.lt_or_ge i j with hlt | hge
        · rw [ih i hlt (hlt.trans hjk) (hlt.le.trans hjJ)]; simp
        · rw [abs_mul, abs_of_nonneg (pow_nonneg ht.le _), mul_comm]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 (by omega)) (abs_nonneg _)
      have h4 : C * t ^ k ≤ |C| * t ^ (j + 1) :=
        (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg ht.le _)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 (by omega)) (abs_nonneg _))
      have h5 : |t ^ j * c j| ≤ (|C| + S) * t ^ (j + 1) := by
        have : t ^ j * c j = (t ^ j * c j + R) - R := by ring
        rw [this]
        refine (abs_sub _ _).trans ?_
        rw [add_mul]
        exact add_le_add (h2.trans h4) h3
      rw [abs_mul, abs_of_pos (pow_pos ht j), pow_succ] at h5
      have h6 : t ^ j * |c j| ≤ t ^ j * ((|C| + S) * t) := h5.trans (le_of_eq (by ring))
      exact le_of_mul_le_mul_left h6 (pow_pos ht j)
    by_contra hne
    have hpos : 0 < |c j| := abs_pos.mpr hne
    set t : ℝ := min (min t₀ 1) (|c j| / (2 * (|C| + S + 1))) with ht
    have hden : 0 < 2 * (|C| + S + 1) := by positivity
    have ht0 : 0 < t := lt_min (lt_min ht₀ one_pos) (div_pos hpos hden)
    have h2 := h1 t ht0 (min_le_left _ _)
    have h3 : t * (2 * (|C| + S + 1)) ≤ |c j| := (le_div_iff₀ hden).mp (min_le_right _ _)
    nlinarith [abs_nonneg C]

namespace Fam

variable {Λ : Type} {A B : ℝ} {w : Λ → ℝ}

lemma ev_smul_field {P : Fam Λ} {n : ℕ} (hn : P.Homog n) (t : ℝ) (ζ : Λ → ℝ) :
    P.ev (fun x => t * ζ x) = t ^ n • P.ev ζ := by
  unfold ev
  rw [← tsum_const_smul'']
  refine tsum_congr fun i => ?_
  unfold term
  rw [mprod_smul, hn i, mul_smul]

lemma sigma_ev_fin {κ : Type} [Fintype κ] {P : κ → Fam Λ} {n : κ → ℕ} (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x)
    (hP : ∀ k, (P k).NormLe A w B) (hn : ∀ k, (P k).Homog (n k)) {ζ : Λ → ℝ} {S : ℝ}
    (hζ : ∀ x, |ζ x| ≤ S * w x) : (sigma P).ev ζ = ∑ k, (P k).ev ζ := by
  have h1 : ∀ k, Summable ((P k).term ζ) := fun k => (hP k).summable_ev hA hw (hn k) hζ
  have h2 : ∀ k, Summable fun i => ‖(P k).term ζ i‖ := fun k => (h1 k).norm
  have h3 : Summable ((sigma P).term ζ) := by
    refine Summable.of_norm ((summable_sigma_of_nonneg fun p => norm_nonneg _).mpr ⟨fun k => h2 k, ?_⟩)
    exact Summable.of_finite
  rw [sigma_ev P ζ h3, tsum_fintype]

lemma sigma_normLe_fin {κ : Type} [Fintype κ] {P : κ → Fam Λ} (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x)
    (hP : ∀ k, (P k).NormLe A w B) : (sigma P).NormLe A w (Fintype.card κ * B) := by
  classical
  refine sigma_normLe hA hw (b := fun _ => B) (fun k => hP k) fun S => ?_
  rcases isEmpty_or_nonempty κ with he | ⟨⟨k₀⟩⟩
  · rw [Finset.eq_empty_of_isEmpty S]; simp
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ S) (hP k₀).nonneg

end Fam

/-- The order of a function gives zero coefficients. `π` is one of the two components. -/
lemma TayAt.low_zero {Λ : Type} {A r B : ℝ} {w : Λ → ℝ} {F : (Λ → ℝ) → RPair} {P : ℕ → Fam Λ}
    (h : TayAt A w 6 r B F P) (hA : 0 ≤ A) (hw : ∀ x, 1 ≤ w x) (hr : 0 < r) (π : RPair →ₗ[ℝ] ℝ)
    (hπ : ∀ x, |π x| ≤ ‖x‖) {D : (Λ → ℝ) → Prop} (hD : ∀ ζ, D ζ → ∀ t : ℝ, D fun x => t * ζ x) {k : ℕ}
    (hk : k ≤ 7) (ho : UO D w1 k fun (_ : Unit) ζ => π (F ζ)) :
    ∀ j < k, ∀ ζ, D ζ → (∃ S : ℝ, ∀ x, |ζ x| ≤ S) → π ((P j).ev ζ) = 0 := by
  obtain ⟨C, r', hC, hr', hr1', h1⟩ := ho
  intro j hj ζ hζ ⟨S, hS⟩
  have hw0 : ∀ x, 0 ≤ w x := fun x => zero_le_one.trans (hw x)
  -- a field of size at most one
  have hS1 : 0 < |S| + 1 := by positivity
  set t₀ : ℝ := min r r' / (|S| + 1) with ht₀
  have ht₀0 : 0 < t₀ := div_pos (lt_min hr hr') hS1
  have hsize : ∀ t, 0 ≤ t → t ≤ t₀ → ∀ x, |t * ζ x| ≤ min r r' := fun t ht htt x => by
    rw [abs_mul, abs_of_nonneg ht]
    calc t * |ζ x| ≤ t₀ * (|S| + 1) := mul_le_mul htt
          ((hS x).trans ((le_abs_self S).trans (by linarith))) (abs_nonneg _) ht₀0.le
      _ = _ := div_mul_cancel₀ _ hS1.ne'
  have hsize1 : ∀ t, 0 ≤ t → ∀ x, |t * ζ x| ≤ (t * (|S| + 1)) * 1 := fun t ht x => by
    rw [abs_mul, abs_of_nonneg ht, mul_one]
    exact mul_le_mul_of_nonneg_left ((hS x).trans ((le_abs_self S).trans (by linarith))) ht
  refine coeffs_zero_of_order (J := 6) (k := k) (fun j => π ((P j).ev ζ)) (t₀ := t₀)
    (C := (C + B) * (|S| + 1) ^ 7) ht₀0 (fun t ht htt => ?_) j hj (by omega)
  have hs1 : t * (|S| + 1) ≤ 1 := by
    calc t * (|S| + 1) ≤ t₀ * (|S| + 1) := mul_le_mul_of_nonneg_right htt hS1.le
      _ = min r r' := div_mul_cancel₀ _ hS1.ne'
      _ ≤ 1 := (min_le_right _ _).trans hr1'
  have hs0 : 0 ≤ t * (|S| + 1) := by positivity
  have h2 := h.rem (fun x => t * ζ x) (t * (|S| + 1)) hs0 hs1
    (fun x => (hsize t ht.le htt x).trans (min_le_left _ _))
    fun x => (hsize1 t ht.le x).trans (mul_le_mul_of_nonneg_left (hw x) hs0)
  have h3 := h1 () (fun x => t * ζ x) (t * (|S| + 1)) (hD ζ hζ t) hs0 hs1
    (fun x => (hsize t ht.le htt x).trans (min_le_right _ _)) fun x => hsize1 t ht.le x
  have h4 := (hπ _).trans h2
  rw [map_sub, map_sum] at h4
  have h5 : ∀ j ∈ Finset.range (6 + 1), π ((P j).ev fun x => t * ζ x) = t ^ j * π ((P j).ev ζ) := fun j _ => by
    rw [Fam.ev_smul_field (h.homog j), map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl h5] at h4
  set Q₀ := ∑ j ∈ Finset.range (6 + 1), t ^ j * π ((P j).ev ζ)
  have ht1 : t ≤ 1 := by
    have : t * 1 ≤ t * (|S| + 1) := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg S]) ht.le
    linarith
  have hpow : (|S| + 1) ^ k ≤ (|S| + 1) ^ 7 := pow_le_pow_right₀ (by linarith [abs_nonneg S]) hk
  have hB : 0 ≤ B := h.nonneg
  calc |Q₀| = |π (F fun x => t * ζ x) - (π (F fun x => t * ζ x) - Q₀)| := by rw [sub_sub_cancel]
    _ ≤ C * (t * (|S| + 1)) ^ k + B * (t * (|S| + 1)) ^ (6 + 1) := (abs_sub _ _).trans (add_le_add h3 h4)
    _ ≤ C * (t ^ k * (|S| + 1) ^ 7) + B * (t ^ k * (|S| + 1) ^ 7) := by
        rw [mul_pow, mul_pow]
        refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) hC)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hB)
        exact pow_le_pow_of_le_one ht.le ht1 (by omega)
    _ = _ := by ring

/-! ### Four families from three functions -/

section Orders

variable {Λ : Type}

/-- The coefficients of orders one to four: `E` of degree `j + 3`, `I` of degree `j + 1`, `J` of degree `j - 1`. -/
def ordFam (PE PI PJ : ℕ → Fam Λ) (j : Fin 4) : Fam Λ :=
  Fam.sigma fun k : Fin 3 => match k with
    | 0 => PE (j + 3)
    | 1 => PI (j + 1)
    | 2 => if (j : ℕ) = 0 then Fam.zero else PJ (j - 1)

/-- The anchored vertex at coupling `g⁻²` as a function of `g` and of the field without its factor `g`. -/
noncomputable def ordFun (FE FI FJ : (Λ → ℝ) → RPair) (g : ℝ) (ζ : Λ → ℝ) : RPair :=
  (g ^ 2)⁻¹ • FE (fun x => g * ζ x) + FI (fun x => g * ζ x) + g ^ 2 • FJ (fun x => g * ζ x)

variable {A r B : ℝ} {w : Λ → ℝ} {FE FI FJ : (Λ → ℝ) → RPair} {PE PI PJ : ℕ → Fam Λ}

/-- Length of the monomials of the order `j + 1`. -/
lemma ordFam_length (hE : TayAt A w 6 r B FE PE) (hI : TayAt A w 6 r B FI PI) (hJ : TayAt A w 6 r B FJ PJ)
    (j : Fin 4) (i : (ordFam PE PI PJ j).ι) :
    ((ordFam PE PI PJ j).m i).length ≤ j + 3 ∧ ((ordFam PE PI PJ j).m i).length % 2 = (j + 1) % 2 := by
  obtain ⟨k, i⟩ := i
  match k, i with
  | 0, i =>
    have : ((PE (j + 3)).m i).length = j + 3 := hE.homog _ i
    change ((PE (j + 3)).m i).length ≤ _ ∧ ((PE (j + 3)).m i).length % 2 = _
    omega
  | 1, i =>
    have : ((PI (j + 1)).m i).length = j + 1 := hI.homog _ i
    change ((PI (j + 1)).m i).length ≤ _ ∧ ((PI (j + 1)).m i).length % 2 = _
    omega
  | 2, i =>
    by_cases hj : (j : ℕ) = 0
    · have h1 : (if (j : ℕ) = 0 then Fam.zero else PJ (j - 1)) = (Fam.zero : Fam Λ) := ite_eq_left hj
      exact (cast (congrArg Fam.ι h1) i : Empty).elim
    · have h2 : ∀ P : Fam Λ, P = PJ (j - 1) → ∀ i : P.ι, (P.m i).length = (j : ℕ) - 1 := by
        rintro P rfl i; exact hJ.homog _ i
      have h3 := h2 _ (ite_eq_right hj) i
      change (Fam.m (if (j : ℕ) = 0 then Fam.zero else PJ (j - 1)) i).length ≤ _ ∧
        (Fam.m (if (j : ℕ) = 0 then Fam.zero else PJ (j - 1)) i).length % 2 = _
      omega

lemma ordFam_part (hE : TayAt A w 6 r B FE PE) (hI : TayAt A w 6 r B FI PI) (hJ : TayAt A w 6 r B FJ PJ)
    (j : Fin 4) (k : Fin 3) : ∃ n : ℕ, n ≤ j + 3 ∧
      ((match k with
        | 0 => PE (j + 3)
        | 1 => PI (j + 1)
        | 2 => if (j : ℕ) = 0 then Fam.zero else PJ (j - 1) : Fam Λ)).NormLe A w B ∧
      ((match k with
        | 0 => PE (j + 3)
        | 1 => PI (j + 1)
        | 2 => if (j : ℕ) = 0 then Fam.zero else PJ (j - 1) : Fam Λ)).Homog n := by
  match k with
  | 0 => exact ⟨j + 3, le_rfl, hE.norm _ (by omega), hE.homog _⟩
  | 1 => exact ⟨j + 1, by omega, hI.norm _ (by omega), hI.homog _⟩
  | 2 =>
    by_cases hj : (j : ℕ) = 0
    · simp only [hj, ite_true]
      exact ⟨0, by omega, Fam.zero_normLe hE.nonneg, Fam.zero_homog 0⟩
    · simp only [hj, ite_false]
      exact ⟨j - 1, by omega, hJ.norm _ (by omega), hJ.homog _⟩

lemma ordFam_normLe (hA : 0 ≤ A) (hw : ∀ x, 1 ≤ w x) (hE : TayAt A w 6 r B FE PE)
    (hI : TayAt A w 6 r B FI PI) (hJ : TayAt A w 6 r B FJ PJ) (j : Fin 4) :
    (ordFam PE PI PJ j).NormLe A w (3 * B) := by
  have h := Fam.sigma_normLe_fin (B := B) hA (fun x => zero_le_one.trans (hw x)) fun k : Fin 3 =>
    (ordFam_part hE hI hJ j k).choose_spec.2.1
  simpa [ordFam] using h

lemma ordFam_ev (hA : 0 ≤ A) (hw : ∀ x, 1 ≤ w x) (hE : TayAt A w 6 r B FE PE)
    (hI : TayAt A w 6 r B FI PI) (hJ : TayAt A w 6 r B FJ PJ) (j : Fin 4) {ζ : Λ → ℝ} {S : ℝ}
    (hζ : ∀ x, |ζ x| ≤ S * w x) : (ordFam PE PI PJ j).ev ζ =
      (PE (j + 3)).ev ζ + (PI (j + 1)).ev ζ + if (j : ℕ) = 0 then 0 else (PJ (j - 1)).ev ζ := by
  have h := Fam.sigma_ev_fin (B := B) hA (fun x => zero_le_one.trans (hw x))
    (fun k : Fin 3 => (ordFam_part hE hI hJ j k).choose_spec.2.1)
    (fun k => (ordFam_part hE hI hJ j k).choose_spec.2.2) hζ
  unfold ordFam
  rw [h, Fin.sum_univ_three]
  congr 1
  split_ifs <;> simp

/-- **Expansion of the anchored vertex through order four.** -/
lemma ordFun_expansion (hA : 0 ≤ A) (hw : ∀ x, 1 ≤ w x) (hr1 : r ≤ 1) (hE : TayAt A w 6 r B FE PE)
    (hI : TayAt A w 6 r B FI PI) (hJ : TayAt A w 6 r B FJ PJ) {ζ : Λ → ℝ} {g S : ℝ} (hg : 0 < g)
    (hg1 : g ≤ 1) (hS : 1 ≤ S) (hζr : ∀ x, |g * ζ x| ≤ r) (hζ : ∀ x, |ζ x| ≤ S * w x)
    (hE0 : ∀ j < 3, (PE j).ev ζ = 0) (hI0 : (PI 0).ev ζ = 0) (hJ0 : (PJ 0).ev ζ = 0) :
    ‖ordFun FE FI FJ g ζ - ∑ j : Fin 4, g ^ ((j : ℕ) + 1) • (ordFam PE PI PJ j).ev ζ‖ ≤
      60 * B * (g ^ 5 * S ^ 7) := by
  have hB : 0 ≤ B := hE.nonneg
  have hw0 : ∀ x, 0 ≤ w x := fun x => zero_le_one.trans (hw x)
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have hbd : ∀ {F : (Λ → ℝ) → RPair} {P : ℕ → Fam Λ}, TayAt A w 6 r B F P → ∀ j ≤ 6,
      ‖(P j).ev ζ‖ ≤ B * S ^ j := fun h j hj => h.ev_norm_le hA hw0 hj hS0 hζ
  have hgζ : ∀ x, |g * ζ x| ≤ (g * S) * w x := fun x => by
    rw [abs_mul, abs_of_pos hg, mul_assoc]; exact mul_le_mul_of_nonneg_left (hζ x) hg.le
  have hsm : ∀ (c : ℝ) (x : RPair), 0 ≤ c → ‖c • x‖ = c * ‖x‖ := fun c x hc => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  -- the error of one of the functions, with a prefactor
  have hpS : ∀ j ≤ 7, S ^ j ≤ S ^ 7 := fun j hj => pow_le_pow_right₀ hS hj
  have hg5 : 0 < g ^ 5 := pow_pos hg 5
  have hS7 : 0 ≤ S ^ 7 := pow_nonneg hS0 7
  -- remainder at the field `g ζ`, for all sizes
  have hrem : ∀ {F : (Λ → ℝ) → RPair} {P : ℕ → Fam Λ}, TayAt A w 6 r B F P →
      ‖F (fun x => g * ζ x) - ∑ j ∈ Finset.range 7, g ^ j • (P j).ev ζ‖ ≤ 15 * B * (g * S) ^ 7 := by
    intro F P h
    have e1 : ∀ j ∈ Finset.range 7, g ^ j • (P j).ev ζ = (P j).ev fun x => g * ζ x := fun j _ =>
      (Fam.ev_smul_field (h.homog j) g ζ).symm
    rcases le_total (g * S) 1 with hle | hge
    · rw [Finset.sum_congr rfl e1]
      refine (h.rem _ _ (by positivity) hle hζr hgζ).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have h1 : ‖F fun x => g * ζ x‖ ≤ 8 * B := by
        have := h.norm_le hA hw0 (s := 1) zero_le_one le_rfl hζr fun x => by
          rw [one_mul]; exact ((hζr x).trans hr1).trans (hw x)
        norm_num at this; linarith
      have hp : ∀ j ≤ 7, (g * S) ^ j ≤ (g * S) ^ 7 := fun j hj => pow_le_pow_right₀ hge hj
      have h2 : ‖∑ j ∈ Finset.range 7, g ^ j • (P j).ev ζ‖ ≤ 7 * B * (g * S) ^ 7 := by
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ _j ∈ Finset.range 7, B * (g * S) ^ 7 := Finset.sum_le_sum fun j hj => by
              have hj' := Finset.mem_range.mp hj
              rw [hsm _ _ (pow_nonneg hg.le _)]
              calc _ ≤ g ^ j * (B * S ^ j) := mul_le_mul_of_nonneg_left (hbd h j (by omega)) (by positivity)
                _ = B * (g * S) ^ j := by rw [mul_pow]; ring
                _ ≤ _ := mul_le_mul_of_nonneg_left (hp j (by omega)) hB
          _ = _ := by simp; ring
      calc _ ≤ 8 * B + 7 * B * (g * S) ^ 7 := (norm_sub_le _ _).trans (add_le_add h1 h2)
        _ ≤ 8 * B * (g * S) ^ 7 + 7 * B * (g * S) ^ 7 := by
            exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hge)) le_rfl
        _ = _ := by ring
  have rE := hrem hE
  have rI := hrem hI
  have rJ := hrem hJ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at rE rI rJ
  rw [hE0 0 (by norm_num), hE0 1 (by norm_num), hE0 2 (by norm_num)] at rE
  rw [hI0] at rI
  rw [hJ0] at rJ
  have hsum : ordFun FE FI FJ g ζ - ∑ j : Fin 4, g ^ ((j : ℕ) + 1) • (ordFam PE PI PJ j).ev ζ =
      (g ^ 2)⁻¹ • (FE (fun x => g * ζ x) - (g ^ 0 • (0 : RPair) + g ^ 1 • (0 : RPair) + g ^ 2 • (0 : RPair) +
        g ^ 3 • (PE 3).ev ζ + g ^ 4 • (PE 4).ev ζ + g ^ 5 • (PE 5).ev ζ + g ^ 6 • (PE 6).ev ζ)) +
      ((FI (fun x => g * ζ x) - (g ^ 0 • (0 : RPair) + g ^ 1 • (PI 1).ev ζ + g ^ 2 • (PI 2).ev ζ +
        g ^ 3 • (PI 3).ev ζ + g ^ 4 • (PI 4).ev ζ + g ^ 5 • (PI 5).ev ζ + g ^ 6 • (PI 6).ev ζ)) +
        (g ^ 5 • (PI 5).ev ζ + g ^ 6 • (PI 6).ev ζ)) +
      (g ^ 2 • (FJ (fun x => g * ζ x) - (g ^ 0 • (0 : RPair) + g ^ 1 • (PJ 1).ev ζ + g ^ 2 • (PJ 2).ev ζ +
        g ^ 3 • (PJ 3).ev ζ + g ^ 4 • (PJ 4).ev ζ + g ^ 5 • (PJ 5).ev ζ + g ^ 6 • (PJ 6).ev ζ)) +
        (g ^ 5 • (PJ 3).ev ζ + g ^ 6 • (PJ 4).ev ζ + g ^ 7 • (PJ 5).ev ζ + g ^ 8 • (PJ 6).ev ζ)) := by
    unfold ordFun
    simp only [ordFam_ev hA hw hE hI hJ _ hζ]
    rw [Fin.sum_univ_four]
    have hgne : g ≠ 0 := hg.ne'
    refine Prod.ext ?_ ?_
    · simp [hJ0]; field_simp; ring
    · simp [hJ0]; field_simp; ring
  rw [hsum]
  -- the pieces
  have hgg : ∀ n, 5 ≤ n → g ^ n ≤ g ^ 5 := fun n hn => pow_le_pow_of_le_one hg.le hg1 hn
  have hone : ∀ {F : (Λ → ℝ) → RPair} {P : ℕ → Fam Λ}, TayAt A w 6 r B F P → ∀ n, 5 ≤ n → ∀ j ≤ 6,
      ‖g ^ n • (P j).ev ζ‖ ≤ B * (g ^ 5 * S ^ 7) := by
    intro F P h n hn j hj
    rw [hsm _ _ (pow_nonneg hg.le _)]
    calc _ ≤ g ^ 5 * (B * S ^ 7) := mul_le_mul (hgg n hn)
          ((hbd h j hj).trans (mul_le_mul_of_nonneg_left (hpS j (by omega)) hB)) (norm_nonneg _) hg5.le
      _ = _ := by ring
  have p1 : ∀ X : RPair, ‖X‖ ≤ 15 * B * (g * S) ^ 7 → ‖(g ^ 2)⁻¹ • X‖ ≤ 15 * B * (g ^ 5 * S ^ 7) := fun X hX => by
    rw [hsm _ _ (by positivity)]
    calc _ ≤ (g ^ 2)⁻¹ * (15 * B * (g * S) ^ 7) := mul_le_mul_of_nonneg_left hX (by positivity)
      _ = _ := by rw [mul_pow]; field_simp
  have p2 : ∀ X : RPair, ‖X‖ ≤ 15 * B * (g * S) ^ 7 → ‖X‖ ≤ 15 * B * (g ^ 5 * S ^ 7) := fun X hX =>
    hX.trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hgg 7 (by norm_num)) hS7) (by positivity))
  have p3 : ∀ X : RPair, ‖X‖ ≤ 15 * B * (g * S) ^ 7 → ‖g ^ 2 • X‖ ≤ 15 * B * (g ^ 5 * S ^ 7) := fun X hX => by
    rw [hsm _ _ (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hg.le hg1)).trans (p2 X hX)
  have q0 : 0 ≤ B * (g ^ 5 * S ^ 7) := by positivity
  refine (norm_add₃_le).trans ?_
  have a1 := p1 _ rE
  have a2 := (norm_add_le _ _).trans (add_le_add (p2 _ rI) ((norm_add_le _ _).trans
    (add_le_add (hone hI 5 le_rfl 5 (by norm_num)) (hone hI 6 (by norm_num) 6 le_rfl))))
  have a3 := (norm_add_le _ _).trans (add_le_add (p3 _ rJ) ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      (hone hJ 5 le_rfl 3 (by norm_num)) (hone hJ 6 (by norm_num) 4 (by norm_num))))
        (hone hJ 7 (by norm_num) 5 (by norm_num)))) (hone hJ 8 (by norm_num) 6 le_rfl))))
  refine (add_le_add (add_le_add a1 a2) a3).trans ?_
  linarith

/-- Size of the anchored vertex at small fields. -/
lemma ordFun_size (hA : 0 ≤ A) (hw : ∀ x, 1 ≤ w x) (hE : TayAt A w 6 r B FE PE)
    (hI : TayAt A w 6 r B FI PI) (hJ : TayAt A w 6 r B FJ PJ) {ζ : Λ → ℝ} {g s : ℝ} (hg : 0 < g)
    (hg1 : g ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hζr : ∀ x, |g * ζ x| ≤ r) (hζ : ∀ x, |g * ζ x| ≤ s * w x)
    (hE0 : ∀ j < 3, (PE j).ev ζ = 0) (hI0 : ∀ ζ, (PI 0).ev ζ = 0) (hJ0 : ∀ ζ, (PJ 0).ev ζ = 0) :
    ‖ordFun FE FI FJ g ζ‖ ≤ 5 * B * ((g ^ 2)⁻¹ * s ^ 3) + 14 * B * s := by
  have hB : 0 ≤ B := hE.nonneg
  have hw0 : ∀ x, 0 ≤ w x := fun x => zero_le_one.trans (hw x)
  have hsm : ∀ (c : ℝ) (x : RPair), 0 ≤ c → ‖c • x‖ = c * ‖x‖ := fun c x hc => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  have h1 : ‖FE fun x => g * ζ x‖ ≤ 5 * B * s ^ 3 := by
    have h2 := hE.rem _ s hs hs1 hζr hζ
    have h3 : ∀ j < 3, (PE j).ev (fun x => g * ζ x) = 0 := fun j hj => by
      rw [Fam.ev_smul_field (hE.homog j), hE0 j hj, smul_zero]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h2
    rw [h3 0 (by norm_num), h3 1 (by norm_num), h3 2 (by norm_num)] at h2
    simp only [zero_add] at h2
    have h4 : ∀ j, 3 ≤ j → j ≤ 6 → ‖(PE j).ev fun x => g * ζ x‖ ≤ B * s ^ 3 := fun j hj hj6 =>
      (hE.ev_norm_le hA hw0 hj6 hs hζ).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs hs1 hj) hB)
    have h5 : B * s ^ (6 + 1) ≤ B * s ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs hs1 (by norm_num)) hB
    set X := (PE 3).ev (fun x => g * ζ x) + (PE 4).ev (fun x => g * ζ x) + (PE 5).ev (fun x => g * ζ x) +
      (PE 6).ev (fun x => g * ζ x) with hX
    have h6 : ‖X‖ ≤ 4 * (B * s ^ 3) := by
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (h4 3 le_rfl (by norm_num)) (h4 4 (by norm_num) (by norm_num))))
          (h4 5 (by norm_num) (by norm_num)))) (h4 6 (by norm_num) le_rfl)).trans (le_of_eq (by ring)))
    calc _ = ‖((FE fun x => g * ζ x) - X) + X‖ := by rw [sub_add_cancel]
      _ ≤ B * s ^ 3 + 4 * (B * s ^ 3) := (norm_add_le _ _).trans (add_le_add (h2.trans h5) h6)
      _ = _ := by ring
  have h2 : ‖FI fun x => g * ζ x‖ ≤ 7 * B * s := by
    have := hI.norm_le_of_zero hA hw0 hI0 hs hs1 hζr hζ
    norm_num at this; linarith
  have h3 : ‖FJ fun x => g * ζ x‖ ≤ 7 * B * s := by
    have := hJ.norm_le_of_zero hA hw0 hJ0 hs hs1 hζr hζ
    norm_num at this; linarith
  unfold ordFun
  refine norm_add₃_le.trans ?_
  rw [hsm _ _ (by positivity), hsm _ _ (by positivity)]
  have h4 : g ^ 2 * ‖FJ fun x => g * ζ x‖ ≤ 7 * B * s :=
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hg.le hg1)).trans h3
  have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (g ^ 2)⁻¹ by positivity)
  linarith

end Orders

/-! ### The anchored vertex of the model -/

section Model

variable (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {L : ℕ}
  (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L)

/-- The anchored vertex at depth `h`, coupling `g⁻²` and field `g ζ`. -/
noncomputable def aFun (h : ℕ) {σ : ℝ} (l : CanonLists M σ) (g : ℝ) (ζ : Leg M.dim → ℝ) : ℝ :=
  (g ^ 2)⁻¹ * pE M T fam spec h l (fun x => g * ζ x) + pI M T fam spec h l (fun x => g * ζ x) +
    g ^ 2 * pJ M T fam spec h l fun x => g * ζ x

/-- Two consecutive depths. -/
noncomputable def vFun {σ β : ℝ} (s : DI M L σ β) (g : ℝ) (ζ : Leg M.dim → ℝ) : RPair :=
  (aFun M T fam spec s.h s.l g ζ, aFun M T fam spec (s.h + 1) s.l' g ζ)

/-- Properties of the four coefficient families of the anchored vertex. -/
structure VertexOrders {σ β : ℝ} (s : DI M L σ β) (τ B r : ℝ) (V : Fin 4 → Fam (Leg M.dim)) : Prop where
  norm : ∀ j, (V j).NormLe s.A (lwt L τ 0) B
  len : ∀ j i, ((V j).m i).length ≤ j + 3 ∧ ((V j).m i).length % 2 = (j + 1) % 2
  exp : ∀ (ζ : Leg M.dim → ℝ) (g S : ℝ), 0 < g → g ≤ 1 → 1 ≤ S → (∀ x, |g * ζ x| ≤ r) →
    (∀ x, |ζ x| ≤ S * lwt L τ 0 x) → (∃ R : ℝ, ∀ x, |ζ x| ≤ R) →
      ‖vFun M T fam spec s g ζ - ∑ j : Fin 4, g ^ ((j : ℕ) + 1) • (V j).ev ζ‖ ≤ B * (g ^ 5 * S ^ 7)
  size : ∀ (ζ : Leg M.dim → ℝ) (g t : ℝ), 0 < g → g ≤ 1 → 0 ≤ t → t ≤ 1 → (∀ x, |g * ζ x| ≤ r) →
    (∀ x, |g * ζ x| ≤ t * lwt L τ 0 x) → (∃ R : ℝ, ∀ x, |ζ x| ≤ R) →
      ‖vFun M T fam spec s g ζ‖ ≤ B * ((g ^ 2)⁻¹ * t ^ 3) + B * t
  first : ∀ (ζ : Leg M.dim → ℝ), (∃ R : ℝ, ∀ x, |ζ x| ≤ R) → (∀ p, ζ (.inr p) = 0) → ∀ t : ℝ,
    (V 0).ev (fun x => t * ζ x) = t • (V 0).ev ζ

variable {M T fam spec} [NeZero L] {τ σ β : ℝ}

/-- **The four orders of the anchored vertex**, with one bound for all depths and all lists of norm at most `β`. -/
theorem exists_vertexOrders (H : StepCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) :
    ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ r ≤ 1 ∧ ∀ s : DI M L σ β, ∃ V : Fin 4 → Fam (Leg M.dim),
      VertexOrders M T fam spec s τ B r V := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hσ0 : 0 ≤ σ := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hL
    linarith [H.τ_pos]
  obtain ⟨B₁, r₁, hB₁, hr₁, hr₁1, hE⟩ := uE (σ := σ) (β := β) H hσ
  obtain ⟨B₂, r₂, hB₂, hr₂, hr₂1, hI⟩ := uI (σ := σ) (β := β) H hσ
  obtain ⟨B₃, r₃, hB₃, hr₃, hr₃1, hJ⟩ := uJ (σ := σ) (β := β) H hσ
  set B : ℝ := B₁ + B₂ + B₃ with hB
  set r : ℝ := min r₁ (min r₂ r₃) with hr
  have hB0 : 0 ≤ B := by positivity
  have hr0 : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  refine ⟨60 * B, r, by positivity, hr0, (min_le_left _ _).trans hr₁1, fun s => ?_⟩
  obtain ⟨PE, hPE⟩ := hE (s, ())
  obtain ⟨PI, hPI⟩ := hI (s, ())
  obtain ⟨PJ, hPJ⟩ := hJ (s, ())
  replace hPE := hPE.mono (B' := B) (r' := r) (by linarith) (min_le_left _ _)
  replace hPI := hPI.mono (B' := B) (r' := r) (by linarith) ((min_le_right _ _).trans (min_le_left _ _))
  replace hPJ := hPJ.mono (B' := B) (r' := r) (by linarith) ((min_le_right _ _).trans (min_le_right _ _))
  have hw : ∀ x, 1 ≤ lwt L τ 0 x := fun x => one_le_lwt (d := M.dim) L H.τ_pos.le 0 x
  -- the coefficients that vanish
  have hE0 : ∀ j < 3, ∀ ζ : Leg M.dim → ℝ, (∃ R : ℝ, ∀ x, |ζ x| ≤ R) → (PE j).ev ζ = 0 := fun j hj ζ hζ => by
    refine Prod.ext ?_ ?_
    · exact hPE.low_zero s.hA hw hr0 (LinearMap.fst ℝ ℝ ℝ) norm_fst_le (D := fun _ => True) (fun _ _ _ => trivial)
        (by norm_num) (ordE_three s.h H hσ0 s.l) j hj ζ trivial hζ
    · exact hPE.low_zero s.hA hw hr0 (LinearMap.snd ℝ ℝ ℝ) norm_snd_le (D := fun _ => True) (fun _ _ _ => trivial)
        (by norm_num) (ordE_three (s.h + 1) H hσ0 s.l') j hj ζ trivial hζ
  have hE3 : ∀ ζ : Leg M.dim → ℝ, (∃ R : ℝ, ∀ x, |ζ x| ≤ R) → (∀ p, ζ (.inr p) = 0) → (PE 3).ev ζ = 0 :=
    fun ζ hζ hz => by
      have hD : ∀ ζ : Leg M.dim → ℝ, (∀ p, ζ (.inr p) = 0) → ∀ t : ℝ, ∀ p, t * ζ (.inr p) = 0 :=
        fun ζ h t p => by rw [h, mul_zero]
      refine Prod.ext ?_ ?_
      · exact hPE.low_zero s.hA hw hr0 (LinearMap.fst ℝ ℝ ℝ) norm_fst_le (D := fun ζ => ∀ p, ζ (.inr p) = 0) hD
          (by norm_num) (ordE_four s.h H (fun _ h => h) hσ0 s.l) 3 (by norm_num) ζ hz hζ
      · exact hPE.low_zero s.hA hw hr0 (LinearMap.snd ℝ ℝ ℝ) norm_snd_le (D := fun ζ => ∀ p, ζ (.inr p) = 0) hD
          (by norm_num) (ordE_four (s.h + 1) H (fun _ h => h) hσ0 s.l') 3 (by norm_num) ζ hz hζ
  have hI0 : ∀ ζ, (PI 0).ev ζ = 0 := fun ζ => by
    exact (hPI.ev_zero hr0.le ζ).trans (Prod.ext (pI_zero _ H.frame _) (pI_zero _ H.frame _))
  have hJ0 : ∀ ζ, (PJ 0).ev ζ = 0 := fun ζ => by
    exact (hPJ.ev_zero hr0.le ζ).trans (Prod.ext (pJ_zero _ _) (pJ_zero _ _))
  have hord : ∀ g ζ, vFun M T fam spec s g ζ = ordFun
      (fun ζ => (pE M T fam spec s.h s.l ζ, pE M T fam spec (s.h + 1) s.l' ζ))
      (fun ζ => (pI M T fam spec s.h s.l ζ, pI M T fam spec (s.h + 1) s.l' ζ))
      (fun ζ => (pJ M T fam spec s.h s.l ζ, pJ M T fam spec (s.h + 1) s.l' ζ)) g ζ := fun g ζ => by
    unfold vFun aFun ordFun; ext <;> simp
  refine ⟨ordFam PE PI PJ, ⟨fun j => (ordFam_normLe s.hA hw hPE hPI hPJ j).mono (by linarith),
    fun j i => ordFam_length hPE hPI hPJ j i, fun ζ g S hg hg1 hS h1 h2 h3 => ?_,
    fun ζ g t hg hg1 ht ht1 h1 h2 h3 => ?_, fun ζ hζ hz t => ?_⟩⟩
  · rw [hord]
    exact ordFun_expansion s.hA hw ((min_le_left _ _).trans hr₁1) hPE hPI hPJ hg hg1 hS h1 h2
      (fun j hj => hE0 j hj ζ h3) (hI0 ζ) (hJ0 ζ)
  · rw [hord]
    refine (ordFun_size s.hA hw hPE hPI hPJ hg hg1 ht ht1 h1 h2 (fun j hj => hE0 j hj ζ h3) hI0 hJ0).trans ?_
    have h4 : 0 ≤ (g ^ 2)⁻¹ * t ^ 3 := by positivity
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) h4) (mul_le_mul_of_nonneg_right (by linarith) ht)
  · obtain ⟨R, hR⟩ := hζ
    have h1 : ∀ x, |ζ x| ≤ |R| * lwt L τ 0 x := fun x =>
      ((hR x).trans (le_abs_self R)).trans (le_mul_of_one_le_right (abs_nonneg R) (hw x))
    have h2 : ∀ x, |t * ζ x| ≤ (|t| * |R|) * lwt L τ 0 x := fun x => by
      rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h1 x) (abs_nonneg t)
    rw [ordFam_ev s.hA hw hPE hPI hPJ 0 h1, ordFam_ev s.hA hw hPE hPI hPJ 0 h2]
    have h3 : (PE ((0 : Fin 4) + 3 : ℕ)).ev ζ = 0 := hE3 ζ ⟨R, hR⟩ hz
    have h4 : (PE ((0 : Fin 4) + 3 : ℕ)).ev (fun x => t * ζ x) = 0 :=
      hE3 _ ⟨|t| * |R|, fun x => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hR x).trans (le_abs_self R)) (abs_nonneg t)⟩
        fun p => by rw [hz, mul_zero]
    rw [h3, h4, Fam.ev_smul_field (hPI.homog _)]
    simp

end Model

end PCMMassGap
