-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.PolymerGasDefs
public import PCMMassGap.Proofs.KoteckyPreissProofTuple
import PCMMassGap.Proofs.KoteckyPreissProofSeries
import Mathlib

/-!
# The Kotecky-Preiss cluster expansion of a finite polymer gas

`kotecky_preiss_finite_empty_bg_proof` proves the field `kotecky_preiss_finite_empty_bg` of `KoteckyPreissFacts`.

1. A cluster with a root polymer `γ₀` falls apart into clusters that touch `γ₀` when the root is taken away. For the
   absolute sums this gives `n * s n ≤ ∑_{i + j = n} i * K i * s j` (`kp_rooted_rec`), hence `∑ s ≤ exp (∑ K)`.
2. A cluster that touches `γ₀` contains a polymer incompatible with `γ₀`, which serves as root
   (`kp_touch_le`). With the criterion, induction on the number of polymers gives `∑ K ≤ a γ₀`
   (`kp_touch_bound`).
3. With absolute convergence known, `log Z` is the sum of the series, because the hard-core factors satisfy the same
   recursion with equality.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

section Bounds

variable {Pol : Type} [Fintype Pol] [DecidableEq Pol] (G : FinitePolymerGas Pol) (Λ : Finset Pol)

/-- The absolute value of the coefficient of a cluster that touches `γ₀`, and `0` for the others. -/
noncomputable def kpTouch (γ₀ : Pol) (n : ℕ) (γ : Fin n → Λ) : ℝ :=
  if ∃ i, G.incomp γ₀ (γ i).1 then |ursellCoeff G fun i => (γ i).1| else 0

/-- The absolute value of the coefficient of a cluster with the additional root `γ₀`. -/
noncomputable def kpRootAbs (γ₀ : Pol) (n : ℕ) (γ : Fin n → Λ) : ℝ :=
  |ursellCoeff G (Fin.cons γ₀ (fun i => (γ i).1) : Fin (n + 1) → Pol)|

variable {Λ}

lemma kpTouch_nonneg (γ₀ : Pol) (n : ℕ) (γ : Fin n → Λ) : 0 ≤ kpTouch G Λ γ₀ n γ := by
  unfold kpTouch
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

lemma kpSum_nonneg {P : Type*} [Fintype P] {v : P → ℝ} (hv : ∀ x, 0 ≤ v x) {A : ∀ n, (Fin n → P) → ℝ}
    (hA : ∀ n γ, 0 ≤ A n γ) (n : ℕ) : 0 ≤ kpSum v A n :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun γ _ => mul_nonneg (hA n γ) (Finset.prod_nonneg fun _ _ => hv _))

/-- Step 1 for one tuple. -/
lemma kpRootAbs_le (γ₀ : Pol) {n : ℕ} (γ : Fin n → Λ) (j : Fin n) :
    kpRootAbs G Λ γ₀ n γ ≤ ∑ J : Finset (Fin n) with j ∈ J,
      kpTouch G Λ γ₀ J.card (γ ∘ J.orderEmbOfFin rfl) * kpRootAbs G Λ γ₀ Jᶜ.card (γ ∘ Jᶜ.orderEmbOfFin rfl) := by
  unfold kpRootAbs
  rw [ursell_root_recursion G γ₀ (fun i => (γ i).1) j, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (abs_nonneg _)
  unfold kpTouch
  by_cases h : ∃ i, G.incomp γ₀ ((γ ∘ J.orderEmbOfFin rfl) i).1
  · rw [ite_eq_left h, ite_eq_left (show ∃ i, G.incomp γ₀ (((fun i => (γ i).1) ∘ J.orderEmbOfFin rfl) i) from h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ ∃ i, G.incomp γ₀ (((fun i => (γ i).1) ∘ J.orderEmbOfFin rfl) i) from h),
      abs_zero]

/-- Step 1: the recursion for the absolute sums with a root. -/
lemma kp_rooted_rec {v : Λ → ℝ} (hv : ∀ x, 0 ≤ v x) (γ₀ : Pol) (n : ℕ) :
    (n : ℝ) * kpSum v (kpRootAbs G Λ γ₀) n ≤
      ∑ p ∈ Finset.antidiagonal n, (p.1 : ℝ) * kpSum v (kpTouch G Λ γ₀) p.1 * kpSum v (kpRootAbs G Λ γ₀) p.2 := by
  have hfac : (0 : ℝ) < Nat.factorial n := Nat.cast_pos.2 (Nat.factorial_pos n)
  refine le_of_mul_le_mul_left ?_ hfac
  rw [← kp_convolution, mul_left_comm, factorial_mul_kpSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun γ _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => hv _)
  calc (n : ℝ) * kpRootAbs G Λ γ₀ n γ = ∑ _j : Fin n, kpRootAbs G Λ γ₀ n γ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ => kpRootAbs_le G γ₀ γ j

lemma kpSum_root_zero (v : Λ → ℝ) (γ₀ : Pol) : kpSum v (kpRootAbs G Λ γ₀) 0 = 1 := by
  have h1 : ∀ γ : Fin 0 → Λ, kpRootAbs G Λ γ₀ 0 γ = 1 := by
    intro γ
    have hcore : ∀ δ : Fin 1 → Pol, ursellCoeff G δ = 1 := by
      intro δ
      have h := kpCore_recursion G δ 0
      have hone : ∀ {m : ℕ} (hm : m ≤ 1) (δ : Fin m → Pol), kpCore G δ = 1 := by
        intro m hm δ
        refine kpCore_of_compatible G fun i j hij => absurd (Fin.ext ?_) hij
        have := i.2
        have := j.2
        omega
      have hfil : (Finset.univ.filter fun J : Finset (Fin 1) => (0 : Fin 1) ∈ J) = {Finset.univ} := by
        ext J
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h0
          ext x
          rw [Subsingleton.elim x 0]
          simp [h0]
        · rintro rfl
          exact Finset.mem_univ _
      rw [hone le_rfl, hfil, Finset.sum_singleton,
        hone (by rw [Finset.compl_univ, Finset.card_empty]; exact Nat.zero_le 1), mul_one,
        ← kpU_part, ← ursellCoeff_eq_kpU] at h
      exact h.symm
    unfold kpRootAbs
    rw [hcore, abs_one]
  simp [kpSum, h1]

/-- Step 1: the partial sums with a root are at most the exponential of the partial sums over the clusters that
touch the root. -/
lemma kp_rooted_exp {v : Λ → ℝ} (hv : ∀ x, 0 ≤ v x) (γ₀ : Pol) (N : ℕ) :
    ∑ n ∈ Finset.range N, kpSum v (kpRootAbs G Λ γ₀) n ≤
      Real.exp (∑ n ∈ Finset.range N, kpSum v (kpTouch G Λ γ₀) n) :=
  kp_exp_bound _ _ (kpSum_nonneg hv fun n γ => kpTouch_nonneg G γ₀ n γ)
    (kpSum_nonneg hv fun _ _ => abs_nonneg _) (kpSum_root_zero G v γ₀) (kp_rooted_rec G hv γ₀) N

/-- Step 2: a cluster that touches `γ₀` has a root incompatible with `γ₀`. -/
lemma kp_touch_le {v : Λ → ℝ} (hv : ∀ x, 0 ≤ v x) (γ₀ : Pol) (n : ℕ) :
    kpSum v (kpTouch G Λ γ₀) (n + 1) ≤
      ∑ x : Λ with G.incomp γ₀ x.1, v x * kpSum v (kpRootAbs G Λ x.1) n := by
  classical
  have hfac : (0 : ℝ) < Nat.factorial (n + 1) := Nat.cast_pos.2 (Nat.factorial_pos _)
  refine le_of_mul_le_mul_left ?_ hfac
  rw [factorial_mul_kpSum]
  have hpoint : ∀ γ : Fin (n + 1) → Λ, kpTouch G Λ γ₀ (n + 1) γ * ∏ i, v (γ i) ≤
      ∑ i : Fin (n + 1), if G.incomp γ₀ (γ i).1 then
        |ursellCoeff G fun i => (γ i).1| * ∏ i, v (γ i) else 0 := by
    intro γ
    have hprod : 0 ≤ |ursellCoeff G fun i => (γ i).1| * ∏ i, v (γ i) :=
      mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ => hv _)
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ if G.incomp γ₀ (γ i).1 then
        |ursellCoeff G fun i => (γ i).1| * ∏ i, v (γ i) else 0 := by
      intro i _
      split_ifs
      · exact hprod
      · exact le_rfl
    unfold kpTouch
    by_cases h : ∃ i, G.incomp γ₀ (γ i).1
    · rw [ite_eq_left h]
      obtain ⟨i, hi⟩ := h
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum hterm (Finset.mem_univ i))
      rw [ite_eq_left hi]
    · rw [ite_eq_right h, zero_mul]
      exact Finset.sum_nonneg hterm
  refine (Finset.sum_le_sum fun γ _ => hpoint γ).trans ?_
  rw [Finset.sum_comm]
  have hlabel : ∀ i : Fin (n + 1), (∑ γ : Fin (n + 1) → Λ, if G.incomp γ₀ (γ i).1 then
      |ursellCoeff G fun i => (γ i).1| * ∏ i, v (γ i) else 0) =
      (Nat.factorial n : ℝ) * ∑ x : Λ with G.incomp γ₀ x.1, v x * kpSum v (kpRootAbs G Λ x.1) n := by
    intro i
    rw [← (Fin.insertNthEquiv (fun _ => Λ) i).sum_comp, Fintype.sum_prod_type, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : G.incomp γ₀ x.1
    · rw [ite_eq_left hx, mul_left_comm, factorial_mul_kpSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      have hval : (fun k => ((i.insertNth x γ : Fin (n + 1) → Λ) k).1) =
          (i.insertNth x.1 (fun k => (γ k).1) : Fin (n + 1) → Pol) := by
        funext k
        refine Fin.succAboveCases i ?_ (fun k => ?_) k
        · simp
        · simp
      have happ : (Fin.insertNthEquiv (fun _ => Λ) i) (x, γ) = (i.insertNth x γ : Fin (n + 1) → Λ) := rfl
      rw [happ, Fin.insertNth_apply_same, ite_eq_left hx, hval, ursellCoeff_insertNth,
        Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same]
      simp only [Fin.insertNth_apply_succAbove, kpRootAbs]
      ring
    · rw [ite_eq_right hx, mul_zero]
      refine Finset.sum_eq_zero fun γ _ => ?_
      have happ : (Fin.insertNthEquiv (fun _ => Λ) i) (x, γ) = (i.insertNth x γ : Fin (n + 1) → Λ) := rfl
      rw [happ, Fin.insertNth_apply_same, ite_eq_right hx]
  rw [Finset.sum_congr rfl fun i _ => hlabel i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.factorial_succ]
  push_cast
  exact le_of_eq (by ring)

/-- Step 2: under the criterion, the sum over the clusters that touch `γ₀` is at most `a γ₀`. -/
theorem kp_touch_bound {v : Λ → ℝ} (hv : ∀ x, 0 ≤ v x) (a : Pol → ℝ) (ha : ∀ γ ∈ Λ, 0 ≤ a γ)
    (hKP : ∀ γ ∈ Λ, ∑ x : Λ with G.incomp γ x.1, v x * Real.exp (a x.1) ≤ a γ) (N : ℕ) :
    ∀ γ₀ ∈ Λ, ∑ n ∈ Finset.range N, kpSum v (kpTouch G Λ γ₀) n ≤ a γ₀ := by
  induction N with
  | zero =>
    intro γ₀ hγ₀
    simpa using ha γ₀ hγ₀
  | succ N ih =>
    intro γ₀ hγ₀
    have hzero : kpSum v (kpTouch G Λ γ₀) 0 = 0 := by
      simp [kpSum, kpTouch]
    rw [Finset.sum_range_succ', hzero, add_zero]
    refine (Finset.sum_le_sum fun n _ => kp_touch_le G hv γ₀ n).trans ?_
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (hKP γ₀ hγ₀)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hv x)
    exact (kp_rooted_exp G hv x.1 N).trans (Real.exp_le_exp.2 (ih x.1 x.2))

lemma kp_touch_summable {v : Λ → ℝ} (hv : ∀ x, 0 ≤ v x) (a : Pol → ℝ) (ha : ∀ γ ∈ Λ, 0 ≤ a γ)
    (hKP : ∀ γ ∈ Λ, ∑ x : Λ with G.incomp γ x.1, v x * Real.exp (a x.1) ≤ a γ) {γ₀ : Pol} (hγ₀ : γ₀ ∈ Λ) :
    Summable (kpSum v (kpTouch G Λ γ₀)) ∧ ∑' n, kpSum v (kpTouch G Λ γ₀) n ≤ a γ₀ := by
  have hnn := kpSum_nonneg hv fun n γ => kpTouch_nonneg G (Λ := Λ) γ₀ n γ
  have hb := fun N => kp_touch_bound G hv a ha hKP N γ₀ hγ₀
  exact ⟨summable_of_sum_range_le hnn hb, Real.tsum_le_of_sum_range_le hnn hb⟩

end Bounds

section Logarithm

variable {Pol : Type} [Fintype Pol] [DecidableEq Pol] (G : FinitePolymerGas Pol) {Λ : Finset Pol}

/-- The terms of the cluster expansion. -/
noncomputable def kpTerm (Λ : Finset Pol) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else ((Nat.factorial n : ℝ)⁻¹) *
    ∑ γ : Fin n → Λ, ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1

lemma kpTerm_eq {n : ℕ} (hn : n ≠ 0) :
    kpTerm G Λ n = kpSum (fun x : Λ => G.w x.1) (fun _ γ => ursellCoeff G fun i => (γ i).1) n := by
  rw [kpTerm, ite_eq_right hn, kpSum]

/-- Step 3: the recursion for the terms of the partition function. -/
lemma kp_core_rec (n : ℕ) :
    (n : ℝ) * kpSum (fun x : Λ => G.w x.1) (fun _ γ => kpCore G fun i => (γ i).1) n =
      ∑ p ∈ Finset.antidiagonal n, (p.1 : ℝ) * kpTerm G Λ p.1 *
        kpSum (fun x : Λ => G.w x.1) (fun _ γ => kpCore G fun i => (γ i).1) p.2 := by
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n, (p.1 : ℝ) * kpTerm G Λ p.1 *
      kpSum (fun x : Λ => G.w x.1) (fun _ γ => kpCore G fun i => (γ i).1) p.2 =
      (p.1 : ℝ) * kpSum (fun x : Λ => G.w x.1) (fun _ γ => ursellCoeff G fun i => (γ i).1) p.1 *
      kpSum (fun x : Λ => G.w x.1) (fun _ γ => kpCore G fun i => (γ i).1) p.2 := by
    intro p _
    by_cases hp : p.1 = 0
    · rw [hp]
      simp
    · rw [kpTerm_eq G hp]
  rw [Finset.sum_congr rfl hterm]
  refine mul_left_cancel₀ hfac ?_
  rw [← kp_convolution, mul_left_comm, factorial_mul_kpSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← mul_assoc]
  congr 1
  calc (n : ℝ) * kpCore G (fun i => (γ i).1) = ∑ _j : Fin n, kpCore G (fun i => (γ i).1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = _ := Finset.sum_congr rfl fun j _ => kpCore_recursion G (fun i => (γ i).1) j

/-- Every cluster touches its own polymers, so the terms are bounded by the sums over touching clusters. -/
lemma kpTerm_abs_le {v : Λ → ℝ} (hv : ∀ x : Λ, |G.w x.1| ≤ v x) (n : ℕ) :
    |kpTerm G Λ n| ≤ ∑ γ₀ ∈ Λ, kpSum v (kpTouch G Λ γ₀) n := by
  have hv0 : ∀ x, 0 ≤ v x := fun x => (abs_nonneg _).trans (hv x)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [kpTerm, ite_eq_left rfl, abs_zero]
    exact Finset.sum_nonneg fun γ₀ _ => kpSum_nonneg hv0 (fun n γ => kpTouch_nonneg G γ₀ n γ) 0
  · rw [kpTerm_eq G hn.ne']
    simp only [kpSum]
    rw [← Finset.mul_sum, Finset.sum_comm, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
    have hterm : ∀ γ₀ ∈ Λ, 0 ≤ kpTouch G Λ γ₀ n γ * ∏ i, v (γ i) := fun γ₀ _ =>
      mul_nonneg (kpTouch_nonneg G γ₀ n γ) (Finset.prod_nonneg fun i _ => hv0 _)
    refine le_trans ?_ (Finset.single_le_sum hterm (γ ⟨0, hn⟩).2)
    have htouch : kpTouch G Λ (γ ⟨0, hn⟩).1 n γ = |ursellCoeff G fun i => (γ i).1| := by
      unfold kpTouch
      exact ite_eq_left ⟨⟨0, hn⟩, G.incomp_refl _⟩
    rw [htouch, abs_mul, Finset.abs_prod]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hv _)
      (abs_nonneg _)

/-- Step 3: under the criterion the partition function is the exponential of the cluster sum. -/
theorem kp_exp_sum {v : Λ → ℝ} (hv : ∀ x : Λ, |G.w x.1| ≤ v x) (a : Pol → ℝ) (ha : ∀ γ ∈ Λ, 0 ≤ a γ)
    (hKP : ∀ γ ∈ Λ, ∑ x : Λ with G.incomp γ x.1, v x * Real.exp (a x.1) ≤ a γ) :
    Summable (kpTerm G Λ) ∧ polymerZ G Λ = Real.exp (∑' n, kpTerm G Λ n) := by
  have hv0 : ∀ x, 0 ≤ v x := fun x => (abs_nonneg _).trans (hv x)
  have habs : Summable fun n => |kpTerm G Λ n| :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _) (kpTerm_abs_le G hv)
      (summable_sum fun γ₀ hγ₀ => (kp_touch_summable G hv0 a ha hKP hγ₀).1)
  refine ⟨habs.of_abs, ?_⟩
  rw [← kpSum_core]
  refine kp_exp_identity _ _ (by simp [kpTerm]) habs ?_ (Λ.card + 1) (kpSum_core_eq_zero G Λ) (kp_core_rec G)
  simp [kpSum, kpCore_zero]

end Logarithm

/-- **Cluster expansion of Kotecky and Preiss for a finite polymer gas.** The statement is the field
`kotecky_preiss_finite_empty_bg` of `KoteckyPreissFacts`. -/
theorem kotecky_preiss_finite_empty_bg_proof :
    ∀ {Pol : Type} [Fintype Pol] [DecidableEq Pol]
      (G : FinitePolymerGas Pol) (Λ : Finset Pol) (a b : Pol → ℝ),
      (∀ γ ∈ Λ, 0 ≤ a γ) →
      (∀ γ ∈ Λ, 0 ≤ b γ) →
      (∀ γ ∈ Λ, ∑ γ' ∈ Λ.filter (fun γ' => G.incomp γ γ'),
        |G.w γ'| * Real.exp (a γ' + b γ') ≤ a γ) →
      let term : ℕ → ℝ := fun n =>
        if n = 0 then 0
        else ((Nat.factorial n : ℝ)⁻¹) *
          ∑ γ : Fin n → Λ, ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < polymerZ (scaledPolymerGas G t) Λ) ∧
      Summable term ∧
      HasSum term (Real.log (polymerZ G Λ)) ∧
      (∀ γ₀ ∈ Λ, ∀ t : ℝ, 0 ≤ t →
        let tailTerm : ℕ → ℝ := fun n =>
          if n = 0 then 0
          else ((Nat.factorial n : ℝ)⁻¹) *
            ∑ γ : Fin n → Λ,
              if (∃ i : Fin n, G.incomp γ₀ (γ i).1) ∧ t ≤ ∑ i : Fin n, b (γ i).1 then
                |ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1|
              else 0
        Summable tailTerm ∧ ∑' n : ℕ, tailTerm n ≤ a γ₀ * Real.exp (-t)) := by
  intro Pol _ _ G Λ a b ha hb hKP term
  -- the activities with the decay factor
  set v : Λ → ℝ := fun x => |G.w x.1| * Real.exp (b x.1) with hvdef
  have hv0 : ∀ x, 0 ≤ v x := fun x => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hwv : ∀ x : Λ, |G.w x.1| ≤ v x := fun x =>
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (hb x.1 x.2))
  have hKP' : ∀ γ ∈ Λ, ∑ x : Λ with G.incomp γ x.1, v x * Real.exp (a x.1) ≤ a γ := by
    intro γ hγ
    refine le_trans (le_of_eq ?_) (hKP γ hγ)
    rw [Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_coe_sort Λ fun γ' => if G.incomp γ γ' then |G.w γ'| * Real.exp (a γ' + b γ') else 0]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine if_congr Iff.rfl ?_ rfl
    rw [hvdef, Real.exp_add]
    ring
  obtain ⟨hsum, hZ⟩ := kp_exp_sum G hwv a ha hKP'
  refine ⟨?_, hsum, ?_, ?_⟩
  · intro t ht
    have hwt : ∀ x : Λ, |(scaledPolymerGas G t).w x.1| ≤ v x := by
      intro x
      refine le_trans ?_ (hwv x)
      change |t * G.w x.1| ≤ |G.w x.1|
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    rw [(kp_exp_sum (scaledPolymerGas G t) hwt a ha hKP').2]
    exact Real.exp_pos _
  · rw [hZ, Real.log_exp]
    exact hsum.hasSum
  · intro γ₀ hγ₀ t _ tailTerm
    obtain ⟨hKs, hKle⟩ := kp_touch_summable G hv0 a ha hKP' hγ₀
    have hnn : ∀ n, 0 ≤ tailTerm n := by
      intro n
      simp only [tailTerm]
      split_ifs
      · exact le_rfl
      · refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun γ _ => ?_)
        split_ifs
        · exact abs_nonneg _
        · exact le_rfl
    have hle : ∀ n, tailTerm n ≤ kpSum v (kpTouch G Λ γ₀) n * Real.exp (-t) := by
      intro n
      simp only [tailTerm]
      by_cases hn : n = 0
      · rw [ite_eq_left hn]
        exact mul_nonneg (kpSum_nonneg hv0 (fun n γ => kpTouch_nonneg G γ₀ n γ) n) (Real.exp_pos _).le
      · rw [ite_eq_right hn, kpSum, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun γ _ => ?_
        by_cases h : (∃ i : Fin n, G.incomp γ₀ (γ i).1) ∧ t ≤ ∑ i : Fin n, b (γ i).1
        · have htouch : kpTouch G Λ γ₀ n γ = |ursellCoeff G fun i => (γ i).1| := by
            unfold kpTouch
            exact ite_eq_left h.1
          have hprod : ∏ i, v (γ i) = (∏ i, |G.w (γ i).1|) * Real.exp (∑ i, b (γ i).1) := by
            rw [hvdef, Finset.prod_mul_distrib, Real.exp_sum]
          rw [ite_eq_left h, htouch, hprod, abs_mul, Finset.abs_prod, mul_assoc, mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine le_mul_of_one_le_right (Finset.prod_nonneg fun i _ => abs_nonneg _) (Real.one_le_exp ?_)
          linarith [h.2]
        · rw [ite_eq_right h]
          exact mul_nonneg (mul_nonneg (kpTouch_nonneg G γ₀ n γ) (Finset.prod_nonneg fun i _ => hv0 _))
            (Real.exp_pos _).le
    have hKt := hKs.mul_right (Real.exp (-t))
    have hsumTail : Summable tailTerm := Summable.of_nonneg_of_le hnn hle hKt
    refine ⟨hsumTail, (hsumTail.tsum_le_tsum hle hKt).trans ?_⟩
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right hKle (Real.exp_pos _).le

end PCMMassGap
