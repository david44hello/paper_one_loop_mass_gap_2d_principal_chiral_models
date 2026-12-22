-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumMarked30B
public import PCMMassGap.Proofs.SectionThreeVacuumLog30B
public import PCMMassGap.Proofs.SectionThreeGasRegroup30B
import Mathlib

/-!
# Section 3, the vacuum part: connected sums of letters and the logarithm of a mean

Finitely many bounded functions `w i` with supports, independent for disjoint supports.

* `vacl_gas`: the mean of `exp(-∑ u_i w_i)` is the gas of the connected families of letters.
* `vacl_log`: for small functions its logarithm is the sum of the connected sums with at most four letters, up to a rest
  of order five that is Lipschitz in the couplings.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory Classical Filter

set_option linter.unusedSectionVars false

section Gas

variable {ι S Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {w : ι → Ω → ℝ} {supp : ι → Finset S}

/-! ### 1. The gas -/

lemma vacl_letter_meas (hm : ∀ i, Measurable (w i)) (u : ι → ℝ) (A : Finset ι) :
    Measurable fun ω => ∏ i ∈ A, (Real.exp (-(u i * w i ω)) - 1) :=
  Finset.measurable_prod _ fun i _ => ((hm i).const_mul (u i)).neg.exp.sub_const 1

lemma vacl_letter_int (hm : ∀ i, Measurable (w i)) (hb : ∀ i, ∃ B : ℝ, ∀ ω, |w i ω| ≤ B) (u : ι → ℝ) (A : Finset ι) :
    Integrable (fun ω => ∏ i ∈ A, (Real.exp (-(u i * w i ω)) - 1)) μ := by
  choose B hB using hb
  refine Integrable.of_bound (vacl_letter_meas hm u A).aestronglyMeasurable
    (∏ i ∈ A, (Real.exp (|u i| * B i) + 1)) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine prod_le_prod_nonneg _ (fun _ _ => abs_nonneg _) fun i _ => ?_
  refine (abs_sub _ _).trans ?_
  rw [abs_one, abs_of_pos (Real.exp_pos _)]
  refine add_le_add (Real.exp_le_exp.mpr ?_) le_rfl
  calc -(u i * w i ω) ≤ |u i * w i ω| := neg_le_abs _
    _ = |u i| * |w i ω| := abs_mul _ _
    _ ≤ |u i| * B i := mul_le_mul_of_nonneg_left (hB i ω) (abs_nonneg _)

/-- The mean of the exponential is the sum over all families of letters. -/
lemma vacl_sum_famMean (hm : ∀ i, Measurable (w i)) (hb : ∀ i, ∃ B : ℝ, ∀ ω, |w i ω| ≤ B) (u : ι → ℝ) :
    ∑ A : Finset ι, famMean μ w u A = ∫ ω, Real.exp (-∑ i, u i * w i ω) ∂μ := by
  unfold famMean
  rw [← integral_finsetSum _ fun A _ => vacl_letter_int hm hb u A]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  have h1 := Finset.prod_one_add (s := (Finset.univ : Finset ι)) (f := fun i => Real.exp (-(u i * w i ω)) - 1)
  rw [Finset.powerset_univ] at h1
  rw [← h1, ← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => by ring

lemma vacl_famMean_empty (u : ι → ℝ) : famMean μ w u ∅ = 1 := by simp [famMean]

/-- **The gas of the connected families.** -/
theorem vacl_gas (hm : ∀ i, Measurable (w i)) (hb : ∀ i, ∃ B : ℝ, ∀ ω, |w i ω| ≤ B) (hne : ∀ i, (supp i).Nonempty)
    (u : ι → ℝ) (hmul : ∀ A₁ A₂ : Finset ι, Disjoint (A₁.biUnion supp) (A₂.biUnion supp) →
      famMean μ w u (A₁ ∪ A₂) = famMean μ w u A₁ * famMean μ w u A₂) :
    ∫ ω, Real.exp (-∑ i, u i * w i ω) ∂μ = gasZ fun X : Finset S => ∑' s : ℕ, famAct supp μ w u s X := by
  rw [← vacl_sum_famMean hm hb u]
  have h1 := gas_regroup (Bond := Empty) supp (fun _ => ∅) (fun e => e.elim) (fun e => e.elim)
    (famMean μ w u) (vacl_famMean_empty u) hmul (fun _ _ i _ => hne i) (fun _ e => e.elim) ∅
  have h2 : ∀ A : Finset ι, (A.biUnion fun _ => (∅ : Finset Empty)) = ∅ := fun A => by ext e; exact e.elim
  simp only [h2, ite_true, Finset.notMem_empty, not_false_eq_true, implies_true, and_true] at h1
  rw [h1, vac_gasSum_empty]
  congr 1
  funext X
  have h3 : ∀ s ∉ Finset.range (Fintype.card ι + 1), famAct supp μ w u s X = 0 := fun s hs => by
    refine Finset.sum_eq_zero fun A hA => ?_
    have h4 := (Finset.mem_filter.mp hA).2.1
    have h5 := Finset.card_le_univ A
    rw [Finset.mem_range] at hs
    omega
  rw [tsum_eq_sum h3]
  unfold famAct
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card ι + 1))
    fun A _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ A))]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-! ### 2. Convergence -/

lemma vacl_famMaj_ok (hne : ∀ i, (supp i).Nonempty) (β : ℝ) :
    PolyOk ((∑ i, (supp i).card : ℕ) + 1 : ℝ) (famMaj supp β) := by
  intro X s h
  have h1 : (famsOf supp s X).card ≠ 0 := by exact_mod_cast left_ne_zero_of_mul h
  obtain ⟨A, hA⟩ := Finset.card_ne_zero.mp h1
  obtain ⟨h2, ⟨i, hi⟩, -, h4⟩ := mem_famsOf.mp hA
  have hs : 1 ≤ s := h2 ▸ Finset.card_pos.mpr ⟨i, hi⟩
  refine ⟨?_, hs, ?_⟩
  · obtain ⟨x, hx⟩ := hne i
    exact ⟨x, h4 ▸ Finset.mem_biUnion.mpr ⟨i, hi, hx⟩⟩
  · have h5 : X.card ≤ ∑ i, (supp i).card := by
      rw [← h4]
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ A))
    have h6 : (X.card : ℝ) ≤ (∑ i, (supp i).card : ℕ) := by exact_mod_cast h5
    have h7 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have h8 : (0 : ℝ) ≤ (∑ i, (supp i).card : ℕ) := Nat.cast_nonneg _
    nlinarith

lemma vacl_famMaj_nonneg {β : ℝ} (hβ : 0 ≤ β) (X : Finset S) (s : ℕ) : 0 ≤ famMaj supp β X s :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ _)

lemma vacl_famMaj_mono {β β' : ℝ} (hβ : 0 ≤ β) (h : β ≤ β') (X : Finset S) (s : ℕ) :
    famMaj supp β X s ≤ famMaj supp β' X s :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ h s) (Nat.cast_nonneg _)

/-- Some positive weight of the letters gives convergence. -/
lemma vacl_exists_weight (supp : ι → Finset S) : ∃ β : ℝ, 0 < β ∧ ∃ ν : ℝ, 0 ≤ ν ∧
    ((∑ i, (supp i).card : ℕ) + 1 : ℝ) * ν ≤ 1 ∧ PolyHit (1 + 1) ν (famMaj supp β) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ∑ i, (supp i).card + 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.exp (2 + 1) := ⟨_, rfl⟩
  have hx0 : 0 < x := hx ▸ Real.exp_pos _
  have hKc : ((∑ i, (supp i).card : ℕ) + 1 : ℝ) = K := by rw [hK]; push_cast; ring
  have hK0 : (0 : ℝ) < K := by rw [hK]; positivity
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = ((K : ℝ) * (N + 1) * x)⁻¹ := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have key : (K : ℝ) * (N * (β * x)) ≤ 1 := by
    have h1 : (K : ℝ) * (N * (β * x)) = N / (N + 1) := by rw [hβ]; field_simp
    rw [h1, div_le_one (by positivity)]; linarith
  refine ⟨β, hβ0, N * (β * x), by positivity, by rw [hKc]; exact key, ?_⟩
  have h2 := fam_hit supp (K := K) (N := N) (β := β) (A := 2) (fun i => ?_) (fun y => ?_) hβ0.le (by rw [← hx]; exact key)
  · rw [← hx] at h2
    rw [show (1 : ℝ) + 1 = 2 by norm_num]; exact h2
  · have h1 := Finset.single_le_sum (f := fun i => (supp i).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [hK]; exact h1.trans (Nat.le_succ _)
  · rw [hN]; exact Finset.card_le_univ _

/-- Weights of the connected sums, with one factor for the number of letters. -/
lemma vacl_weight_summable (G_kp : KoteckyPreissFacts) {N : Finset S → ℕ → ℝ} {K ν : ℝ} (hK : 0 < K)
    (hN : ∀ X s, 0 ≤ N X s) (hok : PolyOk K N) (hν : 0 ≤ ν) (hKν : K * ν ≤ 1) (hhit : PolyHit (1 + 1) ν N) :
    Summable fun p : Finset S × ℕ => (p.2 : ℝ) * clusG 1 absCoef N p.1 p.2 := by
  have h1 : PolyHit 1 ν (clusG 1 absCoef N) := clus_hit G_kp hK hν hKν hN hok hhit
  have hc : ∀ Y s, 0 ≤ clusG 1 absCoef N Y s := fun Y s => clusG_nonneg hN Y s
  have h3 : ∀ s, clusG 1 absCoef N ∅ s = 0 := fun s => clusG_empty (fun s => by
    by_contra h; exact Finset.not_nonempty_empty (hok ∅ s h).1) _ le_rfl s
  generalize clusG 1 absCoef N = G at h1 hc h3 ⊢
  have h2 : PolyHit 0 ν fun Y s => (s : ℝ) * G Y s := by
    intro x Λ
    refine (Finset.sum_le_sum fun p _ => ?_).trans (h1 x Λ)
    rw [zero_mul, Real.exp_zero, one_mul, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hc _ _)
    linarith [Real.add_one_le_exp (p.2 : ℝ)]
  have h4 := h2.summable le_rfl (fun X s => mul_nonneg (Nat.cast_nonneg _) (hc _ _)) fun s => by
    rw [h3 s, mul_zero]
  exact h4

/-- Connected sums of the weights scale with the number of letters. -/
lemma vacl_clusG_scale (c β : ℝ) (Y : Finset S) (s : ℕ) :
    clusG 1 absCoef (famMaj supp (c * β)) Y s = c ^ s * clusG 1 absCoef (famMaj supp β) Y s := by
  unfold clusG
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have h1 : ∏ i, famMaj supp (c * β) (γ i).1 (γ i).2 = c ^ s * ∏ i, famMaj supp β (γ i).1 (γ i).2 := by
    have h2 : ∀ i, famMaj supp (c * β) (γ i).1 (γ i).2 = c ^ (γ i).2 * famMaj supp β (γ i).1 (γ i).2 := fun i => by
      unfold famMaj; rw [mul_pow]; ring
    rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      (mem_clusIdx.mp hγ).2]
  rw [h1]; ring

end Gas

end PCMMassGap
