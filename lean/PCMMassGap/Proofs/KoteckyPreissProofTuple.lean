-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.KoteckyPreissProofGraph
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Data.Fintype.Sort
import Mathlib

/-!
# Kotecky-Preiss expansion, part 3: sums over tuples of polymers

* `kpCore G γ`: `1` if the polymers of the tuple `γ` are pairwise compatible, `0` otherwise.
* `kpCore_recursion` and `ursell_root_recursion`: the recursions of part 1 for tuples of polymers.
* `kpSum v A n`: the `n`-th term `(1 / n!) ∑ γ, A n γ * ∏ v (γ i)` of a generating function.
* `kp_convolution`: splitting the labels in two groups multiplies the generating functions.
* `kpSum_core`: the terms for `kpCore` add up to the partition function `polymerZ`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

section Tuples

variable {Pol : Type} [Fintype Pol] [DecidableEq Pol] (G : FinitePolymerGas Pol)

/-- Incompatibility of the polymers with labels `i` and `j`. -/
def kpRel {ι : Type*} (γ : ι → Pol) (i j : ι) : Prop := G.incomp (γ i) (γ j)

instance {ι : Type*} (γ : ι → Pol) : DecidableRel (kpRel G γ) := fun i j => G.incomp_dec (γ i) (γ j)

lemma kpRel_symm {ι : Type*} (γ : ι → Pol) (i j : ι) (h : kpRel G γ i j) : kpRel G γ j i :=
  G.incomp_symm _ _ h

/-- The hard-core factor of a tuple. -/
noncomputable def kpCore {n : ℕ} (γ : Fin n → Pol) : ℝ := kpR (kpRel G γ) Finset.univ

lemma ursellCoeff_eq_kpU {n : ℕ} (γ : Fin n → Pol) : ursellCoeff G γ = kpU (kpRel G γ) Finset.univ := by
  classical
  unfold ursellCoeff kpU
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext E
  simp only [Finset.mem_filter, Finset.mem_powerset, kpConn, Finset.mem_univ, true_implies]
  rfl

lemma ursellCoeff_zero (γ : Fin 0 → Pol) : ursellCoeff G γ = 1 := by
  rw [ursellCoeff_eq_kpU, Finset.univ_eq_empty, kpU_empty]

lemma kpCore_zero (γ : Fin 0 → Pol) : kpCore G γ = 1 := by
  rw [kpCore, Finset.univ_eq_empty, kpR_empty]

/-- The connected sum over a part of the labels is the coefficient of the corresponding tuple. -/
lemma kpU_map_univ {n m : ℕ} (γ : Fin n → Pol) (e : Fin m ↪ Fin n) :
    kpU (kpRel G γ) (Finset.univ.map e) = ursellCoeff G (γ ∘ e) := by
  rw [kpU_map _ (kpRel_symm G γ), ursellCoeff_eq_kpU]
  rfl

lemma kpR_map_univ {n m : ℕ} (γ : Fin n → Pol) (e : Fin m ↪ Fin n) :
    kpR (kpRel G γ) (Finset.univ.map e) = kpCore G (γ ∘ e) := by
  rw [kpR_map]
  rfl

lemma univ_map_orderEmbOfFin {n m : ℕ} (J : Finset (Fin n)) (h : J.card = m) :
    Finset.univ.map (J.orderEmbOfFin h).toEmbedding = J := Finset.map_orderEmbOfFin_univ J h

lemma kpU_part {n m : ℕ} (γ : Fin n → Pol) (J : Finset (Fin n)) (h : J.card = m) :
    kpU (kpRel G γ) J = ursellCoeff G (γ ∘ J.orderEmbOfFin h) := by
  conv_lhs => rw [← univ_map_orderEmbOfFin J h]
  exact kpU_map_univ G γ _

lemma kpR_part {n m : ℕ} (γ : Fin n → Pol) (J : Finset (Fin n)) (h : J.card = m) :
    kpR (kpRel G γ) J = kpCore G (γ ∘ J.orderEmbOfFin h) := by
  conv_lhs => rw [← univ_map_orderEmbOfFin J h]
  exact kpR_map_univ G γ _

/-- The coefficient does not depend on the order of the polymers. -/
lemma ursellCoeff_perm {n : ℕ} (γ : Fin n → Pol) (σ : Fin n ≃ Fin n) :
    ursellCoeff G (γ ∘ σ) = ursellCoeff G γ := by
  have h := kpU_map_univ G γ σ.toEmbedding
  rw [Finset.map_univ_equiv, ← ursellCoeff_eq_kpU] at h
  exact h.symm

lemma ursellCoeff_insertNth {n : ℕ} (i : Fin (n + 1)) (γ₀ : Pol) (γ : Fin n → Pol) :
    ursellCoeff G (i.insertNth γ₀ γ : Fin (n + 1) → Pol) = ursellCoeff G (Fin.cons γ₀ γ : Fin (n + 1) → Pol) := by
  rw [← ursellCoeff_perm G _ i.cycleRange.symm]
  congr 1
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Fin.cycleRange_symm_zero]
  · simp [Fin.cycleRange_symm_succ]

/-- Splitting off the cluster of the label `j` in a tuple of polymers. -/
theorem kpCore_recursion {n : ℕ} (γ : Fin n → Pol) (j : Fin n) :
    kpCore G γ = ∑ J : Finset (Fin n) with j ∈ J,
      ursellCoeff G (γ ∘ J.orderEmbOfFin rfl) * kpCore G (γ ∘ Jᶜ.orderEmbOfFin rfl) := by
  classical
  rw [kpCore, kpR_eq_sum _ (kpRel_symm G γ) (Finset.mem_univ j), Finset.powerset_univ]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Finset.compl_eq_univ_sdiff, ← kpU_part, ← kpR_part]

/-- The labels of a tuple with an additional root, label `0`. -/
def kpRooted {n : ℕ} (I : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert 0 (I.map (Fin.succEmb n))

lemma succ_mem_kpRooted {n : ℕ} {I : Finset (Fin n)} {l : Fin n} : l.succ ∈ kpRooted I ↔ l ∈ I := by
  simp [kpRooted, Fin.succ_ne_zero]

lemma zero_mem_kpRooted {n : ℕ} (I : Finset (Fin n)) : (0 : Fin (n + 1)) ∈ kpRooted I := by
  simp [kpRooted]

lemma kpRooted_sdiff {n : ℕ} (I L : Finset (Fin n)) :
    kpRooted I \ kpRooted L = (I \ L).map (Fin.succEmb n) := by
  ext x
  refine Fin.cases ?_ (fun l => ?_) x
  · simp [zero_mem_kpRooted, Fin.succ_ne_zero]
  · rw [Finset.mem_sdiff, succ_mem_kpRooted, succ_mem_kpRooted]
    simp [Finset.mem_sdiff]

lemma kpRooted_injective {n : ℕ} : Function.Injective (kpRooted : Finset (Fin n) → Finset (Fin (n + 1))) := by
  intro I L h
  ext l
  rw [← succ_mem_kpRooted, h, succ_mem_kpRooted]

lemma kpRooted_subset {n : ℕ} {I L : Finset (Fin n)} : kpRooted L ⊆ kpRooted I ↔ L ⊆ I := by
  constructor
  · intro h l hl
    exact succ_mem_kpRooted.1 (h (succ_mem_kpRooted.2 hl))
  · intro h x
    refine Fin.cases ?_ (fun l => ?_) x
    · exact fun _ => zero_mem_kpRooted I
    · exact fun hl => succ_mem_kpRooted.2 (h (succ_mem_kpRooted.1 hl))

/-- The connected sum over the root and a part of the labels. -/
lemma kpU_rooted {n m : ℕ} (γ₀ : Pol) (γ : Fin n → Pol) (J : Finset (Fin n)) (h : J.card = m) :
    kpU (kpRel G (Fin.cons γ₀ γ : Fin (n + 1) → Pol)) (kpRooted J) =
      ursellCoeff G (Fin.cons γ₀ (γ ∘ J.orderEmbOfFin h) : Fin (m + 1) → Pol) := by
  set f : Fin (m + 1) → Fin (n + 1) := Fin.cons 0 (fun i => (J.orderEmbOfFin h i).succ) with hf
  have hinj : Function.Injective f := by
    rw [hf, Fin.cons_injective_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      exact Fin.succ_ne_zero _ hi
    · intro i i' hii
      exact (J.orderEmbOfFin h).injective (Fin.succ_injective _ hii)
  have himg : kpRooted J = Finset.univ.map ⟨f, hinj⟩ := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    refine Fin.cases ?_ (fun l => ?_) x
    · exact ⟨fun _ => ⟨0, by simp [hf]⟩, fun _ => zero_mem_kpRooted J⟩
    · rw [succ_mem_kpRooted]
      constructor
      · intro hl
        have hrange : l ∈ Set.range (J.orderEmbOfFin h) := by
          rw [Finset.range_orderEmbOfFin]
          exact hl
        obtain ⟨i, hi⟩ := hrange
        exact ⟨i.succ, by simp [hf, hi]⟩
      · rintro ⟨i, hi⟩
        revert hi
        refine Fin.cases ?_ (fun i => ?_) i
        · intro hi
          simp only [hf, Fin.cons_zero] at hi
          exact absurd hi.symm (Fin.succ_ne_zero l)
        · intro hi
          simp only [hf, Fin.cons_succ] at hi
          rw [← Fin.succ_injective _ hi]
          exact Finset.orderEmbOfFin_mem J h i
  rw [himg, kpU_map_univ]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [hf]
  · simp [hf]

open Classical in
/-- Compatibility of the root with the other labels. -/
lemma kpR_rooted {n : ℕ} (γ₀ : Pol) (γ : Fin n → Pol) (I : Finset (Fin n)) :
    kpR (kpRel G (Fin.cons γ₀ γ : Fin (n + 1) → Pol)) (kpRooted I) =
      if ∀ l ∈ I, ¬ G.incomp γ₀ (γ l) then kpR (kpRel G γ) I else 0 := by
  have hroot : ∀ l : Fin n, kpRel G (Fin.cons γ₀ γ : Fin (n + 1) → Pol) 0 l.succ ↔ G.incomp γ₀ (γ l) := by
    intro l
    simp [kpRel]
  have hsucc : ∀ l m : Fin n,
      kpRel G (Fin.cons γ₀ γ : Fin (n + 1) → Pol) l.succ m.succ ↔ kpRel G γ l m := by
    intro l m
    simp [kpRel]
  by_cases h : ∀ l ∈ I, ¬ G.incomp γ₀ (γ l)
  · rw [ite_eq_left h]
    refine kpR_congr ?_
    constructor
    · intro hall u hu v hv huv huv'
      exact hall _ (succ_mem_kpRooted.2 hu) _ (succ_mem_kpRooted.2 hv)
        (fun h' => huv (Fin.succ_injective _ h')) ((hsucc u v).2 huv')
    · intro hall u
      refine Fin.cases ?_ (fun u => ?_) u
      · intro _ v
        refine Fin.cases ?_ (fun v => ?_) v
        · intro _ hne
          exact absurd rfl hne
        · intro hv _ hrel
          exact h v (succ_mem_kpRooted.1 hv) ((hroot v).1 hrel)
      · intro hu v
        refine Fin.cases ?_ (fun v => ?_) v
        · intro _ _ hrel
          exact h u (succ_mem_kpRooted.1 hu) ((hroot u).1 (kpRel_symm G _ _ _ hrel))
        · intro hv hne hrel
          exact hall u (succ_mem_kpRooted.1 hu) v (succ_mem_kpRooted.1 hv) (fun h' => hne (by rw [h']))
            ((hsucc u v).1 hrel)
  · rw [ite_eq_right h]
    refine kpR_eq_zero ?_
    intro hall
    refine h fun l hl hrel => ?_
    exact hall 0 (zero_mem_kpRooted I) l.succ (succ_mem_kpRooted.2 hl) (Fin.succ_ne_zero l).symm
      ((hroot l).2 hrel)

open Classical in
/-- **Clusters with a root polymer.** Taking the root away leaves clusters that all touch it. -/
theorem ursell_root_recursion {n : ℕ} (γ₀ : Pol) (γ : Fin n → Pol) (j : Fin n) :
    ursellCoeff G (Fin.cons γ₀ γ : Fin (n + 1) → Pol) = - ∑ J : Finset (Fin n) with j ∈ J,
      (if ∃ i, G.incomp γ₀ ((γ ∘ J.orderEmbOfFin rfl) i) then ursellCoeff G (γ ∘ J.orderEmbOfFin rfl) else 0) *
        ursellCoeff G (Fin.cons γ₀ (γ ∘ Jᶜ.orderEmbOfFin rfl) : Fin (Jᶜ.card + 1) → Pol) := by
  have h := kp_root_recursion (fun l => G.incomp γ₀ (γ l)) (kpU (kpRel G γ)) (kpR (kpRel G γ))
    (fun I => kpU (kpRel G (Fin.cons γ₀ γ : Fin (n + 1) → Pol)) (kpRooted I))
    (fun I i hi => kpR_eq_sum _ (kpRel_symm G γ) hi) ?_ (kpR_empty _) Finset.univ j (Finset.mem_univ j)
  · have huniv : kpRooted (Finset.univ : Finset (Fin n)) = Finset.univ := by
      ext x
      refine Fin.cases ?_ (fun l => ?_) x
      · simp [zero_mem_kpRooted]
      · simp [succ_mem_kpRooted]
    simp only [huniv, ← ursellCoeff_eq_kpU, Finset.powerset_univ] at h
    rw [h]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun J _ => ?_)
    rw [← Finset.compl_eq_univ_sdiff, kpU_rooted G γ₀ γ Jᶜ rfl, kpU_part G γ J rfl]
    refine congrArg (· * _) (kp_ite_congr ?_)
    constructor
    · rintro ⟨l, hl, hinc⟩
      have hrange : l ∈ Set.range (J.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hl
      obtain ⟨i, hi⟩ := hrange
      exact ⟨i, by rw [Function.comp_apply, hi]; exact hinc⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, Finset.orderEmbOfFin_mem J rfl i, hi⟩
  · intro I
    have hroot := kpR_rooted G γ₀ γ I
    rw [kpR_eq_sum _ (kpRel_symm G _) (zero_mem_kpRooted I)] at hroot
    refine (Eq.trans (kp_ite_congr Iff.rfl) hroot.symm).trans ?_
    symm
    refine Finset.sum_nbij kpRooted ?_ ?_ ?_ ?_
    · intro L hL
      rw [Finset.mem_powerset] at hL
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨kpRooted_subset.2 hL, zero_mem_kpRooted L⟩
    · exact fun _ _ _ _ h => kpRooted_injective h
    · intro K hK
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hK
      have hKeq : kpRooted (Finset.univ.filter fun l : Fin n => l.succ ∈ K) = K := by
        ext x
        refine Fin.cases ?_ (fun l => ?_) x
        · simp [zero_mem_kpRooted, hK.2]
        · simp [succ_mem_kpRooted]
      refine ⟨Finset.univ.filter fun l : Fin n => l.succ ∈ K, ?_, hKeq⟩
      rw [Finset.mem_coe, Finset.mem_powerset, ← kpRooted_subset, hKeq]
      exact hK.1
    · intro L _
      rw [kpRooted_sdiff, kpR_map]
      congr 2

end Tuples

section Sums

variable {P : Type*} [Fintype P]

/-- The `n`-th term of the generating function of `A` with weights `v`. -/
noncomputable def kpSum (v : P → ℝ) (A : ∀ n, (Fin n → P) → ℝ) (n : ℕ) : ℝ :=
  ((Nat.factorial n : ℝ)⁻¹) * ∑ γ : Fin n → P, A n γ * ∏ i, v (γ i)

lemma factorial_mul_kpSum (v : P → ℝ) (A : ∀ n, (Fin n → P) → ℝ) (n : ℕ) :
    (Nat.factorial n : ℝ) * kpSum v A n = ∑ γ : Fin n → P, A n γ * ∏ i, v (γ i) := by
  rw [kpSum, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))]

/-- A sum over tuples factors when the labels are split in two groups. -/
lemma kp_sum_split (v : P → ℝ) {n k l : ℕ} (A : (Fin k → P) → ℝ) (B : (Fin l → P) → ℝ) (J : Finset (Fin n))
    (hk : J.card = k) (hl : Jᶜ.card = l) :
    ∑ γ : Fin n → P, A (γ ∘ J.orderEmbOfFin hk) * B (γ ∘ Jᶜ.orderEmbOfFin hl) * ∏ i, v (γ i) =
      (∑ γ : Fin k → P, A γ * ∏ i, v (γ i)) * ∑ γ : Fin l → P, B γ * ∏ i, v (γ i) := by
  classical
  set e : Fin k ⊕ Fin l ≃ Fin n := finSumEquivOfFinset hk hl with he
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  refine Fintype.sum_equiv ((e.arrowCongr (Equiv.refl P)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)) _ _ ?_
  intro γ
  have h1 : (((e.arrowCongr (Equiv.refl P)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)) γ).1 =
      γ ∘ J.orderEmbOfFin hk := by
    funext i
    simp [Equiv.sumArrowEquivProdArrow, Equiv.arrowCongr, he]
  have h2 : (((e.arrowCongr (Equiv.refl P)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)) γ).2 =
      γ ∘ Jᶜ.orderEmbOfFin hl := by
    funext i
    simp [Equiv.sumArrowEquivProdArrow, Equiv.arrowCongr, he]
  rw [h1, h2]
  have hprod : ∏ i, v (γ i) = (∏ i, v ((γ ∘ J.orderEmbOfFin hk) i)) * ∏ i, v ((γ ∘ Jᶜ.orderEmbOfFin hl) i) := by
    rw [← e.prod_comp, Fintype.prod_sum_type]
    simp [he]
  rw [hprod]
  ring

/-- **Convolution.** Summing over a label and a group that contains it gives the product of the generating function
of `B` with the one of `A`, where the terms of `A` are counted with their size. -/
theorem kp_convolution (v : P → ℝ) (A B : ∀ n, (Fin n → P) → ℝ) (n : ℕ) :
    ∑ γ : Fin n → P, (∑ j : Fin n, ∑ J : Finset (Fin n) with j ∈ J,
      A J.card (γ ∘ J.orderEmbOfFin rfl) * B Jᶜ.card (γ ∘ Jᶜ.orderEmbOfFin rfl)) * ∏ i, v (γ i) =
    (Nat.factorial n : ℝ) * ∑ p ∈ Finset.antidiagonal n, (p.1 : ℝ) * kpSum v A p.1 * kpSum v B p.2 := by
  classical
  have hcount : ∀ γ : Fin n → P, (∑ j : Fin n, ∑ J : Finset (Fin n) with j ∈ J,
      A J.card (γ ∘ J.orderEmbOfFin rfl) * B Jᶜ.card (γ ∘ Jᶜ.orderEmbOfFin rfl)) =
      ∑ J : Finset (Fin n), (J.card : ℝ) *
        (A J.card (γ ∘ J.orderEmbOfFin rfl) * B Jᶜ.card (γ ∘ Jᶜ.orderEmbOfFin rfl)) := by
    intro γ
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun J => J)]
    · refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    · intro j J
      simp
  set g : ℕ → ℝ := fun k => (k : ℝ) * (((Nat.factorial k : ℝ) * kpSum v A k) *
    ((Nat.factorial (n - k) : ℝ) * kpSum v B (n - k))) with hg
  have hterm : ∀ J : Finset (Fin n), ∑ γ : Fin n → P, ((J.card : ℝ) *
      (A J.card (γ ∘ J.orderEmbOfFin rfl) * B Jᶜ.card (γ ∘ Jᶜ.orderEmbOfFin rfl))) * ∏ i, v (γ i) =
      g J.card := by
    intro J
    have h1 := kp_sum_split v (A J.card) (B Jᶜ.card) J rfl rfl
    have h2 : Jᶜ.card = n - J.card := by rw [Finset.card_compl, Fintype.card_fin]
    simp only [hg]
    rw [← h2, factorial_mul_kpSum, factorial_mul_kpSum, ← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => by ring
  simp_rw [hcount, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun J _ => hterm J]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card, Finset.card_univ, Fintype.card_fin]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (a : ℝ) * kpSum v A a * kpSum v B b),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hfac : (Nat.factorial n : ℝ) = (n.choose k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
  rw [nsmul_eq_mul, hfac]
  simp only [hg]
  ring

end Sums

section Partition

variable {Pol : Type} [Fintype Pol] [DecidableEq Pol] (G : FinitePolymerGas Pol)

lemma kpCore_of_compatible {n : ℕ} {γ : Fin n → Pol} (h : ∀ i j, i ≠ j → ¬ G.incomp (γ i) (γ j)) :
    kpCore G γ = 1 := by
  exact kpR_eq_one fun u _ v _ huv => h u v huv

lemma kpCore_of_not {n : ℕ} {γ : Fin n → Pol} (h : ¬ ∀ i j, i ≠ j → ¬ G.incomp (γ i) (γ j)) :
    kpCore G γ = 0 := by
  exact kpR_eq_zero fun h' => h fun i j hij => h' i (Finset.mem_univ i) j (Finset.mem_univ j) hij

omit [Fintype Pol] in
/-- The number of ways to list a finite set. -/
lemma kp_card_listings {n : ℕ} (Λ S : Finset Pol) (hSΛ : S ⊆ Λ) (hS : S.card = n) :
    (Finset.univ.filter fun γ : Fin n → Λ => Finset.univ.image (fun i => (γ i).1) = S).card =
      Nat.factorial n := by
  classical
  have hcard : Fintype.card (Fin n ≃ S) = Nat.factorial n := by
    have e : Fin n ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])).symm
    rw [Fintype.card_equiv e, Fintype.card_fin]
  rw [← hcard, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun (σ : Fin n ≃ S) _ => fun i => (⟨(σ i).1, hSΛ (σ i).2⟩ : Λ)) ?_ ?_ ?_
  · intro σ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (σ i).2
    · intro hx
      exact ⟨σ.symm ⟨x, hx⟩, by simp⟩
  · intro σ _ τ _ h
    ext i
    have := congrFun h i
    exact congrArg (fun y : Λ => y.1) this
  · intro γ hγ
    rw [Finset.mem_filter] at hγ
    have hmem : ∀ i, (γ i).1 ∈ S := by
      intro i
      rw [← hγ.2]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hsurj : Function.Surjective (fun i => (⟨(γ i).1, hmem i⟩ : S)) := by
      rintro ⟨x, hx⟩
      rw [← hγ.2, Finset.mem_image] at hx
      obtain ⟨i, _, hi⟩ := hx
      exact ⟨i, Subtype.ext hi⟩
    have hbij : Function.Bijective (fun i => (⟨(γ i).1, hmem i⟩ : S)) := by
      rw [Fintype.bijective_iff_surjective_and_card]
      exact ⟨hsurj, by rw [Fintype.card_fin, Fintype.card_coe, hS]⟩
    exact ⟨Equiv.ofBijective _ hbij, Finset.mem_univ _, rfl⟩

/-- The `n`-th term for the hard-core factor is the sum over the compatible sets of `n` polymers. -/
lemma kpSum_core_eq (Λ : Finset Pol) (n : ℕ) :
    kpSum (fun γ : Λ => G.w γ.1) (fun _ γ => kpCore G fun i => (γ i).1) n =
      ∑ S ∈ (Λ.powerset.filter (IsCompatibleSet G)).filter (fun S => S.card = n), ∏ γ ∈ S, G.w γ := by
  classical
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  refine mul_left_cancel₀ hfac ?_
  rw [factorial_mul_kpSum]
  have hinj : ∀ γ : Fin n → Λ, (∀ i j, i ≠ j → ¬ G.incomp (γ i).1 (γ j).1) →
      Function.Injective fun i => (γ i).1 := by
    intro γ h i j hij
    by_contra hne
    refine h i j hne ?_
    have hij' : (γ i).1 = (γ j).1 := hij
    rw [hij']
    exact G.incomp_refl _
  have hrestrict : ∑ γ : Fin n → Λ, kpCore G (fun i => (γ i).1) * ∏ i, G.w (γ i).1 =
      ∑ γ : Fin n → Λ with ∀ i j, i ≠ j → ¬ G.incomp (γ i).1 (γ j).1, ∏ i, G.w (γ i).1 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun γ _ => ?_
    by_cases h : ∀ i j, i ≠ j → ¬ G.incomp (γ i).1 (γ j).1
    · rw [ite_eq_left h, kpCore_of_compatible G h, one_mul]
    · rw [ite_eq_right h, kpCore_of_not G h, zero_mul]
  rw [hrestrict, ← Finset.sum_fiberwise_of_maps_to
    (t := (Λ.powerset.filter (IsCompatibleSet G)).filter (fun S => S.card = n))
    (g := fun γ : Fin n → Λ => Finset.univ.image fun i => (γ i).1), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun S hS => ?_
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    obtain ⟨⟨hSΛ, hcomp⟩, hcard⟩ := hS
    rw [← kp_card_listings Λ S hSΛ hcard, ← nsmul_eq_mul, ← Finset.sum_const, Finset.filter_filter]
    have hset : (Finset.univ.filter fun γ : Fin n → Λ => (∀ i j, i ≠ j → ¬ G.incomp (γ i).1 (γ j).1) ∧
        (Finset.univ.image fun i => (γ i).1) = S) =
        Finset.univ.filter fun γ : Fin n → Λ => (Finset.univ.image fun i => (γ i).1) = S := by
      refine Finset.filter_congr fun γ _ => ?_
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      have hinjγ : Function.Injective fun i => (γ i).1 := by
        have : (Finset.univ.image fun i => (γ i).1).card = (Finset.univ : Finset (Fin n)).card := by
          rw [h, hcard, Finset.card_univ, Fintype.card_fin]
        have hon := Finset.card_image_iff.1 this
        exact fun i j hij => hon (Finset.mem_coe.2 (Finset.mem_univ i)) (Finset.mem_coe.2 (Finset.mem_univ j)) hij
      intro i j hij
      have hi : (γ i).1 ∈ S := h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hj : (γ j).1 ∈ S := h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
      exact hcomp _ hi _ hj fun h' => hij (hinjγ h')
    rw [hset]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [Finset.mem_filter] at hγ
    have hinjγ : Set.InjOn (fun i => (γ i).1) (Finset.univ : Finset (Fin n)) := by
      refine Finset.card_image_iff.1 ?_
      rw [hγ.2, hcard, Finset.card_univ, Fintype.card_fin]
    rw [← hγ.2, Finset.prod_image hinjγ]
  · intro γ hγ
    rw [Finset.mem_filter] at hγ
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, _, rfl⟩ := hx
      exact (γ i).2
    · intro x hx y hy hxy
      rw [Finset.mem_image] at hx hy
      obtain ⟨i, _, rfl⟩ := hx
      obtain ⟨j, _, rfl⟩ := hy
      exact hγ.2 i j fun h => hxy (by rw [h])
    · rw [Finset.card_image_of_injective _ (hinj γ hγ.2), Finset.card_univ, Fintype.card_fin]

/-- The terms for the hard-core factor add up to the partition function. -/
theorem kpSum_core (Λ : Finset Pol) :
    ∑ n ∈ Finset.range (Λ.card + 1),
      kpSum (fun γ : Λ => G.w γ.1) (fun _ γ => kpCore G fun i => (γ i).1) n = polymerZ G Λ := by
  classical
  rw [Finset.sum_congr rfl fun n _ => kpSum_core_eq G Λ n, polymerZ]
  refine Finset.sum_fiberwise_of_maps_to (fun S hS => ?_) _
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_card hS.1))

lemma kpSum_core_eq_zero (Λ : Finset Pol) (n : ℕ) (hn : Λ.card + 1 ≤ n) :
    kpSum (fun γ : Λ => G.w γ.1) (fun _ γ => kpCore G fun i => (γ i).1) n = 0 := by
  classical
  rw [kpSum_core_eq]
  refine Finset.sum_eq_zero fun S hS => ?_
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS
  have := Finset.card_le_card hS.1.1
  omega

end Partition

end PCMMassGap
