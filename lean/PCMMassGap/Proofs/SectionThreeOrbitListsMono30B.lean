-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitListsDef30B
import Mathlib

/-!
# Section 3, the canonical orbit: polarization of a monomial

`lst_mono`: the product of `n` central differences, applied to a monomial at the field `∑_j k_j y_j`, gives the sum over all bijections
between the letters of the monomial and the `n` fields. It is zero if the degree is not `n`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

lemma lst_moment (e : ℕ) (he : e ≤ 6) : ∑ k, lst_w k * lst_node k ^ e = if e = 1 then 1 else 0 := by
  interval_cases e <;> simp [Fin.sum_univ_seven, lst_w, lst_node] <;> norm_num

lemma lst_card_fiber_iff {N n : ℕ} (f : Fin N → Fin n) :
    (∀ j, (Finset.univ.filter fun i => f i = j).card = 1) ↔ Function.Bijective f := by
  rw [Function.bijective_iff_existsUnique]
  refine forall_congr' fun j => ?_
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_, fun i' hi' => ?_⟩
    · have : i ∈ Finset.univ.filter fun i => f i = j := by rw [hi]; exact Finset.mem_singleton_self i
      exact (Finset.mem_filter.mp this).2
    · have : i' ∈ Finset.univ.filter fun i => f i = j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩
      rw [hi] at this; exact Finset.mem_singleton.mp this
  · rintro ⟨i, hi, hu⟩
    refine ⟨i, Finset.ext fun i' => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => hu i' h, fun h => h ▸ hi⟩

open Classical in
/-- The differences select the bijective choices. -/
lemma lst_node_sum {N n : ℕ} (hN : N ≤ 6) (f : Fin N → Fin n) :
    ∑ k : Fin n → Fin 7, (∏ j, lst_w (k j)) * ∏ i, lst_node (k (f i)) =
      if Function.Bijective f then 1 else 0 := by
  have h1 : ∀ k : Fin n → Fin 7, (∏ j, lst_w (k j)) * ∏ i, lst_node (k (f i)) =
      ∏ j, lst_w (k j) * lst_node (k j) ^ (Finset.univ.filter fun i => f i = j).card := fun k => by
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_fiberwise (s := Finset.univ) (g := f)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_congr rfl (g := fun _ => lst_node (k j)) fun i hi => by rw [(Finset.mem_filter.mp hi).2],
      Finset.prod_const]
  simp only [h1]
  have h2 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin 7)))
    fun j κ => lst_w κ * lst_node κ ^ (Finset.univ.filter fun i => f i = j).card
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  have h3 : ∀ j, ∑ κ, lst_w κ * lst_node κ ^ (Finset.univ.filter fun i => f i = j).card =
      if (Finset.univ.filter fun i => f i = j).card = 1 then 1 else 0 := fun j =>
    lst_moment _ ((Finset.card_filter_le _ _).trans (by simpa using hN))
  simp only [h3]
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_implies, Finset.prod_const_one, lst_card_fiber_iff]

/-- Bijective functions are equivalences. -/
noncomputable def lst_bijE {N n : ℕ} : {f : Fin N → Fin n // Function.Bijective f} ≃ (Fin N ≃ Fin n) where
  toFun f := Equiv.ofBijective f.1 f.2
  invFun e := ⟨e, e.bijective⟩
  left_inv f := Subtype.ext rfl
  right_inv e := Equiv.ext fun _ => rfl

lemma lst_mprod_eq {Λ : Type} (f : Λ → ℝ) (l : List Λ) : mprod f l = ∏ i : Fin l.length, f (l.get i) := by
  unfold mprod
  exact (Fin.prod_univ_fun_getElem l f).symm

/-- **Polarization of a monomial.** -/
theorem lst_mono {Λ : Type} {n : ℕ} (l : List Λ) (hl : l.length ≤ 6) (y : Fin n → Λ → ℝ) :
    ∑ k : Fin n → Fin 7, (∏ j, lst_w (k j)) * mprod (fun x => ∑ j, lst_node (k j) * y j x) l =
      ∑ e : Fin l.length ≃ Fin n, ∏ j, y j (l.get (e.symm j)) := by
  classical
  have h1 : ∀ k : Fin n → Fin 7, mprod (fun x => ∑ j, lst_node (k j) * y j x) l =
      ∑ f : Fin l.length → Fin n, (∏ i, lst_node (k (f i))) * ∏ i, y (f i) (l.get i) := fun k => by
    rw [lst_mprod_eq, Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ f : Fin l.length → Fin n, ∑ k : Fin n → Fin 7, (∏ j, lst_w (k j)) *
      ((∏ i, lst_node (k (f i))) * ∏ i, y (f i) (l.get i)) =
        if Function.Bijective f then ∏ i, y (f i) (l.get i) else 0 := fun f => by
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, lst_node_sum hl]
    split_ifs <;> simp
  simp only [h2]
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ, ← lst_bijE.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← (lst_bijE f).prod_comp]
  exact Finset.prod_congr rfl fun i _ => by rw [Equiv.symm_apply_apply]; rfl

/-- Number of bijections. -/
lemma lst_card_equiv (N n : ℕ) : (Fintype.card (Fin N ≃ Fin n) : ℝ) = if N = n then (n.factorial : ℝ) else 0 := by
  split_ifs with h
  · subst h
    rw [Fintype.card_equiv (Equiv.refl _), Fintype.card_fin]
  · have : IsEmpty (Fin N ≃ Fin n) := ⟨fun e => h (by simpa using Fintype.card_congr e)⟩
    rw [Fintype.card_eq_zero, Nat.cast_zero]

end PCMMassGap
