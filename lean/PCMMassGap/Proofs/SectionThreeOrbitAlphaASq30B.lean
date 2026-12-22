-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaDefs30B
import Mathlib

/-!
# Section 3, the canonical orbit: the exact action, completion of the square for matrix fields

`ala_square`: if `M* (S, U) = P` and `M* M P = P`, then
`|S - M_f P|² + |U + e - M_c P|² + 2 ⟨P, M_c* e⟩ = |S|² + |U + e|² - |P|²`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

variable {N : ℕ} {F O E : Type*} [Fintype F] [Fintype O] [Fintype E]

/-- A real matrix acting on matrix fields and its transpose. -/
lemma ala_adj (k : F → E → ℝ) (A : F → Matrix (Fin N) (Fin N) ℂ) (P : E → Matrix (Fin N) (Fin N) ℂ) :
    ∑ f, frobInner (A f) (∑ e, (k f e : ℂ) • P e) = ∑ e, frobInner (∑ f, (k f e : ℂ) • A f) (P e) := by
  simp only [frobInner_sum_left_sff, frobInner_sum_right_sff, frobInner_smul_left_sff, frobInner_smul_right_sff]
  exact Finset.sum_comm

lemma ala_square (Mf : F → E → ℝ) (Mc : O → E → ℝ) (S : F → Matrix (Fin N) (Fin N) ℂ)
    (U e : O → Matrix (Fin N) (Fin N) ℂ) (P : E → Matrix (Fin N) (Fin N) ℂ)
    (h1 : ∀ j, ∑ f, (Mf f j : ℂ) • S f + ∑ o, (Mc o j : ℂ) • U o = P j)
    (h2 : ∀ j, ∑ f, (Mf f j : ℂ) • ∑ j', (Mf f j' : ℂ) • P j' +
      ∑ o, (Mc o j : ℂ) • ∑ j', (Mc o j' : ℂ) • P j' = P j) :
    ∑ f, frobNormSq (S f - ∑ j, (Mf f j : ℂ) • P j) + ∑ o, frobNormSq (U o + e o - ∑ j, (Mc o j : ℂ) • P j) +
      2 * ∑ j, frobInner (P j) (∑ o, (Mc o j : ℂ) • e o) =
    ∑ f, frobNormSq (S f) + ∑ o, frobNormSq (U o + e o) - ∑ j, frobNormSq (P j) := by
  have a1 := ala_adj Mf S P
  have a2 := ala_adj Mc U P
  have a3 := ala_adj Mc e P
  have a4 := ala_adj Mf (fun f => ∑ j', (Mf f j' : ℂ) • P j') P
  have a5 := ala_adj Mc (fun o => ∑ j', (Mc o j' : ℂ) • P j') P
  have b1 : ∑ j, frobInner (∑ f, (Mf f j : ℂ) • S f) (P j) + ∑ j, frobInner (∑ o, (Mc o j : ℂ) • U o) (P j) =
      ∑ j, frobNormSq (P j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frobInner_comm_oc, frobInner_comm_oc _ (P j), ← frobInner_add_right_oc, h1]
    rfl
  have b2 : ∑ j, frobInner (∑ f, (Mf f j : ℂ) • ∑ j', (Mf f j' : ℂ) • P j') (P j) +
      ∑ j, frobInner (∑ o, (Mc o j : ℂ) • ∑ j', (Mc o j' : ℂ) • P j') (P j) = ∑ j, frobNormSq (P j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frobInner_comm_oc, frobInner_comm_oc _ (P j), ← frobInner_add_right_oc, h2]
    rfl
  have c1 : ∀ f, frobNormSq (S f - ∑ j, (Mf f j : ℂ) • P j) = frobNormSq (S f) -
      2 * frobInner (S f) (∑ j, (Mf f j : ℂ) • P j) +
      frobInner (∑ j, (Mf f j : ℂ) • P j) (∑ j, (Mf f j : ℂ) • P j) := fun f => by
    rw [frobNormSq_sub_oc, frobInner_comm_oc (S f)]
    rfl
  have c2 : ∀ o, frobNormSq (U o + e o - ∑ j, (Mc o j : ℂ) • P j) = frobNormSq (U o + e o) -
      2 * (frobInner (U o) (∑ j, (Mc o j : ℂ) • P j) + frobInner (e o) (∑ j, (Mc o j : ℂ) • P j)) +
      frobInner (∑ j, (Mc o j : ℂ) • P j) (∑ j, (Mc o j : ℂ) • P j) := fun o => by
    rw [frobNormSq_sub_oc, frobInner_add_right_oc, frobInner_comm_oc _ (U o),
      frobInner_comm_oc _ (e o)]
    rfl
  have c3 : ∑ j, frobInner (P j) (∑ o, (Mc o j : ℂ) • e o) = ∑ j, frobInner (∑ o, (Mc o j : ℂ) • e o) (P j) :=
    Finset.sum_congr rfl fun j _ => frobInner_comm_oc _ _
  simp only [c1, c2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

end PCMMassGap
