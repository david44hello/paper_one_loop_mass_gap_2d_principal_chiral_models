-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorBase30B
import Mathlib

/-!
# Sector identity: products over all atoms

A product over the finite type of atoms is the product over its classes.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

variable {m L : ℕ} [NeZero m] [NeZero L]

/-- The sum type behind `Atom.toSum`. -/
abbrev SecAtomSum (m L : ℕ) [NeZero m] [NeZero L] :=
  (Seed m L ⊕ StepModel.VacIdx m L ⊕ CoarseRow m ⊕ (FineRow m L × Finset (TorusSite (m * L)) × Bool)) ⊕
    ((CoarseRow m × Finset (TorusSite m) × Bool) ⊕
      TorusSite (m * L) ⊕ (TorusSite (m * L) × LatSub (m * L) × Fin (m * L))) ⊕
    ((TorusSite (m * L) × Finset (TorusSite (m * L))) ⊕ TorusSite (m * L) ⊕
      Finset (TorusSite (m * L)) ⊕ Finset (TorusSite (m * L))) ⊕
    (TorusBond (m * L) ⊕ TorusSite m ⊕ TorusSite (m * L)) ⊕
    ((TorusSite (m * L) × LatSub (m * L) × LatInv (m * L) × Fin (m * L) × Fin 8) ⊕
      (Finset (TorusSite (m * L)) × Finset (TorusBond (m * L))))

/-- The inverse of `Atom.toSum`. -/
def secOfSum : SecAtomSum m L → Atom m L
  | .inl (.inl s) => .seed s
  | .inl (.inr (.inl i)) => .vac i
  | .inl (.inr (.inr (.inl E))) => .defect E
  | .inl (.inr (.inr (.inr (f, J, b)))) => .inTail f J b
  | .inr (.inl (.inl (E, J, b))) => .outTail E J b
  | .inr (.inl (.inr (.inl x))) => .theta x
  | .inr (.inl (.inr (.inr (x, X, s)))) => .oldB x X s
  | .inr (.inr (.inl (.inl (x, X)))) => .oldW x X
  | .inr (.inr (.inl (.inr (.inl x)))) => .lin x
  | .inr (.inr (.inl (.inr (.inr (.inl J))))) => .quad J
  | .inr (.inr (.inl (.inr (.inr (.inr J))))) => .det J
  | .inr (.inr (.inr (.inl (.inl e)))) => .edge e
  | .inr (.inr (.inr (.inl (.inr (.inl Y))))) => .noise Y
  | .inr (.inr (.inr (.inl (.inr (.inr x))))) => .chart x
  | .inr (.inr (.inr (.inr (.inl (x, X, D, s, g))))) => .covB x X D s g
  | .inr (.inr (.inr (.inr (.inr (X, D))))) => .covW X D

/-- Atoms and their sum type. -/
def secAtomEquiv : Atom m L ≃ SecAtomSum m L where
  toFun := Atom.toSum
  invFun := secOfSum
  left_inv α := by cases α <;> rfl
  right_inv y := by
    rcases y with (s | i | E | ⟨f, J, b⟩) | (⟨E, J, b⟩ | x | ⟨x, X, s⟩) | (⟨x, X⟩ | x | J | J) | (e | Y | x) |
      ⟨x, X, D, s, g⟩ | ⟨X, D⟩ <;> rfl

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A product over the atoms is the product over the classes. -/
theorem sec_prod_atoms (F : Atom m L → ℝ) :
    ∏ α, F α =
      ((∏ s, F (.seed s)) * ((∏ i, F (.vac i)) * ((∏ E, F (.defect E)) * ∏ f, ∏ J, ∏ b, F (.inTail f J b)))) *
      (((∏ E, ∏ J, ∏ b, F (.outTail E J b)) * ((∏ x, F (.theta x)) * ∏ x, ∏ X, ∏ s, F (.oldB x X s))) *
      (((∏ x, ∏ X, F (.oldW x X)) * ((∏ x, F (.lin x)) * ((∏ J, F (.quad J)) * ∏ J, F (.det J)))) *
      (((∏ e, F (.edge e)) * ((∏ Y, F (.noise Y)) * ∏ x, F (.chart x))) *
      ((∏ x, ∏ X, ∏ D, ∏ s, ∏ g, F (.covB x X D s g)) * ∏ X, ∏ D, F (.covW X D))))) := by
  rw [← (secAtomEquiv (m := m) (L := L)).symm.prod_comp F]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type]
  rfl

/-- A product over the origins of the vertices. -/
theorem sec_prod_vac (F : StepModel.VacIdx m L → ℝ) :
    ∏ i, F i = (∏ i : GasData.Row m L, F (.inl i)) * ((∏ E, F (.inr (.inl E))) *
      ((∏ i : GasData.Row m L, F (.inr (.inr (.inl i)))) *
        ((∏ x, F (.inr (.inr (.inr (.inl x))))) * ∏ x, F (.inr (.inr (.inr (.inr x))))))) := by
  simp only [Fintype.prod_sum_type]

end PCMMassGap
