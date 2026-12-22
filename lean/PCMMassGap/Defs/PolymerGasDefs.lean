-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Finite polymer gases and the Kotecky-Preiss expansion

Definitions only. `KoteckyPreissFacts` states the classical cluster expansion of a finite hard-core
polymer gas (Kotecky-Preiss 1986, in the form of Perkins, Theorem 4.1, (21)-(23)).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-- A finite-volume hard-core polymer gas on a finite polymer set `Poly` with symmetric reflexive
incompatibility relation `incomp` and real activities `w : Poly → ℝ`. -/
structure FinitePolymerGas (Poly : Type*) [Fintype Poly] [DecidableEq Poly] where
  incomp : Poly → Poly → Prop
  incomp_dec : DecidableRel incomp
  incomp_refl : ∀ γ, incomp γ γ
  incomp_symm : ∀ γ₁ γ₂, incomp γ₁ γ₂ → incomp γ₂ γ₁
  w : Poly → ℝ

attribute [instance] FinitePolymerGas.incomp_dec

/-- Pairwise compatibility of a finite set of polymers `S : Finset Poly`. -/
def IsCompatibleSet {Poly : Type*} [Fintype Poly] [DecidableEq Poly]
    (G : FinitePolymerGas Poly) (S : Finset Poly) : Prop :=
  ∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ ≠ γ₂ → ¬G.incomp γ₁ γ₂

instance {Poly : Type*} [Fintype Poly] [DecidableEq Poly] (G : FinitePolymerGas Poly) :
    DecidablePred (IsCompatibleSet G) := by
  intro S
  unfold IsCompatibleSet
  infer_instance

/-- Finite-volume hard-core polymer partition function on `Λ : Finset Poly`:
`Z_G(Λ) = ∑_{S ⊆ Λ compatible} ∏_{γ ∈ S} w(γ)`. -/
noncomputable def polymerZ {Poly : Type*} [Fintype Poly] [DecidableEq Poly]
    (G : FinitePolymerGas Poly) (Λ : Finset Poly) : ℝ :=
  ∑ S ∈ Λ.powerset.filter (IsCompatibleSet G), ∏ γ ∈ S, G.w γ

/-- Concrete Ursell (connected-graph Mayer) coefficient `φ^T(γ₁, ..., γ_n)` on `Fin n`
(`Kotecký–Preiss §2`, `Fernández–Procacci (2.7)`, `Perkins Thm 4.1`):
`φ^T(γ) = ∑_E (-1)^{|E|}` over the connected sets `E` of incompatible pairs (`1` for `n = 1`). -/
noncomputable def ursellCoeff {Pol : Type} [Fintype Pol] [DecidableEq Pol]
    (G : FinitePolymerGas Pol) {n : ℕ} (γ : Fin n → Pol) : ℝ :=
  let edgePairs : Finset (Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun e => e.1 < e.2 ∧ G.incomp (γ e.1) (γ e.2))
  let isConn : Finset (Fin n × Fin n) → Prop := fun E =>
    ∀ u v : Fin n, Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) u v
  letI : DecidablePred isConn := Classical.decPred isConn
  ∑ E ∈ edgePairs.powerset.filter isConn, (-1 : ℝ) ^ E.card

/-- Scaled-activity finite polymer gas `t • w` (`t ∈ [0, 1]`) for real-path positivity. -/
def scaledPolymerGas {Pol : Type} [Fintype Pol] [DecidableEq Pol]
    (G : FinitePolymerGas Pol) (t : ℝ) : FinitePolymerGas Pol where
  incomp := G.incomp
  incomp_dec := G.incomp_dec
  incomp_refl := G.incomp_refl
  incomp_symm := G.incomp_symm
  w := fun γ => t * G.w γ

/-- The Kotecky-Preiss cluster expansion of a finite polymer gas. It is proved in `Proofs/OutsideFacts.lean`. -/
structure KoteckyPreissFacts : Prop where
  /-- **4. Finite-volume Kotecký–Preiss / Perkins `(23)` on empty-output background only:**
  on ANY finite polymer family `Λ : Finset 𝒫` with symmetric reflexive incompatibility `∼`,
  `0 ≤ a γ`, `0 ≤ b γ`, real activities `w γ`, and finite-sum KP criterion
  `∀ γ ∈ Λ, ∑_{γ' ∈ Λ, γ' ∼ γ} |w γ'| exp(a γ' + b γ') ≤ a γ`
  (note: strict scaled-path positivity `∀ t ∈ [0, 1], 0 < polymerZ (scaledPolymerGas G t) Λ`
  is already proved directly in Lean above as `kp_scaled_path_pos`!):
  (a) explicit `Summable` concrete Ursell series `∑_{n ≥ 1} (1 / n!) ∑_{γ : Fin n → Λ} φ^T(γ) ∏ w(γ_i)`
      converging to `Real.log (polymerZ G Λ)`, and
  (b) **Perkins `(23)` incompatible-root tail:** for every `γ₀ ∈ Λ` and `t ≥ 0`, the absolute sum
      over all clusters `γ : Fin n → Λ` (`n ≥ 1`) containing ANY label incompatible with `γ₀` and
      having total decay `∑ i, b (γ i) ≥ t` is `Summable` and bounded by `a γ₀ * Real.exp (-t)`! -/
  kotecky_preiss_finite_empty_bg :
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
        Summable tailTerm ∧ ∑' n : ℕ, tailTerm n ≤ a γ₀ * Real.exp (-t))

end PCMMassGap
