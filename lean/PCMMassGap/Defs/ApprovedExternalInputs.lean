-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.PinnedCellExternalDefs
public import PCMMassGap.Defs.PolymerGasDefs
public import PCMMassGap.Defs.SharpO4Defs
public import PCMMassGap.Proofs.CellSubcellDecomp
public import PCMMassGap.Proofs.CellDisintegration
public import PCMMassGap.Proofs.RingGaussianBridge
public import PCMMassGap.Proofs.ConcreteScoreDeriv
public import PCMMassGap.Proofs.MandatoryCover30B

/-!
# Common base of the proof files for Sections 2 to 4

Collects the records `LiuPinnedCellInputs`, `SharpO4ClusterBlockInputs` and `KoteckyPreissFacts` for the proof files. The first follows
from `LiuStatements`, the second and the third are proved. This file also proves that the partition function of a finite polymer
gas stays positive along the path of scaled activities.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory

/-- Pure-Lean proof of strict scaled-path positivity `∀ t ∈ [0, 1], 0 < polymerZ (scaledPolymerGas G t) Λ`
directly from `MandatoryCover30B.kp_finite_pos_and_subset_ratio` on the finite subtype `Λ`! -/
public theorem kp_scaled_path_pos {Pol : Type} [Fintype Pol] [DecidableEq Pol]
    (G : FinitePolymerGas Pol) (Λ : Finset Pol) (a b : Pol → ℝ)
    (ha : ∀ γ ∈ Λ, 0 ≤ a γ) (hb : ∀ γ ∈ Λ, 0 ≤ b γ)
    (hKP : ∀ γ ∈ Λ, ∑ γ' ∈ Λ.filter (fun γ' => G.incomp γ γ'),
      |G.w γ'| * Real.exp (a γ' + b γ') ≤ a γ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < polymerZ (scaledPolymerGas G t) Λ := by
  intro t ht
  let Gsub : FinitePolymerGas Λ :=
    { incomp := fun x y => G.incomp x.1 y.1
      incomp_dec := fun x y => G.incomp_dec x.1 y.1
      incomp_refl := fun x => G.incomp_refl x.1
      incomp_symm := fun x y h => G.incomp_symm x.1 y.1 h
      w := fun x => t * G.w x.1 }
  have hKP_sub : ∀ x : Λ,
      ∑ y ∈ Finset.univ.filter (fun y : Λ => Gsub.incomp x y),
        |Gsub.w y| * Real.exp (a y.1) ≤ a x.1 := by
    intro x
    have hbij : (∑ y ∈ Finset.univ.filter (fun y : Λ => Gsub.incomp x y),
          |Gsub.w y| * Real.exp (a y.1)) =
        ∑ γ' ∈ Λ.filter (fun γ' => G.incomp x.1 γ'),
          |t * G.w γ'| * Real.exp (a γ') := by
      refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ ?_
      · intro y hy
        exact Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩
      · intro y₁ _ y₂ _ heq; exact Subtype.ext heq
      · intro γ' hγ'
        rcases Finset.mem_filter.mp hγ' with ⟨hmem, hinc⟩
        exact ⟨⟨γ', hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    calc (∑ γ' ∈ Λ.filter (fun γ' => G.incomp x.1 γ'), |t * G.w γ'| * Real.exp (a γ'))
        ≤ ∑ γ' ∈ Λ.filter (fun γ' => G.incomp x.1 γ'),
            |G.w γ'| * Real.exp (a γ' + b γ') := by
          refine Finset.sum_le_sum fun γ' hγ' => ?_
          have hmem : γ' ∈ Λ := (Finset.mem_filter.mp hγ').1
          have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
          have h1 : |t * G.w γ'| ≤ |G.w γ'| := by
            rw [abs_mul]; nlinarith [abs_nonneg (G.w γ')]
          have h2 : Real.exp (a γ') ≤ Real.exp (a γ' + b γ') :=
            Real.exp_le_exp.mpr (by linarith [hb γ' hmem])
          exact mul_le_mul h1 h2 (Real.exp_nonneg _) (abs_nonneg _)
      _ ≤ a x.1 := hKP x.1 x.2
  have hpos_sub := (kp_finite_pos_and_subset_ratio Gsub (fun x => a x.1) (fun x => ha x.1 x.2)
    hKP_sub Finset.univ).1
  have hZeq : polymerZ (scaledPolymerGas G t) Λ = polymerZ Gsub Finset.univ := by
    unfold polymerZ
    refine Finset.sum_bij (fun S hS =>
        S.attach.image (fun x => ⟨x.1, (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) x.2⟩))
      ?_ ?_ ?_ ?_
    · intro S hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      intro x hx y hy hne
      rcases Finset.mem_image.mp hx with ⟨⟨x', hx'⟩, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨⟨y', hy'⟩, _, rfl⟩
      exact (Finset.mem_filter.mp hS).2 x' hx' y' hy' (fun heq => hne (Subtype.ext heq))
    · intro S₁ hS₁ S₂ hS₂ heq
      ext γ
      constructor
      · intro hγ
        have hmem : (⟨γ, (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1) hγ⟩ : Λ) ∈
            S₁.attach.image (fun x => ⟨x.1, (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1) x.2⟩) :=
          Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩
        rw [heq] at hmem
        rcases Finset.mem_image.mp hmem with ⟨⟨γ', hγ'⟩, _, hsub⟩
        have : γ' = γ := congrArg Subtype.val hsub
        rwa [← this]
      · intro hγ
        have hmem : (⟨γ, (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1) hγ⟩ : Λ) ∈
            S₂.attach.image (fun x => ⟨x.1, (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1) x.2⟩) :=
          Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩
        rw [← heq] at hmem
        rcases Finset.mem_image.mp hmem with ⟨⟨γ', hγ'⟩, _, hsub⟩
        have : γ' = γ := congrArg Subtype.val hsub
        rwa [← this]
    · intro T hT
      have hsub : T.image Subtype.val ⊆ Λ := fun γ hγ => by
        rcases Finset.mem_image.mp hγ with ⟨x, _, rfl⟩; exact x.2
      have hcompat : IsCompatibleSet (scaledPolymerGas G t) (T.image Subtype.val) := by
        intro γ₁ h1 γ₂ h2 hne
        rcases Finset.mem_image.mp h1 with ⟨x, hxT, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨y, hyT, rfl⟩
        exact (Finset.mem_filter.mp hT).2 x hxT y hyT (fun heq => hne (congrArg Subtype.val heq))
      refine ⟨T.image Subtype.val, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hcompat⟩, ?_⟩
      ext ⟨γ, hγ⟩
      constructor
      · intro hm
        rcases Finset.mem_image.mp hm with ⟨⟨γ', hγ'⟩, _, hmk⟩
        have hγeq : γ' = γ := congrArg Subtype.val hmk
        rcases Finset.mem_image.mp hγ' with ⟨x, hxT, hxeq⟩
        have hsub : x = ⟨γ, hγ⟩ := Subtype.ext (hxeq.trans hγeq)
        rwa [← hsub]
      · intro hTmem
        refine Finset.mem_image.mpr ⟨⟨γ, Finset.mem_image.mpr ⟨⟨γ, hγ⟩, hTmem, rfl⟩⟩,
          Finset.mem_attach _ _, rfl⟩
    · intro S hS
      refine Finset.prod_bij (fun γ hγ =>
        (⟨γ, (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hγ⟩ : Λ)) ?_ ?_ ?_ ?_
      · intro γ hγ; exact Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩
      · intro γ₁ _ γ₂ _ heq; exact congrArg Subtype.val heq
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨⟨γ, hγ⟩, _, rfl⟩
        exact ⟨γ, hγ, rfl⟩
      · intro _ _; rfl
  rw [hZeq]
  exact hpos_sub

end PCMMassGap
