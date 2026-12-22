-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeProjSmoothPoint30B
import Mathlib

/-!
# One bound for all derivatives of the nearest element

* `projs_uniform_local`: the smooth formula at one matrix gives the formula at all matrices nearby, with one bound.
* `isCompact_projs_tube`: the closed tube is compact.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology ContDiff
open MeasureTheory Classical LogCurve Filter

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- Near `A₀` the map `P` moves by a smooth group element whose derivatives at `A₀` are at most `C`. -/
def ProjsGood (T : Fin M.dim → Mat M) (P : Mat M → M.G) (C : ℝ) (A₀ : Mat M) : Prop :=
  ∃ F : Mat M → (Fin M.dim → ℝ), ContDiffAt ℝ 8 F A₀ ∧ F A₀ = 0 ∧
    (∀ᶠ A in 𝓝 A₀, P A = expG M T (F A) * P A₀) ∧ ∀ j ≤ 8, ‖iteratedFDeriv ℝ j F A₀‖ ≤ C

lemma ProjsGood.mono {P : Mat M → M.G} {C C' : ℝ} {A₀ : Mat M} (h : ProjsGood T P C A₀) (hC : C ≤ C') :
    ProjsGood T P C' A₀ := by
  obtain ⟨F, h1, h2, h3, h4⟩ := h
  exact ⟨F, h1, h2, h3, fun j hj => (h4 j hj).trans hC⟩

lemma projs_uniform_local (hT : IsLieFrame M T) {P : Mat M → M.G} {A₀ : Mat M} {G : Mat M → (Fin M.dim → ℝ)}
    (hG : ContDiffAt ℝ 8 G A₀) (hG0 : G A₀ = 0) (hev : ∀ᶠ A in 𝓝 A₀, P A = expG M T (G A) * P A₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ A₁ in 𝓝 A₀, ProjsGood T P C A₁ := by
  obtain ⟨r₁, C, hr₁, hC, hlog⟩ := exists_log_curve hT
  let L : EuclideanSpace ℝ (Fin M.dim) →L[ℝ] (Fin M.dim → ℝ) := (EuclideanSpace.equiv (Fin M.dim) ℝ).toContinuousLinearMap
  -- one bound for the derivatives of `G` near `A₀`
  let D : ℝ := 2 + ∑ i ∈ Finset.range 9, ‖iteratedFDeriv ℝ i G A₀‖
  have hD1 : 1 ≤ D := by
    have : 0 ≤ ∑ i ∈ Finset.range 9, ‖iteratedFDeriv ℝ i G A₀‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    simp only [D]; linarith
  have hDb : ∀ᶠ A₁ in 𝓝 A₀, ∀ i ∈ Finset.range 9, ‖iteratedFDeriv ℝ i G A₁‖ ≤ D := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hi8 : ((0 : ℕ∞ω) + (i : ℕ∞ω)) ≤ 8 := by
      rw [zero_add]; exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : ContinuousAt (iteratedFDeriv ℝ i G) A₀ := (hG.iteratedFDeriv_right hi8).continuousAt
    have h2 : ‖iteratedFDeriv ℝ i G A₀‖ < D := by
      have := Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i G A₀‖) (fun _ _ => norm_nonneg _) hi
      simp only [D]; linarith
    exact (h1.norm.eventually_lt continuousAt_const h2).mono fun _ h => h.le
  have hsmall : ∀ᶠ A₁ in 𝓝 A₀, ‖G A₁‖ ≤ r₁ := by
    refine (hG.continuousAt.norm.eventually_lt continuousAt_const ?_).mono fun _ h => h.le
    rw [hG0, norm_zero]; exact hr₁
  have hCD : 1 ≤ C * D := one_le_mul_of_one_le_of_one_le hC hD1
  refine ⟨(1 + ‖L‖) * (C * D) ^ 8, one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg L]) (one_le_pow₀ hCD), ?_⟩
  filter_upwards [hG.eventually (by simp), hDb, hsmall, hev.eventually_nhds] with A₁ h1 h2 h3 h4
  obtain ⟨y, hy, hy0, hyE, hyb⟩ := hlog A₁ G (fun _ => 0) h1 contDiffAt_const h3 rfl D 1 (by linarith) one_pos le_rfl
    (fun i hi1 hi8 => by
      rw [mul_one]
      exact (h2 i (Finset.mem_range.mpr (by omega))).trans (le_self_pow₀ hD1 (by omega)))
    fun i hi1 _ => by
      have h5 : iteratedFDeriv ℝ i (fun _ : Mat M => (0 : Fin M.dim → ℝ)) A₁ = 0 := by
        rw [iteratedFDeriv_const_of_ne (by omega)]; rfl
      rw [h5, norm_zero]; positivity
  refine ⟨fun A => L (y A), L.contDiff.contDiffAt.comp A₁ hy, (congrArg L hy0).trans (map_zero L), ?_, fun j hj => ?_⟩
  · filter_upwards [h4, hyE] with A hA hyA
    rw [expG_zero, mul_one] at hyA
    rw [hA, h4.self_of_nhds, hyA, mul_assoc]
    rfl
  · have h5 : ‖iteratedFDeriv ℝ j (L ∘ y) A₁‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j y A₁‖ :=
      L.norm_iteratedFDeriv_comp_left hy (by exact_mod_cast hj)
    have h6 : ‖iteratedFDeriv ℝ j y A₁‖ ≤ (C * D) ^ 8 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [norm_iteratedFDeriv_zero, hy0, norm_zero]; positivity
      · have h7 := hyb j hj0 hj
        rw [mul_one] at h7
        exact h7.trans (pow_le_pow_right₀ hCD hj)
    change ‖iteratedFDeriv ℝ j (L ∘ y) A₁‖ ≤ _
    refine h5.trans ((mul_le_mul_of_nonneg_left h6 (norm_nonneg L)).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The closed tube around the group is compact. -/
lemma isCompact_projs_tube (M : PCMGroupRep) (r : ℝ) : IsCompact {A : Mat M | ∃ g : M.G, fnorm (A - M.ρ g) ≤ r} := by
  have := M.compact
  let back : EuclideanSpace ℂ (Fin M.repDim × Fin M.repDim) → Mat M := fun x => Matrix.of fun i j => x (i, j)
  have hback : Continuous back := continuous_matrix fun i j => by
    change Continuous fun x : EuclideanSpace ℂ (Fin M.repDim × Fin M.repDim) => x (i, j)
    fun_prop
  have h1 : IsCompact ((Set.univ : Set M.G) ×ˢ Metric.closedBall (0 : EuclideanSpace ℂ (Fin M.repDim × Fin M.repDim)) r) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have h2 : Continuous fun p : M.G × EuclideanSpace ℂ (Fin M.repDim × Fin M.repDim) => M.ρ p.1 + back p.2 :=
    (M.ρ_continuous.comp continuous_fst).add (hback.comp continuous_snd)
  convert h1.image h2 using 1
  ext A
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨(g, matVec (A - M.ρ g)), ⟨Set.mem_univ _, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_matVec]; exact hg
    · change M.ρ g + (A - M.ρ g) = A
      abel
  · rintro ⟨⟨g, x⟩, ⟨-, hx⟩, rfl⟩
    refine ⟨g, ?_⟩
    rw [← norm_matVec]
    change ‖matVec (M.ρ g + back x - M.ρ g)‖ ≤ r
    rw [add_sub_cancel_left]
    exact mem_closedBall_zero_iff.mp hx

end PCMMassGap
