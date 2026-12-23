-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSpins30B
public import PCMMassGap.Proofs.SectionThreeGasStatCore30B
import Mathlib

/-!
# Section 3, the gas of one step: the rows at the prediction are of second order

`v1.tex` lines 1023-1050, `[SharpO4, (5.18), (5.22), Appendix D.1]`. Shared by the smooth vertices and the opened
defaults. To first order in the output spins the affine problem has minimum zero: the fine field of the block
spins solves all rows. So `D μ + F` is of second order in the output spins, up to the error `exp(-c R)` of the
cut kernels and of the windows.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

/-- **Size of the rows at the prediction, for every pattern.** A row farther than `8 R` from the seeds reads only
selected rows, exterior sites and windows that do not meet the frozen sites, so its value is the one of the empty
pattern. The output bonds that it reads are not seeds, so they are good. -/
theorem stat_size (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (Pt : Finset (Seed m 𝒟.L)) (i : GasData.Row m 𝒟.L) (X : Finset (TorusSite m)),
      ¬𝒟.near m Pt 8 (GasData.rowCell i) →
      (∀ x ∈ GasData.rowCell i, ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 4 → Y ∈ X) →
      ∀ V : TorusConfig M m, (∀ e : TorusBond m, bondEnd1 e ∈ X → bondEnd2 e ∈ X →
        (.inr (.inr e) : Seed m 𝒟.L) ∉ Pt → torusBondChord M m V e ≤ 4 * 𝒟.t') →
      ∀ u, ‖𝒟.statRow m Pt V u i‖ ≤ 𝒟.R ^ 20 * 𝒟.t ^ 2 := by
  obtain ⟨N, hcore⟩ := GasData.stat_core (T := T) hT K σ
  refine (stat_facts M hM T ch K d0 σ N).mono ?_
  rintro 𝒟 ⟨A, hNA, hF⟩ m _ hm Pt i X hi hX V hV u
  obtain ⟨hreg, -, hR1, hR2⟩ := GasData.stat_region hF
  obtain ⟨x₀, hx₀⟩ := 𝒟.exists_rowCell m i
  have hmem : ∀ Y, torusSiteDist m Y (GasData.refRow i) ≤ 𝒟.R' / 4 → Y ∈ X := fun Y hY =>
    hX x₀ hx₀ Y (by rw [𝒟.block_rowCell m hx₀, torusSiteDist_symm]; exact hY)
  rw [GasData.stat_row_far hF.nums.six_le hR1 hi V u]
  obtain ⟨-, h⟩ := hcore 𝒟 A hNA hF m hm i V (fun z d hz => by
    refine hV (z, d) (hmem z (by omega)) (hmem _ ?_) (GasData.stat_bond_free hR2 hi hz d)
    have h1 := torusSiteDist_triangle m (z + bondStep m d) z (GasData.refRow i)
    have h2 := spin_dist_step m z d
    rw [torusSiteDist_symm] at h2
    change torusSiteDist m (z + bondStep m d) _ ≤ _
    omega) u 1 le_rfl 0 (fun k => k.elim0) fun k => k.elim0
  have h0 := h (Nat.zero_le _) 0 (Nat.zero_le _)
  rwa [norm_iteratedFDeriv_zero, moveCfg_zero, pow_zero, one_mul] at h0

/-- **Rows at the prediction of the empty pattern along moved output spins.** Second order in the output spins, and
each derivative costs a factor `R B`. A derivative takes away one factor of size `t`, and a direction of size `t' B`
gives it back. -/
theorem stat_along (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (i : GasData.Row m 𝒟.L) (X : Finset (TorusSite m)),
      (∀ x ∈ GasData.rowCell i, ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 4 → Y ∈ X) →
      ∀ B : ℝ, 1 ≤ B → ∀ (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ),
        (∀ k, ∀ Y ∈ X, ∑ a, v k Y a ^ 2 ≤ (𝒟.t' * B) ^ 2) →
        ∀ V : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.t') X V → ∀ u,
          ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => 𝒟.statRow m ∅ (moveCfg M 𝒟.T v θ V) u i) 0 ∧
          (r ≤ 8 → ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun θ : Fin r → ℝ =>
            𝒟.statRow m ∅ (moveCfg M 𝒟.T v θ V) u i) 0‖ ≤ (𝒟.R * B) ^ j * (𝒟.R ^ 20 * 𝒟.t ^ 2)) := by
  obtain ⟨N, hcore⟩ := GasData.stat_core (T := T) hT K σ
  refine (stat_facts M hM T ch K d0 σ N).mono ?_
  rintro 𝒟 ⟨A, hNA, hF⟩ m _ hm i X hX B hB r v hv V hV u
  obtain ⟨hreg, -, -, -⟩ := GasData.stat_region hF
  obtain ⟨x₀, hx₀⟩ := 𝒟.exists_rowCell m i
  have hmem : ∀ Y, torusSiteDist m Y (GasData.refRow i) ≤ 𝒟.R' / 4 → Y ∈ X := fun Y hY =>
    hX x₀ hx₀ Y (by rw [𝒟.block_rowCell m hx₀, torusSiteDist_symm]; exact hY)
  obtain ⟨h1, h2⟩ := hcore 𝒟 A hNA hF m hm i V (fun z d hz => by
    refine (hV (z, d) (hmem z (by omega)) (hmem _ ?_)).le
    have h1 := torusSiteDist_triangle m (z + bondStep m d) z (GasData.refRow i)
    have h2 := spin_dist_step m z d
    rw [torusSiteDist_symm] at h2
    change torusSiteDist m (z + bondStep m d) _ ≤ _
    omega) u B hB r v fun k Y hY => hv k Y (hmem Y (by omega))
  exact ⟨h1.contDiffAt, h2⟩

end PCMMassGap
