-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.GroupBlockGeometry30B
public import PCMMassGap.Proofs.WindowResolvent30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Smooth `L/5` Profile Matching, Dyadic Contraction, Bulk Triangular Exponential Convergence & `I_d`-Tensored Resolvent

Pure Lean deductions connecting `SharpO4ClusterBlockInputs` (`Defs/SharpO4Defs.lean`),
`GroupBlockGeometry30B.lean`, and `WindowResolvent30B.lean` (ZERO extra axioms):
1. **Concrete Smooth `L/5` Profile & Exact Weight Matching (`SharpO4 §4 p. 34`):**
   - `smoothL5Profile1D : SmoothL5Profile1D` instantiated via `fun t => smoothBump1D (5 * t)`.
   - `blockAvgWeight_smoothL5Profile1D_eq`: exact identity
     `blockAvgWeight smoothL5Profile1D L p.1.val p.2.val = smoothL5BumpWeight L p` for all `L ≥ 6`,
     linking `SharpO4ClusterBlockInputs.sharpO4_scalar_operators` directly to
     `GroupBlockGeometry30B.smoothL5GroupObsSpec` and `GeneralObsKernel.generalOneStepTorusObsKernelOfWeights`.
   - `ScalarBlockOperatorFamily.P_satisfiesAppB5`: discharges `SatisfiesAppB5` for every history `h`.
2. **Dyadic `L = 2^q` Contraction Selection (`SharpO4 §4 & App B`):**
   - `exists_dyadic_contractive_block_family`: chooses dyadic `L = 2^q ≥ 16` from
     `SharpO4ClusterBlockInputs` with simultaneous `C_B / L ≤ η` and `L⁻¹ ≤ η` for any `η > 0`.
3. **Lower-Triangular Bulk Canonical Orbit Contraction & Exponential Convergence (`v1.tex:1206–1225`):**
   - `LowerTriangularStepData K`: abstract `K`-slot (e.g. `K = 7`) lower-triangular bulk step with
     diagonal contraction `ρ_diag < 1`, lower-triangular coupling `M_tri`, and `r_hist ^ h` history
     drift (matching `C_B / L` and `L^{-h}` from `ScalarBlockOperatorFamily.history_diff_bounds`).
   - `lowerTriangular_weighted_contraction`: weighted diagonal-rescaled norm `triNorm w` makes
     every step `F h` a strict contraction with rate `(1 + ρ_diag) / 2 < 1`.
   - `lowerTriangular_orbit_bounded_and_exp_conv`: proves uniform boundedness and exponential
     convergence `|orbit h i - x_lim i| ≤ Cconv * ρ_conv^h` (`ρ_conv ∈ [0, 1)`), discharging
     `alpha_kappa_bound`, `alpha_exp_conv`, and `kappa_exp_conv` for any Lipschitz readouts.
4. **`I_d`-Tensored Exterior Window Resolvent (`v1.tex:1014–1060`):**
   - `exterior_window_resolvent_and_tensor_logdet`: combines `WindowResolvent30B.pd_shift_invertible_and_bounds`,
     `combes_thomas_resolvent_decay`, and `tensor_Id_det_and_log_det` for `d`-component tangent fields.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Concrete `SmoothL5Profile1D` & Exact Matching with `smoothL5BumpWeight` -/

/-- Canonical `C^∞` even nonnegative 1D `L/5`-supported bump profile (`SharpO4 §4 p. 34`),
instantiating `SmoothL5Profile1D` from `GroupBlockGeometry30B.smoothBump1D`. -/
public noncomputable def smoothL5Profile1D : SmoothL5Profile1D where
  φ := fun t => smoothBump1D (5 * t)
  smooth := contDiff_smoothBump1D.comp (contDiff_const.mul contDiff_id)
  even := fun t => by
    have h : (5 : ℝ) * (-t) = -(5 * t) := by ring
    rw [h, smoothBump1D_even]
  nonneg := fun t => smoothBump1D_nonneg (5 * t)
  vanish_outside := fun t ht => by
    rw [smoothBump1D_eq_zero_iff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    linarith
  pos_inside := fun t ht => by
    rw [smoothBump1D_pos_iff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    linarith

/-- Exact weight matching: `blockAvgWeight smoothL5Profile1D L` agrees identically with
`GroupBlockGeometry30B.smoothL5BumpWeight L` on `Fin L × Fin L` for every `L ≥ 6`. -/
public theorem blockAvgWeight_smoothL5Profile1D_eq {L : ℕ} (hL : 6 ≤ L) (p : Fin L × Fin L) :
    blockAvgWeight smoothL5Profile1D L p.1.val p.2.val = smoothL5BumpWeight L p := by
  have h1D : ∀ i : Fin L, blockWeight1D smoothL5Profile1D L i.val = smoothL5BumpRaw1D L i := by
    intro i
    unfold blockWeight1D smoothL5Profile1D blockCenterOffset smoothL5BumpRaw1D
    dsimp only
    have hLpos : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    have harg : 5 * (((i.val : ℝ) - ((L : ℝ) - 1) / 2) / (L : ℝ)) =
        ((i.val : ℝ) - ((L : ℝ) - 1) / 2) / ((L : ℝ) / 5) := by field_simp [hLpos]
    rw [harg]
  have hsum_eq :
      (∑ s₁ ∈ Finset.range L, ∑ s₂ ∈ Finset.range L,
        blockWeight1D smoothL5Profile1D L s₁ * blockWeight1D smoothL5Profile1D L s₂) =
      smoothL5BumpZ1D L * smoothL5BumpZ1D L := by
    have hrange : ∀ f : ℕ → ℝ, ∑ s ∈ Finset.range L, f s = ∑ i : Fin L, f i.val := fun f =>
      (Fin.sum_univ_eq_sum_range f L).symm
    rw [hrange]
    simp_rw [hrange, h1D, ← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  unfold blockAvgWeight smoothL5BumpWeight smoothL5BumpWeight1D
  rw [h1D p.1, h1D p.2, hsum_eq]
  ring

/-- Every history kernel `fam.P h` of a `ScalarBlockOperatorFamily prof L` satisfies `SatisfiesAppB5`
with `(fam.m_op, fam.C1, fam.C2)` directly from `fam.P_row_bounds`. -/
public lemma ScalarBlockOperatorFamily.P_satisfiesAppB5 {prof : SmoothL5Profile1D} {L : ℕ}
    (fam : ScalarBlockOperatorFamily prof L) (h : ℕ) :
    SatisfiesAppB5 L fam.m_op fam.C1 fam.C2 (fam.P h) :=
  ⟨(fam.P_row_bounds h).2.1, (fam.P_row_bounds h).2.2⟩

/-! ### 2. Dyadic `L = 2^q` Contraction Selection from `SharpO4ClusterBlockInputs` -/

private lemma exists_pow_two_ge (N : ℕ) : ∃ q : ℕ, 1 ≤ q ∧ N ≤ 2 ^ q := by
  refine ⟨max 1 N, le_max_left _ _, ?_⟩
  have h1 : N ≤ max 1 N := le_max_right _ _
  have h2 : max 1 N < 2 ^ (max 1 N) := Nat.lt_two_pow_self
  omega

/-- Directly from `SharpO4ClusterBlockInputs`, chooses a dyadic block factor `L = 2^q ≥ 16` (`1 ≤ q`)
and a complete history-indexed `ScalarBlockOperatorFamily smoothL5Profile1D L` such that BOTH
the Appendix B linear-substitution contraction constant `C_B / L` AND the history-drift factor
`L⁻¹` are at most any target tolerance `η > 0`! -/
public theorem exists_dyadic_contractive_block_family
    (S4 : SharpO4ClusterBlockInputs) (η : ℝ) (hη : 0 < η) :
    ∃ (L q : ℕ) (C_B : ℝ) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L),
      16 ≤ L ∧ 1 ≤ q ∧ L = 2 ^ q ∧ 0 < C_B ∧
      C_B / (L : ℝ) ≤ η ∧ (L : ℝ)⁻¹ ≤ η ∧
      -- Degree `3..6` contraction (`(B.8)` first bound) for every history `h`
      (∀ (h n : ℕ), 3 ≤ n → n ≤ 6 →
        ∀ (O : LatticeSite) (S_o : Finset LatticeSite)
          (S_r : LatticeSite → Finset (Fin n → LatticeSite))
          (coeff : LatticeSite → (Fin n → LatticeSite) → ℝ) (A_norm : ℝ),
          0 ≤ A_norm →
          (∀ o ∈ S_o, (L : ℤ) * O.1 ≤ o.1 ∧ o.1 < (L : ℤ) * (O.1 + 1) ∧
            (L : ℤ) * O.2 ≤ o.2 ∧ o.2 < (L : ℤ) * (O.2 + 1)) →
          (∀ o ∈ S_o, ∑ r ∈ S_r o, |coeff o r| * pathWeight (fam.m_op / 2) (pathParam r) ≤ A_norm) →
          ∀ (S_z : Finset (Fin n → LatticeSite)),
            ∑ z ∈ S_z,
              |∑ o ∈ S_o, ∑ r ∈ S_r o, coeff o r *
                ∏ i : Fin n, substKerDiff (fam.P h) o (r i) (z i)| *
                pathWeight (fam.m_op / 2) (pathParam (fun i => ((z i).1 - O.1, (z i).2 - O.2))) ≤
              C_B * (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) * A_norm) ∧
      -- Degree `2` compensated quadratic contraction (`(B.8)` second bound) for every history `h`
      (∀ (h : ℕ) (O : LatticeSite) (S_o : Finset LatticeSite)
        (S_rs : LatticeSite → Finset (LatticeSite × LatticeSite))
        (coeff : LatticeSite → LatticeSite × LatticeSite → ℝ) (A2_norm : ℝ),
        0 ≤ A2_norm →
        (∀ o ∈ S_o, (L : ℤ) * O.1 ≤ o.1 ∧ o.1 < (L : ℤ) * (O.1 + 1) ∧
          (L : ℤ) * O.2 ≤ o.2 ∧ o.2 < (L : ℤ) * (O.2 + 1)) →
        (∀ o ∈ S_o, ∑ rs ∈ S_rs o,
          |coeff o rs| *
            (pathWeight (fam.m_op / 2) (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) +
             (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * pathWeight (fam.m_op / 2) 3) ≤ A2_norm) →
        ∀ (S_z : Finset (LatticeSite × LatticeSite)),
          ∑ zz ∈ S_z,
            |∑ o ∈ S_o, ∑ rs ∈ S_rs o, coeff o rs *
              ((1 / 8 : ℝ) * ∑ g : Fin 8,
                  substKerDiff (fam.P h) o (squareSym g rs.1) zz.1 *
                  substKerDiff (fam.P h) o (squareSym g rs.2) zz.2 -
                ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
                  (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D,
                    substKerDiff (fam.P h) o e zz.1 * substKerDiff (fam.P h) o e zz.2)| *
              (pathWeight (fam.m_op / 2) (1 + ((|zz.1.1 - O.1| + |zz.1.2 - O.2| +
                  |zz.2.1 - O.1| + |zz.2.2 - O.2| : ℤ) : ℝ)) +
               (|((zz.1.1 - O.1) * (zz.2.1 - O.1) +
                  (zz.1.2 - O.2) * (zz.2.2 - O.2) : ℤ)| : ℝ) * pathWeight (fam.m_op / 2) 3) ≤
            (C_B / (L : ℝ)) * A2_norm) := by
  rcases S4.sharpO4_scalar_operators smoothL5Profile1D with
    ⟨L₀_op, hL₀_op, m_op, C0, C1, C2, C_M, C_hist, hm_op, hC0, hC1, hC2, hC_M, hC_hist, _, _, _, hfam_all⟩
  rcases S4.sharpO4_appB_linear_substitution m_op C1 C2 (m_op / 2) hm_op hC1 hC2
      (half_pos hm_op) le_rfl with
    ⟨L₀_B, C_B, hL₀_B, hCB_pos, hAppB⟩
  let N_req : ℕ := max (max L₀_op L₀_B) (max (Nat.ceil (C_B / η)) (Nat.ceil (1 / η)))
  obtain ⟨q, hq1, hN_le⟩ := exists_pow_two_ge N_req
  let L : ℕ := 2 ^ q
  have hL_op : L₀_op ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_le
  have hL_B : L₀_B ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_le
  have hL16 : 16 ≤ L := le_trans hL₀_op hL_op
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hCB_div : C_B / (L : ℝ) ≤ η := by
    have h1 : Nat.ceil (C_B / η) ≤ L :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_le
    have h2 : C_B / η ≤ (L : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    rw [div_le_iff₀ hL_pos]
    have h3 := (div_le_iff₀ hη).mp h2
    linarith
  have hinv_le : (L : ℝ)⁻¹ ≤ η := by
    have h1 : Nat.ceil (1 / η) ≤ L :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_le
    have h2 : 1 / η ≤ (L : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    rw [inv_eq_one_div, div_le_iff₀ hL_pos]
    have h3 := (div_le_iff₀ hη).mp h2
    linarith
  rcases hfam_all L hL_op ⟨q, rfl⟩ with ⟨fam, hm_eq, _, hC1_eq, hC2_eq, _, _, _⟩
  refine ⟨L, q, C_B, fam, hL16, hq1, rfl, hCB_pos, hCB_div, hinv_le, ?_, ?_⟩
  · intro h
    have hB5 : SatisfiesAppB5 L m_op C1 C2 (fam.P h) := by
      rw [← hm_eq, ← hC1_eq, ← hC2_eq]
      exact fam.P_satisfiesAppB5 h
    rw [hm_eq]
    exact (hAppB L hL_B (fam.P h) hB5).1
  · intro h
    have hB5 : SatisfiesAppB5 L m_op C1 C2 (fam.P h) := by
      rw [← hm_eq, ← hC1_eq, ← hC2_eq]
      exact fam.P_satisfiesAppB5 h
    rw [hm_eq]
    exact (hAppB L hL_B (fam.P h) hB5).2

/-! ### 3. Lower-Triangular Bulk Canonical Orbit Contraction & Exponential Convergence (`v1.tex:1206–1225`) -/

/-- Weighted diagonal-rescaled `ℓ¹` norm `∑_i w^i |x i|` on `Fin K → ℝ`. -/
def triNorm {K : ℕ} (w : ℝ) (x : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, w ^ i.val * |x i|

/-- Abstract `K`-slot (in `§3`, `K = 7`) lower-triangular bulk canonical step map
`F : ℕ → (Fin K → ℝ) → (Fin K → ℝ)` with strict diagonal contraction `ρ_diag < 1`
(from `C_B / L`), bounded lower-triangular off-diagonal Lipschitz constant `M_tri`, and
exponential `r_hist ^ h` history drift (from `fam.history_diff_bounds` with `r_hist = L⁻¹`). -/
structure LowerTriangularStepData (K : ℕ) where
  F : ℕ → (Fin K → ℝ) → (Fin K → ℝ)
  ρ_diag : ℝ
  hρ_nn : 0 ≤ ρ_diag
  hρ_lt1 : ρ_diag < 1
  M_tri : ℝ
  hM_tri : 0 ≤ M_tri
  C_0 : ℝ
  hC_0 : 0 ≤ C_0
  C_hist : ℝ
  hC_hist : 0 ≤ C_hist
  r_hist : ℝ
  hr_nn : 0 ≤ r_hist
  hr_lt1 : r_hist < 1
  hF_zero : ∀ h (i : Fin K), |F h 0 i| ≤ C_0
  hLip : ∀ h (x y : Fin K → ℝ) (i : Fin K),
    |F h x i - F h y i| ≤
      ρ_diag * |x i - y i| +
        ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < i.val), M_tri * |x j - y j|
  hHist : ∀ h h' (x : Fin K → ℝ) (i : Fin K), h ≤ h' →
    |F h' x i - F h x i| ≤ C_hist * (1 + ∑ j : Fin K, |x j|) * r_hist ^ h

/-- Canonical bulk orbit starting from vanishing initial lists (`orbit 0 = 0`, `orbit (h+1) = F h (orbit h)`). -/
def LowerTriangularStepData.orbit {K : ℕ} (D : LowerTriangularStepData K) : ℕ → (Fin K → ℝ)
  | 0 => 0
  | h + 1 => D.F h (D.orbit h)

/-- Canonical rescaling weight `w ∈ (0, 1]` turning `D.F h` into a strict contraction of rate
`ρ := (1 + D.ρ_diag) / 2 < 1` under `triNorm w`. -/
noncomputable def LowerTriangularStepData.weight {K : ℕ} (D : LowerTriangularStepData K) : ℝ :=
  min 1 ((1 - D.ρ_diag) / (2 * (D.M_tri + 1) * ((K : ℝ) + 1)))

public lemma LowerTriangularStepData.weight_bounds {K : ℕ} (D : LowerTriangularStepData K) :
    0 < D.weight ∧ D.weight ≤ 1 ∧
    D.M_tri * (K : ℝ) * D.weight ≤ (1 - D.ρ_diag) / 2 := by
  have h1m : 0 < 1 - D.ρ_diag := by linarith [D.hρ_lt1]
  have hden : 0 < 2 * (D.M_tri + 1) * ((K : ℝ) + 1) := by
    have := D.hM_tri; positivity
  refine ⟨lt_min zero_lt_one (div_pos h1m hden), min_le_left _ _, ?_⟩
  have hw_le : D.weight ≤ (1 - D.ρ_diag) / (2 * (D.M_tri + 1) * ((K : ℝ) + 1)) := min_le_right _ _
  have hMK_nn : 0 ≤ D.M_tri * (K : ℝ) := mul_nonneg D.hM_tri (Nat.cast_nonneg K)
  have hMK_lt : D.M_tri * (K : ℝ) ≤ (D.M_tri + 1) * ((K : ℝ) + 1) := by
    have := D.hM_tri; have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K; nlinarith
  calc D.M_tri * (K : ℝ) * D.weight
      ≤ D.M_tri * (K : ℝ) * ((1 - D.ρ_diag) / (2 * (D.M_tri + 1) * ((K : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hw_le hMK_nn
    _ ≤ ((D.M_tri + 1) * ((K : ℝ) + 1)) *
          ((1 - D.ρ_diag) / (2 * (D.M_tri + 1) * ((K : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right hMK_lt (div_nonneg h1m.le hden.le)
    _ = (1 - D.ρ_diag) / 2 := by
        have h1 : (D.M_tri + 1) ≠ 0 := by linarith [D.hM_tri]
        have h2 : ((K : ℝ) + 1) ≠ 0 := by positivity
        field_simp [h1, h2]

/-- Exact strict contraction of `D.F h` in `triNorm D.weight` with rate `(1 + D.ρ_diag) / 2 < 1`! -/
public theorem lowerTriangular_weighted_contraction {K : ℕ} (D : LowerTriangularStepData K)
    (h : ℕ) (x y : Fin K → ℝ) :
    triNorm D.weight (D.F h x - D.F h y) ≤
      ((1 + D.ρ_diag) / 2) * triNorm D.weight (x - y) := by
  obtain ⟨hw_pos, hw_le1, hMKw⟩ := D.weight_bounds
  unfold triNorm
  have hstep1 :
      (∑ i : Fin K, D.weight ^ i.val * |(D.F h x - D.F h y) i|) ≤
      ∑ i : Fin K, (D.ρ_diag * (D.weight ^ i.val * |x i - y i|) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < i.val),
          D.M_tri * D.weight ^ i.val * |x j - y j|) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hli := D.hLip h x y i
    have hmul := mul_le_mul_of_nonneg_left hli (pow_nonneg hw_pos.le i.val)
    calc D.weight ^ i.val * |(D.F h x - D.F h y) i|
        = D.weight ^ i.val * |D.F h x i - D.F h y i| := rfl
      _ ≤ D.weight ^ i.val * (D.ρ_diag * |x i - y i| +
            ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < i.val), D.M_tri * |x j - y j|) := hmul
      _ = D.ρ_diag * (D.weight ^ i.val * |x i - y i|) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < i.val),
              D.M_tri * D.weight ^ i.val * |x j - y j| := by
            rw [mul_add, Finset.mul_sum]
            congr 1; ring
            refine Finset.sum_congr rfl fun j _ => by ring
  have hswap :
      (∑ i : Fin K, ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < i.val),
        D.M_tri * D.weight ^ i.val * |x j - y j|) ≤
      (D.M_tri * (K : ℝ) * D.weight) * ∑ j : Fin K, D.weight ^ j.val * |x j - y j| := by
    have heq_ite :
        (∑ i : Fin K, ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < i.val),
          D.M_tri * D.weight ^ i.val * |x j - y j|) =
        ∑ j : Fin K, ∑ i : Fin K,
          if j.val < i.val then D.M_tri * D.weight ^ i.val * |x j - y j| else 0 := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [heq_ite, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc (∑ i : Fin K, if j.val < i.val then D.M_tri * D.weight ^ i.val * |x j - y j| else 0)
        ≤ ∑ _i : Fin K, D.M_tri * D.weight ^ (j.val + 1) * |x j - y j| := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with hji
          · have hpow : D.weight ^ i.val ≤ D.weight ^ (j.val + 1) :=
              pow_le_pow_of_le_one hw_pos.le hw_le1 hji
            have hnn : 0 ≤ D.M_tri * |x j - y j| := mul_nonneg D.hM_tri (abs_nonneg _)
            calc D.M_tri * D.weight ^ i.val * |x j - y j|
                = (D.M_tri * |x j - y j|) * D.weight ^ i.val := by ring
              _ ≤ (D.M_tri * |x j - y j|) * D.weight ^ (j.val + 1) :=
                  mul_le_mul_of_nonneg_left hpow hnn
              _ = D.M_tri * D.weight ^ (j.val + 1) * |x j - y j| := by ring
          · exact mul_nonneg (mul_nonneg D.hM_tri (pow_nonneg hw_pos.le _)) (abs_nonneg _)
      _ = (K : ℝ) * (D.M_tri * D.weight ^ (j.val + 1) * |x j - y j|) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = D.M_tri * (K : ℝ) * D.weight * (D.weight ^ j.val * |x j - y j|) := by
          rw [pow_succ]; ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep1
  have hsum_nn : 0 ≤ ∑ j : Fin K, D.weight ^ j.val * |x j - y j| :=
    Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hw_pos.le _) (abs_nonneg _)
  have hcomb :
      D.ρ_diag * (∑ i : Fin K, D.weight ^ i.val * |x i - y i|) +
        (D.M_tri * (K : ℝ) * D.weight) * (∑ j : Fin K, D.weight ^ j.val * |x j - y j|) ≤
      ((1 + D.ρ_diag) / 2) * ∑ i : Fin K, D.weight ^ i.val * |(x - y) i| := by
    have hcoeff : D.ρ_diag + D.M_tri * (K : ℝ) * D.weight ≤ (1 + D.ρ_diag) / 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_right hcoeff hsum_nn
    simpa [add_mul] using h1
  linarith

/-- Exact uniform boundedness AND exponential convergence of the lower-triangular bulk canonical
orbit `D.orbit` (`v1.tex:1206–1225`): proves `∃ R_max ≥ 0, ∀ h, triNorm D.weight (D.orbit h) ≤ R_max`,
and `∃ x_lim, ∃ Cconv ≥ 0, ∃ ρ_conv ∈ [0, 1), ∀ h i, |D.orbit h i - x_lim i| ≤ Cconv * ρ_conv ^ h`! -/
public theorem lowerTriangular_orbit_bounded_and_exp_conv {K : ℕ} (D : LowerTriangularStepData K) :
    ∃ (R_max : ℝ) (x_lim : Fin K → ℝ) (Cconv ρ_conv : ℝ),
      0 ≤ R_max ∧ 0 ≤ Cconv ∧ 0 ≤ ρ_conv ∧ ρ_conv < 1 ∧
      (∀ h : ℕ, ∑ i : Fin K, |D.orbit h i| ≤ R_max) ∧
      (∀ h : ℕ, ∀ i : Fin K, |D.orbit h i - x_lim i| ≤ Cconv * ρ_conv ^ h) := by
  obtain ⟨hw_pos, hw_le1, _⟩ := D.weight_bounds
  let ρ : ℝ := (1 + D.ρ_diag) / 2
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; linarith [D.hρ_nn]
  have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith [D.hρ_lt1]
  have h1mρ_pos : 0 < 1 - ρ := by linarith
  -- Uniform bound on `triNorm D.weight (D.F h 0)`
  have hF0_norm : ∀ h : ℕ, triNorm D.weight (D.F h 0) ≤ (K : ℝ) * D.C_0 := by
    intro h
    unfold triNorm
    calc (∑ i : Fin K, D.weight ^ i.val * |D.F h 0 i|)
        ≤ ∑ _i : Fin K, D.C_0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hp1 : D.weight ^ i.val ≤ 1 := pow_le_one₀ hw_pos.le hw_le1
          calc D.weight ^ i.val * |D.F h 0 i| ≤ 1 * D.C_0 :=
                mul_le_mul hp1 (D.hF_zero h i) (abs_nonneg _) zero_le_one
            _ = D.C_0 := one_mul _
      _ = (K : ℝ) * D.C_0 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Triangle inequality for `triNorm`
  have htri_add : ∀ a b : Fin K → ℝ, triNorm D.weight (a + b) ≤ triNorm D.weight a + triNorm D.weight b := by
    intro a b; unfold triNorm; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := abs_add_le (a i) (b i)
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hw_pos.le i.val)
    simpa [mul_add] using h2
  -- Step 1: Uniform bound on `triNorm D.weight (D.orbit h)`
  let R_w : ℝ := ((K : ℝ) * D.C_0) / (1 - ρ)
  have hRw_nn : 0 ≤ R_w := div_nonneg (mul_nonneg (Nat.cast_nonneg K) D.hC_0) h1mρ_pos.le
  have horb_w : ∀ h : ℕ, triNorm D.weight (D.orbit h) ≤ R_w := by
    intro h
    induction h with
    | zero =>
      change triNorm D.weight 0 ≤ R_w
      unfold triNorm; simp [hRw_nn]
    | succ h ih =>
      change triNorm D.weight (D.F h (D.orbit h)) ≤ R_w
      have hsplit : D.F h (D.orbit h) = (D.F h (D.orbit h) - D.F h 0) + D.F h 0 := by abel
      rw [hsplit]
      have h1 := htri_add (D.F h (D.orbit h) - D.F h 0) (D.F h 0)
      have h2 : triNorm D.weight (D.F h (D.orbit h) - D.F h 0) ≤ ρ * triNorm D.weight (D.orbit h) := by
        simpa only [sub_zero] using lowerTriangular_weighted_contraction D h (D.orbit h) 0
      have h3 := hF0_norm h
      have hρ_eq : ρ * R_w + (K : ℝ) * D.C_0 = R_w := by
        dsimp only [R_w]; field_simp [h1mρ_pos.ne']; ring
      have h4 : ρ * triNorm D.weight (D.orbit h) ≤ ρ * R_w :=
        mul_le_mul_of_nonneg_left ih hρ_nn
      linarith
  -- Convert `triNorm D.weight` bound to unweighted `ℓ¹` bound
  have hwk_pos : 0 < D.weight ^ K := pow_pos hw_pos K
  have h_l1_le : ∀ x : Fin K → ℝ, ∑ i : Fin K, |x i| ≤ (D.weight ^ K)⁻¹ * triNorm D.weight x := by
    intro x
    rw [le_inv_mul_iff₀ hwk_pos, Finset.mul_sum]
    unfold triNorm
    refine Finset.sum_le_sum fun i _ => ?_
    have hp : D.weight ^ K ≤ D.weight ^ i.val := pow_le_pow_of_le_one hw_pos.le hw_le1 i.isLt.le
    exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
  let R_max : ℝ := (D.weight ^ K)⁻¹ * R_w
  have hRmax_nn : 0 ≤ R_max := mul_nonneg (inv_nonneg.mpr hwk_pos.le) hRw_nn
  have horb_l1 : ∀ h : ℕ, ∑ i : Fin K, |D.orbit h i| ≤ R_max := fun h =>
    (h_l1_le (D.orbit h)).trans (mul_le_mul_of_nonneg_left (horb_w h) (inv_nonneg.mpr hwk_pos.le))
  -- Step 2: Exponential decay of step differences `d h := triNorm D.weight (D.orbit (h + 1) - D.orbit h)`
  let q₀ : ℝ := max ρ D.r_hist
  have hq₀_nn : 0 ≤ q₀ := le_trans hρ_nn (le_max_left _ _)
  have hq₀_lt1 : q₀ < 1 := max_lt hρ_lt1 D.hr_lt1
  let ρ_conv : ℝ := (1 + q₀) / 2
  have hρc_nn : 0 ≤ ρ_conv := by dsimp only [ρ_conv]; linarith
  have hρc_lt1 : ρ_conv < 1 := by dsimp only [ρ_conv]; linarith
  have hρ_lt_ρc : ρ < ρ_conv := by
    have : ρ ≤ q₀ := le_max_left _ _
    dsimp only [ρ_conv]; linarith
  have hr_le_ρc : D.r_hist ≤ ρ_conv := by
    have : D.r_hist ≤ q₀ := le_max_right _ _
    dsimp only [ρ_conv]; linarith
  let D_hist : ℝ := (K : ℝ) * D.C_hist * (1 + R_max)
  have hDhist_nn : 0 ≤ D_hist := by
    have := D.hC_hist; positivity
  let A_step : ℝ := max (triNorm D.weight (D.orbit 1 - D.orbit 0)) (D_hist / (ρ_conv - ρ))
  have hA_nn : 0 ≤ A_step := le_trans (div_nonneg hDhist_nn (by linarith)) (le_max_right _ _)
  have hstep_dec : ∀ h : ℕ, triNorm D.weight (D.orbit (h + 1) - D.orbit h) ≤ A_step * ρ_conv ^ h := by
    intro h
    induction h with
    | zero =>
      rw [pow_zero, mul_one]; exact le_max_left _ _
    | succ h ih =>
      change triNorm D.weight (D.F (h + 1) (D.orbit (h + 1)) - D.F h (D.orbit h)) ≤
        A_step * ρ_conv ^ (h + 1)
      have hsplit : D.F (h + 1) (D.orbit (h + 1)) - D.F h (D.orbit h) =
          (D.F (h + 1) (D.orbit (h + 1)) - D.F (h + 1) (D.orbit h)) +
          (D.F (h + 1) (D.orbit h) - D.F h (D.orbit h)) := by abel
      rw [hsplit]
      have h1 := htri_add (D.F (h + 1) (D.orbit (h + 1)) - D.F (h + 1) (D.orbit h))
        (D.F (h + 1) (D.orbit h) - D.F h (D.orbit h))
      have h2 : triNorm D.weight (D.F (h + 1) (D.orbit (h + 1)) - D.F (h + 1) (D.orbit h)) ≤
          ρ * triNorm D.weight (D.orbit (h + 1) - D.orbit h) :=
        lowerTriangular_weighted_contraction D (h + 1) (D.orbit (h + 1)) (D.orbit h)
      have h3 : triNorm D.weight (D.F (h + 1) (D.orbit h) - D.F h (D.orbit h)) ≤
          D_hist * D.r_hist ^ h := by
        unfold triNorm
        calc (∑ i : Fin K, D.weight ^ i.val * |D.F (h + 1) (D.orbit h) i - D.F h (D.orbit h) i|)
            ≤ ∑ _i : Fin K, D.C_hist * (1 + R_max) * D.r_hist ^ h := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hp1 : D.weight ^ i.val ≤ 1 := pow_le_one₀ hw_pos.le hw_le1
              have hhi := D.hHist h (h + 1) (D.orbit h) i (Nat.le_succ h)
              have hr_pow_nn : 0 ≤ D.r_hist ^ h := pow_nonneg D.hr_nn h
              have hle1 : D.C_hist * (1 + ∑ j : Fin K, |D.orbit h j|) * D.r_hist ^ h ≤
                  D.C_hist * (1 + R_max) * D.r_hist ^ h :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (by linarith [horb_l1 h]) D.hC_hist) hr_pow_nn
              calc D.weight ^ i.val * |D.F (h + 1) (D.orbit h) i - D.F h (D.orbit h) i|
                  ≤ 1 * (D.C_hist * (1 + R_max) * D.r_hist ^ h) :=
                    mul_le_mul hp1 (hhi.trans hle1) (abs_nonneg _) zero_le_one
                _ = D.C_hist * (1 + R_max) * D.r_hist ^ h := one_mul _
          _ = D_hist * D.r_hist ^ h := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp only [D_hist]; ring
      have hr_pow_le : D.r_hist ^ h ≤ ρ_conv ^ h := pow_le_pow_left₀ D.hr_nn hr_le_ρc h
      have h3' : triNorm D.weight (D.F (h + 1) (D.orbit h) - D.F h (D.orbit h)) ≤
          D_hist * ρ_conv ^ h := h3.trans (mul_le_mul_of_nonneg_left hr_pow_le hDhist_nn)
      have hD_le : D_hist ≤ A_step * (ρ_conv - ρ) :=
        (div_le_iff₀ (by linarith)).mp (le_max_right _ _)
      have hcomb : ρ * (A_step * ρ_conv ^ h) + D_hist * ρ_conv ^ h ≤ A_step * ρ_conv ^ (h + 1) := by
        rw [pow_succ]
        have hpow_nn : 0 ≤ ρ_conv ^ h := pow_nonneg hρc_nn h
        nlinarith
      have h2' : ρ * triNorm D.weight (D.orbit (h + 1) - D.orbit h) ≤ ρ * (A_step * ρ_conv ^ h) :=
        mul_le_mul_of_nonneg_left ih hρ_nn
      linarith
  -- Step 3: Coordinatewise Cauchy sequence → limit `x_lim` with exact geometric tail bound
  let A_coord : ℝ := (D.weight ^ K)⁻¹ * A_step
  have hA_coord_nn : 0 ≤ A_coord := mul_nonneg (inv_nonneg.mpr hwk_pos.le) hA_nn
  have hcoord_step : ∀ (i : Fin K) (h : ℕ), dist (D.orbit h i) (D.orbit (h + 1) i) ≤ A_coord * ρ_conv ^ h := by
    intro i h
    rw [Real.dist_eq, abs_sub_comm]
    have h1 : |D.orbit (h + 1) i - D.orbit h i| ≤ ∑ j : Fin K, |(D.orbit (h + 1) - D.orbit h) j| :=
      Finset.single_le_sum (f := fun j : Fin K => |(D.orbit (h + 1) - D.orbit h) j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := h_l1_le (D.orbit (h + 1) - D.orbit h)
    have h3 := mul_le_mul_of_nonneg_left (hstep_dec h) (inv_nonneg.mpr hwk_pos.le)
    calc |D.orbit (h + 1) i - D.orbit h i|
        ≤ (D.weight ^ K)⁻¹ * triNorm D.weight (D.orbit (h + 1) - D.orbit h) := h1.trans h2
      _ ≤ (D.weight ^ K)⁻¹ * (A_step * ρ_conv ^ h) := h3
      _ = A_coord * ρ_conv ^ h := by dsimp only [A_coord]; ring
  have hlim_ex : ∀ i : Fin K, ∃ l : ℝ,
      Filter.Tendsto (fun h => D.orbit h i) Filter.atTop (nhds l) := fun i =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric ρ_conv A_coord hρc_lt1 (hcoord_step i))
  choose x_lim hx_lim using hlim_ex
  let Cconv : ℝ := A_coord / (1 - ρ_conv)
  have hCconv_nn : 0 ≤ Cconv := div_nonneg hA_coord_nn (by linarith)
  refine ⟨R_max, x_lim, Cconv, ρ_conv, hRmax_nn, hCconv_nn, hρc_nn, hρc_lt1, horb_l1, ?_⟩
  intro h i
  have hbd := dist_le_of_le_geometric_of_tendsto ρ_conv A_coord hρc_lt1 (hcoord_step i) (hx_lim i) h
  rw [Real.dist_eq] at hbd
  calc |D.orbit h i - x_lim i| ≤ A_coord * ρ_conv ^ h / (1 - ρ_conv) := hbd
    _ = Cconv * ρ_conv ^ h := by dsimp only [Cconv]; ring

/-- Direct deduction of `BlockClosureExternalInputs`-format uniform bounds and exponential
convergence for any two Lipschitz bulk readouts `(α_h, κ_h)` of a `LowerTriangularStepData K`
orbit (`v1.tex:1206–1225`). -/
public theorem bulk_alpha_kappa_exp_conv_of_triangular {K : ℕ} (D : LowerTriangularStepData K)
    (readAlpha readKappa : (Fin K → ℝ) → ℝ)
    (L_read : ℝ) (hL_read : 0 ≤ L_read)
    (hLip_α : ∀ x y, |readAlpha x - readAlpha y| ≤ L_read * ∑ i : Fin K, |x i - y i|)
    (hLip_κ : ∀ x y, |readKappa x - readKappa y| ≤ L_read * ∑ i : Fin K, |x i - y i|) :
    let alpha : ℕ → ℝ := fun h => readAlpha (D.orbit h)
    let kappa_seq : ℕ → ℝ := fun h => readKappa (D.orbit h)
    ∃ (CL alpha_lim kappa_lim Cconv ρ_conv : ℝ),
      0 < CL ∧ 0 ≤ Cconv ∧ 0 ≤ ρ_conv ∧ ρ_conv < 1 ∧
      (∀ h, |alpha h| + |kappa_seq h| ≤ CL) ∧
      (∀ h, |alpha h - alpha_lim| ≤ Cconv * ρ_conv ^ h) ∧
      (∀ h, |kappa_seq h - kappa_lim| ≤ Cconv * ρ_conv ^ h) := by
  obtain ⟨R_max, x_lim, C_orb, ρ_conv, hRmax_nn, hCorb_nn, hρ_nn, hρ_lt1, horb_l1, horb_conv⟩ :=
    lowerTriangular_orbit_bounded_and_exp_conv D
  let CL : ℝ := |readAlpha 0| + |readKappa 0| + 2 * L_read * R_max + 1
  have hCL_pos : 0 < CL := by dsimp only [CL]; positivity
  let Cconv : ℝ := L_read * (K : ℝ) * C_orb
  have hCconv_nn : 0 ≤ Cconv := by positivity
  refine ⟨CL, readAlpha x_lim, readKappa x_lim, Cconv, ρ_conv, hCL_pos, hCconv_nn, hρ_nn, hρ_lt1,
    ?_, ?_, ?_⟩
  · intro h
    have hα : |readAlpha (D.orbit h)| ≤ |readAlpha 0| + L_read * R_max := by
      have h1 := hLip_α (D.orbit h) 0
      simp only [Pi.zero_apply, sub_zero] at h1
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left (horb_l1 h) hL_read)
      have h3 := abs_sub_abs_le_abs_sub (readAlpha (D.orbit h)) (readAlpha 0)
      linarith
    have hκ : |readKappa (D.orbit h)| ≤ |readKappa 0| + L_read * R_max := by
      have h1 := hLip_κ (D.orbit h) 0
      simp only [Pi.zero_apply, sub_zero] at h1
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left (horb_l1 h) hL_read)
      have h3 := abs_sub_abs_le_abs_sub (readKappa (D.orbit h)) (readKappa 0)
      linarith
    dsimp only [CL]; linarith
  · intro h
    have h1 := hLip_α (D.orbit h) x_lim
    have h2 : ∑ i : Fin K, |D.orbit h i - x_lim i| ≤ (K : ℝ) * (C_orb * ρ_conv ^ h) := by
      calc ∑ i : Fin K, |D.orbit h i - x_lim i|
          ≤ ∑ _i : Fin K, C_orb * ρ_conv ^ h := Finset.sum_le_sum fun i _ => horb_conv h i
        _ = (K : ℝ) * (C_orb * ρ_conv ^ h) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc |readAlpha (D.orbit h) - readAlpha x_lim|
        ≤ L_read * ((K : ℝ) * (C_orb * ρ_conv ^ h)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hL_read)
      _ = Cconv * ρ_conv ^ h := by dsimp only [Cconv]; ring
  · intro h
    have h1 := hLip_κ (D.orbit h) x_lim
    have h2 : ∑ i : Fin K, |D.orbit h i - x_lim i| ≤ (K : ℝ) * (C_orb * ρ_conv ^ h) := by
      calc ∑ i : Fin K, |D.orbit h i - x_lim i|
          ≤ ∑ _i : Fin K, C_orb * ρ_conv ^ h := Finset.sum_le_sum fun i _ => horb_conv h i
        _ = (K : ℝ) * (C_orb * ρ_conv ^ h) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc |readKappa (D.orbit h) - readKappa x_lim|
        ≤ L_read * ((K : ℝ) * (C_orb * ρ_conv ^ h)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hL_read)
      _ = Cconv * ρ_conv ^ h := by dsimp only [Cconv]; ring

/-! ### 4. `I_d`-Tensored Exterior Window Resolvent & `-d/2` Log-Det Multiplicity (`v1.tex:1014–1060`) -/

/-- Combines exterior block Poincaré (`c_L I ≤ A_Ω ≤ C_L I`), `WindowResolvent30B.combes_thomas_resolvent_decay`,
and `WindowResolvent30B.tensor_Id_det_and_log_det` for `d`-component tangent fields (`d = M.dim`):
gives uniform `(c_L + u)⁻¹` inverse norm, exponential Combes–Thomas decay, and exact `-(d/2) log det`
multiplicity under tensoring with `I_d`! -/
public theorem exterior_window_resolvent_and_tensor_logdet
    {N : ℕ} (d : ℕ)
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian)
    (c_L u : ℝ) (hc_pos : 0 < c_L) (hu : 0 ≤ u)
    (hlo : ∀ v : Fin N → ℝ, c_L * (∑ x : Fin N, v x ^ 2) ≤ dotProduct v (A *ᵥ v))
    (dist : Fin N → Fin N → ℝ) (hdist_self : ∀ x, dist x x = 0)
    (hdist_symm : ∀ x y, dist x y = dist y x)
    (hdist_tri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (α : ℝ) (hα : 0 ≤ α)
    (hschur : ∀ y : Fin N, ∑ z : Fin N, |A y z| * (Real.exp (α * dist y z) - 1) ≤ c_L / 2) :
    let Au := A + u • (1 : Matrix (Fin N) (Fin N) ℝ)
    let Gu := Au⁻¹
    (∀ x y : Fin N, |Gu x y| ≤ (2 / (c_L + u)) * Real.exp (-α * dist x y)) ∧
    0 < A.det ∧
    0 < (tensorIdMat A d).det ∧
    (-(1 / 2 : ℝ)) * Real.log (tensorIdMat A d).det =
      (-(d : ℝ) / 2) * Real.log A.det := by
  intro Au Gu
  have hCT : ∀ x y : Fin N, |Gu x y| ≤ (2 / (c_L + u)) * Real.exp (-α * dist x y) :=
    fun x y => combes_thomas_resolvent_decay A hA c_L hc_pos hlo dist hdist_self hdist_symm
      hdist_tri α hα hschur u hu x y
  have hdet_pos : 0 < A.det := (gaussZ_exact_formula A hA c_L hc_pos hlo).1
  have htens := tensor_Id_det_and_log_det A d
  refine ⟨hCT, hdet_pos, ?_, ?_⟩
  · rw [htens.1]; exact pow_pos hdet_pos d
  · rw [htens.2]; ring

end PCMMassGap
