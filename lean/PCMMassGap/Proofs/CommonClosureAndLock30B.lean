-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.CoeffListOrbitAndBlockStep30B
public import PCMMassGap.Proofs.PrintedMandatoryCover30B
public import PCMMassGap.Proofs.BlockMeanReserveAndHistory30B
public import PCMMassGap.Proofs.OneStepRenewalClosure30B
public import PCMMassGap.Proofs.FullCoeffSpace30B

/-!
# Spin-Support Overlap Equivalence, Full KP Primitive+Path `η`, Common `(L, P, H₀)` Closure
& Recurrence-Locked Period-Uniform Trajectory Pushforward

Closes four cross-module composition and locking bridges for Sections 3 and 4 (`v1.tex §§3–4`):

1. **Exact Spin-Support Overlap Equivalence & Self-Connected Component Inventories:**
   - Proves `zmodDist_split_step` and `torusSiteDist_midpoint_of_le_two_mul` (splitting any
     shortest torus path of length `≤ 2 R` into two halves of length `≤ R`).
   - Proves `spinSupp_overlap_iff_endpointMinDist_le`:
     `¬Disjoint (paddedSpinSupp R_pad C₁) (paddedSpinSupp R_pad C₂) ↔ ∃ f₁ ∈ C₁, ∃ f₂ ∈ C₂, endpointMinDist m f₁ f₂ ≤ 2 * R_pad`,
     linking the site-support disjointness in `printedH0_is_mandatory_cover` directly to the
     finite graph adjacency in `printedH0_spin_site_hit_sum_le_exp_neg_quarter`.
   - Proves `paddedComp_self_connected`: every component `C ∈ paddedComponents Bad D` satisfies
     `IsConnectedFinset (fun a b => endpointMinDist m a b ≤ D) C` inside its OWN inventory `C`.
2. **Full KP `η` Closure Including the `v1.tex:1146` Path Sum (`kp_primitive_and_path_eta_closure`):**
   - Combines `kp_primitive_eta_closure` (at `2 * C_L`, costing `< 1/8` across all 4 primitive
     majorants) with `appD_weighted_eighth_path_sum_small` (at exponent `D + 1` and tolerance
     `1 / (8 * C_L)`, absorbing the parent `M²` factor into `M^{r + 2}`), yielding
     `C_L * M² * (η_reg + η_old + comp_sum + η_fail + path_sum) < 1 / 4`.
3. **Exposed Non-`L`-Dependent `L₀` & Single Common `P = max 2 (2 D + 1)` Closure
   (`common_P_and_L_closure_30B`):**
   - Chooses the dyadic blocking factor `L = 2^q` FIRST from `(C_sub, C_mask, c_seed)` alone
     (independent of `γ(L)` and all `L`-dependent constants), fixes ONE common exponent
     `P = max 2 (2 D + 1)` (satisfying both `D + 1 ≤ P` and `2 D + 1 ≤ P`), and then produces ONE
     common threshold `H₀ ≥ max 8 (γ + 8)` (`exp(2 P) < H₀`) where ALL SEVEN smallness,
     renewal, KP, score-absorption, reserve, and spin-site-hit inequalities hold simultaneously.
4. **Recurrence-Locked Period-Uniform Trajectory Family (`RecurrenceLockedBlockFamily`):**
   - Replaces free intermediate couplings `bRem` with the EXACT forward recurrence
     `b_0 = β`, `b_{k+1} = b_k + α_k + κ_k / b_k + Δ_k(H_{N - k}, b_k)` and a SINGLE
     period-independent `oneStepBlockKernel` across all admitted periods `m`, eliminating
     arbitrary interior coupling freedom and proving exact `N`-step density pushforward +
     Corollary 3.2 terminal density bounds along the recurrence-locked trajectory!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open MeasureTheory ProbabilityTheory Classical

/-! ### 1. Exact Spin-Support Overlap Equivalence & Self-Connected Component Inventories -/

/-- Exact 1D shortest-path splitting on `ZMod m`: for any `a, b : ZMod m` and `k ≤ zmodDist m a b`,
there exists `c : ZMod m` with `zmodDist m c a ≤ k` and `zmodDist m c b ≤ zmodDist m a b - k`. -/
public lemma zmodDist_split_step (m : ℕ) [NeZero m] (a b : ZMod m) (k : ℕ)
    (hk : k ≤ zmodDist m a b) :
    ∃ c : ZMod m, zmodDist m c a ≤ k ∧ zmodDist m c b ≤ zmodDist m a b - k := by
  unfold zmodDist at hk ⊢
  rcases min_cases (a - b).val (b - a).val with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin] at hk ⊢
    refine ⟨a - (k : ZMod m), ?_, ?_⟩
    · have h1 : a - (a - (k : ZMod m)) = (k : ZMod m) := by ring
      have hval : ((k : ZMod m)).val ≤ k := by rw [ZMod.val_natCast]; exact Nat.mod_le k m
      exact (min_le_right _ _).trans (by rw [h1]; exact hval)
    · have h2 : a - (k : ZMod m) - b = (((a - b).val - k : ℕ) : ZMod m) := by
        rw [Nat.cast_sub hk, ZMod.natCast_zmod_val]; ring
      have hval : ((((a - b).val - k : ℕ) : ZMod m)).val ≤ (a - b).val - k := by
        rw [ZMod.val_natCast]; exact Nat.mod_le _ m
      exact (min_le_left _ _).trans (by rw [h2]; exact hval)
  · rw [hmin] at hk ⊢
    refine ⟨a + (k : ZMod m), ?_, ?_⟩
    · have h1 : a + (k : ZMod m) - a = (k : ZMod m) := by ring
      have hval : ((k : ZMod m)).val ≤ k := by rw [ZMod.val_natCast]; exact Nat.mod_le k m
      exact (min_le_left _ _).trans (by rw [h1]; exact hval)
    · have h2 : b - (a + (k : ZMod m)) = (((b - a).val - k : ℕ) : ZMod m) := by
        rw [Nat.cast_sub hk, ZMod.natCast_zmod_val]; ring
      have hval : ((((b - a).val - k : ℕ) : ZMod m)).val ≤ (b - a).val - k := by
        rw [ZMod.val_natCast]; exact Nat.mod_le _ m
      exact (min_le_right _ _).trans (by rw [h2]; exact hval)

/-- Exact 2D shortest-path midpoint on the `m × m` torus: whenever `torusSiteDist m u v ≤ 2 * R`,
there exists a torus site `z : TorusSite m` within distance `≤ R` of BOTH `u` and `v`. -/
public lemma torusSiteDist_midpoint_of_le_two_mul (m : ℕ) [NeZero m]
    (u v : TorusSite m) (R : ℕ) (h : torusSiteDist m u v ≤ 2 * R) :
    ∃ z : TorusSite m, torusSiteDist m z u ≤ R ∧ torusSiteDist m z v ≤ R := by
  unfold torusSiteDist at h ⊢
  by_cases h1 : zmodDist m u.1 v.1 ≤ R
  · let k₂ : ℕ := min (zmodDist m u.2 v.2) (R - zmodDist m u.1 v.1)
    obtain ⟨z₂, hz₂u, hz₂v⟩ := zmodDist_split_step m u.2 v.2 k₂ (min_le_left _ _)
    refine ⟨(v.1, z₂), ?_, ?_⟩
    · have hsym : zmodDist m v.1 u.1 = zmodDist m u.1 v.1 := zmodDist_symm m v.1 u.1
      have hk2_le : k₂ ≤ R - zmodDist m u.1 v.1 := min_le_right _ _
      dsimp only; rw [hsym]; omega
    · dsimp only; rw [zmodDist_self]
      have hk2_cases : k₂ = zmodDist m u.2 v.2 ∨ k₂ = R - zmodDist m u.1 v.1 := min_choice _ _
      rcases hk2_cases with hk2 | hk2 <;> omega
  · have hR_le : R ≤ zmodDist m u.1 v.1 := by omega
    obtain ⟨z₁, hz₁u, hz₁v⟩ := zmodDist_split_step m u.1 v.1 R hR_le
    refine ⟨(z₁, u.2), ?_, ?_⟩
    · dsimp only; rw [zmodDist_self]; omega
    · dsimp only; omega

/-- **Exact equivalence between spin-site support overlap and `endpointMinDist ≤ 2 * R_pad`:**
two bond inventories `C₁, C₂ : Finset (TorusBond m)` have overlapping complete spin-site supports
`paddedSpinSupp R_pad C₁` and `paddedSpinSupp R_pad C₂` IF AND ONLY IF there exist `f₁ ∈ C₁` and
`f₂ ∈ C₂` with `endpointMinDist m f₁ f₂ ≤ 2 * R_pad`! -/
public theorem spinSupp_overlap_iff_endpointMinDist_le (m : ℕ) [NeZero m]
    (R_pad : ℕ) (C₁ C₂ : Finset (TorusBond m)) :
    ¬Disjoint (paddedSpinSupp R_pad C₁) (paddedSpinSupp R_pad C₂) ↔
      ∃ f₁ ∈ C₁, ∃ f₂ ∈ C₂, endpointMinDist m f₁ f₂ ≤ 2 * R_pad := by
  rw [Finset.not_disjoint_iff]
  constructor
  · rintro ⟨x, hx₁, hx₂⟩
    rcases (Finset.mem_filter.mp hx₁).2 with ⟨f₁, hf₁, hd₁⟩
    rcases (Finset.mem_filter.mp hx₂).2 with ⟨f₂, hf₂, hd₂⟩
    refine ⟨f₁, hf₁, f₂, hf₂, ?_⟩
    unfold endpointMinDist
    rcases hd₁ with h1a | h1b <;> rcases hd₂ with h2a | h2b
    · have := torusSiteDist_triangle m (bondEnd1 f₁) x (bondEnd1 f₂)
      rw [torusSiteDist_symm m (bondEnd1 f₁) x] at this; omega
    · have := torusSiteDist_triangle m (bondEnd1 f₁) x (bondEnd2 f₂)
      rw [torusSiteDist_symm m (bondEnd1 f₁) x] at this; omega
    · have := torusSiteDist_triangle m (bondEnd2 f₁) x (bondEnd1 f₂)
      rw [torusSiteDist_symm m (bondEnd2 f₁) x] at this; omega
    · have := torusSiteDist_triangle m (bondEnd2 f₁) x (bondEnd2 f₂)
      rw [torusSiteDist_symm m (bondEnd2 f₁) x] at this; omega
  · rintro ⟨f₁, hf₁, f₂, hf₂, hdist⟩
    unfold endpointMinDist at hdist
    have hcases :
        torusSiteDist m (bondEnd1 f₁) (bondEnd1 f₂) ≤ 2 * R_pad ∨
        torusSiteDist m (bondEnd1 f₁) (bondEnd2 f₂) ≤ 2 * R_pad ∨
        torusSiteDist m (bondEnd2 f₁) (bondEnd1 f₂) ≤ 2 * R_pad ∨
        torusSiteDist m (bondEnd2 f₁) (bondEnd2 f₂) ≤ 2 * R_pad := by omega
    rcases hcases with h11 | h12 | h21 | h22
    · obtain ⟨z, hz1, hz2⟩ := torusSiteDist_midpoint_of_le_two_mul m _ _ R_pad h11
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, f₁, hf₁, Or.inl hz1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, f₂, hf₂, Or.inl hz2⟩⟩
    · obtain ⟨z, hz1, hz2⟩ := torusSiteDist_midpoint_of_le_two_mul m _ _ R_pad h12
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, f₁, hf₁, Or.inl hz1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, f₂, hf₂, Or.inr hz2⟩⟩
    · obtain ⟨z, hz1, hz2⟩ := torusSiteDist_midpoint_of_le_two_mul m _ _ R_pad h21
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, f₁, hf₁, Or.inr hz1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, f₂, hf₂, Or.inl hz2⟩⟩
    · obtain ⟨z, hz1, hz2⟩ := torusSiteDist_midpoint_of_le_two_mul m _ _ R_pad h22
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, f₁, hf₁, Or.inr hz1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, f₂, hf₂, Or.inr hz2⟩⟩

/-- **Self-contained inventory connectivity of padded components:**
every component `C ∈ paddedComponents Bad D` is connected INSIDE `C` itself under
`fun a b => endpointMinDist m a b ≤ D` (proving `IsConnectedFinset` directly from
`paddedComponents`, matching `printedH0_spin_site_hit_sum_le_exp_neg_quarter`)! -/
public theorem paddedComp_self_connected {m : ℕ} (Bad : Finset (TorusBond m)) (D : ℕ)
    {C : Finset (TorusBond m)} (hC : C ∈ paddedComponents Bad D) :
    IsConnectedFinset (fun a b => endpointMinDist m a b ≤ D) C := by
  rcases Finset.mem_image.mp hC with ⟨seed, _, rfl⟩
  intro u hu v hv
  have hsu : paddedReachable Bad D seed u := (Finset.mem_filter.mp hu).2
  have hsv : paddedReachable Bad D seed v := (Finset.mem_filter.mp hv).2
  have huv : paddedReachable Bad D u v :=
    paddedReachable_trans Bad D (paddedReachable_symm Bad D hsu) hsv
  have hlift : ∀ {x y : TorusBond m}, x ∈ paddedComp Bad D seed →
      paddedReachable Bad D x y →
      Relation.ReflTransGen
        (fun a b => a ∈ paddedComp Bad D seed ∧ b ∈ paddedComp Bad D seed ∧
          endpointMinDist m a b ≤ D) x y := by
    intro x y hx hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hxb hstep ih =>
      rcases hstep with ⟨hb_bad, hc_bad, hd⟩
      have hb_in : b ∈ paddedComp Bad D seed :=
        Finset.mem_filter.mpr ⟨hb_bad, paddedReachable_trans Bad D (Finset.mem_filter.mp hx).2 hxb⟩
      have hc_in : c ∈ paddedComp Bad D seed :=
        Finset.mem_filter.mpr ⟨hc_bad,
          paddedReachable_trans Bad D (Finset.mem_filter.mp hb_in).2
            (Relation.ReflTransGen.single ⟨hb_bad, hc_bad, hd⟩)⟩
      exact Relation.ReflTransGen.tail ih ⟨hb_in, hc_in, hd⟩
  exact hlift hu huv

/-! ### 2. Full KP `η` Closure Including the `v1.tex:1146` Path Sum -/

/-- **Full KP `η` closure INCLUDING all 4 primitive majorants AND the `v1.tex:1146` path sum:**
with `P := max 2 (2 * D + 1)`, for all sufficiently large `H_j ≥ H₀` and `b ≥ H_j / 2`,
both `compTerm` AND `pathTerm` are `Summable` and
`C_L * M² * (η_reg + η_old + ∑' s, compTerm s + η_fail + ∑' r, pathTerm r) < 1 / 4`! -/
public theorem kp_primitive_and_path_eta_closure
    {C_L C_reg C_old C_comp c_comp C_fail c_fail C_p C_e c_L B' : ℝ}
    (hCL : 0 < C_L) (hCreg : 0 ≤ C_reg) (hCold : 0 ≤ C_old) (hCcomp : 0 ≤ C_comp)
    (hccomp : 0 < c_comp) (hCfail : 0 ≤ C_fail) (hcfail : 0 < c_fail)
    (hCp : 1 ≤ C_p) (hCe : 0 < C_e) (hcL : 0 < c_L) (hB' : 0 ≤ B') (D : ℕ) :
    let P : ℝ := max 2 ((2 * D + 1 : ℕ) : ℝ)
    ∃ H₀ : ℝ, 8 ≤ H₀ ∧
      ∀ H_j b : ℝ, H₀ ≤ H_j → H_j / 2 ≤ b →
        let M : ℝ := (Nat.ceil ((Real.log H_j) ^ 2) : ℝ)
        let p_j : ℝ := (Real.log H_j) ^ P
        let g : ℝ := b ^ (-(1 / 2 : ℝ))
        let η_reg : ℝ := C_reg * g * M ^ D * p_j ^ D
        let η_old : ℝ := C_old * M ^ D * H_j ^ (-(2.05 : ℝ))
        let compTerm : ℕ → ℝ := fun s =>
          (C_comp * M ^ D) ^ (s + 1) * Real.exp (-c_comp * p_j ^ 2 * ((s + 1 : ℕ) : ℝ))
        let η_fail : ℝ := C_fail * M ^ D * Real.exp (-c_fail * p_j ^ 2 / M ^ D)
        let pathTerm : ℕ → ℝ := fun r =>
          (C_p * M ^ D) ^ (r + 2) * (2 + (r : ℝ)) ^ D * Real.exp (B' * ((r + 1 : ℕ) : ℝ)) *
            (C_e * Real.exp (-c_L * M * ((r + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ)
        Summable compTerm ∧
        Summable pathTerm ∧
        C_L * M ^ 2 * (η_reg + η_old + (∑' s : ℕ, compTerm s) + η_fail +
          (∑' r : ℕ, pathTerm r)) < 1 / 4 := by
  intro P
  -- Budget split: 4 primitive terms cost `< 1 / 8` (via `2 * C_L`); path sum costs `≤ 1 / 8`!
  obtain ⟨H₁, hH₁, hprim⟩ :=
    kp_primitive_eta_closure (C_L := 2 * C_L) (by positivity) hCreg hCold hCcomp hccomp hCfail hcfail D
  obtain ⟨M₀, hM₀, hpath⟩ :=
    appD_weighted_eighth_path_sum_small hCp hCe hcL hB' (by positivity : (0 : ℝ) < 1 / (8 * C_L)) (D + 1)
  let H_path : ℝ := Real.exp (Real.sqrt M₀)
  refine ⟨max H₁ (max 8 H_path), le_trans (le_max_left 8 H_path) (le_max_right _ _),
    fun H_j b hHj hb_lo => ?_⟩
  intro M p_j g η_reg η_old compTerm η_fail pathTerm
  have hHj1 : H₁ ≤ H_j := le_trans (le_max_left _ _) hHj
  have hHj8 : 8 ≤ H_j := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hHj
  have hHjP : H_path ≤ H_j := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hHj
  obtain ⟨hcomp_summ, hprim_lt⟩ := hprim H_j b hHj1 hb_lo
  have hM_ge_M0 : M₀ ≤ M := by
    have hlog_ge : Real.sqrt M₀ ≤ Real.log H_j := by
      have h1 := Real.log_le_log (Real.exp_pos _) hHjP
      rwa [Real.log_exp] at h1
    have hsq : M₀ ≤ (Real.log H_j) ^ 2 := by
      have hM0_nn : 0 ≤ M₀ := by linarith
      calc M₀ = (Real.sqrt M₀) ^ 2 := (Real.sq_sqrt hM0_nn).symm
        _ ≤ (Real.log H_j) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlog_ge 2
    exact hsq.trans (Nat.le_ceil _)
  have hM_ge1 : 1 ≤ M := by linarith
  have hM_pos : 0 < M := by linarith
  obtain ⟨hpathD1_summ, hpathD1_le⟩ := hpath M hM_ge_M0
  let pathTermD1 : ℕ → ℝ := fun r =>
    (C_p * M ^ (D + 1)) ^ (r + 2) * (2 + (r : ℝ)) ^ (D + 1) * Real.exp (B' * ((r + 1 : ℕ) : ℝ)) *
      (C_e * Real.exp (-c_L * M * ((r + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ)
  have hM2_path_le : ∀ r : ℕ, M ^ 2 * pathTerm r ≤ pathTermD1 r := by
    intro r
    dsimp only [pathTerm, pathTermD1]
    have hMp : M ^ 2 * M ^ (D * (r + 2)) ≤ M ^ ((D + 1) * (r + 2)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hM_ge1 (by nlinarith)
    have h1 : M ^ 2 * (C_p * M ^ D) ^ (r + 2) ≤ (C_p * M ^ (D + 1)) ^ (r + 2) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hCp_nn : 0 ≤ C_p ^ (r + 2) := by positivity
      calc M ^ 2 * (C_p ^ (r + 2) * M ^ (D * (r + 2)))
          = C_p ^ (r + 2) * (M ^ 2 * M ^ (D * (r + 2))) := by ring
        _ ≤ C_p ^ (r + 2) * M ^ ((D + 1) * (r + 2)) := mul_le_mul_of_nonneg_left hMp hCp_nn
    have h2 : (2 + (r : ℝ)) ^ D ≤ (2 + (r : ℝ)) ^ (D + 1) :=
      pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r]) (Nat.le_succ D)
    have h3 : 0 ≤ Real.exp (B' * ((r + 1 : ℕ) : ℝ)) *
        (C_e * Real.exp (-c_L * M * ((r + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ) :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mul_nonneg hCe.le (Real.exp_nonneg _)) _)
    calc M ^ 2 * ((C_p * M ^ D) ^ (r + 2) * (2 + (r : ℝ)) ^ D *
            Real.exp (B' * ((r + 1 : ℕ) : ℝ)) *
            (C_e * Real.exp (-c_L * M * ((r + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ))
        = (M ^ 2 * (C_p * M ^ D) ^ (r + 2)) * (2 + (r : ℝ)) ^ D *
            (Real.exp (B' * ((r + 1 : ℕ) : ℝ)) *
              (C_e * Real.exp (-c_L * M * ((r + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ)) := by ring
      _ ≤ (C_p * M ^ (D + 1)) ^ (r + 2) * (2 + (r : ℝ)) ^ (D + 1) *
            (Real.exp (B' * ((r + 1 : ℕ) : ℝ)) *
              (C_e * Real.exp (-c_L * M * ((r + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ h3
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (C_p * M ^ (D + 1)) ^ (r + 2) * (2 + (r : ℝ)) ^ (D + 1) *
            Real.exp (B' * ((r + 1 : ℕ) : ℝ)) *
            (C_e * Real.exp (-c_L * M * ((r + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ) := by ring
  have hpath_nn : ∀ r : ℕ, 0 ≤ pathTerm r := fun r => by
    dsimp only [pathTerm]
    have h4 : 0 ≤ (C_e * Real.exp (-c_L * M * ((r + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ) :=
      Real.rpow_nonneg (mul_nonneg hCe.le (Real.exp_nonneg _)) _
    have h123 : 0 ≤ (C_p * M ^ D) ^ (r + 2) * (2 + (r : ℝ)) ^ D *
        Real.exp (B' * ((r + 1 : ℕ) : ℝ)) := by positivity
    exact mul_nonneg h123 h4
  have hM2_summ : Summable (fun r => M ^ 2 * pathTerm r) :=
    Summable.of_nonneg_of_le (fun r => mul_nonneg (sq_nonneg M) (hpath_nn r)) hM2_path_le hpathD1_summ
  have hpath_summ : Summable pathTerm := by
    have h := hM2_summ.mul_left ((M ^ 2)⁻¹)
    have hfun : (fun r => (M ^ 2)⁻¹ * (M ^ 2 * pathTerm r)) = pathTerm := by
      ext r; field_simp [(sq_pos_of_pos hM_pos).ne']
    rwa [hfun] at h
  have hM2_tsum : M ^ 2 * (∑' r : ℕ, pathTerm r) ≤ 1 / (8 * C_L) := by
    rw [← tsum_mul_left]
    exact (hM2_summ.tsum_le_tsum hM2_path_le hpathD1_summ).trans hpathD1_le
  have hCL_path : C_L * (M ^ 2 * (∑' r : ℕ, pathTerm r)) ≤ 1 / 8 := by
    have h1 := mul_le_mul_of_nonneg_left hM2_tsum hCL.le
    have hcancel : C_L * (1 / (8 * C_L)) = 1 / 8 := by field_simp [hCL.ne']
    linarith
  refine ⟨hcomp_summ, hpath_summ, ?_⟩
  have hCL_prim : C_L * M ^ 2 * (η_reg + η_old + (∑' s : ℕ, compTerm s) + η_fail) < 1 / 8 := by
    have h2 : 2 * C_L * M ^ 2 * (η_reg + η_old + (∑' s : ℕ, compTerm s) + η_fail) < 1 / 4 := hprim_lt
    linarith
  linarith

/-! ### 3. Exposed Non-`L`-Dependent `L₀` & Single Common `P = max 2 (2 D + 1)` Closure -/

/-- **Exposed `L₀` (depending ONLY on non-`L`-dependent constants `C_sub, C_mask, c_seed`) +
SINGLE common `P := max 2 (2 D + 1)` closure for ALL one-step and initial-layer bounds:**
1. FIRST picks a single dyadic `L = 2^q ≥ 16` from `(C_sub, C_mask, c_seed)` ALONE (zero
   dependence on `γ(L)` or any `L`-dependent constant), achieving `C_sub / L ≤ 1/4` and
   `C_mask / L ≤ c_seed / 4`;
2. Fixes ONE common exponent `P = max 2 (2 D + 1)` (simultaneously satisfying `D + 1 ≤ P` and
   `2 D + 1 ≤ P`);
3. THEN, for ANY `L`-dependent constants (`γ > 0`, `C_L > 0`, `C_tail`, `C_hess`, KP primitive +
   path constants, protected score constants, fluctuation guard `C_D`, `c_M`, `C_load`),
   produces ONE common threshold `H₀ ≥ max 8 (γ + 8)` (`exp(2 P) < H₀`) where ALL SEVEN
   inequalities hold simultaneously for every `H_j ≥ H₀` and `b ∈ [H_j / 2, 2 H_j]`! -/
public theorem common_P_and_L_closure_30B (M : PCMGroupRep)
    {C_sub C_mask c_seed d0 R_star : ℝ}
    (_hCsub : 0 ≤ C_sub) (_hCmask : 0 ≤ C_mask) (hcs : 0 < c_seed)
    (hd0 : 0 ≤ d0) (hd0_lt : d0 < 1 / 2) (hR : 0 < R_star) (D k_der : ℕ) :
    let P : ℝ := max 2 ((2 * D + 1 : ℕ) : ℝ)
    ∃ q : ℕ, 4 ≤ q ∧
      let L : ℕ := 2 ^ q
      C_sub / (L : ℝ) ≤ 1 / 4 ∧
      C_mask / (L : ℝ) ≤ c_seed / 4 ∧
      ∀ {γ C_L C_tail C_hess C_reg C_old C_comp c_comp C_fail c_fail
          C_p C_e c_L B' C_prot C_D c_M C_load : ℝ},
        0 < γ → 0 < C_L → 0 ≤ C_tail → 0 ≤ C_hess →
        0 ≤ C_reg → 0 ≤ C_old → 0 ≤ C_comp → 0 < c_comp →
        0 ≤ C_fail → 0 < c_fail →
        1 ≤ C_p → 0 < C_e → 0 < c_L → 0 ≤ B' →
        0 ≤ C_prot → 0 ≤ C_D → 0 < c_M → 0 ≤ C_load →
        ∃ H₀ : ℝ, max 8 (γ + 8) ≤ H₀ ∧ Real.exp (2 * P) < H₀ ∧
          ∀ H_j b o₁ : ℝ, H₀ ≤ H_j → H_j / 2 ≤ b → b ≤ 2 * H_j → o₁ ≤ 1 / 4 →
            let Hprev : ℝ := H_j - γ
            let M_win : ℝ := (Nat.ceil ((Real.log H_j) ^ 2) : ℝ)
            let p_j : ℝ := (Real.log H_j) ^ P
            let g : ℝ := b ^ (-(1 / 2 : ℝ))
            let t : ℝ := terminalCutoff P H_j
            let T : ℝ := H_j ^ (-(0.49 : ℝ))
            -- (1) Regular-error one-step contraction & raw Hessian `|Δ| ≤ C_hess H_j^{-1.05}`
            ((C_sub / (L : ℝ) + o₁) * H_j ^ (-(2.05 : ℝ)) + C_tail * g ^ (4.6 : ℝ) ≤
                Hprev ^ (-(2.05 : ℝ)) ∧
              ∀ Δ : ℝ, |Δ| ≤ C_hess * (terminalCutoff P Hprev) ^ (-(2 : ℝ)) * H_j ^ (-(2.05 : ℝ)) →
                |Δ| ≤ C_hess * H_j ^ (-(1.05 : ℝ))) ∧
            -- (2) Output-seeded cover cap renewal
            Real.exp (-(p_j ^ (3 / 10 : ℝ))) ≤ Real.exp (-(((Real.log Hprev) ^ P) ^ (1 / 4 : ℝ))) ∧
            -- (3) Full KP `η` closure INCLUDING path sum (`v1.tex:1146`)
            (let η_reg := C_reg * g * M_win ^ D * p_j ^ D
             let η_old := C_old * M_win ^ D * H_j ^ (-(2.05 : ℝ))
             let compTerm : ℕ → ℝ := fun s =>
               (C_comp * M_win ^ D) ^ (s + 1) * Real.exp (-c_comp * p_j ^ 2 * ((s + 1 : ℕ) : ℝ))
             let η_fail := C_fail * M_win ^ D * Real.exp (-c_fail * p_j ^ 2 / M_win ^ D)
             let pathTerm : ℕ → ℝ := fun r =>
               (C_p * M_win ^ D) ^ (r + 2) * (2 + (r : ℝ)) ^ D * Real.exp (B' * ((r + 1 : ℕ) : ℝ)) *
                 (C_e * Real.exp (-c_L * M_win * ((r + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ)
             Summable compTerm ∧ Summable pathTerm ∧
             C_L * M_win ^ 2 * (η_reg + η_old + (∑' s : ℕ, compTerm s) + η_fail +
               (∑' r : ℕ, pathTerm r)) < 1 / 4) ∧
            -- (4) Protected Gaussian score absorption
            (C_prot * (M_win ^ D) ^ k_der * g ^ (-(k_der : ℝ)) *
                Real.exp (-c_fail * p_j ^ 2 / M_win ^ D) ≤
              Real.exp (-(c_fail / 2) * p_j ^ 2 / M_win ^ D)) ∧
            -- (5) Fluctuation guard `C_D * M^D / p_j² ≤ 1/4`
            (C_D * M_win ^ D / p_j ^ 2 ≤ 1 / 4) ∧
            -- (6) Large-gradient component reserve
            (C_L * M_win ^ D * (t ^ 3 + t * T ^ 2 + t * Real.exp (-c_M * M_win)) ≤
              (c_seed / 4) * t ^ 2) ∧
            -- (7) Spin-site-hit initial cover norm `≤ exp(-p_j^{1/4})`
            (∀ (m : ℕ) [NeZero m] (x₀ : TorusSite m),
              let R_pad := maskReadingRadius M t R_star
              let adj : TorusBond m → TorusBond m → Prop := fun a b => endpointMinDist m a b ≤ 2 * R_pad
              (∑ C ∈ Finset.univ.filter (fun C : Finset (TorusBond m) =>
                  C.Nonempty ∧ IsConnectedFinset adj C ∧ x₀ ∈ paddedSpinSupp R_pad C),
                Real.exp (C_load * (C.card : ℝ)) *
                  Real.exp (-((1 / 2 - d0) / 2) * p_j ^ 2 * (C.card : ℝ))) ≤
              Real.exp (-(p_j ^ (1 / 4 : ℝ)))) := by
  intro P
  have hP2 : 2 ≤ P := le_max_left _ _
  have hPD : ((2 * D + 1 : ℕ) : ℝ) ≤ P := le_max_right _ _
  -- Step 1: Choose `q ≥ 4` from `(C_sub, C_mask, c_seed)` ALONE!
  let L_req : ℕ := max 16 (max (Nat.ceil (4 * C_sub) + 1) (Nat.ceil (4 * C_mask / c_seed) + 1))
  let q : ℕ := max 4 L_req
  let L : ℕ := 2 ^ q
  have hq4 : 4 ≤ q := le_max_left _ _
  have hL_ge_req : L_req ≤ L := (le_max_right 4 L_req).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : 16 ≤ L := le_trans (le_max_left _ _) hL_ge_req
    exact_mod_cast (by omega : 0 < L)
  have hL_sub : C_sub / (L : ℝ) ≤ 1 / 4 := by
    have h1 : 4 * C_sub ≤ (L : ℝ) := by
      have hc : 4 * C_sub ≤ (Nat.ceil (4 * C_sub) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (4 * C_sub) ≤ L :=
        le_trans (le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL_ge_req
      have hcast : (Nat.ceil (4 * C_sub) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hle
      linarith
    rw [div_le_iff₀ hL_pos]; linarith
  have hL_mask : C_mask / (L : ℝ) ≤ c_seed / 4 := by
    have h1 : 4 * C_mask / c_seed ≤ (L : ℝ) := by
      have hc : 4 * C_mask / c_seed ≤ (Nat.ceil (4 * C_mask / c_seed) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (4 * C_mask / c_seed) ≤ L :=
        le_trans (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ge_req
      have hcast : (Nat.ceil (4 * C_mask / c_seed) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hle
      linarith
    rw [div_le_iff₀ hL_pos]
    have h2 := (div_le_iff₀ hcs).mp h1
    linarith
  refine ⟨q, hq4, hL_sub, hL_mask, ?_⟩
  intro γ C_L C_tail C_hess C_reg C_old C_comp c_comp C_fail c_fail
    C_p C_e c_L B' C_prot C_D c_M C_load
    hγ hCL hCt hCh hCreg hCold hCcomp hccomp hCfail hcfail
    hCp hCe hcL hB' hCprot hCD hcM hCload
  -- Note: `regular_error_one_step_closure_and_delta_bound` with `C_contr := 0` (we already have `C_sub / L ≤ 1/4`!)
  -- gives `H_err` with `C_tail * g^{4.6} ≤ (1/4) H_j^{-2.05}` and Hessian `|Δ| ≤ C_hess H_j^{-1.05}`!
  obtain ⟨L_err0, _, herr0⟩ :=
    regular_error_one_step_closure_and_delta_bound (C_contr := 0) le_rfl hCt hCh hγ hP2
  obtain ⟨H_err, hHerr_lo, herr⟩ := herr0 L_err0 le_rfl
  obtain ⟨H_kp, _, hkp⟩ :=
    kp_primitive_and_path_eta_closure hCL hCreg hCold hCcomp hccomp hCfail hcfail hCp hCe hcL hB' D
  obtain ⟨H_prot, _, hprot⟩ := protected_gaussian_score_absorption hCprot hcfail D k_der
  obtain ⟨L_res0, _, hres0⟩ :=
    large_gradient_component_reserve_closure hcs le_rfl hCL.le hcM hP2 D
  obtain ⟨H_res, _, hres⟩ := hres0 L_res0 le_rfl
  obtain ⟨H_hit, _, hhit⟩ := printedH0_spin_site_hit_sum_le_exp_neg_quarter M hd0 hd0_lt hR hP2 hCload
  let u_guard : ℝ := max 2 (Real.sqrt (4 * C_D * (2 : ℝ) ^ D) + 1)
  let H₀ : ℝ := max (max (max H_err (Real.exp (2 * P) + 1)) (max H_kp H_prot))
    (max (max H_res H_hit) (Real.exp u_guard))
  have hH0_lo : max 8 (γ + 8) ≤ H₀ :=
    hHerr_lo.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hH0_exp : Real.exp (2 * P) < H₀ :=
    lt_of_lt_of_le (lt_add_one _)
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨H₀, hH0_lo, hH0_exp, fun H_j b o₁ hHj hb_lo hb_hi ho₁ => ?_⟩
  intro Hprev M_win p_j g t T
  have hHj_err : H_err ≤ H_j :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hHj
  have hHj_kp : H_kp ≤ H_j :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hHj
  have hHj_prot : H_prot ≤ H_j :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hHj
  have hHj_res : H_res ≤ H_j :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hHj
  have hHj_hit : H_hit ≤ H_j :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hHj
  have hHj_guard : Real.exp u_guard ≤ H_j :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hHj
  have hHj_ge8 : 8 ≤ H_j := le_trans (le_trans (le_max_left 8 (γ + 8)) hH0_lo) hHj
  have hHprev_ge8 : 8 ≤ Hprev := by
    have : γ + 8 ≤ H_j := le_trans (le_trans (le_max_right 8 (γ + 8)) hH0_lo) hHj
    dsimp only [Hprev]; linarith
  have hHj_pos : 0 < H_j := by linarith
  have hHprev_pos : 0 < Hprev := by linarith
  have hb_pos : 0 < b := by linarith
  -- (1) Regular-error contraction & Hessian bound
  have h1 : (C_sub / (L : ℝ) + o₁) * H_j ^ (-(2.05 : ℝ)) + C_tail * g ^ (4.6 : ℝ) ≤
        Hprev ^ (-(2.05 : ℝ)) ∧
      ∀ Δ : ℝ, |Δ| ≤ C_hess * (terminalCutoff P Hprev) ^ (-(2 : ℝ)) * H_j ^ (-(2.05 : ℝ)) →
        |Δ| ≤ C_hess * H_j ^ (-(1.05 : ℝ)) := by
    obtain ⟨_, htail, _, hΔ⟩ := herr H_j b o₁ hHj_err hb_lo hb_hi ho₁
    have hmono : H_j ^ (-(2.05 : ℝ)) ≤ Hprev ^ (-(2.05 : ℝ)) := by
      rw [Real.rpow_neg hHj_pos.le, Real.rpow_neg hHprev_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hHprev_pos _)
        (Real.rpow_le_rpow hHprev_pos.le (by dsimp only [Hprev]; linarith) (by norm_num))
    have hsum_le : C_sub / (L : ℝ) + o₁ ≤ 1 / 2 := by linarith
    have hH_nn : 0 ≤ H_j ^ (-(2.05 : ℝ)) := Real.rpow_nonneg hHj_pos.le _
    have hmul := mul_le_mul_of_nonneg_right hsum_le hH_nn
    exact ⟨by linarith, hΔ⟩
  -- (2) Output-seeded cover cap renewal
  have h2 : Real.exp (-(p_j ^ (3 / 10 : ℝ))) ≤
      Real.exp (-(((Real.log Hprev) ^ P) ^ (1 / 4 : ℝ))) := by
    have h := output_seeded_cover_cap_renewal hP2 hγ hHprev_ge8
    have heq : Hprev + γ = H_j := by dsimp only [Hprev]; ring
    simpa only [heq] using h
  -- (3) Full KP `η` closure including path sum
  have h3 := hkp H_j b hHj_kp hb_lo
  -- (4) Protected Gaussian score absorption
  have h4 := hprot H_j b hHj_prot hb_hi hb_pos
  -- (5) Fluctuation guard `C_D * M_win^D / p_j^2 ≤ 1 / 4`
  have h5 : C_D * M_win ^ D / p_j ^ 2 ≤ 1 / 4 := by
    let u : ℝ := Real.log H_j
    have hu_ge : u_guard ≤ u := by
      have := Real.log_le_log (Real.exp_pos _) hHj_guard
      rwa [Real.log_exp] at this
    have hu_ge2 : 2 ≤ u := le_trans (le_max_left _ _) hu_ge
    have hu_sq_ge : 4 * C_D * (2 : ℝ) ^ D ≤ u ^ 2 := by
      have h1' : Real.sqrt (4 * C_D * (2 : ℝ) ^ D) ≤ u := by
        have := le_trans (le_max_right 2 (Real.sqrt (4 * C_D * (2 : ℝ) ^ D) + 1)) hu_ge
        linarith
      calc 4 * C_D * (2 : ℝ) ^ D = (Real.sqrt (4 * C_D * (2 : ℝ) ^ D)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ u ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1' 2
    have hM_le : M_win ≤ 2 * u ^ 2 := by
      dsimp only [M_win]; have := (Nat.ceil_lt_add_one (sq_nonneg u)).le; nlinarith
    have hMD_le : M_win ^ D ≤ (2 : ℝ) ^ D * u ^ (2 * D) := by
      calc M_win ^ D ≤ (2 * u ^ 2) ^ D := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le D
        _ = (2 : ℝ) ^ D * u ^ (2 * D) := by rw [mul_pow, ← pow_mul]
    have hpj2_ge : u ^ (2 * D + 2) ≤ p_j ^ 2 := by
      dsimp only [p_j]
      rw [← Real.rpow_natCast (u ^ P) 2, ← Real.rpow_mul (by linarith)]
      calc u ^ (2 * D + 2) = u ^ ((2 * D + 2 : ℕ) : ℝ) := (Real.rpow_natCast u _).symm
        _ ≤ u ^ (P * (2 : ℕ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            push_cast at hPD ⊢; linarith
    have hpj2_pos : 0 < p_j ^ 2 := lt_of_lt_of_le (by positivity) hpj2_ge
    rw [div_le_iff₀ hpj2_pos]
    calc C_D * M_win ^ D ≤ C_D * ((2 : ℝ) ^ D * u ^ (2 * D)) := mul_le_mul_of_nonneg_left hMD_le hCD
      _ = (1 / 4 : ℝ) * ((4 * C_D * (2 : ℝ) ^ D) * u ^ (2 * D)) := by ring
      _ ≤ (1 / 4 : ℝ) * (u ^ 2 * u ^ (2 * D)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hu_sq_ge (by positivity)) (by norm_num)
      _ = (1 / 4 : ℝ) * u ^ (2 * D + 2) := by rw [pow_add, mul_comm (u ^ (2 * D))]
      _ ≤ (1 / 4 : ℝ) * p_j ^ 2 := mul_le_mul_of_nonneg_left hpj2_ge (by norm_num)
  -- (6) Large-gradient component reserve
  have h6 : C_L * M_win ^ D * (t ^ 3 + t * T ^ 2 + t * Real.exp (-c_M * M_win)) ≤
      (c_seed / 4) * t ^ 2 := (hres H_j hHj_res).2.1
  -- (7) Spin-site-hit initial cover norm
  have h7 : ∀ (m : ℕ) [NeZero m] (x₀ : TorusSite m),
      let R_pad := maskReadingRadius M t R_star
      let adj : TorusBond m → TorusBond m → Prop := fun a b => endpointMinDist m a b ≤ 2 * R_pad
      (∑ C ∈ Finset.univ.filter (fun C : Finset (TorusBond m) =>
          C.Nonempty ∧ IsConnectedFinset adj C ∧ x₀ ∈ paddedSpinSupp R_pad C),
        Real.exp (C_load * (C.card : ℝ)) *
          Real.exp (-((1 / 2 - d0) / 2) * p_j ^ 2 * (C.card : ℝ))) ≤
      Real.exp (-(p_j ^ (1 / 4 : ℝ))) := fun m _ x₀ => hhit m H_j hHj_hit x₀
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-! ### 4. Recurrence-Locked Period-Uniform Block Family (No Free Intermediate Couplings) -/

/-- Period-uniform, recurrence-locked block-renewal family across all admitted periods `m`:
unlike the free-`bRem` helper `TrajectoryStepWeights`, this structure holds ONE fixed
period-independent `oneStepKernel`, ONE fixed set of bulk drift sequences `(alpha, kappa, delta)`,
and ONE fixed period-independent retained density triple `(E, R, Xi)` obeying the exact one-step
renewal identity at every `(m, h, j, H, b)` in the coupling band `[H_j / 2, 2 H_j]`.
The running coupling sequence `bSeq` is **rigidly locked** to the forward recurrence
`b_0 = β`, `b_{k+1} = b_k + α_k + κ_k / b_k + Δ_k(H_{N-k}, b_k)`! -/
structure RecurrenceLockedBlockFamily (M : PCMGroupRep) (L : ℕ) [NeZero L] where
  C_adm : ℝ
  hC_adm : 0 < C_adm
  P : ℝ
  hP : 2 ≤ P
  H0 : ℝ
  hH0 : 8 ≤ H0
  C_alpha : ℝ
  hC_alpha : 0 ≤ C_alpha
  CL : ℝ
  hCL : 0 ≤ CL
  alpha : ℕ → ℝ
  kappa : ℕ → ℝ
  delta : ℕ → ℝ → ℝ → ℝ
  halpha_sum : ∀ s : ℕ, |(∑ h ∈ Finset.range s, alpha h) + blockGamma M L * (s : ℝ)| ≤ C_alpha
  hkappa_bdd : ∀ h : ℕ, |kappa h| ≤ CL
  hdelta_bdd : ∀ h Hj b, H0 ≤ Hj → Hj / 2 ≤ b → b ≤ 2 * Hj →
    |delta h Hj b| ≤ CL * Hj ^ (-(1.05 : ℝ))
  oneStepKernel : ∀ (m : ℕ) [NeZero m], ℝ → Kernel (TorusConfig M (m * L)) (TorusConfig M m)
  [oneStep_isMarkov : ∀ (m : ℕ) [NeZero m] (b : ℝ), IsMarkovKernel (oneStepKernel m b)]
  retainedEnergy : ∀ (m : ℕ) [NeZero m], ℕ → ℝ → TorusConfig M m → ℝ
  retainedError : ∀ (m : ℕ) [NeZero m], ℕ → ℝ → ℝ → TorusConfig M m → ℝ
  retainedCover : ∀ (m : ℕ) [NeZero m], ℕ → ℝ → ℝ → TorusConfig M m → ℝ
  initial_weight_eq : ∀ (m : ℕ) [NeZero m] (t β : ℝ) (V : TorusConfig M m),
    retainedDensityWeight β (retainedEnergy m 0 t) (retainedError m 0 t β)
      (retainedCover m 0 t β) V = torusBoltzmannWeight M m β V
  one_step_renewal : ∀ (m : ℕ) [NeZero m] (h j : ℕ) (H b : ℝ),
    IsAdmittedPeriodAt C_adm (blockHj M L H j) m → 1 ≤ j → H0 ≤ H →
    blockHj M L H j / 2 ≤ b → b ≤ 2 * blockHj M L H j →
    let Hj := blockHj M L H j
    let Hprev := blockHj M L H (j - 1)
    let b' := b + alpha h + kappa h / b + delta h Hj b
    let W_in := retainedDensityWeight b (retainedEnergy (m * L) h (terminalCutoff P Hj))
      (retainedError (m * L) h (terminalCutoff P Hj) b)
      (retainedCover (m * L) h (terminalCutoff P Hj) b)
    let W_out := retainedDensityWeight b' (retainedEnergy m (h + 1) (terminalCutoff P Hprev))
      (retainedError m (h + 1) (terminalCutoff P Hprev) b')
      (retainedCover m (h + 1) (terminalCutoff P Hprev) b')
    let Z_in := ∫ V, W_in V ∂(M.productHaar (TorusSite (m * L)))
    let Z_out := ∫ V, W_out V ∂(M.productHaar (TorusSite m))
    0 < Z_in ∧ 0 < Z_out ∧
    ((M.productHaar (TorusSite (m * L))).withDensity
      (fun V => ENNReal.ofReal (W_in V / Z_in))).bind (oneStepKernel m b) =
    (M.productHaar (TorusSite m)).withDensity
      (fun V => ENNReal.ofReal (W_out V / Z_out))
  d0 : ℝ
  hd0 : 0 < d0
  CR : ℝ
  hCR : 0 ≤ CR
  CXi : ℝ
  hCXi : 0 ≤ CXi
  CE : ℝ
  hCE : 0 ≤ CE
  energy_lower : ∀ (m : ℕ) [NeZero m] (h : ℕ) (t : ℝ) (V : TorusConfig M m),
    0 < t → d0 * torusCappedChordSum M t V ≤ retainedEnergy m h t V
  error_bound : ∀ (m : ℕ) [NeZero m] (h : ℕ) (H b : ℝ) (V : TorusConfig M m),
    H0 ≤ H → H / 2 ≤ b → b ≤ 2 * H →
    |retainedError m h (terminalCutoff P H) b V| ≤ CR * (m : ℝ) ^ 2
  cover_nonneg : ∀ (m : ℕ) [NeZero m] (h : ℕ) (t b : ℝ) (V : TorusConfig M m),
    0 ≤ retainedCover m h t b V
  cover_upper : ∀ (m : ℕ) [NeZero m] (h : ℕ) (H b : ℝ) (V : TorusConfig M m),
    H0 ≤ H → H / 2 ≤ b → b ≤ 2 * H →
    retainedCover m h (terminalCutoff P H) b V ≤ Real.exp (CXi * (m : ℝ) ^ 2)
  small_ball : ∀ (m : ℕ) [NeZero m] (h : ℕ) (H b : ℝ) (V : TorusConfig M m),
    H0 ≤ H → H / 2 ≤ b → b ≤ 2 * H →
    torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
    retainedCover m h (terminalCutoff P H) b V = 1 ∧
    retainedEnergy m h (terminalCutoff P H) V ≤ CE * (m : ℝ) ^ 2 / H

attribute [instance] RecurrenceLockedBlockFamily.oneStep_isMarkov

/-- The **rigidly recurrence-locked** forward coupling trajectory `b_0 = β`,
`b_{k+1} = b_k + α_k + κ_k / b_k + Δ_k(H_{N-k}, b_k)`. -/
noncomputable def RecurrenceLockedBlockFamily.bSeq {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (F : RecurrenceLockedBlockFamily M L) (β H : ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => β
  | k + 1 =>
    let bk := F.bSeq β H N k
    let Hj := blockHj M L H (N - k)
    bk + F.alpha k + F.kappa k / bk + F.delta k Hj bk

private lemma torusDim_eq_mul_pow_30b (m L : ℕ) : ∀ j : ℕ, torusDim m L j = m * L ^ j
  | 0 => by simp [torusDim]
  | j + 1 => by
    simp only [torusDim, torusDim_eq_mul_pow_30b m L j, pow_succ, mul_assoc]

/-- **Complete Recurrence-Locked `N`-Step Pushforward & Corollary 3.2 Closure:**
for ANY `RecurrenceLockedBlockFamily M L` (`L = 2^q ≥ 2`), there exists `β₀ ≥ 64` such that for
EVERY `β ≥ β₀` and EVERY admitted dyadic period `m` at `β`:
with `H = √β`, `N = ⌊(β - H) / blockGamma M L⌋`, and the **rigidly recurrence-locked**
coupling sequence `b_k = F.bSeq β H N k` (`b_0 = β`, `b_{k+1} = b_k + α_k + κ_k / b_k + Δ_k`):
1. `H₀ ≤ H`, `blockHj M L H N ≤ β`, AND `blockHj M L H (N - k) / 2 ≤ b_k ≤ 2 * blockHj M L H (N - k)`
   for EVERY `k ≤ N` (`O_L(log β)` trajectory drift);
2. Pushing the bare microscopic Boltzmann measure on `torusDim m L N` forward through `N` steps
   of `F.oneStepKernel` using the **exact** locked sequence `fun r => F.bSeq β H N (N - 1 - r)`
   yields EXACTLY the normalized terminal density `W_N / Z_N` on `TorusConfig M m`;
3. `W_N` satisfies Corollary 3.2's global exponential kinetic upper bound AND small-ball lower bound! -/
public theorem recurrenceLocked_N_step_pushforward_and_bounds
    {M : PCMGroupRep} {L : ℕ} [NeZero L] (hL : 2 ≤ L) (hL_dyadic : ∃ q : ℕ, 1 ≤ q ∧ L = 2 ^ q)
    (F : RecurrenceLockedBlockFamily M L) :
    ∃ β₀ : ℝ, 64 ≤ β₀ ∧
      ∀ β : ℝ, β₀ ≤ β →
        let H : ℝ := Real.sqrt β
        let N : ℕ := Nat.floor ((β - H) / blockGamma M L)
        1 ≤ N ∧ F.H0 ≤ H ∧ blockHj M L H N ≤ β ∧
        (∀ k ≤ N,
          blockHj M L H (N - k) / 2 ≤ F.bSeq β H N k ∧
          F.bSeq β H N k ≤ 2 * blockHj M L H (N - k)) ∧
        ∀ (m : ℕ) [NeZero m], IsAdmittedPeriodAt F.C_adm β m →
          let W_init := torusBoltzmannWeight M (torusDim m L N) β
          let W_term := retainedDensityWeight (F.bSeq β H N N)
            (F.retainedEnergy m N (terminalCutoff F.P H))
            (F.retainedError m N (terminalCutoff F.P H) (F.bSeq β H N N))
            (F.retainedCover m N (terminalCutoff F.P H) (F.bSeq β H N N))
          let Z_init := ∫ V, W_init V ∂(M.productHaar (TorusSite (torusDim m L N)))
          let Z_term := ∫ V, W_term V ∂(M.productHaar (TorusSite m))
          0 < Z_init ∧ 0 < Z_term ∧
          ((M.productHaar (TorusSite (torusDim m L N))).withDensity
            (fun V => ENNReal.ofReal (W_init V / Z_init))).bind
              (iterateBlockKernelsTraj L F.oneStepKernel m
                (fun r => F.bSeq β H N (N - 1 - r)) N) =
          (M.productHaar (TorusSite m)).withDensity
            (fun V => ENNReal.ofReal (W_term V / Z_term)) ∧
          (∀ V, 0 ≤ W_term V ∧
            W_term V ≤ Real.exp ((F.CR + F.CXi) * (m : ℝ) ^ 2 -
              (F.d0 / 2) * H * torusCappedChordSum M (terminalCutoff F.P H) V)) ∧
          (∀ V, torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
            Real.exp (-((F.CR + 2 * F.CE) * (m : ℝ) ^ 2)) ≤ W_term V) := by
  have hγ_pos : 0 < blockGamma M L := by
    unfold blockGamma
    have hL_gt1 : (1 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 1 < L)
    have hlog : 0 < Real.log (L : ℝ) := Real.log_pos hL_gt1
    have hcG : 0 < M.cG := M.cG_pos
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  obtain ⟨β₁, hβ₁, hband⟩ := coupling_band_preserved_along_trajectory
    hγ_pos F.hC_alpha F.hCL F.hH0 F.alpha F.kappa F.delta
    F.halpha_sum F.hkappa_bdd F.hdelta_bdd
  -- Ensure `β - √β ≥ blockGamma M L` so `N ≥ 1`
  let β₀ : ℝ := max β₁ ((blockGamma M L + 2) ^ 2 + 4)
  refine ⟨β₀, le_trans hβ₁ (le_max_left _ _), fun β hβ => ?_⟩
  intro H N
  have hβ_ge1 : β₁ ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_ge64 : 64 ≤ β := le_trans hβ₁ hβ_ge1
  have hβ_pos : 0 < β := by linarith
  have hH_ge8 : 8 ≤ H := by
    have : Real.sqrt 64 ≤ Real.sqrt β := Real.sqrt_le_sqrt hβ_ge64
    have h64 : Real.sqrt 64 = 8 := by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hN_ge1 : 1 ≤ N := by
    have hβ_big : (blockGamma M L + 2) ^ 2 + 4 ≤ β := le_trans (le_max_right _ _) hβ
    have hH_ge : blockGamma M L + 2 ≤ H := by
      have hsq : (blockGamma M L + 2) ^ 2 ≤ β := by linarith
      calc blockGamma M L + 2 = Real.sqrt ((blockGamma M L + 2) ^ 2) :=
            (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt β := Real.sqrt_le_sqrt hsq
    have hH_sq : H ^ 2 = β := Real.sq_sqrt hβ_pos.le
    have hdiff_ge : blockGamma M L ≤ β - H := by nlinarith
    have hdiv_ge : 1 ≤ (β - H) / blockGamma M L := (one_le_div hγ_pos).mpr hdiff_ge
    exact Nat.le_floor (by simpa using hdiv_ge)
  obtain ⟨hH0_le, hHjN_le, hstep_band⟩ := hband β hβ_ge1
  have hbSeq_eq : ∀ k : ℕ, F.bSeq β H N k =
      Nat.rec β (fun k bk => bk + F.alpha k + F.kappa k / bk +
        F.delta k (blockHj M L H (N - k)) bk) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [RecurrenceLockedBlockFamily.bSeq, ih]
  have hband_F : ∀ k ≤ N,
      blockHj M L H (N - k) / 2 ≤ F.bSeq β H N k ∧ F.bSeq β H N k ≤ 2 * blockHj M L H (N - k) := by
    intro k hk
    rw [hbSeq_eq k]
    exact ⟨(hstep_band k hk).2.1, (hstep_band k hk).2.2⟩
  refine ⟨hN_ge1, hH0_le, hHjN_le, hband_F, fun m _ hm_adm => ?_⟩
  -- Build a `TrajectoryStepWeights` whose `bRem j` is RIGIDLY LOCKED to `F.bSeq β H N (N - j)`!
  have hHj_le_β : ∀ j ≤ N, blockHj M L H j ≤ β := fun j hj => by
    have h1 : blockHj M L H j ≤ blockHj M L H N := by
      unfold blockHj
      have hjr : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
      nlinarith
    exact h1.trans hHjN_le
  have ht_pos : 0 < terminalCutoff F.P H := by
    unfold terminalCutoff
    have hH_pos : 0 < H := by linarith
    have hlog_pos : 0 < Real.log H := Real.log_pos (by linarith)
    positivity
  have hH_ge1 : 1 ≤ H := by linarith
  have hbN_band : H / 2 ≤ F.bSeq β H N N ∧ F.bSeq β H N N ≤ 2 * H := by
    have h := hband_F N le_rfl
    simpa [blockHj] using h
  -- Construct the recurrence-locked `TrajectoryStepWeights` witness
  let W : TrajectoryStepWeights M L m N β H F.P :=
    { oneStepKernel := F.oneStepKernel
      bRem := fun j => F.bSeq β H N (N - j)
      hbRem_N := by simp [RecurrenceLockedBlockFamily.bSeq]
      E_rem := fun j _ => F.retainedEnergy (torusDim m L j) (N - j)
        (terminalCutoff F.P (blockHj M L H j))
      R_rem := fun j _ => F.retainedError (torusDim m L j) (N - j)
        (terminalCutoff F.P (blockHj M L H j)) (F.bSeq β H N (N - j))
      Xi_rem := fun j _ => F.retainedCover (torusDim m L j) (N - j)
        (terminalCutoff F.P (blockHj M L H j)) (F.bSeq β H N (N - j))
      init_weight_eq := fun V => by
        simpa [Nat.sub_self, RecurrenceLockedBlockFamily.bSeq] using
          F.initial_weight_eq (torusDim m L N) (terminalCutoff F.P (blockHj M L H N)) β V
      step_pushforward := fun j hj => by
        have hk_le : N - (j + 1) ≤ N := Nat.sub_le N (j + 1)
        have hsub_eq : N - (N - (j + 1)) = j + 1 := by omega
        have hstep_b : F.bSeq β H N (N - j) =
            F.bSeq β H N (N - (j + 1)) + F.alpha (N - (j + 1)) +
              F.kappa (N - (j + 1)) / F.bSeq β H N (N - (j + 1)) +
              F.delta (N - (j + 1)) (blockHj M L H (j + 1)) (F.bSeq β H N (N - (j + 1))) := by
          have hNj : N - j = (N - (j + 1)) + 1 := by omega
          rw [hNj, RecurrenceLockedBlockFamily.bSeq, hsub_eq]
        have hband_k := hband_F (N - (j + 1)) hk_le
        rw [hsub_eq] at hband_k
        have hj_adm : IsAdmittedPeriodAt F.C_adm (blockHj M L H (j + 1)) (torusDim m L j) := by
          have hle_β : blockHj M L H (j + 1) ≤ β := hHj_le_β (j + 1) hj
          rcases hm_adm with ⟨⟨p, hp2, hp_eq⟩, hbound_m⟩
          rcases hL_dyadic with ⟨q, _hq1, hLq⟩
          have hdim_eq : torusDim m L j = 2 ^ (p + q * j) := by
            rw [torusDim_eq_mul_pow_30b, hp_eq, hLq, ← pow_mul, ← pow_add]
          have hHj_ge8 : 8 ≤ blockHj M L H (j + 1) := by
            unfold blockHj
            have : 0 ≤ blockGamma M L * ((j + 1 : ℕ) : ℝ) := mul_nonneg hγ_pos.le (Nat.cast_nonneg _)
            linarith
          have hlog_le : Real.log (blockHj M L H (j + 1)) ≤ Real.log β :=
            Real.log_le_log (by linarith) hle_β
          have hceil_le : (Nat.ceil ((Real.log (blockHj M L H (j + 1))) ^ 2) : ℝ) ≤
              (Nat.ceil ((Real.log β) ^ 2) : ℝ) := by
            exact_mod_cast Nat.ceil_mono (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 2)
          have hm_le_dim : (m : ℝ) ≤ (torusDim m L j : ℝ) := by
            rw [torusDim_eq_mul_pow_30b]
            exact_mod_cast Nat.le_mul_of_pos_right m (Nat.one_le_pow j L (by omega))
          refine ⟨⟨p + q * j, by omega, hdim_eq⟩, ?_⟩
          calc F.C_adm * (Nat.ceil ((Real.log (blockHj M L H (j + 1))) ^ 2) : ℝ)
              ≤ F.C_adm * (Nat.ceil ((Real.log β) ^ 2) : ℝ) :=
                mul_le_mul_of_nonneg_left hceil_le F.hC_adm.le
            _ ≤ (m : ℝ) := hbound_m
            _ ≤ (torusDim m L j : ℝ) := hm_le_dim
        have hren := F.one_step_renewal (torusDim m L j) (N - (j + 1)) (j + 1) H
          (F.bSeq β H N (N - (j + 1))) hj_adm (Nat.succ_pos j) hH0_le hband_k.1 hband_k.2
        have hNj_succ : N - (j + 1) + 1 = N - j := by omega
        have hj_prev : j + 1 - 1 = j := Nat.add_sub_cancel j 1
        dsimp only [] at hren ⊢
        rw [hNj_succ, hj_prev, ← hstep_b] at hren
        exact hren
      d0 := F.d0
      hd0 := F.hd0
      CR := F.CR
      hCR := F.hCR
      CXi := F.CXi
      hCXi := F.hCXi
      CE := F.CE
      hCE := F.hCE
      hb0_lo := by simpa [Nat.sub_zero] using hbN_band.1
      hb0_hi := by simpa [Nat.sub_zero] using hbN_band.2
      hH_ge1 := hH_ge1
      term_energy_lower := fun V => by
        simpa [Nat.sub_zero, torusDim, blockHj] using F.energy_lower m N (terminalCutoff F.P H) V ht_pos
      term_error_bound := fun V => by
        simpa [Nat.sub_zero, torusDim, blockHj] using
          F.error_bound m N H (F.bSeq β H N N) V hH0_le hbN_band.1 hbN_band.2
      term_cover_nonneg := fun V => by
        simpa [Nat.sub_zero, torusDim, blockHj] using
          F.cover_nonneg m N (terminalCutoff F.P H) (F.bSeq β H N N) V
      term_cover_upper := fun V => by
        simpa [Nat.sub_zero, torusDim, blockHj] using
          F.cover_upper m N H (F.bSeq β H N N) V hH0_le hbN_band.1 hbN_band.2
      term_small_ball := fun V hV => by
        simpa [Nat.sub_zero, torusDim, blockHj] using
          F.small_ball m N H (F.bSeq β H N N) V hH0_le hbN_band.1 hbN_band.2 hV }
  have hpush := trajectory_density_pushforward_eq W hN_ge1
  have hbounds := trajectory_terminal_density_bounds W
  have htraj_eq : (fun r => W.bRem (r + 1)) = (fun r => F.bSeq β H N (N - 1 - r)) := by
    ext r
    change F.bSeq β H N (N - (r + 1)) = F.bSeq β H N (N - 1 - r)
    rw [show N - (r + 1) = N - 1 - r by omega]
  rw [htraj_eq] at hpush
  simpa only [W, Nat.sub_zero, torusDim, blockHj, Nat.cast_zero, mul_zero, add_zero] using
    (⟨hpush.1, hpush.2.1, hpush.2.2, hbounds.1, hbounds.2⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)

end PCMMassGap
