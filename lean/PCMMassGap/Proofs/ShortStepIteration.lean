-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.PinnedCellExternalDefs
import PCMMassGap.Proofs.InversionSymmetry
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iteration of the short steps, and percolation in terms of a decay rate

Two deductions from `LiuPinnedCellInputs.liu_short_step` and
`LiuPinnedCellInputs.liu_prop_7_5` (TeX 807 to 825).

1. One short step multiplies the side by `L = ⌈B^(11 J)⌉` and lowers the bound `h` by a fixed multiple
   of `min(h, 1)`. After `O(A0 log B)` steps the bound is at most `1`, and after `O(D log B)` further
   steps it is at most `B^(-D)`. The logarithms of the sides add up to at most `C (log B)²`.
2. The decay `exp(-c r / (R ⌈B^(D + C0)⌉))` is written as `exp(-a r)` with
   `-log a ≤ log R + C log B`, and it is extended to sets that meet the pins and to observables of zero
   right average.
-/

public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. The two phases of the iteration, for an abstract sequence -/

/-- While the bound is at least `1`, each step lowers it by `c`. -/
private lemma phase_one {u : ℕ → ℝ} {c h₀ hi : ℝ} {N : ℕ} (hc : 0 ≤ c) (hhi : 1 < hi)
    (hh₀ : h₀ < hi) (hstart : u 0 ≤ h₀)
    (hstep : ∀ k < N, ∀ h, 1 ≤ h → h < hi → u k ≤ h → u (k + 1) ≤ h - c) :
    ∀ k ≤ N, u k ≤ max 1 (h₀ - c * (k : ℝ)) := by
  intro k
  induction k with
  | zero => intro _; simpa using Or.inr hstart
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hck : 0 ≤ c * (k : ℝ) := by positivity
    have hnext := hstep k (by omega) (max 1 (h₀ - c * (k : ℝ))) (le_max_left _ _)
      (max_lt hhi (by linarith)) hprev
    refine hnext.trans ?_
    push_cast
    rcases max_cases (1 : ℝ) (h₀ - c * (k : ℝ)) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]; exact le_max_of_le_left (by linarith)
    · rw [heq]; exact le_max_of_le_right (by linarith)

/-- Once the bound is at most `1`, each step multiplies it by `1 - c`, down to the target `t`. -/
private lemma phase_two {u : ℕ → ℝ} {c t : ℝ} {N : ℕ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hstart : u 0 ≤ 1)
    (hstep : ∀ k < N, ∀ h, t ≤ h → h ≤ 1 → u k ≤ h → u (k + 1) ≤ (1 - c) * h) :
    ∀ k ≤ N, u k ≤ max t ((1 - c) ^ k) := by
  intro k
  induction k with
  | zero => intro _; simpa using Or.inr hstart
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hpow : (1 - c) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hnext := hstep k (by omega) (max t ((1 - c) ^ k)) (le_max_left _ _)
      (max_le ht1 hpow) hprev
    refine hnext.trans ?_
    rcases max_cases t ((1 - c) ^ k) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]; exact le_max_of_le_left (by nlinarith)
    · rw [heq, pow_succ']; exact le_max_right _ _

/-- `n ≥ x / c` steps with factor `1 - c` give a factor of at most `exp(-x)`. -/
private lemma one_sub_pow_le_exp {c x : ℝ} {n : ℕ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hn : x / c ≤ (n : ℝ)) : (1 - c) ^ n ≤ Real.exp (-x) := by
  have hbase : 1 - c ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c)]
  calc (1 - c) ^ n ≤ Real.exp (-c) ^ n := pow_le_pow_left₀ (by linarith) hbase n
    _ = Real.exp ((n : ℝ) * (-c)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-x) := by
        refine Real.exp_le_exp.mpr ?_
        have := (div_le_iff₀ hc0).mp hn
        linarith

/-- The two phases together: from `h₀` to `t = exp(-x)` in `N₁ + N₂` steps, if `N₁ ≥ h₀ / c` and
`N₂ ≥ x / c`. -/
private lemma two_phases {u : ℕ → ℝ} {c h₀ hi x : ℝ} {N₁ N₂ : ℕ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hhi : 1 < hi) (hh₀ : h₀ < hi) (hx : 0 ≤ x) (hN₁ : h₀ / c ≤ (N₁ : ℝ))
    (hN₂ : x / c ≤ (N₂ : ℝ)) (hstart : u 0 ≤ h₀)
    (hstep : ∀ k < N₁ + N₂, ∀ h, Real.exp (-x) ≤ h → h < hi → u k ≤ h →
      u (k + 1) ≤ h - c * min h 1) :
    u (N₁ + N₂) ≤ Real.exp (-x) := by
  have ht1 : Real.exp (-x) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hone : u N₁ ≤ 1 := by
    have h := phase_one (N := N₁) hc0.le hhi hh₀ hstart
      (fun k hk h h1 h2 h3 => by
        have := hstep k (by omega) h (ht1.trans h1) h2 h3
        rwa [min_eq_right h1, mul_one] at this) N₁ le_rfl
    have hle : h₀ - c * (N₁ : ℝ) ≤ 1 := by
      have := (div_le_iff₀ hc0).mp hN₁
      linarith
    exact h.trans (max_le le_rfl hle)
  have h := phase_two (u := fun k => u (N₁ + k)) (N := N₂) hc0.le hc1 (Real.exp_pos (-x)) ht1 hone
    (fun k hk h h1 h2 h3 => by
      have := hstep (N₁ + k) (by omega) h h1 (by linarith) h3
      rw [min_eq_left h2] at this
      have heq : N₁ + (k + 1) = N₁ + k + 1 := by omega
      simp only [heq]
      linarith) N₂ le_rfl
  exact h.trans (max_le le_rfl (one_sub_pow_le_exp hc0 hc1 hN₂))

/-! ### 2. Elementary bounds on logarithms -/

private lemma one_le_log_of_sixteen_le {B : ℝ} (hB : 16 ≤ B) : 1 ≤ Real.log B := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_three]

/-- `log ⌈y⌉ ≤ log y + log B` for `y ≥ 1` and `B ≥ 2`. -/
private lemma log_ceil_le {y B : ℝ} (hy : 1 ≤ y) (hB : 2 ≤ B) :
    Real.log (Nat.ceil y : ℝ) ≤ Real.log y + Real.log B := by
  have hceil_pos : (0 : ℝ) < (Nat.ceil y : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (by linarith)
  have hceil : (Nat.ceil y : ℝ) ≤ y * B := by
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ y)).le
    nlinarith
  rw [← Real.log_mul (by linarith) (by linarith)]
  exact Real.log_le_log hceil_pos hceil

/-- `log(2 + R L^k) ≤ log(2 + R) + k log L`. -/
private lemma log_two_add_mul_pow_le {R L : ℕ} (hL : 1 ≤ L) (k : ℕ) :
    Real.log (2 + ((R * L ^ k : ℕ) : ℝ)) ≤ Real.log (2 + (R : ℝ)) + (k : ℝ) * Real.log (L : ℝ) := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hpow : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ hL1
  have hR : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  nlinarith

/-! ### 3. All short steps -/

/-- The iteration for one value of `B`: steps of side factor `L` with `log L ≤ ℓ log B` lead from
`A0 log B` to `B^(-D)`, and the total length is at most `((A0 + D) / c + 2) ℓ (log B)²`. -/
private lemma iterate_short_steps {H : ℕ → ℝ} {B D A0 c ell Cstar : ℝ} {R L : ℕ}
    (hB : 16 ≤ B) (hD : 0 ≤ D) (hA0 : 1 ≤ A0) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hR : 1 ≤ R) (hL : 1 ≤ L) (hlogL : Real.log (L : ℝ) ≤ ell * Real.log B)
    (hstep : ∀ (R' : ℕ) (h : ℝ), 1 ≤ R' → B ^ (-(D + 1)) < h → h < (A0 + 1) * Real.log B →
      H R' ≤ h → Real.log (2 + ((R' * L : ℕ) : ℝ)) ≤ Cstar * B →
      H (R' * L) ≤ h - c * min h 1)
    (hstart : H R ≤ A0 * Real.log B)
    (hsize : Real.log (2 + (R : ℝ)) + ((A0 + D) / c + 2) * ell * Real.log B ^ 2 ≤ Cstar * B) :
    ∃ L_s : ℕ, 1 ≤ L_s ∧
      Real.log (L_s : ℝ) ≤ ((A0 + D) / c + 2) * ell * Real.log B ^ 2 ∧
      H (R * L_s) ≤ B ^ (-D) := by
  have hB_pos : 0 < B := by linarith
  have hlog1 : 1 ≤ Real.log B := one_le_log_of_sixteen_le hB
  have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
  have hrpow : ∀ y : ℝ, B ^ (-y) = Real.exp (-(y * Real.log B)) := by
    intro y
    rw [Real.rpow_def_of_pos hB_pos]
    ring_nf
  obtain ⟨N₁, hN₁⟩ : ∃ n : ℕ, n = Nat.ceil (A0 * Real.log B / c) := ⟨_, rfl⟩
  obtain ⟨N₂, hN₂⟩ : ∃ n : ℕ, n = Nat.ceil (D * Real.log B / c) := ⟨_, rfl⟩
  have hN₁_ge : A0 * Real.log B / c ≤ (N₁ : ℝ) := hN₁ ▸ Nat.le_ceil _
  have hN₂_ge : D * Real.log B / c ≤ (N₂ : ℝ) := hN₂ ▸ Nat.le_ceil _
  have hN₁_le : (N₁ : ℝ) ≤ A0 * Real.log B / c + 1 :=
    hN₁ ▸ (Nat.ceil_lt_add_one (by positivity)).le
  have hN₂_le : (N₂ : ℝ) ≤ D * Real.log B / c + 1 :=
    hN₂ ▸ (Nat.ceil_lt_add_one (by positivity)).le
  have hcount : ((N₁ + N₂ : ℕ) : ℝ) ≤ ((A0 + D) / c + 2) * Real.log B := by
    have hsplit : ((A0 + D) / c + 2) * Real.log B =
        A0 * Real.log B / c + D * Real.log B / c + 2 * Real.log B := by ring
    push_cast
    linarith
  have hlength : ∀ k ≤ N₁ + N₂, (k : ℝ) * Real.log (L : ℝ) ≤
      ((A0 + D) / c + 2) * ell * Real.log B ^ 2 := by
    intro k hk
    have hk' : (k : ℝ) ≤ ((A0 + D) / c + 2) * Real.log B :=
      le_trans (by exact_mod_cast hk) hcount
    calc (k : ℝ) * Real.log (L : ℝ)
        ≤ (((A0 + D) / c + 2) * Real.log B) * (ell * Real.log B) :=
          mul_le_mul hk' hlogL hlogL_nn (by positivity)
      _ = ((A0 + D) / c + 2) * ell * Real.log B ^ 2 := by ring
  refine ⟨L ^ (N₁ + N₂), Nat.one_le_pow _ _ hL, ?_, ?_⟩
  · push_cast
    rw [Real.log_pow]
    exact hlength _ le_rfl
  · rw [hrpow]
    refine two_phases (u := fun k => H (R * L ^ k)) (hi := (A0 + 1) * Real.log B) hc0 hc1
      (by nlinarith) (by linarith) (by positivity) hN₁_ge hN₂_ge (by simpa using hstart) ?_
    intro k hk h hlow hhigh hbound
    have hassoc : R * L ^ (k + 1) = R * L ^ k * L := by rw [pow_succ, mul_assoc]
    have hsize_k : Real.log (2 + ((R * L ^ k * L : ℕ) : ℝ)) ≤ Cstar * B := by
      rw [← hassoc]
      have h1 := log_two_add_mul_pow_le (R := R) hL (k + 1)
      have h2 := hlength (k + 1) (by omega)
      linarith
    have hlow' : B ^ (-(D + 1)) < h := by
      refine lt_of_lt_of_le ?_ hlow
      rw [hrpow]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hnext := hstep (R * L ^ k) h (Nat.mul_pos hR (Nat.pow_pos hL)) hlow' hhigh hbound hsize_k
    simp only [hassoc]
    exact hnext

/-- **All short steps** (`[Liu, §6.9]`, TeX 807 to 814). From the one short step of `[Liu, §6.9]`: for
all `D ≥ 1` and `A0 ≥ 1` there is a constant `C` such that a bound `A0 log B` at side `R` becomes a
bound `B^(-D)` at a side `R L_s` with `log L_s ≤ C (log B)²`, provided that the largest side obeys
`[Liu, (6.2)]`. -/
theorem short_steps_of_liu (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (L_in : LiuPinnedCellInputs) {D A0 : ℝ} (hD : 1 ≤ D) (hA0 : 1 ≤ A0) :
    ∃ Cshort B0_min : ℝ, 0 ≤ Cshort ∧ 16 ≤ B0_min ∧
      ∀ (B0 : ℝ), B0_min ≤ B0 →
        let B_of : ℝ → ℝ := fun β => max B0 (1 + β * (M.repDim : ℝ))
        let Cstar : ℝ := 8 * Real.pi / (M.cG / 2) + 2
        ∀ β > 0, ∀ R : ℕ, 1 ≤ R →
          concretePinnedHessianSup M β R ≤ A0 * Real.log (B_of β) →
          Real.log (2 + (R : ℝ)) + Cshort * (Real.log (B_of β)) ^ 2 ≤ Cstar * B_of β →
          ∃ L_s : ℕ, 1 ≤ L_s ∧
            Real.log (L_s : ℝ) ≤ Cshort * (Real.log (B_of β)) ^ 2 ∧
            concretePinnedHessianSup M β (R * L_s) ≤ (B_of β) ^ (-D) := by
  obtain ⟨c_sh, hc_sh, hD_spec⟩ := L_in.liu_short_step M hM
  obtain ⟨J, _, hA0_spec⟩ := hD_spec (D + 1) (by linarith)
  obtain ⟨B0_min, hB0_min, hone_step⟩ := hA0_spec (A0 + 1) (by linarith)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 3 / 4 * min c_sh 1 := ⟨_, rfl⟩
  have hmin_pos : 0 < min c_sh 1 := lt_min hc_sh one_pos
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ 1 := by rw [hc]; linarith [min_le_right c_sh 1]
  have hc_le : c ≤ 3 / 4 * c_sh := by rw [hc]; linarith [min_le_left c_sh 1]
  refine ⟨((A0 + D) / c + 2) * (11 * (J : ℝ) + 1), B0_min, by positivity, hB0_min, ?_⟩
  intro B0 hB0
  dsimp only
  intro β hβ R hR hstart hsize
  have hB16 : 16 ≤ max B0 (1 + β * (M.repDim : ℝ)) :=
    (hB0_min.trans hB0).trans (le_max_left _ _)
  have hstep := hone_step B0 hB0 β hβ
  dsimp only at hstep
  generalize max B0 (1 + β * (M.repDim : ℝ)) = B at hB16 hstep hstart hsize ⊢
  have hpow : 1 ≤ B ^ (11 * J) := one_le_pow₀ (by linarith)
  have hL : 1 ≤ Nat.ceil (B ^ (11 * J)) := Nat.ceil_pos.mpr (by linarith)
  have hlogL : Real.log (Nat.ceil (B ^ (11 * J)) : ℝ) ≤ (11 * (J : ℝ) + 1) * Real.log B := by
    have h := log_ceil_le hpow (by linarith : (2 : ℝ) ≤ B)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  refine iterate_short_steps hB16 (by linarith) hA0 hc0 hc1 hR hL hlogL ?_
    hstart hsize
  intro R' h hR' hlow hhigh hbound hsize'
  have hnext := hstep R' h hR' hlow hhigh hbound hsize'
  have hh_pos : 0 < h := lt_trans (Real.rpow_pos_of_pos (by linarith) _) hlow
  have hmin : 0 ≤ min h 1 := le_min hh_pos.le zero_le_one
  have := mul_le_mul_of_nonneg_right hc_le hmin
  linarith

/-! ### 4. Percolation in terms of a decay rate -/

/-- A finite-volume expectation of an observable bounded by `normF` is bounded by `normF`. -/
private lemma norm_finVolExpect_le (M : PCMGroupRep) {β : ℝ} (G_sub : FiniteSubgraphData M β)
    {F : LocalObs M.G} {normF : ℝ} (hbd : BoundedObs normF F) (hnorm : 0 ≤ normF) :
    ‖finVolExpect M G_sub F‖ ≤ normF := by
  have hweight : ∀ η, 0 ≤ finVolBoltzmann M G_sub η := fun η => (Real.exp_pos _).le
  have hZ_nn : 0 ≤ finVolZ M G_sub := integral_nonneg hweight
  rcases hZ_nn.eq_or_lt with hZ | hZ
  · unfold finVolExpect
    rw [← hZ]
    simpa using hnorm
  · have hint : Integrable (finVolBoltzmann M G_sub) (M.productHaar {x // x ∈ G_sub.unpinned}) := by
      by_contra hnot
      have hzero : finVolZ M G_sub = 0 := integral_undef hnot
      exact hZ.ne' hzero
    have hnumerator : ‖∫ η : {x // x ∈ G_sub.unpinned} → M.G,
        ((finVolBoltzmann M G_sub η : ℝ) : ℂ) * F (G_sub.extendConfig η)
          ∂(M.productHaar {x // x ∈ G_sub.unpinned})‖ ≤ finVolZ M G_sub * normF := by
      have h := norm_integral_le_of_norm_le (hint.mul_const normF)
        (f := fun η => ((finVolBoltzmann M G_sub η : ℝ) : ℂ) * F (G_sub.extendConfig η))
        (Filter.Eventually.of_forall fun η => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hweight η)]
          exact mul_le_mul_of_nonneg_left (hbd _) (hweight η))
      rwa [integral_mul_const] at h
    unfold finVolExpect
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hZ.le, inv_mul_le_iff₀ hZ]
    exact hnumerator

/-- If a set of sites meets the pins, then its distance to the pins is zero. -/
private lemma separation_eq_zero_of_mem {A P : Finset LatticeSite} {r : ℕ} {x : LatticeSite}
    (hsep : SetsSeparatedBy A P r) (hxA : x ∈ A) (hxP : x ∈ P) : r = 0 := by
  have h := hsep x hxA x hxP
  simpa [latticeDist] using h

/-- A decay bound for sets of free sites, with a constant at least `1`, holds for all sets of sites:
if the set meets the pins, then the distance is zero and the bound is trivial. -/
private lemma decay_on_sites_of_decay_on_unpinned (M : PCMGroupRep) {β C C' a : ℝ}
    (hC : C ≤ C') (hC1 : 1 ≤ C')
    (hfree : ∀ (G_sub : FiniteSubgraphData M β) (A : Finset LatticeSite) (r : ℕ)
      (F : LocalObs M.G) (normF : ℝ),
      A ⊆ G_sub.unpinned → SetsSeparatedBy A G_sub.pins r →
      Measurable F → SupportedOn A F → BoundedObs normF F → 0 ≤ normF →
      HasZeroLeftAvg M F →
      ‖finVolExpect M G_sub F‖ ≤ C * (A.card : ℝ) * normF * Real.exp (-a * (r : ℝ))) :
    ∀ (G_sub : FiniteSubgraphData M β) (A : Finset LatticeSite) (r : ℕ)
      (F : LocalObs M.G) (normF : ℝ),
      A ⊆ G_sub.sites → SetsSeparatedBy A G_sub.pins r →
      Measurable F → SupportedOn A F → BoundedObs normF F → 0 ≤ normF →
      HasZeroLeftAvg M F →
      ‖finVolExpect M G_sub F‖ ≤ C' * (A.card : ℝ) * normF * Real.exp (-a * (r : ℝ)) := by
  intro G_sub A r F normF hA hsep hmeas hsupp hbd hnorm hzero
  by_cases hmeet : ∃ x ∈ A, x ∈ G_sub.pins
  · obtain ⟨x, hxA, hxP⟩ := hmeet
    have hr : r = 0 := separation_eq_zero_of_mem hsep hxA hxP
    have hcard : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨x, hxA⟩
    have hprod : 1 ≤ C' * (A.card : ℝ) := one_le_mul_of_one_le_of_one_le hC1 hcard
    calc ‖finVolExpect M G_sub F‖ ≤ normF := norm_finVolExpect_le M G_sub hbd hnorm
      _ ≤ C' * (A.card : ℝ) * normF := le_mul_of_one_le_left hnorm hprod
      _ = C' * (A.card : ℝ) * normF * Real.exp (-a * (r : ℝ)) := by simp [hr]
  · have hA' : A ⊆ G_sub.unpinned := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨hA hx, fun hxP => hmeet ⟨x, hx, hxP⟩⟩
    refine (hfree G_sub A r F normF hA' hsep hmeas hsupp hbd hnorm hzero).trans ?_
    gcongr

/-- The rate `a = c / (R ⌈B^y⌉)` satisfies `-log a ≤ log R + (y + 1 + |log c|) log B`. -/
private lemma neg_log_rate_le {B c y : ℝ} {R : ℕ} (hB : 16 ≤ B) (hc : 0 < c) (hy : 0 ≤ y)
    (hR : 1 ≤ R) :
    -Real.log (c / ((R : ℝ) * (Nat.ceil (B ^ y) : ℝ))) ≤
      Real.log (R : ℝ) + (y + 1 + |Real.log c|) * Real.log B := by
  have hB_pos : 0 < B := by linarith
  have hlog1 : 1 ≤ Real.log B := one_le_log_of_sixteen_le hB
  have hR_ne : (R : ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
  have hpow : 1 ≤ B ^ y := Real.one_le_rpow (by linarith) hy
  have hceil_ne : (Nat.ceil (B ^ y) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ceil_pos.mpr (by linarith)).ne'
  have hceil := log_ceil_le hpow (by linarith : (2 : ℝ) ≤ B)
  rw [Real.log_rpow hB_pos] at hceil
  rw [Real.log_div hc.ne' (mul_ne_zero hR_ne hceil_ne), Real.log_mul hR_ne hceil_ne]
  have habs : -Real.log c ≤ |Real.log c| * Real.log B :=
    (neg_le_abs _).trans (le_mul_of_one_le_right (abs_nonneg _) hlog1)
  linarith

/-- **The two inputs of `[Liu, §§6.9, 7]` in the form of the screening record.** The exponent `D0` of
`[Liu, Prop. 7.5]` comes first. Then, for every `A0`, all short steps lead from `A0 log B` to
`B^(-D0)` at a cost of at most `Cshort (log B)²`. Then, for every constant `Csize`, percolation applies
to each side `R` with both properties of `[Liu, (6.1)]`, and gives a decay rate `a` with
`-log a ≤ log R + Cperc log B`, for observables of zero left or zero right average. -/
theorem short_steps_and_percolation_of_liu (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (L_in : LiuPinnedCellInputs) :
    ∃ D0 : ℝ, 1 ≤ D0 ∧
      ∀ (A0 : ℝ), 1 ≤ A0 →
        ∃ Cshort : ℝ, 0 ≤ Cshort ∧
          ∀ (Csize : ℝ),
            ∃ Cperc Cscreen B0_min : ℝ, 0 ≤ Cperc ∧ 1 ≤ Cscreen ∧
              ∀ (B0 : ℝ), B0_min ≤ B0 →
                let B_of : ℝ → ℝ := fun β => max B0 (1 + β * (M.repDim : ℝ))
                let Cstar : ℝ := 8 * Real.pi / (M.cG / 2) + 2
                (∀ β > 0, ∀ R : ℕ, 1 ≤ R →
                  concretePinnedHessianSup M β R ≤ A0 * Real.log (B_of β) →
                  Real.log (2 + (R : ℝ)) + Cshort * (Real.log (B_of β)) ^ 2 ≤ Cstar * B_of β →
                  ∃ L_s : ℕ, 1 ≤ L_s ∧
                    Real.log (L_s : ℝ) ≤ Cshort * (Real.log (B_of β)) ^ 2 ∧
                    concretePinnedHessianSup M β (R * L_s) ≤ (B_of β) ^ (-D0)) ∧
                (∀ β > 0, ∀ R : ℕ, 1 ≤ R →
                  concretePinnedHessianSup M β R ≤ (B_of β) ^ (-D0) →
                  Real.log (R : ℝ) ≤ (8 * Real.pi / M.cG) * β +
                    Csize * Real.sqrt (B_of β * Real.log (B_of β)) →
                  ∃ a : ℝ, 0 < a ∧
                    -Real.log a ≤ Real.log (R : ℝ) + Cperc * Real.log (B_of β) ∧
                    ∀ (G_sub : FiniteSubgraphData M β) (A : Finset LatticeSite) (r : ℕ)
                      (F : LocalObs M.G) (normF : ℝ),
                      A ⊆ G_sub.sites → SetsSeparatedBy A G_sub.pins r →
                      Measurable F → SupportedOn A F → BoundedObs normF F → 0 ≤ normF →
                      HasZeroLeftOrRightAvg M F →
                      ‖finVolExpect M G_sub F‖ ≤
                        Cscreen * (A.card : ℝ) * normF * Real.exp (-a * (r : ℝ))) := by
  obtain ⟨D0, hD0, hperc_spec⟩ := L_in.liu_prop_7_5 M hM
  refine ⟨D0, hD0, fun A0 hA0 => ?_⟩
  obtain ⟨Cshort, B0_short, hCshort, _, hshort⟩ := short_steps_of_liu M hM L_in hD0 hA0
  refine ⟨Cshort, hCshort, fun Csize => ?_⟩
  obtain ⟨C0, C, c, B0_perc, hC0, _, hc, hB0_perc, hperc⟩ :=
    hperc_spec (max Csize 0) (le_max_right _ _)
  refine ⟨D0 + C0 + 1 + |Real.log c|, max C 1, max B0_short B0_perc, by positivity,
    le_max_right _ _, ?_⟩
  intro B0 hB0
  refine ⟨hshort B0 ((le_max_left _ _).trans hB0), ?_⟩
  dsimp only
  intro β hβ R hR hhess hsize
  have hB0' : B0_perc ≤ B0 := (le_max_right _ _).trans hB0
  have hB16 : 16 ≤ max B0 (1 + β * (M.repDim : ℝ)) :=
    (hB0_perc.trans hB0').trans (le_max_left _ _)
  have hdecay := hperc B0 hB0' β hβ
  dsimp only at hdecay
  generalize max B0 (1 + β * (M.repDim : ℝ)) = B at hB16 hdecay hhess hsize ⊢
  have hsize' : Real.log (R : ℝ) ≤ (8 * Real.pi / M.cG) * β +
      max Csize 0 * Real.sqrt (B * Real.log B) := by
    have := mul_le_mul_of_nonneg_right (le_max_left Csize 0) (Real.sqrt_nonneg (B * Real.log B))
    linarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hceil_pos : (0 : ℝ) < (Nat.ceil (B ^ (D0 + C0)) : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨c / ((R : ℝ) * (Nat.ceil (B ^ (D0 + C0)) : ℝ)), by positivity,
    neg_log_rate_le hB16 hc (by linarith) hR, ?_⟩
  refine decay_zeroLeftOrRightAvg_of_zeroLeftAvg M
    (decay_on_sites_of_decay_on_unpinned M (le_max_left C 1) (le_max_right C 1) ?_)
  intro G_sub A r F normF hA hsep hmeas hsupp hbd hnorm hzero
  have h := hdecay R hR hsize' hhess G_sub A r F normF hA hsep hmeas hsupp hbd hnorm hzero
  have hexponent : -(c * (r : ℝ) / ((R : ℝ) * (Nat.ceil (B ^ (D0 + C0)) : ℝ))) =
      -(c / ((R : ℝ) * (Nat.ceil (B ^ (D0 + C0)) : ℝ))) * (r : ℝ) := by ring
  rwa [hexponent] at h

end PCMMassGap
