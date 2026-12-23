-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.TorusPeriodizedOperators30B
public import PCMMassGap.Proofs.GaussianWickAndSchur30B
public import PCMMassGap.Proofs.CoeffListOrbitAndBlockStep30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Midpoint-Compensated Kinetic Packets `(Dir - K_h)/2`, Second-Moment Conservation & Exact Doubled Affine Shift

Pure-Lean formalization (standard axioms only) of the quadratic kinetic compensation
and affine-shift bookkeeping needed for both Section 3 (`v1.tex:884–902, 1196–1228`) and
Section 4 (`v1.tex:1468–1535`):

1. **Exact Second-Moment Conservation of `fam.K h` (`M_h(a) = -2 ‖a‖²`):**
   - `fam_K_even`: exact reflection symmetry `fam.K h (0, 0) (-z) = fam.K h (0, 0) z`.
   - `fam_P_affine_sq_decomp`: exact decomposition of `(P_h (a · ·)²)(x)` into
     `(a · ((x - c_L) / L))² + per_h(x)` with `L ℤ²`-periodic bounded remainder `per_h`.
   - `fam_K_second_moment_invariant`: exact induction on `h` via `fam.KP_eq_Qstar_Knext` proving
     `∑' z, fam.K h (0, 0) z * (a₁ z₁ + a₂ z₂)² = -2 (a₁² + a₂²)` for EVERY `h : ℕ` and `a : ℝ × ℝ`.
   - `fam_K_second_moment_tensor`: immediate isotropic tensor consequences
     `∑' z, k_h(z) z₁² = -2`, `∑' z, k_h(z) z₂² = -2`, `∑' z, k_h(z) z₁ z₂ = 0`,
     and `∑' z, k_h(z) (z₁² + z₂²) = -4`.
2. **Exact Torus Midpoint-Compensated Packet Representation of `(Dir - K_h) / 2`:**
   - `midR z := (z.1 / 2, z.2 / 2)`, `midS z := (z.1 / 2 - z.1, z.2 / 2 - z.2)` (`midR z - midS z = z`).
   - `torusQuadPacket n v o r s`: exact compensated degree-2 quadratic packet on `TorusSite n`.
   - `midpoint_packet_algebra`: exact pointwise algebraic identity expressing
     `(v(o + r) - v(o + s))² - ‖z‖² S_o` as `(r, r) + (s, s) - 2 (r, s)` in compensated packets.
   - `torusK_quad_eq_neg_half_diff_sq`: exact finite-torus representation
     `⟨v, torusK fam h n v⟩ = -(1/2) ∑' z, k_h(z) ∑ o, (v(o + z) - v(o))²`.
   - `torus_dir_sub_K_half_eq_midpoint_packets`: exact finite-torus identity
     `(torusDirichletEnergy n v - ⟨v, torusK fam h n v⟩) / 2 = (1/4) ∑' z, k_h(z) ∑ o, [packet(r,r) + packet(s,s) - 2 packet(r,s)]`.
3. **Exact `quadCoeffNorm (fam.m_op / 2)` Bounds, Exponential Cauchy Tail & `L^{-h}` History Difference:**
   - `kineticCompList fam h R : QuadCoeffList`: finitely supported compensated packet truncation on `|z|₁ ≤ R`.
   - `midpoint_packet_weight_le`: exact bound at `σ = μ / 2` leaving a full `exp(-(μ / 4) |z|₁)` tail margin:
     `w(r,r) + w(s,s) + 2 w(r,s) ≤ 4 * exp(3 μ / 2) * (64 + 128 / μ²) * exp((3 μ / 4) |z|₁)`.
   - `kineticCompList_norm_le`: uniform-in-`h, R` norm bound in `quadCoeffNorm (fam.m_op / 2)`.
   - `kineticCompList_cauchy_tail_le`: exponential truncation tail `≤ C_mid * famKExpConst * exp(-(fam.m_op / 4) R₁)`
     for all `R₁ ≤ R₂`.
   - `kineticCompList_hist_diff_le`: uniform `L^{-h}` history-difference bound in `quadCoeffNorm (fam.m_op / 2)`
     for all `h ≤ hbar` and all `R`.
4. **Exact Doubled Affine Kinetic Trace Identity (`+(3 d / 2) ∑_{h < s} α_h`):**
   - `exact_doubled_affine_kinetic_shift`: chains `GaussianWickAndSchur30B.exact_doubled_layer_kinetic_expect`
     to prove that replacing `α_h Dir/2` with `α_h K_{h+1}/2` (keeping `α_h (Dir - K_{h+1})/2` in the
     compensated quadratic list) shifts the doubled expectation of `-∑_{h < s} (α_h / 2) ⟨X_{s-1-h}, K_{h+1} X_{s-1-h}⟩`
     by EXACTLY `+(3 * M.dim / 2) * ∑_{h < s} α_h` with zero error.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Exact Second-Moment Conservation of `fam.K h` (`M_h(a) = -2 ‖a‖²`) -/

private lemma sq_le_two_div_sq_exp_kc {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    t ^ 2 ≤ (2 / μ ^ 2) * Real.exp (μ * t) := by
  have hmt : 0 ≤ μ * t := mul_nonneg hμ.le ht
  have hexp := Real.sum_le_exp_of_nonneg hmt 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hexp
  have hsq : (μ * t) ^ 2 / 2 ≤ Real.exp (μ * t) := by norm_num at hexp; linarith
  have hmul : t ^ 2 * μ ^ 2 ≤ 2 * Real.exp (μ * t) := by
    have : (μ * t) ^ 2 = t ^ 2 * μ ^ 2 := by ring
    linarith
  calc t ^ 2 = (t ^ 2 * μ ^ 2) / μ ^ 2 := by field_simp [hμ.ne']
    _ ≤ (2 * Real.exp (μ * t)) / μ ^ 2 := div_le_div_of_nonneg_right hmul (sq_nonneg μ)
    _ = (2 / μ ^ 2) * Real.exp (μ * t) := by ring

private lemma abs_le_one_div_exp_kc {μ t : ℝ} (hμ : 0 < μ) (_ht : 0 ≤ t) :
    t ≤ (1 / μ) * Real.exp (μ * t) := by
  have h1 : 1 + μ * t ≤ Real.exp (μ * t) := by linarith [Real.add_one_le_exp (μ * t)]
  have h2 : t * μ ≤ Real.exp (μ * t) := by linarith
  calc t = (t * μ) / μ := by field_simp [hμ.ne']
    _ ≤ Real.exp (μ * t) / μ := div_le_div_of_nonneg_right h2 hμ.le
    _ = (1 / μ) * Real.exp (μ * t) := by ring

/-- Exact reflection symmetry `fam.K h (0, 0) (-z) = fam.K h (0, 0) z`. -/
public lemma fam_K_even {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (z : LatticeSite) :
    fam.K h (0, 0) (-z.1, -z.2) = fam.K h (0, 0) z := by
  have hti := (fam_trans_inv hL fam h).1 z (0, 0) (-z.1, -z.2)
  have h1 : latAdd (0, 0) z = z := by cases z; simp [latAdd]
  have h2 : latAdd (-z.1, -z.2) z = (0, 0) := by simp [latAdd]
  rw [h1, h2] at hti
  rw [← hti, fam.K_symm]

/-- Helper: `|a₁ z₁ + a₂ z₂| ≤ (|a₁| + |a₂|) * latDist (0, 0) z`. -/
private lemma abs_dot_le_latDist (a : ℝ × ℝ) (z : LatticeSite) :
    |a.1 * (z.1 : ℝ) + a.2 * (z.2 : ℝ)| ≤ (|a.1| + |a.2|) * latDist (0, 0) z := by
  have h1 : |a.1 * (z.1 : ℝ) + a.2 * (z.2 : ℝ)| ≤ |a.1| * |(z.1 : ℝ)| + |a.2| * |(z.2 : ℝ)| := by
    calc |a.1 * (z.1 : ℝ) + a.2 * (z.2 : ℝ)|
        ≤ |a.1 * (z.1 : ℝ)| + |a.2 * (z.2 : ℝ)| := abs_add_le _ _
      _ = |a.1| * |(z.1 : ℝ)| + |a.2| * |(z.2 : ℝ)| := by rw [abs_mul, abs_mul]
  have h2 : latDist (0, 0) z = |(z.1 : ℝ)| + |(z.2 : ℝ)| := by
    unfold latDist; simp [abs_neg]
  rw [h2]
  nlinarith [abs_nonneg a.1, abs_nonneg a.2, abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ)]

/-- Helper: summability of `|fam.K h (0, 0) z| * (latDist (0, 0) z)^2` and linear/quadratic weights. -/
private lemma fam_K_sq_dist_summable {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (x : LatticeSite) :
    Summable (fun z : LatticeSite => |fam.K h x z| * (latDist x z) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun z => ?_)
    ((fam_K_exp_tsum fam h x).1.mul_left (2 / fam.m_op ^ 2))
  have hd : 0 ≤ latDist x z := by unfold latDist; positivity
  have hsq := sq_le_two_div_sq_exp_kc fam.hm_op hd
  calc |fam.K h x z| * (latDist x z) ^ 2
      ≤ |fam.K h x z| * ((2 / fam.m_op ^ 2) * Real.exp (fam.m_op * latDist x z)) :=
        mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
    _ = (2 / fam.m_op ^ 2) * (|fam.K h x z| * Real.exp (fam.m_op * latDist x z)) := by ring

private lemma fam_K_lin_dist_summable {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (x : LatticeSite) :
    Summable (fun z : LatticeSite => |fam.K h x z| * latDist x z) := by
  refine Summable.of_nonneg_of_le (fun _ => by unfold latDist; positivity) (fun z => ?_)
    ((fam_K_exp_tsum fam h x).1.mul_left (1 / fam.m_op))
  have hd : 0 ≤ latDist x z := by unfold latDist; positivity
  have hlin := abs_le_one_div_exp_kc fam.hm_op hd
  calc |fam.K h x z| * latDist x z
      ≤ |fam.K h x z| * ((1 / fam.m_op) * Real.exp (fam.m_op * latDist x z)) :=
        mul_le_mul_of_nonneg_left hlin (abs_nonneg _)
    _ = (1 / fam.m_op) * (|fam.K h x z| * Real.exp (fam.m_op * latDist x z)) := by ring

private lemma fam_K_abs_summable_kc {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (x : LatticeSite) :
    Summable (fun z : LatticeSite => |fam.K h x z|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_) (fam_K_exp_tsum fam h x).1
  have hd : 0 ≤ latDist x z := by unfold latDist; positivity
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg fam.hm_op.le hd))

private lemma fam_P_exp_tsum_kc {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (x : LatticeSite) :
    Summable (fun y : LatticeSite => |fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y)) ∧
    ∑' y : LatticeSite, |fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y) ≤ fam.C0 :=
  ⟨summable_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 x),
   Real.tsum_le_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 x)⟩

private lemma fam_P_abs_summable_kc {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (x : LatticeSite) :
    Summable (fun y : LatticeSite => |fam.P h x y|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) (fam_P_exp_tsum_kc fam h x).1
  have hd : 0 ≤ siteDistToCoarse L x y := by unfold siteDistToCoarse; positivity
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg fam.hm_op.le hd))

private lemma fam_P_dist_sq_summable {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (x : LatticeSite) :
    Summable (fun y : LatticeSite => |fam.P h x y| * (siteDistToCoarse L x y) ^ 2) ∧
    ∑' y : LatticeSite, |fam.P h x y| * (siteDistToCoarse L x y) ^ 2 ≤ (2 / fam.m_op ^ 2) * fam.C0 := by
  have hle : ∀ y : LatticeSite,
      |fam.P h x y| * (siteDistToCoarse L x y) ^ 2 ≤
        (2 / fam.m_op ^ 2) * (|fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y)) := by
    intro y
    have hd : 0 ≤ siteDistToCoarse L x y := by unfold siteDistToCoarse; positivity
    have hsq := sq_le_two_div_sq_exp_kc fam.hm_op hd
    calc |fam.P h x y| * (siteDistToCoarse L x y) ^ 2
        ≤ |fam.P h x y| * ((2 / fam.m_op ^ 2) * Real.exp (fam.m_op * siteDistToCoarse L x y)) :=
          mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
      _ = _ := by ring
  have hs : Summable (fun y : LatticeSite => |fam.P h x y| * (siteDistToCoarse L x y) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle ((fam_P_exp_tsum_kc fam h x).1.mul_left _)
  refine ⟨hs, ?_⟩
  calc ∑' y : LatticeSite, |fam.P h x y| * (siteDistToCoarse L x y) ^ 2
      ≤ ∑' y : LatticeSite, (2 / fam.m_op ^ 2) * (|fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y)) :=
        hs.tsum_le_tsum hle ((fam_P_exp_tsum_kc fam h x).1.mul_left _)
    _ = (2 / fam.m_op ^ 2) * ∑' y : LatticeSite, |fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y) :=
        tsum_mul_left
    _ ≤ (2 / fam.m_op ^ 2) * fam.C0 :=
        mul_le_mul_of_nonneg_left (fam_P_exp_tsum_kc fam h x).2 (by positivity)

private lemma fam_P_dist_lin_summable {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (x : LatticeSite) :
    Summable (fun y : LatticeSite => |fam.P h x y| * siteDistToCoarse L x y) := by
  refine Summable.of_nonneg_of_le (fun _ => by unfold siteDistToCoarse; positivity) (fun y => ?_)
    ((fam_P_exp_tsum_kc fam h x).1.mul_left (1 / fam.m_op))
  have hd : 0 ≤ siteDistToCoarse L x y := by unfold siteDistToCoarse; positivity
  have hlin := abs_le_one_div_exp_kc fam.hm_op hd
  calc |fam.P h x y| * siteDistToCoarse L x y
      ≤ |fam.P h x y| * ((1 / fam.m_op) * Real.exp (fam.m_op * siteDistToCoarse L x y)) :=
        mul_le_mul_of_nonneg_left hlin (abs_nonneg _)
    _ = (1 / fam.m_op) * (|fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y)) := by ring

/-- Exact centered affine-square decomposition under `fam.P h`:
`∑' y, P_h(x, y) (a · y)² = (a · ((x - c_L)/L))² + per_h(x)`, where `per_h` is `L ℤ²`-periodic
and uniformly bounded! -/
public theorem fam_P_affine_sq_decomp {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (a : ℝ × ℝ) :
    let cx : LatticeSite → ℝ × ℝ := fun x =>
      (((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ), ((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ))
    let per : LatticeSite → ℝ := fun x =>
      ∑' y : LatticeSite, fam.P h x y *
        (a.1 * ((y.1 : ℝ) - (cx x).1) + a.2 * ((y.2 : ℝ) - (cx x).2)) ^ 2
    (∀ x : LatticeSite,
      Summable (fun y : LatticeSite => |fam.P h x y * (a.1 * (y.1 : ℝ) + a.2 * (y.2 : ℝ)) ^ 2|) ∧
      ∑' y : LatticeSite, fam.P h x y * (a.1 * (y.1 : ℝ) + a.2 * (y.2 : ℝ)) ^ 2 =
        (a.1 * (cx x).1 + a.2 * (cx x).2) ^ 2 + per x) ∧
    (∀ x b : LatticeSite, per (latAdd x (latScale (L : ℤ) b)) = per x) ∧
    (∀ x : LatticeSite, |per x| ≤ (|a.1| + |a.2|) ^ 2 * ((2 / fam.m_op ^ 2) * fam.C0)) := by
  intro cx per
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have h1st : ∀ x : LatticeSite,
      (∑' y : LatticeSite, fam.P h x y * ((y.1 : ℝ) - (cx x).1) = 0) ∧
      (∑' y : LatticeSite, fam.P h x y * ((y.2 : ℝ) - (cx x).2) = 0) := by
    intro x
    have hPabs := fam_P_abs_summable_kc fam h x
    have hPlin := fam_P_dist_lin_summable fam h x
    have hs1 : Summable (fun y : LatticeSite => fam.P h x y * ((y.1 : ℝ) - (cx x).1)) := by
      refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) hPlin)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      unfold siteDistToCoarse cx; dsimp only []
      rw [abs_sub_comm]; linarith [abs_nonneg (((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ) - (y.2 : ℝ))]
    have hs2 : Summable (fun y : LatticeSite => fam.P h x y * ((y.2 : ℝ) - (cx x).2)) := by
      refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) hPlin)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      unfold siteDistToCoarse cx; dsimp only []
      rw [abs_sub_comm]; linarith [abs_nonneg (((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ) - (y.1 : ℝ))]
    constructor
    · have hmul : (L : ℝ) * ∑' y : LatticeSite, fam.P h x y * ((y.1 : ℝ) - (cx x).1) = 0 := by
        rw [← tsum_mul_left]
        have heq : (fun y : LatticeSite => (L : ℝ) * (fam.P h x y * ((y.1 : ℝ) - (cx x).1))) =
            fun y => fam.P h x y * ((L : ℝ) * (y.1 : ℝ) + blockCenterOffset L) -
              (x.1 : ℝ) * fam.P h x y := by
          ext y; dsimp only [cx]; field_simp [hLpos.ne']; ring
        have hs_aff : Summable (fun y : LatticeSite => fam.P h x y * ((L : ℝ) * (y.1 : ℝ) + blockCenterOffset L)) := by
          have hsub : (fun y : LatticeSite => fam.P h x y * ((L : ℝ) * (y.1 : ℝ) + blockCenterOffset L)) =
              fun y => (L : ℝ) * (fam.P h x y * ((y.1 : ℝ) - (cx x).1)) + (x.1 : ℝ) * fam.P h x y := by
            ext y; dsimp only [cx]; field_simp [hLpos.ne']; ring
          rw [hsub]; exact (hs1.mul_left (L : ℝ)).add ((Summable.of_abs hPabs).mul_left (x.1 : ℝ))
        rw [heq, hs_aff.tsum_sub ((Summable.of_abs hPabs).mul_left (x.1 : ℝ)),
          fam.P_affine_x h x, tsum_mul_left, fam.P_constant_one h x]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hLpos.ne'
    · have hmul : (L : ℝ) * ∑' y : LatticeSite, fam.P h x y * ((y.2 : ℝ) - (cx x).2) = 0 := by
        rw [← tsum_mul_left]
        have heq : (fun y : LatticeSite => (L : ℝ) * (fam.P h x y * ((y.2 : ℝ) - (cx x).2))) =
            fun y => fam.P h x y * ((L : ℝ) * (y.2 : ℝ) + blockCenterOffset L) -
              (x.2 : ℝ) * fam.P h x y := by
          ext y; dsimp only [cx]; field_simp [hLpos.ne']; ring
        have hs_aff : Summable (fun y : LatticeSite => fam.P h x y * ((L : ℝ) * (y.2 : ℝ) + blockCenterOffset L)) := by
          have hsub : (fun y : LatticeSite => fam.P h x y * ((L : ℝ) * (y.2 : ℝ) + blockCenterOffset L)) =
              fun y => (L : ℝ) * (fam.P h x y * ((y.2 : ℝ) - (cx x).2)) + (x.2 : ℝ) * fam.P h x y := by
            ext y; dsimp only [cx]; field_simp [hLpos.ne']; ring
          rw [hsub]; exact (hs2.mul_left (L : ℝ)).add ((Summable.of_abs hPabs).mul_left (x.2 : ℝ))
        rw [heq, hs_aff.tsum_sub ((Summable.of_abs hPabs).mul_left (x.2 : ℝ)),
          fam.P_affine_y h x, tsum_mul_left, fam.P_constant_one h x]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hLpos.ne'
  have hper_abs : ∀ (x y : LatticeSite),
      |fam.P h x y * (a.1 * ((y.1 : ℝ) - (cx x).1) + a.2 * ((y.2 : ℝ) - (cx x).2)) ^ 2| ≤
        (|a.1| + |a.2|) ^ 2 * (|fam.P h x y| * (siteDistToCoarse L x y) ^ 2) := by
    intro x y
    rw [abs_mul, abs_of_nonneg (sq_nonneg (a.1 * ((y.1 : ℝ) - (cx x).1) + a.2 * ((y.2 : ℝ) - (cx x).2)))]
    have hdot : |a.1 * ((y.1 : ℝ) - (cx x).1) + a.2 * ((y.2 : ℝ) - (cx x).2)| ≤
        (|a.1| + |a.2|) * siteDistToCoarse L x y := by
      have htri : |a.1 * ((y.1 : ℝ) - (cx x).1) + a.2 * ((y.2 : ℝ) - (cx x).2)| ≤
          |a.1| * |(y.1 : ℝ) - (cx x).1| + |a.2| * |(y.2 : ℝ) - (cx x).2| := by
        calc _ ≤ |a.1 * ((y.1 : ℝ) - (cx x).1)| + |a.2 * ((y.2 : ℝ) - (cx x).2)| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul]
      have hd : siteDistToCoarse L x y = |(y.1 : ℝ) - (cx x).1| + |(y.2 : ℝ) - (cx x).2| := by
        unfold siteDistToCoarse cx; dsimp only []; rw [abs_sub_comm, abs_sub_comm _ (y.2 : ℝ)]
      rw [hd]
      nlinarith [abs_nonneg a.1, abs_nonneg a.2, abs_nonneg ((y.1 : ℝ) - (cx x).1), abs_nonneg ((y.2 : ℝ) - (cx x).2)]
    have hsq : (a.1 * ((y.1 : ℝ) - (cx x).1) + a.2 * ((y.2 : ℝ) - (cx x).2)) ^ 2 ≤
        ((|a.1| + |a.2|) * siteDistToCoarse L x y) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdot 2
    calc |fam.P h x y| * (a.1 * ((y.1 : ℝ) - (cx x).1) + a.2 * ((y.2 : ℝ) - (cx x).2)) ^ 2
        ≤ |fam.P h x y| * ((|a.1| + |a.2|) * siteDistToCoarse L x y) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
      _ = (|a.1| + |a.2|) ^ 2 * (|fam.P h x y| * (siteDistToCoarse L x y) ^ 2) := by ring
  refine ⟨fun x => ?_, fun x b => ?_, fun x => ?_⟩
  · have hPabs := fam_P_abs_summable_kc fam h x
    have hPlin := fam_P_dist_lin_summable fam h x
    have hPsq := (fam_P_dist_sq_summable fam h x).1
    have hs_per_abs : Summable (fun y : LatticeSite =>
        |fam.P h x y * (a.1 * ((y.1 : ℝ) - (cx x).1) + a.2 * ((y.2 : ℝ) - (cx x).2)) ^ 2|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hper_abs x) (hPsq.mul_left _)
    have hs_lin1 : Summable (fun y : LatticeSite => fam.P h x y * ((y.1 : ℝ) - (cx x).1)) := by
      refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) hPlin)
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      unfold siteDistToCoarse cx; dsimp only []
      rw [abs_sub_comm]; linarith [abs_nonneg (((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ) - (y.2 : ℝ))]
    have hs_lin2 : Summable (fun y : LatticeSite => fam.P h x y * ((y.2 : ℝ) - (cx x).2)) := by
      refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) hPlin)
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      unfold siteDistToCoarse cx; dsimp only []
      rw [abs_sub_comm]; linarith [abs_nonneg (((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ) - (y.1 : ℝ))]
    have hsplit : ∀ y : LatticeSite,
        fam.P h x y * (a.1 * (y.1 : ℝ) + a.2 * (y.2 : ℝ)) ^ 2 =
        (a.1 * (cx x).1 + a.2 * (cx x).2) ^ 2 * fam.P h x y +
        (2 * (a.1 * (cx x).1 + a.2 * (cx x).2) * a.1) * (fam.P h x y * ((y.1 : ℝ) - (cx x).1)) +
        (2 * (a.1 * (cx x).1 + a.2 * (cx x).2) * a.2) * (fam.P h x y * ((y.2 : ℝ) - (cx x).2)) +
        fam.P h x y * (a.1 * ((y.1 : ℝ) - (cx x).1) + a.2 * ((y.2 : ℝ) - (cx x).2)) ^ 2 := by
      intro y; ring
    have hs_abs : Summable (fun y : LatticeSite => |fam.P h x y * (a.1 * (y.1 : ℝ) + a.2 * (y.2 : ℝ)) ^ 2|) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_)
        ((hPabs.mul_left (2 * (a.1 * (cx x).1 + a.2 * (cx x).2) ^ 2)).add (hs_per_abs.mul_left 2))
      rw [abs_mul, abs_of_nonneg (sq_nonneg (a.1 * (y.1 : ℝ) + a.2 * (y.2 : ℝ))),
        abs_mul, abs_of_nonneg (sq_nonneg (a.1 * ((y.1 : ℝ) - (cx x).1) + a.2 * ((y.2 : ℝ) - (cx x).2)))]
      have hsq : (a.1 * (y.1 : ℝ) + a.2 * (y.2 : ℝ)) ^ 2 ≤
          2 * (a.1 * (cx x).1 + a.2 * (cx x).2) ^ 2 +
          2 * (a.1 * ((y.1 : ℝ) - (cx x).1) + a.2 * ((y.2 : ℝ) - (cx x).2)) ^ 2 := by
        nlinarith [sq_nonneg ((a.1 * (cx x).1 + a.2 * (cx x).2) -
          (a.1 * ((y.1 : ℝ) - (cx x).1) + a.2 * ((y.2 : ℝ) - (cx x).2)))]
      calc |fam.P h x y| * (a.1 * (y.1 : ℝ) + a.2 * (y.2 : ℝ)) ^ 2
          ≤ |fam.P h x y| * (2 * (a.1 * (cx x).1 + a.2 * (cx x).2) ^ 2 +
              2 * (a.1 * ((y.1 : ℝ) - (cx x).1) + a.2 * ((y.2 : ℝ) - (cx x).2)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
        _ = _ := by ring
    refine ⟨hs_abs, ?_⟩
    simp_rw [hsplit]
    have h0 := (Summable.of_abs hPabs).mul_left ((a.1 * (cx x).1 + a.2 * (cx x).2) ^ 2)
    have h1 := hs_lin1.mul_left (2 * (a.1 * (cx x).1 + a.2 * (cx x).2) * a.1)
    have h2 := hs_lin2.mul_left (2 * (a.1 * (cx x).1 + a.2 * (cx x).2) * a.2)
    have h3 := Summable.of_abs hs_per_abs
    rw [((h0.add h1).add h2).tsum_add h3, (h0.add h1).tsum_add h2, h0.tsum_add h1,
      tsum_mul_left, tsum_mul_left, tsum_mul_left, fam.P_constant_one h x, (h1st x).1, (h1st x).2]
    dsimp only [per]; ring
  · dsimp only [per]
    let eShift : LatticeSite ≃ LatticeSite :=
      { toFun := fun y => latAdd y b
        invFun := fun y => latAdd y (-b.1, -b.2)
        left_inv := fun ⟨y1, y2⟩ => by simp [latAdd]
        right_inv := fun ⟨y1, y2⟩ => by simp [latAdd] }
    rw [← eShift.tsum_eq]
    refine tsum_congr fun y => ?_
    change fam.P h (latAdd x (latScale (L : ℤ) b)) (latAdd y b) *
      (a.1 * (((latAdd y b).1 : ℝ) - (cx (latAdd x (latScale (L : ℤ) b))).1) +
       a.2 * (((latAdd y b).2 : ℝ) - (cx (latAdd x (latScale (L : ℤ) b))).2)) ^ 2 = _
    rw [(fam_trans_inv hL fam h).2.2 b x y]
    have hdx : ((latAdd y b).1 : ℝ) - (cx (latAdd x (latScale (L : ℤ) b))).1 = (y.1 : ℝ) - (cx x).1 := by
      dsimp only [latAdd, latScale, cx]; push_cast; field_simp [hLpos.ne']; ring
    have hdy : ((latAdd y b).2 : ℝ) - (cx (latAdd x (latScale (L : ℤ) b))).2 = (y.2 : ℝ) - (cx x).2 := by
      dsimp only [latAdd, latScale, cx]; push_cast; field_simp [hLpos.ne']; ring
    rw [hdx, hdy]
  · have hPsq := fam_P_dist_sq_summable fam h x
    have hs_per_abs : Summable (fun y : LatticeSite =>
        |fam.P h x y * (a.1 * ((y.1 : ℝ) - (cx x).1) + a.2 * ((y.2 : ℝ) - (cx x).2)) ^ 2|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hper_abs x) (hPsq.1.mul_left _)
    have hnorm : |per x| ≤ ∑' y : LatticeSite,
        |fam.P h x y * (a.1 * ((y.1 : ℝ) - (cx x).1) + a.2 * ((y.2 : ℝ) - (cx x).2)) ^ 2| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (f := fun y : LatticeSite => fam.P h x y * (a.1 * ((y.1 : ℝ) - (cx x).1) + a.2 * ((y.2 : ℝ) - (cx x).2)) ^ 2)
        (by simpa only [Real.norm_eq_abs] using hs_per_abs)
    have hle1 : (∑' y : LatticeSite,
        |fam.P h x y * (a.1 * ((y.1 : ℝ) - (cx x).1) + a.2 * ((y.2 : ℝ) - (cx x).2)) ^ 2|) ≤
        (|a.1| + |a.2|) ^ 2 * ∑' y : LatticeSite, |fam.P h x y| * (siteDistToCoarse L x y) ^ 2 := by
      rw [← tsum_mul_left]
      exact hs_per_abs.tsum_le_tsum (hper_abs x) (hPsq.1.mul_left _)
    exact (hnorm.trans hle1).trans (mul_le_mul_of_nonneg_left hPsq.2 (sq_nonneg _))

/-- Helper: `∑ x ∈ fineBlockFinset L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) x = 1`. -/
private lemma sum_fineBlock_zero_blockAvg {L : ℕ} (hL : 6 ≤ L) :
    ∑ x ∈ fineBlockFinset L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) x = 1 := by
  have hbij : (∑ x ∈ fineBlockFinset L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) x) =
      ∑ p : Fin L × Fin L, smoothL5BumpWeight L p := by
    refine Finset.sum_bij (fun x hx =>
      (⟨x.1.toNat, by
          simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico, mul_zero, zero_add] at hx; omega⟩,
       ⟨x.2.toNat, by
          simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico, mul_zero, zero_add] at hx; omega⟩))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico, mul_zero, zero_add] at hx₁ hx₂
      have h1 := congrArg (fun p : Fin L × Fin L => p.1.val) heq
      have h2 := congrArg (fun p : Fin L × Fin L => p.2.val) heq
      dsimp only [] at h1 h2
      exact Prod.ext (by omega) (by omega)
    · intro p _
      refine ⟨((p.1.val : ℤ), (p.2.val : ℤ)), ?_, ?_⟩
      · simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico, mul_zero, zero_add]
        exact ⟨⟨Nat.cast_nonneg _, Nat.cast_lt.mpr p.1.isLt⟩,
               ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr p.2.isLt⟩⟩
      · exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
    · intro x hx
      simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico, mul_zero, zero_add] at hx
      unfold blockAvgKernel
      have hc : (L : ℤ) * 0 ≤ x.1 ∧ x.1 < (L : ℤ) * 0 + (L : ℤ) ∧
          (L : ℤ) * 0 ≤ x.2 ∧ x.2 < (L : ℤ) * 0 + (L : ℤ) := by omega
      simp only [hc, and_self, ↓reduceIte]
      have hsub1 : (x.1 - (L : ℤ) * 0).toNat = x.1.toNat := by simp
      have hsub2 : (x.2 - (L : ℤ) * 0).toNat = x.2.toNat := by simp
      rw [hsub1, hsub2]
      exact blockAvgWeight_smoothL5Profile1D_eq hL (⟨x.1.toNat, by omega⟩, ⟨x.2.toNat, by omega⟩)
  rw [hbij]
  exact smoothL5BumpWeight_sum L hL

/-- Helper: summing an `L ℤ²`-periodic function over `fineBlockFinset L (0, 0)` is invariant under
ANY integer shift `d : LatticeSite`! -/
private lemma sum_fineBlock_periodic_shift {L : ℕ} (hL : 0 < L)
    (per : LatticeSite → ℝ)
    (hper : ∀ x b : LatticeSite, per (latAdd x (latScale (L : ℤ) b)) = per x)
    (d : LatticeSite) :
    ∑ x ∈ fineBlockFinset L (0, 0), per (latAdd x d) = ∑ x ∈ fineBlockFinset L (0, 0), per x := by
  have hL_z : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
  let f : LatticeSite → LatticeSite := fun x => ((x.1 + d.1) % (L : ℤ), (x.2 + d.2) % (L : ℤ))
  refine Finset.sum_bij (fun x _ => f x) ?_ ?_ ?_ ?_
  · intro x _
    simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico, mul_zero, zero_add, f]
    exact ⟨⟨Int.emod_nonneg _ hL_z.ne', Int.emod_lt_of_pos _ hL_z⟩,
           ⟨Int.emod_nonneg _ hL_z.ne', Int.emod_lt_of_pos _ hL_z⟩⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico, mul_zero, zero_add] at hx₁ hx₂
    have h1 : (x₁.1 + d.1) % (L : ℤ) = (x₂.1 + d.1) % (L : ℤ) := congrArg Prod.fst heq
    have h2 : (x₁.2 + d.2) % (L : ℤ) = (x₂.2 + d.2) % (L : ℤ) := congrArg Prod.snd heq
    have hd1 : (L : ℤ) ∣ (x₁.1 - x₂.1) := by
      have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1
      have hrew : x₁.1 + d.1 - (x₂.1 + d.1) = x₁.1 - x₂.1 := by ring
      rw [hrew] at this; exact Int.dvd_of_emod_eq_zero this
    have hd2 : (L : ℤ) ∣ (x₁.2 - x₂.2) := by
      have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h2
      have hrew : x₁.2 + d.2 - (x₂.2 + d.2) = x₁.2 - x₂.2 := by ring
      rw [hrew] at this; exact Int.dvd_of_emod_eq_zero this
    rcases hd1 with ⟨q1, hq1⟩; rcases hd2 with ⟨q2, hq2⟩
    have hq1_0 : q1 = 0 := by nlinarith
    have hq2_0 : q2 = 0 := by nlinarith
    exact Prod.ext (by nlinarith) (by nlinarith)
  · intro y hy
    simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico, mul_zero, zero_add] at hy
    refine ⟨((y.1 - d.1) % (L : ℤ), (y.2 - d.2) % (L : ℤ)), ?_, ?_⟩
    · simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico, mul_zero, zero_add]
      exact ⟨⟨Int.emod_nonneg _ hL_z.ne', Int.emod_lt_of_pos _ hL_z⟩,
             ⟨Int.emod_nonneg _ hL_z.ne', Int.emod_lt_of_pos _ hL_z⟩⟩
    · dsimp only [f]
      have h1 : ((y.1 - d.1) % (L : ℤ) + d.1) % (L : ℤ) = y.1 := by
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, sub_add_cancel,
          Int.emod_eq_of_lt hy.1.1 hy.1.2]
      have h2 : ((y.2 - d.2) % (L : ℤ) + d.2) % (L : ℤ) = y.2 := by
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, sub_add_cancel,
          Int.emod_eq_of_lt hy.2.1 hy.2.2]
      exact Prod.ext h1 h2
  · intro x _
    let b : LatticeSite := ((x.1 + d.1) / (L : ℤ), (x.2 + d.2) / (L : ℤ))
    have heq : latAdd (f x) (latScale (L : ℤ) b) = latAdd x d := by
      dsimp only [f, b, latAdd, latScale]
      exact Prod.ext (Int.emod_add_mul_ediv (x.1 + d.1) (L : ℤ))
        (Int.emod_add_mul_ediv (x.2 + d.2) (L : ℤ))
    rw [← heq, hper]

/-- Auxiliary fact 1 for Fubini: row-wise `y`-summability and bound for `|K_h(x, z) P_h(z, y) (a · y)²|`. -/
private lemma fam_KP_affine_sq_row_bound {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (a : ℝ × ℝ) (x z : LatticeSite) :
    let φ : LatticeSite → ℝ := fun y => (a.1 * (y.1 : ℝ) + a.2 * (y.2 : ℝ)) ^ 2
    let cz : ℝ × ℝ :=
      (((z.1 : ℝ) - blockCenterOffset L) / (L : ℝ), ((z.2 : ℝ) - blockCenterOffset L) / (L : ℝ))
    Summable (fun y : LatticeSite => |fam.K h x z * fam.P h z y * φ y|) ∧
    ∑' y : LatticeSite, |fam.K h x z * fam.P h z y * φ y| ≤
      |fam.K h x z| * (2 * (a.1 * cz.1 + a.2 * cz.2) ^ 2 * fam.C0 +
        2 * (|a.1| + |a.2|) ^ 2 * ((2 / fam.m_op ^ 2) * fam.C0)) := by
  intro φ cz
  have hPabs := fam_P_abs_summable_kc fam h z
  have hPsq := fam_P_dist_sq_summable fam h z
  have hPabs_le : ∑' y : LatticeSite, |fam.P h z y| ≤ fam.C0 := by
    have h1 : ∀ y : LatticeSite, |fam.P h z y| ≤ |fam.P h z y| * Real.exp (fam.m_op * siteDistToCoarse L z y) :=
      fun y => le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold siteDistToCoarse; positivity)))
    exact (hPabs.tsum_le_tsum h1 (fam_P_exp_tsum_kc fam h z).1).trans (fam_P_exp_tsum_kc fam h z).2
  have hpt : ∀ y : LatticeSite,
      |fam.K h x z * fam.P h z y * φ y| ≤
      |fam.K h x z| * ((2 * (a.1 * cz.1 + a.2 * cz.2) ^ 2) * |fam.P h z y| +
        (2 * (|a.1| + |a.2|) ^ 2) * (|fam.P h z y| * (siteDistToCoarse L z y) ^ 2)) := by
    intro y
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (a.1 * (y.1 : ℝ) + a.2 * (y.2 : ℝ)))]
    have hdot : |a.1 * ((y.1 : ℝ) - cz.1) + a.2 * ((y.2 : ℝ) - cz.2)| ≤
        (|a.1| + |a.2|) * siteDistToCoarse L z y := by
      have htri : |a.1 * ((y.1 : ℝ) - cz.1) + a.2 * ((y.2 : ℝ) - cz.2)| ≤
          |a.1| * |(y.1 : ℝ) - cz.1| + |a.2| * |(y.2 : ℝ) - cz.2| := by
        calc _ ≤ |a.1 * ((y.1 : ℝ) - cz.1)| + |a.2 * ((y.2 : ℝ) - cz.2)| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul]
      have hd : siteDistToCoarse L z y = |(y.1 : ℝ) - cz.1| + |(y.2 : ℝ) - cz.2| := by
        unfold siteDistToCoarse cz; dsimp only []; rw [abs_sub_comm, abs_sub_comm _ (y.2 : ℝ)]
      rw [hd]
      nlinarith [abs_nonneg a.1, abs_nonneg a.2, abs_nonneg ((y.1 : ℝ) - cz.1), abs_nonneg ((y.2 : ℝ) - cz.2)]
    have hsq1 : (a.1 * ((y.1 : ℝ) - cz.1) + a.2 * ((y.2 : ℝ) - cz.2)) ^ 2 ≤
        ((|a.1| + |a.2|) * siteDistToCoarse L z y) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdot 2
    have hsq2 : φ y ≤ 2 * (a.1 * cz.1 + a.2 * cz.2) ^ 2 +
        2 * ((|a.1| + |a.2|) * siteDistToCoarse L z y) ^ 2 := by
      dsimp only [φ]
      nlinarith [sq_nonneg ((a.1 * cz.1 + a.2 * cz.2) -
        (a.1 * ((y.1 : ℝ) - cz.1) + a.2 * ((y.2 : ℝ) - cz.2)))]
    calc |fam.K h x z| * |fam.P h z y| * φ y
        ≤ |fam.K h x z| * |fam.P h z y| * (2 * (a.1 * cz.1 + a.2 * cz.2) ^ 2 +
            2 * ((|a.1| + |a.2|) * siteDistToCoarse L z y) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq2 (by positivity)
      _ = _ := by ring
  have hdom_s : Summable (fun y : LatticeSite =>
      |fam.K h x z| * ((2 * (a.1 * cz.1 + a.2 * cz.2) ^ 2) * |fam.P h z y| +
        (2 * (|a.1| + |a.2|) ^ 2) * (|fam.P h z y| * (siteDistToCoarse L z y) ^ 2))) :=
    ((hPabs.mul_left _).add (hPsq.1.mul_left _)).mul_left _
  have hs_z : Summable (fun y : LatticeSite => |fam.K h x z * fam.P h z y * φ y|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hdom_s
  refine ⟨hs_z, ?_⟩
  have hstep1 := hs_z.tsum_le_tsum hpt hdom_s
  have hstep2 : ∑' y : LatticeSite,
        |fam.K h x z| * ((2 * (a.1 * cz.1 + a.2 * cz.2) ^ 2) * |fam.P h z y| +
          (2 * (|a.1| + |a.2|) ^ 2) * (|fam.P h z y| * (siteDistToCoarse L z y) ^ 2)) =
      |fam.K h x z| * ((2 * (a.1 * cz.1 + a.2 * cz.2) ^ 2) * (∑' y, |fam.P h z y|) +
        (2 * (|a.1| + |a.2|) ^ 2) * (∑' y, |fam.P h z y| * (siteDistToCoarse L z y) ^ 2)) := by
    rw [tsum_mul_left, (hPabs.mul_left _).tsum_add (hPsq.1.mul_left _), tsum_mul_left, tsum_mul_left]
  have hstep3 : |fam.K h x z| * ((2 * (a.1 * cz.1 + a.2 * cz.2) ^ 2) * (∑' y, |fam.P h z y|) +
        (2 * (|a.1| + |a.2|) ^ 2) * (∑' y, |fam.P h z y| * (siteDistToCoarse L z y) ^ 2)) ≤
      |fam.K h x z| * (2 * (a.1 * cz.1 + a.2 * cz.2) ^ 2 * fam.C0 +
        2 * (|a.1| + |a.2|) ^ 2 * ((2 / fam.m_op ^ 2) * fam.C0)) :=
    mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hPabs_le (by positivity))
      (mul_le_mul_of_nonneg_left hPsq.2 (by positivity))) (abs_nonneg _)
  exact (hstep1.trans hstep2.le).trans hstep3

/-- Auxiliary fact 2a: quadratic growth of block-centered affine coordinates `a · ((z - c_L)/L)`. -/
private lemma cx_affine_sq_le {L : ℕ} (hL : 6 ≤ L) (a : ℝ × ℝ) (x z : LatticeSite) :
    let cx : LatticeSite → ℝ × ℝ := fun w =>
      (((w.1 : ℝ) - blockCenterOffset L) / (L : ℝ), ((w.2 : ℝ) - blockCenterOffset L) / (L : ℝ))
    (a.1 * (cx z).1 + a.2 * (cx z).2) ^ 2 ≤
      2 * (a.1 * (cx x).1 + a.2 * (cx x).2) ^ 2 +
      2 * ((|a.1| + |a.2|) / (L : ℝ)) ^ 2 * (latDist x z) ^ 2 := by
  intro cx
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hdiff : (a.1 * (cx z).1 + a.2 * (cx z).2) - (a.1 * (cx x).1 + a.2 * (cx x).2) =
      (a.1 * ((z.1 : ℝ) - (x.1 : ℝ)) + a.2 * ((z.2 : ℝ) - (x.2 : ℝ))) / (L : ℝ) := by
    dsimp only [cx]; field_simp [hLr_pos.ne']; ring
  have hda : |a.1 * ((z.1 : ℝ) - (x.1 : ℝ)) + a.2 * ((z.2 : ℝ) - (x.2 : ℝ))| ≤
      (|a.1| + |a.2|) * latDist x z := by
    have h1 : |a.1 * ((z.1 : ℝ) - (x.1 : ℝ)) + a.2 * ((z.2 : ℝ) - (x.2 : ℝ))| ≤
        |a.1| * |(z.1 : ℝ) - (x.1 : ℝ)| + |a.2| * |(z.2 : ℝ) - (x.2 : ℝ)| := by
      calc _ ≤ |a.1 * ((z.1 : ℝ) - (x.1 : ℝ))| + |a.2 * ((z.2 : ℝ) - (x.2 : ℝ))| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul]
    have h2 : latDist x z = |(z.1 : ℝ) - (x.1 : ℝ)| + |(z.2 : ℝ) - (x.2 : ℝ)| := by
      unfold latDist; push_cast; rw [abs_sub_comm (x.1 : ℝ), abs_sub_comm (x.2 : ℝ)]
    rw [h2]
    nlinarith [abs_nonneg a.1, abs_nonneg a.2, abs_nonneg ((z.1 : ℝ) - (x.1 : ℝ)),
      abs_nonneg ((z.2 : ℝ) - (x.2 : ℝ))]
  have hdsq : ((a.1 * (cx z).1 + a.2 * (cx z).2) - (a.1 * (cx x).1 + a.2 * (cx x).2)) ^ 2 ≤
      ((|a.1| + |a.2|) / (L : ℝ)) ^ 2 * (latDist x z) ^ 2 := by
    rw [hdiff, div_pow, ← sq_abs (a.1 * _ + a.2 * _)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hda 2
    rw [mul_pow] at hsq
    calc |a.1 * ((z.1 : ℝ) - (x.1 : ℝ)) + a.2 * ((z.2 : ℝ) - (x.2 : ℝ))| ^ 2 / (L : ℝ) ^ 2
        ≤ ((|a.1| + |a.2|) ^ 2 * (latDist x z) ^ 2) / (L : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hsq (sq_nonneg _)
      _ = _ := by ring
  nlinarith [sq_nonneg ((a.1 * (cx x).1 + a.2 * (cx x).2) -
    ((a.1 * (cx z).1 + a.2 * (cx z).2) - (a.1 * (cx x).1 + a.2 * (cx x).2)))]

/-- Auxiliary fact 2b: absolute product summability for `K_h(x, z) P_h(z, y) (a · y)²`. -/
private lemma fam_KP_affine_sq_prod_summable {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (a : ℝ × ℝ) (x : LatticeSite) :
    Summable (fun p : LatticeSite × LatticeSite =>
      fam.K h x p.1 * fam.P h p.1 p.2 * (a.1 * (p.2.1 : ℝ) + a.2 * (p.2.2 : ℝ)) ^ 2) := by
  let cx : LatticeSite → ℝ × ℝ := fun w =>
    (((w.1 : ℝ) - blockCenterOffset L) / (L : ℝ), ((w.2 : ℝ) - blockCenterOffset L) / (L : ℝ))
  let cA : ℝ := 4 * (a.1 * (cx x).1 + a.2 * (cx x).2) ^ 2 * fam.C0 +
    2 * (|a.1| + |a.2|) ^ 2 * ((2 / fam.m_op ^ 2) * fam.C0)
  let cB : ℝ := 4 * ((|a.1| + |a.2|) / (L : ℝ)) ^ 2 * fam.C0
  refine Summable.of_abs ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
    ⟨fun z => (fam_KP_affine_sq_row_bound fam h a x z).1, ?_⟩)
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) (fun z => ?_)
    (((fam_K_abs_summable_kc fam h x).mul_left cA).add ((fam_K_sq_dist_summable fam h x).mul_left cB))
  have h1 := (fam_KP_affine_sq_row_bound fam h a x z).2
  have h2 := cx_affine_sq_le hL a x z
  have h3 : 2 * (a.1 * (cx z).1 + a.2 * (cx z).2) ^ 2 * fam.C0 +
      2 * (|a.1| + |a.2|) ^ 2 * ((2 / fam.m_op ^ 2) * fam.C0) ≤
      cA + cB * (latDist x z) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h2 fam.hC0
    dsimp only [cA, cB]
    linarith
  have h4 : |fam.K h x z| * (cA + cB * (latDist x z) ^ 2) =
      cA * |fam.K h x z| + cB * (|fam.K h x z| * (latDist x z) ^ 2) := by ring
  exact (h1.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))).trans h4.le

/-- Auxiliary fact 2: Fubini interchange for `K_h * P_h` acting on `(a · y)²`. -/
private lemma fam_KP_affine_sq_fubini {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (a : ℝ × ℝ) (x : LatticeSite) :
    let φ : LatticeSite → ℝ := fun y => (a.1 * (y.1 : ℝ) + a.2 * (y.2 : ℝ)) ^ 2
    (∑' y : LatticeSite, (∑' z : LatticeSite, fam.K h x z * fam.P h z y) * φ y) =
    ∑' z : LatticeSite, fam.K h x z * (∑' y : LatticeSite, fam.P h z y * φ y) := by
  intro φ
  have hprod := fam_KP_affine_sq_prod_summable hL fam h a x
  have hcomm := (Summable.tsum_comm' hprod
    (fun z => Summable.of_abs (fam_KP_affine_sq_row_bound fam h a x z).1)
    (fun y => (hprod.prod_symm).prod_factor y)).symm
  have hL_eq : (∑' y : LatticeSite, (∑' z : LatticeSite, fam.K h x z * fam.P h z y) * φ y) =
      ∑' y : LatticeSite, ∑' z : LatticeSite, fam.K h x z * fam.P h z y * φ y :=
    tsum_congr fun y => tsum_mul_right.symm
  have hR_eq : (∑' z : LatticeSite, fam.K h x z * (∑' y : LatticeSite, fam.P h z y * φ y)) =
      ∑' z : LatticeSite, ∑' y : LatticeSite, fam.K h x z * fam.P h z y * φ y :=
    tsum_congr fun z => by rw [← tsum_mul_left]; exact tsum_congr fun y => by ring
  rw [hL_eq, hR_eq, hcomm]

/-- **Exact Second-Moment Conservation (`M_h(a) = -2 ‖a‖²`):**
for EVERY `L ≥ 6`, EVERY `fam : ScalarBlockOperatorFamily smoothL5Profile1D L`, EVERY history
`h : ℕ`, and EVERY `a : ℝ × ℝ`,
`∑' z : LatticeSite, fam.K h (0, 0) z * (a.1 * z.1 + a.2 * z.2)² = -2 * (a.1² + a.2²)`! -/
public theorem fam_K_second_moment_invariant {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (a : ℝ × ℝ) :
    ∑' z : LatticeSite, fam.K h (0, 0) z * (a.1 * (z.1 : ℝ) + a.2 * (z.2 : ℝ)) ^ 2 =
      -2 * (a.1 ^ 2 + a.2 ^ 2) := by
  have hLpos : 0 < L := by omega
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  induction h with
  | zero =>
    let S : Finset LatticeSite := {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}
    have hout : ∀ z : LatticeSite, z ∉ S →
        fam.K 0 (0, 0) z * (a.1 * (z.1 : ℝ) + a.2 * (z.2 : ℝ)) ^ 2 = 0 := by
      rintro ⟨z1, z2⟩ hz
      rw [fam.K_zero]
      have h0 : discreteLaplacian2D (0, 0) (z1, z2) = 0 := by
        unfold discreteLaplacian2D
        have hne : ((0 : ℤ), (0 : ℤ)) ≠ (z1, z2) := fun h => hz (by simp [S, ← h])
        have hnd : |(0 : ℤ) - z1| + |(0 : ℤ) - z2| ≠ 1 := by
          intro h1
          simp only [zero_sub, abs_neg] at h1
          apply hz
          simp only [S, Finset.mem_insert, Finset.mem_singleton]
          rcases abs_cases z1 with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases abs_cases z2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
          · have hcases : (z1 = 1 ∧ z2 = 0) ∨ (z1 = -1 ∧ z2 = 0) ∨ (z1 = 0 ∧ z2 = 1) ∨ (z1 = 0 ∧ z2 = -1) := by omega
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        simp only [hne, hnd, ↓reduceIte]
      rw [h0, zero_mul]
    rw [tsum_eq_sum hout]
    have hd1 : ((0 : ℤ), (0 : ℤ)) ∉ ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset LatticeSite) := by decide
    have hd2 : ((1 : ℤ), (0 : ℤ)) ∉ ({(-1, 0), (0, 1), (0, -1)} : Finset LatticeSite) := by decide
    have hd3 : ((-1 : ℤ), (0 : ℤ)) ∉ ({(0, 1), (0, -1)} : Finset LatticeSite) := by decide
    have hd4 : ((0 : ℤ), (1 : ℤ)) ∉ ({(0, -1)} : Finset LatticeSite) := by decide
    dsimp only [S]
    rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3, Finset.sum_insert hd4,
      Finset.sum_singleton]
    have hK0 : ∀ z : LatticeSite, fam.K 0 (0, 0) z = discreteLaplacian2D (0, 0) z := fam.K_zero (0, 0)
    simp only [hK0, discreteLaplacian2D]
    norm_num
    ring
  | succ h ih =>
    let φ : LatticeSite → ℝ := fun y => (a.1 * (y.1 : ℝ) + a.2 * (y.2 : ℝ)) ^ 2
    let cx : LatticeSite → ℝ × ℝ := fun x =>
      (((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ), ((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ))
    let per : LatticeSite → ℝ := fun x =>
      ∑' y : LatticeSite, fam.P h x y *
        (a.1 * ((y.1 : ℝ) - (cx x).1) + a.2 * ((y.2 : ℝ) - (cx x).2)) ^ 2
    obtain ⟨hPdecomp, hper_per, hper_bd⟩ := fam_P_affine_sq_decomp hL fam h a
    have hfub : ∀ x : LatticeSite,
        (∑' y : LatticeSite, (∑' z : LatticeSite, fam.K h x z * fam.P h z y) * φ y) =
        ∑' z : LatticeSite, fam.K h x z * (∑' y : LatticeSite, fam.P h z y * φ y) :=
      fun x => fam_KP_affine_sq_fubini hL fam h a x
    -- Step 2: Sum `fam.KP_eq_Qstar_Knext` times `φ` over `x ∈ fineBlockFinset L (0, 0)`!
    have hRHS_x : ∀ x ∈ fineBlockFinset L (0, 0),
        (∑' y : LatticeSite, (∑' z : LatticeSite, fam.K h x z * fam.P h z y) * φ y) =
        blockAvgKernel smoothL5Profile1D L (0, 0) x *
          ∑' y : LatticeSite, fam.K (h + 1) (0, 0) y * φ y := by
      intro x hx
      have hrew : ∀ y : LatticeSite,
          (∑' z : LatticeSite, fam.K h x z * fam.P h z y) * φ y =
          blockAvgKernel smoothL5Profile1D L (0, 0) x * (fam.K (h + 1) (0, 0) y * φ y) := by
        intro y
        rw [fam.KP_eq_Qstar_Knext h x y, tsum_eq_single ((0 : ℤ), (0 : ℤ))]
        · ring
        · intro w hw
          have hnot : x ∉ fineBlockFinset L w := by
            simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico, mul_zero, zero_add] at hx ⊢
            intro hc
            apply hw
            exact Prod.ext (by nlinarith) (by nlinarith)
          have h0 : blockAvgKernel smoothL5Profile1D L w x = 0 := by
            unfold blockAvgKernel
            split_ifs with hcond
            · exfalso; apply hnot
              simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico]
              exact ⟨⟨hcond.1, hcond.2.1⟩, ⟨hcond.2.2.1, hcond.2.2.2⟩⟩
            · rfl
          rw [h0, zero_mul]
      simp_rw [hrew, tsum_mul_left]
    have hRHS_sum : (∑ x ∈ fineBlockFinset L (0, 0),
          ∑' y : LatticeSite, (∑' z : LatticeSite, fam.K h x z * fam.P h z y) * φ y) =
        ∑' y : LatticeSite, fam.K (h + 1) (0, 0) y * φ y := by
      rw [Finset.sum_congr rfl hRHS_x, ← Finset.sum_mul, sum_fineBlock_zero_blockAvg hL, one_mul]
    -- Step 3: Evaluate LHS via `hPdecomp`: periodic part cancels to `0` and affine part gives `M_h(a)`!
    have hLHS_split : ∀ x : LatticeSite,
        (∑' z : LatticeSite, fam.K h x z * (∑' y : LatticeSite, fam.P h z y * φ y)) =
        (∑' d : LatticeSite, fam.K h (0, 0) d * (a.1 * (cx (latAdd x d)).1 + a.2 * (cx (latAdd x d)).2) ^ 2) +
        (∑' d : LatticeSite, fam.K h (0, 0) d * per (latAdd x d)) := by
      intro x
      let eShift : LatticeSite ≃ LatticeSite :=
        { toFun := fun d => latAdd x d
          invFun := fun z => (z.1 - x.1, z.2 - x.2)
          left_inv := fun ⟨d1, d2⟩ => by simp [latAdd]
          right_inv := fun ⟨z1, z2⟩ => by simp [latAdd] }
      have hKshift : ∀ d : LatticeSite, fam.K h x (latAdd x d) = fam.K h (0, 0) d := by
        intro d
        have hti := (fam_trans_inv hL fam h).1 x (0, 0) d
        have heq1 : latAdd (0, 0) x = x := by simp [latAdd]
        have heq2 : latAdd d x = latAdd x d := by unfold latAdd; exact Prod.ext (add_comm _ _) (add_comm _ _)
        rw [heq1, heq2] at hti
        exact hti
      rw [← eShift.tsum_eq]
      have hterm : ∀ d : LatticeSite,
          fam.K h x (eShift d) * (∑' y : LatticeSite, fam.P h (eShift d) y * φ y) =
          fam.K h (0, 0) d * (a.1 * (cx (latAdd x d)).1 + a.2 * (cx (latAdd x d)).2) ^ 2 +
          fam.K h (0, 0) d * per (latAdd x d) := by
        intro d
        change fam.K h x (latAdd x d) * (∑' y : LatticeSite, fam.P h (latAdd x d) y * φ y) = _
        rw [hKshift d, (hPdecomp (latAdd x d)).2]; ring
      simp_rw [hterm]
      have hs_per : Summable (fun d : LatticeSite => fam.K h (0, 0) d * per (latAdd x d)) := by
        refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun d => ?_)
          ((fam_K_abs_summable_kc fam h (0, 0)).mul_right ((|a.1| + |a.2|) ^ 2 * ((2 / fam.m_op ^ 2) * fam.C0))))
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hper_bd _) (abs_nonneg _)
      have hs_aff : Summable (fun d : LatticeSite =>
          fam.K h (0, 0) d * (a.1 * (cx (latAdd x d)).1 + a.2 * (cx (latAdd x d)).2) ^ 2) := by
        refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun d => ?_)
          (((fam_K_abs_summable_kc fam h (0, 0)).mul_left (2 * (a.1 * (cx x).1 + a.2 * (cx x).2) ^ 2)).add
            ((fam_K_sq_dist_summable fam h (0, 0)).mul_left (2 * ((|a.1| + |a.2|) / (L : ℝ)) ^ 2))))
        rw [abs_mul, abs_of_nonneg (sq_nonneg (a.1 * (cx (latAdd x d)).1 + a.2 * (cx (latAdd x d)).2))]
        have hlin : a.1 * (cx (latAdd x d)).1 + a.2 * (cx (latAdd x d)).2 =
            (a.1 * (cx x).1 + a.2 * (cx x).2) + (a.1 * (d.1 : ℝ) + a.2 * (d.2 : ℝ)) / (L : ℝ) := by
          dsimp only [cx, latAdd]; push_cast; field_simp [hLr_pos.ne']; ring
        have hda := abs_dot_le_latDist a d
        have hsq : (a.1 * (cx (latAdd x d)).1 + a.2 * (cx (latAdd x d)).2) ^ 2 ≤
            2 * (a.1 * (cx x).1 + a.2 * (cx x).2) ^ 2 +
            2 * ((|a.1| + |a.2|) / (L : ℝ)) ^ 2 * (latDist (0, 0) d) ^ 2 := by
          rw [hlin]
          have h1 : ((a.1 * (d.1 : ℝ) + a.2 * (d.2 : ℝ)) / (L : ℝ)) ^ 2 ≤
              ((|a.1| + |a.2|) / (L : ℝ)) ^ 2 * (latDist (0, 0) d) ^ 2 := by
            rw [div_pow, ← sq_abs (a.1 * _ + a.2 * _)]
            have hs := pow_le_pow_left₀ (abs_nonneg _) hda 2
            rw [mul_pow] at hs
            calc _ ≤ ((|a.1| + |a.2|) ^ 2 * (latDist (0, 0) d) ^ 2) / (L : ℝ) ^ 2 :=
                  div_le_div_of_nonneg_right hs (sq_nonneg _)
              _ = _ := by ring
          nlinarith [sq_nonneg ((a.1 * (cx x).1 + a.2 * (cx x).2) - (a.1 * (d.1 : ℝ) + a.2 * (d.2 : ℝ)) / (L : ℝ))]
        calc |fam.K h (0, 0) d| * (a.1 * (cx (latAdd x d)).1 + a.2 * (cx (latAdd x d)).2) ^ 2
            ≤ |fam.K h (0, 0) d| * (2 * (a.1 * (cx x).1 + a.2 * (cx x).2) ^ 2 +
                2 * ((|a.1| + |a.2|) / (L : ℝ)) ^ 2 * (latDist (0, 0) d) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
          _ = _ := by ring
      exact hs_aff.tsum_add hs_per
    -- Periodic sum over `fineBlockFinset L (0, 0)` vanishes identically!
    have hper_zero : (∑ x ∈ fineBlockFinset L (0, 0), ∑' d : LatticeSite, fam.K h (0, 0) d * per (latAdd x d)) = 0 := by
      have hs_x : ∀ x ∈ fineBlockFinset L (0, 0),
          Summable (fun d : LatticeSite => fam.K h (0, 0) d * per (latAdd x d)) := fun x _ => by
        refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun d => ?_)
          ((fam_K_abs_summable_kc fam h (0, 0)).mul_right ((|a.1| + |a.2|) ^ 2 * ((2 / fam.m_op ^ 2) * fam.C0))))
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hper_bd _) (abs_nonneg _)
      rw [← Summable.tsum_finsetSum hs_x]
      have hinner : ∀ d : LatticeSite,
          (∑ x ∈ fineBlockFinset L (0, 0), fam.K h (0, 0) d * per (latAdd x d)) =
          fam.K h (0, 0) d * (∑ x ∈ fineBlockFinset L (0, 0), per x) := by
        intro d; rw [← Finset.mul_sum, sum_fineBlock_periodic_shift hLpos per hper_per d]
      simp_rw [hinner, tsum_mul_right, fam_K_row_sum_zero hL fam h (0, 0), zero_mul]
    -- Affine part at EVERY `x` equals `(1 / L²) * M_h(a)`!
    have haff_x : ∀ x : LatticeSite,
        (∑' d : LatticeSite, fam.K h (0, 0) d * (a.1 * (cx (latAdd x d)).1 + a.2 * (cx (latAdd x d)).2) ^ 2) =
        (1 / (L : ℝ) ^ 2) * (-2 * (a.1 ^ 2 + a.2 ^ 2)) := by
      intro x
      have hexp : ∀ d : LatticeSite,
          fam.K h (0, 0) d * (a.1 * (cx (latAdd x d)).1 + a.2 * (cx (latAdd x d)).2) ^ 2 =
          (a.1 * (cx x).1 + a.2 * (cx x).2) ^ 2 * fam.K h (0, 0) d +
          (2 * (a.1 * (cx x).1 + a.2 * (cx x).2) / (L : ℝ)) * (fam.K h (0, 0) d * (a.1 * (d.1 : ℝ) + a.2 * (d.2 : ℝ))) +
          (1 / (L : ℝ) ^ 2) * (fam.K h (0, 0) d * (a.1 * (d.1 : ℝ) + a.2 * (d.2 : ℝ)) ^ 2) := by
        intro d; dsimp only [cx, latAdd]; push_cast; field_simp [hLr_pos.ne']; ring
      have hs0 : Summable (fun d : LatticeSite => fam.K h (0, 0) d) :=
        Summable.of_abs (fam_K_abs_summable_kc fam h (0, 0))
      have hs1 : Summable (fun d : LatticeSite => fam.K h (0, 0) d * (a.1 * (d.1 : ℝ) + a.2 * (d.2 : ℝ))) := by
        refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun d => ?_)
          ((fam_K_lin_dist_summable fam h (0, 0)).mul_left (|a.1| + |a.2|)))
        rw [abs_mul]
        calc |fam.K h (0, 0) d| * |a.1 * (d.1 : ℝ) + a.2 * (d.2 : ℝ)|
            ≤ |fam.K h (0, 0) d| * ((|a.1| + |a.2|) * latDist (0, 0) d) :=
              mul_le_mul_of_nonneg_left (abs_dot_le_latDist a d) (abs_nonneg _)
          _ = _ := by ring
      have hs2 : Summable (fun d : LatticeSite => fam.K h (0, 0) d * (a.1 * (d.1 : ℝ) + a.2 * (d.2 : ℝ)) ^ 2) := by
        refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun d => ?_)
          ((fam_K_sq_dist_summable fam h (0, 0)).mul_left ((|a.1| + |a.2|) ^ 2)))
        rw [abs_mul, abs_of_nonneg (sq_nonneg (a.1 * (d.1 : ℝ) + a.2 * (d.2 : ℝ)))]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_dot_le_latDist a d) 2
        rw [sq_abs, mul_pow] at hsq
        calc |fam.K h (0, 0) d| * (a.1 * (d.1 : ℝ) + a.2 * (d.2 : ℝ)) ^ 2
            ≤ |fam.K h (0, 0) d| * ((|a.1| + |a.2|) ^ 2 * (latDist (0, 0) d) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
          _ = _ := by ring
      have hodd0 : ∑' d : LatticeSite, fam.K h (0, 0) d * (a.1 * (d.1 : ℝ) + a.2 * (d.2 : ℝ)) = 0 := by
        let eNeg : LatticeSite ≃ LatticeSite :=
          { toFun := fun d => (-d.1, -d.2)
            invFun := fun d => (-d.1, -d.2)
            left_inv := fun ⟨d1, d2⟩ => by simp
            right_inv := fun ⟨d1, d2⟩ => by simp }
        have hneg : ∑' d : LatticeSite, fam.K h (0, 0) d * (a.1 * (d.1 : ℝ) + a.2 * (d.2 : ℝ)) =
            ∑' d : LatticeSite, -(fam.K h (0, 0) d * (a.1 * (d.1 : ℝ) + a.2 * (d.2 : ℝ))) := by
          rw [← eNeg.tsum_eq]
          refine tsum_congr fun d => ?_
          change fam.K h (0, 0) (-d.1, -d.2) * (a.1 * ((-d.1 : ℤ) : ℝ) + a.2 * ((-d.2 : ℤ) : ℝ)) = _
          rw [fam_K_even hL fam h d]; push_cast; ring
        rw [tsum_neg] at hneg
        linarith
      simp_rw [hexp]
      rw [((hs0.mul_left _).add (hs1.mul_left _)).tsum_add (hs2.mul_left _),
        (hs0.mul_left _).tsum_add (hs1.mul_left _),
        tsum_mul_left, tsum_mul_left, tsum_mul_left,
        fam_K_row_sum_zero hL fam h (0, 0), hodd0, ih]
      ring
    have hcard : ((fineBlockFinset L (0, 0)).card : ℝ) = (L : ℝ) ^ 2 := by
      unfold fineBlockFinset
      rw [Finset.card_product]
      have hIco : (Finset.Ico ((L : ℤ) * 0) ((L : ℤ) * 0 + (L : ℤ))).card = L := by simp
      rw [hIco]; push_cast; ring
    have hLHS_sum : (∑ x ∈ fineBlockFinset L (0, 0),
          ∑' y : LatticeSite, (∑' z : LatticeSite, fam.K h x z * fam.P h z y) * φ y) =
        -2 * (a.1 ^ 2 + a.2 ^ 2) := by
      simp_rw [hfub, hLHS_split]
      rw [Finset.sum_add_distrib, hper_zero, add_zero]
      simp_rw [haff_x]
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      field_simp [hLr_pos.ne']
    exact hRHS_sum.symm.trans hLHS_sum

/-- Immediate isotropic second-moment tensor consequences of `fam_K_second_moment_invariant`:
`∑' z, k_h(z) z₁² = -2`, `∑' z, k_h(z) z₂² = -2`, `∑' z, k_h(z) z₁ z₂ = 0`, and
`∑' z, k_h(z) (z₁² + z₂²) = -4` for EVERY `h : ℕ`! -/
public theorem fam_K_second_moment_tensor {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) :
    (∑' z : LatticeSite, fam.K h (0, 0) z * (z.1 : ℝ) ^ 2 = -2) ∧
    (∑' z : LatticeSite, fam.K h (0, 0) z * (z.2 : ℝ) ^ 2 = -2) ∧
    (∑' z : LatticeSite, fam.K h (0, 0) z * ((z.1 : ℝ) * (z.2 : ℝ)) = 0) ∧
    (∑' z : LatticeSite, fam.K h (0, 0) z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) = -4) := by
  have h10 := fam_K_second_moment_invariant hL fam h (1, 0)
  have h01 := fam_K_second_moment_invariant hL fam h (0, 1)
  have h11 := fam_K_second_moment_invariant hL fam h (1, 1)
  have hx : ∑' z : LatticeSite, fam.K h (0, 0) z * (z.1 : ℝ) ^ 2 = -2 := by
    simpa using h10
  have hy : ∑' z : LatticeSite, fam.K h (0, 0) z * (z.2 : ℝ) ^ 2 = -2 := by
    simpa using h01
  have hsx : Summable (fun z : LatticeSite => fam.K h (0, 0) z * (z.1 : ℝ) ^ 2) := by
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
      (fam_K_sq_dist_summable fam h (0, 0)))
    rw [abs_mul, abs_of_nonneg (sq_nonneg (z.1 : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : |(z.1 : ℝ)| ≤ latDist (0, 0) z := by
      unfold latDist; simp [abs_neg]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs] at h2
  have hsy : Summable (fun z : LatticeSite => fam.K h (0, 0) z * (z.2 : ℝ) ^ 2) := by
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
      (fam_K_sq_dist_summable fam h (0, 0)))
    rw [abs_mul, abs_of_nonneg (sq_nonneg (z.2 : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : |(z.2 : ℝ)| ≤ latDist (0, 0) z := by
      unfold latDist; simp [abs_neg]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs] at h2
  have hsxy : Summable (fun z : LatticeSite => fam.K h (0, 0) z * ((z.1 : ℝ) * (z.2 : ℝ))) := by
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
      (fam_K_sq_dist_summable fam h (0, 0)))
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : |(z.1 : ℝ)| * |(z.2 : ℝ)| ≤ (latDist (0, 0) z) ^ 2 := by
      unfold latDist; simp only [zero_sub, abs_neg, Int.cast_add, Int.cast_abs]
      nlinarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ)]
    exact h1
  have hsum : ∑' z : LatticeSite, fam.K h (0, 0) z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) = -4 := by
    have heq : (fun z : LatticeSite => fam.K h (0, 0) z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) =
        fun z => fam.K h (0, 0) z * (z.1 : ℝ) ^ 2 + fam.K h (0, 0) z * (z.2 : ℝ) ^ 2 := by
      ext z; ring
    rw [heq, hsx.tsum_add hsy, hx, hy]; norm_num
  have hxy : ∑' z : LatticeSite, fam.K h (0, 0) z * ((z.1 : ℝ) * (z.2 : ℝ)) = 0 := by
    have heq : (fun z : LatticeSite => fam.K h (0, 0) z * (1 * (z.1 : ℝ) + 1 * (z.2 : ℝ)) ^ 2) =
        fun z => fam.K h (0, 0) z * (z.1 : ℝ) ^ 2 + fam.K h (0, 0) z * (z.2 : ℝ) ^ 2 +
          2 * (fam.K h (0, 0) z * ((z.1 : ℝ) * (z.2 : ℝ))) := by
      ext z; ring
    rw [heq, (hsx.add hsy).tsum_add (hsxy.mul_left 2), hsx.tsum_add hsy, tsum_mul_left, hx, hy] at h11
    linarith
  exact ⟨hx, hy, hxy, hsum⟩

/-! ### 2. Exact Torus Midpoint-Compensated Packet Representation of `(Dir - K_h) / 2` -/

/-- Canonical floor midpoint `r(z) = (⌊z₁/2⌋, ⌊z₂/2⌋)` (`COMPENSATION.md`). -/
def midR (z : LatticeSite) : LatticeSite := (z.1 / 2, z.2 / 2)

/-- Companion endpoint `s(z) = r(z) - z` so `r(z) - s(z) = z`. -/
def midS (z : LatticeSite) : LatticeSite := (z.1 / 2 - z.1, z.2 / 2 - z.2)

/-- Projection `ℤ² → TorusSite n` reducing coordinates modulo `n`. -/
def projTorus (n : ℕ) (z : LatticeSite) : TorusSite n := ((z.1 : ZMod n), (z.2 : ZMod n))

private lemma projTorus_add (n : ℕ) (z w : LatticeSite) :
    projTorus n (latAdd z w) = projTorus n z + projTorus n w := by
  unfold projTorus latAdd; ext <;> simp

private lemma projTorus_midR_sub_midS (n : ℕ) (z : LatticeSite) :
    projTorus n (midR z) - projTorus n (midS z) = projTorus n z := by
  unfold projTorus midR midS
  ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub] <;> push_cast <;> ring

/-- Canonical compensated degree-2 quadratic packet `Q_{r, s}` at anchor `o` on `TorusSite n`. -/
noncomputable def torusQuadPacket (n : ℕ) [NeZero n] (v : TorusSite n → ℝ) (o : TorusSite n)
    (r s : LatticeSite) : ℝ :=
  (v (o + projTorus n r) - v o) * (v (o + projTorus n s) - v o) -
    ((r.1 * s.1 + r.2 * s.2 : ℤ) : ℝ) *
      (((v (o + stepX n) - v o) ^ 2 + (v (o + stepY n) - v o) ^ 2) / 2)

/-- Exact pointwise algebraic identity expressing the midpoint compensated square
`(v(o + r) - v(o + s))² - ‖z‖² S_o` as `(r, r) + (s, s) - 2 (r, s)` in canonical compensated packets! -/
public theorem midpoint_packet_algebra (n : ℕ) [NeZero n] (v : TorusSite n → ℝ)
    (o : TorusSite n) (z : LatticeSite) :
    (v (o + projTorus n (midR z)) - v (o + projTorus n (midS z))) ^ 2 -
      ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) *
        (((v (o + stepX n) - v o) ^ 2 + (v (o + stepY n) - v o) ^ 2) / 2) =
    torusQuadPacket n v o (midR z) (midR z) +
    torusQuadPacket n v o (midS z) (midS z) -
    2 * torusQuadPacket n v o (midR z) (midS z) := by
  unfold torusQuadPacket midR midS
  push_cast
  ring

/-- Exact finite-torus representation of `⟨v, torusK fam h n v⟩` as `-(1/2)` times the
`k_h(z)`-weighted sum of squared increments `(v(o + z) - v(o))²`! -/
public theorem torusK_quad_eq_neg_half_diff_sq {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n]
    (v : TorusSite n → ℝ) :
    (∑ x : TorusSite n, ∑ y : TorusSite n, v x * torusK fam h n x y * v y) =
      -(1 / 2 : ℝ) * ∑' z : LatticeSite, fam.K h (0, 0) z *
        ∑ o : TorusSite n, (v (o + projTorus n z) - v o) ^ 2 := by
  have hK_abs := fam_K_abs_summable_kc fam h (0, 0)
  have hK_summ : Summable (fun z : LatticeSite => fam.K h (0, 0) z) := Summable.of_abs hK_abs
  have hbd_v : ∃ Mv : ℝ, 0 ≤ Mv ∧ ∀ o : TorusSite n, |v o| ≤ Mv := by
    let Mv := ∑ o : TorusSite n, |v o|
    exact ⟨Mv, Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun o => Finset.single_le_sum (f := fun x : TorusSite n => |v x|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ o)⟩
  rcases hbd_v with ⟨Mv, hMv_nn, hMv⟩
  have hsq_bd : ∀ o : TorusSite n, ∀ z : LatticeSite, (v (o + projTorus n z) - v o) ^ 2 ≤ (2 * Mv) ^ 2 := by
    intro o z
    have h1 : |v (o + projTorus n z) - v o| ≤ 2 * Mv := by
      calc |v (o + projTorus n z) - v o| ≤ |v (o + projTorus n z)| + |v o| := abs_sub _ _
        _ ≤ Mv + Mv := add_le_add (hMv _) (hMv _)
        _ = 2 * Mv := by ring
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hs_o : ∀ o : TorusSite n,
      Summable (fun z : LatticeSite => fam.K h (0, 0) z * (v (o + projTorus n z) - v o) ^ 2) := by
    intro o
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
      (hK_abs.mul_right ((2 * Mv) ^ 2)))
    rw [abs_mul, abs_of_nonneg (sq_nonneg (v (o + projTorus n z) - v o))]
    exact mul_le_mul_of_nonneg_left (hsq_bd o z) (abs_nonneg _)
  have hs_vv : ∀ o : TorusSite n,
      Summable (fun z : LatticeSite => fam.K h (0, 0) z * (v o * v (o + projTorus n z))) := by
    intro o
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
      (hK_abs.mul_right (Mv ^ 2)))
    rw [abs_mul, abs_mul]
    have h1 : |v o| * |v (o + projTorus n z)| ≤ Mv ^ 2 := by
      rw [sq]; exact mul_le_mul (hMv o) (hMv _) (abs_nonneg _) hMv_nn
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have hsum_z : (∑' z : LatticeSite, fam.K h (0, 0) z * ∑ o : TorusSite n, (v (o + projTorus n z) - v o) ^ 2) =
      -2 * ∑ o : TorusSite n, ∑' z : LatticeSite, fam.K h (0, 0) z * (v o * v (o + projTorus n z)) := by
    have hinner : ∀ z : LatticeSite,
        fam.K h (0, 0) z * (∑ o : TorusSite n, (v (o + projTorus n z) - v o) ^ 2) =
        (2 * ∑ o : TorusSite n, (v o) ^ 2) * fam.K h (0, 0) z +
        (-2) * ∑ o : TorusSite n, fam.K h (0, 0) z * (v o * v (o + projTorus n z)) := by
      intro z
      have hshift : ∑ o : TorusSite n, (v (o + projTorus n z)) ^ 2 = ∑ o : TorusSite n, (v o) ^ 2 := by
        let e : TorusSite n ≃ TorusSite n := Equiv.addRight (projTorus n z)
        exact e.sum_comp (fun x => (v x) ^ 2)
      have hexp : (∑ o : TorusSite n, (v (o + projTorus n z) - v o) ^ 2) =
          (∑ o : TorusSite n, (v (o + projTorus n z)) ^ 2) + (∑ o : TorusSite n, (v o) ^ 2) -
          2 * ∑ o : TorusSite n, v o * v (o + projTorus n z) := by
        have hpt : ∀ o : TorusSite n, (v (o + projTorus n z) - v o) ^ 2 =
            (v (o + projTorus n z)) ^ 2 + (v o) ^ 2 - 2 * (v o * v (o + projTorus n z)) := fun o => by ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp, hshift, ← Finset.mul_sum]
      ring
    simp_rw [hinner]
    have hsA := hK_summ.mul_left (2 * ∑ o : TorusSite n, (v o) ^ 2)
    have hsB := (summable_sum fun o (_ : o ∈ (Finset.univ : Finset (TorusSite n))) => hs_vv o).mul_left (-2 : ℝ)
    rw [hsA.tsum_add hsB, tsum_mul_left, fam_K_row_sum_zero hL fam h (0, 0), mul_zero, zero_add,
      tsum_mul_left, Summable.tsum_finsetSum fun o _ => hs_vv o]
  rw [hsum_z]
  have hmatch : ∀ x : TorusSite n,
      (∑' z : LatticeSite, fam.K h (0, 0) z * (v x * v (x + projTorus n z))) =
      ∑ y : TorusSite n, v x * torusK fam h n x y * v y := by
    intro x
    let eShift : LatticeSite ≃ LatticeSite :=
      { toFun := fun z => latAdd (liftSite x) z
        invFun := fun w => (w.1 - (liftSite x).1, w.2 - (liftSite x).2)
        left_inv := fun ⟨z1, z2⟩ => by simp [latAdd]
        right_inv := fun ⟨w1, w2⟩ => by simp [latAdd] }
    have hKrew : ∀ z : LatticeSite,
        fam.K h (0, 0) z * (v x * v (x + projTorus n z)) =
        fam.K h (liftSite x) (eShift z) * (v x * v (projTorus n (eShift z))) := by
      intro z
      have h1 : fam.K h (liftSite x) (latAdd (liftSite x) z) = fam.K h (0, 0) z := by
        have hti := (fam_trans_inv hL fam h).1 (liftSite x) (0, 0) z
        have heq1 : latAdd (0, 0) (liftSite x) = liftSite x := by simp [latAdd]
        have heq2 : latAdd z (liftSite x) = latAdd (liftSite x) z := by
          unfold latAdd; exact Prod.ext (add_comm _ _) (add_comm _ _)
        rw [heq1, heq2] at hti
        exact hti
      have h2 : projTorus n (latAdd (liftSite x) z) = x + projTorus n z := by
        rw [projTorus_add]
        have hx : projTorus n (liftSite x) = x := by
          rcases x with ⟨x1, x2⟩; unfold projTorus liftSite; ext <;> simp
        rw [hx]
      change _ = fam.K h (liftSite x) (latAdd (liftSite x) z) * (v x * v (projTorus n (latAdd (liftSite x) z)))
      rw [h1, h2]
    simp_rw [hKrew]
    rw [eShift.tsum_eq (fun w : LatticeSite => fam.K h (liftSite x) w * (v x * v (projTorus n w)))]
    have hwsumm : Summable (fun w : LatticeSite => fam.K h (liftSite x) w * (v x * v (projTorus n w))) := by
      refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun w => ?_)
        ((fam_K_abs_summable_kc fam h (liftSite x)).mul_right (Mv ^ 2)))
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_mul (hMv _) (hMv _) (abs_nonneg _) hMv_nn) (abs_nonneg _)
    have hcomp : Summable (fun p : TorusSite n × LatticeSite =>
        fam.K h (liftSite x) (torusLatticeEquiv n p) * (v x * v (projTorus n (torusLatticeEquiv n p)))) :=
      (torusLatticeEquiv n).summable_iff.mpr hwsumm
    rw [← (torusLatticeEquiv n).tsum_eq, hcomp.tsum_prod' (fun y => hcomp.prod_factor y), tsum_fintype]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hproj : ∀ k : LatticeSite, projTorus n (torusLatticeEquiv n (y, k)) = y := by
      intro k
      rcases y with ⟨y1, y2⟩
      unfold torusLatticeEquiv projTorus liftSite latAdd latScale
      ext <;> dsimp only <;> simp
    simp_rw [hproj, tsum_mul_right]
    change torusK fam h n x y * (v x * v y) = v x * torusK fam h n x y * v y
    ring
  simp_rw [hmatch]; ring

/-- **Exact Torus Midpoint-Compensated Packet Identity for `(Dir - K_h) / 2` (`COMPENSATION.md`):**
for EVERY `L ≥ 6`, `fam`, `h`, `n ≥ 1`, and `v : TorusSite n → ℝ`:
`(torusDirichletEnergy n v - ⟨v, torusK fam h n v⟩) / 2 = (1/4) ∑' z, k_h(z) ∑ o, [Q_{r,r}(o) + Q_{s,s}(o) - 2 Q_{r,s}(o)]`! -/
public theorem torus_dir_sub_K_half_eq_midpoint_packets {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n]
    (v : TorusSite n → ℝ) :
    (torusDirichletEnergy n v - ∑ x : TorusSite n, ∑ y : TorusSite n, v x * torusK fam h n x y * v y) / 2 =
      (1 / 4 : ℝ) * ∑' z : LatticeSite, fam.K h (0, 0) z *
        ∑ o : TorusSite n,
          (torusQuadPacket n v o (midR z) (midR z) +
           torusQuadPacket n v o (midS z) (midS z) -
           2 * torusQuadPacket n v o (midR z) (midS z)) := by
  have hK := torusK_quad_eq_neg_half_diff_sq hL fam h n v
  have hmom := (fam_K_second_moment_tensor hL fam h).2.2.2
  have hK_abs := fam_K_abs_summable_kc fam h (0, 0)
  have hbd_v : ∃ Mv : ℝ, 0 ≤ Mv ∧ ∀ o : TorusSite n, |v o| ≤ Mv := by
    let Mv := ∑ o : TorusSite n, |v o|
    exact ⟨Mv, Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun o => Finset.single_le_sum (f := fun x : TorusSite n => |v x|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ o)⟩
  rcases hbd_v with ⟨Mv, hMv_nn, hMv⟩
  have hs_diff : Summable (fun z : LatticeSite => fam.K h (0, 0) z *
      ∑ o : TorusSite n, (v (o + projTorus n (midR z)) - v (o + projTorus n (midS z))) ^ 2) := by
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
      (hK_abs.mul_right ((Fintype.card (TorusSite n) : ℝ) * (2 * Mv) ^ 2)))
    rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun o _ => sq_nonneg (v (o + projTorus n (midR z)) - v (o + projTorus n (midS z))))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc ∑ o : TorusSite n, (v (o + projTorus n (midR z)) - v (o + projTorus n (midS z))) ^ 2
        ≤ ∑ _o : TorusSite n, (2 * Mv) ^ 2 := Finset.sum_le_sum fun o _ => by
          have h1 : |v (o + projTorus n (midR z)) - v (o + projTorus n (midS z))| ≤ 2 * Mv := by
            calc _ ≤ |v (o + projTorus n (midR z))| + |v (o + projTorus n (midS z))| := abs_sub _ _
              _ ≤ Mv + Mv := add_le_add (hMv _) (hMv _)
              _ = 2 * Mv := by ring
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (Fintype.card (TorusSite n) : ℝ) * (2 * Mv) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hs_dir : Summable (fun z : LatticeSite => fam.K h (0, 0) z *
      (((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) * (torusDirichletEnergy n v / 2))) := by
    have hs1 : Summable (fun z : LatticeSite => fam.K h (0, 0) z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) := by
      refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
        (fam_K_sq_dist_summable fam h (0, 0)))
      rw [abs_mul, abs_of_nonneg (add_nonneg (sq_nonneg (z.1 : ℝ)) (sq_nonneg (z.2 : ℝ)))]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      unfold latDist; simp only [zero_sub, abs_neg, Int.cast_add, Int.cast_abs]
      nlinarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ), sq_abs (z.1 : ℝ), sq_abs (z.2 : ℝ)]
    have heq : (fun z : LatticeSite => fam.K h (0, 0) z * (((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) * (torusDirichletEnergy n v / 2))) =
        fun z => (torusDirichletEnergy n v / 2) * (fam.K h (0, 0) z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) := by
      ext z; ring
    rw [heq]; exact hs1.mul_left _
  have hshift_z : ∀ z : LatticeSite,
      (∑ o : TorusSite n, (v (o + projTorus n z) - v o) ^ 2) =
      ∑ o : TorusSite n, (v (o + projTorus n (midR z)) - v (o + projTorus n (midS z))) ^ 2 := by
    intro z
    let e : TorusSite n ≃ TorusSite n := Equiv.addRight (projTorus n (midS z))
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun o _ => ?_
    have h1 : e o + projTorus n z = o + projTorus n (midR z) := by
      change o + projTorus n (midS z) + projTorus n z = o + projTorus n (midR z)
      rw [← projTorus_midR_sub_midS n z]; abel
    rw [h1]; rfl
  have hRHS_rew : (∑' z : LatticeSite, fam.K h (0, 0) z *
        ∑ o : TorusSite n,
          (torusQuadPacket n v o (midR z) (midR z) +
           torusQuadPacket n v o (midS z) (midS z) -
           2 * torusQuadPacket n v o (midR z) (midS z))) =
      (∑' z : LatticeSite, fam.K h (0, 0) z *
        ∑ o : TorusSite n, (v (o + projTorus n (midR z)) - v (o + projTorus n (midS z))) ^ 2) -
      (∑' z : LatticeSite, fam.K h (0, 0) z *
        (((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) * (torusDirichletEnergy n v / 2))) := by
    have hpt : ∀ z : LatticeSite,
        fam.K h (0, 0) z *
          (∑ o : TorusSite n,
            (torusQuadPacket n v o (midR z) (midR z) +
             torusQuadPacket n v o (midS z) (midS z) -
             2 * torusQuadPacket n v o (midR z) (midS z))) =
        fam.K h (0, 0) z * (∑ o : TorusSite n, (v (o + projTorus n (midR z)) - v (o + projTorus n (midS z))) ^ 2) -
        fam.K h (0, 0) z * (((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) * (torusDirichletEnergy n v / 2)) := by
      intro z
      simp_rw [← midpoint_packet_algebra n v _ z]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hdir : (∑ o : TorusSite n, ((v (o + stepX n) - v o) ^ 2 + (v (o + stepY n) - v o) ^ 2) / 2) =
          torusDirichletEnergy n v / 2 := by
        unfold torusDirichletEnergy; rw [← Finset.sum_div]
      rw [hdir]; ring
    simp_rw [hpt]
    exact hs_diff.tsum_sub hs_dir
  rw [hRHS_rew]
  have h2nd : (∑' z : LatticeSite, fam.K h (0, 0) z *
        (((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) * (torusDirichletEnergy n v / 2))) =
      -2 * torusDirichletEnergy n v := by
    have heq : (fun z : LatticeSite => fam.K h (0, 0) z * (((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) * (torusDirichletEnergy n v / 2))) =
        fun z => (torusDirichletEnergy n v / 2) * (fam.K h (0, 0) z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) := by
      ext z; ring
    rw [heq, tsum_mul_left, hmom]; ring
  rw [h2nd, hK]
  simp_rw [hshift_z]
  ring

/-! ### 3. Exact `quadCoeffNorm (fam.m_op / 2)` Bounds, Exponential Cauchy Tail & `L^{-h}` History Difference -/

/-- Finite `ℓ¹`-ball `{z : ℤ² | |z₁| + |z₂| ≤ R}`. -/
def latticeBall (R : ℕ) : Finset LatticeSite :=
  (Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
    (fun z => |z.1| + |z.2| ≤ (R : ℤ))

public lemma mem_latticeBall_iff (R : ℕ) (z : LatticeSite) :
    z ∈ latticeBall R ↔ |z.1| + |z.2| ≤ (R : ℤ) := by
  unfold latticeBall
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h⟩ <;>
    · rcases abs_cases z.1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases z.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Finitely supported compensated quadratic packet list truncating `(Dir - K_h) / 2` on `|z|₁ ≤ R`. -/
noncomputable def kineticCompList {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h R : ℕ) : QuadCoeffList :=
  ∑ z ∈ latticeBall R,
    (fam.K h (0, 0) z / 4) •
      (Finsupp.single (midR z, midR z) (1 : ℝ) +
       Finsupp.single (midS z, midS z) (1 : ℝ) -
       (2 : ℝ) • Finsupp.single (midR z, midS z) (1 : ℝ))

/-- Exact midpoint weight prefactor `exp(3 μ / 2) * (64 + 128 / μ²)` leaving a full `exp(-(μ/4)|z|₁)`
tail margin at `σ = μ / 2`. -/
noncomputable def kineticCompConst (μ : ℝ) : ℝ :=
  Real.exp (3 * μ / 2) * (64 + 128 / μ ^ 2)

private lemma int_ediv_two_abs_bounds (a : ℤ) :
    2 * |a / 2| ≤ |a| + 1 ∧ 2 * |a / 2 - a| ≤ |a| + 1 := by
  constructor <;>
  · rcases abs_cases a with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (a / 2) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (a / 2 - a) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Exact midpoint packet length and inner-product bounds (`COMPENSATION.md`). -/
public lemma midpoint_packet_length_le (z : LatticeSite) :
    (1 + ((|(midR z).1| + |(midR z).2| + |(midR z).1| + |(midR z).2| : ℤ) : ℝ) ≤ 3 + latDist (0, 0) z) ∧
    (1 + ((|(midS z).1| + |(midS z).2| + |(midS z).1| + |(midS z).2| : ℤ) : ℝ) ≤ 3 + latDist (0, 0) z) ∧
    (1 + ((|(midR z).1| + |(midR z).2| + |(midS z).1| + |(midS z).2| : ℤ) : ℝ) ≤ 3 + latDist (0, 0) z) ∧
    (4 * (|((midR z).1 * (midR z).1 + (midR z).2 * (midR z).2 : ℤ)| : ℝ) ≤ (latDist (0, 0) z + 2) ^ 2) ∧
    (4 * (|((midS z).1 * (midS z).1 + (midS z).2 * (midS z).2 : ℤ)| : ℝ) ≤ (latDist (0, 0) z + 2) ^ 2) ∧
    (4 * (|((midR z).1 * (midS z).1 + (midR z).2 * (midS z).2 : ℤ)| : ℝ) ≤ (latDist (0, 0) z + 2) ^ 2) := by
  have hb1 := int_ediv_two_abs_bounds z.1
  have hb2 := int_ediv_two_abs_bounds z.2
  have hlat : latDist (0, 0) z = ((|z.1| + |z.2| : ℤ) : ℝ) := by unfold latDist; simp [abs_neg]
  have hlen : ∀ p q : LatticeSite,
      2 * |p.1| ≤ |z.1| + 1 → 2 * |p.2| ≤ |z.2| + 1 →
      2 * |q.1| ≤ |z.1| + 1 → 2 * |q.2| ≤ |z.2| + 1 →
      1 + ((|p.1| + |p.2| + |q.1| + |q.2| : ℤ) : ℝ) ≤ 3 + latDist (0, 0) z := by
    intro p q hp1 hp2 hq1 hq2
    rw [hlat]
    have hint : |p.1| + |p.2| + |q.1| + |q.2| ≤ 2 + (|z.1| + |z.2|) := by omega
    have hcast : ((|p.1| + |p.2| + |q.1| + |q.2| : ℤ) : ℝ) ≤ ((2 + (|z.1| + |z.2|) : ℤ) : ℝ) := by
      exact_mod_cast hint
    push_cast at hcast ⊢; linarith
  have hdot : ∀ p q : LatticeSite,
      2 * |p.1| ≤ |z.1| + 1 → 2 * |p.2| ≤ |z.2| + 1 →
      2 * |q.1| ≤ |z.1| + 1 → 2 * |q.2| ≤ |z.2| + 1 →
      4 * (|(p.1 * q.1 + p.2 * q.2 : ℤ)| : ℝ) ≤ (latDist (0, 0) z + 2) ^ 2 := by
    intro p q hp1 hp2 hq1 hq2
    rw [hlat]
    have hint : 4 * |p.1 * q.1 + p.2 * q.2| ≤ (|z.1| + |z.2| + 2) ^ 2 := by
      have htri : |p.1 * q.1 + p.2 * q.2| ≤ |p.1| * |q.1| + |p.2| * |q.2| := by
        calc _ ≤ |p.1 * q.1| + |p.2 * q.2| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul]
      have h1 : (2 * |p.1|) * (2 * |q.1|) ≤ (|z.1| + 1) ^ 2 := by
        nlinarith [abs_nonneg p.1, abs_nonneg q.1, abs_nonneg z.1]
      have h2 : (2 * |p.2|) * (2 * |q.2|) ≤ (|z.2| + 1) ^ 2 := by
        nlinarith [abs_nonneg p.2, abs_nonneg q.2, abs_nonneg z.2]
      nlinarith [abs_nonneg z.1, abs_nonneg z.2]
    have hcast : (4 * |p.1 * q.1 + p.2 * q.2| : ℤ) ≤ ((|z.1| + |z.2| + 2) ^ 2 : ℤ) := hint
    have hr : ((4 * |p.1 * q.1 + p.2 * q.2| : ℤ) : ℝ) ≤ (((|z.1| + |z.2| + 2) ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast hcast
    push_cast at hr ⊢; linarith
  refine ⟨hlen _ _ hb1.1 hb2.1 hb1.1 hb2.1,
          hlen _ _ hb1.2 hb2.2 hb1.2 hb2.2,
          hlen _ _ hb1.1 hb2.1 hb1.2 hb2.2,
          hdot _ _ hb1.1 hb2.1 hb1.1 hb2.1,
          hdot _ _ hb1.2 hb2.2 hb1.2 hb2.2,
          hdot _ _ hb1.1 hb2.1 hb1.2 hb2.2⟩

/-- **Exact Midpoint Packet Weight Bound at `σ = μ / 2`:**
leaves a full `exp(-(μ / 4) |z|₁)` tail margin for exponential truncation and history bounds! -/
public theorem midpoint_packet_weight_le {μ : ℝ} (hμ : 0 < μ) (z : LatticeSite) :
    quadPacketWeight (μ / 2) (midR z, midR z) +
    quadPacketWeight (μ / 2) (midS z, midS z) +
    2 * quadPacketWeight (μ / 2) (midR z, midS z) ≤
      4 * kineticCompConst μ * Real.exp ((3 * μ / 4) * latDist (0, 0) z) := by
  have hml := midpoint_packet_length_le z
  let u := latDist (0, 0) z
  have hu_nn : 0 ≤ u := by unfold u latDist; positivity
  have hsingle : ∀ p q : LatticeSite,
      1 + ((|p.1| + |p.2| + |q.1| + |q.2| : ℤ) : ℝ) ≤ 3 + u →
      4 * (|(p.1 * q.1 + p.2 * q.2 : ℤ)| : ℝ) ≤ (u + 2) ^ 2 →
      quadPacketWeight (μ / 2) (p, q) ≤ kineticCompConst μ * Real.exp ((3 * μ / 4) * u) := by
    intro p q hlen hdot
    unfold quadPacketWeight pathWeight kineticCompConst
    set Lpq : ℝ := 1 + ((|p.1| + |p.2| + |q.1| + |q.2| : ℤ) : ℝ)
    have hLpq_ge1 : 1 ≤ Lpq := by
      dsimp only [Lpq]
      have : (0 : ℝ) ≤ ((|p.1| + |p.2| + |q.1| + |q.2| : ℤ) : ℝ) := by
        exact_mod_cast add_nonneg (add_nonneg (add_nonneg (abs_nonneg p.1) (abs_nonneg p.2))
          (abs_nonneg q.1)) (abs_nonneg q.2)
      linarith
    have h1_part : Real.exp ((μ / 2) * Lpq) * (1 + Lpq) ^ 2 ≤
        Real.exp (3 * μ / 2) * (32 + 64 / μ ^ 2) * Real.exp ((3 * μ / 4) * u) := by
      have hexp1 : Real.exp ((μ / 2) * Lpq) ≤ Real.exp (3 * μ / 2) * Real.exp ((μ / 2) * u) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [hμ, hlen])
      have hsq1 : (1 + Lpq) ^ 2 ≤ (4 + u) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hu2 := sq_le_two_div_sq_exp_kc (show 0 < μ / 4 by linarith) hu_nn
      have h32 : 2 / (μ / 4) ^ 2 = 32 / μ ^ 2 := by field_simp [hμ.ne']; ring
      rw [h32] at hu2
      have hpoly : (4 + u) ^ 2 ≤ (32 + 64 / μ ^ 2) * Real.exp ((μ / 4) * u) := by
        have h1 : (4 + u) ^ 2 ≤ 32 + 2 * u ^ 2 := by nlinarith [sq_nonneg (u - 4)]
        have he1 : 1 ≤ Real.exp ((μ / 4) * u) := Real.one_le_exp (by positivity)
        have h2u : 2 * u ^ 2 ≤ (64 / μ ^ 2) * Real.exp ((μ / 4) * u) := by
          have hmul2 := mul_le_mul_of_nonneg_left hu2 (by norm_num : (0 : ℝ) ≤ 2)
          have hrew : 2 * (32 / μ ^ 2 * Real.exp ((μ / 4) * u)) = (64 / μ ^ 2) * Real.exp ((μ / 4) * u) := by ring
          linarith
        linarith [h1, he1, h2u]
      have hmul := mul_le_mul hexp1 (hsq1.trans hpoly) (by positivity) (by positivity)
      calc Real.exp ((μ / 2) * Lpq) * (1 + Lpq) ^ 2
          ≤ (Real.exp (3 * μ / 2) * Real.exp ((μ / 2) * u)) *
              ((32 + 64 / μ ^ 2) * Real.exp ((μ / 4) * u)) := hmul
        _ = Real.exp (3 * μ / 2) * (32 + 64 / μ ^ 2) *
              (Real.exp ((μ / 2) * u) * Real.exp ((μ / 4) * u)) := by ring
        _ = Real.exp (3 * μ / 2) * (32 + 64 / μ ^ 2) * Real.exp ((3 * μ / 4) * u) := by
            rw [← Real.exp_add]; congr 2; ring
    have h2_part : (|(p.1 * q.1 + p.2 * q.2 : ℤ)| : ℝ) * (Real.exp ((μ / 2) * 3) * (1 + 3) ^ 2) ≤
        Real.exp (3 * μ / 2) * (32 + 64 / μ ^ 2) * Real.exp ((3 * μ / 4) * u) := by
      have h16 : (|(p.1 * q.1 + p.2 * q.2 : ℤ)| : ℝ) * (1 + 3) ^ 2 ≤ 4 * (u + 2) ^ 2 := by
        linarith
      have hpoly2 : 4 * (u + 2) ^ 2 ≤ 32 + 8 * u ^ 2 := by nlinarith [sq_nonneg (u - 2)]
      have hu2 := sq_le_two_div_sq_exp_kc (show 0 < 3 * μ / 4 by linarith) hu_nn
      have hcoef : 8 * (2 / (3 * μ / 4) ^ 2) ≤ 64 / μ ^ 2 := by
        have hrew : 8 * (2 / (3 * μ / 4) ^ 2) = 256 / (9 * μ ^ 2) := by field_simp [hμ.ne']; ring
        rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos hμ]
      have he1 : 1 ≤ Real.exp ((3 * μ / 4) * u) := Real.one_le_exp (by positivity)
      have hbd : (|(p.1 * q.1 + p.2 * q.2 : ℤ)| : ℝ) * (1 + 3) ^ 2 ≤
          (32 + 64 / μ ^ 2) * Real.exp ((3 * μ / 4) * u) := by
        have hstep1 : 8 * u ^ 2 ≤ 8 * (2 / (3 * μ / 4) ^ 2) * Real.exp ((3 * μ / 4) * u) := by
          nlinarith [hu2]
        have hstep2 : 8 * (2 / (3 * μ / 4) ^ 2) * Real.exp ((3 * μ / 4) * u) ≤
            (64 / μ ^ 2) * Real.exp ((3 * μ / 4) * u) :=
          mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
        linarith
      have hexp3 : Real.exp ((μ / 2) * 3) = Real.exp (3 * μ / 2) := by congr 1; ring
      calc (|(p.1 * q.1 + p.2 * q.2 : ℤ)| : ℝ) * (Real.exp ((μ / 2) * 3) * (1 + 3) ^ 2)
          = Real.exp (3 * μ / 2) * ((|(p.1 * q.1 + p.2 * q.2 : ℤ)| : ℝ) * (1 + 3) ^ 2) := by rw [hexp3]; ring
        _ ≤ Real.exp (3 * μ / 2) * ((32 + 64 / μ ^ 2) * Real.exp ((3 * μ / 4) * u)) :=
            mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
        _ = _ := by ring
    dsimp only []
    have hsum_eq :
        Real.exp (3 * μ / 2) * (32 + 64 / μ ^ 2) * Real.exp ((3 * μ / 4) * u) +
        Real.exp (3 * μ / 2) * (32 + 64 / μ ^ 2) * Real.exp ((3 * μ / 4) * u) =
        Real.exp (3 * μ / 2) * (64 + 128 / μ ^ 2) * Real.exp ((3 * μ / 4) * u) := by ring
    exact (add_le_add h1_part h2_part).trans hsum_eq.le
  have h1 := hsingle (midR z) (midR z) hml.1 hml.2.2.2.1
  have h2 := hsingle (midS z) (midS z) hml.2.1 hml.2.2.2.2.1
  have h3 := hsingle (midR z) (midS z) hml.2.2.1 hml.2.2.2.2.2
  linarith

private lemma quadCoeffNorm_smul_le (σ c : ℝ) (x : QuadCoeffList) :
    quadCoeffNorm σ (c • x) ≤ |c| * quadCoeffNorm σ x := by
  have hsub : (c • x).support ⊆ x.support := Finsupp.support_smul
  rw [quadCoeffNorm_eq_sum_of_subset σ (c • x) x.support hsub, quadCoeffNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun rs _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, abs_mul, mul_assoc]

private lemma quadCoeffNorm_single (σ : ℝ) (rs : LatticeSite × LatticeSite) (c : ℝ) :
    quadCoeffNorm σ (Finsupp.single rs c) = |c| * quadPacketWeight σ rs := by
  rw [quadCoeffNorm_eq_sum_of_subset σ (Finsupp.single rs c) {rs} Finsupp.support_single_subset,
    Finset.sum_singleton, Finsupp.single_eq_same]

private lemma quadCoeffNorm_sum_le {ι : Type*} (σ : ℝ) (S : Finset ι) (f : ι → QuadCoeffList) :
    quadCoeffNorm σ (∑ i ∈ S, f i) ≤ ∑ i ∈ S, quadCoeffNorm σ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [quadCoeffNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (quadCoeffNorm_add_le σ (f a) (∑ i ∈ s, f i)).trans (add_le_add le_rfl ih)

private lemma quadCoeffNorm_midpoint_term_le {μ : ℝ} (hμ : 0 < μ) (c : ℝ) (z : LatticeSite) :
    quadCoeffNorm (μ / 2)
      ((c / 4) • (Finsupp.single (midR z, midR z) (1 : ℝ) +
                  Finsupp.single (midS z, midS z) (1 : ℝ) -
                  (2 : ℝ) • Finsupp.single (midR z, midS z) (1 : ℝ))) ≤
      |c| * kineticCompConst μ * Real.exp ((3 * μ / 4) * latDist (0, 0) z) := by
  let t1 := Finsupp.single (midR z, midR z) (1 : ℝ)
  let t2 := Finsupp.single (midS z, midS z) (1 : ℝ)
  let t3 := (2 : ℝ) • Finsupp.single (midR z, midS z) (1 : ℝ)
  have htri : quadCoeffNorm (μ / 2) (t1 + t2 - t3) ≤
      quadPacketWeight (μ / 2) (midR z, midR z) +
      quadPacketWeight (μ / 2) (midS z, midS z) +
      2 * quadPacketWeight (μ / 2) (midR z, midS z) := by
    rw [sub_eq_add_neg]
    have h1 := (quadCoeffNorm_add_le (μ / 2) (t1 + t2) (-t3)).trans
      (add_le_add (quadCoeffNorm_add_le (μ / 2) t1 t2) (by rw [quadCoeffNorm_neg]))
    have ht1 : quadCoeffNorm (μ / 2) t1 = quadPacketWeight (μ / 2) (midR z, midR z) := by
      simp [t1, quadCoeffNorm_single]
    have ht2 : quadCoeffNorm (μ / 2) t2 = quadPacketWeight (μ / 2) (midS z, midS z) := by
      simp [t2, quadCoeffNorm_single]
    have ht3 : quadCoeffNorm (μ / 2) t3 ≤ 2 * quadPacketWeight (μ / 2) (midR z, midS z) := by
      have := quadCoeffNorm_smul_le (μ / 2) (2 : ℝ) (Finsupp.single (midR z, midS z) (1 : ℝ))
      simp [t3, quadCoeffNorm_single] at this ⊢
    linarith
  have hsm := (quadCoeffNorm_smul_le (μ / 2) (c / 4) (t1 + t2 - t3)).trans
    (mul_le_mul_of_nonneg_left (htri.trans (midpoint_packet_weight_le hμ z)) (abs_nonneg _))
  have hc4 : |c / 4| = |c| / 4 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [hc4] at hsm
  linarith

/-- **Uniform-in-`h, R` Norm Bound of `kineticCompList fam h R` in `quadCoeffNorm (fam.m_op / 2)`!** -/
public theorem kineticCompList_norm_le {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h R : ℕ) :
    quadCoeffNorm (fam.m_op / 2) (kineticCompList fam h R) ≤
      kineticCompConst fam.m_op * famKExpConst fam := by
  unfold kineticCompList
  have h1 := quadCoeffNorm_sum_le (fam.m_op / 2) (latticeBall R)
    (fun z => (fam.K h (0, 0) z / 4) •
      (Finsupp.single (midR z, midR z) (1 : ℝ) +
       Finsupp.single (midS z, midS z) (1 : ℝ) -
       (2 : ℝ) • Finsupp.single (midR z, midS z) (1 : ℝ)))
  have h2 : ∑ z ∈ latticeBall R,
        quadCoeffNorm (fam.m_op / 2)
          ((fam.K h (0, 0) z / 4) •
            (Finsupp.single (midR z, midR z) (1 : ℝ) +
             Finsupp.single (midS z, midS z) (1 : ℝ) -
             (2 : ℝ) • Finsupp.single (midR z, midS z) (1 : ℝ))) ≤
      kineticCompConst fam.m_op *
        ∑ z ∈ latticeBall R, |fam.K h (0, 0) z| * Real.exp (fam.m_op * latDist (0, 0) z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have htm := quadCoeffNorm_midpoint_term_le fam.hm_op (fam.K h (0, 0) z) z
    have hd : 0 ≤ latDist (0, 0) z := by unfold latDist; positivity
    have hexp : Real.exp ((3 * fam.m_op / 4) * latDist (0, 0) z) ≤ Real.exp (fam.m_op * latDist (0, 0) z) :=
      Real.exp_le_exp.mpr (by nlinarith [fam.hm_op, hd])
    have hc_nn : 0 ≤ kineticCompConst fam.m_op := by unfold kineticCompConst; positivity
    calc _ ≤ |fam.K h (0, 0) z| * kineticCompConst fam.m_op * Real.exp ((3 * fam.m_op / 4) * latDist (0, 0) z) := htm
      _ ≤ |fam.K h (0, 0) z| * kineticCompConst fam.m_op * Real.exp (fam.m_op * latDist (0, 0) z) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg (abs_nonneg _) hc_nn)
      _ = _ := by ring
  have hts := ((fam_K_exp_tsum fam h (0, 0)).1.sum_le_tsum (latticeBall R)
    (fun _ _ => by positivity)).trans (fam_K_exp_tsum fam h (0, 0)).2
  have hc_nn : 0 ≤ kineticCompConst fam.m_op := by unfold kineticCompConst; positivity
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left hts hc_nn)

/-- **Exponential Truncation Cauchy Tail of `kineticCompList` in `quadCoeffNorm (fam.m_op / 2)`:**
for EVERY `h` and `R₁ ≤ R₂`:
`quadCoeffNorm (fam.m_op / 2) (kineticCompList fam h R₂ - kineticCompList fam h R₁) ≤ kineticCompConst fam.m_op * famKExpConst fam * exp(-(fam.m_op / 4) * R₁)`! -/
public theorem kineticCompList_cauchy_tail_le {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h R₁ R₂ : ℕ) (hR : R₁ ≤ R₂) :
    quadCoeffNorm (fam.m_op / 2) (kineticCompList fam h R₂ - kineticCompList fam h R₁) ≤
      kineticCompConst fam.m_op * famKExpConst fam * Real.exp (-(fam.m_op / 4) * (R₁ : ℝ)) := by
  have hsub : latticeBall R₁ ⊆ latticeBall R₂ := fun z hz =>
    (mem_latticeBall_iff R₂ z).mpr (((mem_latticeBall_iff R₁ z).mp hz).trans (by exact_mod_cast hR))
  let term : LatticeSite → QuadCoeffList := fun z =>
    (fam.K h (0, 0) z / 4) •
      (Finsupp.single (midR z, midR z) (1 : ℝ) +
       Finsupp.single (midS z, midS z) (1 : ℝ) -
       (2 : ℝ) • Finsupp.single (midR z, midS z) (1 : ℝ))
  have hdiff : kineticCompList fam h R₂ - kineticCompList fam h R₁ =
      ∑ z ∈ latticeBall R₂ \ latticeBall R₁, term z := by
    unfold kineticCompList
    rw [← Finset.sum_sdiff hsub]; abel
  rw [hdiff]
  have h1 := quadCoeffNorm_sum_le (fam.m_op / 2) (latticeBall R₂ \ latticeBall R₁) term
  have hc_nn : 0 ≤ kineticCompConst fam.m_op := by unfold kineticCompConst; positivity
  have h2 : ∑ z ∈ latticeBall R₂ \ latticeBall R₁, quadCoeffNorm (fam.m_op / 2) (term z) ≤
      kineticCompConst fam.m_op * Real.exp (-(fam.m_op / 4) * (R₁ : ℝ)) *
        ∑ z ∈ latticeBall R₂ \ latticeBall R₁, |fam.K h (0, 0) z| * Real.exp (fam.m_op * latDist (0, 0) z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    have hnot : z ∉ latticeBall R₁ := (Finset.mem_sdiff.mp hz).2
    have hgt : (R₁ : ℝ) ≤ latDist (0, 0) z := by
      have hnot' : ¬ |z.1| + |z.2| ≤ (R₁ : ℤ) := fun hle => hnot ((mem_latticeBall_iff R₁ z).mpr hle)
      have hint : (R₁ : ℤ) ≤ |z.1| + |z.2| := by omega
      have hlat : latDist (0, 0) z = ((|z.1| + |z.2| : ℤ) : ℝ) := by unfold latDist; simp [abs_neg]
      rw [hlat]; exact_mod_cast hint
    have htm := quadCoeffNorm_midpoint_term_le fam.hm_op (fam.K h (0, 0) z) z
    have hexp : Real.exp ((3 * fam.m_op / 4) * latDist (0, 0) z) ≤
        Real.exp (-(fam.m_op / 4) * (R₁ : ℝ)) * Real.exp (fam.m_op * latDist (0, 0) z) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [fam.hm_op, hgt])
    calc quadCoeffNorm (fam.m_op / 2) (term z)
        ≤ |fam.K h (0, 0) z| * kineticCompConst fam.m_op * Real.exp ((3 * fam.m_op / 4) * latDist (0, 0) z) := htm
      _ ≤ |fam.K h (0, 0) z| * kineticCompConst fam.m_op *
            (Real.exp (-(fam.m_op / 4) * (R₁ : ℝ)) * Real.exp (fam.m_op * latDist (0, 0) z)) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg (abs_nonneg _) hc_nn)
      _ = _ := by ring
  have hts := ((fam_K_exp_tsum fam h (0, 0)).1.sum_le_tsum (latticeBall R₂ \ latticeBall R₁)
    (fun _ _ => by positivity)).trans (fam_K_exp_tsum fam h (0, 0)).2
  have h3 := mul_le_mul_of_nonneg_left hts
    (mul_nonneg hc_nn (Real.exp_pos (-(fam.m_op / 4) * (R₁ : ℝ))).le)
  have hrew : kineticCompConst fam.m_op * Real.exp (-(fam.m_op / 4) * (R₁ : ℝ)) * famKExpConst fam =
      kineticCompConst fam.m_op * famKExpConst fam * Real.exp (-(fam.m_op / 4) * (R₁ : ℝ)) := by ring
  linarith [h1.trans h2]

/-- **Uniform `L^{-h}` History-Difference Bound of `kineticCompList` in `quadCoeffNorm (fam.m_op / 2)`:**
for EVERY `h ≤ hbar` and EVERY truncation `R`:
`quadCoeffNorm (fam.m_op / 2) (kineticCompList fam hbar R - kineticCompList fam h R) ≤ kineticCompConst fam.m_op * fam.C_hist * L^{-h}`! -/
public theorem kineticCompList_hist_diff_le {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h hbar R : ℕ) (hh : h ≤ hbar) :
    quadCoeffNorm (fam.m_op / 2) (kineticCompList fam hbar R - kineticCompList fam h R) ≤
      kineticCompConst fam.m_op * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := by
  let pkt : LatticeSite → QuadCoeffList := fun z =>
    Finsupp.single (midR z, midR z) (1 : ℝ) +
    Finsupp.single (midS z, midS z) (1 : ℝ) -
    (2 : ℝ) • Finsupp.single (midR z, midS z) (1 : ℝ)
  have hdiff : kineticCompList fam hbar R - kineticCompList fam h R =
      ∑ z ∈ latticeBall R, ((fam.K hbar (0, 0) z - fam.K h (0, 0) z) / 4) • pkt z := by
    unfold kineticCompList
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [sub_div, sub_smul]
  rw [hdiff]
  have h1 := quadCoeffNorm_sum_le (fam.m_op / 2) (latticeBall R)
    (fun z => ((fam.K hbar (0, 0) z - fam.K h (0, 0) z) / 4) • pkt z)
  have hc_nn : 0 ≤ kineticCompConst fam.m_op := by unfold kineticCompConst; positivity
  have h2 : ∑ z ∈ latticeBall R,
        quadCoeffNorm (fam.m_op / 2) (((fam.K hbar (0, 0) z - fam.K h (0, 0) z) / 4) • pkt z) ≤
      kineticCompConst fam.m_op *
        ∑ z ∈ latticeBall R, |fam.K hbar (0, 0) z - fam.K h (0, 0) z| * Real.exp (fam.m_op * latDist (0, 0) z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have htm := quadCoeffNorm_midpoint_term_le fam.hm_op (fam.K hbar (0, 0) z - fam.K h (0, 0) z) z
    have hd : 0 ≤ latDist (0, 0) z := by unfold latDist; positivity
    have hexp : Real.exp ((3 * fam.m_op / 4) * latDist (0, 0) z) ≤ Real.exp (fam.m_op * latDist (0, 0) z) :=
      Real.exp_le_exp.mpr (by nlinarith [fam.hm_op, hd])
    calc _ ≤ |fam.K hbar (0, 0) z - fam.K h (0, 0) z| * kineticCompConst fam.m_op *
              Real.exp ((3 * fam.m_op / 4) * latDist (0, 0) z) := htm
      _ ≤ |fam.K hbar (0, 0) z - fam.K h (0, 0) z| * kineticCompConst fam.m_op *
            Real.exp (fam.m_op * latDist (0, 0) z) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg (abs_nonneg _) hc_nn)
      _ = _ := by ring
  have hhist := (fam.history_diff_bounds h hbar hh).2 (0, 0) (latticeBall R)
  have hhist' : ∑ z ∈ latticeBall R, |fam.K hbar (0, 0) z - fam.K h (0, 0) z| *
        Real.exp (fam.m_op * latDist (0, 0) z) ≤ fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := by
    simpa only [latDist] using hhist
  have h3 := (h1.trans h2).trans (mul_le_mul_of_nonneg_left hhist' hc_nn)
  linarith

/-! ### 4. Exact Doubled Affine Kinetic Trace Identity (`+(3 d / 2) ∑_{h < s} α_h`) -/

/-- **Exact Doubled Affine Kinetic Shift Identity (`+(3 d / 2) ∑_{h < s} α_h`):**
combining `GaussianWickAndSchur30B.exact_doubled_layer_kinetic_expect` across all `s` steps
`h = 0, ..., s - 1` (output layer `r_h = s - 1 - h`, precision `K_{h+1}`), replacing
`α_h (Dir / 2)` by `α_h (K_{h+1} / 2)` (while retaining `α_h (Dir - K_{h+1}) / 2` in the
compensated quadratic list) shifts the doubled expectation of
`-∑_{h < s} (α_h / 2) ⟨X_{s-1-h}, K_{h+1} X_{s-1-h}⟩` by EXACTLY `+(3 * M.dim / 2) * ∑_{h < s} α_h`
with ZERO error! -/
public theorem exact_doubled_affine_kinetic_shift
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (m : ℕ) [NeZero m] (s : ℕ)
    {Dm D2m : ℕ}
    (eIdx_m : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin Dm)
    (eIdx_2m : MultiLayerUnpinnedSite (2 * m) L s × Fin M.dim ≃ Fin D2m)
    (α : ℕ → ℝ) :
    let Qm := multiLayerFullMatrix spec m s eIdx_m
    let Q2m := multiLayerFullMatrix spec (2 * m) s eIdx_2m
    let kinE : ∀ (m' : ℕ) [NeZero m'] {D' : ℕ}
        (_e' : MultiLayerUnpinnedSite m' L s × Fin M.dim ≃ Fin D')
        (_r : Fin (s + 1)) (_z : Fin D' → ℝ), ℝ :=
      fun m' _ _ e' r z =>
        ∑ a : Fin M.dim,
          let f := extendPinnedScalar (fun p => z (e' (p, a))) r
          ∑ x : TorusSite (torusDim m' L r.val), ∑ y : TorusSite (torusDim m' L r.val),
            f x * torusK fam (s - r.val) (torusDim m' L r.val) x y * f y
    (∑ h : Fin s,
      (4 * (∫ z, -(α h.val / 2) * kinE m eIdx_m ⟨s - 1 - h.val, by omega⟩ z ∂(centeredGaussProb Qm)) -
        (∫ z, -(α h.val / 2) * kinE (2 * m) eIdx_2m ⟨s - 1 - h.val, by omega⟩ z ∂(centeredGaussProb Q2m)))) =
      (3 * (M.dim : ℝ) / 2) * ∑ h ∈ Finset.range s, α h := by
  intro Qm Q2m kinE
  have hkin := exact_doubled_layer_kinetic_expect M hM hL fam spec hbwt m s eIdx_m eIdx_2m
  have hterm : ∀ h : Fin s,
      4 * (∫ z, -(α h.val / 2) * kinE m eIdx_m ⟨s - 1 - h.val, by omega⟩ z ∂(centeredGaussProb Qm)) -
        (∫ z, -(α h.val / 2) * kinE (2 * m) eIdx_2m ⟨s - 1 - h.val, by omega⟩ z ∂(centeredGaussProb Q2m)) =
      (3 * (M.dim : ℝ) / 2) * α h.val := by
    intro h
    rw [integral_const_mul, integral_const_mul]
    have hk := hkin ⟨s - 1 - h.val, by omega⟩
    dsimp only [Qm, Q2m, kinE] at hk ⊢
    have hfac :
        4 * (-(α h.val / 2) *
          ∫ z, kinE m eIdx_m ⟨s - 1 - h.val, by omega⟩ z ∂(centeredGaussProb Qm)) -
        -(α h.val / 2) *
          ∫ z, kinE (2 * m) eIdx_2m ⟨s - 1 - h.val, by omega⟩ z ∂(centeredGaussProb Q2m) =
        -(α h.val / 2) *
          (4 * (∫ z, kinE m eIdx_m ⟨s - 1 - h.val, by omega⟩ z ∂(centeredGaussProb Qm)) -
            (∫ z, kinE (2 * m) eIdx_2m ⟨s - 1 - h.val, by omega⟩ z ∂(centeredGaussProb Q2m))) := by ring
    dsimp only [Qm, Q2m, kinE] at hfac
    rw [hfac, hk]; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range α s]

end PCMMassGap
