-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finsupp.Basic
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.TorusPeriodizedOperators30B
public import PCMMassGap.Proofs.KineticCompensationAndBulkDrift30B
public import PCMMassGap.Proofs.DihedralPacketAndSchurCov30B
public import PCMMassGap.Proofs.FullCoeffSpace30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing Raw Affine Trace of Compensated Substitution & Canonical Order-2 Step Algebra

Pure-Lean formalization (standard axioms only) proving that the full infinite-support
compensated degree-2 substitution operator `fullQuadSubstOp` has identically zero raw affine
trace, and wiring the exact pre-compensation readout `α_h` and post-compensation reset to zero:

1. **Exact First Moments of `substKerDiff (fam.P h)` (`substKerDiff_first_moment`):**
   - For EVERY `L ≥ 6`, `fam`, `h`, fine anchor `o`, offset `r`, and coarse anchor `O`:
     - `∑' u, substKerDiff (fam.P h) o r (O + u) = 0`,
     - `∑' u, substKerDiff (fam.P h) o r (O + u) * u.1 = r.1 / L`,
     - `∑' u, substKerDiff (fam.P h) o r (O + u) * u.2 = r.2 / L`.
2. **Exact Vanishing Raw Affine Trace of `quadSubstKernel (fam.P h)` (`quadSubstKernel_raw_affine_trace_zero`):**
   - For EVERY `O, o, rs`:
     `∑' uu, quadSubstKernel (fam.P h) O o rs uu * (uu.1 · uu.2) = 0`
     (exact cancellation `(r · s)/L² - (r · s)/L² = 0` from `D₄`-invariance of dot product + `P` first moments).
3. **Full-Space Raw Affine Functional `fullQuadRawAffineCoeff` on `FullQuadCoeffSpace σ`:**
   - Proves absolute summability, linearity (`add`, `smul`), exact `(pathWeight σ 3)⁻¹`-Lipschitz
     continuity in `weightedL1Norm`, agreement with `quadRawAffineCoeff` on finite lists, and
     `fullQuadRawAffineCoeff c_kin = -1` on the `FullQuadCoeffSpace (fam.m_op / 2)` limit `c_kin`
     of `kineticCompList fam h R`.
4. **Full Infinite-Support Vanishing Trace (`fullQuadSubstOp_raw_affine_trace_zero`):**
   - By finite-support density + `fullQuadSubstOp_diff_contraction` + `fullQuadRawAffineCoeff_lip`,
     proves `fullQuadRawAffineCoeff (fullQuadSubstOp L (fam.P h) O c) = 0` for EVERY
     `c : LatticeSite → FullQuadCoeffSpace σ` under `SatisfiesAppB5`!
5. **Canonical Order-2 Step Readout & Compensation Reset (`canonical_quad_step_alpha_and_compensation`):**
   - Setting `Q_raw := fullQuadSubstOp L (fam.P h) O Q_comp + S2_raw`, reading `α := fullQuadRawAffineCoeff Q_raw`
     BEFORE adding the kinetic correction, and setting `Q_next := Q_raw + α • c_kin_{h+1}` proves BOTH:
     - `α = fullQuadRawAffineCoeff S2_raw` (complete decoupling from compensated inputs `Q_comp`),
     - `fullQuadRawAffineCoeff Q_next = 0` (exact preservation of zero raw affine trace!).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Filter

/-! ### 1. Exact First Moments of `substKerDiff (fam.P h)` -/

private lemma abs_le_one_div_exp_srt {μ t : ℝ} (hμ : 0 < μ) :
    t ≤ (1 / μ) * Real.exp (μ * t) := by
  have h1 : 1 + μ * t ≤ Real.exp (μ * t) := by linarith [Real.add_one_le_exp (μ * t)]
  have h2 : t * μ ≤ Real.exp (μ * t) := by linarith
  calc t = (t * μ) / μ := by field_simp [hμ.ne']
    _ ≤ Real.exp (μ * t) / μ := div_le_div_of_nonneg_right h2 hμ.le
    _ = (1 / μ) * Real.exp (μ * t) := by ring

private lemma fam_P_abs_and_lin_summable {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (x O : LatticeSite) :
    Summable (fun u : LatticeSite => |fam.P h x (latAdd O u)|) ∧
    Summable (fun u : LatticeSite => |fam.P h x (latAdd O u)| * |(u.1 : ℝ)|) ∧
    Summable (fun u : LatticeSite => |fam.P h x (latAdd O u)| * |(u.2 : ℝ)|) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hPexp : Summable (fun z : LatticeSite => |fam.P h x z| * Real.exp (fam.m_op * siteDistToCoarse L x z)) :=
    summable_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 x)
  let eShift : LatticeSite ≃ LatticeSite :=
    { toFun := fun u => latAdd O u
      invFun := fun z => (z.1 - O.1, z.2 - O.2)
      left_inv := fun ⟨u1, u2⟩ => by simp [latAdd]
      right_inv := fun ⟨z1, z2⟩ => by simp [latAdd] }
  have hPexp_u : Summable (fun u : LatticeSite => |fam.P h x (latAdd O u)| * Real.exp (fam.m_op * siteDistToCoarse L x (latAdd O u))) :=
    eShift.summable_iff.mpr hPexp
  have hPabs_u : Summable (fun u : LatticeSite => |fam.P h x (latAdd O u)|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => ?_) hPexp_u
    exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold siteDistToCoarse; positivity)))
  have hPlin_u : Summable (fun u : LatticeSite => |fam.P h x (latAdd O u)| * siteDistToCoarse L x (latAdd O u)) := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (by unfold siteDistToCoarse; positivity))
      (fun u => ?_) (hPexp_u.mul_left (1 / fam.m_op))
    have hl := abs_le_one_div_exp_srt fam.hm_op (t := siteDistToCoarse L x (latAdd O u))
    calc |fam.P h x (latAdd O u)| * siteDistToCoarse L x (latAdd O u)
        ≤ |fam.P h x (latAdd O u)| * ((1 / fam.m_op) * Real.exp (fam.m_op * siteDistToCoarse L x (latAdd O u))) :=
          mul_le_mul_of_nonneg_left hl (abs_nonneg _)
      _ = _ := by ring
  let c1 : ℝ := |((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ) - (O.1 : ℝ)|
  let c2 : ℝ := |((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ) - (O.2 : ℝ)|
  have hs1 : Summable (fun u : LatticeSite => |fam.P h x (latAdd O u)| * |(u.1 : ℝ)|) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun u => ?_)
      ((hPabs_u.mul_right c1).add hPlin_u)
    have htri : |(u.1 : ℝ)| ≤ c1 + siteDistToCoarse L x (latAdd O u) := by
      have h1 : |(u.1 : ℝ)| ≤ |((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ) - (O.1 : ℝ)| +
          |((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ) - ((O.1 + u.1 : ℤ) : ℝ)| := by
        have heq : (u.1 : ℝ) = (((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ) - (O.1 : ℝ)) -
            (((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ) - ((O.1 + u.1 : ℤ) : ℝ)) := by
          push_cast; ring
        rw [heq]; exact abs_sub _ _
      unfold siteDistToCoarse latAdd
      linarith [abs_nonneg (((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ) - ((O.2 + u.2 : ℤ) : ℝ))]
    calc |fam.P h x (latAdd O u)| * |(u.1 : ℝ)|
        ≤ |fam.P h x (latAdd O u)| * (c1 + siteDistToCoarse L x (latAdd O u)) :=
          mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ = |fam.P h x (latAdd O u)| * c1 + |fam.P h x (latAdd O u)| * siteDistToCoarse L x (latAdd O u) := by ring
  have hs2 : Summable (fun u : LatticeSite => |fam.P h x (latAdd O u)| * |(u.2 : ℝ)|) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun u => ?_)
      ((hPabs_u.mul_right c2).add hPlin_u)
    have htri : |(u.2 : ℝ)| ≤ c2 + siteDistToCoarse L x (latAdd O u) := by
      have h1 : |(u.2 : ℝ)| ≤ |((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ) - (O.2 : ℝ)| +
          |((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ) - ((O.2 + u.2 : ℤ) : ℝ)| := by
        have heq : (u.2 : ℝ) = (((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ) - (O.2 : ℝ)) -
            (((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ) - ((O.2 + u.2 : ℤ) : ℝ)) := by
          push_cast; ring
        rw [heq]; exact abs_sub _ _
      unfold siteDistToCoarse latAdd
      linarith [abs_nonneg (((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ) - ((O.1 + u.1 : ℤ) : ℝ))]
    calc |fam.P h x (latAdd O u)| * |(u.2 : ℝ)|
        ≤ |fam.P h x (latAdd O u)| * (c2 + siteDistToCoarse L x (latAdd O u)) :=
          mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ = |fam.P h x (latAdd O u)| * c2 + |fam.P h x (latAdd O u)| * siteDistToCoarse L x (latAdd O u) := by ring
  exact ⟨hPabs_u, hs1, hs2⟩

/-- **Exact First Moments of `substKerDiff (fam.P h)`:**
for EVERY `L ≥ 6`, `fam`, `h`, fine anchor `o`, offset `r`, and coarse anchor `O`:
1. `∑' u, substKerDiff (fam.P h) o r (O + u) = 0`,
2. `∑' u, substKerDiff (fam.P h) o r (O + u) * u.1 = r.1 / L`,
3. `∑' u, substKerDiff (fam.P h) o r (O + u) * u.2 = r.2 / L`
(plus absolute summability of all three)! -/
public theorem substKerDiff_first_moment {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (o r O : LatticeSite) :
    (Summable (fun u : LatticeSite => |substKerDiff (fam.P h) o r (latAdd O u)|) ∧
     Summable (fun u : LatticeSite => |substKerDiff (fam.P h) o r (latAdd O u) * (u.1 : ℝ)|) ∧
     Summable (fun u : LatticeSite => |substKerDiff (fam.P h) o r (latAdd O u) * (u.2 : ℝ)|)) ∧
    (∑' u : LatticeSite, substKerDiff (fam.P h) o r (latAdd O u) = 0) ∧
    (∑' u : LatticeSite, substKerDiff (fam.P h) o r (latAdd O u) * (u.1 : ℝ) = (r.1 : ℝ) / (L : ℝ)) ∧
    (∑' u : LatticeSite, substKerDiff (fam.P h) o r (latAdd O u) * (u.2 : ℝ) = (r.2 : ℝ) / (L : ℝ)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let x1 : LatticeSite := (o.1 + r.1, o.2 + r.2)
  obtain ⟨ha1, h1x, h1y⟩ := fam_P_abs_and_lin_summable hL fam h x1 O
  obtain ⟨ha0, h0x, h0y⟩ := fam_P_abs_and_lin_summable hL fam h o O
  have hDa : Summable (fun u : LatticeSite => |substKerDiff (fam.P h) o r (latAdd O u)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun u => abs_sub (fam.P h x1 (latAdd O u)) (fam.P h o (latAdd O u))) (ha1.add ha0)
  have hDx : Summable (fun u : LatticeSite => |substKerDiff (fam.P h) o r (latAdd O u) * (u.1 : ℝ)|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => ?_) (h1x.add h0x)
    rw [abs_mul]
    have h1 := abs_sub (fam.P h x1 (latAdd O u)) (fam.P h o (latAdd O u))
    calc |substKerDiff (fam.P h) o r (latAdd O u)| * |(u.1 : ℝ)|
        ≤ (|fam.P h x1 (latAdd O u)| + |fam.P h o (latAdd O u)|) * |(u.1 : ℝ)| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = _ := by ring
  have hDy : Summable (fun u : LatticeSite => |substKerDiff (fam.P h) o r (latAdd O u) * (u.2 : ℝ)|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => ?_) (h1y.add h0y)
    rw [abs_mul]
    have h1 := abs_sub (fam.P h x1 (latAdd O u)) (fam.P h o (latAdd O u))
    calc |substKerDiff (fam.P h) o r (latAdd O u)| * |(u.2 : ℝ)|
        ≤ (|fam.P h x1 (latAdd O u)| + |fam.P h o (latAdd O u)|) * |(u.2 : ℝ)| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = _ := by ring
  let eShift : LatticeSite ≃ LatticeSite :=
    { toFun := fun u => latAdd O u
      invFun := fun z => (z.1 - O.1, z.2 - O.2)
      left_inv := fun ⟨u1, u2⟩ => by simp [latAdd]
      right_inv := fun ⟨z1, z2⟩ => by simp [latAdd] }
  have hsum_P1 : ∀ x : LatticeSite, ∑' u : LatticeSite, fam.P h x (latAdd O u) = 1 := fun x => by
    change ∑' u : LatticeSite, fam.P h x (eShift u) = 1
    rw [eShift.tsum_eq (fun z => fam.P h x z)]
    exact fam.P_constant_one h x
  have hsum_Px : ∀ x : LatticeSite,
      ∑' u : LatticeSite, fam.P h x (latAdd O u) * (u.1 : ℝ) =
        ((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ) - (O.1 : ℝ) := by
    intro x
    obtain ⟨ha, hx, _⟩ := fam_P_abs_and_lin_summable hL fam h x O
    have hs_u : Summable (fun u : LatticeSite => fam.P h x (latAdd O u) * (u.1 : ℝ)) :=
      Summable.of_abs (by simpa only [abs_mul] using hx)
    have hs_1 : Summable (fun u : LatticeSite => fam.P h x (latAdd O u)) := Summable.of_abs ha
    have hmul : (L : ℝ) * (∑' u : LatticeSite, fam.P h x (latAdd O u) * (u.1 : ℝ)) +
        ((L : ℝ) * (O.1 : ℝ) + blockCenterOffset L) = (x.1 : ℝ) := by
      have hrew : (L : ℝ) * (∑' u : LatticeSite, fam.P h x (latAdd O u) * (u.1 : ℝ)) +
          ((L : ℝ) * (O.1 : ℝ) + blockCenterOffset L) * (∑' u : LatticeSite, fam.P h x (latAdd O u)) =
          ∑' u : LatticeSite, fam.P h x (latAdd O u) * ((L : ℝ) * ((latAdd O u).1 : ℝ) + blockCenterOffset L) := by
        rw [← tsum_mul_left, ← tsum_mul_left, ← (hs_u.mul_left _).tsum_add (hs_1.mul_left _)]
        refine tsum_congr fun u => ?_
        unfold latAdd; push_cast; ring
      rw [hsum_P1 x, mul_one] at hrew
      rw [hrew]
      change ∑' u : LatticeSite, fam.P h x (eShift u) * ((L : ℝ) * ((eShift u).1 : ℝ) + blockCenterOffset L) = (x.1 : ℝ)
      rw [eShift.tsum_eq (fun z => fam.P h x z * ((L : ℝ) * (z.1 : ℝ) + blockCenterOffset L))]
      exact fam.P_affine_x h x
    field_simp [hLpos.ne']; linarith
  have hsum_Py : ∀ x : LatticeSite,
      ∑' u : LatticeSite, fam.P h x (latAdd O u) * (u.2 : ℝ) =
        ((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ) - (O.2 : ℝ) := by
    intro x
    obtain ⟨ha, _, hy⟩ := fam_P_abs_and_lin_summable hL fam h x O
    have hs_u : Summable (fun u : LatticeSite => fam.P h x (latAdd O u) * (u.2 : ℝ)) :=
      Summable.of_abs (by simpa only [abs_mul] using hy)
    have hs_1 : Summable (fun u : LatticeSite => fam.P h x (latAdd O u)) := Summable.of_abs ha
    have hmul : (L : ℝ) * (∑' u : LatticeSite, fam.P h x (latAdd O u) * (u.2 : ℝ)) +
        ((L : ℝ) * (O.2 : ℝ) + blockCenterOffset L) = (x.2 : ℝ) := by
      have hrew : (L : ℝ) * (∑' u : LatticeSite, fam.P h x (latAdd O u) * (u.2 : ℝ)) +
          ((L : ℝ) * (O.2 : ℝ) + blockCenterOffset L) * (∑' u : LatticeSite, fam.P h x (latAdd O u)) =
          ∑' u : LatticeSite, fam.P h x (latAdd O u) * ((L : ℝ) * ((latAdd O u).2 : ℝ) + blockCenterOffset L) := by
        rw [← tsum_mul_left, ← tsum_mul_left, ← (hs_u.mul_left _).tsum_add (hs_1.mul_left _)]
        refine tsum_congr fun u => ?_
        unfold latAdd; push_cast; ring
      rw [hsum_P1 x, mul_one] at hrew
      rw [hrew]
      change ∑' u : LatticeSite, fam.P h x (eShift u) * ((L : ℝ) * ((eShift u).2 : ℝ) + blockCenterOffset L) = (x.2 : ℝ)
      rw [eShift.tsum_eq (fun z => fam.P h x z * ((L : ℝ) * (z.2 : ℝ) + blockCenterOffset L))]
      exact fam.P_affine_y h x
    field_simp [hLpos.ne']; linarith
  refine ⟨⟨hDa, hDx, hDy⟩, ?_, ?_, ?_⟩
  · change ∑' u : LatticeSite, (fam.P h x1 (latAdd O u) - fam.P h o (latAdd O u)) = 0
    rw [(Summable.of_abs ha1).tsum_sub (Summable.of_abs ha0), hsum_P1 x1, hsum_P1 o, sub_self]
  · have hrew : (fun u : LatticeSite => substKerDiff (fam.P h) o r (latAdd O u) * (u.1 : ℝ)) =
        fun u => fam.P h x1 (latAdd O u) * (u.1 : ℝ) - fam.P h o (latAdd O u) * (u.1 : ℝ) := by
      ext u; unfold substKerDiff; ring
    rw [hrew, (Summable.of_abs (by simpa only [abs_mul] using h1x)).tsum_sub
      (Summable.of_abs (by simpa only [abs_mul] using h0x)), hsum_Px x1, hsum_Px o]
    dsimp only [x1]; push_cast; field_simp [hLpos.ne']; ring
  · have hrew : (fun u : LatticeSite => substKerDiff (fam.P h) o r (latAdd O u) * (u.2 : ℝ)) =
        fun u => fam.P h x1 (latAdd O u) * (u.2 : ℝ) - fam.P h o (latAdd O u) * (u.2 : ℝ) := by
      ext u; unfold substKerDiff; ring
    rw [hrew, (Summable.of_abs (by simpa only [abs_mul] using h1y)).tsum_sub
      (Summable.of_abs (by simpa only [abs_mul] using h0y)), hsum_Py x1, hsum_Py o]
    dsimp only [x1]; push_cast; field_simp [hLpos.ne']; ring

/-! ### 2. Exact Vanishing Raw Affine Trace of `quadSubstKernel (fam.P h)` -/

private lemma squareSym_dot_eq (g : Fin 8) (r s : LatticeSite) :
    ((squareSym g r).1 : ℝ) * ((squareSym g s).1 : ℝ) +
      ((squareSym g r).2 : ℝ) * ((squareSym g s).2 : ℝ) =
    (r.1 : ℝ) * (s.1 : ℝ) + (r.2 : ℝ) * (s.2 : ℝ) := by
  fin_cases g <;> simp [squareSym] <;> ring

/-- Helper: bilinear product first-moment identity for any pair of offsets `(p, q)`:
`∑' (u₁, u₂), D(p, u₁) D(q, u₂) (u₁ · u₂) = (p · q) / L²`! -/
private lemma substKerDiff_pair_dot_tsum {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (O o p q : LatticeSite) :
    Summable (fun uu : LatticeSite × LatticeSite =>
      |(substKerDiff (fam.P h) o p (latAdd O uu.1) * substKerDiff (fam.P h) o q (latAdd O uu.2)) *
        ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ)|) ∧
    (∑' uu : LatticeSite × LatticeSite,
      (substKerDiff (fam.P h) o p (latAdd O uu.1) * substKerDiff (fam.P h) o q (latAdd O uu.2)) *
        ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ)) =
      ((p.1 : ℝ) * (q.1 : ℝ) + (p.2 : ℝ) * (q.2 : ℝ)) / (L : ℝ) ^ 2 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  obtain ⟨⟨_, hpx, hpy⟩, _, hpx_val, hpy_val⟩ := substKerDiff_first_moment hL fam h o p O
  obtain ⟨⟨_, hqx, hqy⟩, _, hqx_val, hqy_val⟩ := substKerDiff_first_moment hL fam h o q O
  let fp1 : LatticeSite → ℝ := fun u => substKerDiff (fam.P h) o p (latAdd O u) * (u.1 : ℝ)
  let fq1 : LatticeSite → ℝ := fun u => substKerDiff (fam.P h) o q (latAdd O u) * (u.1 : ℝ)
  let fp2 : LatticeSite → ℝ := fun u => substKerDiff (fam.P h) o p (latAdd O u) * (u.2 : ℝ)
  let fq2 : LatticeSite → ℝ := fun u => substKerDiff (fam.P h) o q (latAdd O u) * (u.2 : ℝ)
  have hs1_abs : Summable (fun uu : LatticeSite × LatticeSite => |fp1 uu.1 * fq1 uu.2|) := by
    have h := hpx.mul_of_nonneg hqx (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    exact h.congr fun uu => (abs_mul (fp1 uu.1) (fq1 uu.2)).symm
  have hs2_abs : Summable (fun uu : LatticeSite × LatticeSite => |fp2 uu.1 * fq2 uu.2|) := by
    have h := hpy.mul_of_nonneg hqy (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    exact h.congr fun uu => (abs_mul (fp2 uu.1) (fq2 uu.2)).symm
  have hsplit : ∀ uu : LatticeSite × LatticeSite,
      (substKerDiff (fam.P h) o p (latAdd O uu.1) * substKerDiff (fam.P h) o q (latAdd O uu.2)) *
        ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ) =
      fp1 uu.1 * fq1 uu.2 + fp2 uu.1 * fq2 uu.2 := by
    intro uu; dsimp only [fp1, fq1, fp2, fq2]; push_cast; ring
  have hs_all : Summable (fun uu : LatticeSite × LatticeSite =>
      |(substKerDiff (fam.P h) o p (latAdd O uu.1) * substKerDiff (fam.P h) o q (latAdd O uu.2)) *
        ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ)|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun uu => ?_) (hs1_abs.add hs2_abs)
    rw [hsplit uu]; exact abs_add_le _ _
  refine ⟨hs_all, ?_⟩
  simp_rw [hsplit]
  have hs1 : Summable (fun uu : LatticeSite × LatticeSite => fp1 uu.1 * fq1 uu.2) := Summable.of_abs hs1_abs
  have hs2 : Summable (fun uu : LatticeSite × LatticeSite => fp2 uu.1 * fq2 uu.2) := Summable.of_abs hs2_abs
  rw [hs1.tsum_add hs2,
    hs1.tsum_prod' (fun u1 => (Summable.of_abs hqx).mul_left (fp1 u1)),
    hs2.tsum_prod' (fun u1 => (Summable.of_abs hqy).mul_left (fp2 u1))]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right, tsum_mul_right, hpx_val, hqx_val, hpy_val, hqy_val]
  field_simp [hLpos.ne']

/-- **Exact Vanishing Raw Affine Trace of `quadSubstKernel (fam.P h)` on EVERY Compensated Packet:**
for EVERY `L ≥ 6`, `fam`, `h`, coarse anchor `O`, fine anchor `o`, and input offset pair `rs`:
`∑' uu, quadSubstKernel (fam.P h) O o rs uu * (uu.1 · uu.2) = 0`! -/
public theorem quadSubstKernel_raw_affine_trace_zero {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (O o : LatticeSite) (rs : LatticeSite × LatticeSite) :
    Summable (fun uu : LatticeSite × LatticeSite =>
      |quadSubstKernel (fam.P h) O o rs uu * ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ)|) ∧
    ∑' uu : LatticeSite × LatticeSite,
      quadSubstKernel (fam.P h) O o rs uu * ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ) = 0 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hg := fun g : Fin 8 =>
    substKerDiff_pair_dot_tsum hL fam h O o (squareSym g rs.1) (squareSym g rs.2)
  have he := fun e : LatticeSite => substKerDiff_pair_dot_tsum hL fam h O o e e
  let T1 : LatticeSite × LatticeSite → ℝ := fun uu =>
    (1 / 8 : ℝ) * ∑ g : Fin 8,
      (substKerDiff (fam.P h) o (squareSym g rs.1) (latAdd O uu.1) *
        substKerDiff (fam.P h) o (squareSym g rs.2) (latAdd O uu.2)) *
        ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ)
  let T2 : LatticeSite × LatticeSite → ℝ := fun uu =>
    ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) * (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D,
      (substKerDiff (fam.P h) o e (latAdd O uu.1) * substKerDiff (fam.P h) o e (latAdd O uu.2)) *
        ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ)
  have hrew : ∀ uu : LatticeSite × LatticeSite,
      quadSubstKernel (fam.P h) O o rs uu * ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ) =
      T1 uu - T2 uu := by
    intro uu
    unfold quadSubstKernel T1 T2 latAdd
    rw [sub_mul, mul_assoc (1 / 8 : ℝ), Finset.sum_mul,
      mul_assoc ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) (1 / 4 : ℝ),
      mul_assoc ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ),
      mul_assoc (1 / 4 : ℝ), Finset.sum_mul]
    ring
  have hs1_abs : Summable (fun uu : LatticeSite × LatticeSite => |T1 uu|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun uu => ?_)
      ((summable_sum fun g (_ : g ∈ (Finset.univ : Finset (Fin 8))) => (hg g).1).mul_left (1 / 8 : ℝ))
    dsimp only [T1]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have hs2_abs : Summable (fun uu : LatticeSite × LatticeSite => |T2 uu|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun uu => ?_)
      ((summable_sum fun e (_ : e ∈ unitSteps2D) => (he e).1).mul_left
        (|((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)| * (1 / 4 : ℝ)))
    dsimp only [T2]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have hs_all : Summable (fun uu : LatticeSite × LatticeSite =>
      |quadSubstKernel (fam.P h) O o rs uu * ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ)|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun uu => ?_) (hs1_abs.add hs2_abs)
    rw [hrew uu]; exact abs_sub _ _
  refine ⟨hs_all, ?_⟩
  simp_rw [hrew]
  rw [(Summable.of_abs hs1_abs).tsum_sub (Summable.of_abs hs2_abs)]
  have hval1 : ∑' uu : LatticeSite × LatticeSite, T1 uu =
      ((rs.1.1 : ℝ) * (rs.2.1 : ℝ) + (rs.1.2 : ℝ) * (rs.2.2 : ℝ)) / (L : ℝ) ^ 2 := by
    dsimp only [T1]
    rw [tsum_mul_left, Summable.tsum_finsetSum (fun g _ => Summable.of_abs (hg g).1)]
    have hterm : ∀ g : Fin 8,
        (∑' uu : LatticeSite × LatticeSite,
          (substKerDiff (fam.P h) o (squareSym g rs.1) (latAdd O uu.1) *
            substKerDiff (fam.P h) o (squareSym g rs.2) (latAdd O uu.2)) *
            ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ)) =
        ((rs.1.1 : ℝ) * (rs.2.1 : ℝ) + (rs.1.2 : ℝ) * (rs.2.2 : ℝ)) / (L : ℝ) ^ 2 := fun g => by
      rw [(hg g).2, squareSym_dot_eq g rs.1 rs.2]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hval2 : ∑' uu : LatticeSite × LatticeSite, T2 uu =
      ((rs.1.1 : ℝ) * (rs.2.1 : ℝ) + (rs.1.2 : ℝ) * (rs.2.2 : ℝ)) / (L : ℝ) ^ 2 := by
    dsimp only [T2]
    rw [tsum_mul_left, Summable.tsum_finsetSum (fun e _ => Summable.of_abs (he e).1)]
    have hterm : ∀ e ∈ unitSteps2D,
        (∑' uu : LatticeSite × LatticeSite,
          (substKerDiff (fam.P h) o e (latAdd O uu.1) * substKerDiff (fam.P h) o e (latAdd O uu.2)) *
            ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ)) =
        1 / (L : ℝ) ^ 2 := by
      intro e he_mem
      rw [(he e).2]
      simp only [unitSteps2D, Finset.mem_insert, Finset.mem_singleton] at he_mem
      rcases he_mem with rfl | rfl | rfl | rfl <;> norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const]
    have hcard4 : unitSteps2D.card = 4 := by decide
    rw [hcard4, nsmul_eq_mul]
    push_cast; ring
  rw [hval1, hval2, sub_self]

/-! ### 3. Full-Space Raw Affine Functional `fullQuadRawAffineCoeff` & Infinite-Support Vanishing Trace -/

/-- Raw pre-compensation affine Hessian readout `∑' uu, c.coeff uu * (uu.1 · uu.2)` on the full
infinite-support weighted `ℓ¹` space `FullQuadCoeffSpace σ`. -/
noncomputable def fullQuadRawAffineCoeff {σ : ℝ} (c : FullQuadCoeffSpace σ) : ℝ :=
  ∑' uu : LatticeSite × LatticeSite, c.coeff uu * ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ)

public lemma fullQuadRawAffineCoeff_abs_summable {σ : ℝ} (c : FullQuadCoeffSpace σ) :
    Summable (fun uu : LatticeSite × LatticeSite =>
      |c.coeff uu * ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ)|) := by
  have hw3_pos : 0 < pathWeight σ 3 := pathWeight_pos (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun uu => ?_)
    (c.summable.mul_left (pathWeight σ 3)⁻¹)
  rw [abs_mul]
  have hdot_le : |((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ)| ≤
      (pathWeight σ 3)⁻¹ * quadPacketWeight σ uu := by
    unfold quadPacketWeight
    have hp1 : 0 ≤ pathWeight σ (1 + ((|uu.1.1| + |uu.1.2| + |uu.2.1| + |uu.2.2| : ℤ) : ℝ)) := by
      refine (pathWeight_pos ?_).le
      have : (0 : ℝ) ≤ ((|uu.1.1| + |uu.1.2| + |uu.2.1| + |uu.2.2| : ℤ) : ℝ) := by
        exact_mod_cast add_nonneg (add_nonneg (add_nonneg (abs_nonneg uu.1.1) (abs_nonneg uu.1.2))
          (abs_nonneg uu.2.1)) (abs_nonneg uu.2.2)
      linarith
    rw [inv_mul_eq_div, le_div_iff₀ hw3_pos]
    linarith
  calc |c.coeff uu| * |((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ)|
      ≤ |c.coeff uu| * ((pathWeight σ 3)⁻¹ * quadPacketWeight σ uu) :=
        mul_le_mul_of_nonneg_left hdot_le (abs_nonneg _)
    _ = (pathWeight σ 3)⁻¹ * (|c.coeff uu| * quadPacketWeight σ uu) := by ring

public theorem fullQuadRawAffineCoeff_lip {σ : ℝ} (c₁ c₂ : FullQuadCoeffSpace σ) :
    let hw_nn : ∀ rs, 0 ≤ quadPacketWeight σ rs := fun rs => (quadPacketWeight_pos σ rs).le
    |fullQuadRawAffineCoeff c₁ - fullQuadRawAffineCoeff c₂| ≤
      (pathWeight σ 3)⁻¹ * weightedL1Norm (weightedL1Sub hw_nn c₁ c₂) := by
  intro hw_nn
  have hw3_pos : 0 < pathWeight σ 3 := pathWeight_pos (by norm_num)
  have hs1 := Summable.of_abs (fullQuadRawAffineCoeff_abs_summable c₁)
  have hs2 := Summable.of_abs (fullQuadRawAffineCoeff_abs_summable c₂)
  have hsub_eq : fullQuadRawAffineCoeff c₁ - fullQuadRawAffineCoeff c₂ =
      ∑' uu : LatticeSite × LatticeSite,
        (weightedL1Sub hw_nn c₁ c₂).coeff uu * ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ) := by
    unfold fullQuadRawAffineCoeff
    rw [← hs1.tsum_sub hs2]
    refine tsum_congr fun uu => ?_
    change c₁.coeff uu * _ - c₂.coeff uu * _ = (c₁.coeff uu + -c₂.coeff uu) * _
    ring
  rw [hsub_eq]
  have hs_diff := fullQuadRawAffineCoeff_abs_summable (weightedL1Sub hw_nn c₁ c₂)
  have hnorm_le : |∑' uu : LatticeSite × LatticeSite,
        (weightedL1Sub hw_nn c₁ c₂).coeff uu * ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ)| ≤
      ∑' uu : LatticeSite × LatticeSite,
        |(weightedL1Sub hw_nn c₁ c₂).coeff uu * ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (f := fun uu : LatticeSite × LatticeSite =>
        (weightedL1Sub hw_nn c₁ c₂).coeff uu * ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ))
      (by simpa only [Real.norm_eq_abs] using hs_diff)
  have hterm_le : ∀ uu : LatticeSite × LatticeSite,
      |(weightedL1Sub hw_nn c₁ c₂).coeff uu * ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ)| ≤
      (pathWeight σ 3)⁻¹ * (|(weightedL1Sub hw_nn c₁ c₂).coeff uu| * quadPacketWeight σ uu) := by
    intro uu
    rw [abs_mul]
    have hdot_le : |((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ)| ≤
        (pathWeight σ 3)⁻¹ * quadPacketWeight σ uu := by
      unfold quadPacketWeight
      have hp1 : 0 ≤ pathWeight σ (1 + ((|uu.1.1| + |uu.1.2| + |uu.2.1| + |uu.2.2| : ℤ) : ℝ)) := by
        refine (pathWeight_pos ?_).le
        have : (0 : ℝ) ≤ ((|uu.1.1| + |uu.1.2| + |uu.2.1| + |uu.2.2| : ℤ) : ℝ) := by
          exact_mod_cast add_nonneg (add_nonneg (add_nonneg (abs_nonneg uu.1.1) (abs_nonneg uu.1.2))
            (abs_nonneg uu.2.1)) (abs_nonneg uu.2.2)
        linarith
      rw [inv_mul_eq_div, le_div_iff₀ hw3_pos]; linarith
    calc |(weightedL1Sub hw_nn c₁ c₂).coeff uu| * |((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ)|
        ≤ |(weightedL1Sub hw_nn c₁ c₂).coeff uu| * ((pathWeight σ 3)⁻¹ * quadPacketWeight σ uu) :=
          mul_le_mul_of_nonneg_left hdot_le (abs_nonneg _)
      _ = _ := by ring
  have hle := hs_diff.tsum_le_tsum hterm_le ((weightedL1Sub hw_nn c₁ c₂).summable.mul_left (pathWeight σ 3)⁻¹)
  rw [tsum_mul_left] at hle
  exact hnorm_le.trans hle

public lemma fullQuadRawAffineCoeff_add {σ : ℝ} (c₁ c₂ : FullQuadCoeffSpace σ) :
    let hw_nn : ∀ rs, 0 ≤ quadPacketWeight σ rs := fun rs => (quadPacketWeight_pos σ rs).le
    fullQuadRawAffineCoeff (weightedL1Add hw_nn c₁ c₂) =
      fullQuadRawAffineCoeff c₁ + fullQuadRawAffineCoeff c₂ := by
  intro hw_nn
  unfold fullQuadRawAffineCoeff
  have hs1 := Summable.of_abs (fullQuadRawAffineCoeff_abs_summable c₁)
  have hs2 := Summable.of_abs (fullQuadRawAffineCoeff_abs_summable c₂)
  rw [← hs1.tsum_add hs2]
  refine tsum_congr fun uu => ?_
  change (c₁.coeff uu + c₂.coeff uu) * _ = _
  ring

public lemma fullQuadRawAffineCoeff_smul {σ : ℝ} (a : ℝ) (c : FullQuadCoeffSpace σ) :
    fullQuadRawAffineCoeff (weightedL1Smul a c) = a * fullQuadRawAffineCoeff c := by
  unfold fullQuadRawAffineCoeff
  rw [← tsum_mul_left]
  refine tsum_congr fun uu => ?_
  change (a * c.coeff uu) * _ = _
  ring

public lemma fullQuadRawAffineCoeff_of_list {σ : ℝ} (c : QuadCoeffList) :
    fullQuadRawAffineCoeff (quadCoeffListToFull σ c) = quadRawAffineCoeff c := by
  unfold fullQuadRawAffineCoeff quadCoeffListToFull quadRawAffineCoeff
  rw [tsum_eq_sum (s := c.support) fun uu huu => by
    dsimp only []
    have h0 : c uu = 0 := not_not.mp (Finsupp.mem_support_iff.not.mp huu)
    rw [h0, zero_mul]]

/-- For EVERY `h : ℕ`, the `FullQuadCoeffSpace (fam.m_op / 2)` limit `c_lim` of `kineticCompList fam h R`
has exact raw affine trace **`fullQuadRawAffineCoeff c_lim = -1`**! -/
public theorem fullQuadRawAffineCoeff_kineticCompLimit_eq_neg_one {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (c_lim : FullQuadCoeffSpace (fam.m_op / 2))
    (hlim : ∀ R : ℕ,
      weightedL1Norm (weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le)
        c_lim (quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam h R))) ≤
      kineticCompConst fam.m_op * famKExpConst fam * Real.exp (-(fam.m_op / 4) * (R : ℝ))) :
    fullQuadRawAffineCoeff c_lim = -1 := by
  have ht1 := quadRawAffineCoeff_kineticCompList_tendsto_neg_one hL fam h
  have ht2 : Tendsto (fun R : ℕ => quadRawAffineCoeff (kineticCompList fam h R)) atTop
      (nhds (fullQuadRawAffineCoeff c_lim)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hw3_pos : 0 < pathWeight (fam.m_op / 2) 3 := pathWeight_pos (by norm_num)
    let C := (pathWeight (fam.m_op / 2) 3)⁻¹ * (kineticCompConst fam.m_op * famKExpConst fam)
    have hC_nn : 0 ≤ C := by
      have h1 : 0 ≤ kineticCompConst fam.m_op := by unfold kineticCompConst; positivity
      have h2 : 0 ≤ famKExpConst fam :=
        (tsum_nonneg fun _ => by positivity).trans (fam_K_exp_tsum fam h (0, 0)).2
      exact mul_nonneg (inv_nonneg.mpr hw3_pos.le) (mul_nonneg h1 h2)
    have ht_zero : Tendsto (fun R : ℕ => C * Real.exp (-(fam.m_op / 4) * (R : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun R : ℕ => Real.exp (-(fam.m_op / 4) * (R : ℝ))) atTop (nhds 0) := by
        have heq : (fun R : ℕ => Real.exp (-(fam.m_op / 4) * (R : ℝ))) =
            fun R => Real.exp (-(fam.m_op / 4)) ^ R := by
          ext R; rw [← Real.exp_nat_mul]; congr 1; ring
        rw [heq]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by linarith [fam.hm_op]))
      simpa using h1.const_mul C
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht_zero) ε hε
    refine ⟨N, fun R hR => ?_⟩
    rw [Real.dist_eq, abs_sub_comm, ← fullQuadRawAffineCoeff_of_list (σ := fam.m_op / 2)]
    have hlip := fullQuadRawAffineCoeff_lip c_lim (quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam h R))
    have hbd := hlip.trans (mul_le_mul_of_nonneg_left (hlim R) (inv_nonneg.mpr hw3_pos.le))
    have hN' := hN R hR
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_nn (Real.exp_pos _).le)] at hN'
    have hrew : (pathWeight (fam.m_op / 2) 3)⁻¹ *
        (kineticCompConst fam.m_op * famKExpConst fam * Real.exp (-(fam.m_op / 4) * (R : ℝ))) =
        C * Real.exp (-(fam.m_op / 4) * (R : ℝ)) := by dsimp only [C]; ring
    rw [hrew] at hbd
    exact lt_of_le_of_lt hbd hN'
  exact tendsto_nhds_unique ht2 ht1

/-- **Full Infinite-Support Vanishing Raw Affine Trace of `fullQuadSubstOp`:**
for EVERY `c : LatticeSite → FullQuadCoeffSpace σ` and EVERY `L ≥ L₀` with `SatisfiesAppB5` on
`fam.P h`, the substituted compensated quadratic list has identically ZERO raw affine trace:
**`fullQuadRawAffineCoeff (fullQuadSubstOp L (fam.P h) O c) = 0`**! -/
public theorem fullQuadSubstOp_raw_affine_trace_zero
    (H_blk : SharpO4ClusterBlockInputs)
    {c_star K1 K2 σ : ℝ} (hc : 0 < c_star) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hσ : 0 < σ) (hσ_le : σ ≤ c_star / 2) :
    ∃ (L₀ : ℕ), 16 ≤ L₀ ∧
      ∀ (L : ℕ), L₀ ≤ L →
      ∀ (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ),
        SatisfiesAppB5 L c_star K1 K2 (fam.P h) →
      ∀ (O : LatticeSite) (c : LatticeSite → FullQuadCoeffSpace σ),
        fullQuadRawAffineCoeff (fullQuadSubstOp L (fam.P h) O c) = 0 := by
  obtain ⟨L₀, C_B, hL₀, hCB, hcont⟩ :=
    fullQuadSubstOp_diff_contraction H_blk hc hK1 hK2 hσ hσ_le
  refine ⟨L₀, hL₀, fun L hL fam h hB5 O c => ?_⟩
  have hL6 : 6 ≤ L := by omega
  have hw_nn : ∀ rs, 0 ≤ quadPacketWeight σ rs := fun rs => (quadPacketWeight_pos σ rs).le
  have hw3_pos : 0 < pathWeight σ 3 := pathWeight_pos (by norm_num)
  -- Step 1: Vanishing for ANY finite-support input `c_fin`
  have hfin_zero : ∀ (S : Finset (LatticeSite × LatticeSite)) (c_fin : LatticeSite → FullQuadCoeffSpace σ),
      (∀ o ∈ blockAnchorSites L O, ∀ rs, rs ∉ S → (c_fin o).coeff rs = 0) →
      fullQuadRawAffineCoeff (fullQuadSubstOp L (fam.P h) O c_fin) = 0 := by
    intro S c_fin hsupp
    let A0 : ℝ := ∑ o ∈ blockAnchorSites L O, weightedL1Norm (c_fin o)
    have hA0_nn : 0 ≤ A0 := Finset.sum_nonneg fun o _ => weightedL1Norm_nonneg hw_nn (c_fin o)
    have hbd0 : ∀ o ∈ blockAnchorSites L O, weightedL1Norm (c_fin o - weightedL1Zero) ≤ A0 := by
      intro o ho
      have hsub0 : c_fin o - weightedL1Zero = c_fin o := by
        ext rs; change (c_fin o).coeff rs + -(0 : ℝ) = (c_fin o).coeff rs; ring
      rw [hsub0]
      exact Finset.single_le_sum (fun o' _ => weightedL1Norm_nonneg hw_nn (c_fin o')) ho
    have hcoeff := (hcont L hL (fam.P h) hB5 O c_fin (fun _ => weightedL1Zero) A0 hA0_nn hbd0).1
    unfold fullQuadRawAffineCoeff
    simp_rw [hcoeff]
    unfold fullQuadSubstCoeff
    have hterm_eq : ∀ uu : LatticeSite × LatticeSite,
        (∑ o ∈ blockAnchorSites L O, ∑' rs : LatticeSite × LatticeSite,
          (c_fin o).coeff rs * quadSubstKernel (fam.P h) O o rs uu) *
          ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ) =
        ∑ o ∈ blockAnchorSites L O, ∑ rs ∈ S,
          (c_fin o).coeff rs * (quadSubstKernel (fam.P h) O o rs uu *
            ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ)) := by
      intro uu
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun o ho => ?_
      rw [tsum_eq_sum (s := S) (fun rs hrs => by rw [hsupp o ho rs hrs, zero_mul]), Finset.sum_mul]
      refine Finset.sum_congr rfl fun rs _ => by ring
    simp_rw [hterm_eq]
    have hs_inner : ∀ o ∈ blockAnchorSites L O, ∀ rs ∈ S,
        Summable (fun uu : LatticeSite × LatticeSite =>
          (c_fin o).coeff rs * (quadSubstKernel (fam.P h) O o rs uu *
            ((uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ) : ℝ))) := fun o _ rs _ =>
      (Summable.of_abs (quadSubstKernel_raw_affine_trace_zero hL6 fam h O o rs).1).mul_left _
    rw [Summable.tsum_finsetSum fun o ho => summable_sum fun rs hrs => hs_inner o ho rs hrs]
    refine Finset.sum_eq_zero fun o ho => ?_
    rw [Summable.tsum_finsetSum fun rs hrs => hs_inner o ho rs hrs]
    refine Finset.sum_eq_zero fun rs _ => ?_
    rw [tsum_mul_left, (quadSubstKernel_raw_affine_trace_zero hL6 fam h O o rs).2, mul_zero]
  -- Step 2: Approximate `c` on `blockAnchorSites L O` in `weightedL1Norm` by finite restrictions!
  have habs_le : ∀ ε : ℝ, 0 < ε → |fullQuadRawAffineCoeff (fullQuadSubstOp L (fam.P h) O c)| ≤ ε := by
    intro ε hε
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    let fac : ℝ := (pathWeight σ 3)⁻¹ * (C_B / (L : ℝ))
    have hfac_pos : 0 < fac := mul_pos (inv_pos.mpr hw3_pos) (div_pos hCB hLpos)
    let δ : ℝ := ε / fac
    have hδ_pos : 0 < δ := div_pos hε hfac_pos
    have hex_S : ∀ o : LatticeSite, ∃ S_o : Finset (LatticeSite × LatticeSite),
        ∑' rs : LatticeSite × LatticeSite,
          (if rs ∈ S_o then (0 : ℝ) else |(c o).coeff rs| * quadPacketWeight σ rs) ≤ δ := by
      intro o
      have hhas : Tendsto (fun s : Finset (LatticeSite × LatticeSite) =>
            ∑ b ∈ s, |(c o).coeff b| * quadPacketWeight σ b)
          atTop (nhds (∑' b : LatticeSite × LatticeSite, |(c o).coeff b| * quadPacketWeight σ b)) :=
        (c o).summable.hasSum
      rw [Metric.tendsto_atTop] at hhas
      obtain ⟨S_o, hSo⟩ := hhas δ hδ_pos
      refine ⟨S_o, ?_⟩
      have hsum_eq : (∑' rs : LatticeSite × LatticeSite,
            if rs ∈ S_o then (0 : ℝ) else |(c o).coeff rs| * quadPacketWeight σ rs) =
          (∑' rs : LatticeSite × LatticeSite, |(c o).coeff rs| * quadPacketWeight σ rs) -
            ∑ rs ∈ S_o, |(c o).coeff rs| * quadPacketWeight σ rs := by
        have hfin : (∑ rs ∈ S_o, |(c o).coeff rs| * quadPacketWeight σ rs) =
            ∑' rs : LatticeSite × LatticeSite,
              if rs ∈ S_o then |(c o).coeff rs| * quadPacketWeight σ rs else 0 := by
          rw [tsum_eq_sum (s := S_o) (fun rs hrs => by simp [hrs])]
          exact Finset.sum_congr rfl fun rs hrs => by simp [hrs]
        have hs_in : Summable (fun rs : LatticeSite × LatticeSite =>
            if rs ∈ S_o then |(c o).coeff rs| * quadPacketWeight σ rs else 0) :=
          summable_of_ne_finset_zero (s := S_o) fun rs hrs => by simp [hrs]
        rw [hfin, ← (c o).summable.tsum_sub hs_in]
        refine tsum_congr fun rs => by split_ifs <;> ring
      rw [hsum_eq]
      have hle_dist := hSo S_o Finset.Subset.rfl
      rw [Real.dist_eq, abs_sub_comm] at hle_dist
      have hnn : 0 ≤ (∑' rs, |(c o).coeff rs| * quadPacketWeight σ rs) -
          ∑ rs ∈ S_o, |(c o).coeff rs| * quadPacketWeight σ rs := by
        have := (c o).summable.sum_le_tsum S_o (fun rs _ => mul_nonneg (abs_nonneg _) (hw_nn rs))
        linarith
      rw [abs_of_nonneg hnn] at hle_dist
      exact hle_dist.le
    choose S_of hS_of using hex_S
    let S_all : Finset (LatticeSite × LatticeSite) := (blockAnchorSites L O).biUnion S_of
    let c_tr : LatticeSite → FullQuadCoeffSpace σ := fun o =>
      ⟨fun rs => if rs ∈ S_all then (c o).coeff rs else 0,
       summable_of_ne_finset_zero (s := S_all) fun rs hrs => by simp [hrs]⟩
    have hdiff_le : ∀ o ∈ blockAnchorSites L O, weightedL1Norm (c o - c_tr o) ≤ δ := by
      intro o ho
      have hsub_o : S_of o ⊆ S_all := Finset.subset_biUnion_of_mem S_of ho
      have hpt : ∀ rs : LatticeSite × LatticeSite,
          |(c o - c_tr o).coeff rs| * quadPacketWeight σ rs ≤
          if rs ∈ S_of o then (0 : ℝ) else |(c o).coeff rs| * quadPacketWeight σ rs := by
        intro rs
        change |(c o).coeff rs + -(if rs ∈ S_all then (c o).coeff rs else 0)| * quadPacketWeight σ rs ≤ _
        by_cases h1 : rs ∈ S_of o
        · have h2 : rs ∈ S_all := hsub_o h1
          simp [h1, h2]
        · by_cases h2 : rs ∈ S_all
          · simp [h1, h2]; exact mul_nonneg (abs_nonneg _) (hw_nn rs)
          · simp [h1, h2]
      have hs_out : Summable (fun rs : LatticeSite × LatticeSite =>
          if rs ∈ S_of o then (0 : ℝ) else |(c o).coeff rs| * quadPacketWeight σ rs) :=
        Summable.of_nonneg_of_le (fun rs => by split_ifs <;> [exact le_rfl; exact mul_nonneg (abs_nonneg _) (hw_nn rs)])
          (fun rs => by split_ifs <;> [exact mul_nonneg (abs_nonneg _) (hw_nn rs); exact le_rfl]) (c o).summable
      exact ((c o - c_tr o).summable.tsum_le_tsum hpt hs_out).trans (hS_of o)
    have hcontr := (hcont L hL (fam.P h) hB5 O c c_tr δ hδ_pos.le hdiff_le).2.2.2
    have hzero := hfin_zero S_all c_tr (fun o _ rs hrs => by simp [c_tr, hrs])
    have hlip := fullQuadRawAffineCoeff_lip (fullQuadSubstOp L (fam.P h) O c)
      (fullQuadSubstOp L (fam.P h) O c_tr)
    dsimp only [] at hlip
    rw [hzero, sub_zero] at hlip
    have hsub_eq_inst : weightedL1Sub hw_nn (fullQuadSubstOp L (fam.P h) O c)
        (fullQuadSubstOp L (fam.P h) O c_tr) =
        fullQuadSubstOp L (fam.P h) O c - fullQuadSubstOp L (fam.P h) O c_tr := rfl
    rw [hsub_eq_inst] at hlip
    have hmul := mul_le_mul_of_nonneg_left hcontr (inv_nonneg.mpr hw3_pos.le)
    have hfac_eq : (pathWeight σ 3)⁻¹ * (C_B / (L : ℝ) * δ) = ε := by
      dsimp only [δ, fac]; field_simp [hw3_pos.ne', hCB.ne', hLpos.ne']
    linarith
  have hzero : |fullQuadRawAffineCoeff (fullQuadSubstOp L (fam.P h) O c)| = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using habs_le ε hε) (abs_nonneg _)
  exact abs_eq_zero.mp hzero

/-! ### 4. Canonical Order-2 Step Readout & Post-Compensation Zero-Trace Reset -/

/-- **Canonical Order-2 Step Readout & Compensation Reset:**
given ANY incoming compensated quadratic list `Q_comp : LatticeSite → FullQuadCoeffSpace (fam.m_op / 2)`,
ANY raw source list `S2_raw : FullQuadCoeffSpace (fam.m_op / 2)` at step `h`, and the exact
`FullQuadCoeffSpace (fam.m_op / 2)` limit `c_kin` of `kineticCompList fam (h + 1) R`:
setting
- `Q_raw := fullQuadSubstOp L (fam.P h) O Q_comp + S2_raw`,
- `α := fullQuadRawAffineCoeff Q_raw` (read BEFORE adding the kinetic correction),
- `Q_next := Q_raw + α • c_kin`
proves BOTH:
1. **`α = fullQuadRawAffineCoeff S2_raw`** (exact decoupling of `α` from compensated inputs `Q_comp`),
2. **`fullQuadRawAffineCoeff Q_next = 0`** (exact preservation of zero raw affine trace!). -/
public theorem canonical_quad_step_alpha_and_compensation
    (H_blk : SharpO4ClusterBlockInputs)
    {c_star K1 K2 : ℝ} (hc : 0 < c_star) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) :
    ∃ (L₀ : ℕ), 16 ≤ L₀ ∧
      ∀ (L : ℕ), L₀ ≤ L →
      ∀ (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ),
        fam.m_op = c_star →
        SatisfiesAppB5 L c_star K1 K2 (fam.P h) →
      ∀ (O : LatticeSite) (Q_comp : LatticeSite → FullQuadCoeffSpace (fam.m_op / 2))
        (S2_raw c_kin : FullQuadCoeffSpace (fam.m_op / 2)),
        (∀ R : ℕ,
          weightedL1Norm (weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le)
            c_kin (quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam (h + 1) R))) ≤
          kineticCompConst fam.m_op * famKExpConst fam * Real.exp (-(fam.m_op / 4) * (R : ℝ))) →
        let hw_nn : ∀ rs, 0 ≤ quadPacketWeight (fam.m_op / 2) rs :=
          fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le
        let Q_raw := weightedL1Add hw_nn (fullQuadSubstOp L (fam.P h) O Q_comp) S2_raw
        let α := fullQuadRawAffineCoeff Q_raw
        let Q_next := weightedL1Add hw_nn Q_raw (weightedL1Smul α c_kin)
        α = fullQuadRawAffineCoeff S2_raw ∧ fullQuadRawAffineCoeff Q_next = 0 := by
  obtain ⟨L₀, hL₀, hzero_all⟩ :=
    fullQuadSubstOp_raw_affine_trace_zero H_blk hc hK1 hK2 (σ := c_star / 2)
      (half_pos hc) le_rfl
  refine ⟨L₀, hL₀, fun L hL fam h hm_eq hB5 O Q_comp S2_raw c_kin hkin_lim => ?_⟩
  intro hw_nn Q_raw α Q_next
  have hL6 : 6 ≤ L := by omega
  have hsubst0 : fullQuadRawAffineCoeff (fullQuadSubstOp L (fam.P h) O Q_comp) = 0 := by
    cases hm_eq
    exact hzero_all L hL fam h hB5 O Q_comp
  have hα : α = fullQuadRawAffineCoeff S2_raw := by
    dsimp only [α, Q_raw]
    rw [fullQuadRawAffineCoeff_add, hsubst0, zero_add]
  have hkin_neg1 : fullQuadRawAffineCoeff c_kin = -1 :=
    fullQuadRawAffineCoeff_kineticCompLimit_eq_neg_one hL6 fam (h + 1) c_kin hkin_lim
  have hnext0 : fullQuadRawAffineCoeff Q_next = 0 := by
    dsimp only [Q_next]
    rw [fullQuadRawAffineCoeff_add, fullQuadRawAffineCoeff_smul, hkin_neg1]
    dsimp only [α]
    ring
  exact ⟨hα, hnext0⟩

end PCMMassGap
