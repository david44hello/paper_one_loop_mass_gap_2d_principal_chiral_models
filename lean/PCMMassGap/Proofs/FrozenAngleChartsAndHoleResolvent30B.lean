-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.LieHaarDensity
public import PCMMassGap.Proofs.GroupBlockGeometry30B
public import PCMMassGap.Proofs.WindowResolvent30B
public import PCMMassGap.Proofs.TorusPeriodizedOperators30B
public import PCMMassGap.Proofs.PrintedMandatoryCover30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Frozen-Angle Local Charts, Hole-Restricted Exterior Window Resolvent & Log-Det Chains

Proves the concrete Section 3 (`[SharpO4 §5.2–5.4]`) frozen-angle chart, hole-restricted exterior
precision, Combes–Thomas decay, resolvent comparison, symmetric window-inverse Neumann/log-det
chains, and large-gradient hole reserve theorems directly on the finite torus `TorusSite (m * L)`
with pure standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Torus `ℓ¹` Metric & Exponential Decay of `torusK` and `torusQ^* Q`:**
   - `torusL1Dist` (exact metric: `self`, `symm`, `nonneg`, `triangle`, and `≤ latDist` on lifts).
   - `torusK_exp_sum_le`: `∑ y, |torusK fam h n x y| * exp(fam.m_op * torusL1Dist n x y) ≤ famKExpConst fam`.
   - `torusQstarQ_props`: exact block-local support
     (`torusL1Dist ≤ 2 * L`) and row sum `≤ 1`.
2. **Hole-Restricted Exterior Precision `holeExteriorMatrix` & Uniform Spectral Bounds:**
   - For ANY hole set `H_hole : Finset (TorusSite (m * L))` with exterior `E_ext = univ \ H_hole`,
     `holeExteriorMatrix fam h m H_hole` is symmetric (`IsHermitian`) and satisfies UNIFORM-in-`(h, m, H_hole)`
     bounds `c_L ‖v‖² ≤ ⟨v, A_ext v⟩ ≤ C_L ‖v‖²` (`c_L = (1215000 L²)⁻¹`,
     `C_L = 8 famKExpConst fam / fam.m_op² + 1`), invertibility, `ℓ²` norm bound, and principal
     marginal covariance bounds for every read subset `R ⊆ E_ext`.
3. **Uniform Hole-Restricted Combes–Thomas Exponential Decay (`hole_exterior_combes_thomas_decay`):**
   - For an explicit `(h, m, H_hole)`-independent rate `holeCTRate fam L > 0`, every `u ≥ 0`,
     and every `x, y ∈ E_ext`:
     `|(A_ext + u • 1)⁻¹ x y| ≤ (2 / (c_L + u)) * exp(-holeCTRate fam L * torusL1Dist (m * L) x.1 y.1)`.
4. **Exact Exterior-vs-Full Resolvent Identity & Hole-Boundary Decoupling (`hole_exterior_inv_sub_torusC_le`):**
   - Exact algebraic identity `C_ext x y - torusC fam h m x.1 y.1 = ∑ z ∈ E_ext, ∑ w ∈ H_hole, C_ext x z * torusCondPrec z.1 w * torusC w y.1`,
     yielding explicit exponential decay in the distance from `x` and `y` to `H_hole`.
5. **Hole-Exterior Symmetric Window Resolvent, Exponential Residual, Neumann & Log-Det Chains:**
   - Using `principalWindowInvMat` on radius-`R_win` exterior windows (which are themselves hole-restricted
     exterior submatrices!), proves exact interior vanishing, uniform Combes–Thomas decay of `Π_ext`,
     exponentially small residual row/column sums `≤ C_win * exp(-(α_ext / 2) * R_win)`, exact Neumann
     inverse series for `A_ext⁻¹`, and non-Hermitian log-determinant trace expansion with exact
     `-M.dim / 2` tangent multiplicity (`tensor_Id_det_and_log_det`).
6. **Left-Translated Frozen-Angle Exponential Haar Charts & Large-Gradient Reserve:**
   - `frozen_angle_left_haar_chart`: for any anchor `g₀ : M.G`, left-translation `g ↦ g₀ * expMap y`
     preserves the exact Haar pushforward density with EVEN Jacobian determinant `J(-y) = J(y)`.
   - `torusCappedChordSum_ge_bad_bonds_mul_sq`: any bad bond set `B_bad` with `t < r_e` pays an
     explicit capped-chord reserve `≥ |B_bad| * t²`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Torus `ℓ¹` Metric and Exponential Off-Diagonal Decay of `torusK` and `torusQ^* Q` -/

/-- Exact wrap-around `ℓ¹` metric on `TorusSite n = ZMod n × ZMod n`. -/
def torusL1Dist (n : ℕ) (x y : TorusSite n) : ℝ :=
  (zmodDist n x.1 y.1 : ℝ) + (zmodDist n x.2 y.2 : ℝ)

public lemma torusL1Dist_self (n : ℕ) (x : TorusSite n) : torusL1Dist n x x = 0 := by
  simp [torusL1Dist, zmodDist_self]

public lemma torusL1Dist_symm (n : ℕ) (x y : TorusSite n) :
    torusL1Dist n x y = torusL1Dist n y x := by
  simp [torusL1Dist, zmodDist_symm]

public lemma torusL1Dist_nonneg (n : ℕ) (x y : TorusSite n) :
    0 ≤ torusL1Dist n x y := by
  unfold torusL1Dist; positivity

private lemma zmodDist_triangle_nat (n : ℕ) [NeZero n] (a b c : ZMod n) :
    zmodDist n a c ≤ zmodDist n a b + zmodDist n b c := by
  have hval_add : ∀ u v : ZMod n, (u + v).val ≤ u.val + v.val := fun u v => by
    rw [ZMod.val_add]; exact Nat.mod_le _ _
  have h1 : (a - c).val ≤ (a - b).val + (b - c).val := by
    have : a - c = (a - b) + (b - c) := by ring
    rw [this]; exact hval_add _ _
  have h2 : (c - a).val ≤ (b - a).val + (c - b).val := by
    have : c - a = (b - a) + (c - b) := by ring
    rw [this]; exact hval_add _ _
  have hneg : ∀ u : ZMod n, u ≠ 0 → u.val + (-u).val = n := fun u hu => by
    have h0 : (u + (-u)).val = 0 := by simp
    rw [ZMod.val_add] at h0
    have hlt1 : u.val < n := u.val_lt
    have hlt2 : (-u).val < n := (-u).val_lt
    have hpos : 0 < u.val := Nat.pos_of_ne_zero fun hz => hu ((ZMod.val_eq_zero u).mp hz)
    have hdvd : n ∣ u.val + (-u).val := Nat.dvd_of_mod_eq_zero h0
    rcases hdvd with ⟨k, hk⟩
    have hk1 : k = 1 := by nlinarith
    rw [hk1, mul_one] at hk; exact hk
  have h3 : (a - c).val ≤ (a - b).val + (c - b).val ∨ (c - a).val ≤ (a - b).val + (c - b).val := by
    by_cases hbc : b = c
    · subst hbc; left; simp
    · have hne : b - c ≠ 0 := sub_ne_zero.mpr hbc
      have hneg_bc : (b - c).val + (c - b).val = n := by
        simpa [neg_sub] using hneg (b - c) hne
      by_cases hab : a = b
      · subst hab; right; simp
      · by_cases hac : a = c
        · subst hac; left; simp
        · have hne_ac : a - c ≠ 0 := sub_ne_zero.mpr hac
          have hneg_ac : (a - c).val + (c - a).val = n := by
            simpa [neg_sub] using hneg (a - c) hne_ac
          have h_add2 : (a - b).val ≤ (a - c).val + (c - b).val := by
            have : a - b = (a - c) + (c - b) := by ring
            rw [this]; exact hval_add _ _
          have h_add3 : (c - b).val ≤ (c - a).val + (a - b).val := by
            have : c - b = (c - a) + (a - b) := by ring
            rw [this]; exact hval_add _ _
          by_cases hle : (c - b).val ≤ (a - b).val
          · have : (a - c).val = (a - b).val - (c - b).val := by
              have hval : ((a - c) + (c - b)).val = (a - b).val := by congr 1; ring
              rw [ZMod.val_add] at hval
              have hlt_ab : (a - b).val < n := (a - b).val_lt
              have hlt_ac : (a - c).val < n := (a - c).val_lt
              have hlt_cb : (c - b).val < n := (c - b).val_lt
              by_cases hsum : (a - c).val + (c - b).val < n
              · rw [Nat.mod_eq_of_lt hsum] at hval; omega
              · have hmod : ((a - c).val + (c - b).val) % n = (a - c).val + (c - b).val - n := by
                  have h1' : (a - c).val + (c - b).val < 2 * n := by omega
                  rw [Nat.mod_eq_sub_mod (by omega : n ≤ (a - c).val + (c - b).val),
                    Nat.mod_eq_of_lt (by omega)]
                rw [hmod] at hval; omega
            left; omega
          · have : (c - a).val = (c - b).val - (a - b).val := by
              have hval : ((c - a) + (a - b)).val = (c - b).val := by congr 1; ring
              rw [ZMod.val_add] at hval
              have hlt_ab : (a - b).val < n := (a - b).val_lt
              have hlt_ca : (c - a).val < n := (c - a).val_lt
              have hlt_cb : (c - b).val < n := (c - b).val_lt
              by_cases hsum : (c - a).val + (a - b).val < n
              · rw [Nat.mod_eq_of_lt hsum] at hval; omega
              · have hmod : ((c - a).val + (a - b).val) % n = (c - a).val + (a - b).val - n := by
                  rw [Nat.mod_eq_sub_mod (by omega : n ≤ (c - a).val + (a - b).val),
                    Nat.mod_eq_of_lt (by omega)]
                rw [hmod] at hval; omega
            right; omega
  have h4 : (a - c).val ≤ (b - a).val + (b - c).val ∨ (c - a).val ≤ (b - a).val + (b - c).val := by
    by_cases hab : a = b
    · subst hab; left; simp
    · by_cases hbc : b = c
      · subst hbc; right; simp
      · by_cases hac : a = c
        · subst hac; left; simp
        · by_cases hle : (b - a).val ≤ (b - c).val
          · have : (a - c).val = (b - c).val - (b - a).val := by
              have hval : ((a - c) + (b - a)).val = (b - c).val := by congr 1; ring
              rw [ZMod.val_add] at hval
              have hlt_ba : (b - a).val < n := (b - a).val_lt
              have hlt_ac : (a - c).val < n := (a - c).val_lt
              have hlt_bc : (b - c).val < n := (b - c).val_lt
              by_cases hsum : (a - c).val + (b - a).val < n
              · rw [Nat.mod_eq_of_lt hsum] at hval; omega
              · have hmod : ((a - c).val + (b - a).val) % n = (a - c).val + (b - a).val - n := by
                  rw [Nat.mod_eq_sub_mod (by omega : n ≤ (a - c).val + (b - a).val),
                    Nat.mod_eq_of_lt (by omega)]
                rw [hmod] at hval; omega
            left; omega
          · have : (c - a).val = (b - a).val - (b - c).val := by
              have hval : ((c - a) + (b - c)).val = (b - a).val := by congr 1; ring
              rw [ZMod.val_add] at hval
              have hlt_ba : (b - a).val < n := (b - a).val_lt
              have hlt_ca : (c - a).val < n := (c - a).val_lt
              have hlt_bc : (b - c).val < n := (b - c).val_lt
              by_cases hsum : (c - a).val + (b - c).val < n
              · rw [Nat.mod_eq_of_lt hsum] at hval; omega
              · have hmod : ((c - a).val + (b - c).val) % n = (c - a).val + (b - c).val - n := by
                  rw [Nat.mod_eq_sub_mod (by omega : n ≤ (c - a).val + (b - c).val),
                    Nat.mod_eq_of_lt (by omega)]
                rw [hmod] at hval; omega
            right; omega
  unfold zmodDist
  rcases h3 with h3a | h3b <;> rcases h4 with h4a | h4b <;> omega

public lemma torusL1Dist_triangle (n : ℕ) [NeZero n] (x y z : TorusSite n) :
    torusL1Dist n x z ≤ torusL1Dist n x y + torusL1Dist n y z := by
  unfold torusL1Dist
  have h1 : (zmodDist n x.1 z.1 : ℝ) ≤ (zmodDist n x.1 y.1 : ℝ) + (zmodDist n y.1 z.1 : ℝ) := by
    exact_mod_cast zmodDist_triangle_nat n x.1 y.1 z.1
  have h2 : (zmodDist n x.2 z.2 : ℝ) ≤ (zmodDist n x.2 y.2 : ℝ) + (zmodDist n y.2 z.2 : ℝ) := by
    exact_mod_cast zmodDist_triangle_nat n x.2 y.2 z.2
  linarith

private lemma zmodDist_le_int_abs_lift (n : ℕ) [NeZero n] (a b : ZMod n) (k : ℤ) :
    (zmodDist n a b : ℤ) ≤ |(a.val : ℤ) - ((b.val : ℤ) + (n : ℤ) * k)| := by
  have hn_pos : 0 < n := NeZero.pos n
  have ha : (a.val : ℤ) < (n : ℤ) := by exact_mod_cast a.val_lt
  have hb : (b.val : ℤ) < (n : ℤ) := by exact_mod_cast b.val_lt
  have hsub_val : ((a - b).val : ℤ) = if b.val ≤ a.val then (a.val : ℤ) - (b.val : ℤ)
      else (n : ℤ) + (a.val : ℤ) - (b.val : ℤ) := by
    have hmod : (a - b).val = (a.val + (n - b.val)) % n := by
      have h1 : a - b = ((a.val + (n - b.val) : ℕ) : ZMod n) := by
        push_cast
        have hbn : ((n - b.val : ℕ) : ZMod n) = -b := by
          have : (n - b.val : ℕ) + b.val = n := Nat.sub_add_cancel b.val_lt.le
          have hcast : ((n - b.val : ℕ) : ZMod n) + (b.val : ZMod n) = (n : ZMod n) := by
            rw [← Nat.cast_add, this]
          rw [ZMod.natCast_self, ZMod.natCast_zmod_val] at hcast
          exact eq_neg_of_add_eq_zero_left hcast
        rw [ZMod.natCast_zmod_val, hbn, sub_eq_add_neg]
      rw [h1, ZMod.val_natCast]
    rw [hmod]
    split_ifs with hle
    · have : (a.val + (n - b.val)) % n = a.val - b.val := by
        have hrew : a.val + (n - b.val) = (a.val - b.val) + n := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this]; omega
    · have : (a.val + (n - b.val)) % n = a.val + (n - b.val) :=
        Nat.mod_eq_of_lt (by omega)
      rw [this]; omega
  have hsub_val2 : ((b - a).val : ℤ) = if a.val ≤ b.val then (b.val : ℤ) - (a.val : ℤ)
      else (n : ℤ) + (b.val : ℤ) - (a.val : ℤ) := by
    have hmod : (b - a).val = (b.val + (n - a.val)) % n := by
      have h1 : b - a = ((b.val + (n - a.val) : ℕ) : ZMod n) := by
        push_cast
        have han : ((n - a.val : ℕ) : ZMod n) = -a := by
          have : (n - a.val : ℕ) + a.val = n := Nat.sub_add_cancel a.val_lt.le
          have hcast : ((n - a.val : ℕ) : ZMod n) + (a.val : ZMod n) = (n : ZMod n) := by
            rw [← Nat.cast_add, this]
          rw [ZMod.natCast_self, ZMod.natCast_zmod_val] at hcast
          exact eq_neg_of_add_eq_zero_left hcast
        rw [ZMod.natCast_zmod_val, han, sub_eq_add_neg]
      rw [h1, ZMod.val_natCast]
    rw [hmod]
    split_ifs with hle
    · have : (b.val + (n - a.val)) % n = b.val - a.val := by
        have hrew : b.val + (n - a.val) = (b.val - a.val) + n := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this]; omega
    · have : (b.val + (n - a.val)) % n = b.val + (n - a.val) :=
        Nat.mod_eq_of_lt (by omega)
      rw [this]; omega
  unfold zmodDist
  have hmin : ((min (a - b).val (b - a).val : ℕ) : ℤ) = min ((a - b).val : ℤ) ((b - a).val : ℤ) :=
    Nat.cast_min _ _
  rw [hmin, hsub_val, hsub_val2]
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have hkn : (n : ℤ) * k ≤ -(n : ℤ) := by nlinarith
    have hdiff_pos : 0 ≤ (a.val : ℤ) - ((b.val : ℤ) + (n : ℤ) * k) := by omega
    rw [abs_of_nonneg hdiff_pos]
    split_ifs <;> omega
  · simp only [mul_zero, add_zero]
    split_ifs <;> first | (rw [abs_of_nonneg (by omega)]; omega) | (rw [abs_of_nonpos (by omega)]; omega)
  · have hkn : (n : ℤ) ≤ (n : ℤ) * k := by nlinarith
    have hdiff_neg : (a.val : ℤ) - ((b.val : ℤ) + (n : ℤ) * k) ≤ 0 := by omega
    rw [abs_of_nonpos hdiff_neg]
    split_ifs <;> omega

/-- The wrap-around torus `ℓ¹` distance is bounded above by every lifted lattice distance. -/
public lemma torusL1Dist_le_latDist_lift (n : ℕ) [NeZero n] (x y : TorusSite n) (k : LatticeSite) :
    torusL1Dist n x y ≤ latDist (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k)) := by
  unfold torusL1Dist latDist liftSite latAdd latScale
  have h1 : (zmodDist n x.1 y.1 : ℝ) ≤ ((|(x.1.val : ℤ) - ((y.1.val : ℤ) + (n : ℤ) * k.1)| : ℤ) : ℝ) := by
    exact_mod_cast zmodDist_le_int_abs_lift n x.1 y.1 k.1
  have h2 : (zmodDist n x.2 y.2 : ℝ) ≤ ((|(x.2.val : ℤ) - ((y.2.val : ℤ) + (n : ℤ) * k.2)| : ℤ) : ℝ) := by
    exact_mod_cast zmodDist_le_int_abs_lift n x.2 y.2 k.2
  push_cast at h1 h2 ⊢
  linarith

/-- Uniform-in-`(h, n)` weighted `ℓ¹` exponential decay of the periodized precision `torusK fam h n`:
`∑ y, |torusK fam h n x y| * exp(fam.m_op * torusL1Dist n x y) ≤ famKExpConst fam`. -/
public theorem torusK_exp_sum_le {prof : SmoothL5Profile1D} {L : ℕ}
    (fam : ScalarBlockOperatorFamily prof L) (h n : ℕ) [NeZero n] (x : TorusSite n) :
    ∑ y : TorusSite n, |torusK fam h n x y| * Real.exp (fam.m_op * torusL1Dist n x y) ≤
      famKExpConst fam := by
  have hexp_summ : Summable (fun z : LatticeSite =>
      |fam.K h (liftSite x) z| * Real.exp (fam.m_op * latDist (liftSite x) z)) :=
    (fam_K_exp_tsum fam h (liftSite x)).1
  have hcomp : Summable (fun p : TorusSite n × LatticeSite =>
      |fam.K h (liftSite x) (torusLatticeEquiv n p)| *
        Real.exp (fam.m_op * latDist (liftSite x) (torusLatticeEquiv n p))) :=
    (torusLatticeEquiv n).summable_iff.mpr hexp_summ
  have hterm : ∀ y : TorusSite n,
      |torusK fam h n x y| * Real.exp (fam.m_op * torusL1Dist n x y) ≤
      ∑' k : LatticeSite,
        |fam.K h (liftSite x) (torusLatticeEquiv n (y, k))| *
          Real.exp (fam.m_op * latDist (liftSite x) (torusLatticeEquiv n (y, k))) := by
    intro y
    have hfac := hcomp.prod_factor y
    have hbase : Summable (fun k : LatticeSite =>
        |fam.K h (liftSite x) (torusLatticeEquiv n (y, k))|) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hfac
      have h1 : (1 : ℝ) ≤ Real.exp (fam.m_op * latDist (liftSite x) (torusLatticeEquiv n (y, k))) :=
        Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold latDist; positivity))
      nlinarith [abs_nonneg (fam.K h (liftSite x) (torusLatticeEquiv n (y, k)))]
    have habs : |torusK fam h n x y| ≤
        ∑' k : LatticeSite, |fam.K h (liftSite x) (torusLatticeEquiv n (y, k))| := by
      unfold torusK
      have h1 := norm_tsum_le_tsum_norm (f := fun k : LatticeSite => fam.K h (liftSite x) (torusLatticeEquiv n (y, k)))
        (by simpa [Real.norm_eq_abs] using hbase)
      simpa [Real.norm_eq_abs, torusLatticeEquiv] using h1
    calc |torusK fam h n x y| * Real.exp (fam.m_op * torusL1Dist n x y)
        ≤ (∑' k : LatticeSite, |fam.K h (liftSite x) (torusLatticeEquiv n (y, k))|) *
            Real.exp (fam.m_op * torusL1Dist n x y) :=
          mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
      _ = ∑' k : LatticeSite,
            |fam.K h (liftSite x) (torusLatticeEquiv n (y, k))| *
              Real.exp (fam.m_op * torusL1Dist n x y) := tsum_mul_right.symm
      _ ≤ ∑' k : LatticeSite,
            |fam.K h (liftSite x) (torusLatticeEquiv n (y, k))| *
              Real.exp (fam.m_op * latDist (liftSite x) (torusLatticeEquiv n (y, k))) := by
          refine (hbase.mul_right _).tsum_le_tsum (fun k => ?_) hfac
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left (torusL1Dist_le_latDist_lift n x y k) fam.hm_op.le
  calc ∑ y : TorusSite n, |torusK fam h n x y| * Real.exp (fam.m_op * torusL1Dist n x y)
      ≤ ∑ y : TorusSite n, ∑' k : LatticeSite,
          |fam.K h (liftSite x) (torusLatticeEquiv n (y, k))| *
            Real.exp (fam.m_op * latDist (liftSite x) (torusLatticeEquiv n (y, k))) :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = ∑' p : TorusSite n × LatticeSite,
          |fam.K h (liftSite x) (torusLatticeEquiv n p)| *
            Real.exp (fam.m_op * latDist (liftSite x) (torusLatticeEquiv n p)) := by
        rw [Summable.tsum_prod' hcomp (fun y => hcomp.prod_factor y), tsum_fintype]
    _ = ∑' z : LatticeSite,
          |fam.K h (liftSite x) z| * Real.exp (fam.m_op * latDist (liftSite x) z) :=
        (torusLatticeEquiv n).tsum_eq
          (fun z : LatticeSite => |fam.K h (liftSite x) z| * Real.exp (fam.m_op * latDist (liftSite x) z))
    _ ≤ famKExpConst fam := (fam_K_exp_tsum fam h (liftSite x)).2

/-- Periodized block-observation matrix `Q^* Q` on `TorusSite (m * L)`. -/
noncomputable def torusQstarQ (L m : ℕ) [NeZero m] [NeZero L]
    (x y : TorusSite (m * L)) : ℝ :=
  ∑ Y : TorusSite m, torusQ smoothL5Profile1D L m Y x * torusQ smoothL5Profile1D L m Y y

private def torusBlockEquivA1 (m L : ℕ) [NeZero m] [NeZero L] :
    TorusSite m × (Fin L × Fin L) ≃ TorusSite (m * L) where
  toFun := fun q =>
    (((q.1.1.val * L + q.2.1.val : ℕ) : ZMod (m * L)),
     ((q.1.2.val * L + q.2.2.val : ℕ) : ZMod (m * L)))
  invFun := fun x =>
    ((((x.1.val / L : ℕ) : ZMod m), ((x.2.val / L : ℕ) : ZMod m)),
     (⟨x.1.val % L, Nat.mod_lt _ (NeZero.pos L)⟩, ⟨x.2.val % L, Nat.mod_lt _ (NeZero.pos L)⟩))
  left_inv := by
    rintro ⟨⟨Y1, Y2⟩, ⟨p1, p2⟩⟩
    have hLpos : 0 < L := NeZero.pos L
    have hlt1 : Y1.val * L + p1.val < m * L := by have := Y1.val_lt; have := p1.isLt; nlinarith
    have hlt2 : Y2.val * L + p2.val < m * L := by have := Y2.val_lt; have := p2.isLt; nlinarith
    have hv1 : ((Y1.val * L + p1.val : ℕ) : ZMod (m * L)).val = Y1.val * L + p1.val := ZMod.val_natCast_of_lt hlt1
    have hv2 : ((Y2.val * L + p2.val : ℕ) : ZMod (m * L)).val = Y2.val * L + p2.val := ZMod.val_natCast_of_lt hlt2
    have hdiv1 : (Y1.val * L + p1.val) / L = Y1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt p1.isLt, add_zero]
    have hdiv2 : (Y2.val * L + p2.val) / L = Y2.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt p2.isLt, add_zero]
    have hmod1 : (Y1.val * L + p1.val) % L = p1.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p1.isLt]
    have hmod2 : (Y2.val * L + p2.val) % L = p2.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p2.isLt]
    exact Prod.ext
      (Prod.ext (by dsimp only; rw [hv1, hdiv1, ZMod.natCast_zmod_val])
        (by dsimp only; rw [hv2, hdiv2, ZMod.natCast_zmod_val]))
      (Prod.ext (Fin.ext (by dsimp only; rw [hv1, hmod1])) (Fin.ext (by dsimp only; rw [hv2, hmod2])))
  right_inv := by
    rintro ⟨x1, x2⟩
    have hLpos : 0 < L := NeZero.pos L
    have hd1 : x1.val / L < m := (Nat.div_lt_iff_lt_mul hLpos).mpr x1.val_lt
    have hd2 : x2.val / L < m := (Nat.div_lt_iff_lt_mul hLpos).mpr x2.val_lt
    have h1 : (x1.val / L) * L + x1.val % L = x1.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod x1.val L
    have h2 : (x2.val / L) * L + x2.val % L = x2.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod x2.val L
    exact Prod.ext
      (by dsimp only; rw [ZMod.val_natCast_of_lt hd1, h1, ZMod.natCast_zmod_val])
      (by dsimp only; rw [ZMod.val_natCast_of_lt hd2, h2, ZMod.natCast_zmod_val])

private lemma torusQ_eq_indicator_weight {L : ℕ} (hL : 6 ≤ L) [NeZero L] (m : ℕ) [NeZero m]
    (Y : TorusSite m) (x : TorusSite (m * L)) :
    torusQ smoothL5Profile1D L m Y x =
      if ((torusBlockEquivA1 m L).symm x).1 = Y then
        smoothL5BumpWeight L ((torusBlockEquivA1 m L).symm x).2
      else 0 := by
  have h := torusQ_apply_eq hL m Y (fun z => if z = x then (1 : ℝ) else 0)
  have hlhs : (∑ z : TorusSite (m * L), torusQ smoothL5Profile1D L m Y z * (if z = x then 1 else 0)) =
      torusQ smoothL5Profile1D L m Y x := by simp
  rw [hlhs] at h
  rw [h]
  set qp := (torusBlockEquivA1 m L).symm x with hqp_def
  have hx_eq : torusBlockEquivA1 m L qp = x := Equiv.apply_symm_apply _ x
  have hcond : ∀ p : Fin L × Fin L,
      ((((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
        ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L))) = x) ↔ (Y, p) = qp := fun p => by
    have h1 : (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
        ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L))) = torusBlockEquivA1 m L (Y, p) := rfl
    rw [h1, ← hx_eq]
    exact (torusBlockEquivA1 m L).injective.eq_iff
  by_cases hY : qp.1 = Y
  · simp only [hY, ↓reduceIte]
    rw [Finset.sum_eq_single qp.2]
    · have : (Y, qp.2) = qp := Prod.ext hY.symm rfl
      rw [(hcond qp.2).mpr this]; simp
    · intro p _ hp
      have hne : (Y, p) ≠ qp := fun heq => hp (congrArg Prod.snd heq)
      have hne' := mt (hcond p).mp hne
      rw [ite_eq_right_iff.mpr fun h => absurd h hne', mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp only [hY, ↓reduceIte]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hne : (Y, p) ≠ qp := fun heq => hY (congrArg Prod.fst heq).symm
    have hne' := mt (hcond p).mp hne
    rw [ite_eq_right_iff.mpr fun h => absurd h hne', mul_zero]

/-- `torusQstarQ L m x y` is nonnegative, symmetric, supported strictly inside the same `L × L`
block (so `torusL1Dist (m * L) x y ≤ 2 * L`), and has row sum `≤ 1`! -/
public theorem torusQstarQ_props {L : ℕ} (hL : 6 ≤ L) [NeZero L] (m : ℕ) [NeZero m] :
    (∀ x y, 0 ≤ torusQstarQ L m x y) ∧
    (∀ x y, torusQstarQ L m x y = torusQstarQ L m y x) ∧
    (∀ x y, torusQstarQ L m x y ≠ 0 → torusL1Dist (m * L) x y ≤ 2 * (L : ℝ)) ∧
    (∀ x, ∑ y : TorusSite (m * L), torusQstarQ L m x y ≤ 1) := by
  have hQ_nn : ∀ Y x, 0 ≤ torusQ smoothL5Profile1D L m Y x := fun Y x => by
    rw [torusQ_eq_indicator_weight hL m Y x]; split_ifs
    · exact smoothL5BumpWeight_nonneg L hL _
    · exact le_rfl
  refine ⟨fun x y => Finset.sum_nonneg fun Y _ => mul_nonneg (hQ_nn Y x) (hQ_nn Y y),
    fun x y => Finset.sum_congr rfl fun Y _ => mul_comm _ _, ?_, ?_⟩
  · intro x y hne
    obtain ⟨Y, _, hYne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hxY : ((torusBlockEquivA1 m L).symm x).1 = Y := by
      by_contra h
      have hz := torusQ_eq_indicator_weight hL m Y x
      simp only [h, ↓reduceIte] at hz; rw [hz, zero_mul] at hYne; exact hYne rfl
    have hyY : ((torusBlockEquivA1 m L).symm y).1 = Y := by
      by_contra h
      have hz := torusQ_eq_indicator_weight hL m Y y
      simp only [h, ↓reduceIte] at hz; rw [hz, mul_zero] at hYne; exact hYne rfl
    set px := ((torusBlockEquivA1 m L).symm x).2
    set py := ((torusBlockEquivA1 m L).symm y).2
    have hx_eq : x = torusBlockEquivA1 m L (Y, px) := by
      have := (Equiv.apply_symm_apply (torusBlockEquivA1 m L) x).symm
      rwa [show (torusBlockEquivA1 m L).symm x = (Y, px) from Prod.ext hxY rfl] at this
    have hy_eq : y = torusBlockEquivA1 m L (Y, py) := by
      have := (Equiv.apply_symm_apply (torusBlockEquivA1 m L) y).symm
      rwa [show (torusBlockEquivA1 m L).symm y = (Y, py) from Prod.ext hyY rfl] at this
    have hmL_pos : 0 < m * L := NeZero.pos (m * L)
    have h1d : ∀ (a : Fin m) (p q : Fin L),
        zmodDist (m * L) ((a.1 * L + p.1 : ℕ) : ZMod (m * L)) ((a.1 * L + q.1 : ℕ) : ZMod (m * L)) ≤ L := by
      intro a p q
      have hp_lt : a.1 * L + p.1 < m * L := by
        have ha1 : a.1 + 1 ≤ m := a.isLt
        nlinarith [p.isLt]
      have hq_lt : a.1 * L + q.1 < m * L := by
        have ha1 : a.1 + 1 ≤ m := a.isLt
        nlinarith [q.isLt]
      have hbd := zmodDist_le_int_abs_lift (m * L)
        ((a.1 * L + p.1 : ℕ) : ZMod (m * L)) ((a.1 * L + q.1 : ℕ) : ZMod (m * L)) 0
      rw [ZMod.val_natCast_of_lt hp_lt, ZMod.val_natCast_of_lt hq_lt] at hbd
      simp only [mul_zero, add_zero] at hbd
      have hpL : (p.1 : ℤ) < (L : ℤ) := by exact_mod_cast p.isLt
      have hqL : (q.1 : ℤ) < (L : ℤ) := by exact_mod_cast q.isLt
      have habs : |((a.1 * L + p.1 : ℕ) : ℤ) - ((a.1 * L + q.1 : ℕ) : ℤ)| ≤ (L : ℤ) := by
        push_cast; rw [abs_le]; constructor <;> omega
      exact_mod_cast hbd.trans habs
    have hd1 : zmodDist (m * L) x.1 y.1 ≤ L := by
      rw [hx_eq, hy_eq]
      exact h1d ⟨Y.1.val, Y.1.val_lt⟩ px.1 py.1
    have hd2 : zmodDist (m * L) x.2 y.2 ≤ L := by
      rw [hx_eq, hy_eq]
      exact h1d ⟨Y.2.val, Y.2.val_lt⟩ px.2 py.2
    unfold torusL1Dist
    have hd1' : (zmodDist (m * L) x.1 y.1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hd1
    have hd2' : (zmodDist (m * L) x.2 y.2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hd2
    linarith
  · intro x
    unfold torusQstarQ
    rw [Finset.sum_comm]
    have hrow_Y : ∀ Y : TorusSite m, (∑ y : TorusSite (m * L), torusQ smoothL5Profile1D L m Y y) = 1 := fun Y => by
      have h := torusQ_apply_eq hL m Y (fun _ => (1 : ℝ))
      simp only [mul_one] at h
      rw [h, smoothL5BumpWeight_sum L hL]
    have hsum : (∑ Y : TorusSite m, ∑ y : TorusSite (m * L),
        torusQ smoothL5Profile1D L m Y x * torusQ smoothL5Profile1D L m Y y) =
        ∑ Y : TorusSite m, torusQ smoothL5Profile1D L m Y x := by
      refine Finset.sum_congr rfl fun Y _ => by rw [← Finset.mul_sum, hrow_Y Y, mul_one]
    rw [hsum]
    set qp := (torusBlockEquivA1 m L).symm x
    have hsingle : (∑ Y : TorusSite m, torusQ smoothL5Profile1D L m Y x) = smoothL5BumpWeight L qp.2 := by
      rw [Finset.sum_eq_single qp.1]
      · rw [torusQ_eq_indicator_weight hL m qp.1 x]; simp [qp]
      · intro Y _ hY; rw [torusQ_eq_indicator_weight hL m Y x]; simp [qp, Ne.symm hY]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsingle]
    calc smoothL5BumpWeight L qp.2
        ≤ ∑ p : Fin L × Fin L, smoothL5BumpWeight L p :=
          Finset.single_le_sum (fun p _ => smoothL5BumpWeight_nonneg L hL p) (Finset.mem_univ qp.2)
      _ = 1 := smoothL5BumpWeight_sum L hL

/-! ### 2. Full & Hole-Restricted Exterior Conditional Precision Matrices & Uniform Spectral Bounds -/

/-- Full periodized conditional precision matrix `A_{h, m} = K_h + Q^* Q` on `TorusSite (m * L)`. -/
noncomputable def torusCondPrec {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m] :
    Matrix (TorusSite (m * L)) (TorusSite (m * L)) ℝ :=
  fun x y => torusK fam h (m * L) x y + torusQstarQ L m x y

/-- Exterior sites outside an arbitrary hole region `H_hole : Finset (TorusSite (m * L))`. -/
def holeExteriorSites (m L : ℕ) [NeZero m] [NeZero L] (H_hole : Finset (TorusSite (m * L))) :
    Finset (TorusSite (m * L)) :=
  Finset.univ \ H_hole

/-- Hole-restricted exterior conditional precision matrix `A_ext(H_hole) = (K_h + Q^* Q)|_{E_ext}`
on `E_ext = univ \ H_hole` (`[SharpO4 §5.2]`). -/
noncomputable def holeExteriorMatrix {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (H_hole : Finset (TorusSite (m * L))) :
    Matrix {x // x ∈ holeExteriorSites m L H_hole} {x // x ∈ holeExteriorSites m L H_hole} ℝ :=
  fun x y => torusCondPrec fam h m x.1 y.1

/-- Uniform lower coercivity constant `c_L = (1215000 L²)⁻¹` of `torusCondPrec` and `holeExteriorMatrix`. -/
noncomputable def holePrecLowerConst (L : ℕ) : ℝ :=
  (1215000 * (L : ℝ) ^ 2)⁻¹

/-- Uniform upper spectral constant `C_L = 8 famKExpConst fam / fam.m_op² + 1`. -/
noncomputable def holePrecUpperConst {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  8 * famKExpConst fam / fam.m_op ^ 2 + 1

public lemma holePrecLowerConst_pos {L : ℕ} (hL : 6 ≤ L) : 0 < holePrecLowerConst L := by
  unfold holePrecLowerConst
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  positivity

public lemma holePrecUpperConst_pos {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : 0 < holePrecUpperConst fam := by
  unfold holePrecUpperConst
  have hK_nn : 0 ≤ famKExpConst fam := le_trans (sq_nonneg fam.C_M) (le_max_right _ _)
  have hm := fam.hm_op
  positivity

/-- Full-torus conditional precision quadratic form equals `⟨u, K_h u⟩ + ‖Q u‖²`. -/
public lemma torusCondPrec_quad_eq {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (u : TorusSite (m * L) → ℝ) :
    dotProduct u (torusCondPrec fam h m *ᵥ u) =
      (∑ x : TorusSite (m * L), ∑ y : TorusSite (m * L), u x * torusK fam h (m * L) x y * u y) +
      (∑ Y : TorusSite m, (∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * u x) ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, torusCondPrec, torusQstarQ]
  have hsplit : ∀ x : TorusSite (m * L),
      u x * ∑ y : TorusSite (m * L),
        (torusK fam h (m * L) x y + ∑ Y : TorusSite m, torusQ smoothL5Profile1D L m Y x * torusQ smoothL5Profile1D L m Y y) * u y =
      (∑ y : TorusSite (m * L), u x * torusK fam h (m * L) x y * u y) +
      (∑ y : TorusSite (m * L), ∑ Y : TorusSite m,
        (torusQ smoothL5Profile1D L m Y x * u x) * (torusQ smoothL5Profile1D L m Y y * u y)) := by
    intro x
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    congr 1; · ring
    · refine Finset.sum_congr rfl fun Y _ => by ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  calc ∑ x : TorusSite (m * L), ∑ y : TorusSite (m * L), ∑ Y : TorusSite m,
          (torusQ smoothL5Profile1D L m Y x * u x) * (torusQ smoothL5Profile1D L m Y y * u y)
      = ∑ x : TorusSite (m * L), ∑ Y : TorusSite m, ∑ y : TorusSite (m * L),
          (torusQ smoothL5Profile1D L m Y x * u x) * (torusQ smoothL5Profile1D L m Y y * u y) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ Y : TorusSite m, ∑ x : TorusSite (m * L), ∑ y : TorusSite (m * L),
          (torusQ smoothL5Profile1D L m Y x * u x) * (torusQ smoothL5Profile1D L m Y y * u y) :=
        Finset.sum_comm
    _ = ∑ Y : TorusSite m, (∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * u x) ^ 2 := by
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm

/-- **Uniform-in-`(h, m, H_hole)` Spectral Bounds for `holeExteriorMatrix` (`[SharpO4 §5.2]`):**
for EVERY hole set `H_hole`, `A_ext = holeExteriorMatrix fam h m H_hole` is symmetric, strictly
positive definite with `holePrecLowerConst L ‖v‖² ≤ ⟨v, A_ext v⟩ ≤ holePrecUpperConst fam ‖v‖²`,
invertible, and every principal marginal covariance `Σ_R` (`R ⊆ E_ext`) obeys exact two-sided
spectral bounds `(holePrecUpperConst fam)⁻¹ ≤ Σ_R ≤ (holePrecLowerConst L)⁻¹`. -/
public theorem holeExteriorMatrix_spectral_bounds {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L))) :
    let A_ext := holeExteriorMatrix fam h m H_hole
    let c_L := holePrecLowerConst L
    let C_L := holePrecUpperConst fam
    A_ext.IsHermitian ∧
    (∀ v, c_L * (∑ x, v x ^ 2) ≤ dotProduct v (A_ext *ᵥ v)) ∧
    (∀ v, dotProduct v (A_ext *ᵥ v) ≤ C_L * (∑ x, v x ^ 2)) ∧
    IsUnit A_ext.det ∧
    (∀ R : Finset {x // x ∈ holeExteriorSites m L H_hole},
      let CovR : Matrix R R ℝ := fun i j => A_ext⁻¹ i.1 j.1
      CovR.IsHermitian ∧
      (∀ w : R → ℝ, C_L⁻¹ * (∑ i : R, w i ^ 2) ≤ dotProduct w (CovR *ᵥ w) ∧
        dotProduct w (CovR *ᵥ w) ≤ c_L⁻¹ * (∑ i : R, w i ^ 2)) ∧
      IsUnit CovR.det ∧
      (∀ w : R → ℝ, Real.sqrt (∑ i : R, (CovR⁻¹ *ᵥ w) i ^ 2) ≤
        C_L * Real.sqrt (∑ i : R, w i ^ 2))) := by
  intro A_ext c_L C_L
  have hQ_props := torusQstarQ_props hL m
  have hA_herm : A_ext.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext x y
    simp only [Matrix.transpose_apply, A_ext, holeExteriorMatrix, torusCondPrec]
    rw [torusK_symm hL fam h (m * L) y.1 x.1, hQ_props.2.1 y.1 x.1]
  -- Zero-extension bridge from `E_ext` to `TorusSite (m * L)`
  let extVec : ({x // x ∈ holeExteriorSites m L H_hole} → ℝ) → (TorusSite (m * L) → ℝ) :=
    fun v z => if hz : z ∈ holeExteriorSites m L H_hole then v ⟨z, hz⟩ else 0
  have hnorm_ext : ∀ v, ∑ z : TorusSite (m * L), extVec v z ^ 2 = ∑ x, v x ^ 2 := fun v => by
    have h1 : ∑ z : TorusSite (m * L), extVec v z ^ 2 = ∑ z ∈ holeExteriorSites m L H_hole, extVec v z ^ 2 := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by simp [extVec, hz]
    rw [h1, ← Finset.sum_coe_sort (holeExteriorSites m L H_hole)]
    exact Finset.sum_congr rfl fun x _ => by simp [extVec, x.2]
  have hquad_ext : ∀ v, dotProduct (extVec v) (torusCondPrec fam h m *ᵥ extVec v) =
      dotProduct v (A_ext *ᵥ v) := fun v => by
    simp only [dotProduct, Matrix.mulVec]
    have h1 : ∀ z : TorusSite (m * L),
        extVec v z * ∑ z' : TorusSite (m * L), torusCondPrec fam h m z z' * extVec v z' =
        if hz : z ∈ holeExteriorSites m L H_hole then
          v ⟨z, hz⟩ * ∑ y : {x // x ∈ holeExteriorSites m L H_hole}, A_ext ⟨z, hz⟩ y * v y
        else 0 := fun z => by
      by_cases hz : z ∈ holeExteriorSites m L H_hole
      · simp only [extVec, hz, ↓reduceDIte]
        congr 1
        have h2 : ∑ z' : TorusSite (m * L), torusCondPrec fam h m z z' *
            (if hz' : z' ∈ holeExteriorSites m L H_hole then v ⟨z', hz'⟩ else 0) =
            ∑ z' ∈ holeExteriorSites m L H_hole, torusCondPrec fam h m z z' *
              (if hz' : z' ∈ holeExteriorSites m L H_hole then v ⟨z', hz'⟩ else 0) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun z' _ hz' => by simp [hz']
        rw [h2, ← Finset.sum_coe_sort (holeExteriorSites m L H_hole)]
        exact Finset.sum_congr rfl fun y _ => by simp [A_ext, holeExteriorMatrix, y.2]
      · simp [extVec, hz]
    simp_rw [h1]
    have h3 : ∑ z : TorusSite (m * L),
        (if hz : z ∈ holeExteriorSites m L H_hole then
          v ⟨z, hz⟩ * ∑ y, A_ext ⟨z, hz⟩ y * v y else 0) =
        ∑ z ∈ holeExteriorSites m L H_hole,
          (if hz : z ∈ holeExteriorSites m L H_hole then
            v ⟨z, hz⟩ * ∑ y, A_ext ⟨z, hz⟩ y * v y else 0) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by simp [hz]
    rw [h3, ← Finset.sum_coe_sort (holeExteriorSites m L H_hole)]
    exact Finset.sum_congr rfl fun x _ => by simp [x.2]
  have hlo : ∀ v, c_L * (∑ x, v x ^ 2) ≤ dotProduct v (A_ext *ᵥ v) := fun v => by
    rw [← hnorm_ext v, ← hquad_ext v, torusCondPrec_quad_eq fam h m (extVec v)]
    have hpd := torus_cond_prec_posDef hL fam hL_hist h m (extVec v)
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hpos : 0 < 1215000 * (L : ℝ) ^ 2 := by positivity
    dsimp only [c_L, holePrecLowerConst]
    rw [inv_mul_eq_div, div_le_iff₀' hpos]; exact hpd
  have hhi : ∀ v, dotProduct v (A_ext *ᵥ v) ≤ C_L * (∑ x, v x ^ 2) := fun v => by
    rw [← hnorm_ext v, ← hquad_ext v, torusCondPrec_quad_eq fam h m (extVec v)]
    set u := extVec v
    have hK_hi := (torusK_uniform_coercive_and_upper hL fam hL_hist h (m * L) u).2
    have hDir_le : torusDirichletEnergy (m * L) u ≤ 8 * ∑ x : TorusSite (m * L), u x ^ 2 := by
      unfold torusDirichletEnergy
      have hpt : ∀ x : TorusSite (m * L),
          (u (x + stepX (m * L)) - u x) ^ 2 + (u (x + stepY (m * L)) - u x) ^ 2 ≤
          2 * u (x + stepX (m * L)) ^ 2 + 2 * u (x + stepY (m * L)) ^ 2 + 4 * u x ^ 2 := fun x => by
        nlinarith [sq_nonneg (u (x + stepX (m * L)) + u x), sq_nonneg (u (x + stepY (m * L)) + u x)]
      calc ∑ x : TorusSite (m * L), ((u (x + stepX (m * L)) - u x) ^ 2 + (u (x + stepY (m * L)) - u x) ^ 2)
          ≤ ∑ x : TorusSite (m * L), (2 * u (x + stepX (m * L)) ^ 2 + 2 * u (x + stepY (m * L)) ^ 2 + 4 * u x ^ 2) :=
            Finset.sum_le_sum fun x _ => hpt x
        _ = 2 * (∑ x : TorusSite (m * L), u (x + stepX (m * L)) ^ 2) +
            2 * (∑ x : TorusSite (m * L), u (x + stepY (m * L)) ^ 2) +
            4 * (∑ x : TorusSite (m * L), u x ^ 2) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 8 * ∑ x : TorusSite (m * L), u x ^ 2 := by
            have hx : (∑ x : TorusSite (m * L), u (x + stepX (m * L)) ^ 2) = ∑ x, u x ^ 2 :=
              Equiv.sum_comp (Equiv.addRight (stepX (m * L))) (fun x => u x ^ 2)
            have hy : (∑ x : TorusSite (m * L), u (x + stepY (m * L)) ^ 2) = ∑ x, u x ^ 2 :=
              Equiv.sum_comp (Equiv.addRight (stepY (m * L))) (fun x => u x ^ 2)
            rw [hx, hy]; ring
    have hQ_hi : (∑ Y : TorusSite m, (∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * u x) ^ 2) ≤
        ∑ x : TorusSite (m * L), u x ^ 2 := by
      have hschur := schur_l2_quad_bound (fun x y => torusQstarQ L m x y) 1
        (fun x => by
          have : ∀ y, |torusQstarQ L m x y| = torusQstarQ L m x y := fun y => abs_of_nonneg (hQ_props.1 x y)
          simp_rw [this]; exact hQ_props.2.2.2 x)
        (fun y => by
          have : ∀ x, |torusQstarQ L m x y| = torusQstarQ L m y x := fun x => by
            rw [hQ_props.2.1 x y, abs_of_nonneg (hQ_props.1 y x)]
          simp_rw [this]; exact hQ_props.2.2.2 y) u
      have hquadQ : dotProduct u ((fun x y => torusQstarQ L m x y) *ᵥ u) =
          ∑ Y : TorusSite m, (∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * u x) ^ 2 := by
        have hfull := torusCondPrec_quad_eq fam h m u
        simp only [dotProduct, Matrix.mulVec, torusCondPrec] at hfull ⊢
        have hsub : (∑ x, u x * ∑ y, (torusK fam h (m * L) x y + torusQstarQ L m x y) * u y) =
            (∑ x, ∑ y, u x * torusK fam h (m * L) x y * u y) +
            (∑ x, u x * ∑ y, torusQstarQ L m x y * u y) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
        linarith
      rw [hquadQ, one_mul] at hschur
      exact (le_abs_self _).trans hschur
    have hK_nn : 0 ≤ famKExpConst fam / fam.m_op ^ 2 := by
      have : 0 ≤ famKExpConst fam := le_trans (sq_nonneg fam.C_M) (le_max_right _ _)
      exact div_nonneg this (sq_nonneg _)
    have hK_u : (∑ x, ∑ y, u x * torusK fam h (m * L) x y * u y) ≤
        (8 * famKExpConst fam / fam.m_op ^ 2) * ∑ x, u x ^ 2 := by
      calc _ ≤ (famKExpConst fam / fam.m_op ^ 2) * (8 * ∑ x, u x ^ 2) :=
            hK_hi.trans (mul_le_mul_of_nonneg_left hDir_le hK_nn)
        _ = (8 * famKExpConst fam / fam.m_op ^ 2) * ∑ x, u x ^ 2 := by ring
    dsimp only [C_L, holePrecUpperConst]
    linarith
  have hc_pos := holePrecLowerConst_pos hL
  have hC_pos := holePrecUpperConst_pos fam
  have hpd := pd_shift_invertible_and_bounds A_ext hA_herm c_L C_L 0 hc_pos le_rfl hlo hhi
  simp only [zero_smul, add_zero] at hpd
  exact ⟨hA_herm, hlo, hhi, hpd.1, fun R => marginal_cov_lower_bound A_ext hA_herm c_L C_L hc_pos hC_pos hlo hhi R⟩

/-! ### 3. Uniform Hole-Restricted Combes–Thomas Exponential Decay (`[SharpO4 §5.2–5.3]`) -/

/-- Explicit `(h, m, H_hole)`-independent Combes–Thomas decay rate `α_ext > 0` for
`holeExteriorMatrix fam h m H_hole`. -/
noncomputable def holeCTRate {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  min (fam.m_op / 2)
    (min (1 / (2 * (L : ℝ)))
      (holePrecLowerConst L / (2 * (2 * famKExpConst fam / fam.m_op + 6 * (L : ℝ) + 1))))

public lemma holeCTRate_pos {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : 0 < holeCTRate fam := by
  unfold holeCTRate
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hm := fam.hm_op
  have hc := holePrecLowerConst_pos hL
  have hK_nn : 0 ≤ famKExpConst fam := le_trans (sq_nonneg fam.C_M) (le_max_right _ _)
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

private lemma exp_sub_one_le_mul_exp {x : ℝ} (_hx : 0 ≤ x) :
    Real.exp x - 1 ≤ x * Real.exp x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x); linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  nlinarith

/-- Uniform weighted Schur conjugation bound for `torusCondPrec` at `α = holeCTRate fam`. -/
public theorem torusCondPrec_schur_conj_le {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (x : TorusSite (m * L)) :
    ∑ y : TorusSite (m * L),
      |torusCondPrec fam h m x y| * (Real.exp (holeCTRate fam * torusL1Dist (m * L) x y) - 1) ≤
      holePrecLowerConst L / 2 := by
  set α := holeCTRate fam
  have hα_pos : 0 < α := holeCTRate_pos hL fam
  have hα_m : α ≤ fam.m_op / 2 := min_le_left _ _
  have hα_L : α ≤ 1 / (2 * (L : ℝ)) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hα_c : α ≤ holePrecLowerConst L / (2 * (2 * famKExpConst fam / fam.m_op + 6 * (L : ℝ) + 1)) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hK_nn : 0 ≤ famKExpConst fam := le_trans (sq_nonneg fam.C_M) (le_max_right _ _)
  have hQ_props := torusQstarQ_props hL m
  -- Split `|K + Q^* Q| ≤ |K| + |Q^* Q|`
  have hsplit : ∀ y : TorusSite (m * L),
      |torusCondPrec fam h m x y| * (Real.exp (α * torusL1Dist (m * L) x y) - 1) ≤
      |torusK fam h (m * L) x y| * (Real.exp (α * torusL1Dist (m * L) x y) - 1) +
      torusQstarQ L m x y * (Real.exp (α * torusL1Dist (m * L) x y) - 1) := fun y => by
    have he_nn : 0 ≤ Real.exp (α * torusL1Dist (m * L) x y) - 1 := by
      have := Real.one_le_exp (mul_nonneg hα_pos.le (torusL1Dist_nonneg (m * L) x y)); linarith
    have habs : |torusCondPrec fam h m x y| ≤ |torusK fam h (m * L) x y| + torusQstarQ L m x y := by
      unfold torusCondPrec
      calc |torusK fam h (m * L) x y + torusQstarQ L m x y|
          ≤ |torusK fam h (m * L) x y| + |torusQstarQ L m x y| := abs_add_le _ _
        _ = |torusK fam h (m * L) x y| + torusQstarQ L m x y := by rw [abs_of_nonneg (hQ_props.1 x y)]
    calc _ ≤ (|torusK fam h (m * L) x y| + torusQstarQ L m x y) *
              (Real.exp (α * torusL1Dist (m * L) x y) - 1) := mul_le_mul_of_nonneg_right habs he_nn
      _ = _ := add_mul _ _ _
  -- Part 1 (`K`): `exp(α d) - 1 ≤ (2 α / m_op) exp(m_op d)`
  have hK_part : ∑ y : TorusSite (m * L),
      |torusK fam h (m * L) x y| * (Real.exp (α * torusL1Dist (m * L) x y) - 1) ≤
      (2 * α / fam.m_op) * famKExpConst fam := by
    have hpt : ∀ y : TorusSite (m * L),
        |torusK fam h (m * L) x y| * (Real.exp (α * torusL1Dist (m * L) x y) - 1) ≤
        (2 * α / fam.m_op) * (|torusK fam h (m * L) x y| * Real.exp (fam.m_op * torusL1Dist (m * L) x y)) := fun y => by
      set d := torusL1Dist (m * L) x y
      have hd : 0 ≤ d := torusL1Dist_nonneg (m * L) x y
      have h1 : Real.exp (α * d) - 1 ≤ (α * d) * Real.exp (α * d) :=
        exp_sub_one_le_mul_exp (mul_nonneg hα_pos.le hd)
      have h2 : (fam.m_op / 2 * d) ≤ Real.exp (fam.m_op / 2 * d) := by
        have := Real.add_one_le_exp (fam.m_op / 2 * d); linarith
      have h3 : Real.exp (α * d) ≤ Real.exp (fam.m_op / 2 * d) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα_m hd)
      have h4 : (α * d) * Real.exp (α * d) ≤ (2 * α / fam.m_op) * Real.exp (fam.m_op * d) := by
        have hm_pos := fam.hm_op
        have heq2 : Real.exp (fam.m_op / 2 * d) * Real.exp (fam.m_op / 2 * d) = Real.exp (fam.m_op * d) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (α * d) * Real.exp (α * d)
            = (2 * α / fam.m_op) * ((fam.m_op / 2 * d) * Real.exp (α * d)) := by field_simp [hm_pos.ne']
          _ ≤ (2 * α / fam.m_op) * (Real.exp (fam.m_op / 2 * d) * Real.exp (fam.m_op / 2 * d)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)
          _ = (2 * α / fam.m_op) * Real.exp (fam.m_op * d) := by rw [heq2]
      calc |torusK fam h (m * L) x y| * (Real.exp (α * d) - 1)
          ≤ |torusK fam h (m * L) x y| * ((2 * α / fam.m_op) * Real.exp (fam.m_op * d)) :=
            mul_le_mul_of_nonneg_left (h1.trans h4) (abs_nonneg _)
        _ = (2 * α / fam.m_op) * (|torusK fam h (m * L) x y| * Real.exp (fam.m_op * d)) := by ring
    calc ∑ y, |torusK fam h (m * L) x y| * (Real.exp (α * torusL1Dist (m * L) x y) - 1)
        ≤ ∑ y, (2 * α / fam.m_op) * (|torusK fam h (m * L) x y| * Real.exp (fam.m_op * torusL1Dist (m * L) x y)) :=
          Finset.sum_le_sum fun y _ => hpt y
      _ = (2 * α / fam.m_op) * ∑ y, |torusK fam h (m * L) x y| * Real.exp (fam.m_op * torusL1Dist (m * L) x y) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * α / fam.m_op) * famKExpConst fam :=
          mul_le_mul_of_nonneg_left (torusK_exp_sum_le fam h (m * L) x) (by have := fam.hm_op; positivity)
  -- Part 2 (`Q^* Q`): supported on `d ≤ 2 * L`, where `exp(α d) - 1 ≤ 6 α L`
  have hQ_part : ∑ y : TorusSite (m * L),
      torusQstarQ L m x y * (Real.exp (α * torusL1Dist (m * L) x y) - 1) ≤ 6 * α * (L : ℝ) := by
    have hpt : ∀ y : TorusSite (m * L),
        torusQstarQ L m x y * (Real.exp (α * torusL1Dist (m * L) x y) - 1) ≤
        (6 * α * (L : ℝ)) * torusQstarQ L m x y := fun y => by
      by_cases hy0 : torusQstarQ L m x y = 0
      · simp [hy0]
      · have hd : torusL1Dist (m * L) x y ≤ 2 * (L : ℝ) := hQ_props.2.2.1 x y hy0
        have hαd_le1 : α * torusL1Dist (m * L) x y ≤ 1 := by
          calc α * torusL1Dist (m * L) x y ≤ α * (2 * (L : ℝ)) := mul_le_mul_of_nonneg_left hd hα_pos.le
            _ ≤ (1 / (2 * (L : ℝ))) * (2 * (L : ℝ)) := mul_le_mul_of_nonneg_right hα_L (by positivity)
            _ = 1 := by field_simp [hL_pos.ne']
        have hexp1 : Real.exp (1 : ℝ) ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        have h1 : Real.exp (α * torusL1Dist (m * L) x y) - 1 ≤ 6 * α * (L : ℝ) := by
          calc Real.exp (α * torusL1Dist (m * L) x y) - 1
              ≤ (α * torusL1Dist (m * L) x y) * Real.exp (α * torusL1Dist (m * L) x y) :=
                exp_sub_one_le_mul_exp (mul_nonneg hα_pos.le (torusL1Dist_nonneg _ _ _))
            _ ≤ (α * (2 * (L : ℝ))) * Real.exp 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hd hα_pos.le) (Real.exp_le_exp.mpr hαd_le1)
                  (Real.exp_pos _).le (by positivity)
            _ ≤ (α * (2 * (L : ℝ))) * 3 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
            _ = 6 * α * (L : ℝ) := by ring
        calc torusQstarQ L m x y * (Real.exp (α * torusL1Dist (m * L) x y) - 1)
            ≤ torusQstarQ L m x y * (6 * α * (L : ℝ)) := mul_le_mul_of_nonneg_left h1 (hQ_props.1 x y)
          _ = (6 * α * (L : ℝ)) * torusQstarQ L m x y := mul_comm _ _
    calc ∑ y, torusQstarQ L m x y * (Real.exp (α * torusL1Dist (m * L) x y) - 1)
        ≤ ∑ y, (6 * α * (L : ℝ)) * torusQstarQ L m x y := Finset.sum_le_sum fun y _ => hpt y
      _ = (6 * α * (L : ℝ)) * ∑ y, torusQstarQ L m x y := (Finset.mul_sum _ _ _).symm
      _ ≤ (6 * α * (L : ℝ)) * 1 := mul_le_mul_of_nonneg_left (hQ_props.2.2.2 x) (by positivity)
      _ = 6 * α * (L : ℝ) := mul_one _
  calc ∑ y, |torusCondPrec fam h m x y| * (Real.exp (α * torusL1Dist (m * L) x y) - 1)
      ≤ ∑ y, (|torusK fam h (m * L) x y| * (Real.exp (α * torusL1Dist (m * L) x y) - 1) +
          torusQstarQ L m x y * (Real.exp (α * torusL1Dist (m * L) x y) - 1)) :=
        Finset.sum_le_sum fun y _ => hsplit y
    _ = (∑ y, |torusK fam h (m * L) x y| * (Real.exp (α * torusL1Dist (m * L) x y) - 1)) +
        (∑ y, torusQstarQ L m x y * (Real.exp (α * torusL1Dist (m * L) x y) - 1)) := Finset.sum_add_distrib
    _ ≤ (2 * α / fam.m_op) * famKExpConst fam + 6 * α * (L : ℝ) := add_le_add hK_part hQ_part
    _ ≤ α * (2 * famKExpConst fam / fam.m_op + 6 * (L : ℝ) + 1) := by
        have : (2 * α / fam.m_op) * famKExpConst fam + 6 * α * (L : ℝ) =
            α * (2 * famKExpConst fam / fam.m_op + 6 * (L : ℝ)) := by ring
        linarith
    _ ≤ (holePrecLowerConst L / (2 * (2 * famKExpConst fam / fam.m_op + 6 * (L : ℝ) + 1))) *
          (2 * famKExpConst fam / fam.m_op + 6 * (L : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hα_c (by have := fam.hm_op; positivity)
    _ = holePrecLowerConst L / 2 := by
        have hden : 2 * famKExpConst fam / fam.m_op + 6 * (L : ℝ) + 1 ≠ 0 := by
          have := fam.hm_op; positivity
        field_simp [hden]

/-- **Uniform Hole-Restricted Combes–Thomas Exponential Decay (`[SharpO4 §5.2–5.3]`):**
for EVERY hole set `H_hole : Finset (TorusSite (m * L))`, EVERY history `h`, EVERY `m ≥ 1`,
EVERY shift `u ≥ 0`, and EVERY exterior pair `x, y ∈ holeExteriorSites m L H_hole`:
`|(holeExteriorMatrix fam h m H_hole + u • 1)⁻¹ x y| ≤ (2 / (holePrecLowerConst L + u)) * exp(-holeCTRate fam * torusL1Dist (m * L) x.1 y.1)`! -/
public theorem hole_exterior_combes_thomas_decay {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L)))
    (u : ℝ) (hu : 0 ≤ u)
    (x y : {z // z ∈ holeExteriorSites m L H_hole}) :
    |(holeExteriorMatrix fam h m H_hole +
      u • (1 : Matrix {z // z ∈ holeExteriorSites m L H_hole} {z // z ∈ holeExteriorSites m L H_hole} ℝ))⁻¹ x y| ≤
      (2 / (holePrecLowerConst L + u)) * Real.exp (-holeCTRate fam * torusL1Dist (m * L) x.1 y.1) := by
  have hsp := holeExteriorMatrix_spectral_bounds hL fam hL_hist h m H_hole
  refine combes_thomas_resolvent_decay (holeExteriorMatrix fam h m H_hole) hsp.1
    (holePrecLowerConst L) (holePrecLowerConst_pos hL) hsp.2.1
    (fun a b => torusL1Dist (m * L) a.1 b.1)
    (fun a => torusL1Dist_self (m * L) a.1)
    (fun a b => torusL1Dist_symm (m * L) a.1 b.1)
    (fun a b c => torusL1Dist_triangle (m * L) a.1 b.1 c.1)
    (holeCTRate fam) (holeCTRate_pos hL fam).le ?_ u hu x y
  intro a
  have hfull := torusCondPrec_schur_conj_le hL fam h m a.1
  calc ∑ b : {z // z ∈ holeExteriorSites m L H_hole},
        |holeExteriorMatrix fam h m H_hole a b| *
          (Real.exp (holeCTRate fam * torusL1Dist (m * L) a.1 b.1) - 1)
      = ∑ b ∈ holeExteriorSites m L H_hole,
          |torusCondPrec fam h m a.1 b| *
            (Real.exp (holeCTRate fam * torusL1Dist (m * L) a.1 b) - 1) :=
        Finset.sum_coe_sort (holeExteriorSites m L H_hole)
          (fun b => |torusCondPrec fam h m a.1 b| *
            (Real.exp (holeCTRate fam * torusL1Dist (m * L) a.1 b) - 1))
    _ ≤ ∑ b : TorusSite (m * L),
          |torusCondPrec fam h m a.1 b| *
            (Real.exp (holeCTRate fam * torusL1Dist (m * L) a.1 b) - 1) := by
        refine Finset.sum_le_univ_sum_of_nonneg fun b => mul_nonneg (abs_nonneg _) ?_
        have := Real.one_le_exp (mul_nonneg (holeCTRate_pos hL fam).le (torusL1Dist_nonneg (m * L) a.1 b))
        linarith
    _ ≤ holePrecLowerConst L / 2 := hfull

/-! ### 4. Exact Exterior-vs-Full Resolvent Identity & Hole-Boundary Exponential Decoupling -/

/-- Exact finite-torus matrix inverse identity `(torusCondPrec fam h m)⁻¹ = torusC fam h m`. -/
public theorem torusCondPrec_inv_eq_torusC {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] :
    (torusCondPrec fam h m)⁻¹ = Matrix.of (torusC fam h m) := by
  have hmul : torusCondPrec fam h m * Matrix.of (torusC fam h m) = 1 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := torus_KC_plus_QstarQC_eq_I hL fam h m x y
    rw [← h1]
    simp only [torusCondPrec, torusQstarQ, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  -- `torusCondPrec` is invertible (empty-hole case of `holeExteriorMatrix`)
  have hsp := holeExteriorMatrix_spectral_bounds hL fam hL_hist h m ∅
  have hdet : IsUnit (torusCondPrec fam h m).det := by
    have hA_herm : (torusCondPrec fam h m).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext x y; simp only [Matrix.transpose_apply, torusCondPrec]
      rw [torusK_symm hL fam h (m * L) y x, (torusQstarQ_props hL m).2.1 y x]
    have hlo : ∀ v : TorusSite (m * L) → ℝ,
        holePrecLowerConst L * (∑ x, v x ^ 2) ≤ dotProduct v (torusCondPrec fam h m *ᵥ v) := fun v => by
      rw [torusCondPrec_quad_eq]
      have hpd := torus_cond_prec_posDef hL fam hL_hist h m v
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      unfold holePrecLowerConst; rw [inv_mul_eq_div, div_le_iff₀' (by positivity)]; exact hpd
    have hhi : ∀ v : TorusSite (m * L) → ℝ,
        dotProduct v (torusCondPrec fam h m *ᵥ v) ≤
          (∑ a, ∑ b, |torusCondPrec fam h m a b| + 1) * (∑ x, v x ^ 2) := fun v => by
      have hrow : ∀ a, ∑ b, |torusCondPrec fam h m a b| ≤ ∑ a', ∑ b, |torusCondPrec fam h m a' b| + 1 := fun a => by
        have h1 := Finset.single_le_sum (f := fun a' => ∑ b, |torusCondPrec fam h m a' b|)
          (fun a' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
        linarith
      have hcol : ∀ b, ∑ a, |torusCondPrec fam h m a b| ≤ ∑ a', ∑ b', |torusCondPrec fam h m a' b'| + 1 := fun b => by
        have h1 := Finset.single_le_sum (f := fun b' => ∑ a, |torusCondPrec fam h m a b'|)
          (fun b' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b)
        rw [Finset.sum_comm] at h1; linarith
      exact (le_abs_self _).trans (schur_l2_quad_bound _ _ hrow hcol v)
    have hpd := pd_shift_invertible_and_bounds (torusCondPrec fam h m) hA_herm (holePrecLowerConst L)
      (∑ a, ∑ b, |torusCondPrec fam h m a b| + 1) 0 (holePrecLowerConst_pos hL) le_rfl hlo hhi
    simpa using hpd.1
  calc (torusCondPrec fam h m)⁻¹
      = (torusCondPrec fam h m)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (torusCondPrec fam h m)⁻¹ * (torusCondPrec fam h m * Matrix.of (torusC fam h m)) := by rw [hmul]
    _ = ((torusCondPrec fam h m)⁻¹ * torusCondPrec fam h m) * Matrix.of (torusC fam h m) := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * Matrix.of (torusC fam h m) := by rw [Matrix.nonsing_inv_mul _ hdet]
    _ = Matrix.of (torusC fam h m) := Matrix.one_mul _

/-- Uniform Combes–Thomas decay of the full-torus `torusC fam h m` at the same rate `holeCTRate fam`. -/
public theorem torusC_combes_thomas_decay {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] (x y : TorusSite (m * L)) :
    |torusC fam h m x y| ≤
      (2 / holePrecLowerConst L) * Real.exp (-holeCTRate fam * torusL1Dist (m * L) x y) := by
  have hA_herm : (torusCondPrec fam h m).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a b; simp only [Matrix.transpose_apply, torusCondPrec]
    rw [torusK_symm hL fam h (m * L) b a, (torusQstarQ_props hL m).2.1 b a]
  have hlo : ∀ v : TorusSite (m * L) → ℝ,
      holePrecLowerConst L * (∑ a, v a ^ 2) ≤ dotProduct v (torusCondPrec fam h m *ᵥ v) := fun v => by
    rw [torusCondPrec_quad_eq]
    have hpd := torus_cond_prec_posDef hL fam hL_hist h m v
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    unfold holePrecLowerConst; rw [inv_mul_eq_div, div_le_iff₀' (by positivity)]; exact hpd
  have hct := combes_thomas_resolvent_decay (torusCondPrec fam h m) hA_herm
    (holePrecLowerConst L) (holePrecLowerConst_pos hL) hlo
    (torusL1Dist (m * L)) (torusL1Dist_self (m * L)) (torusL1Dist_symm (m * L))
    (torusL1Dist_triangle (m * L)) (holeCTRate fam) (holeCTRate_pos hL fam).le
    (torusCondPrec_schur_conj_le hL fam h m) 0 le_rfl x y
  simp only [zero_smul, add_zero] at hct
  rwa [torusCondPrec_inv_eq_torusC hL fam hL_hist h m] at hct

/-- **Exact Hole-Exterior vs. Full-Torus Resolvent Identity:**
for every `x, y ∈ holeExteriorSites m L H_hole`:
`(holeExteriorMatrix fam h m H_hole)⁻¹ x y - torusC fam h m x.1 y.1 = ∑ z ∈ E_ext, ∑ w ∈ H_hole, C_ext x z * torusCondPrec z.1 w * torusC w y.1`. -/
public theorem hole_exterior_inv_sub_torusC_eq {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L)))
    (x y : {z // z ∈ holeExteriorSites m L H_hole}) :
    (holeExteriorMatrix fam h m H_hole)⁻¹ x y - torusC fam h m x.1 y.1 =
      ∑ z : {z // z ∈ holeExteriorSites m L H_hole}, ∑ w ∈ H_hole,
        (holeExteriorMatrix fam h m H_hole)⁻¹ x z * torusCondPrec fam h m z.1 w *
          torusC fam h m w y.1 := by
  set A_ext := holeExteriorMatrix fam h m H_hole
  have hdet : IsUnit A_ext.det := (holeExteriorMatrix_spectral_bounds hL fam hL_hist h m H_hole).2.2.2.1
  have hleft : A_ext⁻¹ * A_ext = 1 := Matrix.nonsing_inv_mul A_ext hdet
  -- For every `z ∈ E_ext`, split `∑_w A_{z w} C_{w y} = δ_{z y}` into `E_ext` and `H_hole`
  have hsplit_z : ∀ z : {z // z ∈ holeExteriorSites m L H_hole},
      (∑ u : {z // z ∈ holeExteriorSites m L H_hole}, A_ext z u * torusC fam h m u.1 y.1) +
      (∑ w ∈ H_hole, torusCondPrec fam h m z.1 w * torusC fam h m w y.1) =
      if z = y then 1 else 0 := by
    intro z
    have hfull : ∑ w : TorusSite (m * L), torusCondPrec fam h m z.1 w * torusC fam h m w y.1 =
        if z.1 = y.1 then 1 else 0 := by
      have h1 := torus_KC_plus_QstarQC_eq_I hL fam h m z.1 y.1
      rw [← h1]; simp only [torusCondPrec, torusQstarQ, add_mul, Finset.sum_add_distrib]
    have hpart : (Finset.univ : Finset (TorusSite (m * L))) = holeExteriorSites m L H_hole ∪ H_hole := by
      ext w; simp [holeExteriorSites]
    have hdisj : Disjoint (holeExteriorSites m L H_hole) H_hole := Finset.sdiff_disjoint
    have hsum_split : (∑ w : TorusSite (m * L), torusCondPrec fam h m z.1 w * torusC fam h m w y.1) =
        (∑ w ∈ holeExteriorSites m L H_hole, torusCondPrec fam h m z.1 w * torusC fam h m w y.1) +
        (∑ w ∈ H_hole, torusCondPrec fam h m z.1 w * torusC fam h m w y.1) := by
      rw [hpart, Finset.sum_union hdisj]
    dsimp only [A_ext, holeExteriorMatrix]
    rw [Finset.sum_coe_sort (holeExteriorSites m L H_hole)
      (fun w => torusCondPrec fam h m z.1 w * torusC fam h m w y.1), ← hsum_split, hfull]
    by_cases hzy : z = y
    · subst hzy; simp
    · have hne : z.1 ≠ y.1 := fun h => hzy (Subtype.ext h)
      simp [hzy, hne]
  -- Multiply by `A_ext⁻¹ x z` and sum over `z`
  have hmul_sum :
      (∑ z, A_ext⁻¹ x z * ∑ u, A_ext z u * torusC fam h m u.1 y.1) +
      (∑ z, A_ext⁻¹ x z * ∑ w ∈ H_hole, torusCondPrec fam h m z.1 w * torusC fam h m w y.1) =
      A_ext⁻¹ x y := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ z, A_ext⁻¹ x z * (∑ u, A_ext z u * torusC fam h m u.1 y.1) +
        A_ext⁻¹ x z * (∑ w ∈ H_hole, torusCondPrec fam h m z.1 w * torusC fam h m w y.1) =
        A_ext⁻¹ x z * (if z = y then 1 else 0) := fun z => by rw [← mul_add, hsplit_z z]
    simp_rw [hpt]; simp
  have hterm1 : (∑ z, A_ext⁻¹ x z * ∑ u, A_ext z u * torusC fam h m u.1 y.1) = torusC fam h m x.1 y.1 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpt : ∀ u, (∑ z, A_ext⁻¹ x z * (A_ext z u * torusC fam h m u.1 y.1)) =
        (if x = u then 1 else 0) * torusC fam h m u.1 y.1 := fun u => by
      have h1 : (∑ z, A_ext⁻¹ x z * (A_ext z u * torusC fam h m u.1 y.1)) =
          (∑ z, A_ext⁻¹ x z * A_ext z u) * torusC fam h m u.1 y.1 := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by ring
      rw [h1, ← Matrix.mul_apply, hleft, Matrix.one_apply]
    simp_rw [hpt]; simp
  have hterm2 : (∑ z, A_ext⁻¹ x z * ∑ w ∈ H_hole, torusCondPrec fam h m z.1 w * torusC fam h m w y.1) =
      ∑ z, ∑ w ∈ H_hole, A_ext⁻¹ x z * torusCondPrec fam h m z.1 w * torusC fam h m w y.1 := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
  rw [hterm1, hterm2] at hmul_sum
  linarith

/-- Uniform exponential off-diagonal row sum of `torusCondPrec` at `α = holeCTRate fam`:
`∑ y, |torusCondPrec fam h m x y| * exp(holeCTRate fam * torusL1Dist (m * L) x y) ≤ famKExpConst fam + exp 1`. -/
public theorem torusCondPrec_exp_row_sum_le {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (x : TorusSite (m * L)) :
    ∑ y : TorusSite (m * L),
      |torusCondPrec fam h m x y| * Real.exp (holeCTRate fam * torusL1Dist (m * L) x y) ≤
      famKExpConst fam + Real.exp 1 := by
  set α := holeCTRate fam
  have hα_pos : 0 < α := holeCTRate_pos hL fam
  have hα_m : α ≤ fam.m_op := le_trans (min_le_left _ _) (by linarith [fam.hm_op])
  have hα_L : α ≤ 1 / (2 * (L : ℝ)) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hQ_props := torusQstarQ_props hL m
  have hK_bd : ∑ y : TorusSite (m * L),
      |torusK fam h (m * L) x y| * Real.exp (α * torusL1Dist (m * L) x y) ≤ famKExpConst fam := by
    calc _ ≤ ∑ y, |torusK fam h (m * L) x y| * Real.exp (fam.m_op * torusL1Dist (m * L) x y) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα_m (torusL1Dist_nonneg _ _ _))) (abs_nonneg _)
      _ ≤ famKExpConst fam := torusK_exp_sum_le fam h (m * L) x
  have hQ_bd : ∑ y : TorusSite (m * L),
      torusQstarQ L m x y * Real.exp (α * torusL1Dist (m * L) x y) ≤ Real.exp 1 := by
    calc _ ≤ ∑ y, torusQstarQ L m x y * Real.exp 1 := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hy : torusQstarQ L m x y = 0
          · simp [hy]
          · have hd := hQ_props.2.2.1 x y hy
            have h1 : α * torusL1Dist (m * L) x y ≤ 1 := by
              calc α * torusL1Dist (m * L) x y ≤ (1 / (2 * (L : ℝ))) * (2 * (L : ℝ)) :=
                    mul_le_mul hα_L hd (torusL1Dist_nonneg _ _ _) (by positivity)
                _ = 1 := by field_simp [hL_pos.ne']
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (hQ_props.1 x y)
      _ = (∑ y, torusQstarQ L m x y) * Real.exp 1 := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * Real.exp 1 := mul_le_mul_of_nonneg_right (hQ_props.2.2.2 x) (Real.exp_pos _).le
      _ = Real.exp 1 := one_mul _
  calc ∑ y, |torusCondPrec fam h m x y| * Real.exp (α * torusL1Dist (m * L) x y)
      ≤ ∑ y, (|torusK fam h (m * L) x y| * Real.exp (α * torusL1Dist (m * L) x y) +
          torusQstarQ L m x y * Real.exp (α * torusL1Dist (m * L) x y)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        unfold torusCondPrec
        calc |torusK fam h (m * L) x y + torusQstarQ L m x y|
            ≤ |torusK fam h (m * L) x y| + |torusQstarQ L m x y| := abs_add_le _ _
          _ = |torusK fam h (m * L) x y| + torusQstarQ L m x y := by rw [abs_of_nonneg (hQ_props.1 x y)]
    _ = (∑ y, |torusK fam h (m * L) x y| * Real.exp (α * torusL1Dist (m * L) x y)) +
        (∑ y, torusQstarQ L m x y * Real.exp (α * torusL1Dist (m * L) x y)) := Finset.sum_add_distrib
    _ ≤ famKExpConst fam + Real.exp 1 := add_le_add hK_bd hQ_bd

/-- **Hole-Boundary Exponential Decoupling (`[SharpO4 §5.2]`):**
for every `x, y ∈ E_ext`, the difference between the hole-restricted exterior covariance
`(holeExteriorMatrix fam h m H_hole)⁻¹ x y` and the translation-invariant `torusC fam h m x.1 y.1`
decays exponentially in `dist(x, w) + dist(y, w)` summed over hole sites `w ∈ H_hole`! -/
public theorem hole_exterior_inv_sub_torusC_le {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L)))
    (x y : {z // z ∈ holeExteriorSites m L H_hole}) :
    |(holeExteriorMatrix fam h m H_hole)⁻¹ x y - torusC fam h m x.1 y.1| ≤
      (4 / holePrecLowerConst L ^ 2) * (famKExpConst fam + Real.exp 1) *
        ∑ w ∈ H_hole, Real.exp (-holeCTRate fam * (torusL1Dist (m * L) x.1 w + torusL1Dist (m * L) w y.1)) := by
  rw [hole_exterior_inv_sub_torusC_eq hL fam hL_hist h m H_hole x y, Finset.sum_comm]
  set α := holeCTRate fam
  have hα_pos : 0 < α := holeCTRate_pos hL fam
  have hc_pos : 0 < holePrecLowerConst L := holePrecLowerConst_pos hL
  calc |∑ w ∈ H_hole, ∑ z : {z // z ∈ holeExteriorSites m L H_hole},
          (holeExteriorMatrix fam h m H_hole)⁻¹ x z * torusCondPrec fam h m z.1 w * torusC fam h m w y.1|
      ≤ ∑ w ∈ H_hole, ∑ z : {z // z ∈ holeExteriorSites m L H_hole},
          |(holeExteriorMatrix fam h m H_hole)⁻¹ x z| * |torusCondPrec fam h m z.1 w| * |torusC fam h m w y.1| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        rw [abs_mul, abs_mul]
    _ ≤ ∑ w ∈ H_hole, (4 / holePrecLowerConst L ^ 2) * (famKExpConst fam + Real.exp 1) *
          Real.exp (-α * (torusL1Dist (m * L) x.1 w + torusL1Dist (m * L) w y.1)) := by
        refine Finset.sum_le_sum fun w _ => ?_
        have hC_wy := torusC_combes_thomas_decay hL fam hL_hist h m w y.1
        have hterm_z : ∀ z : {z // z ∈ holeExteriorSites m L H_hole},
            |(holeExteriorMatrix fam h m H_hole)⁻¹ x z| * |torusCondPrec fam h m z.1 w| * |torusC fam h m w y.1| ≤
            ((4 / holePrecLowerConst L ^ 2) * Real.exp (-α * (torusL1Dist (m * L) x.1 w + torusL1Dist (m * L) w y.1))) *
              (|torusCondPrec fam h m w z.1| * Real.exp (α * torusL1Dist (m * L) w z.1)) := by
          intro z
          have hC_xz := hole_exterior_combes_thomas_decay hL fam hL_hist h m H_hole 0 le_rfl x z
          simp only [zero_smul, add_zero] at hC_xz
          have htri : torusL1Dist (m * L) x.1 w ≤ torusL1Dist (m * L) x.1 z.1 + torusL1Dist (m * L) z.1 w :=
            torusL1Dist_triangle (m * L) x.1 z.1 w
          have hsym_A : torusCondPrec fam h m z.1 w = torusCondPrec fam h m w z.1 := by
            unfold torusCondPrec
            rw [torusK_symm hL fam h (m * L) z.1 w, (torusQstarQ_props hL m).2.1 z.1 w]
          have hsym_d : torusL1Dist (m * L) z.1 w = torusL1Dist (m * L) w z.1 :=
            torusL1Dist_symm (m * L) z.1 w
          have hexp_tri : Real.exp (-α * torusL1Dist (m * L) x.1 z.1) * Real.exp (-α * torusL1Dist (m * L) w y.1) ≤
              Real.exp (-α * (torusL1Dist (m * L) x.1 w + torusL1Dist (m * L) w y.1)) *
                Real.exp (α * torusL1Dist (m * L) w z.1) := by
            rw [← Real.exp_add, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            rw [← hsym_d]; nlinarith
          have hmul1 : |(holeExteriorMatrix fam h m H_hole)⁻¹ x z| * |torusC fam h m w y.1| ≤
              (4 / holePrecLowerConst L ^ 2) *
                (Real.exp (-α * (torusL1Dist (m * L) x.1 w + torusL1Dist (m * L) w y.1)) *
                  Real.exp (α * torusL1Dist (m * L) w z.1)) := by
            calc |(holeExteriorMatrix fam h m H_hole)⁻¹ x z| * |torusC fam h m w y.1|
                ≤ ((2 / holePrecLowerConst L) * Real.exp (-α * torusL1Dist (m * L) x.1 z.1)) *
                  ((2 / holePrecLowerConst L) * Real.exp (-α * torusL1Dist (m * L) w y.1)) :=
                  mul_le_mul hC_xz hC_wy (abs_nonneg _) (by positivity)
              _ = (4 / holePrecLowerConst L ^ 2) *
                    (Real.exp (-α * torusL1Dist (m * L) x.1 z.1) * Real.exp (-α * torusL1Dist (m * L) w y.1)) := by ring
              _ ≤ (4 / holePrecLowerConst L ^ 2) *
                    (Real.exp (-α * (torusL1Dist (m * L) x.1 w + torusL1Dist (m * L) w y.1)) *
                      Real.exp (α * torusL1Dist (m * L) w z.1)) :=
                  mul_le_mul_of_nonneg_left hexp_tri (by positivity)
          rw [hsym_A]
          calc |(holeExteriorMatrix fam h m H_hole)⁻¹ x z| * |torusCondPrec fam h m w z.1| * |torusC fam h m w y.1|
              = (|(holeExteriorMatrix fam h m H_hole)⁻¹ x z| * |torusC fam h m w y.1|) * |torusCondPrec fam h m w z.1| := by ring
            _ ≤ ((4 / holePrecLowerConst L ^ 2) *
                  (Real.exp (-α * (torusL1Dist (m * L) x.1 w + torusL1Dist (m * L) w y.1)) *
                    Real.exp (α * torusL1Dist (m * L) w z.1))) * |torusCondPrec fam h m w z.1| :=
                mul_le_mul_of_nonneg_right hmul1 (abs_nonneg _)
            _ = _ := by ring
        calc ∑ z : {z // z ∈ holeExteriorSites m L H_hole},
              |(holeExteriorMatrix fam h m H_hole)⁻¹ x z| * |torusCondPrec fam h m z.1 w| * |torusC fam h m w y.1|
            ≤ ∑ z : {z // z ∈ holeExteriorSites m L H_hole},
                ((4 / holePrecLowerConst L ^ 2) * Real.exp (-α * (torusL1Dist (m * L) x.1 w + torusL1Dist (m * L) w y.1))) *
                  (|torusCondPrec fam h m w z.1| * Real.exp (α * torusL1Dist (m * L) w z.1)) :=
              Finset.sum_le_sum fun z _ => hterm_z z
          _ = ((4 / holePrecLowerConst L ^ 2) * Real.exp (-α * (torusL1Dist (m * L) x.1 w + torusL1Dist (m * L) w y.1))) *
                ∑ z : {z // z ∈ holeExteriorSites m L H_hole},
                  |torusCondPrec fam h m w z.1| * Real.exp (α * torusL1Dist (m * L) w z.1) := (Finset.mul_sum _ _ _).symm
          _ ≤ ((4 / holePrecLowerConst L ^ 2) * Real.exp (-α * (torusL1Dist (m * L) x.1 w + torusL1Dist (m * L) w y.1))) *
                (famKExpConst fam + Real.exp 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [Finset.sum_coe_sort (holeExteriorSites m L H_hole)
                (fun z => |torusCondPrec fam h m w z| * Real.exp (α * torusL1Dist (m * L) w z))]
              exact (Finset.sum_le_univ_sum_of_nonneg fun z => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans
                (torusCondPrec_exp_row_sum_le hL fam h m w)
          _ = _ := by ring
    _ = _ := (Finset.mul_sum _ _ _).symm

/-! ### 5. Hole-Exterior Window Resolvent, Exponential Residual, Neumann & Log-Det Chains -/

/-- Radius-`R_win` exterior window around an exterior site `x ∈ holeExteriorSites m L H_hole`. -/
noncomputable def holeExtWindow (m L : ℕ) [NeZero m] [NeZero L]
    (H_hole : Finset (TorusSite (m * L))) (R_win : ℝ)
    (x : {z // z ∈ holeExteriorSites m L H_hole}) :
    Finset {z // z ∈ holeExteriorSites m L H_hole} :=
  Finset.univ.filter (fun y => torusL1Dist (m * L) x.1 y.1 ≤ R_win)

/-- Principal-window approximate inverse `Π_ext` on `holeExteriorSites m L H_hole` (`[SharpO4 §5.3]`). -/
noncomputable def holeWindowApproxInv {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (H_hole : Finset (TorusSite (m * L))) (R_win : ℝ) :
    Matrix {z // z ∈ holeExteriorSites m L H_hole} {z // z ∈ holeExteriorSites m L H_hole} ℝ :=
  principalWindowInvMat (holeExteriorMatrix fam h m H_hole) (holeExtWindow m L H_hole R_win)

/-- Exact symmetric radius-`R_win` truncated exterior resolvent `C_s = windowTruncMat A_ext Win`
for non-Hermitian log-determinant trace expansion via `log_det_one_add_nonhermitian_of_pd_factor`. -/
noncomputable def holeTruncResolvent {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (H_hole : Finset (TorusSite (m * L))) (R_win : ℝ) :
    Matrix {z // z ∈ holeExteriorSites m L H_hole} {z // z ∈ holeExteriorSites m L H_hole} ℝ :=
  windowTruncMat (holeExteriorMatrix fam h m H_hole) (holeExtWindow m L H_hole R_win)

private lemma torusL1Dist_exp_sum_le (n : ℕ) [NeZero n] (α : ℝ) (hα : 0 < α) (x : TorusSite n) :
    ∑ y : TorusSite n, Real.exp (-α * torusL1Dist n x y) ≤ (2 / (1 - Real.exp (-α))) ^ 2 := by
  have h1d : ∀ a : ZMod n, ∑ b : ZMod n, Real.exp (-α * (zmodDist n a b : ℝ)) ≤
      2 / (1 - Real.exp (-α)) := by
    intro a
    have hr_pos : 0 < Real.exp (-α) := Real.exp_pos _
    have hr_lt1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom : ∀ K : ℕ, ∑ k ∈ Finset.range K, (Real.exp (-α)) ^ k ≤ (1 - Real.exp (-α))⁻¹ := fun K => by
      rw [geom_sum_eq hr_lt1.ne]
      have h1 : 0 ≤ (Real.exp (-α)) ^ K := pow_nonneg hr_pos.le K
      have h2 : 1 - (Real.exp (-α)) ^ K ≤ 1 := by linarith
      have hden : 0 < 1 - Real.exp (-α) := by linarith
      rw [← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div]
      exact div_le_div_of_nonneg_right h2 hden.le
    have hpt : ∀ b : ZMod n, Real.exp (-α * (zmodDist n a b : ℝ)) ≤
        (Real.exp (-α)) ^ (b - a).val + (Real.exp (-α)) ^ (a - b).val := fun b => by
      have hpow : ∀ k : ℕ, Real.exp (-α * (k : ℝ)) = (Real.exp (-α)) ^ k := fun k => by
        rw [← Real.exp_nat_mul]; congr 1; ring
      unfold zmodDist
      rcases le_total (a - b).val (b - a).val with hle | hle
      · rw [min_eq_left hle, hpow]; linarith [pow_nonneg hr_pos.le (b - a).val]
      · rw [min_eq_right hle, hpow]; linarith [pow_nonneg hr_pos.le (a - b).val]
    have hsum1 : ∑ b : ZMod n, (Real.exp (-α)) ^ (b - a).val =
        ∑ k ∈ Finset.range n, (Real.exp (-α)) ^ k := by
      have hsh := Equiv.sum_comp (Equiv.subRight a) (fun u : ZMod n => (Real.exp (-α)) ^ u.val)
      simp only [Equiv.subRight_apply] at hsh
      rw [hsh]
      refine Finset.sum_bij (fun u _ => u.val) ?_ ?_ ?_ ?_
      · intro u _; exact Finset.mem_range.mpr u.val_lt
      · intro u₁ _ u₂ _ h; exact ZMod.val_injective n h
      · intro k hk; exact ⟨(k : ZMod n), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
      · intro _ _; rfl
    have hsum2 : ∑ b : ZMod n, (Real.exp (-α)) ^ (a - b).val =
        ∑ k ∈ Finset.range n, (Real.exp (-α)) ^ k := by
      have hsh := Equiv.sum_comp (Equiv.subLeft a) (fun u : ZMod n => (Real.exp (-α)) ^ u.val)
      simp only [Equiv.subLeft_apply] at hsh
      rw [hsh]
      refine Finset.sum_bij (fun u _ => u.val) ?_ ?_ ?_ ?_
      · intro u _; exact Finset.mem_range.mpr u.val_lt
      · intro u₁ _ u₂ _ h; exact ZMod.val_injective n h
      · intro k hk; exact ⟨(k : ZMod n), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
      · intro _ _; rfl
    calc ∑ b : ZMod n, Real.exp (-α * (zmodDist n a b : ℝ))
        ≤ ∑ b : ZMod n, ((Real.exp (-α)) ^ (b - a).val + (Real.exp (-α)) ^ (a - b).val) :=
          Finset.sum_le_sum fun b _ => hpt b
      _ = (∑ b : ZMod n, (Real.exp (-α)) ^ (b - a).val) + (∑ b : ZMod n, (Real.exp (-α)) ^ (a - b).val) :=
          Finset.sum_add_distrib
      _ = 2 * ∑ k ∈ Finset.range n, (Real.exp (-α)) ^ k := by rw [hsum1, hsum2]; ring
      _ ≤ 2 * (1 - Real.exp (-α))⁻¹ := mul_le_mul_of_nonneg_left (hgeom n) (by norm_num)
      _ = 2 / (1 - Real.exp (-α)) := by rw [div_eq_mul_inv]
  rw [Fintype.sum_prod_type]
  have hfac : ∀ y₁ : ZMod n, (∑ y₂ : ZMod n, Real.exp (-α * torusL1Dist n x (y₁, y₂))) =
      Real.exp (-α * (zmodDist n x.1 y₁ : ℝ)) * ∑ y₂ : ZMod n, Real.exp (-α * (zmodDist n x.2 y₂ : ℝ)) := fun y₁ => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y₂ _ => ?_
    unfold torusL1Dist; rw [← Real.exp_add]; congr 1; ring
  simp_rw [hfac, ← Finset.sum_mul]
  have hpos : 0 ≤ 2 / (1 - Real.exp (-α)) := by
    have : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith); positivity
  calc (∑ y₁ : ZMod n, Real.exp (-α * (zmodDist n x.1 y₁ : ℝ))) *
        (∑ y₂ : ZMod n, Real.exp (-α * (zmodDist n x.2 y₂ : ℝ)))
      ≤ (2 / (1 - Real.exp (-α))) * (2 / (1 - Real.exp (-α))) :=
        mul_le_mul (h1d x.1) (h1d x.2) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hpos
    _ = (2 / (1 - Real.exp (-α))) ^ 2 := (sq _).symm

/-- **Uniform Combes–Thomas Decay of `holeWindowApproxInv`:**
every entry of `Π_ext` obeys the exact same uniform Combes–Thomas decay bound as `A_ext⁻¹`. -/
public theorem holeWindowApproxInv_decay {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L))) (R_win : ℝ)
    (y x : {z // z ∈ holeExteriorSites m L H_hole}) :
    |holeWindowApproxInv fam h m H_hole R_win y x| ≤
      (2 / holePrecLowerConst L) * Real.exp (-holeCTRate fam * torusL1Dist (m * L) y.1 x.1) := by
  unfold holeWindowApproxInv principalWindowInvMat
  by_cases hy : y ∈ holeExtWindow m L H_hole R_win x
  · by_cases hx : x ∈ holeExtWindow m L H_hole R_win x
    · simp only [hy, hx, ↓reduceDIte]
      set W := holeExtWindow m L H_hole R_win x
      set AW : Matrix {z // z ∈ W} {z // z ∈ W} ℝ := Matrix.of fun a b => holeExteriorMatrix fam h m H_hole a.1 b.1
      have hsp := holeExteriorMatrix_spectral_bounds hL fam hL_hist h m H_hole
      have hAW_herm : AW.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        ext a b
        have hT : (holeExteriorMatrix fam h m H_hole)ᵀ = holeExteriorMatrix fam h m H_hole := by
          simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsp.1
        exact congrFun (congrFun hT a.1) b.1
      have hAW_lo : ∀ w : {z // z ∈ W} → ℝ,
          holePrecLowerConst L * (∑ a, w a ^ 2) ≤ dotProduct w (AW *ᵥ w) := fun w => by
        let wExt : {z // z ∈ holeExteriorSites m L H_hole} → ℝ := fun z => if hz : z ∈ W then w ⟨z, hz⟩ else 0
        have hsq : ∑ z, wExt z ^ 2 = ∑ a, w a ^ 2 := by
          have h1 : ∑ z, wExt z ^ 2 = ∑ z ∈ W, wExt z ^ 2 := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by simp [wExt, hz]
          rw [h1, ← Finset.sum_coe_sort W]; exact Finset.sum_congr rfl fun a _ => by simp [wExt, a.2]
        have hquad : dotProduct wExt (holeExteriorMatrix fam h m H_hole *ᵥ wExt) = dotProduct w (AW *ᵥ w) := by
          simp only [dotProduct, Matrix.mulVec]
          have h1 : ∀ z, wExt z * ∑ z', holeExteriorMatrix fam h m H_hole z z' * wExt z' =
              if hz : z ∈ W then w ⟨z, hz⟩ * ∑ b, AW ⟨z, hz⟩ b * w b else 0 := fun z => by
            by_cases hz : z ∈ W
            · simp only [wExt, hz, ↓reduceDIte]; congr 1
              have h2 : ∑ z', holeExteriorMatrix fam h m H_hole z z' * (if hz' : z' ∈ W then w ⟨z', hz'⟩ else 0) =
                  ∑ z' ∈ W, holeExteriorMatrix fam h m H_hole z z' * (if hz' : z' ∈ W then w ⟨z', hz'⟩ else 0) := by
                symm; refine Finset.sum_subset (Finset.subset_univ _) fun z' _ hz' => by simp [hz']
              rw [h2, ← Finset.sum_coe_sort W]; exact Finset.sum_congr rfl fun b _ => by simp [AW, b.2]
            · simp [wExt, hz]
          simp_rw [h1]
          have h3 : ∑ z, (if hz : z ∈ W then w ⟨z, hz⟩ * ∑ b, AW ⟨z, hz⟩ b * w b else 0) =
              ∑ z ∈ W, (if hz : z ∈ W then w ⟨z, hz⟩ * ∑ b, AW ⟨z, hz⟩ b * w b else 0) := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by simp [hz]
          rw [h3, ← Finset.sum_coe_sort W]; exact Finset.sum_congr rfl fun a _ => by simp [a.2]
        rw [← hsq, ← hquad]; exact hsp.2.1 wExt
      have hct := combes_thomas_resolvent_decay AW hAW_herm (holePrecLowerConst L) (holePrecLowerConst_pos hL) hAW_lo
        (fun a b => torusL1Dist (m * L) a.1.1 b.1.1)
        (fun a => torusL1Dist_self (m * L) a.1.1)
        (fun a b => torusL1Dist_symm (m * L) a.1.1 b.1.1)
        (fun a b c => torusL1Dist_triangle (m * L) a.1.1 b.1.1 c.1.1)
        (holeCTRate fam) (holeCTRate_pos hL fam).le ?_ 0 le_rfl ⟨y, hy⟩ ⟨x, hx⟩
      · simpa only [zero_smul, add_zero] using hct
      · intro a
        have hfull := torusCondPrec_schur_conj_le hL fam h m a.1.1
        calc ∑ b : {z // z ∈ W}, |AW a b| * (Real.exp (holeCTRate fam * torusL1Dist (m * L) a.1.1 b.1.1) - 1)
            = ∑ b ∈ W.image Subtype.val, |torusCondPrec fam h m a.1.1 b| *
                (Real.exp (holeCTRate fam * torusL1Dist (m * L) a.1.1 b) - 1) := by
              rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h), ← Finset.sum_coe_sort W]; rfl
          _ ≤ ∑ b : TorusSite (m * L), |torusCondPrec fam h m a.1.1 b| *
                (Real.exp (holeCTRate fam * torusL1Dist (m * L) a.1.1 b) - 1) := by
              refine Finset.sum_le_univ_sum_of_nonneg fun b => mul_nonneg (abs_nonneg _) ?_
              have := Real.one_le_exp (mul_nonneg (holeCTRate_pos hL fam).le (torusL1Dist_nonneg (m * L) a.1.1 b)); linarith
          _ ≤ holePrecLowerConst L / 2 := hfull
    · simp only [hy, hx, ↓reduceDIte, abs_zero]
      have := holePrecLowerConst_pos hL; positivity
  · simp only [hy, ↓reduceDIte, abs_zero]
    have := holePrecLowerConst_pos hL; positivity

/-- Explicit uniform window-residual constant `C_win` for `hole_window_neumann_and_logdet`. -/
noncomputable def holeWinConst {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  (2 / holePrecLowerConst L) * (famKExpConst fam + Real.exp 1) *
    (2 / (1 - Real.exp (-(holeCTRate fam / 2)))) ^ 2

private lemma mem_holeExtWindow_iff (m L : ℕ) [NeZero m] [NeZero L]
    (H_hole : Finset (TorusSite (m * L))) (R_win : ℝ)
    (y x : {z // z ∈ holeExteriorSites m L H_hole}) :
    x ∈ holeExtWindow m L H_hole R_win y ↔ torusL1Dist (m * L) y.1 x.1 ≤ R_win := by
  simp [holeExtWindow]

private lemma hole_ext_tail_exp_sum_le {n : ℕ} [NeZero n]
    (E : Finset (TorusSite n)) (W : Finset {z // z ∈ E}) (α : ℝ) (hα : 0 < α) (R_win : ℝ)
    (y : {z // z ∈ E})
    (hW : ∀ x : {z // z ∈ E}, x ∉ W → R_win < torusL1Dist n y.1 x.1) :
    ∑ x : {z // z ∈ E},
      (if x ∈ W then (0 : ℝ) else Real.exp (-α * torusL1Dist n y.1 x.1)) ≤
    Real.exp (-(α / 2) * R_win) * (2 / (1 - Real.exp (-(α / 2)))) ^ 2 := by
  have hpt : ∀ x : {z // z ∈ E},
      (if x ∈ W then (0 : ℝ) else Real.exp (-α * torusL1Dist n y.1 x.1)) ≤
      Real.exp (-(α / 2) * R_win) * Real.exp (-(α / 2) * torusL1Dist n y.1 x.1) := fun x => by
    by_cases hmem : x ∈ W
    · simp only [hmem, ↓reduceIte]; exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    · simp only [hmem, ↓reduceIte]
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have h1 : (α / 2) * R_win ≤ (α / 2) * torusL1Dist n y.1 x.1 :=
        mul_le_mul_of_nonneg_left (hW x hmem).le (half_pos hα).le
      linarith only [h1]
  have h1 : ∑ x : {z // z ∈ E}, (if x ∈ W then (0 : ℝ) else Real.exp (-α * torusL1Dist n y.1 x.1)) ≤
      Real.exp (-(α / 2) * R_win) * ∑ x : {z // z ∈ E}, Real.exp (-(α / 2) * torusL1Dist n y.1 x.1) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => hpt x
  have h2 : ∑ x : {z // z ∈ E}, Real.exp (-(α / 2) * torusL1Dist n y.1 x.1) ≤
      (2 / (1 - Real.exp (-(α / 2)))) ^ 2 := by
    rw [Finset.sum_coe_sort E (fun z => Real.exp (-(α / 2) * torusL1Dist n y.1 z))]
    exact (Finset.sum_le_univ_sum_of_nonneg fun z => (Real.exp_pos _).le).trans
      (torusL1Dist_exp_sum_le n (α / 2) (half_pos hα) y.1)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)

private lemma hole_window_E_entry_le {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L)))
    (R_win : ℝ) (hR : 0 ≤ R_win)
    (y x : {z // z ∈ holeExteriorSites m L H_hole}) :
    |(holeExteriorMatrix fam h m H_hole * holeWindowApproxInv fam h m H_hole R_win - 1) y x| ≤
      if x ∈ holeExtWindow m L H_hole R_win y then 0
      else (2 / holePrecLowerConst L) * (famKExpConst fam + Real.exp 1) *
        Real.exp (-holeCTRate fam * torusL1Dist (m * L) y.1 x.1) := by
  have hα_pos : 0 < holeCTRate fam := holeCTRate_pos hL fam
  have hc_pos : 0 < holePrecLowerConst L := holePrecLowerConst_pos hL
  have hsp := holeExteriorMatrix_spectral_bounds hL fam hL_hist h m H_hole
  by_cases hmem : x ∈ holeExtWindow m L H_hole R_win y
  · simp only [hmem, ↓reduceIte]
    have hd : torusL1Dist (m * L) y.1 x.1 ≤ R_win := (mem_holeExtWindow_iff m L H_hole R_win y x).mp hmem
    have hx_in : x ∈ holeExtWindow m L H_hole R_win x := by simp [holeExtWindow, torusL1Dist_self, hR]
    have hy_in : y ∈ holeExtWindow m L H_hole R_win x := by simp [holeExtWindow, torusL1Dist_symm, hd]
    have h0 := principal_window_inv_residual_vanishes (holeExteriorMatrix fam h m H_hole) hsp.1
      (holePrecLowerConst L) hc_pos hsp.2.1 (holeExtWindow m L H_hole R_win) x y hx_in hy_in
    unfold holeWindowApproxInv
    rw [h0, abs_zero]
  · simp only [hmem, ↓reduceIte]
    have hd : ¬ torusL1Dist (m * L) y.1 x.1 ≤ R_win := mt (mem_holeExtWindow_iff m L H_hole R_win y x).mpr hmem
    have hne : y ≠ x := fun heq => hd (by rw [heq, torusL1Dist_self]; exact hR)
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, ite_eq_right_iff.mpr (fun h => absurd h hne), sub_zero]
    calc |∑ z, holeExteriorMatrix fam h m H_hole y z * holeWindowApproxInv fam h m H_hole R_win z x|
        ≤ ∑ z, |holeExteriorMatrix fam h m H_hole y z| * |holeWindowApproxInv fam h m H_hole R_win z x| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => by rw [abs_mul])
      _ ≤ ∑ z, ((2 / holePrecLowerConst L) * Real.exp (-holeCTRate fam * torusL1Dist (m * L) y.1 x.1)) *
            (|holeExteriorMatrix fam h m H_hole y z| * Real.exp (holeCTRate fam * torusL1Dist (m * L) y.1 z.1)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          have hPi := holeWindowApproxInv_decay hL fam hL_hist h m H_hole R_win z x
          have htri := torusL1Dist_triangle (m * L) y.1 z.1 x.1
          have hexp_le : Real.exp (-holeCTRate fam * torusL1Dist (m * L) z.1 x.1) ≤
              Real.exp (-holeCTRate fam * torusL1Dist (m * L) y.1 x.1) *
                Real.exp (holeCTRate fam * torusL1Dist (m * L) y.1 z.1) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith only [hα_pos, htri]
          calc |holeExteriorMatrix fam h m H_hole y z| * |holeWindowApproxInv fam h m H_hole R_win z x|
              ≤ |holeExteriorMatrix fam h m H_hole y z| *
                  ((2 / holePrecLowerConst L) * Real.exp (-holeCTRate fam * torusL1Dist (m * L) z.1 x.1)) :=
                mul_le_mul_of_nonneg_left hPi (abs_nonneg _)
            _ ≤ |holeExteriorMatrix fam h m H_hole y z| * ((2 / holePrecLowerConst L) *
                  (Real.exp (-holeCTRate fam * torusL1Dist (m * L) y.1 x.1) *
                    Real.exp (holeCTRate fam * torusL1Dist (m * L) y.1 z.1))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (div_nonneg (by norm_num) hc_pos.le)) (abs_nonneg _)
            _ = _ := by ring
      _ = ((2 / holePrecLowerConst L) * Real.exp (-holeCTRate fam * torusL1Dist (m * L) y.1 x.1)) *
            ∑ z, |holeExteriorMatrix fam h m H_hole y z| * Real.exp (holeCTRate fam * torusL1Dist (m * L) y.1 z.1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 / holePrecLowerConst L) * Real.exp (-holeCTRate fam * torusL1Dist (m * L) y.1 x.1)) *
            (famKExpConst fam + Real.exp 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (div_nonneg (by norm_num) hc_pos.le) (Real.exp_pos _).le)
          change ∑ z : {z // z ∈ holeExteriorSites m L H_hole},
              |torusCondPrec fam h m y.1 z.1| * Real.exp (holeCTRate fam * torusL1Dist (m * L) y.1 z.1) ≤ _
          rw [Finset.sum_coe_sort (holeExteriorSites m L H_hole)
            (fun z => |torusCondPrec fam h m y.1 z| * Real.exp (holeCTRate fam * torusL1Dist (m * L) y.1 z))]
          exact (Finset.sum_le_univ_sum_of_nonneg fun z => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans
            (torusCondPrec_exp_row_sum_le hL fam h m y.1)
      _ = _ := by ring

private lemma hole_window_E_row_col_le {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L)))
    (R_win : ℝ) (hR : 0 ≤ R_win) :
    (∀ y, ∑ x, |(holeExteriorMatrix fam h m H_hole * holeWindowApproxInv fam h m H_hole R_win - 1) y x| ≤
      holeWinConst fam * Real.exp (-(holeCTRate fam / 2) * R_win)) ∧
    (∀ x, ∑ y, |(holeExteriorMatrix fam h m H_hole * holeWindowApproxInv fam h m H_hole R_win - 1) y x| ≤
      holeWinConst fam * Real.exp (-(holeCTRate fam / 2) * R_win)) := by
  have hc_pos : 0 < holePrecLowerConst L := holePrecLowerConst_pos hL
  have hK_nn : 0 ≤ famKExpConst fam + Real.exp 1 := by
    have h0 : 0 ≤ famKExpConst fam := le_trans (sq_nonneg fam.C_M) (le_max_right _ _)
    linarith only [h0, Real.exp_pos 1]
  have hpref_nn : 0 ≤ (2 / holePrecLowerConst L) * (famKExpConst fam + Real.exp 1) :=
    mul_nonneg (div_nonneg (by norm_num) hc_pos.le) hK_nn
  have hsymm_win : ∀ y x : {z // z ∈ holeExteriorSites m L H_hole},
      (x ∈ holeExtWindow m L H_hole R_win y) ↔ (y ∈ holeExtWindow m L H_hole R_win x) := fun y x => by
    simp only [mem_holeExtWindow_iff, torusL1Dist_symm]
  refine ⟨fun y => ?_, fun x => ?_⟩
  · calc ∑ x, |(holeExteriorMatrix fam h m H_hole * holeWindowApproxInv fam h m H_hole R_win - 1) y x|
        ≤ ∑ x, ((2 / holePrecLowerConst L) * (famKExpConst fam + Real.exp 1)) *
            (if x ∈ holeExtWindow m L H_hole R_win y then (0 : ℝ)
             else Real.exp (-holeCTRate fam * torusL1Dist (m * L) y.1 x.1)) := by
          refine Finset.sum_le_sum fun x _ => (hole_window_E_entry_le hL fam hL_hist h m H_hole R_win hR y x).trans_eq ?_
          split_ifs <;> ring
      _ = ((2 / holePrecLowerConst L) * (famKExpConst fam + Real.exp 1)) *
            ∑ x, (if x ∈ holeExtWindow m L H_hole R_win y then (0 : ℝ)
              else Real.exp (-holeCTRate fam * torusL1Dist (m * L) y.1 x.1)) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 / holePrecLowerConst L) * (famKExpConst fam + Real.exp 1)) *
            (Real.exp (-(holeCTRate fam / 2) * R_win) * (2 / (1 - Real.exp (-(holeCTRate fam / 2)))) ^ 2) :=
          mul_le_mul_of_nonneg_left (hole_ext_tail_exp_sum_le (holeExteriorSites m L H_hole)
            (holeExtWindow m L H_hole R_win y) (holeCTRate fam) (holeCTRate_pos hL fam) R_win y
            (fun x hx => lt_of_not_ge (mt (mem_holeExtWindow_iff m L H_hole R_win y x).mpr hx))) hpref_nn
      _ = holeWinConst fam * Real.exp (-(holeCTRate fam / 2) * R_win) := by unfold holeWinConst; ring
  · calc ∑ y, |(holeExteriorMatrix fam h m H_hole * holeWindowApproxInv fam h m H_hole R_win - 1) y x|
        ≤ ∑ y, ((2 / holePrecLowerConst L) * (famKExpConst fam + Real.exp 1)) *
            (if y ∈ holeExtWindow m L H_hole R_win x then (0 : ℝ)
             else Real.exp (-holeCTRate fam * torusL1Dist (m * L) x.1 y.1)) := by
          refine Finset.sum_le_sum fun y _ => (hole_window_E_entry_le hL fam hL_hist h m H_hole R_win hR y x).trans_eq ?_
          rw [torusL1Dist_symm (m * L) y.1 x.1]
          by_cases hmem : y ∈ holeExtWindow m L H_hole R_win x
          · have hmem' := (hsymm_win y x).mpr hmem; simp only [hmem, hmem', ↓reduceIte, mul_zero]
          · have hmem' : ¬ x ∈ holeExtWindow m L H_hole R_win y := mt (hsymm_win y x).mp hmem
            simp only [hmem, hmem', ↓reduceIte]
      _ = ((2 / holePrecLowerConst L) * (famKExpConst fam + Real.exp 1)) *
            ∑ y, (if y ∈ holeExtWindow m L H_hole R_win x then (0 : ℝ)
              else Real.exp (-holeCTRate fam * torusL1Dist (m * L) x.1 y.1)) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 / holePrecLowerConst L) * (famKExpConst fam + Real.exp 1)) *
            (Real.exp (-(holeCTRate fam / 2) * R_win) * (2 / (1 - Real.exp (-(holeCTRate fam / 2)))) ^ 2) :=
          mul_le_mul_of_nonneg_left (hole_ext_tail_exp_sum_le (holeExteriorSites m L H_hole)
            (holeExtWindow m L H_hole R_win x) (holeCTRate fam) (holeCTRate_pos hL fam) R_win x
            (fun y hy => lt_of_not_ge (mt (mem_holeExtWindow_iff m L H_hole R_win x y).mpr hy))) hpref_nn
      _ = holeWinConst fam * Real.exp (-(holeCTRate fam / 2) * R_win) := by unfold holeWinConst; ring

private lemma hole_trunc_E_row_le {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L)))
    (R_win : ℝ) (y : {z // z ∈ holeExteriorSites m L H_hole}) :
    ∑ x, |(holeExteriorMatrix fam h m H_hole * holeTruncResolvent fam h m H_hole R_win - 1) y x| ≤
      holeWinConst fam * Real.exp (-(holeCTRate fam / 2) * R_win) := by
  have hα_pos : 0 < holeCTRate fam := holeCTRate_pos hL fam
  have hc_pos : 0 < holePrecLowerConst L := holePrecLowerConst_pos hL
  have hsp := holeExteriorMatrix_spectral_bounds hL fam hL_hist h m H_hole
  have hpd := pd_shift_invertible_and_bounds (holeExteriorMatrix fam h m H_hole) hsp.1
    (holePrecLowerConst L) (holePrecUpperConst fam) 0 hc_pos le_rfl hsp.2.1 hsp.2.2.1
  simp only [zero_smul, add_zero] at hpd
  have hA_mul_inv : holeExteriorMatrix fam h m H_hole * (holeExteriorMatrix fam h m H_hole)⁻¹ = 1 := hpd.2.1
  have hsymm_win : ∀ a b : {z // z ∈ holeExteriorSites m L H_hole},
      (a ∈ holeExtWindow m L H_hole R_win b) ↔ (b ∈ holeExtWindow m L H_hole R_win a) := fun a b => by
    simp only [mem_holeExtWindow_iff, torusL1Dist_symm]
  have hEs_eq : ∀ x, (holeExteriorMatrix fam h m H_hole * holeTruncResolvent fam h m H_hole R_win - 1) y x =
      ∑ z, holeExteriorMatrix fam h m H_hole y z *
        (if z ∈ holeExtWindow m L H_hole R_win x then 0 else -(holeExteriorMatrix fam h m H_hole)⁻¹ z x) := fun x => by
    have h1 : holeExteriorMatrix fam h m H_hole * holeTruncResolvent fam h m H_hole R_win - 1 =
        holeExteriorMatrix fam h m H_hole *
          (holeTruncResolvent fam h m H_hole R_win - (holeExteriorMatrix fam h m H_hole)⁻¹) := by
      rw [Matrix.mul_sub, hA_mul_inv]
    rw [h1, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1; simp only [Matrix.sub_apply, holeTruncResolvent, windowTruncMat]
    split_ifs <;> ring
  have hbound : ∑ x, |(holeExteriorMatrix fam h m H_hole * holeTruncResolvent fam h m H_hole R_win - 1) y x| ≤
      ∑ z, |holeExteriorMatrix fam h m H_hole y z| *
        ∑ x, (if x ∈ holeExtWindow m L H_hole R_win z then (0 : ℝ) else |(holeExteriorMatrix fam h m H_hole)⁻¹ z x|) := by
    calc ∑ x, |(holeExteriorMatrix fam h m H_hole * holeTruncResolvent fam h m H_hole R_win - 1) y x|
        ≤ ∑ x, ∑ z, |holeExteriorMatrix fam h m H_hole y z| *
            (if x ∈ holeExtWindow m L H_hole R_win z then (0 : ℝ) else |(holeExteriorMatrix fam h m H_hole)⁻¹ z x|) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [hEs_eq x]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
          rw [abs_mul]
          by_cases hmem : x ∈ holeExtWindow m L H_hole R_win z
          · have hmem' := (hsymm_win z x).mpr hmem; simp only [hmem, hmem', ↓reduceIte, abs_zero, mul_zero, le_rfl]
          · have hmem' : ¬ z ∈ holeExtWindow m L H_hole R_win x := mt (hsymm_win z x).mp hmem
            simp only [hmem, hmem', ↓reduceIte, abs_neg, le_rfl]
      _ = ∑ z, ∑ x, |holeExteriorMatrix fam h m H_hole y z| *
            (if x ∈ holeExtWindow m L H_hole R_win z then (0 : ℝ) else |(holeExteriorMatrix fam h m H_hole)⁻¹ z x|) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
  have hinner : ∀ z, ∑ x, (if x ∈ holeExtWindow m L H_hole R_win z then (0 : ℝ) else |(holeExteriorMatrix fam h m H_hole)⁻¹ z x|) ≤
      (2 / holePrecLowerConst L) * Real.exp (-(holeCTRate fam / 2) * R_win) *
        (2 / (1 - Real.exp (-(holeCTRate fam / 2)))) ^ 2 := fun z => by
    calc ∑ x, (if x ∈ holeExtWindow m L H_hole R_win z then (0 : ℝ) else |(holeExteriorMatrix fam h m H_hole)⁻¹ z x|)
        ≤ ∑ x, (2 / holePrecLowerConst L) *
            (if x ∈ holeExtWindow m L H_hole R_win z then (0 : ℝ)
             else Real.exp (-holeCTRate fam * torusL1Dist (m * L) z.1 x.1)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs
          · simp
          · have hct := hole_exterior_combes_thomas_decay hL fam hL_hist h m H_hole 0 le_rfl z x
            simpa only [zero_smul, add_zero] using hct
      _ = (2 / holePrecLowerConst L) *
            ∑ x, (if x ∈ holeExtWindow m L H_hole R_win z then (0 : ℝ)
              else Real.exp (-holeCTRate fam * torusL1Dist (m * L) z.1 x.1)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / holePrecLowerConst L) *
            (Real.exp (-(holeCTRate fam / 2) * R_win) * (2 / (1 - Real.exp (-(holeCTRate fam / 2)))) ^ 2) :=
          mul_le_mul_of_nonneg_left (hole_ext_tail_exp_sum_le (holeExteriorSites m L H_hole)
            (holeExtWindow m L H_hole R_win z) (holeCTRate fam) hα_pos R_win z
            (fun x hx => lt_of_not_ge (mt (mem_holeExtWindow_iff m L H_hole R_win z x).mpr hx))) (div_nonneg (by norm_num) hc_pos.le)
      _ = _ := by ring
  have hA_row : ∑ z, |holeExteriorMatrix fam h m H_hole y z| ≤ famKExpConst fam + Real.exp 1 := by
    have h1 : ∑ z, |holeExteriorMatrix fam h m H_hole y z| ≤
        ∑ z, |holeExteriorMatrix fam h m H_hole y z| * Real.exp (holeCTRate fam * torusL1Dist (m * L) y.1 z.1) :=
      Finset.sum_le_sum fun z _ => by
        have he1 := Real.one_le_exp (mul_nonneg hα_pos.le (torusL1Dist_nonneg (m * L) y.1 z.1))
        nlinarith only [he1, abs_nonneg (holeExteriorMatrix fam h m H_hole y z)]
    refine h1.trans ?_
    change ∑ z : {z // z ∈ holeExteriorSites m L H_hole},
        |torusCondPrec fam h m y.1 z.1| * Real.exp (holeCTRate fam * torusL1Dist (m * L) y.1 z.1) ≤ _
    rw [Finset.sum_coe_sort (holeExteriorSites m L H_hole)
      (fun z => |torusCondPrec fam h m y.1 z| * Real.exp (holeCTRate fam * torusL1Dist (m * L) y.1 z))]
    exact (Finset.sum_le_univ_sum_of_nonneg fun z => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans
      (torusCondPrec_exp_row_sum_le hL fam h m y.1)
  have hr_nn : 0 ≤ (2 / holePrecLowerConst L) * Real.exp (-(holeCTRate fam / 2) * R_win) *
      (2 / (1 - Real.exp (-(holeCTRate fam / 2)))) ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hc_pos.le) (Real.exp_pos _).le) (sq_nonneg _)
  calc ∑ x, |(holeExteriorMatrix fam h m H_hole * holeTruncResolvent fam h m H_hole R_win - 1) y x|
      ≤ ∑ z, |holeExteriorMatrix fam h m H_hole y z| *
          ((2 / holePrecLowerConst L) * Real.exp (-(holeCTRate fam / 2) * R_win) *
            (2 / (1 - Real.exp (-(holeCTRate fam / 2)))) ^ 2) :=
        hbound.trans (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hinner z) (abs_nonneg _))
    _ = (∑ z, |holeExteriorMatrix fam h m H_hole y z|) *
          ((2 / holePrecLowerConst L) * Real.exp (-(holeCTRate fam / 2) * R_win) *
            (2 / (1 - Real.exp (-(holeCTRate fam / 2)))) ^ 2) := (Finset.sum_mul _ _ _).symm
    _ ≤ (famKExpConst fam + Real.exp 1) *
          ((2 / holePrecLowerConst L) * Real.exp (-(holeCTRate fam / 2) * R_win) *
            (2 / (1 - Real.exp (-(holeCTRate fam / 2)))) ^ 2) := mul_le_mul_of_nonneg_right hA_row hr_nn
    _ = holeWinConst fam * Real.exp (-(holeCTRate fam / 2) * R_win) := by unfold holeWinConst; ring

/-- **Hole-Exterior Window Residual, Exact Neumann Chain & Non-Hermitian Log-Det Trace Expansion (`[SharpO4 §5.3]`):**
for every `R_win ≥ 0`, with `ρ_win := holeWinConst fam * exp(-(holeCTRate fam / 2) * R_win)`:
1. The localized principal-window residual `E_win = A_ext * Pi_ext - 1` has both row and column
   `ℓ¹` sums bounded by `ρ_win`.
2. The symmetric truncated resolvent `C_s = holeTruncResolvent fam h m H_hole R_win` has
   residual `E_s = A_ext * C_s - 1` row sums bounded by `ρ_win`.
3. Whenever `ρ_win < 1`, `A_ext⁻¹` obeys the finite Neumann inverse bound, `0 < (1 + E_s).det`,
   `Real.log (1 + E_s).det` obeys the trace expansion with `|E_ext| * ρ_win^{R+1} / ((R+1)(1-ρ_win))`
   remainder, and tensoring with `I_d` multiplies `log det` by exact tangent multiplicity `d`! -/
public theorem hole_window_neumann_and_logdet {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L)))
    (R_win : ℝ) (hR : 0 ≤ R_win) :
    let ρ_win := holeWinConst fam * Real.exp (-(holeCTRate fam / 2) * R_win)
    let A_ext := holeExteriorMatrix fam h m H_hole
    let Pi_ext := holeWindowApproxInv fam h m H_hole R_win
    let E_win := A_ext * Pi_ext - 1
    let C_s := holeTruncResolvent fam h m H_hole R_win
    let E_s := A_ext * C_s - 1
    (∀ y, ∑ x, |E_win y x| ≤ ρ_win) ∧
    (∀ x, ∑ y, |E_win y x| ≤ ρ_win) ∧
    (∀ y, ∑ x, |E_s y x| ≤ ρ_win) ∧
    (ρ_win < 1 → ∀ (R d : ℕ),
      letI := Matrix.linftyOpNormedRing (n := {z // z ∈ holeExteriorSites m L H_hole}) (α := ℝ)
      ‖A_ext⁻¹ - ∑ r ∈ Finset.range R, (-E_winᵀ) ^ r * Pi_extᵀ‖ ≤
        ‖E_winᵀ‖ ^ R * ‖Pi_extᵀ‖ / (1 - ‖E_winᵀ‖) ∧
      0 < (1 + E_s).det ∧
      |Real.log (1 + E_s).det -
          (∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ (r + 1) * (E_s ^ r).trace / (r : ℝ))| ≤
        (Fintype.card {z // z ∈ holeExteriorSites m L H_hole} : ℝ) * ρ_win ^ (R + 1) / (((R : ℝ) + 1) * (1 - ρ_win)) ∧
      Real.log (tensorIdMat (1 + E_s) d).det = (d : ℝ) * Real.log (1 + E_s).det) := by
  intro ρ_win A_ext Pi_ext E_win C_s E_s
  have hc_pos : 0 < holePrecLowerConst L := holePrecLowerConst_pos hL
  have hsp := holeExteriorMatrix_spectral_bounds hL fam hL_hist h m H_hole
  have hpd := pd_shift_invertible_and_bounds A_ext hsp.1 (holePrecLowerConst L) (holePrecUpperConst fam)
    0 hc_pos le_rfl hsp.2.1 hsp.2.2.1
  simp only [zero_smul, add_zero] at hpd
  have hA_mul_inv : A_ext * A_ext⁻¹ = 1 := hpd.2.1
  have hAinv_herm : A_ext⁻¹.IsHermitian := hpd.2.2.2.1
  obtain ⟨hrow_win, hcol_win⟩ := hole_window_E_row_col_le hL fam hL_hist h m H_hole R_win hR
  have hrow_Cs : ∀ y, ∑ x, |E_s y x| ≤ ρ_win := fun y =>
    hole_trunc_E_row_le hL fam hL_hist h m H_hole R_win y
  refine ⟨hrow_win, hcol_win, hrow_Cs, fun hρ_lt R d => ?_⟩
  let _ : NormedRing (Matrix {z // z ∈ holeExteriorSites m L H_hole} {z // z ∈ holeExteriorSites m L H_hole} ℝ) :=
    Matrix.linftyOpNormedRing (n := {z // z ∈ holeExteriorSites m L H_hole}) (α := ℝ)
  have hEwinT_norm : ‖E_winᵀ‖ ≤ ρ_win := by
    have hdef : ‖E_winᵀ‖ = ((Finset.univ.sup fun x => ∑ y, ‖E_winᵀ x y‖₊ : NNReal) : ℝ) :=
      @Matrix.linfty_opNorm_def _ _ _ _ _ _ E_winᵀ
    rw [hdef]
    have hρ_nn : 0 ≤ ρ_win := by
      dsimp only [ρ_win, holeWinConst]
      have hK_nn : 0 ≤ famKExpConst fam + Real.exp 1 := by
        have h0 : 0 ≤ famKExpConst fam := le_trans (sq_nonneg fam.C_M) (le_max_right _ _)
        linarith only [h0, Real.exp_pos 1]
      exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hc_pos.le) hK_nn) (sq_nonneg _)) (Real.exp_pos _).le
    rw [← NNReal.coe_mk ρ_win hρ_nn, NNReal.coe_le_coe]
    refine Finset.sup_le fun x _ => ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_mk]
    push_cast
    simpa only [Real.norm_eq_abs, Matrix.transpose_apply] using hcol_win x
  have hEwinT_lt : ‖E_winᵀ‖ < 1 := lt_of_le_of_lt hEwinT_norm hρ_lt
  have hA_T : A_extᵀ = A_ext := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsp.1
  have hEq_neu : (1 + E_winᵀ) * A_ext⁻¹ = Pi_extᵀ := by
    have h1 : 1 + E_winᵀ = Pi_extᵀ * A_ext := by
      dsimp only [E_win]
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one, hA_T]
      abel
    rw [h1, Matrix.mul_assoc, hA_mul_inv, Matrix.mul_one]
  have hneu := (neumann_inverse_remainder_bound Pi_extᵀ E_winᵀ A_ext⁻¹ hEq_neu hEwinT_lt R).2
  have hCs_herm : C_s.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a b
    simp only [Matrix.transpose_apply, C_s, holeTruncResolvent, windowTruncMat, holeExtWindow,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rw [torusL1Dist_symm (m * L) a.1 b.1]
    have hT : (A_ext⁻¹)ᵀ = A_ext⁻¹ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hAinv_herm
    split_ifs
    · exact congrFun (congrFun hT a) b
    · rfl
  have hlogdet := log_det_one_add_nonhermitian_of_pd_factor A_ext C_s hsp.1 hCs_herm
    (holePrecLowerConst L) hc_pos hsp.2.1 ρ_win hρ_lt hrow_Cs R
  have htens0 := (tensor_Id_det_and_log_det (1 + E_s) d).2
  have htens : Real.log (tensorIdMat (1 + E_s) d).det = (d : ℝ) * Real.log (1 + E_s).det := by
    linarith only [htens0]
  exact ⟨hneu, hlogdet.1, hlogdet.2, htens⟩

/-! ### 6. Frozen-Angle Left-Translated Exponential Haar Charts & Large-Gradient Reserve -/

/-- **Frozen-Angle Left-Translated Exponential Haar Chart (`[SharpO4 §5.2]`):**
for EVERY eligible group model `M` with orthonormal tangent basis `T` and EVERY frozen anchor
`g₀ : M.G`, the left-translated local exponential chart `y ↦ g₀ * expMap y` on `Metric.ball 0 r₀`
maps `M.haarProb.restrict (g₀ • W₀)` to the exact same positive, EVEN-Jacobian (`J(-y) = J(y)`)
density `(volume.restrict (Metric.ball 0 r₀)).withDensity (c₀ * det dexp(y))`! -/
public theorem frozen_angle_left_haar_chart (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T)) :
    ∃ (r₀ : ℝ) (_ : 0 < r₀) (W₀ : Set M.G) (_ : IsOpen W₀) (_ : (1 : M.G) ∈ W₀)
      (ψ : M.G → (Fin M.dim → ℝ)) (expMap : (Fin M.dim → ℝ) → M.G)
      (c₀ : ℝ) (_ : 0 < c₀),
      Measurable ψ ∧ Continuous expMap ∧
      (∀ y, M.ρ (expMap y) = NormedSpace.exp (∑ a : Fin M.dim, (y a : ℂ) • T a)) ∧
      (∀ y : Fin M.dim → ℝ,
        (dexpBasisMat T (∑ a : Fin M.dim, ((-y a) : ℂ) • T a) 1).det =
        (dexpBasisMat T (∑ a : Fin M.dim, (y a : ℂ) • T a) 1).det) ∧
      (∀ g₀ : M.G,
        let Wg : Set M.G := (fun g => g₀ * g) '' W₀
        let ψg : M.G → (Fin M.dim → ℝ) := fun g => ψ (g₀⁻¹ * g)
        IsOpen Wg ∧ g₀ ∈ Wg ∧
        (∀ g ∈ Wg, g₀ * expMap (ψg g) = g) ∧
        (∀ y ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀, g₀ * expMap y ∈ Wg ∧ ψg (g₀ * expMap y) = y) ∧
        Measure.map ψg (M.haarProb.restrict Wg) =
          (volume.restrict (Metric.ball (0 : Fin M.dim → ℝ) r₀)).withDensity
            (fun y => ENNReal.ofReal (c₀ *
              max 0 ((dexpBasisMat T (∑ a : Fin M.dim, (y a : ℂ) • T a) 1).det)))) := by
  obtain ⟨r₀, hr₀, W₀, hW₀_open, h1_W₀, ψ, expMap, c₀, hc₀,
    hψ_meas, _hψ_cont, hexp_cont, _hψ1, hexp0, hρ_exp, _hmaps1, hmaps2, hleft_inv, hright_inv,
    _hdet_pos, hmap_eq⟩ := exists_local_exp_haar_chart M T hskew horth hexp hspan hclosed
  refine ⟨r₀, hr₀, W₀, hW₀_open, h1_W₀, ψ, expMap, c₀, hc₀, hψ_meas, hexp_cont, hρ_exp, ?_, ?_⟩
  · intro y
    have hX_mem : (∑ a : Fin M.dim, (y a : ℂ) • T a) ∈ Submodule.span ℝ (Set.range T) :=
      Submodule.sum_mem _ fun a _ => by
        have hsm : ((y a : ℝ) : ℂ) • T a = (y a : ℝ) • T a := rfl
        rw [hsm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    have hneg : (∑ a : Fin M.dim, ((-y a) : ℂ) • T a) = -(∑ a : Fin M.dim, (y a : ℂ) • T a) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ => by simp [neg_smul]
    rw [hneg]
    exact dexpBasisMat_det_neg M T hskew _ hX_mem 1
  · intro g₀ Wg ψg
    have hWg_pre : Wg = (fun g => g₀⁻¹ * g) ⁻¹' W₀ := by
      ext g; simp only [Wg, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨h, hh, rfl⟩; simpa using hh
      · intro hg; exact ⟨g₀⁻¹ * g, hg, by simp⟩
    have hWg_open : IsOpen Wg := by
      rw [hWg_pre]; exact hW₀_open.preimage (continuous_const.mul continuous_id)
    have hg₀_in : g₀ ∈ Wg := ⟨1, h1_W₀, mul_one g₀⟩
    have hlinv : ∀ g ∈ Wg, g₀ * expMap (ψg g) = g := by
      rintro g ⟨h, hh, rfl⟩
      dsimp only [ψg]; rw [inv_mul_cancel_left, hleft_inv h hh]
    have hrinv : ∀ y ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀, g₀ * expMap y ∈ Wg ∧ ψg (g₀ * expMap y) = y := by
      intro y hy
      refine ⟨⟨expMap y, hmaps2 hy, rfl⟩, ?_⟩
      dsimp only [ψg]; rw [inv_mul_cancel_left, hright_inv y hy]
    have hpush : Measure.map ψg (M.haarProb.restrict Wg) = Measure.map ψ (M.haarProb.restrict W₀) := by
      have hmul_meas : Measurable (fun g : M.G => g₀⁻¹ * g) := (continuous_const.mul continuous_id).measurable
      have hmul_pres : MeasurePreserving (fun g : M.G => g₀⁻¹ * g) M.haarProb M.haarProb :=
        MeasureTheory.measurePreserving_mul_left M.haarProb g₀⁻¹
      have hcomp : ψg = ψ ∘ (fun g : M.G => g₀⁻¹ * g) := rfl
      rw [hcomp, ← Measure.map_map hψ_meas hmul_meas]
      congr 1
      have hres : Measure.map (fun g : M.G => g₀⁻¹ * g) (M.haarProb.restrict Wg) =
          (Measure.map (fun g : M.G => g₀⁻¹ * g) M.haarProb).restrict W₀ := by
        rw [hWg_pre]
        exact (Measure.restrict_map hmul_meas hW₀_open.measurableSet).symm
      rw [hres, hmul_pres.map_eq]
    rw [hpush, hmap_eq]
    exact ⟨hWg_open, hg₀_in, hlinv, hrinv, rfl⟩

/-- **Large-Gradient Capped-Chord Reserve (`[SharpO4 §5.2]`):**
if `B_bad : Finset (TorusBond n)` is ANY collection of bad torus bonds with `t ≤ torusBondChord M n U e`
for every `e ∈ B_bad` (`0 ≤ t`), then the torus capped-chord energy obeys
`(B_bad.card : ℝ) * t ^ 2 ≤ torusCappedChordSum M t U`! -/
public theorem torusCappedChordSum_ge_bad_bonds_mul_sq (M : PCMGroupRep) {n : ℕ} [NeZero n]
    (t : ℝ) (ht : 0 ≤ t) (U : TorusConfig M n) (B_bad : Finset (TorusBond n))
    (hbad : ∀ e ∈ B_bad, t ≤ torusBondChord M n U e) :
    (B_bad.card : ℝ) * t ^ 2 ≤ torusCappedChordSum M t U := by
  have hsum_bonds : torusCappedChordSum M t U =
      ∑ e : TorusBond n, min (torusBondChord M n U e ^ 2) (t * torusBondChord M n U e) := by
    rw [show (∑ e : TorusBond n, min (torusBondChord M n U e ^ 2) (t * torusBondChord M n U e)) =
        ∑ x : TorusSite n, ∑ b : Bool, min (torusBondChord M n U (x, b) ^ 2) (t * torusBondChord M n U (x, b)) from
      Fintype.sum_prod_type _]
    unfold torusCappedChordSum
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_bool, add_comm]
    simp [torusBondChord]
  rw [hsum_bonds]
  have hnn : ∀ e : TorusBond n, 0 ≤ min (torusBondChord M n U e ^ 2) (t * torusBondChord M n U e) := fun e => by
    have hch : 0 ≤ torusBondChord M n U e := by
      unfold torusBondChord torusEdgeChord PCMGroupRep.chordDist; exact Real.sqrt_nonneg _
    exact le_min (sq_nonneg _) (mul_nonneg ht hch)
  calc (B_bad.card : ℝ) * t ^ 2
      = ∑ _e ∈ B_bad, t ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ B_bad, min (torusBondChord M n U e ^ 2) (t * torusBondChord M n U e) := by
        refine Finset.sum_le_sum fun e he => ?_
        have hte := hbad e he
        refine le_min ?_ ?_
        · exact pow_le_pow_left₀ ht hte 2
        · rw [sq]; exact mul_le_mul_of_nonneg_left hte ht
    _ ≤ ∑ e : TorusBond n, min (torusBondChord M n U e ^ 2) (t * torusBondChord M n U e) :=
        Finset.sum_le_univ_sum_of_nonneg hnn

end PCMMassGap

