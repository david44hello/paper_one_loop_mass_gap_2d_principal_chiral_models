-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitInvP30B
public import PCMMassGap.Proofs.SectionThreeCommon30B
import Mathlib

/-!
# Section 3, the canonical orbit: the coefficient `α_h`, definitions

The second order of the anchored logarithm is `P₂(Y) = ((kFam L (planeCov fam h) V 2).ev Y).1`. Its quartic part and the
quartic list `V4_bulk` of Section 4 use different anchors. Only their sums over all anchors of a torus are comparable, so
the statements about quartic lists are statements about these sums, on every torus and without errors.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Parts, fields, lists -/

/-- The monomials of degree `n` of a family. -/
def alpPart {Λ : Type} (n : ℕ) (P : Fam Λ) : Fam Λ :=
  ⟨{i : P.ι // (P.m i).length = n}, fun i => P.a i.1, fun i => P.m i.1⟩

/-- A field on a torus, seen from the site `O` and unfolded. -/
def alpSee {d m : ℕ} (Y : TorusSite m → Fin d → ℝ) (O : TorusSite m) (y : CLeg d) : ℝ :=
  Y (O + projTorus m y.1) y.2

/-- The affine field with the slopes `A₁`, `A₂`. -/
def alpAff {d : ℕ} (A₁ A₂ : Fin d → ℝ) (y : CLeg d) : ℝ := (y.1.1 : ℝ) * A₁ y.2 + (y.1.2 : ℝ) * A₂ y.2

/-- A scalar field in the color `a`. -/
def alpMono {d n : ℕ} (f : TorusSite n → ℝ) (a : Fin d) (x : TorusSite n) (b : Fin d) : ℝ := if b = a then f x else 0

/-- Leading value of a list of degree four at the anchor `0`: each relative coordinate is replaced by its linear part. -/
noncomputable def alpQuart {M : PCMGroupRep} {σ : ℝ} (c : ColorList M 4 σ) (Y : CLeg M.dim → ℝ) : ℝ :=
  ∑' p : (Fin 4 → Fin M.dim) × (Fin 4 → LatticeSite), c.coeff p * ∏ i, (Y (p.2 i, p.1 i) - Y (0, p.1 i))

/-- On every torus the leading values of the list, summed over all anchors, agree with those of the quartic list
`V4_bulk` of history `h`. -/
def AlpSame {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) {σ : ℝ} (c : ColorList M 4 σ) : Prop :=
  ∀ (n : ℕ) [NeZero n] (X : TorusSite n → Fin M.dim → ℝ),
    ∑ O : TorusSite n, alpQuart c (alpSee X O) = evalTorusQuart n (liftColorQuart T (V4_bulk hL fam h)) X

/-- At depth `0` both lists are zero. -/
lemma alpSame_zero {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (σ : ℝ) :
    AlpSame T hL fam 0 (CanonLists.zero M σ).P4 := by
  intro n _ X
  have h1 : ∀ p, (CanonLists.zero M σ).P4.coeff p = 0 := fun _ => rfl
  have h2 : ∀ a r, (liftColorQuart T (V4_bulk hL fam 0) a).coeff r = 0 := fun a r => mul_zero _
  unfold alpQuart evalTorusQuart
  simp only [h1, h2, zero_mul, tsum_zero, Finset.sum_const_zero]

/-! ### 2. The step as one integral -/

section Step

variable {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {L : ℕ} [NeZero L]
  (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L)

/-- The interpolated field `P_h Y`. -/
noncomputable def alpPred (h n : ℕ) [NeZero n] {d : ℕ} (Y : TorusSite n → Fin d → ℝ) (x : TorusSite (n * L))
    (a : Fin d) : ℝ := ∑ y, torusP fam h n x y * Y y a

/-- The exponent `Z · C_h⁻¹ Z / 2` of the fluctuation. -/
noncomputable def alpGauss (h n : ℕ) [NeZero n] {d : ℕ} (Z : TorusSite (n * L) → Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, ∑ x, ∑ y, torusCondPrec fam h n x y * (Z x a * Z y a)

/-- The kinetic energy `E_h` in terms of `K_h`. -/
noncomputable def alpKin (h n : ℕ) [NeZero n] (q : TorusConfig M n) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, ∑ y, torusK fam h n x y * frobInner (M.ρ (q x)) (M.ρ (q y))

/-- Input energy plus observation minus output energy. -/
noncomputable def alpAction (h n : ℕ) [NeZero n] (W : TorusConfig M n) (q : TorusConfig M (n * L)) : ℝ :=
  alpKin fam h (n * L) q +
    (1 / 2 : ℝ) * ∑ y, M.chordDist (W y) (spec.proj (blockMatrixMean M spec (readTorusBlock n L y q))) ^ 2 -
    alpKin fam (h + 1) n W

/-- The second order of the total action in the chart `q = exp(g X)`: the quartic and the Haar term of the step,
the old quartic list and the old quadratic packets. -/
noncomputable def alpAct {σ : ℝ} (h : ℕ) (l : CanonLists M σ) (n : ℕ) [NeZero n] (Y : TorusSite n → Fin M.dim → ℝ)
    (X : TorusSite (n * L) → Fin M.dim → ℝ) : ℝ :=
  stepSchurDelta M fam n (h + 1) 0 (fun y => colMat T (Y y)) (fun x => colMat T (X x)) +
    ∑ x : TorusSite (n * L), alpQuart l.P4 (alpSee X x) + ∑ a, evalTorusQuadComp (n * L) l.I2 fun x => X x a

/-- The mean of the second order over the fluctuation around the interpolated field. -/
noncomputable def alpMean {σ : ℝ} (h : ℕ) (l : CanonLists M σ) (n : ℕ) [NeZero n]
    (Y : TorusSite n → Fin M.dim → ℝ) : ℝ :=
  ∫ Z, alpAct T fam h l n Y (fun x a => alpPred fam h n Y x a + Z (x, a)) ∂((fullModel T fam spec h l).law n)

end Step

end PCMMassGap
