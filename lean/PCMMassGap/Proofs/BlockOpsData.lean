-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsUnif

/-!
# Block operators, part 4: the objects of `[SharpO4, Section 4]` in the kernel ring

`PrecData prof K π`: the precisions `K_h` and the conditional means (Lemma 4.1). `LiftData K b β w`: an edge operator `b_h` with
`K_h = d* b_h d` and its inverse `β_h` (Lemma A.1). Families depend on the block size `L` and the depth `h`. Statements hold for all large `L`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

/-- The symbol of a kernel at a real momentum. -/
noncomputable def sym (f : BKer) (p : ℝ × ℝ) : ℂ :=
  ∑' x : LatticeSite, (f x : ℂ) * Complex.exp (Complex.I * ((p.1 * x.1 + p.2 * x.2 : ℝ) : ℂ))

/-- The symbol `D(p) = ∑ |exp (i p_k) - 1| ^ 2` of the nearest neighbor precision. -/
noncomputable def lapR (p : ℝ × ℝ) : ℝ := (2 - 2 * Real.cos p.1) + (2 - 2 * Real.cos p.2)

/-- The block average as a kernel: `Q (w, x) = bk (x - L w)`. -/
noncomputable def bk (prof : SmoothL5Profile1D) (L : ℕ) : BKer where
  val x := blockAvgKernel prof L 0 x
  summ := by
    refine summable_of_ne_finset_zero (s := Finset.Ico (0 : ℤ) L ×ˢ Finset.Ico (0 : ℤ) L) fun x hx => ?_
    rw [abs_eq_zero]
    simp only [blockAvgKernel, Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add]
    refine ite_eq_right fun h => hx ?_
    simp only [Finset.mem_product, Finset.mem_Ico]
    tauto

/-- The gradient `d` as a column. -/
noncomputable def Dm : Matrix (Fin 2) (Fin 1) BKer := Matrix.of fun i _ => dd i

/-- The curl `c = (-d₂, d₁)` as a row. -/
noncomputable def Cm : Matrix (Fin 1) (Fin 2) BKer := Matrix.of fun _ j => if j = 0 then -dd 1 else dd 0

lemma Cm_mul_Dm : Cm * Dm = 0 := by
  ext1 i j
  simp [Matrix.mul_apply, Fin.sum_univ_two, Cm, Dm]; ring

/-- **The precisions and the conditional means of all depths** (`[SharpO4, Lemma 4.1]`): the starting value, the symmetries, the uniform
exponential moments with history, the lower bound and the expansion at zero momentum, the two operator identities, the bounds `(4.3)`,
and the reproduction of constants and affine functions. -/
structure PrecData (prof : SmoothL5Profile1D) (K π : ℕ → ℕ → BKer) : Prop where
  K_zero : ∀ L, K L 0 = lap
  K_star : ∀ᶠ L in atTop, ∀ h, star (K L h) = K L h
  K_even : ∀ᶠ L in atTop, ∀ h (x : LatticeSite), K L h (-x.1, x.2) = K L h x
  K_ub : UB K
  K_lower : ∃ c > 0, ∀ᶠ L in atTop, ∀ h p, c * lapR p ≤ (sym (K L h) p).re
  K_near : ∃ C, ∀ᶠ L in atTop, ∀ h p, ‖sym (K L h) p - (lapR p : ℂ)‖ ≤ C * lapR p ^ 2
  K_pi : ∀ᶠ L in atTop, ∀ h, K L h * π L h = star (bk prof L) * up L (K L (h + 1))
  Q_pi : ∀ᶠ L in atTop, ∀ h, 1 - dn L (bk prof L * π L h) = K L (h + 1)
  pi_us : US 3 0 π
  pi_one : ∀ᶠ L in atTop, ∀ h (x : LatticeSite), ∑' y, π L h (pos L y - x) = 1
  pi_aff1 : ∀ᶠ L in atTop, ∀ h (x : LatticeSite),
    ∑' y : LatticeSite, π L h (pos L y - x) * ((L : ℝ) * (y.1 : ℝ) + blockCenterOffset L) = x.1
  pi_aff2 : ∀ᶠ L in atTop, ∀ h (x : LatticeSite),
    ∑' y : LatticeSite, π L h (pos L y - x) * ((L : ℝ) * (y.2 : ℝ) + blockCenterOffset L) = x.2

/-- **An edge operator with its inverse** (`[SharpO4, Lemma A.1]`): `K_h = d* b_h d`, and the current `b_h d` has the components
`w_i d_i`. -/
structure LiftData (K : ℕ → ℕ → BKer) (b β : ℕ → ℕ → Matrix (Fin 2) (Fin 2) BKer) (w : ℕ → ℕ → Fin 2 → BKer) : Prop where
  b_ub : ∀ i j, UB fun L h => b L h i j
  β_ub : ∀ i j, UB fun L h => β L h i j
  w_ub : ∀ i, UB fun L h => w L h i
  b_zero : ∀ L, b L 0 = 1
  β_zero : ∀ L, β L 0 = 1
  b_herm : ∀ᶠ L in atTop, ∀ h, (b L h)ᴴ = b L h
  β_herm : ∀ᶠ L in atTop, ∀ h, (β L h)ᴴ = β L h
  b_mul : ∀ᶠ L in atTop, ∀ h, b L h * β L h = 1
  β_mul : ∀ᶠ L in atTop, ∀ h, β L h * b L h = 1
  b_d : ∀ᶠ L in atTop, ∀ h i, (b L h * Dm) i 0 = w L h i * dd i
  div : ∀ᶠ L in atTop, ∀ h, Dmᴴ * (b L h * Dm) = K L h • (1 : Matrix (Fin 1) (Fin 1) BKer)
  b_tr : ∃ c > 0, ∀ᶠ L in atTop, ∀ h p, c ≤ (sym (b L h 0 0 + b L h 1 1) p).re
  b_det : ∃ c > 0, ∀ᶠ L in atTop, ∀ h p, c ≤ (sym (b L h 0 0 * b L h 1 1 - b L h 0 1 * b L h 1 0) p).re

/-- The constant of the curl term: zero at depth zero. -/
noncomputable def lamAt (lam : ℝ) (h : ℕ) : BKer := cst (if h = 0 then 0 else lam)

/-- The inverse of the edge operator with the curl term added, `β + λ β c* c β`. -/
noncomputable def drs (lam : ℝ) (β : ℕ → ℕ → Matrix (Fin 2) (Fin 2) BKer) (L h : ℕ) : Matrix (Fin 2) (Fin 2) BKer :=
  β L h + lamAt lam h • (β L h * Cmᴴ * (Cm * β L h))

/-- **The edge operator with the curl term** (`[SharpO4, p. 37]`): `b̃` is the inverse of `β + λ β c* c β`, it is the identity at depth zero, and
`b̃ - c₀` has the square root `ℓ`. -/
structure DressData (lam c0 : ℝ) (β bt ell : ℕ → ℕ → Matrix (Fin 2) (Fin 2) BKer) : Prop where
  hc0 : 0 < c0
  hc1 : c0 < 1
  bt_ub : ∀ i j, UB fun L h => bt L h i j
  ell_ub : ∀ i j, UB fun L h => ell L h i j
  bt_mul : ∀ᶠ L in atTop, ∀ h, bt L h * drs lam β L h = 1
  mul_bt : ∀ᶠ L in atTop, ∀ h, drs lam β L h * bt L h = 1
  ell_zero : ∀ L, ell L 0 = cst (Real.sqrt (1 - c0)) • (1 : Matrix (Fin 2) (Fin 2) BKer)
  ell_sq : ∀ᶠ L in atTop, ∀ h, (ell L h)ᴴ * ell L h = bt L h - cst c0 • (1 : Matrix (Fin 2) (Fin 2) BKer)

/-- **The map `T` from coarse to fine edges** (`[SharpO4, (4.11)]`): `T* d = d' Q` and `T b' d' = b d P`. -/
structure InterData (prof : SmoothL5Profile1D) (π : ℕ → ℕ → BKer) (b τ : ℕ → ℕ → Matrix (Fin 2) (Fin 2) BKer) : Prop where
  τ_us : ∀ i j, US 2 1 fun L h => τ L h i j
  d_τ : ∀ᶠ L in atTop, ∀ h, Dmᴴ * τ L h = star (bk prof L) • (Dmᴴ).map (up L)
  τ_d : ∀ᶠ L in atTop, ∀ h, τ L h * (b L (h + 1) * Dm).map (up L) = π L h • (b L h * Dm)

/-- **The defect of the block transformation** (`[SharpO4, pp. 37, 38]`), factored through the curl on both sides. -/
structure DefectData (β τ : ℕ → ℕ → Matrix (Fin 2) (Fin 2) BKer) (z η : ℕ → ℕ → BKer) : Prop where
  z_us : US 0 2 z
  η_ub : UB η
  η_star : ∀ᶠ L in atTop, ∀ h, star (η L h) = η L h
  curl : ∀ᶠ L in atTop, ∀ h, Cm * (β L h * τ L h) = z L h • (Cm * β L (h + 1)).map (up L)
  defect : ∀ᶠ L in atTop, ∀ h, β L (h + 1) - ((τ L h)ᴴ * (β L h * τ L h)).map (dn L) - Dm * Dmᴴ =
    η L h • (β L (h + 1) * Cmᴴ * (Cm * β L (h + 1)))

end BKer

end PCMMassGap
