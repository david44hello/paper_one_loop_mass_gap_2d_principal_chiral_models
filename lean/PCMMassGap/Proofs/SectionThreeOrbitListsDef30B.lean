-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitInvP30B
import Mathlib

/-!
# Section 3, the canonical orbit: lists of a polynomial functional

`v1.tex` lines 1190-1203. A polynomial `P` of the coarse field, invariant under the adjoint action and under the square group, is
written with the coefficient lists of `CanonLists`.

* `lst_coef P x`: the symmetrized coefficient of `Y (x 0) ⋯ Y (x (n - 1))`. It is a finite combination of values of `P` at fields with
  at most `n` letters, so it depends on `P` only and is linear in `P`. It is set to zero if a letter sits at the origin.
* `lst_color M n σ P`, `lst_quad M σ P`: the coefficients as lists. `lst_aff P`: affine trace of the quadratic part.
* `lst_pack M σ K P`: the quadratic part of `P` without `lst_aff P` times the quadratic part of `K`.
* `LstFld Y`: the field is bounded and vanishes at the origin. `LstRep D A ρ B P P'`: the pair of functionals is given on these fields by
  one family with norm at most `B` in the pair norm and with degrees in `D`. `LstInv T P`: `P` is invariant.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

variable {d : ℕ}

/-- Weights of the central difference with the nodes `-3, …, 3`. It gives the coefficient of `t` of a polynomial of degree at most
six. -/
noncomputable def lst_w : Fin 7 → ℝ := ![-1 / 60, 3 / 20, -3 / 4, 0, 3 / 4, -3 / 20, 1 / 60]

/-- Nodes of the central difference. -/
def lst_node : Fin 7 → ℝ := ![-3, -2, -1, 0, 1, 2, 3]

/-- The field `∑_j t_j δ_{x_j}`. -/
noncomputable def lst_fld {n : ℕ} (t : Fin n → ℝ) (x : Fin n → CLeg d) (y : CLeg d) : ℝ :=
  ∑ j, t j * if x j = y then 1 else 0

open Classical in
/-- **Symmetrized coefficient** of a polynomial functional. -/
noncomputable def lst_coef {n : ℕ} (P : (CLeg d → ℝ) → ℝ) (x : Fin n → CLeg d) : ℝ :=
  if ∀ j, (x j).1 ≠ 0 then
    ((n.factorial : ℝ))⁻¹ * ∑ k : Fin n → Fin 7, (∏ j, lst_w (k j)) * P (lst_fld (fun j => lst_node (k j)) x)
  else 0

/-- Bounded fields that vanish at the origin. -/
def LstFld (Y : CLeg d → ℝ) : Prop := (∃ R : ℝ, ∀ y, |Y y| ≤ R) ∧ ∀ a, Y (0, a) = 0

/-- The functionals `P, P'` are the two components of one polynomial on the fields `LstFld`. Its norm is at most `B` in the pair norm
with the parameter `A`, and its monomials have degrees in `D`. -/
def LstRep (D : Finset ℕ) (A ρ B : ℝ) (P P' : (CLeg d → ℝ) → ℝ) : Prop :=
  ∃ F : Fam (CLeg d), F.NormLe A (cwt ρ) B ∧ (∀ i, F.a i ≠ 0 → (F.m i).length ∈ D) ∧
    ∀ Y, LstFld Y → F.ev Y = (P Y, P' Y)

section Model

variable (M : PCMGroupRep)

/-- Invariance under the adjoint action and under the square group, on the fields `LstFld`. -/
structure LstInv {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (P : (CLeg M.dim → ℝ) → ℝ) : Prop where
  ad : ∀ (u : M.G) (Y : CLeg M.dim → ℝ), LstFld Y → P (cAd T u Y) = P Y
  sq : ∀ (g : Fin 8) (Y : CLeg M.dim → ℝ), LstFld Y → P (cSq g Y) = P Y

/-- Letters of an index of a color list. -/
def lst_let {n d : ℕ} (p : (Fin n → Fin d) × (Fin n → LatticeSite)) (i : Fin n) : CLeg d := (p.2 i, p.1 i)

open Classical in
/-- **The color list of degree `n`** of a functional. -/
noncomputable def lst_color (n : ℕ) (σ : ℝ) (P : (CLeg M.dim → ℝ) → ℝ) : ColorList M n σ :=
  if h : Summable fun p : (Fin n → Fin M.dim) × (Fin n → LatticeSite) =>
      |lst_coef P (lst_let p)| * pathWeight σ (pathParam p.2)
  then ⟨fun p => lst_coef P (lst_let p), h⟩ else weightedL1Zero

/-- Value of a color list at a coarse field. -/
noncomputable def lst_val {M : PCMGroupRep} {n : ℕ} {σ : ℝ} (c : ColorList M n σ) (Y : CLeg M.dim → ℝ) : ℝ :=
  ∑' p : (Fin n → Fin M.dim) × (Fin n → LatticeSite), c.coeff p * ∏ i, Y (p.2 i, p.1 i)

/-- Quadratic coefficient per color. -/
noncomputable def lst_raw (P : (CLeg M.dim → ℝ) → ℝ) (rs : LatticeSite × LatticeSite) : ℝ :=
  (M.dim : ℝ)⁻¹ * ∑ a : Fin M.dim, lst_coef P ![(rs.1, a), (rs.2, a)]

/-- Scalar product of two displacements. -/
def lst_dot (rs : LatticeSite × LatticeSite) : ℝ := ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)

/-- **Affine trace** of the quadratic part. -/
noncomputable def lst_aff (P : (CLeg M.dim → ℝ) → ℝ) : ℝ := ∑' rs, lst_raw M P rs * lst_dot rs

open Classical in
/-- **The quadratic list** of a functional. -/
noncomputable def lst_quad (σ : ℝ) (P : (CLeg M.dim → ℝ) → ℝ) : FullQuadCoeffSpace σ :=
  if h : Summable fun rs => |lst_raw M P rs| * quadPacketWeight σ rs then ⟨lst_raw M P, h⟩ else weightedL1Zero

/-- **The list of packets**: the quadratic part of `P` minus its affine trace times the quadratic part of `K`. -/
noncomputable def lst_pack (σ : ℝ) (K P : (CLeg M.dim → ℝ) → ℝ) : FullQuadCoeffSpace σ :=
  weightedL1Sub (fun rs => (quadPacketWeight_pos σ rs).le) (lst_quad M σ P) (weightedL1Smul (lst_aff M P) (lst_quad M σ K))

/-- Value of a quadratic list at a coarse field. -/
noncomputable def lst_qval {M : PCMGroupRep} {σ : ℝ} (c : FullQuadCoeffSpace σ) (Y : CLeg M.dim → ℝ) : ℝ :=
  ∑' rs : LatticeSite × LatticeSite, c.coeff rs * ∑ a, Y (rs.1, a) * Y (rs.2, a)

/-- **Order two of the kinetic energy** at the anchor `0`, with the kernels `X_h` on the coarse lattice. -/
noncomputable def lst_kin {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (Y : CLeg M.dim → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ g : Fin 8, ∑ e : Fin 4, ∑ a : Fin M.dim,
    (StepModel.rowWeight * ∑' y : LatticeSite, fam.X_ker h (e, 0) y * Y (tC g y, a)) ^ 2

end Model

end PCMMassGap
