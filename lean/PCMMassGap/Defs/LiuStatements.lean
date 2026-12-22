-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.PinnedCellExternalDefs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# The statements of `[Liu]` as outside inputs

`LiuStatements` has three fields. The first is `[Liu, Prop. 5.1]` for `C¹` fields on the unit square, as printed. The form for arbitrary
values on the edges with a discrete norm, the first field of `LiuPinnedCellInputs`, is proved from it in
`Proofs/LiuInterpolation.lean`. The other two fields are those of `LiuPinnedCellInputs`.
-/

@[expose] public section

namespace PCMMassGap

/-- The closed unit square. -/
def unitSquare : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1}

/-- Partial derivative of a matrix valued field in the direction `v`, entry by entry. -/
noncomputable def matPartial {N : ℕ} (F : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (v z : ℝ × ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => fderiv ℝ (fun w => F w i j) z v

/-- **`[Liu, Prop. 5.1]` as printed.** For a `C¹` field `F = (F₁, F₂)` on the unit square with values in the Lie algebra, evaluated at the
midpoints of the edges divided by `S`, the moments of the current are at most `C_p (1 + β κ) log(2 + S) ‖F‖_{C¹}`, where
`‖F‖_{C¹} = sup |F| + sup |∇F|`. Here `A` and `A'` are any upper bounds of the two suprema, `|∇F|` is the Euclidean norm of all partial
derivatives, and `κ = M.repDim`. -/
def LiuCurrentMoments : Prop :=
  ∀ (M : PCMGroupRep), IsSimpleNonAbelianModel M →
  ∀ (p : ℕ), 1 ≤ p →
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ (β : ℝ), 0 < β → ∀ (S : ℕ), 1 ≤ S →
      ∀ (C : PinnedCellData M β S) (F₁ F₂ : ℝ × ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (∀ i j, ContDiff ℝ 1 fun z => F₁ z i j) →
        (∀ i j, ContDiff ℝ 1 fun z => F₂ z i j) →
        (∀ z ∈ unitSquare, IsInLieAlg M (F₁ z) ∧ IsInLieAlg M (F₂ z)) →
        ∀ (A A' : ℝ),
        (∀ z ∈ unitSquare, Real.sqrt (frobNormSq (F₁ z) + frobNormSq (F₂ z)) ≤ A) →
        (∀ z ∈ unitSquare,
          Real.sqrt (frobNormSq (matPartial F₁ (1, 0) z) + frobNormSq (matPartial F₁ (0, 1) z) +
            frobNormSq (matPartial F₂ (1, 0) z) + frobNormSq (matPartial F₂ (0, 1) z)) ≤ A') →
        (pinnedCellExpect M C (fun ω => |pinnedCellCurrentOfField M C
            (fun e => F₁ (((e.1 : ℝ) + 1 / 2) / S, (e.2 : ℝ) / S))
            (fun e => F₂ ((e.1 : ℝ) / S, ((e.2 : ℝ) + 1 / 2) / S)) ω| ^ p)) ^ (1 / (p : ℝ)) ≤
          C_p * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) * (A + A')

/-- **The outside inputs from `[Liu]`**, for the model `Re Tr(ρ(x)ᴴ ρ(y))` on a compact simple group. -/
structure LiuStatements : Prop where
  /-- **`[Liu, Prop. 5.1]`**, as printed, for `C¹` fields on the unit square. -/
  liu_prop_5_1 : LiuCurrentMoments
  /-- **One short step, `[Liu, §6.9, "Short steps", p. 17]`**, with `[Liu, Prop. 6.6]` in the short regime. This is a step printed in
  the proof of Theorem 6.1 there, not a numbered result.
  Order of the constants as in Liu: `c_sh > 0` depends only on the group, then `D`, then `J`, then
  `A0`, then `B0`. Let `B = max(B0, 1 + β κ)` and `L = ⌈B^(11 J)⌉`. If all pinned squares of side `R`
  satisfy `H ≤ h` with `B^(-D) < h < A0 log B`, and if `(6.2)` holds for the side `R L`, then all
  pinned squares of side `R L` satisfy `H ≤ h - (3/4) c_sh min(h, 1)`.

  The short step is taken as Liu states it. The paper corrects a weight in the proof of Liu's Proposition 6.4 (`§2.1`): the printed
  weight has to be replaced by its square root. The corrected bound is proved here for the long steps
  (`transverse_bound_of_moment_bound` in `Proofs/TransverseBoundMain.lean`), not for the short ones.

  Constants: the size condition is asked with `8π / (c_G / 2) + 2`, which is at most
  `C♯ = 8π / γ_K + 2` because `γ_K ≤ Γ_K ≤ c_G / 2` (`[Liu, Lemma 3.3(a)]`), and `κ = M.repDim` is an
  upper bound of the `κ` in `(2.1)`, so that `B` is one of the numbers `B ≥ max(B0, 1 + βκ)` admitted
  there. The squares are those of Liu's class (Definition 4.1) with every interaction equal to
  `Re Tr(ρ(x)ᴴ ρ(y))`, and the cells of such a square are again of this form. The iteration of this
  step is proved in `Proofs/ShortStepIteration.lean`. -/
  liu_short_step :
    ∀ (M : PCMGroupRep), IsSimpleNonAbelianModel M →
      ∃ c_sh : ℝ, 0 < c_sh ∧
        ∀ (D : ℝ), 1 ≤ D →
          ∃ J : ℕ, 1 ≤ J ∧
            ∀ (A0 : ℝ), 1 ≤ A0 →
              ∃ B0_min : ℝ, 16 ≤ B0_min ∧
                ∀ (B0 : ℝ), B0_min ≤ B0 →
                ∀ (β : ℝ), 0 < β →
                let B := max B0 (1 + β * (M.repDim : ℝ))
                let Cstar := 8 * Real.pi / (M.cG / 2) + 2
                let L := Nat.ceil (B ^ (11 * J))
                ∀ (R : ℕ) (h : ℝ), 1 ≤ R →
                  B ^ (-D) < h → h < A0 * Real.log B →
                  concretePinnedHessianSup M β R ≤ h →
                  Real.log (2 + ((R * L : ℕ) : ℝ)) ≤ Cstar * B →
                  concretePinnedHessianSup M β (R * L) ≤ h - 3 / 4 * c_sh * min h 1
  /-- **Disagreement percolation, `[Liu, Prop. 7.5, p. 20]`**, for the left action of `G` on itself.
  There is `D ≥ 1` such that for every `C_D` there are `C0`, `C`, `c` and `B0` as follows. Let
  `B = max(B0, 1 + β κ)` and let `R` be an integer with both properties of `[Liu, (6.1)]`, that is
  `log R ≤ (8π / c_G) β + C_D √(B log B)` and `H ≤ B^(-D)` on all pinned squares of side `R`. Then
  every bounded function `F` of the spins in a set `A` of free sites that is charged in the sense of
  `[Liu, (2.3)]` (zero left average) satisfies `|⟨F⟩| ≤ C |A| ‖F‖ exp(-c dist(A, P) / s)` with
  `s = R ⌈B^(D + C0)⌉` (`[Liu, first lines of §7]`).

  Liu states this for the side `R_*` of Theorem 6.1 there. Here it stands for every side with the two properties `(6.1)`, because
  Liu's Section 7 uses only these. This remark is made in the paper (`§2.4`) and is not formalized.

  Constants: the bound on `log R` implies Liu's `(4π / Γ_K) κ₂ β + C_D √(B log B)`, because `κ₂ = 1` for this
  interaction and `Γ_K ≤ c_G / 2` (`[Liu, Lemma 3.3(a)]`), and `C0`, `C`, `c` may here depend on `C_D`.
  Observables of zero right average are not part of this input, they are treated in
  `Proofs/InversionSymmetry.lean`. -/
  liu_prop_7_5 :
    ∀ (M : PCMGroupRep), IsSimpleNonAbelianModel M →
      ∃ D : ℝ, 1 ≤ D ∧
        ∀ (C_D : ℝ), 0 ≤ C_D →
          ∃ C0 C c B0_min : ℝ, 0 ≤ C0 ∧ 0 < C ∧ 0 < c ∧ 16 ≤ B0_min ∧
            ∀ (B0 : ℝ), B0_min ≤ B0 →
            ∀ (β : ℝ), 0 < β →
            let B := max B0 (1 + β * (M.repDim : ℝ))
            ∀ (R : ℕ), 1 ≤ R →
              Real.log (R : ℝ) ≤
                (8 * Real.pi / M.cG) * β + C_D * Real.sqrt (B * Real.log B) →
              concretePinnedHessianSup M β R ≤ B ^ (-D) →
              ∀ (G_sub : FiniteSubgraphData M β) (A : Finset LatticeSite) (r : ℕ)
                (F : LocalObs M.G) (normF : ℝ),
                A ⊆ G_sub.unpinned → SetsSeparatedBy A G_sub.pins r →
                Measurable F → SupportedOn A F → BoundedObs normF F → 0 ≤ normF →
                HasZeroLeftAvg M F →
                ‖finVolExpect M G_sub F‖ ≤
                  C * (A.card : ℝ) * normF *
                    Real.exp (-(c * (r : ℝ) / ((R : ℝ) * (Nat.ceil (B ^ (D + C0)) : ℝ))))

end PCMMassGap
