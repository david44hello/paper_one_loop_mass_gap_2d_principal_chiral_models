-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumParam30B
public import PCMMassGap.Proofs.SectionThreeVacuumSquare30B
import Mathlib

/-!
# Section 3, the vacuum part: what is needed about single letters

* `LocIdx`, `placeIdx`: a vertex is an anchor and an index that does not depend on the period.
* `VacData.LetterFacts`: measurability, locality, size with eight derivatives, invariance, and independence of
  the period, for the vertices with their cutoffs. The family of the smooth polymers and the sums at one
  anchor use only these facts.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

/-! ### 1. Vertices seen from their anchors -/

/-- Index of a vertex relative to its anchor: turn, component and site of the block for fine rows, turn for
observations, turn and component for coarse rows, the same for the stationary squares, and the site of the
block for lists and Haar densities. -/
abbrev LocIdx (L : ℕ) :=
  ((Fin 8 × Fin 4 × (Fin L × Fin L)) ⊕ Fin 8) ⊕ (Fin 8 × Fin 4) ⊕
    ((Fin 8 × Fin 4 × (Fin L × Fin L)) ⊕ Fin 8) ⊕ ((Fin L × Fin L) ⊕ (Fin L × Fin L))

/-- The vertex with a given anchor and relative index. -/
def placeIdx (m L : ℕ) (Y : TorusSite m) : LocIdx L → StepModel.VacIdx m L
  | .inl (.inl (g, c, p)) => .inl (.inl (g, c, vac_pt m L (coarseTurn m (vac_inv g) Y) p))
  | .inl (.inr g) => .inl (.inr (g, coarseTurn m (vac_inv g) Y))
  | .inr (.inl (g, c)) => .inr (.inl (g, c, coarseTurn m (vac_inv g) Y))
  | .inr (.inr (.inl (.inl (g, c, p)))) =>
      .inr (.inr (.inl (.inl (g, c, vac_pt m L (coarseTurn m (vac_inv g) Y) p))))
  | .inr (.inr (.inl (.inr g))) => .inr (.inr (.inl (.inr (g, coarseTurn m (vac_inv g) Y))))
  | .inr (.inr (.inr (.inl p))) => .inr (.inr (.inr (.inl (vac_pt m L Y p))))
  | .inr (.inr (.inr (.inr p))) => .inr (.inr (.inr (.inr (vac_pt m L Y p))))

section Place

variable {m L : ℕ} [NeZero m] [NeZero L]

lemma coarseTurn_inv (g : Fin 8) (Y : TorusSite m) : coarseTurn m g (coarseTurn m (vac_inv g) Y) = Y := by
  unfold coarseTurn
  rw [vac_act_mul, vac_mul_inv, vac_act_zero]

/-- The anchor of a placed vertex. -/
lemma vacAnchor_placeIdx (Y : TorusSite m) (l : LocIdx L) :
    StepModel.vacAnchor m (placeIdx m L Y l) = Y := by
  unfold StepModel.vacAnchor
  rcases l with ((⟨g, c, p⟩ | g) | ⟨g, c⟩ | (⟨g, c, p⟩ | g) | p | p)
  · change blockOfFine m L (fineTurn m L g (vac_pt m L _ p)) = Y
    rw [vac_blockOf_turn, vac_blockOf_pt, coarseTurn_inv]
  · change blockOfFine m L (blockCorner m L (coarseTurn m g _)) = Y
    rw [vac_blockOf_corner, coarseTurn_inv]
  · change blockOfFine m L (blockCorner m L (coarseTurn m g _)) = Y
    rw [vac_blockOf_corner, coarseTurn_inv]
  · change blockOfFine m L (fineTurn m L g (vac_pt m L _ p)) = Y
    rw [vac_blockOf_turn, vac_blockOf_pt, coarseTurn_inv]
  · change blockOfFine m L (blockCorner m L (coarseTurn m g _)) = Y
    rw [vac_blockOf_corner, coarseTurn_inv]
  · exact vac_blockOf_pt Y p
  · exact vac_blockOf_pt Y p

end Place

/-! ### 2. The facts -/

namespace VacData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : VacData M σ)

/-- A vertex of the step with its cutoff. -/
noncomputable def cutV (m : ℕ) [NeZero m] (V : TorusConfig M m) (i : StepModel.VacIdx m 𝒟.L)
    (Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)) : ℝ :=
  𝒟.model.cutVertex m 𝒟.R 𝒟.t 𝒟.b V i Z

/-- Placement of the relative indices over `ℤ²`, seen from `o`. -/
def placeAt (m : ℕ) (o : TorusSite m) (j : LatticeSite × LocIdx 𝒟.L) : StepModel.VacIdx m 𝒟.L :=
  placeIdx m 𝒟.L (torMap o j.1) j.2

/-- `pm` gives the means of families of letters on every large torus as functions on `ℤ²`. They do not depend on the
period, and they depend on the spins within `R'` of the anchors of the family only. -/
structure IsPlane (pm : Finset (LatticeSite × LocIdx 𝒟.L) → (LatticeSite × LocIdx 𝒟.L → ℝ) →
    (LatticeSite → M.G) → ℝ) : Prop where
  loc : ∀ A lam q q', (∀ j ∈ A, ∀ x, latDistNat j.1 x ≤ 𝒟.R' → q x = q' x) → pm A lam q = pm A lam q'
  eq : ∀ (m : ℕ) [NeZero m] (o : TorusSite m) (A : Finset (LatticeSite × LocIdx 𝒟.L)),
    (∀ i ∈ A, ∀ j ∈ A, 4 * (latDistNat i.1 j.1 + 𝒟.R') ≤ m) → 2 ^ 12 * (𝒟.R' + 1) ≤ m →
    ∀ (lam : StepModel.VacIdx m 𝒟.L → ℝ) (lam' : LatticeSite × LocIdx 𝒟.L → ℝ),
      (∀ j ∈ A, lam (𝒟.placeAt m o j) = lam' j) → ∀ V : TorusConfig M m,
        famMean (𝒟.model.law m) (𝒟.cutV m V) lam (A.image (𝒟.placeAt m o)) = pm A lam' (anchoredCfg V o)

/-- **What is needed about single letters.** -/
structure LetterFacts : Prop where
  /-- The vertices are jointly measurable. -/
  meas : ∀ (m : ℕ) [NeZero m] (i : StepModel.VacIdx m 𝒟.L), Measurable
    fun p : TorusConfig M m × EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) => 𝒟.cutV m p.1 i p.2
  /-- For each configuration they are bounded in the field. -/
  bdd : ∀ (m : ℕ) [NeZero m] (V : TorusConfig M m) (i : StepModel.VacIdx m 𝒟.L), ∃ B : ℝ, ∀ Z, |𝒟.cutV m V i Z| ≤ B
  /-- They depend on the spins of the complete support only. -/
  loc : ∀ (m : ℕ) [NeZero m], 2 ^ 12 * (𝒟.R' + 1) ≤ m → ∀ (i : StepModel.VacIdx m 𝒟.L) Z,
    DependsOnSites (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' i) fun V => 𝒟.cutV m V i Z
  /-- On good supports they have eight normalized derivatives of size `H'^(-19/40)`, uniformly in the field. -/
  small : ∀ (m : ℕ) [NeZero m], 2 ^ 12 * (𝒟.R' + 1) ≤ m → ∀ (i : StepModel.VacIdx m 𝒟.L),
    ∀ a ∈ StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' i,
      FamC8 M 𝒟.T (fun x => (torusSiteDist m a x : ℝ)) 𝒟.t'
        {V | SmallOnTorus M m (4 * 𝒟.t') (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' i) V}
        (fun Z V => 𝒟.cutV m V i Z) (𝒟.H' ^ (-(19 / 40 : ℝ)))
  /-- Means of families of letters are invariant under multiplication of the spins. -/
  spin : ∀ (m : ℕ) [NeZero m] (u v : M.G) (V : TorusConfig M m) (lam : StepModel.VacIdx m 𝒟.L → ℝ)
    (A : Finset (StepModel.VacIdx m 𝒟.L)),
    famMean (𝒟.model.law m) (𝒟.cutV m fun x => u * V x * v) lam A = famMean (𝒟.model.law m) (𝒟.cutV m V) lam A
  /-- Means of families of letters are functions of the spins seen from any anchor. -/
  plane : ∃ pm, 𝒟.IsPlane pm

end VacData

end PCMMassGap
