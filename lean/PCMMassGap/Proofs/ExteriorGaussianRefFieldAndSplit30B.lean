-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.MultiLayerLaplace30B
public import PCMMassGap.Proofs.GaussianWickAndSchur30B
public import PCMMassGap.Proofs.FrozenAngleChartsAndHoleResolvent30B
public import PCMMassGap.Proofs.ExteriorHaarChartAndFoldedGram30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Finite-Torus Reference Field `q_*(V)` & Exterior Haar-to-`centeredGaussProb` Factorization

Pure-Lean formalization (standard axioms `propext`, `Classical.choice`, `Quot.sound`) of the
concrete finite-torus reference field and exterior Gaussian factorization (`[SharpO4 §5.2–5.4]`):

1. **Concrete Finite-Torus Classical Reference Field (`blockOfFine`, `exteriorRefField30B`,
   `exteriorRefField30B_props`):**
   - Defines `blockOfFine m L (x : TorusSite (m * L)) : TorusSite m := ((x.1.val / L : ℕ), (x.2.val / L : ℕ))`
     and the concrete local-chart reference field
     `q_*(V, x) = V (blockOfFine m L x) * expMap (∑ Z, torusP fam h m x Z • ψ ((V (blockOfFine m L x))⁻¹ * V Z))`.
   - Proves measurability in `V`, exact constant-configuration covariance `q_*(fun _ => g₀) = fun _ => g₀`
     (in particular `q_*(1) = 1`) whenever `ψ 1 = 0` and `expMap 0 = 1`.

2. **Exterior Tensored Precision `holeExteriorTensorPrec` & Exact Haar-to-`centeredGaussProb`
   Factorization (`holeExteriorTensorPrec_props`, `exterior_haar_to_centeredGaussProb_factorization`):**
   - Flattens `E_ext × Fin M.dim ≃ Fin D` (`D = Fintype.card E_ext * M.dim`) with exact
     `MeasurePreserving` equivalence between `Measure.pi (fun _ : E_ext => (volume : Measure (Fin M.dim → ℝ)))`
     and `(volume : Measure (Fin D → ℝ))`.
   - Constructs the exact tensored exterior precision matrix `Q_ext = b • (A_ext ⊗ I_{M.dim})`
     where `A_ext = holeExteriorMatrix fam h m H_hole`, proving `Q_ext.IsHermitian`, uniform
     two-sided spectral bounds `[b * holePrecLowerConst L, b * holePrecUpperConst fam]`,
     `0 < Q_ext.det`, `0 < gaussZ Q_ext`, and `IsProbabilityMeasure (centeredGaussProb Q_ext)`.
   - Combines `ExteriorHaarChartAndFoldedGram30B.exterior_frozen_angle_product_haar_chart` with
     `centeredGaussProb` to prove the exact finite-torus integral factorization:
     for ANY frozen anchor `q0 : E_ext → M.G` and ANY measurable `F : (E_ext → M.G) → ℝ` and
     `G_prep : (E_ext → Fin M.dim → ℝ) → ℝ` with `F (exp_prod y) = gaussDensity Q_ext (flat y) * G_prep y`,
     `∫ U in W_prod, F U ∂(M.productHaar E_ext) = gaussZ Q_ext * ∫ z : Fin D → ℝ, B_ind z * (∏ x, J (unflat z x)) * G_prep (unflat z) ∂(centeredGaussProb Q_ext)`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory Classical

/-! ### 1. Concrete Finite-Torus Classical Reference Field `q_*(V)` -/

/-- Coarse block coordinate `O = blockOfFine m L x` containing fine site `x : TorusSite (m * L)`. -/
def blockOfFine (m L : ℕ) (x : TorusSite (m * L)) : TorusSite m :=
  (((x.1.val / L : ℕ) : ZMod m), ((x.2.val / L : ℕ) : ZMod m))

/-- Concrete finite-torus classical reference field `q_*(V, x)` built from the periodized
conditional-mean operator `torusP fam h m` and local exponential chart `(ψ, expMap)`. -/
noncomputable def exteriorRefField30B (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (ψ : M.G → (Fin M.dim → ℝ)) (expMap : (Fin M.dim → ℝ) → M.G)
    (V : TorusConfig M m) (x : TorusSite (m * L)) : M.G :=
  let O := blockOfFine m L x
  V O * expMap (∑ Z : TorusSite m, torusP fam h m x Z • ψ ((V O)⁻¹ * V Z))

/-- Measurability and exact constant-configuration covariance (`q_*(fun _ => g₀) = fun _ => g₀`)
of `exteriorRefField30B`. -/
public theorem exteriorRefField30B_props (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (ψ : M.G → (Fin M.dim → ℝ)) (expMap : (Fin M.dim → ℝ) → M.G)
    (hψ_meas : Measurable ψ) (hexp_cont : Continuous expMap)
    (hψ1 : ψ 1 = 0) (hexp0 : expMap 0 = 1) :
    (∀ x : TorusSite (m * L), Measurable (fun V : TorusConfig M m =>
      exteriorRefField30B M fam h m ψ expMap V x)) ∧
    (∀ g₀ : M.G, exteriorRefField30B M fam h m ψ expMap (fun _ => g₀) = fun _ => g₀) ∧
    (exteriorRefField30B M fam h m ψ expMap (fun _ => 1) = fun _ => 1) := by
  refine ⟨fun x => ?_, fun g₀ => ?_, ?_⟩
  · unfold exteriorRefField30B
    let O := blockOfFine m L x
    have hVO : Measurable (fun V : TorusConfig M m => V O) := measurable_pi_apply O
    have hsum : Measurable (fun V : TorusConfig M m =>
        ∑ Z : TorusSite m, torusP fam h m x Z • ψ ((V O)⁻¹ * V Z)) := by
      refine Finset.measurable_sum _ fun Z _ => ?_
      have hrel : Measurable (fun V : TorusConfig M m => (V O)⁻¹ * V Z) :=
        (continuous_inv.measurable.comp hVO).mul (measurable_pi_apply Z)
      exact (hψ_meas.comp hrel).const_smul (torusP fam h m x Z)
    exact hVO.mul (hexp_cont.measurable.comp hsum)
  · funext x
    unfold exteriorRefField30B
    simp [inv_mul_cancel, hψ1, hexp0]
  · funext x
    unfold exteriorRefField30B
    simp [hψ1, hexp0]

/-! ### 2. Coordinate Flattening & Tensored Exterior Precision `Q_ext = b • (A_ext ⊗ I_d)` -/

/-- Exact flattening equivalence `(ι → (Fin d → ℝ)) ≃ᵐ (Fin (Fintype.card ι * d) → ℝ)`
preserving Lebesgue product measure `Measure.pi (fun _ => volume) ↦ volume`. -/
public noncomputable def flattenPiEquiv (ι : Type) [Fintype ι] (d : ℕ) :
    (ι → (Fin d → ℝ)) ≃ᵐ (Fin (Fintype.card ι * d) → ℝ) :=
  (MeasurableEquiv.curry ι (Fin d) ℝ).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ)
      (((Fintype.equivFin ι).prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv))

private lemma measurePreserving_flattenPiEquiv (ι : Type) [Fintype ι] (d : ℕ) :
    MeasurePreserving (flattenPiEquiv ι d)
      (Measure.pi fun _ : ι => (volume : Measure (Fin d → ℝ)))
      (volume : Measure (Fin (Fintype.card ι * d) → ℝ)) := by
  let eIdx : ι × Fin d ≃ Fin (Fintype.card ι * d) :=
    ((Fintype.equivFin ι).prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv
  have h1 : MeasurePreserving (MeasurableEquiv.curry ι (Fin d) ℝ).symm
      (Measure.pi fun _ : ι => (volume : Measure (Fin d → ℝ)))
      (Measure.pi fun _ : ι × Fin d => (volume : Measure ℝ)) := by
    refine ⟨(MeasurableEquiv.curry ι (Fin d) ℝ).symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (MeasurableEquiv.curry ι (Fin d) ℝ).symm.measurable
      (MeasurableSet.univ_pi hs)]
    have hpre : (MeasurableEquiv.curry ι (Fin d) ℝ).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : ι => Set.univ.pi (fun j : Fin d => s (i, j))) := by
      ext f; simp [MeasurableEquiv.curry]
    rw [hpre, Measure.pi_pi]
    have hinner : ∀ i : ι, (volume : Measure (Fin d → ℝ))
        (Set.univ.pi (fun j : Fin d => s (i, j))) = ∏ j : Fin d, volume (s (i, j)) := fun i => by
      change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) _ = _
      exact Measure.pi_pi _ _
    simp_rw [hinner]
    exact (Fintype.prod_prod_type fun p : ι × Fin d => volume (s p)).symm
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eIdx)
      (Measure.pi fun _ : ι × Fin d => (volume : Measure ℝ))
      (volume : Measure (Fin (Fintype.card ι * d) → ℝ)) := by
    change MeasurePreserving _ _ (Measure.pi fun _ : Fin (Fintype.card ι * d) => (volume : Measure ℝ))
    exact measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ)) eIdx
  exact h2.comp h1

/-- Index bijection `E_ext × Fin d ≃ Fin (Fintype.card E_ext * d)` matching `flattenPiEquiv`. -/
noncomputable def extFlatIdx (ι : Type*) [Fintype ι] (d : ℕ) :
    ι × Fin d ≃ Fin (Fintype.card ι * d) :=
  ((Fintype.equivFin ι).prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv

/-- Flattened tensored exterior precision matrix `Q_ext = b • (A_ext ⊗ I_d)` on `Fin D`. -/
noncomputable def holeExteriorTensorPrec {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m d : ℕ) [NeZero m]
    (H_hole : Finset (TorusSite (m * L))) (b : ℝ) :
    Matrix (Fin (Fintype.card {x // x ∈ holeExteriorSites m L H_hole} * d))
           (Fin (Fintype.card {x // x ∈ holeExteriorSites m L H_hole} * d)) ℝ :=
  let e := extFlatIdx {x // x ∈ holeExteriorSites m L H_hole} d
  let A_ext := holeExteriorMatrix fam h m H_hole
  fun i j => if (e.symm i).2 = (e.symm j).2 then b * A_ext (e.symm i).1 (e.symm j).1 else 0

/-- **Spectral Bounds, Gaussian Partition Positivity & Probability Measure for `holeExteriorTensorPrec`:**
directly from `FrozenAngleChartsAndHoleResolvent30B.holeExteriorMatrix_spectral_bounds` and
`MultiLayerLaplace30B.centeredGaussProb_isProb`, proves that `Q_ext = b • (A_ext ⊗ I_d)` is
Hermitian, satisfies uniform two-sided spectral bounds `[b * holePrecLowerConst L, b * holePrecUpperConst fam]`,
has `0 < Q_ext.det` and `0 < gaussZ Q_ext`, and defines a genuine probability measure
`centeredGaussProb Q_ext`! -/
public theorem holeExteriorTensorPrec_props {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m d : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L))) {b : ℝ} (hb : 0 < b) :
    let Q := holeExteriorTensorPrec fam h m d H_hole b
    Q.IsHermitian ∧
    (∀ v, (b * holePrecLowerConst L) * (∑ i, v i ^ 2) ≤ dotProduct v (Q *ᵥ v)) ∧
    (∀ v, dotProduct v (Q *ᵥ v) ≤ (b * holePrecUpperConst fam) * (∑ i, v i ^ 2)) ∧
    0 < Q.det ∧
    0 < gaussZ Q ∧
    IsProbabilityMeasure (centeredGaussProb Q) := by
  intro Q
  let E_ext := {x // x ∈ holeExteriorSites m L H_hole}
  let e := extFlatIdx E_ext d
  let A_ext := holeExteriorMatrix fam h m H_hole
  have hspec := holeExteriorMatrix_spectral_bounds hL fam hL_hist h m H_hole
  have hQ_herm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    change Q j i = Q i j
    dsimp only [Q, holeExteriorTensorPrec]
    by_cases h : (e.symm i).2 = (e.symm j).2
    · rw [ite_eq_left h.symm, ite_eq_left h]
      have hAsym : A_ext (e.symm j).1 (e.symm i).1 = A_ext (e.symm i).1 (e.symm j).1 := by
        have := congrFun (congrFun hspec.1.eq (e.symm i).1) (e.symm j).1
        simpa [Matrix.conjTranspose_apply] using this
      exact congrArg (b * ·) hAsym
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  have hquad_decomp : ∀ v : Fin (Fintype.card E_ext * d) → ℝ,
      dotProduct v (Q *ᵥ v) =
        b * ∑ a : Fin d, dotProduct (fun x : E_ext => v (e (x, a)))
          (A_ext *ᵥ (fun x : E_ext => v (e (x, a)))) := by
    intro v
    have hsum_i : dotProduct v (Q *ᵥ v) =
        ∑ p : E_ext × Fin d, ∑ q : E_ext × Fin d,
          v (e p) * Q (e p) (e q) * v (e q) := by
      simp only [dotProduct, Matrix.mulVec]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hsum_i, Fintype.sum_prod_type_right]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner : ∀ x : E_ext,
        (∑ q : E_ext × Fin d, v (e (x, a)) * Q (e (x, a)) (e q) * v (e q)) =
        b * (v (e (x, a)) * ∑ y : E_ext, A_ext x y * v (e (y, a))) := by
      intro x
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single a]
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hQ_eq : Q (e (x, a)) (e (y, a)) = b * A_ext x y := by
          dsimp only [Q, holeExteriorTensorPrec, e]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ite_eq_left rfl]
        rw [hQ_eq]; ring
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun y _ => ?_
        have hQ0 : Q (e (x, a)) (e (y, a')) = 0 := by
          dsimp only [Q, holeExteriorTensorPrec, e]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ite_eq_right (Ne.symm ha')]
        rw [hQ0, mul_zero, zero_mul]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    simp_rw [hinner, ← Finset.mul_sum]
    rfl
  have hnorm_decomp : ∀ v : Fin (Fintype.card E_ext * d) → ℝ,
      ∑ i, v i ^ 2 = ∑ a : Fin d, ∑ x : E_ext, v (e (x, a)) ^ 2 := by
    intro v
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  have hlo : ∀ v, (b * holePrecLowerConst L) * (∑ i, v i ^ 2) ≤ dotProduct v (Q *ᵥ v) := by
    intro v
    rw [hquad_decomp, hnorm_decomp, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hspec.2.1 _) hb.le
  have hhi : ∀ v, dotProduct v (Q *ᵥ v) ≤ (b * holePrecUpperConst fam) * (∑ i, v i ^ 2) := by
    intro v
    rw [hquad_decomp, hnorm_decomp, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hb.le
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hspec.2.2.1 _
  have hc_pos : 0 < b * holePrecLowerConst L := mul_pos hb (holePrecLowerConst_pos hL)
  have hgz := gaussZ_exact_formula Q hQ_herm (b * holePrecLowerConst L) hc_pos hlo
  have hprob := centeredGaussProb_isProb Q hQ_herm (b * holePrecLowerConst L) hc_pos hlo
  exact ⟨hQ_herm, hlo, hhi, hgz.1, hgz.2.1, hprob⟩

/-! ### 3. Exact Exterior Haar-to-`centeredGaussProb` Factorization -/

/-- **Exact Exterior Haar-to-`centeredGaussProb` Integral Factorization (`[SharpO4 §5.2–5.4]`):**
combining `ExteriorHaarChartAndFoldedGram30B.exterior_frozen_angle_product_haar_chart` with
`holeExteriorTensorPrec_props`, proves that for EVERY hole set `H_hole : Finset (TorusSite (m * L))`,
EVERY coupling `b > 0`, EVERY frozen anchor `q0 : E_ext → M.G`, and EVERY measurable exterior
integrand `F : (E_ext → M.G) → ℝ` factored on `B_prod` as
`F (exp_prod y) = gaussDensity Q_ext (flat y) * G_prep y`:
`∫ U in W_prod, F U ∂(M.productHaar E_ext) = gaussZ Q_ext * ∫ z : Fin D → ℝ, B_ind z * (∏ x, J (unflat z x)) * G_prep (unflat z) ∂(centeredGaussProb Q_ext)`! -/
public theorem exterior_haar_to_centeredGaussProb_factorization
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (h m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L))) {b : ℝ} (hb : 0 < b) :
    let E_ext := {x // x ∈ holeExteriorSites m L H_hole}
    let D := Fintype.card E_ext * M.dim
    let Q := holeExteriorTensorPrec fam h m M.dim H_hole b
    let flat := flattenPiEquiv E_ext M.dim
    0 < gaussZ Q ∧
    IsProbabilityMeasure (centeredGaussProb Q) ∧
    ∃ (r₀ : ℝ) (_ : 0 < r₀) (W₀ : Set M.G) (_ : IsOpen W₀) (_ : (1 : M.G) ∈ W₀)
      (expMap : (Fin M.dim → ℝ) → M.G) (J : (Fin M.dim → ℝ) → ℝ),
      Continuous expMap ∧ Measurable J ∧ (∀ y, 0 ≤ J y) ∧
      (∀ y : E_ext → (Fin M.dim → ℝ), (∏ x : E_ext, J (-y x)) = ∏ x : E_ext, J (y x)) ∧
      (∀ (q0 : E_ext → M.G),
        let W_prod : Set (E_ext → M.G) :=
          Set.univ.pi (fun x : E_ext => (fun g => q0 x * g) '' W₀)
        let B_prod : Set (E_ext → (Fin M.dim → ℝ)) :=
          Set.univ.pi (fun _ : E_ext => Metric.ball (0 : Fin M.dim → ℝ) r₀)
        let exp_prod : (E_ext → (Fin M.dim → ℝ)) → (E_ext → M.G) :=
          fun y x => q0 x * expMap (y x)
        ∀ (F : (E_ext → M.G) → ℝ) (G_prep : (E_ext → (Fin M.dim → ℝ)) → ℝ),
          Measurable F → Measurable G_prep →
          (∀ y ∈ B_prod, F (exp_prod y) = gaussDensity Q (flat y) * G_prep y) →
          ∫ U in W_prod, F U ∂(M.productHaar E_ext) =
            gaussZ Q *
              ∫ z : Fin D → ℝ,
                (if flat.symm z ∈ B_prod then (1 : ℝ) else 0) *
                  (∏ x : E_ext, J (flat.symm z x)) * G_prep (flat.symm z)
                ∂(centeredGaussProb Q)) := by
  intro E_ext D Q flat
  have hQprops := holeExteriorTensorPrec_props hL fam hL_hist h m M.dim H_hole hb
  have hZ_pos : 0 < gaussZ Q := hQprops.2.2.2.2.1
  have hprob : IsProbabilityMeasure (centeredGaussProb Q) := hQprops.2.2.2.2.2
  refine ⟨hZ_pos, hprob, ?_⟩
  -- Note `E_ext = {x // x ∈ holeExteriorSites m L H_hole}` is definitionally equivalent to
  -- `{x : TorusSite (m * L) // x ∉ H_hole}` via `eSub`!
  let E_ext' := {x : TorusSite (m * L) // x ∉ H_hole}
  have hmem_iff : ∀ x : TorusSite (m * L), x ∈ holeExteriorSites m L H_hole ↔ x ∉ H_hole := by
    intro x; simp [holeExteriorSites]
  let eSub : E_ext ≃ E_ext' :=
    { toFun := fun x => ⟨x.1, (hmem_iff x.1).mp x.2⟩
      invFun := fun x => ⟨x.1, (hmem_iff x.1).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨_, r₀, hr₀, W₀, hW₀_open, h1_W₀, ψ, expMap, J, hψ_meas, hexp_cont, hJ_meas, hJ_nn,
      hJ_even', hchart'⟩ :=
    exterior_frozen_angle_product_haar_chart M T hskew horth hexp hspan hclosed (m * L) H_hole
  have hJ_even : ∀ y : E_ext → (Fin M.dim → ℝ), (∏ x : E_ext, J (-y x)) = ∏ x : E_ext, J (y x) := by
    intro y
    rw [← Equiv.prod_comp eSub.symm (fun x => J (-y x)),
        ← Equiv.prod_comp eSub.symm (fun x => J (y x))]
    exact hJ_even' (fun x' => y (eSub.symm x'))
  refine ⟨r₀, hr₀, W₀, hW₀_open, h1_W₀, expMap, J, hexp_cont, hJ_meas, hJ_nn, hJ_even, ?_⟩
  intro q0 W_prod B_prod exp_prod F G_prep hF_meas hG_meas hfac
  let ePiG : (E_ext' → M.G) ≃ᵐ (E_ext → M.G) := MeasurableEquiv.piCongrLeft (fun _ => M.G) eSub.symm
  let ePiR : (E_ext' → (Fin M.dim → ℝ)) ≃ᵐ (E_ext → (Fin M.dim → ℝ)) :=
    MeasurableEquiv.piCongrLeft (fun _ => (Fin M.dim → ℝ)) eSub.symm
  have hePiG_app : ∀ (U' : E_ext' → M.G) (x : E_ext), ePiG U' x = U' (eSub x) := by
    intro U' x; change Equiv.piCongrLeft (fun _ => M.G) eSub.symm U' x = _
    simpa using Equiv.piCongrLeft_apply_eq_cast (P := fun _ => M.G) (e := eSub.symm) U' x
  have hePiR_app : ∀ (y' : E_ext' → (Fin M.dim → ℝ)) (x : E_ext), ePiR y' x = y' (eSub x) := by
    intro y' x; change Equiv.piCongrLeft (fun _ => (Fin M.dim → ℝ)) eSub.symm y' x = _
    simpa using Equiv.piCongrLeft_apply_eq_cast (P := fun _ => (Fin M.dim → ℝ)) (e := eSub.symm) y' x
  have hmpG : MeasurePreserving ePiG (M.productHaar E_ext') (M.productHaar E_ext) := by
    unfold PCMGroupRep.productHaar
    exact measurePreserving_piCongrLeft (fun _ => M.haarProb) eSub.symm
  have hmpR : MeasurePreserving ePiR
      (Measure.pi fun _ : E_ext' => (volume : Measure (Fin M.dim → ℝ)))
      (Measure.pi fun _ : E_ext => (volume : Measure (Fin M.dim → ℝ))) :=
    measurePreserving_piCongrLeft (fun _ => (volume : Measure (Fin M.dim → ℝ))) eSub.symm
  let q0' : E_ext' → M.G := fun x' => q0 (eSub.symm x')
  have hch := hchart' q0'
  have hW_pre : ePiG ⁻¹' W_prod = Set.univ.pi (fun x' : E_ext' => (fun g => q0' x' * g) '' W₀) := by
    ext U'; simp only [Set.mem_preimage, W_prod, Set.mem_univ_pi, q0']
    constructor
    · intro h x'; have := h (eSub.symm x'); rwa [hePiG_app, eSub.apply_symm_apply] at this
    · intro h x; rw [hePiG_app]; simpa using h (eSub x)
  have hB_pre : ePiR ⁻¹' B_prod =
      Set.univ.pi (fun _ : E_ext' => Metric.ball (0 : Fin M.dim → ℝ) r₀) := by
    ext y'; simp only [Set.mem_preimage, B_prod, Set.mem_univ_pi]
    constructor
    · intro h x'; have := h (eSub.symm x'); rwa [hePiR_app, eSub.apply_symm_apply] at this
    · intro h x; rw [hePiR_app]; exact h (eSub x)
  -- Step 1: Transfer exterior Haar change of variables from `E_ext'` to `E_ext`
  have hcov : ∫ U in W_prod, F U ∂(M.productHaar E_ext) =
      ∫ y in B_prod, (∏ x : E_ext, J (y x)) * F (exp_prod y)
        ∂(Measure.pi fun _ : E_ext => (volume : Measure (Fin M.dim → ℝ))) := by
    have hL : ∫ U in W_prod, F U ∂(M.productHaar E_ext) =
        ∫ U' in (ePiG ⁻¹' W_prod), F (ePiG U') ∂(M.productHaar E_ext') :=
      (hmpG.setIntegral_preimage_emb ePiG.measurableEmbedding F W_prod).symm
    have hR : ∫ y in B_prod, (∏ x : E_ext, J (y x)) * F (exp_prod y)
          ∂(Measure.pi fun _ : E_ext => (volume : Measure (Fin M.dim → ℝ))) =
        ∫ y' in (ePiR ⁻¹' B_prod), (∏ x : E_ext, J (ePiR y' x)) * F (exp_prod (ePiR y'))
          ∂(Measure.pi fun _ : E_ext' => (volume : Measure (Fin M.dim → ℝ))) :=
      (hmpR.setIntegral_preimage_emb ePiR.measurableEmbedding _ B_prod).symm
    rw [hL, hW_pre]
    have hch_eq := hch.2.2.2.2.2 (F ∘ ePiG) (hF_meas.comp ePiG.measurable)
    dsimp only [Function.comp_apply] at hch_eq
    rw [hch_eq, hR, hB_pre]
    refine setIntegral_congr_fun hch.2.1 fun y' _ => ?_
    have hJeq : (∏ x' : E_ext', J (y' x')) = ∏ x : E_ext, J (ePiR y' x) := by
      rw [← Equiv.prod_comp eSub (fun x' => J (y' x'))]
      refine Finset.prod_congr rfl fun x _ => by rw [hePiR_app]
    have hexpeq : ePiG (fun x' => q0' x' * expMap (y' x')) = exp_prod (ePiR y') := by
      funext x; dsimp only [exp_prod]; rw [hePiG_app, hePiR_app]; simp [q0']
    rw [hJeq, hexpeq]
  -- Step 2: Substitute `F (exp_prod y) = gaussDensity Q (flat y) * G_prep y` and push forward by `flat`
  have hB_meas : MeasurableSet B_prod :=
    MeasurableSet.univ_pi fun _ => Metric.isOpen_ball.measurableSet
  have hflat_mp : MeasurePreserving flat
      (Measure.pi fun _ : E_ext => (volume : Measure (Fin M.dim → ℝ)))
      (volume : Measure (Fin D → ℝ)) :=
    measurePreserving_flattenPiEquiv E_ext M.dim
  rw [hcov]
  have hsub_fac : ∫ y in B_prod, (∏ x : E_ext, J (y x)) * F (exp_prod y)
        ∂(Measure.pi fun _ : E_ext => (volume : Measure (Fin M.dim → ℝ))) =
      ∫ y : E_ext → (Fin M.dim → ℝ),
        (if y ∈ B_prod then (1 : ℝ) else 0) *
          (∏ x : E_ext, J (y x)) * (gaussDensity Q (flat y) * G_prep y)
        ∂(Measure.pi fun _ : E_ext => (volume : Measure (Fin M.dim → ℝ))) := by
    rw [← integral_indicator hB_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : y ∈ B_prod
    · rw [Set.indicator_of_mem hy, ite_eq_left hy, one_mul, hfac y hy]
    · rw [Set.indicator_of_notMem hy, ite_eq_right hy, zero_mul, zero_mul]
  rw [hsub_fac]
  have hpush_flat : ∫ y : E_ext → (Fin M.dim → ℝ),
        (if y ∈ B_prod then (1 : ℝ) else 0) *
          (∏ x : E_ext, J (y x)) * (gaussDensity Q (flat y) * G_prep y)
        ∂(Measure.pi fun _ : E_ext => (volume : Measure (Fin M.dim → ℝ))) =
      ∫ z : Fin D → ℝ,
        gaussDensity Q z *
          ((if flat.symm z ∈ B_prod then (1 : ℝ) else 0) *
            (∏ x : E_ext, J (flat.symm z x)) * G_prep (flat.symm z))
        ∂(volume : Measure (Fin D → ℝ)) := by
    rw [← hflat_mp.integral_comp flat.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [MeasurableEquiv.symm_apply_apply]
    ring
  rw [hpush_flat]
  -- Step 3: Rewrite `∫ z, gaussDensity Q z * H z ∂volume` as `gaussZ Q * ∫ z, H z ∂(centeredGaussProb Q)`
  have hgd_meas : Measurable (fun z : Fin D → ℝ => ENNReal.ofReal (gaussDensity Q z / gaussZ Q)) := by
    refine ENNReal.measurable_ofReal.comp ((?_: Continuous (gaussDensity Q)).measurable.div_const _)
    unfold gaussDensity dotProduct Matrix.mulVec
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (continuous_apply j))))
  have hlt_top : ∀ᵐ z ∂(volume : Measure (Fin D → ℝ)),
      ENNReal.ofReal (gaussDensity Q z / gaussZ Q) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold centeredGaussProb
  rw [integral_withDensity_eq_integral_toReal_smul hgd_meas hlt_top, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  have hgd_nn : 0 ≤ gaussDensity Q z / gaussZ Q := by
    unfold gaussDensity; exact div_nonneg (Real.exp_pos _).le hZ_pos.le
  rw [ENNReal.toReal_ofReal hgd_nn, smul_eq_mul]
  field_simp [hZ_pos.ne']

end PCMMassGap
