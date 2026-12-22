-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumLoc30B
public import PCMMassGap.Proofs.SectionThreeVacuumBdd30B
public import PCMMassGap.Proofs.SectionThreeOrbitAd30B
public import PCMMassGap.Proofs.SectionThreeGasExactPos30B
public import PCMMassGap.Proofs.SectionThreeGasExactProb30B
public import PCMMassGap.Proofs.SectionThreeGasExactLaw30B
import Mathlib

/-!
# Section 3, the vacuum part: multiplication of all output spins by fixed group elements

If the output spins are multiplied by `u` from the left and by `v` from the right, and the field is turned by the
adjoint action of `u`, then every row is conjugated by `u`, the fine spins are multiplied by `u` and `v`, and no
vertex changes. The law of the field is invariant under the adjoint action.

* `vac_proj_two_sided`: the nearest-point projection commutes with these multiplications inside the tube.
* `cutVertex_two`: a vertex with its cutoffs does not change. The cutoffs keep the block means inside the tube.
* `gauss_color`: the law is invariant under rotations of the colors.
* `letter_spin`: means of families of vertices are invariant.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter

variable {M : PCMGroupRep}

/-! ### 1. The projection -/

lemma frobNormSq_two_sided {N : ℕ} (U W A : Matrix (Fin N) (Fin N) ℂ) (hU : Uᴴ * U = 1) (hW : W * Wᴴ = 1) :
    frobNormSq (U * A * W) = frobNormSq A := frobInner_two_sided U W A A hU hW

/-- The projection commutes with multiplications inside the tube. -/
lemma vac_proj_two_sided {L : ℕ} (spec : GroupObsSpec M L) (u v : M.G) {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hA : ∃ g : M.G, frobNormSq (A - M.ρ g) < spec.δ ^ 2) :
    spec.proj (M.ρ u * A * M.ρ v) = u * spec.proj A * v := by
  have hU := M.ρ_unitary u
  have hV : M.ρ v * (M.ρ v)ᴴ = 1 := mul_rho_conjTranspose_oc M v
  have hdist : ∀ g : M.G, frobNormSq (M.ρ u * A * M.ρ v - M.ρ (u * g * v)) = frobNormSq (A - M.ρ g) := fun g => by
    rw [map_mul, map_mul, ← sub_mul, ← mul_sub]
    exact frobNormSq_two_sided _ _ _ hU hV
  have hback : ∀ g : M.G, g = u * (u⁻¹ * g * v⁻¹) * v := fun g => by group
  have hA' : ∃ g : M.G, frobNormSq (M.ρ u * A * M.ρ v - M.ρ g) < spec.δ ^ 2 := by
    obtain ⟨g, hg⟩ := hA
    exact ⟨u * g * v, by rwa [hdist]⟩
  refine spec.proj_unique _ hA' _ _ (spec.proj_nearest _ hA') fun g => ?_
  rw [hdist, hback g, hdist]
  exact spec.proj_nearest _ hA _

/-- The projection of a group element. -/
lemma proj_rho {L : ℕ} (spec : GroupObsSpec M L) (g : M.G) : spec.proj (M.ρ g) = g := by
  have h0 : frobNormSq (M.ρ g - M.ρ g) = 0 := by rw [sub_self]; simp [frobNormSq, frobInner]
  have hA : ∃ g' : M.G, frobNormSq (M.ρ g - M.ρ g') < spec.δ ^ 2 := ⟨g, by rw [h0]; exact pow_pos spec.hδ_pos 2⟩
  refine spec.proj_unique _ hA _ _ (spec.proj_nearest _ hA) fun g' => ?_
  rw [h0]
  exact frobNormSq_nonneg_oc _

/-! ### 2. The rows -/

section Rows

variable {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m] (u v : M.G) (V : TorusConfig M m)

/-- All output spins multiplied by fixed elements. -/
def twoS {S : Type*} (u v : M.G) (V : S → M.G) : S → M.G := fun x => u * V x * v

lemma rho_twoS {S : Type*} (W : S → M.G) (x : S) : M.ρ (twoS u v W x) = M.ρ u * M.ρ (W x) * M.ρ v := by
  unfold twoS; rw [map_mul, map_mul]

lemma sum_two_sided {κ : Type*} {N : ℕ} (s : Finset κ) (c : κ → ℂ) (A : κ → Matrix (Fin N) (Fin N) ℂ)
    (U W : Matrix (Fin N) (Fin N) ℂ) : ∑ k ∈ s, c k • (U * A k * W) = U * (∑ k ∈ s, c k • A k) * W := by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul]

lemma smul_two_sided {N : ℕ} (c : ℂ) (A U W : Matrix (Fin N) (Fin N) ℂ) : c • (U * A * W) = U * (c • A) * W := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

lemma coarseStack_two (E : CoarseRow m) :
    𝒮.coarseStack m (twoS u v V) E = M.ρ u * 𝒮.coarseStack m V E * M.ρ v := by
  unfold StepModel.coarseStack
  simp only [rho_twoS]
  rw [sum_two_sided, smul_two_sided]

lemma nuOf_two (f : FineRow m L) : 𝒮.nuOf m (𝒮.coarseStack m (twoS u v V)) f =
    M.ρ u * 𝒮.nuOf m (𝒮.coarseStack m V) f * M.ρ v := by
  unfold StepModel.nuOf
  simp only [coarseStack_two]
  exact sum_two_sided _ _ _ _ _

lemma wOf_two (o : ObsRow m) : 𝒮.wOf m (𝒮.coarseStack m (twoS u v V)) o =
    M.ρ u * 𝒮.wOf m (𝒮.coarseStack m V) o * M.ρ v := by
  unfold StepModel.wOf
  simp only [coarseStack_two]
  exact sum_two_sided _ _ _ _ _

variable (q : TorusConfig M (m * L))

lemma fineStack_two (f : FineRow m L) : 𝒮.fineStack m (twoS u v q) f = M.ρ u * 𝒮.fineStack m q f * M.ρ v := by
  unfold StepModel.fineStack
  simp only [rho_twoS]
  rw [sum_two_sided, smul_two_sided]

lemma blockMean_two (Y : TorusSite m) : 𝒮.blockMean m (twoS u v q) Y = M.ρ u * 𝒮.blockMean m q Y * M.ρ v := by
  unfold StepModel.blockMean blockMatrixMean readTorusBlock
  simp only [rho_twoS]
  exact sum_two_sided _ _ _ _ _

lemma row_two {N : ℕ} (U Q W A : Matrix (Fin N) (Fin N) ℂ) (hW : W * Wᴴ = 1) :
    U * A * W * (U * Q * W)ᴴ = U * (A * Qᴴ) * Uᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc _ = U * A * (W * Wᴴ) * Qᴴ * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma resF_two (f : FineRow m L) : 𝒮.resF m (twoS u v V) (twoS u v q) f =
    M.ρ u * 𝒮.resF m V q f * (M.ρ u)ᴴ := by
  unfold StepModel.resF
  rw [fineStack_two, nuOf_two, rho_twoS, ← sub_mul, ← mul_sub]
  exact row_two _ _ _ _ (mul_rho_conjTranspose_oc M v)

/-- The block mean lies in the tube of the projection. -/
def InTube (Y : TorusSite m) : Prop := ∃ g : M.G, frobNormSq (𝒮.blockMean m q Y - M.ρ g) < 𝒮.spec.δ ^ 2

variable {q}

lemma proj_mean_two {Y : TorusSite m} (h : InTube 𝒮 m q Y) :
    M.ρ (𝒮.spec.proj (𝒮.blockMean m (twoS u v q) Y)) = M.ρ u * M.ρ (𝒮.spec.proj (𝒮.blockMean m q Y)) * M.ρ v := by
  rw [blockMean_two, vac_proj_two_sided 𝒮.spec u v h, map_mul, map_mul]

lemma resO_two {o : ObsRow m} (h : InTube 𝒮 m q (coarseTurn m o.1 o.2)) :
    𝒮.resO m (twoS u v V) (twoS u v q) o = M.ρ u * 𝒮.resO m V q o * (M.ρ u)ᴴ := by
  unfold StepModel.resO
  rw [proj_mean_two 𝒮 m u v h, wOf_two, rho_twoS, ← sub_mul, ← mul_sub, smul_two_sided, ← sub_mul, ← mul_sub]
  exact row_two _ _ _ _ (mul_rho_conjTranspose_oc M v)

lemma projError_two {Y : TorusSite m} (h : InTube 𝒮 m q Y) :
    𝒮.projError m (twoS u v q) Y = M.ρ u * 𝒮.projError m q Y * M.ρ v := by
  unfold StepModel.projError
  rw [proj_mean_two 𝒮 m u v h, blockMean_two, ← sub_mul, ← mul_sub]

/-- The block mean of the block spins. -/
lemma blockMean_base (Y : TorusSite m) : 𝒮.blockMean m (StepModel.baseCfg (L := L) m V) Y = M.ρ (V Y) := by
  unfold StepModel.blockMean blockMatrixMean readTorusBlock StepModel.baseCfg
  have h1 : ∀ p : Fin L × Fin L, blockOfFine m L (vac_pt m L Y p) = Y := fun p => vac_blockOf_pt Y p
  have h2 : ∑ p : Fin L × Fin L, (𝒮.spec.b_wt p : ℂ) • M.ρ (V Y) = M.ρ (V Y) := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, 𝒮.spec.hb_sum, Complex.ofReal_one, one_smul]
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h2
  exact congrArg (fun Z => (𝒮.spec.b_wt p : ℂ) • M.ρ (V Z)) (h1 p)

lemma inTube_base (Y : TorusSite m) : InTube 𝒮 m (StepModel.baseCfg (L := L) m V) Y :=
  ⟨V Y, by rw [blockMean_base, sub_self]; simpa [frobNormSq, frobInner] using pow_pos 𝒮.spec.hδ_pos 2⟩

lemma base_two : StepModel.baseCfg (L := L) m (twoS u v V) = twoS u v (StepModel.baseCfg (L := L) m V) := rfl

end Rows

/-! ### 3. The angles -/

/-- The adjoint action on one coordinate, as a linear form. -/
noncomputable def adLin (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (u : M.G) (a : Fin M.dim) :
    (Fin M.dim → ℝ) →ₗ[ℝ] ℝ where
  toFun x := adAct T u x a
  map_add' x y := adAct_add u x y a
  map_smul' c x := adAct_smul u c x a

/-- The exponential of a turned angle. -/
lemma expG_adAct {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T) (u : M.G)
    (x : Fin M.dim → ℝ) : expG M T (adAct T u x) = u * expG M T x * u⁻¹ := by
  apply M.ρ_faithful
  rw [map_mul, map_mul, hT.rho_expG_eq, hT.rho_expG_eq, expMat_adAct hT, rho_inv_oc]

lemma sum_sq_adAct {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T) (u : M.G)
    (x y : Fin M.dim → ℝ) : ∑ a, (adAct T u x a + adAct T u y a) ^ 2 = ∑ a, (x a + y a) ^ 2 := by
  have h1 := sum_adAct_mul hT u (fun b => x b + y b) (fun b => x b + y b)
  simp only [adAct_add, ← sq] at h1
  exact h1

section Angles

variable {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m] (u v : M.G) (V : TorusConfig M m)
  (hT : IsLieFrame M 𝒮.T)

/-- The field turned by the adjoint action in the colors. -/
noncomputable def rotZ {S : Type*} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (u : M.G)
    (Z : EuclideanSpace ℝ (S × Fin M.dim)) : EuclideanSpace ℝ (S × Fin M.dim) :=
  WithLp.toLp 2 fun p => adAct T u (fun b => Z (p.1, b)) p.2

include hT

lemma affF_two (f : FineRow m L) : 𝒮.affF m (twoS u v V) f = adAct 𝒮.T u (𝒮.affF m V f) := by
  funext a
  unfold StepModel.affF
  rw [base_two, resF_two]
  exact frobInner_conj hT u _ a

lemma affO_two (o : ObsRow m) : 𝒮.affO m (twoS u v V) o = adAct 𝒮.T u (𝒮.affO m V o) := by
  funext a
  unfold StepModel.affO
  rw [base_two, resO_two 𝒮 m u v V (inTube_base 𝒮 m V _)]
  exact frobInner_conj hT u _ a

lemma affGrad_two (x : TorusSite (m * L)) : 𝒮.affGrad m (twoS u v V) x = adAct 𝒮.T u (𝒮.affGrad m V x) := by
  have h1 : ∀ W : TorusConfig M m, 𝒮.affGrad m W x = StepModel.rowWeight • (∑ f : FineRow m L,
      ∑ y : TorusSite (m * L), if fineTurn m L f.1 y = x then 𝒮.kerX m f.2 y • 𝒮.affF m W f else 0) -
      StepModel.rowWeight • ∑ o : ObsRow m, torusQ smoothL5Profile1D L m (coarseTurn m o.1 o.2) x • 𝒮.affO m W o :=
    fun W => by
      funext a
      unfold StepModel.affGrad
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      congr 2
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> rfl
  funext a
  rw [h1, h1]
  change _ = adLin 𝒮.T u a _
  rw [map_sub, map_smul, map_smul, map_sum, map_sum]
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, map_sum, map_smul, affF_two 𝒮 m u v V hT,
    affO_two 𝒮 m u v V hT]
  congr 2
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [map_smul]; rfl
  · rw [map_zero]; rfl

lemma predMean_two (x : TorusSite (m * L)) : 𝒮.predMean m (twoS u v V) x = adAct 𝒮.T u (𝒮.predMean m V x) := by
  have h1 : ∀ W : TorusConfig M m, 𝒮.predMean m W x = -∑ y : TorusSite (m * L), 𝒮.cov m x y • 𝒮.affGrad m W y :=
    fun W => by
      funext a
      simp only [StepModel.predMean, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  funext a
  rw [h1, h1]
  change _ = adLin 𝒮.T u a _
  rw [map_neg, map_sum]
  simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul, affGrad_two 𝒮 m u v V hT]
  rfl

variable (b : ℝ) (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim))

lemma angle_two (x : TorusSite (m * L)) :
    𝒮.angle m b (twoS u v V) (rotZ 𝒮.T u Z) x = adAct 𝒮.T u (𝒮.angle m b V Z x) := by
  funext a
  unfold StepModel.angle
  rw [predMean_two 𝒮 m u v V hT]
  have h1 := adAct_add (T := 𝒮.T) u (𝒮.predMean m V x) (fun b' => Real.sqrt b⁻¹ * Z (x, b')) a
  have h2 := adAct_smul (T := 𝒮.T) u (Real.sqrt b⁻¹) (fun b' => Z (x, b')) a
  rw [h2] at h1
  exact h1.symm

lemma spin_two : 𝒮.spin m b (twoS u v V) (rotZ 𝒮.T u Z) = twoS u v (𝒮.spin m b V Z) := by
  funext x
  unfold StepModel.spin twoS
  have h1 := angle_two 𝒮 m u v V hT b Z x
  unfold twoS at h1
  rw [h1, expG_adAct hT]
  group

omit hT in
lemma linF_two (ξ : TorusSite (m * L) → Fin M.dim → ℝ) (f : FineRow m L) :
    𝒮.linF m (fun x => adAct 𝒮.T u (ξ x)) f = adAct 𝒮.T u (𝒮.linF m ξ f) := by
  have h1 : ∀ ξ : TorusSite (m * L) → Fin M.dim → ℝ, 𝒮.linF m ξ f =
      StepModel.rowWeight • ∑ y : TorusSite (m * L), 𝒮.kerX m f.2 y • ξ (fineTurn m L f.1 y) := fun ξ => by
    funext a
    simp only [StepModel.linF, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  funext a
  rw [h1, h1]
  change _ = adLin 𝒮.T u a _
  rw [map_smul, map_sum]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, map_smul]
  rfl

omit hT in
lemma linO_two (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ξ : TorusSite (m * L) → Fin M.dim → ℝ)
    (o : ObsRow m) : StepModel.linO (M := M) (L := L) m (fun x => adAct T u (ξ x)) o =
      adAct T u (StepModel.linO (M := M) (L := L) m ξ o) := by
  have h1 : ∀ ξ : TorusSite (m * L) → Fin M.dim → ℝ, StepModel.linO (M := M) (L := L) m ξ o =
      -(StepModel.rowWeight • ∑ x : TorusSite (m * L),
        torusQ smoothL5Profile1D L m (coarseTurn m o.1 o.2) x • ξ x) := fun ξ => by
    funext a
    simp only [StepModel.linO, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  funext a
  rw [h1, h1]
  change _ = adLin T u a _
  rw [map_neg, map_smul, map_sum]
  simp only [Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, map_smul]
  rfl

/-- The blocks whose projected mean enters a vertex. -/
def NeedTube (i : StepModel.VacIdx m L) (Y : TorusSite m) : Prop :=
  match i with
  | .inl (.inr o) => Y = coarseTurn m o.1 o.2
  | .inr (.inl E) => ∃ W, 𝒮.kerMc m W E.2 ≠ 0 ∧ Y = coarseTurn m E.1 W
  | _ => False

/-- **A vertex does not change.** -/
theorem vertex_two (hlist : ∀ q : LatticeSite → M.G, listsAt 𝒮.T 𝒮.lists b 𝒮.listCut (fun x => u * q x * v) =
      listsAt 𝒮.T 𝒮.lists b 𝒮.listCut q) (i : StepModel.VacIdx m L)
    (htube : ∀ Y, NeedTube 𝒮 m i Y → InTube 𝒮 m (𝒮.spin m b V Z) Y) :
    𝒮.vertex m b (twoS u v V) (rotZ 𝒮.T u Z) i = 𝒮.vertex m b V Z i := by
  have hang : 𝒮.angle m b (twoS u v V) (rotZ 𝒮.T u Z) = fun x => adAct 𝒮.T u (𝒮.angle m b V Z x) :=
    funext fun x => angle_two 𝒮 m u v V hT b Z x
  have hpred : 𝒮.predMean m (twoS u v V) = fun x => adAct 𝒮.T u (𝒮.predMean m V x) :=
    funext fun x => predMean_two 𝒮 m u v V hT x
  have hspin := spin_two 𝒮 m u v V hT b Z
  have hU := M.ρ_unitary u
  have hUs : (M.ρ u)ᴴ * ((M.ρ u)ᴴ)ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hU
  rcases i with ((f | o) | E | (f | o) | x | x)
  · simp only [StepModel.vertex]
    rw [hspin, hang, resF_two, frobNormSq_two_sided _ _ _ hU hUs, linF_two, affF_two 𝒮 m u v V hT, sum_sq_adAct hT]
  · simp only [StepModel.vertex]
    rw [hspin, hang, resO_two 𝒮 m u v V (htube _ rfl), frobNormSq_two_sided _ _ _ hU hUs, linO_two,
      affO_two 𝒮 m u v V hT, sum_sq_adAct hT]
  · simp only [StepModel.vertex]
    rw [hspin, coarseStack_two]
    have h1 : ∀ Y : TorusSite m, (𝒮.kerMc m Y E.2 : ℂ) • (((StepModel.rowWeight : ℝ) : ℂ) •
        𝒮.projError m (twoS u v (𝒮.spin m b V Z)) (coarseTurn m E.1 Y)) = M.ρ u * ((𝒮.kerMc m Y E.2 : ℂ) •
          (((StepModel.rowWeight : ℝ) : ℂ) • 𝒮.projError m (𝒮.spin m b V Z) (coarseTurn m E.1 Y))) * M.ρ v :=
      fun Y => by
        by_cases hY : 𝒮.kerMc m Y E.2 = 0
        · rw [hY, Complex.ofReal_zero, zero_smul, zero_smul, mul_zero, zero_mul]
        · rw [projError_two 𝒮 m u v (htube _ ⟨Y, hY, rfl⟩), smul_two_sided, smul_two_sided]
    rw [Finset.sum_congr rfl fun Y _ => h1 Y, ← Finset.sum_mul, ← Finset.mul_sum,
      frobInner_two_sided _ _ _ _ hU (mul_rho_conjTranspose_oc M v)]
  · simp only [StepModel.vertex]
    rw [hpred, linF_two, affF_two 𝒮 m u v V hT, sum_sq_adAct hT]
  · simp only [StepModel.vertex]
    rw [hpred, linO_two, affO_two 𝒮 m u v V hT, sum_sq_adAct hT]
  · simp only [StepModel.vertex]
    rw [hspin]
    exact hlist _
  · have h1 := logHaar_adAct hT u (𝒮.angle m b V Z x)
    have h2 : ∀ (W : TorusConfig M m) (Z' : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)),
        𝒮.vertex m b W Z' (.inr (.inr (.inr (.inr x)))) = logHaar M 𝒮.T (𝒮.angle m b W Z' x) := fun W Z' => rfl
    rw [h2, h2, hang]
    exact h1

lemma angleCut_two (ρ : ℝ) (x : Fin M.dim → ℝ) :
    StepModel.angleCut ρ (adAct 𝒮.T u x) = StepModel.angleCut ρ x := by
  unfold StepModel.angleCut
  have h1 := sum_adAct_mul hT u x x
  simp only [← sq] at h1
  rw [h1]

/-- **A vertex with its cutoffs does not change,** if small angles keep the block means inside the tube. -/
theorem cutVertex_two {R : ℕ} {t : ℝ} (hRt : 0 < R * t)
    (hlist : ∀ q : LatticeSite → M.G, listsAt 𝒮.T 𝒮.lists b 𝒮.listCut (fun x => u * q x * v) =
      listsAt 𝒮.T 𝒮.lists b 𝒮.listCut q) (i : StepModel.VacIdx m L)
    (htube : (∀ x ∈ reachS (L := L) m R i, ∀ a, |𝒮.angle m b V Z x a| ≤ 2 * (R * t)) →
      ∀ Y, NeedTube 𝒮 m i Y → InTube 𝒮 m (𝒮.spin m b V Z) Y) :
    𝒮.cutVertex m R t b (twoS u v V) i (rotZ 𝒮.T u Z) = 𝒮.cutVertex m R t b V i Z := by
  change (∏ x ∈ reachS (L := L) m R i, StepModel.angleCut (R * t) _) * _ =
    (∏ x ∈ reachS (L := L) m R i, StepModel.angleCut (R * t) _) * _
  have h1 : ∏ x ∈ reachS (L := L) m R i, StepModel.angleCut (R * t)
      (𝒮.angle m b (twoS u v V) (rotZ 𝒮.T u Z) x) =
      ∏ x ∈ reachS (L := L) m R i, StepModel.angleCut (R * t) (𝒮.angle m b V Z x) :=
    Finset.prod_congr rfl fun x _ => by rw [angle_two 𝒮 m u v V hT b Z x, angleCut_two 𝒮 u hT]
  rw [h1]
  by_cases h0 : ∏ x ∈ reachS (L := L) m R i, StepModel.angleCut (R * t) (𝒮.angle m b V Z x) = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [vertex_two 𝒮 m u v V hT b Z hlist i (htube fun x hx a =>
      abs_le_of_angleCut hRt (Finset.prod_ne_zero_iff.mp h0 x hx) a)]

end Angles

end PCMMassGap
