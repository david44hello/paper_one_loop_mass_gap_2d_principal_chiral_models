-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasDefs30B
public import PCMMassGap.Proofs.SectionThreeGasNums30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsAff30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsAlong30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsMean30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsMove30B
import Mathlib

/-!
# Section 3, the gas of one step: the predicted angles and the fine spins along moved output spins

`v1.tex` lines 1023-1066. Shared by all classes of letters in `letter_envelope`. The regions are stated in coarse
units: a row reads the output spins within `R' / 8`, a prediction within `R' / 4` of its block.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

/-- The claim of `letter_envelope` for one letter: size for every pattern, eight derivatives for the empty
pattern. -/
def GasData.LetterBound {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (α : Atom m 𝒟.L) : Prop :=
  (∀ τ : ℝ, τ = 𝒟.t' ∨ τ = 4 * 𝒟.t' → ∀ (Pt : Finset (Seed m 𝒟.L)), 𝒟.Free m Pt α →
    ∀ V : TorusConfig M m, (∀ e : TorusBond m, bondEnd1 e ∈ 𝒟.supp m α → bondEnd2 e ∈ 𝒟.supp m α →
      (.inr (.inr e) : Seed m 𝒟.L) ∉ Pt → torusBondChord M m V e ≤ τ) →
    ∀ u tag Z, |𝒟.atomVal m τ Pt V u tag Z α| ≤
      𝒟.maj m α / 2 * Real.exp (𝒟.growth m α * 𝒟.fieldSq m α Z)) ∧
  ∀ (B : ℝ), 1 ≤ B → ∀ (r : ℕ)
    (v : Fin r → TorusSite m → Fin M.dim → ℝ) (z : Fin r → GasData.Field M m 𝒟.L),
    (∀ i, ∀ Y ∈ 𝒟.supp m α, ∑ a, v i Y a ^ 2 ≤ (𝒟.t' * B) ^ 2) →
    (∀ i x, blockOfFine m 𝒟.L x ∈ 𝒟.supp m α → ∑ a, z i (x, a) ^ 2 ≤ (𝒟.p * B) ^ 2) →
    ∀ V : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.t') (𝒟.supp m α) V → ∀ u tag Z,
      ContDiffAt ℝ 8 (fun θ : Fin r → ℝ =>
        𝒟.atomVal m (4 * 𝒟.t') ∅ (moveCfg M 𝒟.T v θ V) u tag (Z + ∑ i, θ i • z i) α) 0 ∧
      (r ≤ 8 → |iteratedFDeriv ℝ r (fun θ : Fin r → ℝ =>
        𝒟.atomVal m (4 * 𝒟.t') ∅ (moveCfg M 𝒟.T v θ V) u tag (Z + ∑ i, θ i • z i) α) 0
          (fun i => Pi.single i 1)| ≤
        B ^ 8 * (𝒟.maj m α / 2) * Real.exp (𝒟.growth m α * 𝒟.fieldSq m α Z))

/-- **Affine rows.** They read the output spins near their cell only, have size at most `R² t'`, and each derivative
costs a factor `R B`. Reason: a row is a sum of kernels against differences of nearby spins, the kernels have
range `r_* = R / 1000` and bounded moments, and constants are annihilated up to `exp(-c R)`. At angle zero the
block mean is the block spin itself, so the projection drops out. -/
theorem aff_along (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (i : GasData.Row m 𝒟.L) (X : Finset (TorusSite m)),
      (∀ x ∈ GasData.rowCell i, ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 8 → Y ∈ X) →
      ∀ B : ℝ, 1 ≤ B → ∀ (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ),
        (∀ k, ∀ Y ∈ X, ∑ a, v k Y a ^ 2 ≤ (𝒟.t' * B) ^ 2) →
        ∀ V : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.t') X V →
          ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => 𝒟.affRow m (moveCfg M 𝒟.T v θ V) i) 0 ∧
          (r ≤ 8 → ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun θ : Fin r → ℝ =>
            𝒟.affRow m (moveCfg M 𝒟.T v θ V) i) 0‖ ≤ (𝒟.R * B) ^ j * (𝒟.R ^ 2 * 𝒟.t')) := by
  obtain ⟨A₁, haff⟩ := GasData.spin_aff hT K σ
  refine (spin_regime M hM T ch K d0 σ fun L fam => |A₁ L fam| + 100).mono ?_
  rintro 𝒟 ⟨hD, -⟩ m _ - i X hX B hB r v hv V hV
  have hmax := le_max_right 1 (|A₁ 𝒟.L 𝒟.fam| + 100)
  have hA0 := abs_nonneg (A₁ 𝒟.L 𝒟.fam)
  have hD₁ : 𝒟.Nums T K (max 1 (A₁ 𝒟.L 𝒟.fam)) 1 := hD.spin_anti (le_max_left _ _)
    (max_le (le_max_left _ _) (by have := le_abs_self (A₁ 𝒟.L 𝒟.fam); linarith))
  have hreg := GasData.spin_aff_region hD (by linarith)
  obtain ⟨x₀, hx₀⟩ := 𝒟.exists_rowCell m i
  have hmem : ∀ Y, torusSiteDist m Y (GasData.refRow i) ≤ 𝒟.R' / 8 → Y ∈ X := fun Y hY =>
    hX x₀ hx₀ Y (by rw [𝒟.block_rowCell m hx₀, torusSiteDist_symm]; exact hY)
  obtain ⟨-, h⟩ := haff 𝒟 hD₁ m i V fun z d hz => by
    refine (hV (z, d) (hmem z (by omega)) (hmem _ ?_)).le
    have h1 := torusSiteDist_triangle m (z + bondStep m d) z (GasData.refRow i)
    have h2 := spin_dist_step m z d
    rw [torusSiteDist_symm] at h2
    change torusSiteDist m (z + bondStep m d) _ ≤ _
    omega
  obtain ⟨h1, h2⟩ := h B hB r v fun k Y hY => hv k Y (hmem Y (by omega))
  exact ⟨h1.contDiffAt, h2⟩

/-- **Angles without the field, for every pattern of seeds.** On the exterior this is the predicted angle, on the
frozen sites the frozen angle with its cutoff. From `aff_along`, the bounded entries of the window covariance
(`abs_winCov_le`) and of the kernels, and the smooth chart. The frozen angle is a smooth function of `V`, because
its cutoff vanishes long before the edge of the chart. -/
theorem ang_along (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (Pt : Finset (Seed m 𝒟.L)) (x : TorusSite (m * 𝒟.L)) (X : Finset (TorusSite m)),
      (∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 4 → Y ∈ X) →
      ∀ B : ℝ, 1 ≤ B → ∀ (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ),
        (∀ k, ∀ Y ∈ X, ∑ a, v k Y a ^ 2 ≤ (𝒟.t' * B) ^ 2) →
        ∀ V : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.t') X V → ∀ u,
          ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => 𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u 0 x) 0 ∧
          (r ≤ 8 → ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun θ : Fin r → ℝ =>
            𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u 0 x) 0‖ ≤ (𝒟.R * B) ^ j * (𝒟.R ^ 9 * 𝒟.t)) := by
  obtain ⟨A₁, hmean⟩ := GasData.spin_mean hT ch K σ
  obtain ⟨A₂, hA₂, hhole⟩ := GasData.spin_hole hT ch K σ
  refine (spin_regime M hM T ch K d0 σ fun L fam => |A₁ L fam| + A₂ + 100).mono ?_
  rintro 𝒟 ⟨hD, hch⟩ m _ - Pt x X hX B hB r v hv V hV u
  have hmax := le_max_right 1 (|A₁ 𝒟.L 𝒟.fam| + A₂ + 100)
  have hA0 := abs_nonneg (A₁ 𝒟.L 𝒟.fam)
  have hD₁ : 𝒟.Nums T K (max 1 (A₁ 𝒟.L 𝒟.fam)) 1 := hD.spin_anti (le_max_left _ _)
    (max_le (le_max_left _ _) (by have := le_abs_self (A₁ 𝒟.L 𝒟.fam); linarith))
  have hD₂ : 𝒟.Nums T K A₂ 1 := hD.spin_anti hA₂ (by linarith)
  have hreg := GasData.spin_mean_region hD (by linarith)
  have hmem : ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 4 * kernelRange 𝒟.R + 4 → Y ∈ X :=
    fun Y hY => hX Y (by omega)
  have hbond : ∀ (z : TorusSite m) (d : Bool), torusSiteDist m (blockOfFine m 𝒟.L x) z ≤ 4 * kernelRange 𝒟.R + 4 →
      torusBondChord M m V (z, d) ≤ 4 * 𝒟.t' := fun z d hz => by
    refine (hV (z, d) (hmem z hz) (hX _ ?_)).le
    have h1 := torusSiteDist_triangle m (blockOfFine m 𝒟.L x) z (z + bondStep m d)
    have h2 := spin_dist_step m z d
    change torusSiteDist m _ (z + bondStep m d) ≤ _
    omega
  by_cases hx : x ∈ 𝒟.hole m Pt
  · have hform : (fun θ : Fin r → ℝ => 𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u 0 x) =
        fun θ => 𝒟.holeAngle m Pt (moveCfg M 𝒟.T v θ V) u x := funext fun θ => 𝒟.spin_ang_zero_hole m _ u hx
    obtain ⟨h1, h2⟩ := hhole 𝒟 hD₂ hch m Pt V u x B hB r v fun k => hv k _
      (hmem _ (by rw [torusSiteDist_self]; exact Nat.zero_le _))
    rw [hform]
    refine ⟨h1, fun hr j hj => (h2 hr j hj).trans ?_⟩
    have hR1 : (1 : ℝ) ≤ 𝒟.R := hD.one_le_A.trans hD.A_le_R
    have ht := hD.t_pos.le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR1 (by norm_num)) ht)
      (by positivity)
  · have hform : (fun θ : Fin r → ℝ => 𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u 0 x) =
        fun θ => 𝒟.mean m Pt (moveCfg M 𝒟.T v θ V) u x := funext fun θ => 𝒟.spin_ang_zero_ext m _ u hx
    rw [hform]
    exact (hmean 𝒟 hD₁ hch m Pt x V u).2 hbond B hB r v fun k Y hY => hv k Y (hmem Y hY)

/-- **Predicted angles of the empty pattern**, from `aff_along` and the bounded row sums of the window
covariance and of the kernels. The special case of `ang_along` without seeds. -/
theorem mean_along (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (x : TorusSite (m * 𝒟.L)) (X : Finset (TorusSite m)),
      (∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 4 → Y ∈ X) →
      ∀ B : ℝ, 1 ≤ B → ∀ (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ),
        (∀ k, ∀ Y ∈ X, ∑ a, v k Y a ^ 2 ≤ (𝒟.t' * B) ^ 2) →
        ∀ V : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.t') X V → ∀ u,
          ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => 𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x) 0 ∧
          (r ≤ 8 → ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun θ : Fin r → ℝ =>
            𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x) 0‖ ≤ (𝒟.R * B) ^ j * (𝒟.R ^ 9 * 𝒟.t)) := by
  refine (ang_along M hM T hT ch K hd0 hd0_lt hσ).mono ?_
  intro 𝒟 h m _ hm x X hX B hB r v hv V hV u
  have h1 := h m hm ∅ x X hX B hB r v hv V hV u
  have hx : x ∉ 𝒟.hole m ∅ := by rw [𝒟.hole_empty m]; exact Finset.notMem_empty x
  have hform : (fun θ : Fin r → ℝ => 𝒟.ang m ∅ (moveCfg M 𝒟.T v θ V) u 0 x) =
      fun θ => 𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x := funext fun θ => 𝒟.spin_ang_zero_ext m _ u hx
  rw [hform] at h1
  exact h1

/-- **Fine spins of the empty pattern along moved output spins and a moved field.** The fine spin at `x` moves on
the left by `exp(y θ)`, where `y` has the scale `t` and each derivative costs a factor `R¹² B exp(R |ξ|)`, with
`ξ` the angle at `x`. As long as `|ξ| ≤ 4 R t` the exponential is at most `2`. Letters without a cutoff of the
angles pay it with their Gaussian growth: `exp(8 R |Z| / √b) ≤ 2 exp(R⁻⁴ |Z|² / 8)`, because `b` is far larger
than every power of `R`. From `mean_along`, a smooth logarithm near the identity (`LogCurve.exists_smooth_log`) and
`exp X = exp(X / n)ⁿ` for the derivatives of the exponential at a large angle. With `C8Bound.along` this gives
the derivatives of every regular function of the fine spins. -/
theorem spins_along (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (x : TorusSite (m * 𝒟.L)) (X : Finset (TorusSite m)),
      (∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 4 → Y ∈ X) →
      ∀ B : ℝ, 1 ≤ B → ∀ (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ)
        (z : Fin r → GasData.Field M m 𝒟.L),
        (∀ k, ∀ Y ∈ X, ∑ a, v k Y a ^ 2 ≤ (𝒟.t' * B) ^ 2) →
        (∀ k, ∑ a, z k (x, a) ^ 2 ≤ (𝒟.p * B) ^ 2) →
        ∀ V : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.t') X V → ∀ u (Z : GasData.Field M m 𝒟.L),
          ∃ y : (Fin r → ℝ) → EuclideanSpace ℝ (Fin M.dim), ContDiffAt ℝ 8 y 0 ∧ y 0 = 0 ∧
            (∀ᶠ θ in 𝓝 0, 𝒟.spins m ∅ (moveCfg M 𝒟.T v θ V) u (Z + ∑ k, θ k • z k) x =
              expG M 𝒟.T (y θ) * 𝒟.spins m ∅ V u Z x) ∧
            (r ≤ 8 → ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j y 0‖ ≤
              (𝒟.R ^ 12 * B * Real.exp (𝒟.R * ‖𝒟.ang m ∅ V u Z x‖)) ^ j * 𝒟.t) := by
  obtain ⟨C, hC1, hmove⟩ := GasData.spin_move hT ch K σ
  refine ((mean_along M hM T hT ch K hd0 hd0_lt hσ).and (spin_regime M hM T ch K d0 σ fun _ _ => C)).mono ?_
  rintro 𝒟 ⟨hmean, hD, -⟩ m _ hm x X hX B hB r v z hv hz V hV u Z
  exact hmove 𝒟 (hD.spin_anti hC1 (le_max_right _ _)) m x B hB r v z
    (fun k => hv k _ (hX _ (by rw [torusSiteDist_self]; exact Nat.zero_le _))) hz V u Z
    (hmean m hm x X hX B hB r v hv V hV u)

/-- **Size of the predicted angles for every pattern.** The selected rows are farther than `5 R / 2` from every
seed, so they see good output bonds only, and the frozen angles are at most `R t`. -/
theorem mean_size (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (Pt : Finset (Seed m 𝒟.L)) (x : TorusSite (m * 𝒟.L)) (X : Finset (TorusSite m)),
      (∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 4 → Y ∈ X) →
      ∀ V : TorusConfig M m, (∀ e : TorusBond m, bondEnd1 e ∈ X → bondEnd2 e ∈ X →
        (.inr (.inr e) : Seed m 𝒟.L) ∉ Pt → torusBondChord M m V e ≤ 4 * 𝒟.t') →
      ∀ u, ‖𝒟.mean m Pt V u x‖ ≤ 𝒟.R ^ 9 * 𝒟.t := by
  obtain ⟨A₁, hmean⟩ := GasData.spin_mean hT ch K σ
  refine (spin_regime M hM T ch K d0 σ fun L fam => |A₁ L fam| + 5 * (L : ℝ) + 100).mono ?_
  rintro 𝒟 ⟨hD, hch⟩ m _ - Pt x X hX V hV u
  have hmax := le_max_right 1 (|A₁ 𝒟.L 𝒟.fam| + 5 * (𝒟.L : ℝ) + 100)
  have hA0 := abs_nonneg (A₁ 𝒟.L 𝒟.fam)
  have hL0 : (0 : ℝ) ≤ 𝒟.L := Nat.cast_nonneg _
  have hD₁ : 𝒟.Nums T K (max 1 (A₁ 𝒟.L 𝒟.fam)) 1 := hD.spin_anti (le_max_left _ _)
    (max_le (le_max_left _ _) (by have := le_abs_self (A₁ 𝒟.L 𝒟.fam); linarith))
  have hreg := GasData.spin_mean_region hD (by linarith)
  have hk : 𝒟.spinAffRange ≤ 2 * kernelRange 𝒟.R + 3 := by
    have h3 : kernelRange 𝒟.R / 𝒟.L ≤ kernelRange 𝒟.R := Nat.div_le_self _ _
    unfold GasData.spinAffRange; omega
  refine (hmean 𝒟 hD₁ hch m Pt x V u).1 fun i hsel hi z d hz => ?_
  have h1 := torusSiteDist_triangle m (blockOfFine m 𝒟.L x) (GasData.refRow i) z
  rw [torusSiteDist_symm m (GasData.refRow i) z] at h1
  refine hV (z, d) (hX z (by omega)) (hX _ ?_) (GasData.spin_bond_free hD (by linarith) hsel hz d)
  have h2 := torusSiteDist_triangle m (blockOfFine m 𝒟.L x) z (z + bondStep m d)
  have h3 := spin_dist_step m z d
  change torusSiteDist m _ (z + bondStep m d) ≤ _
  omega

end PCMMassGap
