-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexDefKer30B
import Mathlib

/-!
# Section 3, the gas of one step: the numerical defect of the coarse rows

`v1.tex` lines 941-957 and 988-1011, `[SharpO4, (5.16)]`. For complete kernels `M* (X q, V - Q q) = X' V` and
`(1 - M* M) X' = 0`, so without masks the defect vanishes.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- On a coarse row without bad bonds the clipped and masked stack is the stack itself, and the retained energy is its
square. -/
def GasData.EnvGood {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (τ : ℝ) (V : TorusConfig M m) (F : CoarseRow m) :
    Prop :=
  𝒟.model.zeta m τ V F = 𝒟.model.coarseStack m V F ∧
    𝒟.model.rowEnergy 𝒟.d0 τ ((F.2.1 : ℕ) < 2) (𝒟.model.coarseMask m τ V F) (𝒟.model.coarseStack m V F) =
      frobNormSq (𝒟.model.coarseStack m V F) / 2

/-- **Rows in the window are good.** The chords there are at most the cutoff, and bonds farther away cannot violate
the mask. -/
theorem envv_good {σ : ℝ} (𝒟 : GasData M σ) (hrng : 1000 * 𝒟.L ≤ kernelRange 𝒟.R) {τ : ℝ} (hτ : 0 < τ)
    (hmask : 2 * Real.sqrt M.repDim ≤ τ * Real.exp ((𝒟.R : ℝ) / (1000 * 𝒟.L) / maskLen 𝒟.fam))
    (m : ℕ) [NeZero m] {V : TorusConfig M m} {Y₀ : TorusSite m}
    (hV : ∀ Y d, 𝒟.L * torusSiteDist m Y Y₀ ≤ 𝒟.R + 100 * 𝒟.L → torusBondChord M m V (Y, d) ≤ τ)
    {F : CoarseRow m} (hF : 2 * (𝒟.L * torusSiteDist m (coarseTurn m F.1 F.2.2) Y₀) ≤ 𝒟.R) :
    𝒟.EnvGood m τ V F := by
  have hRL := 𝒟.envv_L_le_R hrng
  have hLpos : 0 < 𝒟.L := NeZero.pos _
  have hL0 : (0 : ℝ) < 𝒟.L := by exact_mod_cast hLpos
  have hlen : 0 < maskLen 𝒟.fam := by unfold maskLen; have := 𝒟.fam.hm_op; positivity
  obtain ⟨g, i, Z⟩ := F
  simp only at hF
  -- a turned bond close to `Z` has a chord at most `τ`
  have hshort : ∀ b : TorusBond m, 𝒟.L * torusSiteDist m Z b.1 ≤ 𝒟.R / 4 + 4 * 𝒟.L →
      torusBondChord M m (fun y => V (coarseTurn m g y)) b ≤ τ := by
    intro b hb
    rw [← cBond_chord]
    refine hV (cBond m g b).1 (cBond m g b).2 ?_
    have h1 := cBond_dist g b
    rw [torusL1Dist_eq_cast] at h1
    have h1' : torusSiteDist m (coarseTurn m g b.1) (cBond m g b).1 ≤ 1 := by exact_mod_cast h1
    have h2 := torusSiteDist_triangle m (cBond m g b).1 (coarseTurn m g b.1) (coarseTurn m g Z)
    have h3 := torusSiteDist_triangle m (cBond m g b).1 (coarseTurn m g Z) Y₀
    have h4 : torusSiteDist m (coarseTurn m g b.1) (coarseTurn m g Z) = torusSiteDist m Z b.1 := by
      unfold coarseTurn; rw [torusSiteDist_squareAct, torusSiteDist_symm]
    rw [h4, torusSiteDist_symm m (cBond m g b).1 (coarseTurn m g b.1)] at h2
    have h5 : torusSiteDist m (cBond m g b).1 Y₀ ≤ 1 + torusSiteDist m Z b.1 + torusSiteDist m (coarseTurn m g Z) Y₀ := by
      omega
    have h6 := Nat.mul_le_mul_left 𝒟.L h5
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at h6
    omega
  by_cases hi : (i : ℕ) < 2
  · have hle : 𝒟.model.rowChord (𝒟.model.coarseStack m V (g, i, Z)) ≤ τ := by
      obtain ⟨j, rfl⟩ := StepModel.exists_direct hi
      have hcutL : ∀ d : ℝ, d ≤ 𝒟.L → 𝒟.model.cut d := fun d hd => by
        have h1 : (𝒟.L : ℝ) ≤ kernelRange 𝒟.R := by exact_mod_cast (by omega : 𝒟.L ≤ kernelRange 𝒟.R)
        exact hd.trans h1
      rw [𝒟.model.coarseStack_direct m hcutL V g j Z, 𝒟.model.rowChord_direct, axisStep_eq]
      have h1 := hshort (Z, decide (j = 1)) (by rw [torusSiteDist_self]; omega)
      rw [torusBondChord_eq, chordDist_symm_def] at h1
      exact h1
    constructor
    · unfold StepModel.zeta; simp only [hi, ite_true, hle]
    · unfold StepModel.rowEnergy; simp only [hi, ite_true, hle]
  · have hm : 𝒟.model.coarseMask m τ V (g, i, Z) := by
      unfold StepModel.coarseMask printedBondMask
      simp only [decide_eq_true_eq]
      intro f
      by_cases hf : 𝒟.L * torusSiteDist m Z f.1 ≤ 𝒟.R / 4 + 4 * 𝒟.L
      · refine (hshort f hf).trans (le_mul_of_one_le_right hτ.le (Real.one_le_exp ?_))
        exact div_nonneg (Nat.cast_nonneg _) hlen.le
      · refine (chordDist_le_two_sqrt_repDim M _ _).trans (hmask.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hlen.le)) hτ.le))
        have h1 := torusL1Dist_le_symmBondDist m (Z, decide (i = 3)) f
        rw [torusL1Dist_eq_cast] at h1
        have h2 : (𝒟.R : ℝ) ≤ 4 * (𝒟.L * torusSiteDist m Z f.1) := by
          exact_mod_cast (by omega : 𝒟.R ≤ 4 * (𝒟.L * torusSiteDist m Z f.1))
        have h3 : 1000000 * (𝒟.L : ℝ) ≤ 𝒟.R := by exact_mod_cast hRL
        rw [div_le_iff₀ (by positivity)]
        have h4 : (torusSiteDist m Z f.1 : ℝ) - 1 ≤ symmBondDist m (Z, decide (i = 3)) f := by linarith
        have h5 := mul_le_mul_of_nonneg_left h4 hL0.le
        change (𝒟.R : ℝ) ≤ (symmBondDist m (Z, decide (i = 3)) f : ℝ) * (1000 * 𝒟.L)
        nlinarith
    constructor
    · unfold StepModel.zeta; simp only [hi, ite_false, hm, ite_true]
    · unfold StepModel.rowEnergy; simp only [hi, ite_false, hm, ite_true]

open scoped Matrix.Norms.Operator in
/-- **The defect** without bad bonds is a combination of spins with exponentially small coefficients. -/
theorem envv_defect (hT : IsLieFrame M T) : ∃ r₁ C c : EnvConst M,
    (∀ (L : ℕ) [NeZero L] fam spec B, 0 < r₁ L fam spec B ∧ 1 ≤ C L fam spec B ∧ 0 < c L fam spec B) ∧
    ∀ {σ : ℝ} (𝒟 : GasData M σ) {B s : ℝ},
      𝒟.EnvSmall T B (r₁ 𝒟.L 𝒟.fam 𝒟.spec B) (c 𝒟.L 𝒟.fam 𝒟.spec B) s →
    ∀ (m : ℕ) [NeZero m] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {V : E → TorusConfig M m} {q : E → TorusConfig M (m * 𝒟.L)} {ξ : E → TorusSite (m * 𝒟.L) → Fin M.dim → ℝ}
      {y : E → TorusSite m → Fin M.dim → ℝ} {Y₀ : TorusSite m} {θ₀ : E} {D : ℝ} (τ : ℝ)
      (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L), EnvWin T V q ξ y Y₀ 𝒟.envRad θ₀ D s →
      (∀ᶠ θ in 𝓝 θ₀, ∀ F : CoarseRow m, 2 * (𝒟.L * torusSiteDist m (coarseTurn m F.1 F.2.2) Y₀) ≤ 𝒟.R →
        𝒟.EnvGood m τ (V θ) F) →
      ∀ F : CoarseRow m, coarseTurn m F.1 F.2.2 = Y₀ →
      EnvJet (fun θ => 𝒟.defectAt m τ (V θ) (q θ) tag F) θ₀ D
        (C 𝒟.L 𝒟.fam 𝒟.spec B * (𝒟.b * 𝒟.envTail (c 𝒟.L 𝒟.fam 𝒟.spec B))) := by
  obtain ⟨r₁, C₁, hr₁, hC₁, hcoarse⟩ := envv_coarse_win hT
  obtain ⟨r₃, C₃, hr₃, hC₃, hexp⟩ := envv_expErr T
  obtain ⟨Cf, hCf, hfrob⟩ := envv_bil_const (frobB M.repDim)
  have htube := fun (L : ℕ) (inst : NeZero L) (spec : GroupObsSpec M L) => envv_tube (L := L) hT spec
  choose rt hrt htube using htube
  have n1 := norm_nonneg (1 : EMat M.repDim)
  let K : ℝ := C₃ + ‖(1 : EMat M.repDim)‖
  have hK1 : 1 ≤ K := by simp only [K]; linarith
  let C : EnvConst M := fun L _ fam _ _ => Cf * (2 * C₁ * opC fam) * (10 * opC fam ^ 3 * L * (256 * K ^ 2))
  refine ⟨fun L inst _ spec _ => min (min r₁ r₃) (rt L inst spec), C, fun L _ fam _ _ => fam.m_op / L,
    fun L inst fam spec B => ⟨lt_min (lt_min hr₁ hr₃) (hrt L inst spec), ?_, ?_⟩, ?_⟩
  · have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
    have hO := one_le_opC fam
    have h1 : 1 ≤ 2 * C₁ * opC fam := one_le_mul_of_one_le_of_one_le (by linarith) hO
    have h2 : 1 ≤ 10 * opC fam ^ 3 * L * (256 * K ^ 2) := by
      have h3 : 1 ≤ opC fam ^ 3 := one_le_pow₀ hO
      have h4 : 1 ≤ K ^ 2 := one_le_pow₀ hK1
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hL1) (by linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCf h1) h2
  · exact div_pos fam.hm_op (by exact_mod_cast NeZero.pos L)
  intro σ 𝒟 B s hS m _ E _ _ V q ξ y Y₀ θ₀ D τ tag hw hgood F hF
  have hD := hw.D_nonneg
  have hs0 := hw.s_pos
  have hs1 := hS.s_le_one
  have hb := hS.b_pos
  have hL := hS.six_le
  have hsr : s ≤ min (min r₁ r₃) (rt 𝒟.L 𝒟.neL 𝒟.spec) := hS.s_le
  have hO := one_le_opC 𝒟.fam
  have hOp := (opC_pos 𝒟.fam).le
  have hw0 := StepModel.rowWeight_pos.le
  have hw1 := StepModel.rowWeight_le_one
  have hL1 : (1 : ℝ) ≤ 𝒟.L := by exact_mod_cast (by omega : 1 ≤ 𝒟.L)
  have hcut : ∀ d : ℝ, 𝒟.model.cut d ↔ d ≤ ((kernelRange 𝒟.R : ℕ) : ℝ) := fun d => Iff.rfl
  have hrng := hS.rng
  have hRr : 1000 * kernelRange 𝒟.R ≤ 𝒟.R := Nat.mul_div_le _ _
  have hrad : 𝒟.envRad = 𝒟.R + 4 * 𝒟.L := rfl
  set rn := kernelRange 𝒟.R with hrn
  set τ₀ := cutTail 𝒟.fam.m_op rn 𝒟.L with hτ₀
  have hτ0 : 0 < τ₀ := cutTail_pos _ _ _
  have htail : 𝒟.envTail (𝒟.fam.m_op / 𝒟.L) = τ₀ := by
    rw [hτ₀]; unfold GasData.envTail cutTail; congr 2; ring
  have hτs : τ₀ ≤ s := by
    have h1 : 𝒟.envTail (𝒟.fam.m_op / 𝒟.L) ≤ s ^ 2 := hS.tail
    rw [htail] at h1
    exact h1.trans (by rw [sq]; exact mul_le_of_le_one_left hs0.le hs1)
  obtain ⟨X, hX, hXev⟩ := hcoarse 𝒟.model hcut hw (hsr.trans ((min_le_left _ _).trans (min_le_left _ _))) F
    (by rw [hF, torusSiteDist_self, hrad]; omega)
  -- single spins of the window
  have hexp1 : ∀ {ζ : E → Fin M.dim → ℝ}, EnvJet ζ θ₀ D s → EnvJet (fun θ => expMat T (ζ θ)) θ₀ D K := by
    intro ζ hζ
    refine envv_jet_congr (envv_jet_mono hD le_rfl ?_ (envv_jet_add
      (hexp hD hs0 (hsr.trans ((min_le_left _ _).trans (min_le_right _ _))) hζ)
      (envv_jet_const hD (1 : EMat M.repDim) le_rfl))) (Eventually.of_forall fun θ => ?_)
    · have : C₃ * s ≤ C₃ := mul_le_of_le_one_right (by linarith) hs1
      simp only [K]; linarith
    · beta_reduce; abel
  have hK0 : 0 ≤ K := by linarith
  have hKK : K ≤ 256 * K ^ 2 := by nlinarith
  -- the combination of fine spins
  let α : TorusSite (m * 𝒟.L) → ℝ := fun x => StepModel.rowWeight * 𝒟.model.defFine m F.2 x
  let β : TorusSite m → ℝ := fun Z => 1 / 2 * (StepModel.rowWeight * 𝒟.model.defOut m F.2 Z)
  have hα : ∑ x, |α x| ≤ 3 * opC 𝒟.fam ^ 3 * 𝒟.L * τ₀ := by
    have h1 : ∑ x, |α x| ≤ ∑ x, |𝒟.model.defFine m F.2 x| := Finset.sum_le_sum fun x _ => by
      simp only [α]; rw [abs_mul, abs_of_nonneg hw0]; exact mul_le_of_le_one_left (abs_nonneg _) hw1
    refine h1.trans ((𝒟.model.envv_defFine_le m hcut hL F.2).trans ?_)
    have h2 : opC 𝒟.fam ^ 2 ≤ opC 𝒟.fam ^ 3 := pow_le_pow_right₀ hO (by norm_num)
    change 3 * opC 𝒟.fam ^ 2 * 𝒟.L * τ₀ ≤ _
    gcongr
  have hβ : ∑ Z, |β Z| ≤ 7 * opC 𝒟.fam ^ 3 * 𝒟.L * τ₀ := by
    have h1 : ∑ Z, |β Z| ≤ ∑ Z, |𝒟.model.defOut m F.2 Z| := Finset.sum_le_sum fun Z _ => by
      simp only [β]
      rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h2 := mul_le_of_le_one_left (abs_nonneg (𝒟.model.defOut m F.2 Z)) hw1
      linarith [abs_nonneg (𝒟.model.defOut m F.2 Z), mul_nonneg hw0 (abs_nonneg (𝒟.model.defOut m F.2 Z))]
    exact h1.trans (𝒟.model.envv_defOut_le m hcut F.2 hL)
  let P : TorusSite (m * 𝒟.L) → E → EMat M.repDim := fun x θ =>
    expMat T (ξ θ (fineTurn m 𝒟.L F.1 x)) * expMat T (y θ (blockOfFine m 𝒟.L (fineTurn m 𝒟.L F.1 x)))
  let Q : TorusSite m → E → EMat M.repDim := fun Z θ => expMat T (y θ (coarseTurn m F.1 Z))
  have hcen : blockOfFine m 𝒟.L (fineTurn m 𝒟.L F.1 (blockCorner m 𝒟.L F.2.2)) = Y₀ := by
    rw [blockOf_turn, PCMMassGap.blockOf_corner]; exact hF
  have hnearα : ∀ x, α x ≠ 0 → torusSiteDist (m * 𝒟.L) (fineTurn m 𝒟.L F.1 (blockCorner m 𝒟.L F.2.2))
      (fineTurn m 𝒟.L F.1 x) + 2 * 𝒟.L ≤ 𝒟.envRad := fun x hx => by
    have h1 := 𝒟.model.envv_near_defFine m hcut hL (e := F.2) (x := x) (fun h0 => hx (by simp only [α, h0, mul_zero]))
    have h2 : torusSiteDist (m * 𝒟.L) (fineTurn m 𝒟.L F.1 (blockCorner m 𝒟.L F.2.2)) (fineTurn m 𝒟.L F.1 x) =
        torusSiteDist (m * 𝒟.L) (blockCorner m 𝒟.L F.2.2) x := torusSiteDist_squareAct _ _ _ _
    rw [h2, hrad]; omega
  have hnearβ : ∀ Z, β Z ≠ 0 → 𝒟.L * torusSiteDist m (coarseTurn m F.1 Z) Y₀ ≤ 𝒟.envRad := fun Z hZ => by
    have h1 := 𝒟.model.envv_near_defOut m hcut (e := F.2) (Z := Z) (fun h0 => hZ (by simp only [β, h0, mul_zero]))
    have h2 : torusSiteDist m (coarseTurn m F.1 Z) Y₀ = torusSiteDist m F.2.2 Z := by
      rw [← hF]; unfold coarseTurn; rw [torusSiteDist_squareAct, torusSiteDist_symm]
    rw [h2, hrad]; omega
  have hP : ∀ x, α x ≠ 0 → EnvJet (P x) θ₀ D (256 * K ^ 2) := fun x hx => by
    have h1 := envv_jet_mul_alg hD (hexp1 (hw.ang_jet (fineTurn m 𝒟.L F.1 x) _ hcen (by have := hnearα x hx; omega)))
      (hexp1 (hw.chart_jet (blockOfFine m 𝒟.L (fineTurn m 𝒟.L F.1 x))))
    rwa [← sq] at h1
  have hQ : ∀ Z, β Z ≠ 0 → EnvJet (Q Z) θ₀ D (256 * K ^ 2) := fun Z _ =>
    envv_jet_mono hD le_rfl hKK (hexp1 (hw.chart_jet _))
  have hG : EnvJet (fun θ => ∑ x, α x • P x θ + ∑ Z, β Z • Q Z θ) θ₀ D
      (10 * opC 𝒟.fam ^ 3 * 𝒟.L * (256 * K ^ 2) * τ₀) := by
    refine envv_jet_mono hD le_rfl (le_of_eq ?_) (envv_jet_add (envv_jet_comb α hD (by positivity) hα hP)
      (envv_jet_comb β hD (by positivity) hβ hQ))
    ring
  have hfin := envv_jet_smul hD 𝒟.b (hfrob hD hX hG)
  refine envv_jet_congr (envv_jet_mono hD le_rfl ?_ hfin) ?_
  · rw [abs_of_pos hb]
    change 𝒟.b * (Cf * (C₁ * opC 𝒟.fam * (s + τ₀) * (10 * opC 𝒟.fam ^ 3 * 𝒟.L * (256 * K ^ 2) * τ₀))) ≤
      Cf * (2 * C₁ * opC 𝒟.fam) * (10 * opC 𝒟.fam ^ 3 * 𝒟.L * (256 * K ^ 2)) * (𝒟.b * 𝒟.envTail (𝒟.fam.m_op / 𝒟.L))
    rw [htail]
    have h1 : s + τ₀ ≤ 2 := by linarith
    calc _ ≤ 𝒟.b * (Cf * (C₁ * opC 𝒟.fam * 2 * (10 * opC 𝒟.fam ^ 3 * 𝒟.L * (256 * K ^ 2) * τ₀))) := by gcongr
      _ = _ := by ring
  · -- the exact identity
    have hT1 : ∀ x, α x ≠ 0 → ∀ᶠ θ in 𝓝 θ₀,
        M.ρ (q θ (fineTurn m 𝒟.L F.1 x)) * (M.ρ (V θ Y₀))ᴴ = P x θ := fun x hx => hw.fine_mat hT hcen (hnearα x hx)
    have hT2 : ∀ Z, β Z ≠ 0 → ∀ᶠ θ in 𝓝 θ₀,
        M.ρ (V θ (coarseTurn m F.1 Z)) * (M.ρ (V θ Y₀))ᴴ = Q Z θ := fun Z hZ => hw.out_mat hT (hnearβ Z hZ)
    have hT3 : ∀ w, 𝒟.model.kerX' m F.2 w ≠ 0 → ∀ᶠ θ in 𝓝 θ₀,
        inObsTube M 𝒟.spec (readTorusBlock m 𝒟.L (coarseTurn m F.1 w) (q θ)) := fun w hw' => by
      have h1 := 𝒟.model.envv_near_X' m hcut hw'
      have h2 : torusSiteDist m (coarseTurn m F.1 w) Y₀ = torusSiteDist m F.2.2 w := by
        rw [← hF]; unfold coarseTurn; rw [torusSiteDist_squareAct, torusSiteDist_symm]
      exact htube 𝒟.L 𝒟.neL 𝒟.spec hw (hsr.trans (min_le_right _ _)) _ (by rw [h2, hrad]; omega)
    filter_upwards [hXev, hgood, eventually_all.mpr fun x => eventually_imp_distrib_left.mpr (hT1 x),
      eventually_all.mpr fun Z => eventually_imp_distrib_left.mpr (hT2 Z),
      eventually_all.mpr fun w => eventually_imp_distrib_left.mpr (hT3 w)] with θ h1 h2 h3 h4 h5
    set A := 𝒟.model.coarseStack m (V θ) F with hA
    obtain ⟨hz, he⟩ := h2 F (by rw [hF, torusSiteDist_self]; omega)
    -- the first part: `M* (X q, V - Q q) - X' V`
    have e1 : 𝒟.model.adjOf m (𝒟.model.fineStack m (q θ)) (𝒟.model.obsStack m (V θ) (q θ) tag) F - A -
        ∑ Y : TorusSite m, (𝒟.model.kerMc m Y F.2 : ℂ) •
          (((StepModel.rowWeight : ℝ) : ℂ) • 𝒟.model.projError m (q θ) (coarseTurn m F.1 Y)) =
        ∑ x, α x • M.ρ (q θ (fineTurn m 𝒟.L F.1 x)) := by
      have e2 := 𝒟.model.envv_defFine_mat m hL hS.weights (q θ) F
      change _ = ∑ x, (StepModel.rowWeight * 𝒟.model.defFine m F.2 x) • M.ρ (q θ (fineTurn m 𝒟.L F.1 x))
      rw [← e2]
      have e3 : A = ∑ w, 𝒟.model.kerX' m F.2 w • (StepModel.rowWeight • M.ρ (V θ (coarseTurn m F.1 w))) := by
        rw [hA]
        unfold StepModel.coarseStack
        simp only [real_smul_mat, Finset.smul_sum, smul_smul]
        exact Finset.sum_congr rfl fun w _ => by rw [mul_comm]
      unfold StepModel.adjOf
      rw [e3]
      simp only [real_smul_mat, 𝒟.model.kerMc_eq]
      rw [add_sub_assoc, add_sub_assoc, sub_eq_add_neg (∑ f, 𝒟.model.kerMf m f F.2 • _)]
      congr 1
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw' : 𝒟.model.kerX' m F.2 w = 0
      · simp only [hw', zero_smul, sub_zero, neg_zero]
      · have h6 := h5 w hw'
        have h7 : 𝒟.model.obsStack m (V θ) (q θ) tag (F.1, w) = StepModel.rowWeight •
            (M.ρ (V θ (coarseTurn m F.1 w)) - M.ρ (𝒟.spec.proj (𝒟.model.blockMean m (q θ) (coarseTurn m F.1 w)))) := by
          unfold StepModel.obsStack StepModel.obsCenter
          change ((StepModel.rowWeight : ℝ) : ℂ) • (M.ρ (V θ (coarseTurn m F.1 w)) -
            M.ρ (if inObsTube M 𝒟.spec (readTorusBlock m 𝒟.L (coarseTurn m F.1 w) (q θ)) then
              𝒟.spec.proj (𝒟.model.blockMean m (q θ) (coarseTurn m F.1 w)) else _)) = _
          rw [ite_eq_left h6, real_smul_mat]
        have h8 : 𝒟.model.projError m (q θ) (coarseTurn m F.1 w) = 𝒟.model.blockMean m (q θ) (coarseTurn m F.1 w) -
            M.ρ (𝒟.spec.proj (𝒟.model.blockMean m (q θ) (coarseTurn m F.1 w))) := rfl
        rw [h7, h8, ← smul_sub, ← smul_sub, ← smul_sub, ← smul_sub, ← smul_neg, ← smul_neg]
        congr 2
        abel
    -- the second part: `(1 - M* M) X' V`
    have e4 : A - 𝒟.model.adjOf m (𝒟.model.nuOf m (𝒟.model.zeta m τ (V θ)))
        (𝒟.model.wOf m (𝒟.model.zeta m τ (V θ))) F =
        ∑ Z, (StepModel.rowWeight * 𝒟.model.defOut m F.2 Z) • M.ρ (V θ (coarseTurn m F.1 Z)) := by
      rw [𝒟.model.envv_defGram_mat m, ← 𝒟.model.envv_defOut_mat m]
      congr 1
      refine Finset.sum_congr rfl fun G _ => ?_
      by_cases hG0 : 𝒟.model.defGram m F.2 G = 0
      · rw [hG0, zero_smul, zero_smul]
      · have h6 := 𝒟.model.envv_near_defGram m hcut hG0
        have h7 : torusSiteDist m (coarseTurn m F.1 G.2) Y₀ = torusSiteDist m F.2.2 G.2 := by
          rw [← hF]; unfold coarseTurn; rw [torusSiteDist_squareAct, torusSiteDist_symm]
        rw [(h2 (F.1, G) (by simp only; rw [h7]; omega)).1]
    -- all rows together
    have e5 : 𝒟.defectAt m τ (V θ) (q θ) tag F = 𝒟.b * frobInner A
        (∑ x, α x • M.ρ (q θ (fineTurn m 𝒟.L F.1 x)) + ∑ Z, β Z • M.ρ (V θ (coarseTurn m F.1 Z))) := by
      have e6 : ∑ Z, β Z • M.ρ (V θ (coarseTurn m F.1 Z)) = (1 / 2 : ℝ) •
          (A - 𝒟.model.adjOf m (𝒟.model.nuOf m (𝒟.model.zeta m τ (V θ)))
            (𝒟.model.wOf m (𝒟.model.zeta m τ (V θ))) F) := by
        rw [e4, Finset.smul_sum]
        exact Finset.sum_congr rfl fun Z _ => by rw [smul_smul]
      have hsm : ∀ (c : ℝ) (B' : EMat M.repDim), frobInner A (c • B') = c * frobInner A B' := fun c B' => by
        rw [← real_smul_mat, frobInner_smul_right_oc]
      rw [← e1, e6, frobInner_add_right_oc, hsm, frobInner_sub_right_oc]
      unfold GasData.defectAt StepModel.rowC StepModel.rowU StepModel.rowN
      rw [hz, he, ← hA]
      have h6 : frobInner A A = frobNormSq A := rfl
      rw [h6]; ring
    rw [e5]
    change _ = 𝒟.b * frobInner (X θ) _
    congr 1
    rw [← envv_frob_unitary (V θ Y₀), h1, Matrix.add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 2
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.smul_mul]
      by_cases hx : α x = 0
      · rw [hx, zero_smul, zero_smul]
      · rw [h3 x hx]
    · refine Finset.sum_congr rfl fun Z _ => ?_
      rw [Matrix.smul_mul]
      by_cases hZ : β Z = 0
      · rw [hZ, zero_smul, zero_smul]
      · rw [h4 Z hZ]

end PCMMassGap
