-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExpDefect30B
public import PCMMassGap.Proofs.SectionThreeVacuumLoc30B
public import PCMMassGap.Proofs.SectionThreeGasVac30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexMain30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexChart30B
import Mathlib

/-!
# Section 3, the vacuum part: the vertices of the short model near constant spins

The coarse field `u` and one scale `λ` of the fluctuation are read from one field `w` with an extra site: the spins are
`exp(w_Y)` and the fluctuation is `√b λ ẑ` with `|ẑ| ≤ 1`, so that the angles are `μ + λ ẑ`.

* `vacx_window`: for fields of size `s` the angles have size `C R^4 s` and every vertex has size `C R^12 b s^3`, with eight
  derivatives that cost a factor `1 / s` each.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

variable {M : PCMGroupRep}

/-- Fields on the coarse torus with an extra site for the scale of the fluctuation. -/
abbrev WinE (M : PCMGroupRep) (m : ℕ) : Type := Option (TorusSite m) → Fin M.dim → ℝ

/-- The spins `exp(w)`. -/
noncomputable def cfgE (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {m : ℕ} (w : WinE M m) :
    TorusConfig M m := fun Y => expG M T (w (some Y))

/-- The scale of the fluctuation. -/
def scaleE {m : ℕ} (w : WinE M m) : ℝ := w none ⟨0, M.dim_pos⟩

/-! ### 1. Linear maps -/

/-- A linear map of norm at most one, on fields of size `s`. -/
lemma vacx_jet_lin {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Λ : E →L[ℝ] F) (hΛ : ‖Λ‖ ≤ 1) {w : E} {s : ℝ} (hs : 0 < s) (hw : ‖w‖ ≤ s) : EnvJet (fun w => Λ w) w s⁻¹ s := by
  refine ⟨Λ.contDiff.contDiffAt, fun j _ => ?_⟩
  rcases Nat.lt_or_ge j 1 with h | h
  · obtain rfl : j = 0 := by omega
    rw [norm_iteratedFDeriv_zero, pow_zero, one_mul]
    exact (Λ.le_opNorm w).trans ((mul_le_of_le_one_left (norm_nonneg w) hΛ).trans hw)
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have h1 : (fderiv ℝ fun w => Λ w) = fun _ => Λ := funext fun x => Λ.fderiv
    rw [h1]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [norm_iteratedFDeriv_zero, zero_add, pow_one, inv_mul_cancel₀ hs.ne']; exact hΛ
    · rw [iteratedFDeriv_const_of_ne hi.ne']
      simp only [Pi.zero_apply, norm_zero]
      positivity

section Coord

variable {m : ℕ} [NeZero m] {w : WinE M m} {s : ℝ}

lemma vacx_jet_site (hs : 0 < s) (hw : ‖w‖ ≤ s) (o : Option (TorusSite m)) :
    EnvJet (fun w : WinE M m => w o) w s⁻¹ s := by
  refine vacx_jet_lin (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option (TorusSite m) => Fin M.dim → ℝ) o) ?_ hs hw
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]; exact norm_le_pi_norm v o

lemma vacx_jet_scale (hs : 0 < s) (hw : ‖w‖ ≤ s) (v : Fin M.dim → ℝ) (hv : ‖v‖ ≤ 1) :
    EnvJet (fun w : WinE M m => scaleE w • v) w s⁻¹ s := by
  let Λ : WinE M m →L[ℝ] (Fin M.dim → ℝ) := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M.dim => ℝ)
    ⟨0, M.dim_pos⟩).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option (TorusSite m) => Fin M.dim → ℝ)
      none)).smulRight v
  refine vacx_jet_lin Λ ?_ hs hw
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  change ‖u none ⟨0, M.dim_pos⟩ • v‖ ≤ 1 * ‖u‖
  rw [norm_smul, one_mul]
  have h1 : ‖u none ⟨0, M.dim_pos⟩‖ ≤ ‖u‖ := (norm_le_pi_norm (u none) _).trans (norm_le_pi_norm u none)
  calc _ ≤ ‖u‖ * 1 := mul_le_mul h1 hv (norm_nonneg _) (norm_nonneg _)
    _ = _ := mul_one _

end Coord

/-! ### 2. Ratios of spins -/

section Ratio

variable {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

lemma vacx_ratio_eq (hT : IsLieFrame M T) (u v : Fin M.dim → ℝ) (a : Fin M.dim) :
    frobInner (T a) (M.ρ (expG M T u) * (M.ρ (expG M T v))ᴴ) = spinSand (M := M) T 1 (u, v) a := by
  unfold spinSand Extract.sandwich
  rw [Extract.rho_star, ← Extract.expG_neg hT, hT.rho_expG, hT.rho_expG, mul_one]
  rfl

lemma vacx_ratio_zero (hT : IsLieFrame M T) : spinSand (M := M) T 1 0 = 0 := by
  funext a
  have h1 := vacx_ratio_eq hT (0 : Fin M.dim → ℝ) 0 a
  have h2 := StepModel.vacx_frame_one hT a 1
  have h3 : expG M T (0 : Fin M.dim → ℝ) = 1 := expG_zero M T
  rw [h3, map_one, Matrix.conjTranspose_one, mul_one] at h1
  rw [Complex.ofReal_one, one_smul] at h2
  exact h1.symm.trans h2

/-- The logarithm of a ratio of two spins near the identity. -/
lemma vacx_exists_log (hT : IsLieFrame M T) (ch : LieChart M T) : ∃ (G : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) → Fin M.dim → ℝ)
    (r : ℝ), 0 < r ∧ ContDiffAt ℝ 8 G 0 ∧ G 0 = 0 ∧ ∀ u v : Fin M.dim → ℝ, ‖u‖ < r → ‖v‖ < r →
      expG M T u = expG M T (G (u, v)) * expG M T v := by
  obtain ⟨G, r, K, hr, hK, hG, hG0⟩ := LogCurve.envx_log_fun hT ch
  let J : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) →L[ℝ] LogCurve.Three M :=
    (ContinuousLinearMap.fst ℝ _ _).prod ((0 : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) →L[ℝ] (Fin M.dim → ℝ)).prod
      (ContinuousLinearMap.snd ℝ _ _))
  have hJ : ∀ u v, J (u, v) = (u, 0, v) := fun u v => rfl
  have hz : expG M T (0 : Fin M.dim → ℝ) = 1 := expG_zero M T
  refine ⟨fun p => G (J p), r, hr, ?_, ?_, fun u v hu hv => ?_⟩
  · have h1 := (hG 0 (Metric.mem_ball_self hr)).1
    have h2 : J 0 = 0 := map_zero J
    refine ContDiffAt.comp (g := G) (0 : (Fin M.dim → ℝ) × (Fin M.dim → ℝ)) ?_ J.contDiff.contDiffAt
    rw [h2]; exact h1
  · have h1 := hG0 1 ch.one_mem
    have h2 := (ch.psi_exp 0 (Metric.mem_ball_self ch.r₀_pos)).2
    have h3 : ch.psi 1 = 0 := by rw [← h2]; exact congrArg ch.psi hz.symm
    rw [h3] at h1
    exact h1
  · have h1 : (u, (0 : Fin M.dim → ℝ), v) ∈ Metric.ball (0 : LogCurve.Three M) r := by
      rw [mem_ball_zero_iff]
      exact max_lt hu (max_lt (by rw [norm_zero]; exact hr) hv)
    have h2 := (hG _ h1).2.2
    change expG M T u = expG M T (G (u, 0, v)) * expG M T v
    rw [h2]
    simp only [hz, mul_one, inv_mul_cancel_right]

end Ratio

/-! ### 3. The window -/

namespace VacData

variable {σ : ℝ} (𝒟 : VacData M σ) (m : ℕ) [NeZero m]

/-- The fluctuation `√b λ ẑ`. -/
noncomputable def fldE (z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)) (w : WinE M m) :
    EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) := (Real.sqrt 𝒟.b * scaleE w) • z

/-- The conditions for a window of size `s`. The numbers `r₁`, `c`, `C` depend on `L`, the operators, the observation and
the cap `B` of the lists only. -/
structure WinOK (B r₁ c C s : ℝ) : Prop where
  six_le : 6 ≤ 𝒟.L
  hist : 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350
  prec : cutPrecErr 𝒟.fam 𝒟.R ≤ holePrecLowerConst 𝒟.L / 2
  weights : ∀ p, 𝒟.spec.b_wt p = smoothL5BumpWeight 𝒟.L p
  lists : 𝒟.lists.CapLe B
  rng : 1000 * 𝒟.L ≤ kernelRange 𝒟.R
  b_pos : 0 < 𝒟.b
  s_pos : 0 < s
  one_le : 1 ≤ 𝒟.b * s ^ 2
  rad : (𝒟.R : ℝ) ^ 2 ≤ 𝒟.b * s
  tail : Real.exp (-(c * (kernelRange 𝒟.R : ℝ))) ≤ s ^ 2
  small : C * (𝒟.R : ℝ) ^ 4 * s ≤ r₁

end VacData

/-- **Angles and vertices of the short model near constant spins.** -/
theorem vacx_window {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T) :
    ∃ r₁ c C : EnvConst M,
      (∀ (L : ℕ) [NeZero L] fam spec B, 0 < r₁ L fam spec B ∧ 0 < c L fam spec B ∧ 1 ≤ C L fam spec B) ∧
      ∀ {σ : ℝ}, 0 ≤ σ → ∀ (𝒟 : VacData M σ), 𝒟.T = T → ∀ {B s : ℝ}, 0 ≤ B →
        𝒟.WinOK B (r₁ 𝒟.L 𝒟.fam 𝒟.spec B) (c 𝒟.L 𝒟.fam 𝒟.spec B) (C 𝒟.L 𝒟.fam 𝒟.spec B) s →
        ∀ (m : ℕ) [NeZero m] (z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)), (∀ p, |z p| ≤ 1) →
        ∀ w : WinE M m, ‖w‖ < s →
          (∀ x, EnvJet (fun w => 𝒟.model.angle m 𝒟.b (cfgE 𝒟.T w) (𝒟.fldE m z w) x) w s⁻¹
            (C 𝒟.L 𝒟.fam 𝒟.spec B * (𝒟.R : ℝ) ^ 4 * s)) ∧
          ∀ i : StepModel.VacIdx m 𝒟.L,
            EnvJet (fun w => 𝒟.model.vertex m 𝒟.b (cfgE 𝒟.T w) (𝒟.fldE m z w) i) w s⁻¹
              (C 𝒟.L 𝒟.fam 𝒟.spec B * (𝒟.R : ℝ) ^ 12 * (𝒟.b * s ^ 3)) := by
  obtain ⟨ch⟩ := exists_lieChart hT
  obtain ⟨rv, Cv, cv, hv0, hvert⟩ := envv_vertex_jet hT
  obtain ⟨rh, Ch, hrh, hCh, hhaar⟩ := envv_haar M T
  obtain ⟨G, rl, hrl, hGs, hG0, hGlog⟩ := vacx_exists_log hT ch
  obtain ⟨rg, Cg, hrg, hCg, hlog⟩ := envv_jet_small1 hGs hG0
  obtain ⟨ra, Ca, hra, hCa, hrat⟩ := envv_jet_small1 (contDiff_spinSand (M := M) T 1).contDiffAt (vacx_ratio_zero hT)
  -- the constant of the angles
  let Cm : ∀ L : ℕ, ScalarBlockOperatorFamily smoothL5Profile1D L → ℝ := fun L fam =>
    |(holePrecLowerConst L / 2)⁻¹| * (32 * opC fam + 8)
  let C₃ : ∀ L : ℕ, ScalarBlockOperatorFamily smoothL5Profile1D L → ℝ := fun L fam =>
    Cm L fam * ((opC fam + opC fam * opC fam) * Ca) + 1 + Cg
  have hCm0 : ∀ L fam, 0 ≤ Cm L fam := fun L fam => by have := (opC_pos fam).le; positivity
  have hC₃1 : ∀ L fam, 1 ≤ C₃ L fam := fun L fam => by
    have h1 := (opC_pos fam).le
    have h2 : 0 ≤ Cm L fam * ((opC fam + opC fam * opC fam) * Ca) := by have := hCm0 L fam; positivity
    simp only [C₃]; linarith
  let r₁ : EnvConst M := fun L _ fam spec B => min (rv L fam spec B) (min 1 (min rh (min rl (min rg ra))))
  let C : EnvConst M := fun L _ fam spec B => Cv L fam spec B * C₃ L fam ^ 3 + Ch * C₃ L fam + C₃ L fam
  refine ⟨r₁, cv, C, fun L _ fam spec B => ⟨?_, (hv0 L fam spec B).2.2, ?_⟩, ?_⟩
  · exact lt_min (hv0 L fam spec B).1 (lt_min one_pos (lt_min hrh (lt_min hrl (lt_min hrg hra))))
  · have h1 := (hv0 L fam spec B).2.1
    have h2 := hC₃1 L fam
    have h3 : 0 ≤ Cv L fam spec B * C₃ L fam ^ 3 := by positivity
    have h4 : 0 ≤ Ch * C₃ L fam := by positivity
    simp only [C]; linarith
  intro σ hσ 𝒟 hTe B s hB hW m _ z hz w hw
  subst hTe
  have hs := hW.s_pos
  have hb := hW.b_pos
  have hD : 0 ≤ s⁻¹ := (inv_pos.mpr hs).le
  have hL0 : (0 : ℝ) < 𝒟.L := Nat.cast_pos.mpr (NeZero.pos 𝒟.L)
  have hop := opC_pos 𝒟.fam
  -- sizes
  have hRk : 1000 * 𝒟.L ≤ 𝒟.R := hW.rng.trans (Nat.div_le_self _ _)
  have hR1000 : 1000 ≤ 𝒟.R := by have := NeZero.pos 𝒟.L; omega
  have hR1 : (1 : ℝ) ≤ 𝒟.R := by exact_mod_cast (by omega : 1 ≤ 𝒟.R)
  have hkR : 2 * (kernelRange 𝒟.R : ℝ) + 1 ≤ 𝒟.R := by
    have h1 : 2 * kernelRange 𝒟.R + 1 ≤ 𝒟.R := by unfold kernelRange; omega
    exact_mod_cast h1
  set C3 := C₃ 𝒟.L 𝒟.fam with hC3
  have hC31 : 1 ≤ C3 := hC₃1 _ _
  set s₁ : ℝ := C3 * (𝒟.R : ℝ) ^ 4 * s with hs₁
  have hR4 : (1 : ℝ) ≤ (𝒟.R : ℝ) ^ 4 := one_le_pow₀ hR1
  have hfac : 1 ≤ C3 * (𝒟.R : ℝ) ^ 4 := one_le_mul_of_one_le_of_one_le hC31 hR4
  have hss₁ : s ≤ s₁ := le_mul_of_one_le_left hs.le hfac
  have hs₁0 : 0 < s₁ := hs.trans_le hss₁
  set Ct := C 𝒟.L 𝒟.fam 𝒟.spec B with hCt
  have hCv1 := (hv0 𝒟.L 𝒟.fam 𝒟.spec B).2.1
  have hC3t : C3 ≤ Ct := by
    have h3 : 0 ≤ Cv 𝒟.L 𝒟.fam 𝒟.spec B * C3 ^ 3 := by positivity
    have h4 : 0 ≤ Ch * C3 := by positivity
    simp only [hCt, C]; linarith
  have hs₁r : s₁ ≤ r₁ 𝒟.L 𝒟.fam 𝒟.spec B := by
    refine le_trans ?_ hW.small
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3t (by positivity)) hs.le
  have q1 : s₁ ≤ rv 𝒟.L 𝒟.fam 𝒟.spec B := hs₁r.trans (min_le_left _ _)
  have q2 : s₁ ≤ 1 := hs₁r.trans ((min_le_right _ _).trans (min_le_left _ _))
  have q3 : s₁ ≤ rh := hs₁r.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have q4 : s₁ ≤ rl := hs₁r.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _))))
  have q5 : s₁ ≤ rg := hs₁r.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))))
  have q6 : s₁ ≤ ra := hs₁r.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))))
  -- affine rows
  let 𝒢 : GasData M σ := 𝒟.gas ch
  have haff : ∀ i : GasData.Row m 𝒟.L, EnvJet (fun w : WinE M m => 𝒢.affRow m (cfgE 𝒟.T w) i) w s⁻¹
      ((opC 𝒟.fam + opC 𝒟.fam * opC 𝒟.fam) * (Ca * s)) := fun i => by
    obtain ⟨ι, _, c, st, h1, h2, -, -⟩ := 𝒢.affRow_short m i
    have h3 : (fun w : WinE M m => 𝒢.affRow m (cfgE 𝒟.T w) i) = fun w => ∑ k, c k •
        spinSand (M := M) 𝒟.T 1 (w (some (st k)), w (some (GasData.refRow i))) := by
      funext w a
      refine (h1 (cfgE 𝒟.T w) a).trans ?_
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, ← vacx_ratio_eq hT]; rfl
    rw [h3]
    exact envv_jet_comb c hD (by positivity) h2 fun k _ => hrat hD hs (hss₁.trans q6)
      (envv_jet_prodMk (vacx_jet_site hs hw.le _) (vacx_jet_site hs hw.le _))
  -- the predictions
  have hmean : ∀ x, EnvJet (fun w : WinE M m => 𝒟.model.predMean m (cfgE 𝒟.T w) x) w s⁻¹
      (Cm 𝒟.L 𝒟.fam * (𝒟.R : ℝ) ^ 4 * ((opC 𝒟.fam + opC 𝒟.fam * opC 𝒟.fam) * (Ca * s))) := fun x => by
    have h1 : (fun w : WinE M m => 𝒟.model.predMean m (cfgE 𝒟.T w) x) = fun w =>
        ∑ p, 𝒢.meanCoef m ∅ x p • 𝒢.affRow m (cfgE 𝒟.T w) p.2 := by
      funext w
      have h2 := congrFun (𝒢.mean_empty m (cfgE 𝒟.T w) fun _ => 1) x
      have h3 := 𝒢.spin_mean_sum m ∅ (cfgE 𝒟.T w) (fun _ => 1) x
      refine (h2.symm.trans h3).trans (Finset.sum_congr rfl fun p _ => ?_)
      congr 1
      unfold GasData.spinRowTerm
      have hsel : 𝒢.selRow m ∅ p.2 := fun s hs => absurd hs (Finset.notMem_empty s)
      rw [ite_eq_left hsel, 𝒢.holeAngle_empty m]
      simp
    rw [h1]
    refine envv_jet_comb _ hD (by positivity) ?_ fun p _ => haff p.2
    refine (𝒢.spin_meanCoef_sum m hW.six_le hW.hist hW.prec ∅ x).trans ?_
    have h4 : (0 : ℝ) ≤ 2 * (kernelRange 𝒟.R : ℝ) + 1 := by positivity
    have h5 : (2 * (kernelRange 𝒟.R : ℝ) + 1) ^ 2 ≤ (𝒟.R : ℝ) ^ 2 := pow_le_pow_left₀ h4 hkR 2
    have h6 : (1 : ℝ) ≤ (𝒟.R : ℝ) ^ 2 := one_le_pow₀ hR1
    have h7 : 0 < (holePrecLowerConst 𝒟.L / 2)⁻¹ := inv_pos.mpr (half_pos (holePrecLowerConst_pos hW.six_le))
    have h8 : 32 * (2 * (kernelRange 𝒟.R : ℝ) + 1) ^ 2 * opC 𝒟.fam + 8 ≤ (𝒟.R : ℝ) ^ 2 * (32 * opC 𝒟.fam + 8) := by
      nlinarith
    calc (2 * (kernelRange 𝒟.R : ℝ) + 1) ^ 2 * ((holePrecLowerConst 𝒟.L / 2)⁻¹ *
          (32 * (2 * (kernelRange 𝒟.R : ℝ) + 1) ^ 2 * opC 𝒟.fam + 8))
        ≤ (𝒟.R : ℝ) ^ 2 * ((holePrecLowerConst 𝒟.L / 2)⁻¹ * ((𝒟.R : ℝ) ^ 2 * (32 * opC 𝒟.fam + 8))) :=
          mul_le_mul h5 (mul_le_mul_of_nonneg_left h8 h7.le) (by positivity) (by positivity)
      _ = Cm 𝒟.L 𝒟.fam * (𝒟.R : ℝ) ^ 4 := by simp only [Cm]; rw [abs_of_pos h7]; ring
  -- the angles
  have hsq : Real.sqrt 𝒟.b⁻¹ * Real.sqrt 𝒟.b = 1 := by
    rw [← Real.sqrt_mul (inv_nonneg.mpr hb.le), inv_mul_cancel₀ hb.ne', Real.sqrt_one]
  have hang : ∀ x, EnvJet (fun w => 𝒟.model.angle m 𝒟.b (cfgE 𝒟.T w) (𝒟.fldE m z w) x) w s⁻¹ s₁ := fun x => by
    have h1 : (fun w : WinE M m => 𝒟.model.angle m 𝒟.b (cfgE 𝒟.T w) (𝒟.fldE m z w) x) = fun w =>
        𝒟.model.predMean m (cfgE 𝒟.T w) x + scaleE w • fun a => z (x, a) := by
      funext w a
      change _ + Real.sqrt 𝒟.b⁻¹ * ((Real.sqrt 𝒟.b * scaleE w) * z (x, a)) = _ + scaleE w * z (x, a)
      rw [show Real.sqrt 𝒟.b⁻¹ * ((Real.sqrt 𝒟.b * scaleE w) * z (x, a)) =
        (Real.sqrt 𝒟.b⁻¹ * Real.sqrt 𝒟.b) * (scaleE w * z (x, a)) by ring, hsq, one_mul]
    rw [h1]
    have hz1 : ‖fun a => z (x, a)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => hz _
    refine envv_jet_mono hD le_rfl ?_ (envv_jet_add (hmean x) (vacx_jet_scale hs hw.le _ hz1))
    have h2 : s ≤ (𝒟.R : ℝ) ^ 4 * s := le_mul_of_one_le_left hs.le hR4
    have h3 : 0 ≤ Cg * ((𝒟.R : ℝ) ^ 4 * s) := by positivity
    calc _ = Cm 𝒟.L 𝒟.fam * ((opC 𝒟.fam + opC 𝒟.fam * opC 𝒟.fam) * Ca) * ((𝒟.R : ℝ) ^ 4 * s) + s := by ring
      _ ≤ Cm 𝒟.L 𝒟.fam * ((opC 𝒟.fam + opC 𝒟.fam * opC 𝒟.fam) * Ca) * ((𝒟.R : ℝ) ^ 4 * s) + (𝒟.R : ℝ) ^ 4 * s +
          Cg * ((𝒟.R : ℝ) ^ 4 * s) := by linarith
      _ = s₁ := by simp only [hs₁, hC3, C₃]; ring
  refine ⟨fun x => envv_jet_mono hD le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3t (by positivity)) hs.le) (hang x), fun i => ?_⟩
  -- the bound of the vertices
  have hbs : 𝒟.b * s₁ ^ 3 = C3 ^ 3 * (𝒟.R : ℝ) ^ 12 * (𝒟.b * s ^ 3) := by rw [hs₁]; ring
  have hs_le : s ≤ 𝒟.b * s ^ 3 := by
    calc s = 1 * s := (one_mul s).symm
      _ ≤ 𝒟.b * s ^ 2 * s := mul_le_mul_of_nonneg_right hW.one_le hs.le
      _ = _ := by ring
  have hR12 : (𝒟.R : ℝ) ^ 4 ≤ (𝒟.R : ℝ) ^ 12 := pow_le_pow_right₀ hR1 (by norm_num)
  have hX : 0 ≤ (𝒟.R : ℝ) ^ 12 * (𝒟.b * s ^ 3) := by positivity
  by_cases hi : ∃ x, i = .inr (.inr (.inr (.inr x)))
  · obtain ⟨x, rfl⟩ := hi
    refine envv_jet_mono hD le_rfl ?_ (hhaar hD hs₁0 q3 (hang x))
    calc Ch * s₁ = Ch * C3 * ((𝒟.R : ℝ) ^ 4 * s) := by rw [hs₁]; ring
      _ ≤ Ch * C3 * ((𝒟.R : ℝ) ^ 12 * (𝒟.b * s ^ 3)) := by gcongr
      _ ≤ Ct * ((𝒟.R : ℝ) ^ 12 * (𝒟.b * s ^ 3)) := by
          refine mul_le_mul_of_nonneg_right ?_ hX
          have h3 : 0 ≤ Cv 𝒟.L 𝒟.fam 𝒟.spec B * C3 ^ 3 := by positivity
          simp only [hCt, C]; linarith
      _ = _ := by ring
  · push Not at hi
    set Y₀ := StepModel.vacAnchor m i with hY₀
    -- coordinates of the spins around the anchor
    let y : WinE M m → TorusSite m → Fin M.dim → ℝ := fun w Y => G (w (some Y), w (some Y₀))
    have hwin : EnvWin 𝒟.T (fun w => cfgE 𝒟.T w) (fun w => 𝒟.model.spin m 𝒟.b (cfgE 𝒟.T w) (𝒟.fldE m z w))
        (fun w => 𝒟.model.angle m 𝒟.b (cfgE 𝒟.T w) (𝒟.fldE m z w)) y Y₀ 𝒢.envRad w s⁻¹ s₁ :=
      { D_nonneg := hD
        s_pos := hs₁0
        chart_jet := fun Y => by
          refine envv_jet_mono hD le_rfl ?_ (hlog hD hs (hss₁.trans q5)
            (envv_jet_prodMk (vacx_jet_site hs hw.le (some Y)) (vacx_jet_site hs hw.le (some Y₀))))
          have h1 : Cg ≤ C3 := by
            have h2 : 0 ≤ Cm 𝒟.L 𝒟.fam * ((opC 𝒟.fam + opC 𝒟.fam * opC 𝒟.fam) * Ca) := by
              have := hCm0 𝒟.L 𝒟.fam; positivity
            simp only [hC3, C₃]; linarith
          calc Cg * s ≤ C3 * s := mul_le_mul_of_nonneg_right h1 hs.le
            _ ≤ C3 * ((𝒟.R : ℝ) ^ 4 * s) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs.le hR4) (by linarith)
            _ = s₁ := by rw [hs₁]; ring
        chart := fun Y _ => by
          have h1 : ∀ᶠ θ in 𝓝 w, ‖θ‖ < s := (continuous_norm.tendsto w).eventually (gt_mem_nhds hw)
          filter_upwards [h1] with θ hθ
          have h2 : ∀ o, ‖θ o‖ < rl := fun o => ((norm_le_pi_norm θ o).trans_lt hθ).trans_le (hss₁.trans q4)
          exact hGlog _ _ (h2 _) (h2 _)
        ang_jet := fun x _ _ _ => hang x
        spin := fun x _ _ _ => Eventually.of_forall fun _ => rfl }
    have hS : 𝒢.EnvSmall 𝒟.T B (rv 𝒢.L 𝒢.fam 𝒢.spec B) (cv 𝒢.L 𝒢.fam 𝒢.spec B) s₁ :=
      { T_eq := rfl
        six_le := hW.six_le
        hist := hW.hist
        prec := hW.prec
        weights := hW.weights
        lists := hW.lists
        rng := hW.rng
        b_pos := hb
        s_pos := hs₁0
        s_le := q1
        s_le_one := q2
        tail := hW.tail.trans (pow_le_pow_left₀ hs.le hss₁ 2)
        one_le := hW.one_le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hss₁ 2) hb.le)
        rad := hW.rad.trans (mul_le_mul_of_nonneg_left hss₁ hb.le) }
    have h1 := hvert hσ 𝒢 hB hS m ∅ (fun _ => 1) hwin (fun s hs => absurd hs (Finset.notMem_empty s)) i hi rfl
    have h2 : (fun w : WinE M m => 𝒢.vertexAt m (cfgE 𝒟.T w) (𝒢.mean m ∅ (cfgE 𝒟.T w) fun _ => 1)
        (𝒟.model.angle m 𝒟.b (cfgE 𝒟.T w) (𝒟.fldE m z w)) (𝒟.model.spin m 𝒟.b (cfgE 𝒟.T w) (𝒟.fldE m z w)) i) =
        fun w => 𝒟.model.vertex m 𝒟.b (cfgE 𝒟.T w) (𝒟.fldE m z w) i := by
      funext w
      rw [𝒢.mean_empty m]
      exact 𝒢.vertexAt_empty m (cfgE 𝒟.T w) (𝒟.fldE m z w) i
    rw [h2] at h1
    refine envv_jet_mono hD le_rfl ?_ h1
    change Cv 𝒟.L 𝒟.fam 𝒟.spec B * (𝒟.b * s₁ ^ 3) ≤ _
    rw [hbs]
    calc _ = Cv 𝒟.L 𝒟.fam 𝒟.spec B * C3 ^ 3 * ((𝒟.R : ℝ) ^ 12 * (𝒟.b * s ^ 3)) := by ring
      _ ≤ Ct * ((𝒟.R : ℝ) ^ 12 * (𝒟.b * s ^ 3)) := by
          refine mul_le_mul_of_nonneg_right ?_ hX
          have h4 : 0 ≤ Ch * C3 := by positivity
          simp only [hCt, C]; linarith
      _ = _ := by ring

end PCMMassGap
