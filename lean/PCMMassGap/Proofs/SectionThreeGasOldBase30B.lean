-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasOldCalc30B
public import PCMMassGap.Proofs.SectionThreeGasNums30B
public import PCMMassGap.Proofs.SectionThreeLogCurve30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsMean30B
public import PCMMassGap.Proofs.SectionThreeGasHitsScale30B
public import PCMMassGap.Proofs.SectionThreeGasHitsOld30B
import Mathlib

/-!
# Section 3, the gas of one step: isolated old errors, common definitions

* `OldV`: coordinates of one site. `oldZ`: the Gaussian field at one site.
* `OldBall`: the output bonds within `R'` of a block are good.
* `oldField`: the logarithms of the output spins near a block, along moved output spins, up to second order.
* `OldFacts`: all relations between the scales that the old errors need.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

/-- Coordinates in the Lie algebra, with the Euclidean norm. -/
abbrev OldV (M : PCMGroupRep) : Type := EuclideanSpace ℝ (Fin M.dim)

/-- The Gaussian field at one fine site. -/
noncomputable def oldZ {M : PCMGroupRep} {m L : ℕ} (Z : GasData.Field M m L) (y : TorusSite (m * L)) : OldV M :=
  WithLp.toLp 2 fun a => Z (y, a)

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- All output bonds within distance `R'` of `c` have chord at most `4 t'`. -/
def OldBall (V : TorusConfig M m) (c : TorusSite m) : Prop :=
  ∀ e : TorusBond m, torusSiteDist m c (bondEnd1 e) ≤ 𝒟.R' → torusSiteDist m c (bondEnd2 e) ≤ 𝒟.R' →
    torusBondChord M m V e ≤ 4 * 𝒟.t'

/-- The affine family `w₀ + ∑ θ_i v_i` within `R' / 2` of `c`, zero elsewhere. -/
noncomputable def oldField {r : ℕ} (c : TorusSite m) (w₀ : TorusSite m → OldV M)
    (v : Fin r → TorusSite m → Fin M.dim → ℝ) (θ : Fin r → ℝ) (Y : TorusSite m) : OldV M :=
  if torusSiteDist m c Y ≤ 𝒟.R' / 2 then w₀ Y + ∑ i, θ i • WithLp.toLp 2 (v i Y) else 0

/-- Relations between the scales. `A` is any number that depends on `L` and the operators only, `c` a positive
rate of the same kind, `n` any power of `R`. -/
structure OldFacts (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (K : O4Consts) (A c : ℝ)
    (n : ℕ) (L₀ : ℕ → ℕ) : Prop where
  nums : 𝒟.Nums T K A n
  hits : 𝒟.HitFacts
  period : ∀ (m : ℕ) [NeZero m], 𝒟.Period m → LevelPeriod M 𝒟.L 𝒟.Cadm 𝒟.H (m * 𝒟.L)
  period_ge : ∀ (m : ℕ) [NeZero m], 𝒟.Period m → 64 * 𝒟.R ≤ m
  inClass : InClass 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H 𝒟.S
  norms : 𝒟.N.For 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H 𝒟.S
  p_ge : A * (𝒟.R : ℝ) ^ (n + 𝒟.D) ≤ 𝒟.p
  c_pos : 0 < c
  rate : A * (𝒟.R : ℝ) ^ n * Real.exp (-(c * 𝒟.R)) ≤ 𝒟.t'
  L_ge : L₀ 𝒟.D ≤ 𝒟.L
  cap_le : errCap 𝒟.H ≤ errCap 𝒟.H'

end GasData

lemma old_rad_power (A : ℝ) (hA : 0 ≤ A) (k : ℕ) {P : ℝ} (hP : 2 * k + 1 ≤ P) :
    ∀ᶠ x : ℝ in atTop, A * (radX x : ℝ) ^ k ≤ x ^ P := by
  filter_upwards [eventually_ge_atTop (max 1 (A * 2 ^ k))] with x hx
  have h1 : 1 ≤ x := (le_max_left _ _).trans hx
  have h2 : A * 2 ^ k ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  calc A * (radX x : ℝ) ^ k ≤ A * (2 * x ^ 2) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (radX_le h1) k) hA
    _ = A * 2 ^ k * x ^ (2 * k) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ x * x ^ (2 * k) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = x ^ ((2 * k + 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; ring
    _ ≤ x ^ P := Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)

lemma old_rad_exp {P A c : ℝ} (hP : 0 ≤ P) (hA : 0 ≤ A) (hc : 0 < c) (n : ℕ) :
    ∀ᶠ x : ℝ in atTop, 2 * (A * (radX x : ℝ) ^ n * Real.exp (-(c * radX x))) ≤ cutX P x := by
  set Q : ℝ := 2 * A * ((n.factorial : ℝ) * (2 / c) ^ n) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  filter_upwards [eventually_rad_tail P Q hP hQ0 (c := c / 2) (by positivity), eventually_rad_pow P 1 zero_le_one 0,
    eventually_ge_atTop 1] with x h1 h2 h3
  have hx0 : 0 < x := by linarith
  have hcut := cutX_pos (P := P) hx0
  rw [pow_zero, one_mul, one_mul] at h2
  have hR : x ^ 2 ≤ (radX x : ℝ) := le_radX x
  have hR1 : 1 ≤ (radX x : ℝ) := by nlinarith
  have h4 : (radX x : ℝ) ^ n ≤ (n.factorial : ℝ) * (2 / c) ^ n * Real.exp (c / 2 * radX x) := by
    have h5 := Real.pow_div_factorial_le_exp (c / 2 * radX x) (by positivity) n
    rw [div_le_iff₀ (by positivity)] at h5
    calc (radX x : ℝ) ^ n = (2 / c) ^ n * (c / 2 * radX x) ^ n := by
          rw [← mul_pow]; congr 1; field_simp
      _ ≤ (2 / c) ^ n * (Real.exp (c / 2 * radX x) * n.factorial) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  calc 2 * (A * (radX x : ℝ) ^ n * Real.exp (-(c * radX x)))
      ≤ 2 * (A * ((n.factorial : ℝ) * (2 / c) ^ n * Real.exp (c / 2 * radX x)) * Real.exp (-(c * radX x))) := by gcongr
    _ = Q * Real.exp (-(c / 2 * radX x)) := by
        rw [hQ, show -(c * (radX x : ℝ)) = -(c / 2 * radX x) + -(c / 2 * radX x) by ring, Real.exp_add]
        have : Real.exp (c / 2 * radX x) * Real.exp (-(c / 2 * radX x)) = 1 := by rw [← Real.exp_add]; simp
        linear_combination 2 * A * ((n.factorial : ℝ) * (2 / c) ^ n) * Real.exp (-(c / 2 * radX x)) * this
    _ ≤ Q * ((radX x : ℝ) ^ 2 * Real.exp (-(c / 2 * x ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ hQ0
        calc Real.exp (-(c / 2 * radX x)) ≤ Real.exp (-(c / 2 * x ^ 2)) :=
              Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ c / 2)])
          _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hR1)
    _ ≤ cutX P x ^ 2 := h1
    _ ≤ cutX P x := by rw [sq]; exact mul_le_of_le_one_left hcut.le h2

/-- The relations hold in the regime of the constants. -/
theorem old_facts (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts) (d0 σ : ℝ)
    (n : ℕ) (A c : ∀ (L : ℕ), ScalarBlockOperatorFamily smoothL5Profile1D L → ℝ)
    (hc : ∀ L fam, 6 ≤ L → 0 < c L fam) (L₀ : ℕ → ℕ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 =>
      𝒟.OldFacts T K (max 1 (A 𝒟.L 𝒟.fam)) (c 𝒟.L 𝒟.fam) n L₀ := by
  have h1 : GasRegime M hM T ch K d0 σ fun 𝒟 =>
      (∀ (m : ℕ) [NeZero m], 𝒟.Period m → 64 * 𝒟.R ≤ m) ∧ InClass 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H 𝒟.S ∧
      𝒟.N.For 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H 𝒟.S ∧ max 1 (A 𝒟.L 𝒟.fam) * (𝒟.R : ℝ) ^ (n + 𝒟.D) ≤ 𝒟.p ∧
      0 < c 𝒟.L 𝒟.fam ∧ 2 * (max 1 (A 𝒟.L 𝒟.fam) * (𝒟.R : ℝ) ^ n * Real.exp (-(c 𝒟.L 𝒟.fam * 𝒟.R))) ≤ 𝒟.t ∧
      L₀ 𝒟.D ≤ 𝒟.L ∧ errCap 𝒟.H ≤ errCap 𝒟.H' := by
    refine ⟨1, 0, one_pos, fun W D _ _ δ hδ hδ_le => ⟨max 16 (L₀ D), le_max_left _ _,
      fun L hL neL hLL _ fam _ _ B => ?_⟩⟩
    refine ⟨64, 2 * ((n + D : ℕ) : ℝ) + 1, fun Cadm P hC hP => ?_⟩
    have hγ := gas_blockGamma_nonneg M L
    have hP0 : 0 ≤ P := le_trans (by positivity) hP
    have hA0 : 0 ≤ max 1 (A L fam) := le_trans zero_le_one (le_max_left _ _)
    have hlog : Tendsto (fun H' : ℝ => Real.log (H' + blockGamma M L)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    have hev := (hlog.eventually (old_rad_power (max 1 (A L fam)) hA0 (n + D) hP)).and
      ((hlog.eventually (old_rad_exp hP0 hA0 (hc L fam hL) n)).and (eventually_ge_atTop (1 : ℝ)))
    obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 hev
    refine ⟨H₀, fun H' hH' h lists _ _ b _ _ S hS N hN => ?_⟩
    obtain ⟨e1, e2, e3⟩ := hH₀ H' hH'
    have hH0 : 0 < H' + blockGamma M L := by linarith
    refine ⟨fun m _ hm => ?_, hS, hN, e1, hc L fam hL, ?_, (le_max_right _ _).trans hLL, ?_⟩
    · have h2 : Cadm * (levelRad (H' + blockGamma M L) : ℝ) ≤ m := hm.2
      have h3 : (0 : ℝ) ≤ (levelRad (H' + blockGamma M L) : ℝ) := Nat.cast_nonneg _
      have h4 : (64 : ℝ) * (levelRad (H' + blockGamma M L) : ℝ) ≤ m := (mul_le_mul_of_nonneg_right hC h3).trans h2
      change 64 * levelRad (H' + blockGamma M L) ≤ m
      exact_mod_cast h4
    · change _ ≤ terminalCutoff P (H' + blockGamma M L)
      rw [terminalCutoff_eq hH0]
      exact e2
    · change (H' + blockGamma M L) ^ (-(2.05 : ℝ)) ≤ H' ^ (-(2.05 : ℝ))
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  refine (((gas_nums M hM T ch K d0 σ n A).and (hit_facts M hM T ch K d0 σ)).and
    ((hit_period M hM T ch K d0 σ).and h1)).mono ?_
  rintro 𝒟 ⟨⟨a1, a2⟩, a3, b1, b2, b3, b4, b5, b6, b7, b8⟩
  exact { nums := a1, hits := a2, period := a3, period_ge := b1, inClass := b2, norms := b3, p_ge := b4, c_pos := b5
          rate := by have := a1.t_le; linarith, L_ge := b7, cap_le := b8 }

end PCMMassGap
