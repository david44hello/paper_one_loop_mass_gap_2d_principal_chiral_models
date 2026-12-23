-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasHitsClass30B
public import PCMMassGap.Proofs.MarginalLawAndClampedHistory30B
import Mathlib

/-!
# Section 3, the gas of one step: the inequalities between the scales

* `hit_facts_of`: the inequalities `HitFacts` from a few lower bounds of `log H`.
* `hit_facts`: they hold in the regime of the constants.
* `hit_period`: the fine torus is admitted one level higher.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical Filter

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ}

/-- All constants that must be paid by a small power of `H`. -/
noncomputable def hitK (D : ℕ) : ℝ :=
  Real.exp (hitA + 10) + (D.factorial : ℝ) * Real.exp (32 * hitA + 10) + 8 * Real.exp (32 * hitA + 10)

lemma hit_facts_of (h18 : 2 ^ 18 ≤ 𝒟.L) (hP : 8 ≤ 𝒟.P) (h3 : 3 ≤ 𝒟.R') (h4 : 𝒟.R' ≤ 𝒟.R)
    (h5 : 𝒟.R ≤ 2 * 𝒟.R') (h6 : (2 * (hitA + 4) + (𝒟.L : ℝ) ^ 2 + 7) ^ 2 ≤ Real.log 𝒟.H) (h7 : 1 ≤ 𝒟.H)
    (h8 : (𝒟.R : ℝ) ^ (𝒟.D + 4) * (10 ^ 8 * (𝒟.L : ℝ) ^ 2 * hitK 𝒟.D) ≤ 𝒟.H ^ (1 / 20 : ℝ))
    (h9 : (𝒟.R : ℝ) ^ 2 * (100 * (𝒟.L : ℝ) ^ 2) ≤ 𝒟.H ^ (1 / 20 : ℝ)) : 𝒟.HitFacts := by
  have hH0 : 0 < 𝒟.H := by linarith
  have hL0 : (0 : ℝ) < 𝒟.L := by exact_mod_cast (by omega : 0 < 𝒟.L)
  have hR'0 : (0 : ℝ) < 𝒟.R' := by exact_mod_cast (by omega : 0 < 𝒟.R')
  have hR1 : (1 : ℝ) ≤ 𝒟.R := by exact_mod_cast (by omega : 1 ≤ 𝒟.R)
  have hRR : (𝒟.R' : ℝ) ≤ 𝒟.R := by exact_mod_cast h4
  have hA := hit_A_eq
  set ℓ := Real.log 𝒟.H with hℓ
  set B := 2 * (hitA + 4) + (𝒟.L : ℝ) ^ 2 + 7 with hB
  have hB1 : 7 ≤ B := by rw [hB, hA]; nlinarith [sq_nonneg (𝒟.L : ℝ)]
  have hℓ1 : 49 ≤ ℓ := by nlinarith
  have hpow : ∀ x : ℝ, 𝒟.H ^ x = Real.exp (ℓ * x) := fun x => Real.rpow_def_of_pos hH0 x
  -- the numbers `p`, `T` and the cap of the cover
  have hp2 : ℓ ^ 2 ≤ 𝒟.p := by
    change ℓ ^ 2 ≤ ℓ ^ 𝒟.P
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hp : 49 * ℓ ≤ 𝒟.p := by nlinarith
  have hT : B * ℓ ≤ 𝒟.hitT := by
    have h10 : ℓ ^ 2 ≤ (𝒟.R : ℝ) := Nat.le_ceil _
    have h11 : (ℓ ^ 2) ^ (3 / 4 : ℝ) ≤ 𝒟.hitT := Real.rpow_le_rpow (by positivity) h10 (by norm_num)
    refine le_trans ?_ h11
    rw [← Real.rpow_two, ← Real.rpow_mul (by linarith), show (2 : ℝ) * (3 / 4) = 1 / 2 + 1 by norm_num,
      Real.rpow_add (by linarith), Real.rpow_one, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le h6) (by linarith)
  have hcov : covCap 𝒟.P 𝒟.H ≤ 𝒟.H ^ (-(1 / 10 : ℝ)) := by
    rw [hpow]
    refine Real.exp_le_exp.2 ?_
    have h12 : ℓ ≤ (ℓ ^ 𝒟.P) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul (by linarith)]
      calc ℓ = ℓ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith
  -- the smallness
  have hKpos : 0 < hitK 𝒟.D := by unfold hitK; positivity
  have hsmall : ∀ X c : ℝ, X ≤ 𝒟.H ^ (-(1 / 10 : ℝ)) → 0 ≤ c → c ≤ hitK 𝒟.D →
      X * ((𝒟.R : ℝ) ^ 𝒟.D * c) ≤ 𝒟.hitEps := by
    intro X c hX hc hcK
    have h13 : (0 : ℝ) < 10 ^ 8 * (𝒟.L : ℝ) ^ 2 * (𝒟.R' : ℝ) ^ 4 := by positivity
    unfold hitEps
    rw [← one_div, le_div_iff₀ h13]
    calc X * ((𝒟.R : ℝ) ^ 𝒟.D * c) * (10 ^ 8 * (𝒟.L : ℝ) ^ 2 * (𝒟.R' : ℝ) ^ 4)
        ≤ 𝒟.H ^ (-(1 / 10 : ℝ)) * ((𝒟.R : ℝ) ^ 𝒟.D * hitK 𝒟.D) *
            (10 ^ 8 * (𝒟.L : ℝ) ^ 2 * (𝒟.R : ℝ) ^ 4) := by gcongr
      _ = 𝒟.H ^ (-(1 / 10 : ℝ)) *
            ((𝒟.R : ℝ) ^ (𝒟.D + 4) * (10 ^ 8 * (𝒟.L : ℝ) ^ 2 * hitK 𝒟.D)) := by ring
      _ ≤ 𝒟.H ^ (-(1 / 10 : ℝ)) * 𝒟.H ^ (1 / 20 : ℝ) := by gcongr
      _ = 𝒟.H ^ (-(1 / 20 : ℝ)) := by rw [← Real.rpow_add hH0]; norm_num
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h7 (by norm_num)
  have hRD : 1 ≤ (𝒟.R : ℝ) ^ 𝒟.D := one_le_pow₀ hR1
  have hsmall' : ∀ X : ℝ, 0 ≤ X → X ≤ 𝒟.H ^ (-(1 / 10 : ℝ)) → X * Real.exp (hitA + 10) ≤ 𝒟.hitEps := by
    intro X hX0 hX
    refine le_trans ?_ (hsmall X (Real.exp (hitA + 10)) hX (Real.exp_pos _).le (by
      unfold hitK
      have : 0 ≤ (𝒟.D.factorial : ℝ) * Real.exp (32 * hitA + 10) := by positivity
      have : 0 ≤ 8 * Real.exp (32 * hitA + 10) := by positivity
      linarith))
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le hRD) hX0
  refine ⟨h18, h3, h4, h5, h7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h14 : Real.log 𝒟.hitLam ≤ ℓ * (1 / 20) := by
      rw [Real.log_le_iff_le_exp (by unfold hitLam; positivity), ← hpow]
      refine le_trans ?_ h9
      unfold hitLam
      calc 100 * (𝒟.L : ℝ) ^ 2 * (𝒟.R' : ℝ) ^ 2 ≤ 100 * (𝒟.L : ℝ) ^ 2 * (𝒟.R : ℝ) ^ 2 := by gcongr
        _ = _ := by ring
    refine le_trans ?_ hT
    have h15 : (𝒟.L : ℝ) ^ 2 * Real.log 𝒟.hitLam ≤ (𝒟.L : ℝ) ^ 2 * (ℓ * (1 / 20)) := by gcongr
    have h16 : 2 * (hitA + 4) ≤ 2 * (hitA + 4) * ℓ :=
      le_mul_of_one_le_right (by rw [hA]; norm_num) (by linarith)
    have h17 : 0 ≤ (𝒟.L : ℝ) ^ 2 * ℓ := by positivity
    rw [hB]; nlinarith
  · refine hsmall' _ (Real.exp_pos _).le ?_
    rw [hpow]; exact Real.exp_le_exp.2 (by linarith)
  · refine hsmall' _ (Real.rpow_nonneg hH0.le _) ?_
    exact Real.rpow_le_rpow_of_exponent_le h7 (by norm_num)
  · refine hsmall' _ (Real.rpow_nonneg hH0.le _) ?_
    exact Real.rpow_le_rpow_of_exponent_le h7 (by norm_num)
  · refine hsmall' _ (by positivity) ?_
    rw [hpow, hpow, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  · refine hsmall' _ (by positivity) ?_
    rw [hpow, hpow, ← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  · have h20 : 𝒟.H ^ (19 / 10 : ℝ) * errCap 𝒟.H ≤ 𝒟.H ^ (-(1 / 10 : ℝ)) := by
      unfold errCap
      rw [← Real.rpow_add hH0]
      exact Real.rpow_le_rpow_of_exponent_le h7 (by norm_num)
    calc _ = 𝒟.H ^ (19 / 10 : ℝ) * errCap 𝒟.H *
          ((𝒟.R : ℝ) ^ 𝒟.D * ((𝒟.D.factorial : ℝ) * Real.exp (32 * hitA + 10))) := by ring
      _ ≤ _ := hsmall _ _ h20 (by positivity) (by
          unfold hitK
          have : 0 ≤ Real.exp (hitA + 10) := (Real.exp_pos _).le
          have : 0 ≤ 8 * Real.exp (32 * hitA + 10) := by positivity
          linarith)
  · have hc0 : 0 ≤ covCap 𝒟.P 𝒟.H := (Real.exp_pos _).le
    calc _ = covCap 𝒟.P 𝒟.H * (1 * (8 * Real.exp (32 * hitA + 10))) := by ring
      _ ≤ covCap 𝒟.P 𝒟.H * ((𝒟.R : ℝ) ^ 𝒟.D * (8 * Real.exp (32 * hitA + 10))) := by gcongr
      _ ≤ _ := hsmall _ _ hcov (by positivity) (by
          unfold hitK
          have : 0 ≤ Real.exp (hitA + 10) := (Real.exp_pos _).le
          have : 0 ≤ (𝒟.D.factorial : ℝ) * Real.exp (32 * hitA + 10) := by positivity
          linarith)

end GasData

/-- Powers of the radius are beaten by a small power of the level. -/
lemma hit_rad_pow (n : ℕ) (C : ℝ) : ∀ᶠ y : ℝ in atTop, (levelRad y : ℝ) ^ n * C ≤ y ^ (1 / 20 : ℝ) := by
  filter_upwards [gas_scale_rest n C one_pos, eventually_gt_atTop (0 : ℝ)] with y h1 hy
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hy.le (21 / 10))
  rw [mul_assoc, ← Real.rpow_add hy, one_mul, ← Real.rpow_add hy] at h2
  norm_num at h2 ⊢
  exact h2

/-- The radii of two consecutive levels are comparable. -/
lemma hit_rad_step {γ : ℝ} (hγ : 0 ≤ γ) : ∀ᶠ y : ℝ in atTop,
    3 ≤ levelRad y ∧ levelRad y ≤ levelRad (y + γ) ∧ levelRad (y + γ) ≤ 2 * levelRad y := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4 : ℝ)),
    eventually_ge_atTop (max γ 1)] with y hy hyγ
  have hy1 : 1 ≤ y := (le_max_right _ _).trans hyγ
  have hyγ' : γ ≤ y := (le_max_left _ _).trans hyγ
  have hlog : Real.log y ≤ Real.log (y + γ) := Real.log_le_log (by linarith) (by linarith)
  have hlog2 : Real.log (y + γ) ≤ Real.log y + 1 := by
    calc Real.log (y + γ) ≤ Real.log (2 * y) := Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 2 + Real.log y := Real.log_mul (by norm_num) (by linarith)
      _ ≤ _ := by linarith [Real.log_two_lt_d9]
  have h1 : (Real.log y) ^ 2 ≤ (levelRad y : ℝ) := Nat.le_ceil _
  refine ⟨?_, Nat.ceil_le_ceil (pow_le_pow_left₀ (by linarith) hlog 2), ?_⟩
  · have : (3 : ℝ) ≤ (levelRad y : ℝ) := by nlinarith
    exact_mod_cast this
  · have h2 : (levelRad (y + γ) : ℝ) < Real.log (y + γ) ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
    have h3 : Real.log (y + γ) ^ 2 ≤ (Real.log y + 1) ^ 2 := pow_le_pow_left₀ (by linarith) hlog2 2
    have : (levelRad (y + γ) : ℝ) ≤ ((2 * levelRad y : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this

/-- The inequalities between the scales hold in the regime of the constants. -/
theorem hit_facts (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts) (d0 σ : ℝ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => 𝒟.HitFacts := by
  refine ⟨1, 0, one_pos, fun W D _ _ δ hδ hδ_le => ⟨2 ^ 18, by norm_num, fun L hL neL h18 _ fam _ _ B => ?_⟩⟩
  refine ⟨0, 8, fun Cadm P _ hP => ?_⟩
  have hγ := gas_blockGamma_nonneg M L
  have hshift : Tendsto (fun y : ℝ => y + blockGamma M L) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hev := (hit_rad_step hγ).and ((hshift.eventually (Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop ((2 * (hitA + 4) + (L : ℝ) ^ 2 + 7) ^ 2)))).and
    ((hshift.eventually (hit_rad_pow (D + 4) (10 ^ 8 * (L : ℝ) ^ 2 * GasData.hitK D))).and
      ((hshift.eventually (hit_rad_pow 2 (100 * (L : ℝ) ^ 2))).and (eventually_ge_atTop (1 : ℝ)))))
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 hev
  refine ⟨H₀, fun H' hH' h lists _ _ b _ _ S _ N _ => ?_⟩
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := hH₀ H' hH'
  exact GasData.hit_facts_of h18 hP h1 h2 h3 h4 (by change 1 ≤ H' + blockGamma M L; linarith) h5 h6

/-- The fine torus is admitted one level higher. -/
theorem hit_period (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts) (d0 σ : ℝ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      LevelPeriod M 𝒟.L 𝒟.Cadm 𝒟.H (m * 𝒟.L) := by
  refine ⟨1, 0, one_pos, fun W D _ _ δ hδ hδ_le => ⟨16, le_rfl, fun L hL neL hL16 hdy fam _ _ B => ?_⟩⟩
  refine ⟨1, 0, fun Cadm P hC _ => ⟨max 8 (blockGamma M L), fun H' hH' h lists _ _ b _ _ S _ N _ => ?_⟩⟩
  intro m _ hm
  have h8 : 8 ≤ H' := (le_max_left _ _).trans hH'
  have hγH : blockGamma M L ≤ H' := (le_max_right _ _).trans hH'
  have hγ : 0 < blockGamma M L := by
    have h1 := M.cG_pos
    have h2 : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
    unfold blockGamma; positivity
  obtain ⟨k, hk⟩ := hdy
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [pow_zero] at hk; omega
    · exact hk0
  exact isAdmittedPeriodAt_step_transfer (S := H' + blockGamma M L) (by linarith) hγ (by linarith)
    (by linarith) hL ⟨k, hk1, hk⟩ hm

end PCMMassGap
