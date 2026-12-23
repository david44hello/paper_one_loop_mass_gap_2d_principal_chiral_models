-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SimpleModelBasis
public import PCMMassGap.Proofs.TransverseBoundColour

/-!
# The transverse current bound from the moment bound for currents

The weighted bound on transverse currents (TeX equation (transW), lines 283 to 292, with the argument
of lines 295 to 366) for all colours, in the long regime `log L ≤ h`. The only analytic input is the
moment bound for currents, Liu, Proposition 5.1. The parameters are `M = B ^ b`, band
`K' = L / B ^ b` of the directions, scale `L / B ^ (2 b)` of the weight and `κ = 2 / B ^ b`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- The powers of `B` that separate the scales, for `b ≥ 40`. -/
private lemma scale_facts {B : ℝ} (hB : 16 ≤ B) {b : ℕ} (hb : 40 ≤ b) {L : ℝ}
    (hL : B ^ (10 * b) ≤ L) :
    16 ≤ B ^ b ∧ B ^ 40 ≤ B ^ b ∧ (B ^ b) ^ 10 ≤ L ∧ 18 * B ^ 4 ≤ B ^ b ∧ B ^ 2 ≤ B ^ b := by
  have hB1 : 1 ≤ B := by linarith
  have h1 : B ^ 40 ≤ B ^ b := pow_le_pow_right₀ hB1 hb
  have h2 : B ^ 1 ≤ B ^ b := pow_le_pow_right₀ hB1 (by omega)
  have h3 : (B ^ b) ^ 10 = B ^ (10 * b) := by rw [← pow_mul, mul_comm]
  have h4 : B ^ 6 ≤ B ^ b := pow_le_pow_right₀ hB1 (by omega)
  have h5 : B ^ 2 ≤ B ^ b := pow_le_pow_right₀ hB1 (by omega)
  refine ⟨by rw [pow_one] at h2; linarith, h1, by rw [h3]; exact hL, le_trans ?_ h4, h5⟩
  have h6 : (18 : ℝ) ≤ B ^ 2 := by nlinarith
  calc 18 * B ^ 4 ≤ B ^ 2 * B ^ 4 := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = B ^ 6 := by ring

/-- The frequency parameters are admissible. -/
private lemma par_of_scales {M : PCMGroupRep} (X : TBCell M) {B u : ℝ} (hB : 16 ≤ B) (hu : 16 ≤ u)
    (hu4 : 18 * B ^ 4 ≤ u) (hL : u ^ 10 ≤ X.L) (hlog : Real.log X.L ≤ X.h) :
    X.Par (Nat.ceil (B ^ 4)) u ((X.L : ℝ) / u ^ 2) ((X.L : ℝ) / u) (2 / u) := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hLp := X.L_pos
  have p2 : u ^ 2 ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by norm_num)
  have p3 : u ^ 3 ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by norm_num)
  have hB4 : 1 ≤ B ^ 4 := one_le_pow₀ (by linarith)
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ B ^ 4)
  refine ⟨hu1, by linarith, ?_, ?_, by positivity, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    calc u * u ^ 2 = u ^ 3 := by ring
      _ ≤ _ := p3.trans hL
  · exact div_le_div_of_nonneg_left hLp.le hu0 (by nlinarith)
  · rw [div_le_one hu0]; linarith
  · have h1 : u ≤ (X.L : ℝ) / u := by
      rw [le_div_iff₀ hu0]
      calc u * u = u ^ 2 := by ring
        _ ≤ _ := p2.trans hL
    have h2 : 2 / u * (X.L : ℝ) = X.L / u + X.L / u := by ring
    rw [h2]; linarith
  · refine (Real.log_le_log (by positivity) ?_).trans hlog
    exact div_le_self hLp.le hu1

/-- The remaining inequalities between the scales. -/
private lemma scale_ineqs {u L : ℝ} (hu : 16 ≤ u) (hL : u ^ 10 ≤ L) :
    14 * u ≤ 2 / u * L ∧ 1 ≤ 4 * (L / u ^ 4) ∧ 4 * (L / u ^ 4) ≤ L / u ∧
      4 * (L / u ^ 4) + 13 * u ≤ L / u ^ 2 ∧ 4 * u ≤ L ∧ u ^ 20 ≤ L ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have p2 : u ^ 2 ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by norm_num)
  have p4 : u ^ 4 ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by norm_num)
  have h256 : 256 ≤ u ^ 2 := by nlinarith
  have p5 : u ^ 5 ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by norm_num)
  have h3 : 26 * u ^ 3 ≤ u ^ 5 := by
    calc 26 * u ^ 3 ≤ u ^ 2 * u ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = u ^ 5 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hu0]; nlinarith
  · have : 1 ≤ L / u ^ 4 := (one_le_div (by positivity)).mpr (p4.trans hL)
    linarith
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hu0]
    have h4 : 4 * u ≤ u ^ 4 := by
      calc 4 * u ≤ u ^ 2 * u ^ 2 := mul_le_mul (by linarith) (by nlinarith) hu0.le (by positivity)
        _ = u ^ 4 := by ring
    nlinarith
  · have h5 : 4 * (L / u ^ 4) ≤ (L / u ^ 2) / 2 := by
      have e : L / u ^ 4 = L / u ^ 2 / u ^ 2 := by rw [div_div]; ring
      rw [e, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 0 ≤ L / u ^ 2 := by positivity
      nlinarith
    have h6 : 13 * u ≤ (L / u ^ 2) / 2 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      calc 13 * u * (u ^ 2 * 2) = 26 * u ^ 3 := by ring
        _ ≤ _ := h3.trans (p5.trans hL)
    linarith
  · have : 4 * u ≤ u ^ 2 := by nlinarith
    linarith
  · calc u ^ 20 = (u ^ 10) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hL 2

/-- The tail beyond the band is negligible: exponential decay against powers of `L` and `S`. -/
private lemma tail_small {B c u h K Q S : ℝ} (hB : 16 ≤ B) (hc : 2 ≤ c)
    (hB2 : 72 * 640 * 6400 * 2 * (2 * c) ^ 2 * 120 ≤ B) (hB3 : 4 + 2 * c ≤ B) (hu : B ^ 2 ≤ u)
    (hh0 : 0 ≤ h) (hh : h ≤ B) (hK0 : 0 ≤ K) (hK : K ≤ Real.exp B) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ 2 * c * B ^ 2) (hS0 : 0 ≤ S) (hS : S ≤ Real.exp (c * B)) :
    72 * K ^ 2 * Real.exp (-u) * (640 * (h + 1) * Q ^ 2 * S ^ 2 * 80 ^ 2) ≤ 1 := by
  have hB0 : 0 < B := by linarith
  have hEB := Real.exp_pos B
  have h1 : K ^ 2 ≤ Real.exp B ^ 2 := pow_le_pow_left₀ hK0 hK 2
  have h2 : S ^ 2 ≤ Real.exp (c * B) ^ 2 := pow_le_pow_left₀ hS0 hS 2
  have h3 : Q ^ 2 ≤ (2 * c * B ^ 2) ^ 2 := pow_le_pow_left₀ hQ0 hQ 2
  have h4 : h + 1 ≤ 2 * B := by linarith
  have h5 : B ^ 5 ≤ 120 * Real.exp B := by
    have := Real.pow_div_factorial_le_exp B hB0.le 5
    rw [div_le_iff₀ (by positivity)] at this
    have e : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [e] at this; linarith
  have h6 : B ≤ Real.exp B := by have := Real.add_one_le_exp B; linarith
  have hEu := Real.exp_pos (-u)
  have hEc := Real.exp_pos (c * B)
  calc 72 * K ^ 2 * Real.exp (-u) * (640 * (h + 1) * Q ^ 2 * S ^ 2 * 80 ^ 2)
      ≤ 72 * Real.exp B ^ 2 * Real.exp (-u) *
          (640 * (2 * B) * (2 * c * B ^ 2) ^ 2 * Real.exp (c * B) ^ 2 * 80 ^ 2) := by gcongr
    _ = (72 * 640 * 6400 * 2 * (2 * c) ^ 2) * B ^ 5 *
          (Real.exp B ^ 2 * Real.exp (c * B) ^ 2 * Real.exp (-u)) := by ring
    _ ≤ (72 * 640 * 6400 * 2 * (2 * c) ^ 2) * (120 * Real.exp B) *
          (Real.exp B ^ 2 * Real.exp (c * B) ^ 2 * Real.exp (-u)) := by gcongr
    _ = (72 * 640 * 6400 * 2 * (2 * c) ^ 2 * 120) * Real.exp B *
          (Real.exp B ^ 2 * Real.exp (c * B) ^ 2 * Real.exp (-u)) := by ring
    _ ≤ Real.exp B * Real.exp B * (Real.exp B ^ 2 * Real.exp (c * B) ^ 2 * Real.exp (-u)) := by
        have := hB2.trans h6
        gcongr
    _ = Real.exp ((4 + 2 * c) * B - u) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_add]
        congr 1; push_cast; ring
    _ ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith

/-- The frequency of the potentials: the next integer above `u`. -/
private lemma carrier_facts {u : ℝ} (hu : 16 ≤ u) :
    1 ≤ Nat.ceil u ∧ 2 * ((Nat.ceil u : ℕ) : ℝ) ≤ 4 * u ∧ u ≤ 2 * Real.pi * ((Nat.ceil u : ℕ) : ℝ) ∧
      2 * Real.pi * ((Nat.ceil u : ℕ) : ℝ) ≤ 13 * u := by
  have hu0 : 0 < u := by linarith
  have hq1 : u ≤ ((Nat.ceil u : ℕ) : ℝ) := Nat.le_ceil u
  have hq2 : ((Nat.ceil u : ℕ) : ℝ) < u + 1 := Nat.ceil_lt_add_one hu0.le
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  refine ⟨Nat.ceil_pos.mpr hu0, by linarith, by nlinarith, by nlinarith⟩

/-- The three smallness conditions of the estimate, for `B` large. -/
private lemma small_conditions {M : PCMGroupRep} (X : TBCell M) {B u c Cz : ℝ} (hB : 16 ≤ B)
    (hc2 : 2 ≤ c) (hCz : 0 < Cz)
    (hBig : 16 + Cz * (2 * c) ^ 9 * 4 + 72 * 640 * 6400 * 2 * (2 * c) ^ 2 * 120 +
      163840 * (2 * c) ^ 2 + (4 + 2 * c) ≤ B)
    (hu40 : B ^ 40 ≤ u) (hu2 : B ^ 2 ≤ u) (hLu : u ^ 10 ≤ X.L)
    (hBβ : 1 + X.β * (M.repDim : ℝ) ≤ B) (hlogS : Real.log (2 + (X.S : ℝ)) ≤ c * B) (hhB : X.h ≤ B)
    (hlogL : Real.log (X.L : ℝ) ≤ X.h) :
    Cz * (X.Q ^ 9 * (X.h + 1) * (2 / u)) ≤ 1 ∧
      72 * ((X.L : ℝ) / u) ^ 2 * Real.exp (-((X.L : ℝ) / u / ((X.L : ℝ) / u ^ 2))) *
        (640 * (X.h + 1) * X.Q ^ 2 * (X.S : ℝ) ^ 2 * 80 ^ 2) ≤ 1 ∧
      163840 * X.Q ^ 2 * u ^ 4 / (X.S : ℝ) ^ 2 ≤ 1 := by
  have hB0' : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hu16 : 16 ≤ u := le_trans (by nlinarith) hu2
  have hu0 : 0 < u := by linarith
  have hh0 := X.hh
  have hLp := X.L_pos
  have hRp := X.R_pos
  have hLS : (X.L : ℝ) ≤ X.S := X.L_le_S
  have hS0 : (0 : ℝ) < X.S := X.S_real_pos
  set c1 : ℝ := Cz * (2 * c) ^ 9 * 4 with hc1
  set c2 : ℝ := 72 * 640 * 6400 * 2 * (2 * c) ^ 2 * 120 with hc2'
  set c3 : ℝ := 163840 * (2 * c) ^ 2 with hc3
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  have hc30 : 0 ≤ c3 := by positivity
  have hRS : (X.R : ℝ) ≤ X.S := by
    rw [X.S_cast]; exact le_mul_of_one_le_right hRp.le (by exact_mod_cast X.hL)
  have hlogR : Real.log (2 + (X.R : ℝ)) ≤ c * B :=
    (Real.log_le_log (by linarith) (by linarith)).trans hlogS
  have hQ0 : 0 < X.Q := X.Q_pos
  have hQ : X.Q ≤ 2 * c * B ^ 2 := by
    have h1 : 0 ≤ Real.log (2 + (X.R : ℝ)) := X.log_nonneg'
    have h2 : 1 + Real.log (2 + (X.R : ℝ)) ≤ 2 * c * B := by nlinarith
    calc X.Q ≤ B * (2 * c * B) := mul_le_mul hBβ h2 (by linarith) hB0'.le
      _ = _ := by ring
  have hh2 : X.h + 1 ≤ 2 * B := by linarith
  have hXh0 : 0 ≤ X.h + 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : X.Q ^ 9 ≤ (2 * c * B ^ 2) ^ 9 := pow_le_pow_left₀ hQ0.le hQ 9
    have h2 : c1 * B ^ 19 ≤ u := by
      have h3 : c1 ≤ B := by linarith
      calc c1 * B ^ 19 ≤ B * B ^ 19 := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = B ^ 20 := by ring
        _ ≤ B ^ 40 := pow_le_pow_right₀ hB1 (by norm_num)
        _ ≤ u := hu40
    calc Cz * (X.Q ^ 9 * (X.h + 1) * (2 / u)) ≤
          Cz * ((2 * c * B ^ 2) ^ 9 * (2 * B) * (2 / u)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul h1 hh2 hXh0 (by positivity)) (by positivity)) hCz.le
      _ = c1 * B ^ 19 / u := by rw [hc1]; ring
      _ ≤ 1 := (div_le_one hu0).mpr h2
  · have hKH : (X.L : ℝ) / u / ((X.L : ℝ) / u ^ 2) = u := by field_simp
    rw [hKH]
    have hLe : (X.L : ℝ) ≤ Real.exp B := by
      rw [← Real.exp_log hLp]; exact Real.exp_le_exp.mpr (hlogL.trans hhB)
    have hSe : (X.S : ℝ) ≤ Real.exp (c * B) := by
      have h2 : 0 < 2 + (X.S : ℝ) := by positivity
      refine (by linarith : (X.S : ℝ) ≤ 2 + X.S).trans ?_
      rw [← Real.exp_log h2]; exact Real.exp_le_exp.mpr hlogS
    exact tail_small hB hc2 (by linarith) (by linarith) hu2 hh0 hhB (by positivity)
      ((div_le_self hLp.le (by linarith)).trans hLe) hQ0.le hQ hS0.le hSe
  · rw [div_le_one (by positivity)]
    have h1 : X.Q ^ 2 ≤ (2 * c * B ^ 2) ^ 2 := pow_le_pow_left₀ hQ0.le hQ 2
    have h2 : c3 * B ^ 4 ≤ u := by
      have h3 : c3 ≤ B := by linarith
      calc c3 * B ^ 4 ≤ B * B ^ 4 := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = B ^ 5 := by ring
        _ ≤ B ^ 40 := pow_le_pow_right₀ hB1 (by norm_num)
        _ ≤ u := hu40
    calc 163840 * X.Q ^ 2 * u ^ 4 ≤ 163840 * (2 * c * B ^ 2) ^ 2 * u ^ 4 := by gcongr
      _ = c3 * B ^ 4 * u ^ 4 := by rw [hc3]; ring
      _ ≤ u * u ^ 4 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = u ^ 5 := by ring
      _ ≤ u ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ (X.L : ℝ) ^ 2 := (scale_ineqs hu16 hLu).2.2.2.2.2
      _ ≤ _ := pow_le_pow_left₀ hLp.le hLS 2

/-- **The transverse current bound**, for all colours and both spatial directions, from the moment
bound for currents. -/
theorem transverse_bound_of_moment_bound (h51 : LiuMomentBound) :
    ∀ (M : PCMGroupRep), IsSimpleNonAbelianModel M →
      ∃ b₀ : ℕ, 1 ≤ b₀ ∧
        ∀ b : ℕ, b₀ ≤ b →
          ∃ C_W B0_W : ℝ, 0 < C_W ∧ 16 ≤ B0_W ∧
            ∀ (B0 : ℝ), B0_W ≤ B0 →
            ∀ (β : ℝ), 0 < β →
            let B := max B0 (1 + β * (M.repDim : ℝ))
            let Cstar := 8 * Real.pi / (M.cG / 2) + 2
            ∀ (R L : ℕ), 1 ≤ R → 1 ≤ L →
            ∀ (C : PinnedCellData M β (R * L)) (h : ℝ),
              1 ≤ h → h ≤ B →
              concretePinnedHessianSup M β R ≤ h →
              Real.log (2 + ((R * L : ℕ) : ℝ)) ≤ Cstar * B →
              B ^ (10 * b) ≤ (L : ℝ) →
              Real.log (L : ℝ) ≤ h →
              let M_cut := B ^ b
              let K := (L : ℝ) / B ^ (4 * b)
              let m := Nat.ceil (B ^ 4)
              ∀ (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
                (∀ a, IsInLieAlg M (T a)) →
                (∀ a a', frobInner (T a) (T a') = if a = a' then 1 else 0) →
                (∑ n ∈ intFreqDisk2Pi (4 * K), (M_cut + norm2Pi n)⁻¹ ^ 2 *
                  ∑ a : Fin M.dim, ∑ μ : Fin 2,
                    let fC := modeMidField (R * L) m n Real.cos (T a) μ
                    let fS := modeMidField (R * L) m n Real.sin (T a) μ
                    let A_pair : Matrix (Fin M.repDim) (Fin M.repDim) ℂ ×
                        Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
                      if μ = 0 then (T a, 0) else (0, T a)
                    (ringExpect M C (fun ω_ring =>
                      (ringFieldCurrent M C fC.1 fC.2 ω_ring) ^ 2 +
                      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
                        (modeAnchorVal L m n Real.cos c) ^ 2 *
                          ((h + 1) - pinnedCellHessian M (restrictSubcell C ω_ring c) A_pair.1 A_pair.2)) +
                     ringExpect M C (fun ω_ring =>
                      (ringFieldCurrent M C fS.1 fS.2 ω_ring) ^ 2 +
                      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
                        (modeAnchorVal L m n Real.sin c) ^ 2 *
                          ((h + 1) - pinnedCellHessian M (restrictSubcell C ω_ring c) A_pair.1 A_pair.2)))) ≤
                  C_W * (h + 1) * (h + 2 + Real.log (L : ℝ)) := by
  intro M hM
  obtain ⟨T₀, hskew, horth, hexp, hspan, hclosed, hsimple, hcas⟩ := hM.has_orthonormal_lie_basis
  obtain ⟨d, hd⟩ := exists_comm_coeff M T₀ hclosed hsimple hcas
  obtain ⟨Ct, Cz, hCt, hCz, htot⟩ := TBCell.total_bound hM h51 T₀ d hd
  have hdim : (0 : ℝ) < M.dim := by exact_mod_cast M.dim_pos
  set c : ℝ := 8 * Real.pi / (M.cG / 2) + 2 with hc
  have hc2 : 2 ≤ c := by
    have := M.cG_pos; have := Real.pi_pos
    have : 0 ≤ 8 * Real.pi / (M.cG / 2) := by positivity
    linarith
  set c1 : ℝ := Cz * (2 * c) ^ 9 * 4 with hc1
  set c2 : ℝ := 72 * 640 * 6400 * 2 * (2 * c) ^ 2 * 120 with hc2'
  set c3 : ℝ := 163840 * (2 * c) ^ 2 with hc3
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  have hc30 : 0 ≤ c3 := by positivity
  refine ⟨40, by norm_num, fun b hb => ⟨2 * M.dim * Ct, 16 + c1 + c2 + c3 + (4 + 2 * c), by positivity,
    by linarith, ?_⟩⟩
  intro B0 hB0 β hβ B Cstar R L hR hL C h hh1 hhB hsup hlogS hLbig hlogL M_cut K m T hT hTorth
  -- sizes
  have hBB0 : B0 ≤ B := le_max_left _ _
  have hBβ : 1 + β * (M.repDim : ℝ) ≤ B := le_max_right _ _
  have hB : 16 ≤ B := by linarith
  have hB0' : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  obtain ⟨hu, hu40, hLu, hu4, hu2⟩ := scale_facts hB hb hLbig
  have hMcut : M_cut = B ^ b := rfl
  set u : ℝ := B ^ b with hudef
  have hu0 : 0 < u := by linarith
  have hh0 : 0 ≤ h := by linarith
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hRp : (1 : ℝ) ≤ R := by exact_mod_cast hR
  -- the conditional law
  let X : TBCell M :=
    { β := β, h := h, R := R, L := L, hM := hM, hβ := hβ, hh := hh0, hR := hR, hL := hL, C := C,
      T := T₀, hskew := hskew, horth := horth, hexp := hexp, hspan := hspan, hclosed := hclosed,
      hsup := hsup }
  have hTmem : ∀ a, T a ∈ X.lie := fun a => hspan (T a) (hT a).1 (hT a).2
  have hTn : ∀ a, TBCell.nrm (T a) = 1 := fun a => by
    unfold TBCell.nrm frobNormSq; rw [hTorth a a]; simp
  have P : X.Par m u ((L : ℝ) / u ^ 2) ((L : ℝ) / u) (2 / u) := par_of_scales X hB hu hu4 hLu hlogL
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := scale_ineqs hu hLu
  have hSreal : (X.S : ℝ) = (R : ℝ) * L := X.S_cast
  have hLS : (L : ℝ) ≤ X.S := X.L_le_S
  have hS0 : (0 : ℝ) < X.S := X.S_real_pos
  obtain ⟨hqpos, hqa, hqb, hqc⟩ := carrier_facts hu
  set q : ℕ := Nat.ceil u with hq
  -- the three smallness conditions
  have hlogS' : Real.log (2 + (X.S : ℝ)) ≤ c * B := hlogS
  obtain ⟨hz1, hz2, hz3⟩ := small_conditions X hB hc2 hCz (by linarith) hu40 hu2 hLu hBβ hlogS' hhB hlogL
  have hK4 : 4 * K = 4 * ((L : ℝ) / u ^ 4) := by
    have : B ^ (4 * b) = u ^ 4 := by rw [hudef, ← pow_mul, mul_comm]
    change 4 * ((L : ℝ) / B ^ (4 * b)) = _
    rw [this]
  -- the bound for one colour and one direction
  have hone : ∀ (a : Fin M.dim) (μ : Fin 2),
      ∑ n ∈ intFreqDisk2Pi (4 * ((L : ℝ) / u ^ 4)), (u + norm2Pi n)⁻¹ ^ 2 *
        X.pw (T a) (TBCell.inDir μ fun x z => tbPsi m x z ^ 2) n ≤ Ct * (h + 1) ^ 2 := by
    intro a μ
    exact htot X rfl P hqpos (hqa.trans (s5.trans hLS)) hqb hqc s1 s2 s3 s4 hz1 hz2 hz3 μ (hTmem a) (hTn a)
  -- identification of the summands
  have hterm : ∀ (n : ℤ × ℤ) (a : Fin M.dim) (μ : Fin 2),
      X.pw (T a) (TBCell.inDir μ fun x z => tbPsi m x z ^ 2) n =
        ringExpect M C (fun ω_ring =>
          (ringFieldCurrent M C (modeMidField (R * L) m n Real.cos (T a) μ).1
            (modeMidField (R * L) m n Real.cos (T a) μ).2 ω_ring) ^ 2 +
          ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (modeAnchorVal L m n Real.cos c) ^ 2 *
            ((h + 1) - pinnedCellHessian M (restrictSubcell C ω_ring c)
              (if μ = 0 then (T a, (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)) else (0, T a)).1
              (if μ = 0 then (T a, (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)) else (0, T a)).2)) +
        ringExpect M C (fun ω_ring =>
          (ringFieldCurrent M C (modeMidField (R * L) m n Real.sin (T a) μ).1
            (modeMidField (R * L) m n Real.sin (T a) μ).2 ω_ring) ^ 2 +
          ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (modeAnchorVal L m n Real.sin c) ^ 2 *
            ((h + 1) - pinnedCellHessian M (restrictSubcell C ω_ring c)
              (if μ = 0 then (T a, (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)) else (0, T a)).1
              (if μ = 0 then (T a, (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)) else (0, T a)).2)) := by
    intro n a μ
    have e1 := X.integral_field_eq m n true μ (hTmem a) (hTn a) Real.sin rfl
    have e2 := X.integral_field_eq m n false μ (hTmem a) (hTn a) Real.cos rfl
    unfold TBCell.pw
    rw [Fintype.sum_bool, e1, e2, add_comm]
  have hfinal : ∑ n ∈ intFreqDisk2Pi (4 * ((L : ℝ) / u ^ 4)), (u + norm2Pi n)⁻¹ ^ 2 *
      ∑ a : Fin M.dim, ∑ μ : Fin 2, X.pw (T a) (TBCell.inDir μ fun x z => tbPsi m x z ^ 2) n ≤
      2 * M.dim * Ct * (h + 1) * (h + 2 + Real.log (L : ℝ)) := by
    have h1 : ∑ n ∈ intFreqDisk2Pi (4 * ((L : ℝ) / u ^ 4)), (u + norm2Pi n)⁻¹ ^ 2 *
        ∑ a : Fin M.dim, ∑ μ : Fin 2, X.pw (T a) (TBCell.inDir μ fun x z => tbPsi m x z ^ 2) n =
        ∑ a : Fin M.dim, ∑ μ : Fin 2, ∑ n ∈ intFreqDisk2Pi (4 * ((L : ℝ) / u ^ 4)),
          (u + norm2Pi n)⁻¹ ^ 2 * X.pw (T a) (TBCell.inDir μ fun x z => tbPsi m x z ^ 2) n := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [h1]
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun μ _ => hone a μ).trans ?_
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    have hlog0 : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
    have h2 : (h + 1) ^ 2 ≤ (h + 1) * (h + 2 + Real.log (L : ℝ)) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * (M.dim : ℝ) * Ct)
    calc _ = 2 * (M.dim : ℝ) * Ct * (h + 1) ^ 2 := by push_cast; ring
      _ ≤ _ := h3
      _ = _ := by ring
  rw [hK4]
  refine le_trans (le_of_eq ?_) hfinal
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun μ _ => (hterm n a μ).symm

end PCMMassGap
