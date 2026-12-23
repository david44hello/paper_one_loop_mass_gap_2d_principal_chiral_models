-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasDefs30B
public import PCMMassGap.Proofs.SectionThreeC8Calculus30B
import Mathlib

/-!
# Section 3, the gas of one step: norms of the polymers from the envelopes

`v1.tex` lines 1111-1130, `[SharpO4, (5.29)]`.

* `gas_conn_sum`: the sum over the connected families that hit a site.
* `GasData.Scales`, `gas_scales`: the comparison of the gains with the output caps.
* `restW_bound`, `seedW_bound`: the norms of the polymers.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical Filter

/-! ### 1. Connected families at a site -/

/-- The sum over all connected families whose support contains `x`. -/
lemma gas_conn_sum {ι σ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq σ] (supp : ι → Finset σ)
    (s a : ι → ℝ) {K : ℝ} (hK : 0 < K) (hs : ∀ i, 0 ≤ s i) (ha : ∀ i, 0 ≤ a i)
    (hcard : ∀ i, ((supp i).card : ℝ) ≤ K * s i)
    (hsite : ∀ x, ∑ i ∈ Finset.univ.filter (fun i => x ∈ supp i), a i * Real.exp (s i) ≤ K⁻¹) (x : σ) :
    ∑ C ∈ Finset.univ.filter (fun C : Finset ι => IsSuppConnected supp C ∧ x ∈ C.biUnion supp),
      ∏ i ∈ C, a i ≤ K⁻¹ := by
  have hprod : ∀ C : Finset ι, 0 ≤ ∏ i ∈ C, a i := fun C => Finset.prod_nonneg fun i _ => ha i
  have h := (connected_subset_weight_sum_le supp s a hK.le (inv_nonneg.2 hK.le)
    (mul_inv_cancel₀ hK.ne').le hs ha hcard Finset.univ hsite).2 x
  refine le_trans ?_ h
  have h1 : ∀ i, connSubsetWeightSum supp a Finset.univ i =
      ∑ C : Finset ι, if i ∈ C ∧ IsSuppConnected supp C then ∏ u ∈ C, a u else 0 := by
    intro i
    unfold connSubsetWeightSum
    rw [Finset.powerset_univ, Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_le_sum fun C _ => ?_
  have hnn : ∀ i ∈ Finset.univ.filter (fun i => x ∈ supp i),
      0 ≤ if i ∈ C ∧ IsSuppConnected supp C then ∏ u ∈ C, a u else 0 := fun i _ => by
    split_ifs
    · exact hprod C
    · exact le_rfl
  split_ifs with hC
  · obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.1 hC.2
    refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_filter.2 ⟨Finset.mem_univ i, hx⟩))
    rw [ite_eq_left ⟨hi, hC.1⟩]
  · exact Finset.sum_nonneg hnn

/-! ### 2. The scales -/

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ)

/-- The constant that is lost in the sum over connected families. -/
noncomputable def loss : ℝ := (𝒟.R : ℝ) ^ 𝒟.D * (3 * (𝒟.D.factorial : ℝ))

/-- The gains beat the losses: `H^{-21/10}` against the cap `H'^{-2.05}`, and `exp(-p)` against
`exp(-p'^{3/10})`. -/
structure Scales (ε : ℝ) : Prop where
  one_le_H : 1 ≤ 𝒟.H
  p_nonneg : 0 ≤ 𝒟.p
  one_le_R' : 1 ≤ 𝒟.R'
  t'_pos : 0 < 𝒟.t'
  seed_gain : 𝒟.H ^ (21 / 10 : ℝ) ≤ Real.exp 𝒟.p
  rest : 𝒟.loss * 𝒟.H ^ (-(21 / 10 : ℝ)) ≤ ε * errCap 𝒟.H'
  seed : 𝒟.loss * Real.exp (-𝒟.p) ≤ seedCap 𝒟.P 𝒟.H'

end GasData

lemma gas_ceil_log_pow (D : ℕ) : ∀ᶠ y : ℝ in atTop,
    (levelRad y : ℝ) ^ D ≤ 2 ^ D * Real.log y ^ (2 * D) := by
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with y hy
  have h1 : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hy)]; exact hy
  have h2 : (levelRad y : ℝ) ≤ 2 * Real.log y ^ 2 := by
    have h3 := (Nat.ceil_lt_add_one (sq_nonneg (Real.log y))).le
    have h4 : 1 ≤ Real.log y ^ 2 := one_le_pow₀ h1
    unfold levelRad; linarith
  calc (levelRad y : ℝ) ^ D ≤ (2 * Real.log y ^ 2) ^ D := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 D
    _ = 2 ^ D * Real.log y ^ (2 * D) := by rw [mul_pow, pow_mul]

lemma gas_scale_rest (D : ℕ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y : ℝ in atTop,
    (levelRad y : ℝ) ^ D * C * y ^ (-(21 / 10 : ℝ)) ≤ ε * y ^ (-(2.05 : ℝ)) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop ((2 * D : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1 / 20)).def
    (show (0 : ℝ) < ε / (2 ^ D * (|C| + 1)) by positivity)
  filter_upwards [h1, gas_ceil_log_pow D, eventually_ge_atTop (1 : ℝ)] with y hy h2 hy1
  have hy0 : 0 < y := by linarith
  have hlog : 0 ≤ Real.log y := Real.log_nonneg hy1
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hy
  have h3 : (levelRad y : ℝ) ^ D * C ≤ ε * y ^ (1 / 20 : ℝ) := by
    calc (levelRad y : ℝ) ^ D * C ≤ (levelRad y : ℝ) ^ D * (|C| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self C]) (by positivity)
      _ ≤ 2 ^ D * Real.log y ^ (2 * D) * (|C| + 1) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ 2 ^ D * (ε / (2 ^ D * (|C| + 1)) * y ^ (1 / 20 : ℝ)) * (|C| + 1) := by gcongr
      _ = ε * y ^ (1 / 20 : ℝ) := by field_simp
  calc (levelRad y : ℝ) ^ D * C * y ^ (-(21 / 10 : ℝ))
      ≤ ε * y ^ (1 / 20 : ℝ) * y ^ (-(21 / 10 : ℝ)) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = ε * y ^ (-(2.05 : ℝ)) := by rw [mul_assoc, ← Real.rpow_add hy0]; norm_num

lemma gas_scale_seed (D : ℕ) (C : ℝ) {P : ℝ} (hP : 1 ≤ P) : ∀ᶠ y : ℝ in atTop,
    (levelRad y : ℝ) ^ D * C * Real.exp (-(Real.log y ^ P)) ≤
      Real.exp (-((Real.log y ^ P) ^ (3 / 10 : ℝ))) := by
  have hz : Tendsto (fun y : ℝ => Real.log y ^ P) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp Real.tendsto_log_atTop
  have h1 : ∀ᶠ z : ℝ in atTop, 2 ^ D * (|C| + 1) * z ^ (2 * D) ≤ Real.exp (1 / 2 * z) := by
    have h := (isLittleO_pow_exp_pos_mul_atTop (k := 2 * D) (by norm_num : (0 : ℝ) < 1 / 2)).def
      (show (0 : ℝ) < 1 / (2 ^ D * (|C| + 1)) by positivity)
    filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with z hz hz0
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, div_mul_eq_mul_div,
      one_mul, le_div_iff₀ (by positivity)] at hz
    linarith
  filter_upwards [hz.eventually h1, hz.eventually (eventually_ge_atTop (4 : ℝ)), gas_ceil_log_pow D,
    eventually_ge_atTop (Real.exp 1)] with y hy hy4 h2 hye
  have hl : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hye)]; exact hye
  set z := Real.log y ^ P with hzdef
  have hlz : Real.log y ≤ z := by
    calc Real.log y = Real.log y ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ z := Real.rpow_le_rpow_of_exponent_le hl hP
  have h3 : z ^ (3 / 10 : ℝ) ≤ 1 / 2 * z := by
    have h4 : z ^ (3 / 10 : ℝ) ≤ z ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h5 : z ^ (1 / 2 : ℝ) ≤ 1 / 2 * z := by
      rw [← Real.sqrt_eq_rpow]
      have h6 : (2 : ℝ) ≤ Real.sqrt z := Real.le_sqrt_of_sq_le (by linarith)
      nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ z by linarith)]
    exact h4.trans h5
  have h7 : (levelRad y : ℝ) ^ D * C ≤ Real.exp (1 / 2 * z) := by
    calc (levelRad y : ℝ) ^ D * C ≤ (levelRad y : ℝ) ^ D * (|C| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self C]) (by positivity)
      _ ≤ 2 ^ D * Real.log y ^ (2 * D) * (|C| + 1) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ 2 ^ D * z ^ (2 * D) * (|C| + 1) := by gcongr
      _ = 2 ^ D * (|C| + 1) * z ^ (2 * D) := by ring
      _ ≤ _ := hy
  calc (levelRad y : ℝ) ^ D * C * Real.exp (-z)
      ≤ Real.exp (1 / 2 * z) * Real.exp (-z) := mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
    _ = Real.exp (-(1 / 2 * z)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

lemma gas_blockGamma_nonneg (M : PCMGroupRep) (L : ℕ) : 0 ≤ blockGamma M L := by
  have := M.cG_pos
  have h := Real.log_natCast_nonneg L
  unfold blockGamma; positivity

/-- The scales are as required for large `H'`. -/
theorem gas_scales (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T)
    (K : O4Consts) (d0 σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => 𝒟.Scales ε := by
  refine ⟨1, 0, one_pos, fun W D _ _ δ hδ hδ_le => ⟨16, le_rfl, fun L hL neL _ _ fam _ _ B => ?_⟩⟩
  refine ⟨0, 2, fun Cadm P _ hP2 => ?_⟩
  have hP : 1 ≤ P := by linarith
  have hγ := gas_blockGamma_nonneg M L
  have hshift : Tendsto (fun y : ℝ => y + blockGamma M L) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hev := (hshift.eventually (gas_scale_rest D (3 * (D.factorial : ℝ)) hε)).and
    ((hshift.eventually (gas_scale_seed D (3 * (D.factorial : ℝ)) hP)).and
      (eventually_ge_atTop (Real.exp (21 / 10))))
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 hev
  refine ⟨H₀, fun H' hH' h lists _ _ b _ _ S _ N _ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hH₀ H' hH'
  have hH'0 : 0 < H' := lt_of_lt_of_le (Real.exp_pos _) h3
  have hlog2 : 21 / 10 ≤ Real.log H' := by rw [Real.le_log_iff_exp_le hH'0]; exact h3
  have hlog : 1 ≤ Real.log H' := by linarith
  have h1' : 1 ≤ H' := by linarith [Real.add_one_le_exp (21 / 10 : ℝ)]
  have hlogle : Real.log H' ≤ Real.log (H' + blockGamma M L) := Real.log_le_log hH'0 (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 1 ≤ H' + blockGamma M L; linarith
  · exact Real.rpow_nonneg (by change 0 ≤ Real.log (H' + blockGamma M L); linarith) _
  · exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  · change 0 < H' ^ (-(1 / 2 : ℝ)) * Real.log H' ^ P; positivity
  · change (H' + blockGamma M L) ^ (21 / 10 : ℝ) ≤ Real.exp (Real.log (H' + blockGamma M L) ^ P)
    rw [Real.rpow_def_of_pos (by linarith)]
    refine Real.exp_le_exp.2 ?_
    set y := Real.log (H' + blockGamma M L)
    calc y * (21 / 10) ≤ y * y := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = y ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
      _ ≤ y ^ P := Real.rpow_le_rpow_of_exponent_le (by linarith) hP2
  · refine h1.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    exact Real.rpow_le_rpow_of_nonpos hH'0 (by linarith) (by norm_num)
  · refine h2.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    exact Real.rpow_le_rpow (by positivity)
      (Real.rpow_le_rpow (by linarith) hlogle (by linarith)) (by norm_num)

end PCMMassGap
