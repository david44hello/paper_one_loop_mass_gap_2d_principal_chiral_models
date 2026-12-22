-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSpinsCov30B
public import PCMMassGap.Proofs.SectionThreeGasData30B
public import PCMMassGap.Proofs.SectionThreeReserveScale30B
import Mathlib

/-!
# Section 3, the gas of one step: relations between the scales of one step

`gas_nums`: in the regime of the constants every number that depends on `L` and the operators only is below `R`,
cutoffs are smaller than every power of `R`, and the cut kernels are complete up to the size of a cutoff.
-/

@[expose] public section

namespace PCMMassGap

open Filter Classical

/-- A weaker statement holds in the same regime. -/
lemma GasRegime.mono {M : PCMGroupRep} {hM : IsSimpleNonAbelianModel M}
    {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {ch : LieChart M T} {K : O4Consts} {d0 σ : ℝ}
    {Q₁ Q₂ : GasData M σ → Prop} (h : GasRegime M hM T ch K d0 σ Q₁) (hQ : ∀ 𝒟, Q₁ 𝒟 → Q₂ 𝒟) :
    GasRegime M hM T ch K d0 σ Q₂ := by
  obtain ⟨W₁, D₁, hW₁, h⟩ := h
  refine ⟨W₁, D₁, hW₁, fun W D hW hD δ hδ hδ_le => ?_⟩
  obtain ⟨L₁, h16, h⟩ := h W D hW hD δ hδ hδ_le
  refine ⟨L₁, h16, fun L hL neL hLL hdy fam hfam hr B => ?_⟩
  obtain ⟨C₁, P₁, h⟩ := h L hL neL hLL hdy fam hfam hr B
  refine ⟨C₁, P₁, fun Cadm P hC hP => ?_⟩
  obtain ⟨H₁, h⟩ := h Cadm P hC hP
  exact ⟨H₁, fun H' hH' h' lists hcap hinv b hb1 hb2 S hS N hN =>
    hQ _ (h H' hH' h' lists hcap hinv b hb1 hb2 S hS N hN)⟩

/-- Relations between the scales of one step. `A` stands for any number that depends on `L` and on the
operators only, `n` for any fixed power of `R`. -/
structure GasData.Nums {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (K : O4Consts) (A : ℝ) (n : ℕ) : Prop where
  T_eq : 𝒟.T = T
  fam_for : K.For 𝒟.fam
  six_le : 6 ≤ 𝒟.L
  hist : 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350
  one_le_A : 1 ≤ A
  A_le_R : A ≤ 𝒟.R
  A_le_R' : A ≤ 𝒟.R'
  R'_le : 𝒟.R' ≤ 𝒟.R
  R_le : 𝒟.R ≤ 2 * 𝒟.R'
  t_pos : 0 < 𝒟.t
  t'_pos : 0 < 𝒟.t'
  t'_le : 𝒟.t' ≤ 2 * 𝒟.t
  t_le : 𝒟.t ≤ 2 * 𝒟.t'
  small : A * ((𝒟.R : ℝ) ^ n * 𝒟.t) ≤ 1
  tail : A * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L ≤ 𝒟.t'
  prec : cutPrecErr 𝒟.fam 𝒟.R ≤ holePrecLowerConst 𝒟.L / 2
  b_pos : 0 < 𝒟.b
  p_pos : 0 < 𝒟.p
  noise : Real.sqrt 𝒟.b⁻¹ * 𝒟.p ≤ 2 * 𝒟.t

lemma eventually_rad_pow (P A : ℝ) (hA : 0 ≤ A) (n : ℕ) :
    ∀ᶠ x : ℝ in atTop, A * ((radX x : ℝ) ^ n * cutX P x) ≤ 1 := by
  filter_upwards [eventually_power_exp (2 * n + P) (b := 1 / 2) (by norm_num) (A * 2 ^ n), eventually_ge_atTop 1]
    with x hx h1
  have hx0 : 0 < x := by linarith
  refine le_trans ?_ hx
  have h2 : (radX x : ℝ) ^ n ≤ 2 ^ n * x ^ (2 * (n : ℝ)) := by
    calc (radX x : ℝ) ^ n ≤ (2 * x ^ 2) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (radX_le h1) n
      _ = 2 ^ n * x ^ (2 * (n : ℝ)) := by
          rw [mul_pow, ← pow_mul, ← Real.rpow_natCast x (2 * n)]; push_cast; ring_nf
  have h3 : cutX P x = x ^ P * Real.exp (-(1 / 2) * x) := by unfold cutX; rw [mul_comm]; congr 2; ring
  rw [h3]
  calc A * ((radX x : ℝ) ^ n * (x ^ P * Real.exp (-(1 / 2) * x)))
      ≤ A * ((2 ^ n * x ^ (2 * (n : ℝ))) * (x ^ P * Real.exp (-(1 / 2) * x))) := by
        have : 0 ≤ x ^ P * Real.exp (-(1 / 2) * x) := mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 this) hA
    _ = A * 2 ^ n * (x ^ (2 * (n : ℝ) + P) * Real.exp (-(1 / 2) * x)) := by rw [Real.rpow_add hx0]; ring

/-- Kernels cut at `R / 1000` are complete up to the size of the cutoff. -/
lemma eventually_kernel_tail {P A c : ℝ} (hP : 0 ≤ P) (hA : 0 ≤ A) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, A * Real.exp (-(c * (kernelRange (radX x) : ℝ))) ≤ cutX P x := by
  filter_upwards [eventually_rad_tail P (A * Real.exp c) hP (by positivity) (c := c / 1000) (by positivity),
    eventually_rad_pow P 1 zero_le_one 0, eventually_ge_atTop 1] with x h1 h2 h3
  have hx0 : 0 < x := by linarith
  have hcut := cutX_pos (P := P) hx0
  rw [pow_zero, one_mul, one_mul] at h2
  have hR : 1 ≤ (radX x : ℝ) := by
    have := le_radX x; nlinarith
  have h4 : x ^ 2 / 1000 - 1 ≤ (kernelRange (radX x) : ℝ) := by
    have h5 : (radX x : ℝ) < 1000 * ((kernelRange (radX x) : ℝ) + 1) := by
      have : radX x < 1000 * (radX x / 1000 + 1) := by omega
      exact_mod_cast this
    have := le_radX x
    linarith
  calc A * Real.exp (-(c * (kernelRange (radX x) : ℝ)))
      ≤ A * (Real.exp c * Real.exp (-(c / 1000 * x ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ hA
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        nlinarith [mul_le_mul_of_nonneg_left h4 hc.le]
    _ ≤ A * Real.exp c * ((radX x : ℝ) ^ 2 * Real.exp (-(c / 1000 * x ^ 2))) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) hA
        exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hR)
    _ ≤ cutX P x ^ 2 := h1
    _ ≤ cutX P x := by rw [sq]; exact mul_le_of_le_one_left hcut.le h2

lemma radX_shift {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ᶠ H : ℝ in atTop, levelRad H ≤ levelRad (H + γ) ∧ levelRad (H + γ) ≤ 2 * levelRad H := by
  filter_upwards [eventually_ge_atTop (Real.exp 4), eventually_ge_atTop γ] with H h1 h2
  have hH : 0 < H := (Real.exp_pos 4).trans_le h1
  have hx : 4 ≤ Real.log H := (Real.le_log_iff_exp_le hH).mpr h1
  have hx1 : Real.log H ≤ Real.log (H + γ) := Real.log_le_log hH (by linarith)
  have hx2 : Real.log (H + γ) ≤ Real.log H + 1 := by
    have h3 : H + γ ≤ H * Real.exp 1 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log (H + γ) ≤ Real.log (H * Real.exp 1) := Real.log_le_log (by linarith) h3
      _ = _ := by rw [Real.log_mul hH.ne' (Real.exp_pos _).ne', Real.log_exp]
  constructor
  · exact Nat.ceil_le_ceil (pow_le_pow_left₀ (by linarith) hx1 2)
  · refine Nat.ceil_le.mpr ?_
    have h4 : (Real.log H) ^ 2 ≤ (levelRad H : ℝ) := Nat.le_ceil _
    push_cast
    nlinarith

theorem gas_nums (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts) (d0 σ : ℝ)
    (n : ℕ) (A : ∀ (L : ℕ), ScalarBlockOperatorFamily smoothL5Profile1D L → ℝ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => 𝒟.Nums T K (max 1 (A 𝒟.L 𝒟.fam)) n := by
  refine ⟨1, 0, one_pos, fun W D _ _ δ hδ hδ_le =>
    ⟨max 16 ⌈1350 * K.C_hist / K.m_op ^ 2⌉₊, le_max_left _ _, fun L hL neL hLL _ fam hfam _ B => ?_⟩⟩
  refine ⟨0, 0, fun Cadm P _ hP => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hγ := gas_blockGamma_nonneg M L
  have hmu : 0 < fam.m_op := fam.hm_op
  set A₁ := max 1 (A L fam) with hA₁
  have hA1 : 1 ≤ A₁ := le_max_left _ _
  have hcL := holePrecLowerConst_pos hL
  set A₂ := max A₁ (2 / holePrecLowerConst L) with hA₂
  have hA12 : A₁ ≤ A₂ := le_max_left _ _
  have hlog : Tendsto (fun H' : ℝ => Real.log (H' + blockGamma M L)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hev := (hlog.eventually (eventually_rad_pow P A₂ (by linarith) n)).and
    ((hlog.eventually (eventually_rad_pow P A₂ (by linarith) 0)).and
    ((hlog.eventually (eventually_kernel_tail (P := P) (A := 2 * A₁) (c := fam.m_op / L) hP (by linarith)
      (by positivity))).and
    ((hlog.eventually (eventually_kernel_tail (P := P) (A := famKExpConst fam) (c := fam.m_op * 4) hP
      (le_trans (sq_nonneg fam.C_M) (le_max_right _ _)) (by positivity))).and
    ((Real.tendsto_log_atTop.eventually (eventually_rad_ge A₁)).and
    ((eventually_cutoff_ratio hP hγ).and ((radX_shift hγ).and (eventually_gt_atTop 1)))))))
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 hev
  refine ⟨H₀, fun H' hH' h lists _ _ b hb1 _ S _ N _ => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, ⟨e6, e6'⟩, ⟨e7, e7'⟩, e8⟩ := hH₀ H' hH'
  have hH'0 : 0 < H' := by linarith
  have hH0 : 0 < H' + blockGamma M L := by linarith
  have hx' : 0 < Real.log H' := Real.log_pos e8
  have hx : 0 < Real.log (H' + blockGamma M L) := Real.log_pos (by linarith)
  have ht : terminalCutoff P (H' + blockGamma M L) = cutX P (Real.log (H' + blockGamma M L)) := terminalCutoff_eq hH0
  have ht0 : 0 < cutX P (Real.log (H' + blockGamma M L)) := cutX_pos hx
  have ht' : 0 < terminalCutoff P H' := by rw [terminalCutoff_eq hH'0]; exact cutX_pos hx'
  have hb0 : 0 < b := by linarith
  have hR0 : 0 ≤ (radX (Real.log (H' + blockGamma M L)) : ℝ) ^ n * cutX P (Real.log (H' + blockGamma M L)) :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) ht0.le
  have hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350 := by
    obtain ⟨h1, -, -, -, -, h6, -⟩ := hfam
    rw [h1, h6, div_le_div_iff₀ (by have := K.m_op_pos; positivity) (by norm_num)]
    have h7 : 1350 * K.C_hist / K.m_op ^ 2 ≤ L := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right _ _).trans hLL)
    rw [div_le_iff₀ (by have := K.m_op_pos; positivity)] at h7
    linarith
  refine
    { T_eq := rfl, fam_for := hfam, six_le := hL, hist := hhist, one_le_A := hA1
      A_le_R := e5.trans (by exact_mod_cast e7), A_le_R' := e5, R'_le := e7, R_le := e7'
      t_pos := ?_, t'_pos := ht', t'_le := e6', t_le := e6, small := ?_, tail := ?_, prec := ?_
      b_pos := hb0, p_pos := Real.rpow_pos_of_pos hx P, noise := ?_ }
  · change 0 < terminalCutoff P (H' + blockGamma M L); rw [ht]; exact ht0
  · change A₁ * ((radX (Real.log (H' + blockGamma M L)) : ℝ) ^ n * terminalCutoff P (H' + blockGamma M L)) ≤ 1
    rw [ht]
    exact (mul_le_mul_of_nonneg_right hA12 hR0).trans e1
  · change A₁ * cutTail fam.m_op (kernelRange (radX (Real.log (H' + blockGamma M L)))) L ≤ terminalCutoff P H'
    have h1 : cutTail fam.m_op (kernelRange (radX (Real.log (H' + blockGamma M L)))) L =
        Real.exp (-(fam.m_op / L * (kernelRange (radX (Real.log (H' + blockGamma M L))) : ℝ))) := by
      unfold cutTail; congr 2; ring
    rw [ht] at e6
    rw [h1]
    linarith
  · change famKExpConst fam * Real.exp (-(fam.m_op * (4 * (kernelRange (radX (Real.log (H' + blockGamma M L))) : ℝ)))) ≤ _
    rw [show fam.m_op * (4 * (kernelRange (radX (Real.log (H' + blockGamma M L))) : ℝ)) =
      fam.m_op * 4 * (kernelRange (radX (Real.log (H' + blockGamma M L))) : ℝ) by ring]
    refine e4.trans ?_
    rw [pow_zero, one_mul] at e2
    have h1 : 2 / holePrecLowerConst L * cutX P (Real.log (H' + blockGamma M L)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ht0.le).trans e2
    rw [div_mul_eq_mul_div, div_le_one hcL] at h1
    linarith
  · change Real.sqrt b⁻¹ * (Real.log (H' + blockGamma M L)) ^ P ≤ 2 * terminalCutoff P (H' + blockGamma M L)
    unfold terminalCutoff
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hx P).le
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq : ((H' + blockGamma M L) ^ (-(1 / 2 : ℝ))) ^ 2 = (H' + blockGamma M L)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le]
      norm_num
      exact Real.rpow_neg_one _
    rw [mul_pow, hsq, show (2 : ℝ) ^ 2 = 4 by norm_num]
    calc b⁻¹ ≤ ((H' + blockGamma M L) / 2)⁻¹ := inv_anti₀ (by linarith) hb1
      _ ≤ 4 * (H' + blockGamma M L)⁻¹ := by
          rw [inv_div, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by norm_num) (inv_pos.mpr hH0).le

end PCMMassGap
