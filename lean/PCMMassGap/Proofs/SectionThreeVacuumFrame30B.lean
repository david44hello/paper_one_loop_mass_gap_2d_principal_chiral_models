-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumScales30B
import Mathlib

/-!
# Section 3, the vacuum part: constants of the regime

* `VacFrame`: the part of the data that is fixed before `H'`.
* `VacData.Depth`: bounds of the lists and of the numbers `α_h`, `κ_h`, uniform in the depth.
* `VacRegime.of_frame`: to prove a property in the regime, one may choose constants after the frame.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter Classical

/-- The part of the data of one step that is fixed before `Cadm`, `P` and `H'`. -/
structure VacFrame (M : PCMGroupRep) where
  T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ
  L : ℕ
  neL : NeZero L
  fam : ScalarBlockOperatorFamily smoothL5Profile1D L
  spec : GroupObsSpec M L
  d0 : ℝ

attribute [instance] VacFrame.neL

/-- Properties of the frame. -/
structure VacFrame.Ok {M : PCMGroupRep} (fr : VacFrame M) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (K : O4Consts) (d0 : ℝ) (L₀ : ℕ) : Prop where
  T_eq : fr.T = T
  L_le : L₀ ≤ fr.L
  L_16 : 16 ≤ fr.L
  dyadic : ∃ k : ℕ, fr.L = 2 ^ k
  consts : K.For fr.fam
  rates : SectionFourRates fr.fam
  spec_eq : ∃ (hL : 6 ≤ fr.L) (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ generalTubeMaxRadius M hM / 2),
    fr.spec = groupSpec M hM fr.L hL δ hδ hδ_le
  d0_eq : fr.d0 = d0

/-- Data with a given frame. -/
def VacFrame.data {M : PCMGroupRep} (fr : VacFrame M) {σ : ℝ} (Cadm P H' : ℝ) (h : ℕ) (b : ℝ)
    (lists lists' : CanonLists M σ) (al ka : ℝ) : VacData M σ :=
  { T := fr.T, L := fr.L, neL := fr.neL, fam := fr.fam, spec := fr.spec, d0 := fr.d0, Cadm := Cadm, P := P,
    H' := H', h := h, b := b, lists := lists, lists' := lists', al := al, ka := ka }

/-- Bounds that are uniform in the depth, and the canonical step. -/
structure VacData.Depth {M : PCMGroupRep} {σ : ℝ} (𝒟 : VacData M σ) (B : ℝ) : Prop where
  cap : 𝒟.lists.CapLe B
  cap' : 𝒟.lists'.CapLe B
  inv : 𝒟.lists.IsInvariant 𝒟.T
  inv' : 𝒟.lists'.IsInvariant 𝒟.T
  al_le : |𝒟.al| ≤ B
  ka_le : |𝒟.ka| ≤ B
  step : 𝒟.full.IsCanonicalStep 𝒟.lists' 𝒟.al 𝒟.ka
  b_low : 𝒟.H / 2 ≤ 𝒟.b
  b_up : 𝒟.b ≤ 2 * 𝒟.H

lemma CanonLists.CapLe.mono {M : PCMGroupRep} {σ : ℝ} {P : CanonLists M σ} {B B' : ℝ} (h : P.CapLe B)
    (hB : B ≤ B') : P.CapLe B' :=
  ⟨h.1.trans hB, h.2.1.trans hB, h.2.2.1.trans hB, h.2.2.2.1.trans hB, h.2.2.2.2.1.trans hB,
    h.2.2.2.2.2.1.trans hB, h.2.2.2.2.2.2.trans hB⟩

/-- **Choice of constants.** The threshold for `H'` may depend on the frame, on the bound `B`, on `Cadm`, `P`, and on
`ε`, but not on the depth. -/
theorem VacRegime.of_frame {M : PCMGroupRep} {hM : IsSimpleNonAbelianModel M}
    {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {K : O4Consts} {d0 σ : ℝ}
    {Q : VacData M σ → ℝ → Prop} (L₀ : ℕ)
    (h : ∀ fr : VacFrame M, fr.Ok hM T K d0 L₀ → ∀ B : ℝ, 1 ≤ B → ∃ Cadm₀ P₀ : ℝ, ∀ Cadm P : ℝ, Cadm₀ ≤ Cadm →
      P₀ ≤ P → ∀ ε : ℝ, 0 < ε → ∀ᶠ H' : ℝ in atTop, ∀ (h : ℕ) (b : ℝ) (lists lists' : CanonLists M σ) (al ka : ℝ),
        (fr.data Cadm P H' h b lists lists' al ka).Depth B → Q (fr.data Cadm P H' h b lists lists' al ka) ε) :
    VacRegime M hM T K d0 σ Q := by
  refine ⟨max 16 L₀, le_max_left _ _, fun L hL neL hL₀ hk fam hK hr δ hδ hδ_le orb => ?_⟩
  obtain ⟨_, Bα, _, hα⟩ := sectionFourAlpha_converges M T hL fam hr
  let fr : VacFrame M := ⟨T, L, neL, fam, groupSpec M hM L hL δ hδ hδ_le, d0⟩
  let B : ℝ := max 1 (max Bα orb.B)
  obtain ⟨C₀, P₀, h1⟩ := h fr ⟨rfl, (le_max_right _ _).trans hL₀, (le_max_left _ _).trans hL₀, hk, hK, hr,
    ⟨hL, δ, hδ, hδ_le, rfl⟩, rfl⟩ B (le_max_left _ _)
  refine ⟨C₀, P₀, fun Cadm P hC hP ε hε => ?_⟩
  obtain ⟨H₀, h2⟩ := eventually_atTop.mp (h1 Cadm P hC hP ε hε)
  have hB : orb.B ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨H₀, fun H' hH h b hb hb' => h2 H' hH h b (orb.lists h) (orb.lists (h + 1)) _ _ ?_⟩
  exact ⟨(orb.lists_cap h).mono hB, (orb.lists_cap (h + 1)).mono hB, orb.lists_inv h, orb.lists_inv (h + 1),
    (hα h).1.trans ((le_max_left _ _).trans (le_max_right _ _)), (orb.kappa_bound h).trans hB, orb.step h, hb, hb'⟩

/-! ### Sizes of the scales -/

lemma eventually_le_levelRad (c : ℝ) : ∀ᶠ H : ℝ in atTop, c ≤ levelRad H := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 c)] with H hH
  have h1 : 1 ≤ Real.log H := (le_max_left _ _).trans hH
  have h2 : c ≤ Real.log H := (le_max_right _ _).trans hH
  unfold levelRad
  refine le_trans ?_ (Nat.le_ceil _)
  nlinarith

/-- Elementary relations between the scales. -/
structure VacData.Nums {M : PCMGroupRep} {σ : ℝ} (𝒟 : VacData M σ) : Prop where
  one_le_log : 1 ≤ Real.log 𝒟.H'
  one_le_H' : 1 ≤ 𝒟.H'
  H'_le : 𝒟.H' ≤ 𝒟.H
  H_le : 𝒟.H ≤ 2 * 𝒟.H'
  one_le_R' : 1 ≤ 𝒟.R'
  R'_le : 𝒟.R' ≤ 𝒟.R
  R_le : 𝒟.R ≤ 2 * 𝒟.R'
  t_pos : 0 < 𝒟.t
  t'_pos : 0 < 𝒟.t'
  t'_sq : 𝒟.t' ^ 2 = 𝒟.H'⁻¹ * 𝒟.pn ^ 2
  one_le_pn : 1 ≤ 𝒟.pn
  b_ge : 𝒟.H' / 2 ≤ 𝒟.b
  b_le : 𝒟.b ≤ 4 * 𝒟.H'
  b_one : 1 ≤ 𝒟.b
  b'_ge : 𝒟.H' / 4 ≤ 𝒟.b'
  b'_le : 𝒟.b' ≤ 5 * 𝒟.H'
  b'_one : 1 ≤ 𝒟.b'

/-- The relations hold for large `H'`. -/
theorem nums_of_frame {M : PCMGroupRep} {hM : IsSimpleNonAbelianModel M}
    {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {K : O4Consts} {d0 σ : ℝ} {L₀ : ℕ}
    {fr : VacFrame M} (hfr : fr.Ok hM T K d0 L₀) {B : ℝ} (hB : 1 ≤ B) (Cadm : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    ∀ᶠ H' : ℝ in atTop, ∀ (h : ℕ) (b : ℝ) (lists lists' : CanonLists M σ) (al ka : ℝ),
      (fr.data Cadm P H' h b lists lists' al ka).Depth B → (fr.data Cadm P H' h b lists lists' al ka).Nums := by
  set γ := blockGamma M fr.L with hγdef
  have hγ : 0 ≤ γ := vac_blockGamma_nonneg M (by have := hfr.L_16; omega) M.cG_pos.le
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 4, eventually_ge_atTop (16 * B + γ + 4)]
    with H' h1 h2 h b lists lists' al ka hD
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka
  have eH' : 𝒟.H' = H' := rfl
  have eH : 𝒟.H = H' + γ := rfl
  have h1' : 1 ≤ Real.log H' := by linarith
  have hH0 : 0 < H' := by linarith
  have hb1 : (H' + γ) / 2 ≤ 𝒟.b := eH ▸ hD.b_low
  have hb2 : 𝒟.b ≤ 2 * (H' + γ) := eH ▸ hD.b_up
  have hbone : 1 ≤ 𝒟.b := by linarith
  have hab := abs_le.mp hD.al_le
  have hkb : |𝒟.ka / 𝒟.b| ≤ B := by
    rw [abs_div, abs_of_pos (by linarith : 0 < 𝒟.b)]
    exact (div_le_self (abs_nonneg _) hbone).trans hD.ka_le
  have hkb' := abs_le.mp hkb
  have eb' : 𝒟.b' = 𝒟.b + 𝒟.al + 𝒟.ka / 𝒟.b := rfl
  have hlog : Real.log (H' + γ) ≤ Real.log H' + 1 := by
    have h3 : H' + γ ≤ H' * Real.exp 1 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log (H' + γ) ≤ Real.log (H' * Real.exp 1) := Real.log_le_log (by linarith) h3
      _ = Real.log H' + 1 := by rw [Real.log_mul hH0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlogp : 1 ≤ Real.log (H' + γ) := h1'.trans (Real.log_le_log hH0 (by linarith))
  have f1 : 1 ≤ 𝒟.H' := by rw [eH']; linarith
  have f2 : 𝒟.H' ≤ 𝒟.H := by rw [eH, eH']; linarith
  have f3 : 𝒟.H ≤ 2 * 𝒟.H' := by rw [eH, eH']; linarith
  have f4 : 𝒟.H' / 2 ≤ 𝒟.b := by rw [eH']; linarith
  have f5 : 𝒟.b ≤ 4 * 𝒟.H' := by rw [eH']; linarith
  have f6 : 𝒟.H' / 4 ≤ 𝒟.b' := by rw [eH', eb']; linarith
  have f7 : 𝒟.b' ≤ 5 * 𝒟.H' := by rw [eH', eb']; linarith
  have f8 : 1 ≤ 𝒟.b' := by rw [eb']; linarith
  have f9 : 𝒟.R' ≤ 𝒟.R := levelRad_mono f1 f2
  refine ⟨h1', f1, f2, f3, one_le_levelRad h1', f9, ?_, ?_, ?_, ?_, ?_, f4, f5, hbone, f6, f7, f8⟩
  · change levelRad (H' + γ) ≤ 2 * levelRad H'
    unfold levelRad
    rw [Nat.ceil_le]
    push_cast
    have h4 := Nat.le_ceil (Real.log H' ^ 2)
    nlinarith
  · exact mul_pos (Real.rpow_pos_of_pos (by rw [eH]; linarith) _) (Real.rpow_pos_of_pos (by rw [eH]; linarith) _)
  · exact mul_pos (Real.rpow_pos_of_pos hH0 _) (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos h1') _)
  · change (H' ^ (-(1 / 2 : ℝ)) * Real.log H' ^ P) ^ 2 = H'⁻¹ * (Real.log H' ^ P) ^ 2
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le, ← Real.rpow_neg_one]
    congr 1; norm_num
  · exact Real.one_le_rpow h1' hP

lemma VacData.Nums.pn_pos {M : PCMGroupRep} {σ : ℝ} {𝒟 : VacData M σ} (h : 𝒟.Nums) : 0 < 𝒟.pn := by
  linarith [h.one_le_pn]

/-- The periods of the level are large against `R'`. -/
theorem eventually_period {M : PCMGroupRep} {hM : IsSimpleNonAbelianModel M}
    {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {K : O4Consts} {d0 : ℝ} (σ : ℝ) {L₀ : ℕ}
    {fr : VacFrame M} (hfr : fr.Ok hM T K d0 L₀) {Cadm : ℝ} (P : ℝ) (hC : 2 ^ 22 ≤ Cadm) :
    ∀ᶠ H' : ℝ in atTop, ∀ (h : ℕ) (b : ℝ) (lists lists' : CanonLists M σ) (al ka : ℝ) (m : ℕ),
      (fr.data Cadm P H' h b lists lists' al ka).Per m →
        4 ≤ m ∧ 2 ^ 21 * ((fr.data Cadm P H' h b lists lists' al ka).R' + 1) ≤ m := by
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1] with H' h1 h2
  rintro h b lists lists' al ka m ⟨⟨p, hp, hmp⟩, h3⟩
  have hγ : 0 ≤ blockGamma M fr.L := vac_blockGamma_nonneg M (by have := hfr.L_16; omega) M.cG_pos.le
  change Cadm * (Nat.ceil (Real.log (H' + blockGamma M fr.L) ^ 2) : ℝ) ≤ m at h3
  have h4 : levelRad H' ≤ Nat.ceil (Real.log (H' + blockGamma M fr.L) ^ 2) :=
    levelRad_mono h1 (by linarith)
  have hR1 : 1 ≤ levelRad H' := one_le_levelRad h2
  refine ⟨?_, ?_⟩
  · rw [hmp]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  · change 2 ^ 21 * (levelRad H' + 1) ≤ m
    have h6 : ((2 ^ 21 * (levelRad H' + 1) : ℕ) : ℝ) ≤ m := by
      refine le_trans ?_ h3
      have h7 : (levelRad H' : ℝ) ≤ (Nat.ceil (Real.log (H' + blockGamma M fr.L) ^ 2) : ℝ) := by exact_mod_cast h4
      have h8 : (1 : ℝ) ≤ levelRad H' := by exact_mod_cast hR1
      push_cast
      nlinarith
    exact_mod_cast h6

lemma short_of_period {m R : ℕ} (h : 2 ^ 21 * (R + 1) ≤ m) : IsShort m R VacData.ballLoad := by
  unfold IsShort VacData.ballLoad; omega

/-- The periods of the level are large against `R'`, in the regime. -/
theorem period_short (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (K : O4Consts) (d0 : ℝ) {σ : ℝ} :
    VacRegime M hM T K d0 σ fun 𝒟 _ => ∀ m : ℕ, 𝒟.Per m → 4 ≤ m ∧ 2 ^ 21 * (𝒟.R' + 1) ≤ m := by
  refine VacRegime.of_frame 0 fun fr hfr B hB => ⟨2 ^ 22, 0, fun Cadm P hC hP ε hε => ?_⟩
  filter_upwards [eventually_period σ hfr P hC] with H' h1 h b lists lists' al ka hD
  exact h1 h b lists lists' al ka

end PCMMassGap
