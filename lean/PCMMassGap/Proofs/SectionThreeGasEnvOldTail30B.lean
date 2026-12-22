-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvOldPair30B
import Mathlib

/-!
# Section 3, the gas of one step: envelopes of the tails of the kinetic energies

The size of a tail is `envo_inTail_coef` and `envo_outTail_coef`, its derivatives are those of `envo_pairPart_D`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

lemma envo_rho_pair (M : PCMGroupRep) (u v : M.G) : |frobInner (M.ρ u) (M.ρ v)| ≤ (M.repDim : ℝ) := by
  refine (abs_frobInner_le _ _).trans (le_of_eq ?_)
  rw [fnorm_rho, fnorm_rho, Real.mul_self_sqrt (Nat.cast_nonneg _)]

lemma GasData.envo_tiny_mem {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (s : ℕ) : 0 ≤ 𝒟.tiny s ∧ 𝒟.tiny s ≤ 1 := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
  exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The end of a coordinate path belongs to it. -/
lemma envo_mem_boxPath (m : ℕ) [NeZero m] (a b : TorusSite m) : b ∈ boxPath m a b := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨?_, Or.inr rfl⟩⟩
  unfold btw
  rw [zmodDist_self, add_zero]

/-! ### 1. The input energy -/

section Input

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (f : FineRow m 𝒟.L)
  (J : Finset (TorusSite (m * 𝒟.L))) (far : Bool)

/-- Coefficients of an input tail, with the coupling. -/
noncomputable def envoInW : ℝ := 𝒟.b * envoCoef ((𝒟.tailModels m far).1.kerX m f.2)
  ((𝒟.tailModels m far).2.kerX m f.2) (fineTurn m 𝒟.L f.1) J

/-- Sites whose angles carry the attached profile of an input tail. -/
noncomputable def envoInY : Finset (TorusSite (m * 𝒟.L)) := J ∪ 𝒟.fball m (fineTurn m 𝒟.L f.1 f.2.2) 𝒟.R

lemma envo_inTailAt_le (hb : 0 ≤ 𝒟.b) (Pt : Finset (Seed m 𝒟.L)) (q : TorusConfig M (m * 𝒟.L)) :
    |𝒟.inTailAt m Pt q f J far| ≤ envoInW 𝒟 m f J far * M.repDim := by
  unfold GasData.inTailAt envoInW
  split_ifs
  · rw [abs_mul, abs_of_nonneg hb, mul_assoc]
    exact mul_le_mul_of_nonneg_left (envo_pairPart_le _ _ _ (fun y z => envo_rho_pair M _ _) J) hb
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg hb (envoCoef_nonneg _ _ _ _)) (Nat.cast_nonneg _)

/-- The letter of the empty pattern along the family. -/
lemma envo_inTail_curve (τ : ℝ) {r : ℕ} (v : Fin r → TorusSite m → Fin M.dim → ℝ)
    (z : Fin r → GasData.Field M m 𝒟.L) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : GasData.Field M m 𝒟.L) :
    (fun θ : Fin r → ℝ => 𝒟.atomVal m τ ∅ (moveCfg M 𝒟.T v θ V) u tag (Z + ∑ i, θ i • z i) (.inTail f J far)) =
      fun θ => 𝒟.attach m ∅ (𝒟.envoAng m v z V u Z θ) (envoInY 𝒟 m f J) *
        (Real.exp (-((if 2 ≤ (f.2.1 : ℕ) then 𝒟.b else 0) * GasData.pairPart ((𝒟.tailModels m far).1.kerX m f.2)
          ((𝒟.tailModels m far).2.kerX m f.2) (fineTurn m 𝒟.L f.1)
          (fun y => M.ρ (𝒟.envoSpin m v z V u Z θ (fineTurn m 𝒟.L f.1 y))) J)) - 1) := by
  funext θ
  change _ * (Real.exp (-(𝒟.inTailAt m ∅ _ f J far)) - 1) = _
  have h1 : 𝒟.inTailAt m ∅ (𝒟.envoSpin m v z V u Z θ) f J far = (if 2 ≤ (f.2.1 : ℕ) then 𝒟.b else 0) *
      GasData.pairPart ((𝒟.tailModels m far).1.kerX m f.2) ((𝒟.tailModels m far).2.kerX m f.2) (fineTurn m 𝒟.L f.1)
        (fun y => M.ρ (𝒟.envoSpin m v z V u Z θ (fineTurn m 𝒟.L f.1 y))) J := by
    unfold GasData.inTailAt
    by_cases h2 : 2 ≤ (f.2.1 : ℕ)
    · rw [ite_eq_left h2, ite_eq_left ⟨h2, fun ⟨e, he, _⟩ => absurd he (Finset.notMem_empty _)⟩]
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.1, zero_mul]
  change _ * (Real.exp (-(𝒟.inTailAt m ∅ (𝒟.envoSpin m v z V u Z θ) f J far)) - 1) = _
  rw [h1]
  rfl

/-- All sites of the profile lie well inside the support. -/
lemma envo_inTail_reg (hL : 16 ≤ 𝒟.L) (hR : 𝒟.R ≤ 2 * 𝒟.R') (hR' : 8 ≤ 𝒟.R') :
    ∀ y ∈ envoInY 𝒟 m f J, ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L y) Y ≤ 𝒟.R' / 4 →
      Y ∈ 𝒟.supp m (.inTail f J far) := by
  intro y hy Y hY
  rcases Finset.mem_union.mp hy with hy | hy
  · refine 𝒟.envo_mem_supp m (y := blockOfFine m 𝒟.L y) ?_ (hY.trans (Nat.div_le_self _ _))
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨y, hy, envo_mem_boxPath m _ _⟩)
  · refine 𝒟.envo_mem_supp m (y := blockOfFine m 𝒟.L (fineTurn m 𝒟.L f.1 f.2.2)) (Finset.mem_insert_self _ _) ?_
    have h1 := spin_block_dist_div (m := m) (L := 𝒟.L) (fineTurn m 𝒟.L f.1 f.2.2) y
    have h2 : torusSiteDist (m * 𝒟.L) (fineTurn m 𝒟.L f.1 f.2.2) y ≤ 𝒟.R := (Finset.mem_filter.mp hy).2
    have h3 : torusSiteDist (m * 𝒟.L) (fineTurn m 𝒟.L f.1 f.2.2) y / 𝒟.L ≤ 𝒟.R / 16 :=
      (Nat.div_le_div_right h2).trans (Nat.div_le_div_left hL (by norm_num))
    have h4 := torusSiteDist_triangle m (blockOfFine m 𝒟.L (fineTurn m 𝒟.L f.1 f.2.2)) (blockOfFine m 𝒟.L y) Y
    omega

lemma envo_inY_card (hR : 1 ≤ 𝒟.R) (hJ : J.card ≤ 2) : ((envoInY 𝒟 m f J).card : ℝ) ≤ 11 * (𝒟.R : ℝ) ^ 2 := by
  have h1 : (envoInY 𝒟 m f J).card ≤ J.card + (𝒟.fball m (fineTurn m 𝒟.L f.1 f.2.2) 𝒟.R).card :=
    Finset.card_union_le _ _
  have h2 : (𝒟.fball m (fineTurn m 𝒟.L f.1 f.2.2) 𝒟.R).card ≤ (2 * 𝒟.R + 1) ^ 2 :=
    torusSiteDist_ball_card_le (m * 𝒟.L) _ _
  have h3 : (envoInY 𝒟 m f J).card ≤ 11 * 𝒟.R ^ 2 := by nlinarith
  exact_mod_cast h3

end Input

/-- **Tails of the input energy.** TeX: 1081-1095, O4: (5.23)-(5.25). -/
theorem envo_inTail (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ f J far, 𝒟.LetterBound m (.inTail f J far) := by
  obtain ⟨C, hC, hpair⟩ := envo_pairPart_D (M := M) hT
  obtain ⟨C₂, hC₂, hatt⟩ := envo_att M
  refine ((((envo_curve M hM T hT ch K hd0 hd0_lt hσ).and (gas_nums M hM T ch K d0 σ 1 fun _ _ => 8)).and
    (envo_nums M hM T ch K d0 σ 0 (fun _ _ => 1) (fun _ _ => 1) fun _ _ _ => one_pos)).and
    (envo_inTail_coef M hM T ch K d0 σ 120 (envoTailK M.repDim C C₂))).mono fun 𝒟 h m _ hm f J far => ?_
  obtain ⟨⟨⟨hcur, hN⟩, hE⟩, hco⟩ := h
  have hR8 : (8 : ℝ) ≤ 𝒟.R := (le_max_right _ _).trans hN.A_le_R
  have hR1 : (1 : ℝ) ≤ 𝒟.R := by linarith
  have hR1' : 1 ≤ 𝒟.R := by exact_mod_cast hR1
  have hR'8 : 8 ≤ 𝒟.R' := by exact_mod_cast (le_max_right _ _).trans hN.A_le_R'
  have hb := hN.b_pos
  have ht := hN.t_pos
  have hRt : 0 < (𝒟.R : ℝ) * 𝒟.t := mul_pos (by linarith) ht
  have ht1 : 𝒟.t ≤ 1 := envo_t_le_one hN hR1
  set w : ℝ := envoInW 𝒟 m f J far with hwdef
  have hw : 0 ≤ w := mul_nonneg hb.le (envoCoef_nonneg _ _ _ _)
  set τ₀ : ℝ := 𝒟.tiny (𝒟.baseLoad m (.inTail f J far)) with hτ₀
  obtain ⟨hτ0, hτ1⟩ := 𝒟.envo_tiny_mem (𝒟.baseLoad m (.inTail f J far))
  have hnum : envoTailK M.repDim C C₂ * (𝒟.R : ℝ) ^ 120 * w ≤ τ₀ := hco m hm f J far
  have hmaj : 𝒟.maj m (.inTail f J far) = τ₀ := rfl
  have hgrow : 𝒟.growth m (.inTail f J far) = 0 := rfl
  have hrep : (0 : ℝ) ≤ M.repDim := Nat.cast_nonneg _
  have hX : (1 : ℝ) ≤ 12 * C₂ * 𝒟.R ^ 2 * (𝒟.R ^ 13 * 1) := by
    have h1 := one_le_pow₀ (n := 2) hR1
    have h2 := one_le_pow₀ (n := 13) hR1
    rw [mul_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) h1) h2
  obtain ⟨hw1, hw2, hw3, -⟩ := envo_tail_fin (r := 0) hrep hC hC₂ hR1 le_rfl hw hτ1 hnum (Nat.zero_le _) le_rfl hX
  constructor
  · -- size
    intro τ _ Pt _ V _ u tag Z
    rw [hmaj, hgrow, zero_mul, Real.exp_zero, mul_one]
    obtain ⟨a0, a1⟩ := 𝒟.envo_attach_mem m Pt (𝒟.ang m Pt V u Z) (envoInY 𝒟 m f J)
    exact envo_size a0 a1 (envo_inTailAt_le 𝒟 m f J far hb.le Pt (𝒟.spins m Pt V u Z)) hw1 hw2
  · -- derivatives
    intro B hB r v z hv hzB V hV u tag Z
    rw [envo_inTail_curve 𝒟 m f J far (4 * 𝒟.t') v z V u tag Z, hgrow, zero_mul, Real.exp_zero, mul_one, hmaj]
    obtain ⟨⟨D₁, hD₁, hc1⟩, hc2⟩ := hcur m hm (envoInY 𝒟 m f J) _
      (envo_inTail_reg 𝒟 m f J far hE.L_ge hN.R_le hR'8) B hB r v z hv hzB V hV u Z
    have key : ∀ D : ℝ, 0 ≤ D → (∀ y ∈ envoInY 𝒟 m f J, 𝒟.EnvoCurve m v z V u Z y D) →
        EnvoD (fun θ => 𝒟.attach m ∅ (𝒟.envoAng m v z V u Z θ) (envoInY 𝒟 m f J) *
          (Real.exp (-((if 2 ≤ (f.2.1 : ℕ) then 𝒟.b else 0) * GasData.pairPart ((𝒟.tailModels m far).1.kerX m f.2)
            ((𝒟.tailModels m far).2.kerX m f.2) (fineTurn m 𝒟.L f.1)
            (fun y => M.ρ (𝒟.envoSpin m v z V u Z θ (fineTurn m 𝒟.L f.1 y))) J)) - 1)) 0
          (envoE * (w * C)) ((envoInY 𝒟 m f J).card * (C₂ * D) + D) := by
      intro D hD hc
      have hA : 0 ≤ ((envoInY 𝒟 m f J).card : ℝ) * (C₂ * D) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) hD)
      have hwC : 0 ≤ w * C := mul_nonneg hw (by linarith)
      rcases hatt 𝒟 m v z V u Z (envoInY 𝒟 m f J) D hD hRt hc with h0 | ⟨hsmall, ha⟩
      · refine envo_D_zero ?_ (mul_nonneg (zero_le_one.trans envo_one_le_E) hwC) (add_nonneg hA hD)
        filter_upwards [h0] with θ hθ
        rw [hθ, zero_mul]
      · obtain ⟨y, hy⟩ := envo_choose_curve 𝒟 hN.T_eq m v z V u Z (fun w => w) (envoInY 𝒟 m f J) D hc hsmall
        have h1 := hpair ((𝒟.tailModels m far).1.kerX m f.2) ((𝒟.tailModels m far).2.kerX m f.2)
          (fineTurn m 𝒟.L f.1) J (0 : Fin r → ℝ) (𝒟.envoSpin m v z V u Z) (𝒟.envoSpin m v z V u Z 0) y D 𝒟.t
          (if 2 ≤ (f.2.1 : ℕ) then 𝒟.b else 0) hD ht ht1 fun w' hw' => hy w' (Finset.mem_union_left _ hw')
        have h2 : |(if 2 ≤ (f.2.1 : ℕ) then 𝒟.b else 0)| ≤ 𝒟.b := by
          split_ifs
          · rw [abs_of_pos hb]
          · rw [abs_zero]; exact hb.le
        have h3 := h1.mono hD (K' := w * C) (by
          rw [hwdef]; unfold envoInW; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right h2 (mul_nonneg (envoCoef_nonneg _ _ _ _) (by linarith))) le_rfl
        have h4 := ha.mul (envo_D_exp h3 hw3 hD) hA hD
        rwa [one_mul] at h4
    refine envo_finish ⟨_, _, key D₁ (by linarith) hc1⟩ fun hr => ⟨_, _, key _ (by positivity) (hc2 hr), ?_⟩
    by_cases hw0 : w = 0
    · rw [hw0, zero_mul, mul_zero, zero_mul]; positivity
    · have hJ : J.card ≤ 2 := envoCoef_card _ _ _ fun h0 => hw0 (by rw [hwdef]; unfold envoInW; rw [h0, mul_zero])
      have hY := envo_inY_card 𝒟 m f J hR1' hJ
      have hY0 : (0 : ℝ) ≤ (envoInY 𝒟 m f J).card := Nat.cast_nonneg _
      have hD1 : 1 ≤ (𝒟.R : ℝ) ^ 13 * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR1) hB
      set D : ℝ := 𝒟.R ^ 13 * B with hD
      have hC₂D : 0 ≤ C₂ * D := mul_nonneg (by linarith) (by linarith)
      have hP1 : 1 ≤ ((envoInY 𝒟 m f J).card : ℝ) * (C₂ * D) + D := by
        have := mul_nonneg hY0 hC₂D
        linarith
      have hP : ((envoInY 𝒟 m f J).card : ℝ) * (C₂ * D) + D ≤ 12 * C₂ * 𝒟.R ^ 2 * D := by
        have h1 := mul_le_mul_of_nonneg_right hY hC₂D
        have h2 : (1 : ℝ) ≤ C₂ * 𝒟.R ^ 2 := one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ hR1)
        have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ D)
        linarith
      exact (envo_tail_fin hrep hC hC₂ hR1 hB hw hτ1 hnum hr hP1 hP).2.2.2

/-! ### 2. The output energy -/

/-- Coefficients of an output tail, with the coupling. -/
noncomputable def envoOutW {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (E : CoarseRow m)
    (J : Finset (TorusSite m)) (far : Bool) : ℝ := 𝒟.b * envoCoef ((𝒟.tailModels m far).1.kerX' m E.2)
  ((𝒟.tailModels m far).2.kerX' m E.2) (coarseTurn m E.1) J

lemma envo_outTailAt_le {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (hb : 0 ≤ 𝒟.b) (τ : ℝ)
    (V : TorusConfig M m) (E : CoarseRow m) (J : Finset (TorusSite m)) (far : Bool) :
    |𝒟.outTailAt m τ V E J far| ≤ envoOutW 𝒟 m E J far * M.repDim := by
  unfold GasData.outTailAt envoOutW
  split_ifs
  · rw [abs_mul, abs_of_nonneg hb, mul_assoc]
    exact mul_le_mul_of_nonneg_left (envo_pairPart_le _ _ _ (fun y z => envo_rho_pair M _ _) J) hb
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg hb (envoCoef_nonneg _ _ _ _)) (Nat.cast_nonneg _)

/-- **Tails of the output energy.** TeX: 1081-1095, O4: (5.23)-(5.25). -/
theorem envo_outTail (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (_hd0 : 0 < d0) (_hd0_lt : d0 < K.c0 / 16) (_hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ E J far, 𝒟.LetterBound m (.outTail E J far) := by
  obtain ⟨C, hC, hpair⟩ := envo_pairPart_D (M := M) hT
  refine (((gas_nums M hM T ch K d0 σ 1 fun _ _ => 8).and
    (envo_nums M hM T ch K d0 σ 0 (fun _ _ => 1) (fun _ _ => 1) fun _ _ _ => one_pos)).and
    (envo_outTail_coef M hM T ch K d0 σ 120 (envoTailK M.repDim C 1))).mono fun 𝒟 h m _ hm E J far => ?_
  obtain ⟨⟨hN, hE⟩, hco⟩ := h
  have hR8 : (8 : ℝ) ≤ 𝒟.R := (le_max_right _ _).trans hN.A_le_R
  have hR1 : (1 : ℝ) ≤ 𝒟.R := by linarith
  have hb := hN.b_pos
  have ht := hN.t_pos
  have ht' := hN.t'_pos
  have ht1 : 𝒟.t ≤ 1 := envo_t_le_one hN hR1
  set w : ℝ := envoOutW 𝒟 m E J far with hwdef
  have hw : 0 ≤ w := mul_nonneg hb.le (envoCoef_nonneg _ _ _ _)
  set τ₀ : ℝ := 𝒟.tiny (𝒟.baseLoad m (.outTail E J far)) with hτ₀
  obtain ⟨hτ0, hτ1⟩ := 𝒟.envo_tiny_mem (𝒟.baseLoad m (.outTail E J far))
  have hnum : envoTailK M.repDim C 1 * (𝒟.R : ℝ) ^ 120 * w ≤ τ₀ := hco m hm E J far
  have hmaj : 𝒟.maj m (.outTail E J far) = τ₀ := rfl
  have hgrow : 𝒟.growth m (.outTail E J far) = 0 := rfl
  have hrep : (0 : ℝ) ≤ M.repDim := Nat.cast_nonneg _
  have hX : ∀ B : ℝ, 1 ≤ B → 17 * B ≤ 12 * 1 * 𝒟.R ^ 2 * (𝒟.R ^ 13 * B) := fun B hB => by
    have h1 : (8 : ℝ) ≤ 𝒟.R ^ 2 := hR8.trans (le_self_pow₀ hR1 two_ne_zero)
    have h2 := one_le_pow₀ (n := 13) hR1
    have h3 : B ≤ 𝒟.R ^ 13 * B := le_mul_of_one_le_left (by linarith) h2
    calc 17 * B ≤ 12 * 1 * 8 * B := by linarith
      _ ≤ 12 * 1 * 𝒟.R ^ 2 * (𝒟.R ^ 13 * B) := by gcongr
  obtain ⟨hw1, hw2, hw3, -⟩ := envo_tail_fin (r := 0) (P := 1) hrep hC le_rfl hR1 le_rfl hw hτ1 hnum (Nat.zero_le _)
    le_rfl (by linarith [hX 1 le_rfl])
  constructor
  · -- size
    intro τ _ Pt _ V _ u tag Z
    rw [hmaj, hgrow, zero_mul, Real.exp_zero, mul_one]
    change |Real.exp (𝒟.outTailAt m τ V E J far) - 1| ≤ _
    have h1 : Real.exp (𝒟.outTailAt m τ V E J far) - 1 =
        1 * (Real.exp (-(-𝒟.outTailAt m τ V E J far)) - 1) := by rw [neg_neg, one_mul]
    rw [h1]
    exact envo_size zero_le_one le_rfl (by rw [abs_neg]; exact envo_outTailAt_le 𝒟 m hb.le τ V E J far) hw1 hw2
  · -- derivatives
    intro B hB r v z hv _ V hV u tag Z
    rw [hgrow, zero_mul, Real.exp_zero, mul_one, hmaj]
    have hB0 : 0 < B := by linarith
    -- the letter near the base point
    have hev : (fun θ : Fin r → ℝ => 𝒟.atomVal m (4 * 𝒟.t') ∅ (moveCfg M 𝒟.T v θ V) u tag (Z + ∑ i, θ i • z i)
        (.outTail E J far)) =ᶠ[𝓝 0] fun θ => Real.exp (-(-(if 2 ≤ (E.2.1 : ℕ) then 𝒟.b else 0) *
          GasData.pairPart ((𝒟.tailModels m far).1.kerX' m E.2) ((𝒟.tailModels m far).2.kerX' m E.2)
            (coarseTurn m E.1) (fun y => M.ρ (moveCfg M 𝒟.T v θ V (coarseTurn m E.1 y))) J)) - 1 := by
      have hEc : Continuous (expG M 𝒟.T) := by rw [hN.T_eq]; exact ch.exp_cont
      filter_upwards [envo_mask_true 𝒟 m hEc ht' hE.mask E (𝒟.supp m (.outTail E J far))
        (fun Y hY => 𝒟.envo_mem_supp m (Finset.mem_insert_self _ _) hY) hV v] with θ hθ
      change Real.exp (𝒟.outTailAt m (4 * 𝒟.t') (moveCfg M 𝒟.T v θ V) E J far) - 1 = _
      unfold GasData.outTailAt
      by_cases h2 : 2 ≤ (E.2.1 : ℕ)
      · rw [ite_eq_left h2, ite_eq_left ⟨h2, hθ⟩, neg_mul, neg_neg]
      · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.1, neg_zero, zero_mul, neg_zero]
    set D : ℝ := (2 * r + 1) * B with hD
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith) hB
    have key : EnvoD (fun θ : Fin r → ℝ => 𝒟.atomVal m (4 * 𝒟.t') ∅ (moveCfg M 𝒟.T v θ V) u tag
        (Z + ∑ i, θ i • z i) (.outTail E J far)) 0 (envoE * (w * C)) D := by
      have h1 := hpair ((𝒟.tailModels m far).1.kerX' m E.2) ((𝒟.tailModels m far).2.kerX' m E.2)
        (coarseTurn m E.1) J (0 : Fin r → ℝ) (fun θ => moveCfg M 𝒟.T v θ V) V
        (fun w' θ => WithLp.toLp 2 (envoDir (fun i => v i w') θ)) D 𝒟.t (-(if 2 ≤ (E.2.1 : ℕ) then 𝒟.b else 0))
        (by linarith) ht ht1 fun w' hw' => by
          refine ⟨envo_linear_curve (fun i => v i w') (s := 𝒟.t' * B) (by positivity) (fun i => ?_) ht.le hD1 ?_, ?_⟩
          · refine hv i w' (𝒟.envo_mem_supp m (y := w') ?_ (by rw [torusSiteDist_self]; exact Nat.zero_le _))
            exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨w', hw', envo_mem_boxPath m _ _⟩)
          · have h2 : 𝒟.t' * B ≤ 2 * 𝒟.t * B := mul_le_mul_of_nonneg_right hN.t'_le hB0.le
            have h3 := mul_le_mul_of_nonneg_left h2 hr0
            have h4 : 0 ≤ B * 𝒟.t := by positivity
            rw [hD]; linarith
          · refine Filter.Eventually.of_forall fun θ => ?_
            rw [hN.T_eq]; rfl
      have h2 : |(-(if 2 ≤ (E.2.1 : ℕ) then 𝒟.b else 0))| ≤ 𝒟.b := by
        rw [abs_neg]
        split_ifs
        · rw [abs_of_pos hb]
        · rw [abs_zero]; exact hb.le
      have h3 := h1.mono (by linarith) (K' := w * C) (by
        rw [hwdef]; unfold envoOutW; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right h2 (mul_nonneg (envoCoef_nonneg _ _ _ _) (by linarith))) le_rfl
      exact (envo_D_exp h3 hw3 (by linarith)).congr hev
    refine envo_finish ⟨_, _, key⟩ fun hr => ⟨_, _, key, ?_⟩
    have hr8 : (r : ℝ) ≤ 8 := by exact_mod_cast hr
    have hD17 : D ≤ 17 * B := mul_le_mul_of_nonneg_right (by linarith) hB0.le
    exact (envo_tail_fin hrep hC le_rfl hR1 hB hw hτ1 hnum hr hD1 (hD17.trans (hX B hB))).2.2.2

end PCMMassGap
