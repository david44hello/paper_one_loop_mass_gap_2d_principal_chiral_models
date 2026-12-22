-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeTests30B
public import PCMMassGap.Proofs.SectionThreeOrbit30B
public import PCMMassGap.Proofs.SectionThreeBounds30B
public import PCMMassGap.Proofs.SectionThreeGas30B
public import PCMMassGap.Proofs.SectionThreeVacuum30B
public import PCMMassGap.Proofs.SectionThreeCover30B
public import PCMMassGap.Proofs.SectionThreeExtract30B
public import PCMMassGap.Proofs.SectionFourSelector30B
public import PCMMassGap.Proofs.SectionFourRow30B
public import PCMMassGap.Proofs.BlockMeanReserveAndHistory30B
import Mathlib

/-!
# Section 3: Proposition 3.1 from its steps

* `one_step`: one whole step. A state of the class at level `H' + γ` goes to a state at level
  `H'`, and the next coupling may be shifted by any `η` with `|η| ≤ H'⁻²`.
* `exists_injective_near`, `next_layer`: the next layer. The shifts are chosen such that the map from `b` to the
  next coupling is injective. The state of a layer is then a function of the depth, the level and
  the coupling alone (`v1.tex` lines 924-930), and no comparison of two inputs is needed.
* `exists_renewed_core`: the record `RenewedStepCoreData` with the coefficients `sectionFourAlpha`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. An injective function near a given one -/

/-- Every real function has an injective function within distance `θ`. -/
lemma exists_injective_near (x : ℝ → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ y : ℝ → ℝ, Function.Injective y ∧ ∀ b, |y b - x b| ≤ θ := by
  let φ : ℝ → ℝ := fun b => Real.exp (-Real.exp b)
  have hφ0 : ∀ b, 0 < φ b := fun b => Real.exp_pos _
  have hφ1 : ∀ b, φ b < 1 := fun b => by
    have : -Real.exp b < 0 := neg_lt_zero.mpr (Real.exp_pos b)
    simpa [φ] using this
  have hφinj : Function.Injective φ := fun b b' h => by
    have h1 : -Real.exp b = -Real.exp b' := Real.exp_injective h
    exact Real.exp_injective (neg_injective h1)
  refine ⟨fun b => θ * (⌊x b / θ⌋ + φ b), ?_, fun b => ?_⟩
  · intro b b' h
    have h1 : (⌊x b / θ⌋ : ℝ) + φ b = ⌊x b' / θ⌋ + φ b' := mul_left_cancel₀ hθ.ne' h
    have h2 := congrArg Int.fract h1
    rw [Int.fract_intCast_add, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨(hφ0 b).le, hφ1 b⟩,
      Int.fract_eq_self.mpr ⟨(hφ0 b').le, hφ1 b'⟩] at h2
    exact hφinj h2
  · have h1 : θ * (⌊x b / θ⌋ + φ b) - x b = θ * (φ b - Int.fract (x b / θ)) := by
      have h2 : (⌊x b / θ⌋ : ℝ) = x b / θ - Int.fract (x b / θ) := by
        rw [Int.self_sub_fract]
      rw [h2]
      field_simp
      ring
    rw [h1, abs_mul, abs_of_pos hθ]
    have h3 : |φ b - Int.fract (x b / θ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hφ0 b, hφ1 b, Int.fract_nonneg (x b / θ), Int.fract_lt_one (x b / θ)]
    calc θ * |φ b - Int.fract (x b / θ)| ≤ θ * 1 := mul_le_mul_of_nonneg_left h3 hθ.le
      _ = θ := mul_one θ

/-! ### 2. One whole step -/

/-- All choices of Section 3 in their order, with the properties used below. -/
structure StepSystem (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) where
  L : ℕ
  hL : 6 ≤ L
  dyadic : ∃ q : ℕ, 1 ≤ q ∧ L = 2 ^ q
  [neZero : NeZero L]
  fam : ScalarBlockOperatorFamily smoothL5Profile1D L
  rates : SectionFourRates fam
  d0 : ℝ
  hd0 : 0 < d0
  hd0_lt : d0 < fam.c0 / 16
  δ : ℝ
  hδ : 0 < δ
  hδ_le : δ ≤ generalTubeMaxRadius M hM / 2
  σ : ℝ
  hσ : 0 < σ
  orb : CanonOrbit T hL fam (groupSpec M hM L hL δ hδ hδ_le) σ
  Cadm : ℝ
  hCadm : 0 < Cadm
  P : ℝ
  hP : 2 ≤ P
  H₀ : ℝ
  eight_le : 8 ≤ H₀
  gamma_le : blockGamma M L ≤ H₀
  exp_lt : Real.exp (2 * P) < H₀
  /-- One block step, from level `H' + γ` to level `H'`. -/
  step : ∀ H' : ℝ, H₀ ≤ H' → ∀ (h : ℕ) (b : ℝ), (H' + blockGamma M L) / 2 ≤ b →
    b ≤ 2 * (H' + blockGamma M L) → ∀ S : ClassState M, InClass T L Cadm P (H' + blockGamma M L) S →
    ∃ Δ : ℝ, |Δ| ≤ H' ^ (-(1.05 : ℝ)) ∧ ∀ η : ℝ, |η| ≤ H' ^ (-(2 : ℝ)) →
      ∃ S' : ClassState M, InClass T L Cadm P H' S' ∧
        ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H' m → ∃ c : ℝ, 0 < c ∧ ∀ V : TorusConfig M m,
          oneStepPushforwardWeight M (groupSpec M hM L hL δ hδ hδ_le) m b
              (classWeight T fam d0 (orb.lists h) P h (H' + blockGamma M L) b S (m * L)) V =
            c * classWeight T fam d0 (orb.lists (h + 1)) P (h + 1) H' (orb.nextB h b + Δ + η) S' m V
  /-- The first layer. -/
  init : ∀ H : ℝ, H₀ ≤ H → ∀ b : ℝ, H / 2 ≤ b → b ≤ 2 * H →
    ∃ S : ClassState M, InClass T L Cadm P H S ∧
      ∀ (n : ℕ) [NeZero n], LevelPeriod M L Cadm H n → ∀ V : TorusConfig M n,
        classWeight T fam d0 (orb.lists 0) P 0 H b S n V = torusBoltzmannWeight M n b V
  CR : ℝ
  hCR : 0 ≤ CR
  reg_bound : ∀ H : ℝ, H₀ ≤ H → ∀ b : ℝ, H / 2 ≤ b → b ≤ 2 * H → ∀ (h : ℕ) (S : ClassState M),
    InClass T L Cadm P H S → ∀ (n : ℕ) [NeZero n], LevelPeriod M L Cadm H n →
    ∀ V : TorusConfig M n, |S.regularPart T (orb.lists h) P H b n V| ≤ CR * (n : ℝ) ^ 2
  CE : ℝ
  hCE : 4 ≤ CE
  energy_small : ∀ (h n : ℕ) [NeZero n] (P H : ℝ) (V : TorusConfig M n), 2 ≤ P → 8 ≤ H →
    torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
    kinEnergy fam d0 h n (terminalCutoff P H) V ≤ CE * (n : ℝ) ^ 2 / H
  CA : ℝ
  alpha_lim : ℝ
  hCA : 0 ≤ CA
  alpha_bound : ∀ h, |sectionFourAlpha M T hL fam h| ≤ CA
  alpha_conv : ∀ h, |sectionFourAlpha M T hL fam h - alpha_lim| ≤ CA * (1 / 2 : ℝ) ^ h

attribute [instance] StepSystem.neZero

lemma blockGamma_nonneg (M : PCMGroupRep) (L : ℕ) : 0 ≤ blockGamma M L := by
  unfold blockGamma
  have h1 : 0 ≤ Real.log (L : ℝ) := Real.log_natCast_nonneg L
  have h2 := M.cG_pos
  positivity

lemma blockGamma_pos (M : PCMGroupRep) {L : ℕ} (hL : 2 ≤ L) : 0 < blockGamma M L := by
  unfold blockGamma
  have h1 : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast hL)
  have h2 := M.cG_pos
  positivity

/-- The canonical part of a step keeps the coupling near its band. -/
lemma nextB_band {γ A b κ α H' : ℝ} (hγ : 0 ≤ γ) (hα : |α| ≤ A) (hκ : |κ| ≤ A)
    (hH : 8 ≤ H') (hAH : 8 * A ≤ H') (h1 : (H' + γ) / 2 ≤ b) (h2 : b ≤ 2 * (H' + γ))
    (hγ4 : 8 * γ ≤ H') : H' / 4 ≤ b + α + κ / b ∧ b + α + κ / b ≤ 4 * H' := by
  have hb1 : 1 ≤ b := by linarith
  have hκb : |κ / b| ≤ A := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < b)]
    exact (div_le_self (abs_nonneg _) hb1).trans hκ
  obtain ⟨h3, h4⟩ := abs_le.mp hα
  obtain ⟨h5, h6⟩ := abs_le.mp hκb
  constructor <;> linarith

lemma exists_ge_realList (l : List ℝ) : ∃ x : ℝ, ∀ y ∈ l, y ≤ x := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨max a x, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | h
    · exact le_max_left _ _
    · exact (hx y h).trans (le_max_right _ _)

lemma exists_ge_natList (l : List ℕ) : ∃ x : ℕ, ∀ y ∈ l, y ≤ x := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨max a x, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | h
    · exact le_max_left _ _
    · exact (hx y h).trans (le_max_right _ _)

set_option maxHeartbeats 800000 in
/-- The choices of Section 3 can be made: first the group data and the constants of the scalar
operators, then `d₀`, the rate `σ`, the small numbers `ε₁`, `ε₂` and the tube radius `δ`, then `L`, then the orbit, then
`Cadm` and `P`, and last `H₀`. This is the order `[SharpO4, (5.43)]`. -/
theorem exists_stepSystem (S4 : SharpO4ClusterBlockInputs) (G_kp : KoteckyPreissFacts)
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) :
    Nonempty (StepSystem M hM T) := by
  -- the O4 constants, then `d0`, the rate and the two small numbers
  obtain ⟨K, LK, hLK16, hfamK⟩ := exists_o4Consts S4
  have hd0 : 0 < K.c0 / 32 := by linarith [K.c0_pos]
  have hd0_lt : K.c0 / 32 < K.c0 / 16 := by linarith [K.c0_pos]
  obtain ⟨σ, hσ, -, L1, -, hC1⟩ := canonical_orbit_exists S4 M hM T hT K
  obtain ⟨ε₁, hε₁, L2, -, hC7b⟩ := extraction M hM T hT K hd0 hd0_lt hσ
  obtain ⟨ε₂, hε₂, hC6⟩ := raw_step G_kp M T hT hε₁
  -- the tube radius of the observation, before `L`
  obtain ⟨δ, hδ, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ generalTubeMaxRadius M hM / 2 :=
    ⟨generalTubeMaxRadius M hM / 2, by have := generalTubeMaxRadius_pos M hM; linarith, le_rfl⟩
  obtain ⟨L3, -, hC45⟩ := step_gas S4 M hM T hT K hd0 hd0_lt hσ hε₂ δ hδ hδ_le
  obtain ⟨L4, -, hC7a⟩ := vacuum_log G_kp M hM T hT K hd0 hd0_lt hσ
  obtain ⟨L5, -, hrates⟩ := sectionFourRates_of_large_L S4 K.m_op_pos K.C1_nonneg K.C2_nonneg
    K.C_hist_nonneg
  -- the block size
  obtain ⟨q, hq⟩ := exists_ge_natList [LK, L1, L2, L3, L4, L5, 6]
  obtain ⟨L, hLq⟩ : ∃ L : ℕ, L = 2 ^ q := ⟨_, rfl⟩
  have hqL : q ≤ L := by rw [hLq]; exact Nat.lt_two_pow_self.le
  have hLLK : LK ≤ L := (hq LK (by simp)).trans hqL
  have hLL1 : L1 ≤ L := (hq L1 (by simp)).trans hqL
  have hLL2 : L2 ≤ L := (hq L2 (by simp)).trans hqL
  have hLL3 : L3 ≤ L := (hq L3 (by simp)).trans hqL
  have hLL4 : L4 ≤ L := (hq L4 (by simp)).trans hqL
  have hLL5 : L5 ≤ L := (hq L5 (by simp)).trans hqL
  have hq6 : 6 ≤ q := hq 6 (by simp)
  have hL6 : 6 ≤ L := hq6.trans hqL
  have hL2 : 2 ≤ L := by omega
  have hNe : NeZero L := ⟨by omega⟩
  have hdy : ∃ k : ℕ, L = 2 ^ k := ⟨q, hLq⟩
  obtain ⟨fam, hfam⟩ := hfamK L hLLK hdy
  have hrate : SectionFourRates fam :=
    hrates L hLL5 fam hfam.1 hfam.2.2.1 hfam.2.2.2.1 hfam.2.2.2.2.2.1
  have hc0 : fam.c0 = K.c0 := hfam.2.2.2.2.2.2
  -- the orbit
  obtain ⟨orb⟩ := hC1 L hL6 hLL1 hdy fam hfam hrate δ hδ hδ_le
  obtain ⟨αlim, CA, hCA, hα⟩ := sectionFourAlpha_converges M T hL6 fam hrate
  -- the period constant and the exponent
  obtain ⟨Ca1, Pa1, h45⟩ := hC45 L hL6 hLL3 hdy fam hfam hrate orb.B
  obtain ⟨Ca2, Pa2, h7a⟩ := hC7a L hL6 hLL4 hdy fam hfam hrate δ hδ hδ_le orb
  obtain ⟨Ca3, Pa3, h6⟩ := hC6 L hL2
  obtain ⟨Ca4, Pa4, h7b⟩ := hC7b L hLL2 hdy fam hfam hrate orb.B
  obtain ⟨Cadm, hCa⟩ := exists_ge_realList [Ca1, Ca2, Ca3, Ca4, 1]
  obtain ⟨P, hPa⟩ := exists_ge_realList [Pa1, Pa2, Pa3, Pa4, 2]
  have hCadm : 0 < Cadm := lt_of_lt_of_le one_pos (hCa 1 (by simp))
  have hP : 2 ≤ P := hPa 2 (by simp)
  -- the lower threshold
  obtain ⟨Ha1, h45⟩ := h45 Cadm P (hCa Ca1 (by simp)) (hPa Pa1 (by simp))
  obtain ⟨Ha2, h7a⟩ := h7a Cadm P (hCa Ca2 (by simp)) (hPa Pa2 (by simp)) ε₂ hε₂
  obtain ⟨Ha3, h6⟩ := h6 Cadm P (hCa Ca3 (by simp)) (hPa Pa3 (by simp))
  obtain ⟨Ha4, h7b⟩ := h7b Cadm P (hCa Ca4 (by simp)) (hPa Pa4 (by simp))
  have hd0' : K.c0 / 32 < fam.c0 / 16 := by rw [hc0]; exact hd0_lt
  obtain ⟨Ha5, hinit⟩ := initial_state M T hT σ hL6 fam hd0 hd0' Cadm P hCadm hP
  obtain ⟨CR, Ha6, hCR, hreg⟩ := regularPart_bound M T hT hσ orb.B_nonneg L Cadm P hP
  obtain ⟨CE, hCE, hen⟩ := kinEnergy_small_ball (M := M) fam hd0 hd0'
  obtain ⟨A, hAA⟩ := exists_ge_realList [CA, orb.B]
  have hACA : CA ≤ A := hAA CA (by simp)
  have hAB : orb.B ≤ A := hAA orb.B (by simp)
  obtain ⟨H₀, hH₀⟩ := exists_ge_realList [Ha1, Ha2, Ha3, Ha4, Ha5, Ha6, 8, 8 * blockGamma M L, 8 * A,
    Real.exp (2 * P) + 1]
  have hγ := blockGamma_nonneg M L
  have hH8 : 8 ≤ H₀ := hH₀ 8 (by simp)
  have hHγ : 8 * blockGamma M L ≤ H₀ := hH₀ _ (by simp)
  have hHA : 8 * A ≤ H₀ := hH₀ _ (by simp)
  have hHe : Real.exp (2 * P) + 1 ≤ H₀ := hH₀ _ (by simp)
  have hHa1 : Ha1 ≤ H₀ := hH₀ _ (by simp)
  have hHa2 : Ha2 ≤ H₀ := hH₀ _ (by simp)
  have hHa3 : Ha3 ≤ H₀ := hH₀ _ (by simp)
  have hHa4 : Ha4 ≤ H₀ := hH₀ _ (by simp)
  have hHa5 : Ha5 ≤ H₀ := hH₀ _ (by simp)
  have hHa6 : Ha6 ≤ H₀ := hH₀ _ (by simp)
  refine ⟨{
    L := L, hL := hL6, dyadic := ⟨q, by omega, hLq⟩, neZero := hNe, fam := fam, rates := hrate
    d0 := K.c0 / 32, hd0 := hd0, hd0_lt := hd0', δ := δ, hδ := hδ, hδ_le := hδ_le, σ := σ, hσ := hσ
    orb := orb, Cadm := Cadm, hCadm := hCadm, P := P, hP := hP, H₀ := H₀, eight_le := hH8
    gamma_le := by linarith, exp_lt := by linarith
    step := ?_
    init := fun H hH b h1 h2 => by
      rw [orb.lists_zero]
      exact hinit H (hHa5.trans hH) b h1 h2
    CR := CR, hCR := hCR
    reg_bound := fun H hH b h1 h2 h S hS n _ hn V =>
      hreg H (hHa6.trans hH) b h1 h2 (orb.lists h) (orb.lists_cap h) S hS n hn V
    CE := CE, hCE := hCE, energy_small := fun h n _ P H V hP hH hV => hen h n P H V hP hH hV
    CA := CA, alpha_lim := αlim, hCA := hCA, alpha_bound := fun h => (hα h).1
    alpha_conv := fun h => (hα h).2 }⟩
  -- the step
  intro H' hH' h b hb1 hb2 S hS
  obtain ⟨Fr, Gs, hFr, hGs, hpush⟩ := h45 H' (hHa1.trans hH') h (orb.lists h) (orb.lists_cap h)
    (orb.lists_inv h) b hb1 hb2 S hS
  obtain ⟨Kv, F, C, hKv, hF, hC, hvac⟩ := h7a H' (hHa2.trans hH') h b hb1 hb2
  obtain ⟨F₂, G₂, hF₂, hF₂s, hG₂, hraw⟩ := h6 H' (hHa3.trans hH') Kv Fr F C Gs hKv hFr hF hC hGs
  have hband := nextB_band (α := sectionFourAlpha M T hL6 fam h) (κ := orb.kappa h) hγ
    ((hα h).1.trans hACA) ((orb.kappa_bound h).trans hAB)
    (hH8.trans hH') (hHA.trans hH') hb1 hb2 (hHγ.trans hH')
  obtain ⟨Δ, hΔ, hη⟩ := h7b H' (hHa4.trans hH') (h + 1) (orb.lists (h + 1)) (orb.lists_cap (h + 1))
    (orb.lists_inv (h + 1)) (orb.nextB h b) hband.1 hband.2 F₂ G₂ hF₂ hF₂s hG₂
  refine ⟨Δ, hΔ, fun η hηle => ?_⟩
  obtain ⟨S', hS', hout⟩ := hη η hηle
  refine ⟨S', hS', fun m _ hm => ?_⟩
  obtain ⟨c1, hc1, h1⟩ := hpush m hm
  obtain ⟨hKeq, c0, hlog⟩ := hvac m hm
  obtain ⟨c2, hc2, h2⟩ := hraw m hm (fun V =>
    (sectionFourAlpha M T hL6 fam h + orb.kappa h / b) *
      kinEnergy fam (K.c0 / 32) (h + 1) m (terminalCutoff P H') V +
      listsSum T (orb.lists (h + 1)) P H' (orb.nextB h b) m V) c0 hlog
  obtain ⟨c3, hc3, h3⟩ := hout m hm
  refine ⟨c1 * c2 * c3, by positivity, fun V => ?_⟩
  have hmask : (maskedReg M m (terminalCutoff P H') V fun X =>
      (shortModel T fam (groupSpec M hM L hL6 δ hδ hδ_le) h (orb.lists h)
        (levelRad (H' + blockGamma M L))).vacActivity m (levelRad (H' + blockGamma M L)) (levelRad H')
          (terminalCutoff P (H' + blockGamma M L)) b V X + Fr.setWeight (levelRad H') m V X) =
      maskedReg M m (terminalCutoff P H') V fun X =>
        Kv.setWeight (levelRad H') m V X + Fr.setWeight (levelRad H') m V X := by
    funext X
    unfold maskedReg
    split_ifs with hX
    · beta_reduce
      rw [hKeq V X hX]
    · rfl
  rw [h1 V, hmask, h2 V, mul_assoc c1, mul_assoc (c1 * c2) c3, ← h3 V]
  have hexp : Real.exp (-b * kinEnergy fam (K.c0 / 32) (h + 1) m (terminalCutoff P H') V) *
      Real.exp (-((sectionFourAlpha M T hL6 fam h + orb.kappa h / b) *
        kinEnergy fam (K.c0 / 32) (h + 1) m (terminalCutoff P H') V +
        listsSum T (orb.lists (h + 1)) P H' (orb.nextB h b) m V) -
        F₂.torusSum (levelRad H') m (terminalCutoff P H') V) =
      Real.exp (-orb.nextB h b * kinEnergy fam (K.c0 / 32) (h + 1) m (terminalCutoff P H') V -
        listsSum T (orb.lists (h + 1)) P H' (orb.nextB h b) m V -
        F₂.torusSum (levelRad H') m (terminalCutoff P H') V) := by
    rw [← Real.exp_add]
    congr 1
    unfold CanonOrbit.nextB
    ring
  rw [← hexp]
  ring

/-! ### 3. The layers as functions of depth, level and coupling -/

section Layers

variable {M : PCMGroupRep} {hM : IsSimpleNonAbelianModel M}
  {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

instance : Nonempty (ClassState M) := ⟨ClassState.zero M⟩

/-- A layer: a state for each level and each coupling, in the class and with nonnegative cover. -/
def StepSystem.LayerOK (D : StepSystem M hM T) (St : ℝ → ℝ → ClassState M) : Prop :=
  ∀ H : ℝ, D.H₀ ≤ H → ∀ b : ℝ, InClass T D.L D.Cadm D.P H (St H b) ∧
    ∀ (n : ℕ) [NeZero n], LevelPeriod M D.L D.Cadm H n → ∀ V : TorusConfig M n,
      0 ≤ (St H b).coverPart D.P H n V

/-- The class weight of depth `h` for a given state. -/
noncomputable def StepSystem.weight (D : StepSystem M hM T) (h : ℕ) (H b : ℝ) (S : ClassState M)
    (n : ℕ) [NeZero n] : TorusConfig M n → ℝ :=
  classWeight T D.fam D.d0 (D.orb.lists h) D.P h H b S n

/-- The one-step relation between two layers, with the shift `dl` of the coupling. -/
def StepSystem.StepRel (D : StepSystem M hM T) (h : ℕ) (St St' : ℝ → ℝ → ClassState M)
    (dl : ℝ → ℝ → ℝ) : Prop :=
  ∀ H' : ℝ, D.H₀ ≤ H' → ∀ b : ℝ, (H' + blockGamma M D.L) / 2 ≤ b → b ≤ 2 * (H' + blockGamma M D.L) →
    |dl H' b| ≤ 2 * H' ^ (-(1.05 : ℝ)) ∧
    ∀ (m : ℕ) [NeZero m], LevelPeriod M D.L D.Cadm H' m → ∃ c : ℝ, 0 < c ∧ ∀ V : TorusConfig M m,
      oneStepPushforwardWeight M (groupSpec M hM D.L D.hL D.δ D.hδ D.hδ_le) m b
          (D.weight h (H' + blockGamma M D.L) b (St (H' + blockGamma M D.L) b) (m * D.L)) V =
        c * D.weight (h + 1) H' (D.orb.nextB h b + dl H' b) (St' H' (D.orb.nextB h b + dl H' b)) m V

/-- The number of sites of an admitted output torus times `L` is admitted one level higher. -/
lemma StepSystem.levelPeriod_mul (D : StepSystem M hM T) {H' : ℝ} (hH : D.H₀ ≤ H') {m : ℕ}
    (hm : LevelPeriod M D.L D.Cadm H' m) :
    LevelPeriod M D.L D.Cadm (H' + blockGamma M D.L) (m * D.L) := by
  have hγ : 0 < blockGamma M D.L := blockGamma_pos M (by have := D.hL; omega)
  exact isAdmittedPeriodAt_step_transfer D.hCadm hγ
    (by linarith [D.eight_le]) (by linarith [D.gamma_le]) D.hL D.dyadic hm

lemma oneStepPushforwardWeight_nonneg (M : PCMGroupRep) {L : ℕ} [NeZero L] (spec : GroupObsSpec M L)
    (m : ℕ) [NeZero m] (b : ℝ) {W : TorusConfig M (m * L) → ℝ} (hW : ∀ U, 0 ≤ W U)
    (V : TorusConfig M m) : 0 ≤ oneStepPushforwardWeight M spec m b W V :=
  integral_nonneg fun U => mul_nonneg (hW U) (torusOneStepObsDensity_pos M spec m b U V).le

lemma StepSystem.weight_nonneg (D : StepSystem M hM T) (h : ℕ) {H b : ℝ} {S : ClassState M} {n : ℕ}
    [NeZero n] (hS : ∀ V, 0 ≤ S.coverPart D.P H n V) (V : TorusConfig M n) :
    0 ≤ D.weight h H b S n V :=
  mul_nonneg (Real.exp_pos _).le (hS V)

lemma ClassState.zero_coverPart_nonneg (P H : ℝ) (n : ℕ) [NeZero n] (V : TorusConfig M n) :
    0 ≤ (ClassState.zero M).coverPart P H n V := by
  rw [ClassState.zero_coverPart]
  split_ifs <;> norm_num

open Classical in
/-- The next layer. The shift of the coupling is chosen such that, at each level, `b` is a
function of the next coupling. The state at the next coupling is the one that comes from this `b`. At
couplings that are not reached the state is the zero state. -/
theorem StepSystem.next_layer (D : StepSystem M hM T) (h : ℕ) (St : ℝ → ℝ → ClassState M)
    (hSt : D.LayerOK St) :
    ∃ (St' : ℝ → ℝ → ClassState M) (dl : ℝ → ℝ → ℝ), D.LayerOK St' ∧ D.StepRel h St St' dl := by
  let γ := blockGamma M D.L
  have hγ : 0 ≤ γ := blockGamma_nonneg M D.L
  let band : ℝ → ℝ → Prop := fun H' b => D.H₀ ≤ H' ∧ (H' + γ) / 2 ≤ b ∧ b ≤ 2 * (H' + γ)
  have hstep : ∀ H' b, band H' b → _ := fun H' b hb =>
    D.step H' hb.1 h b hb.2.1 hb.2.2 (St (H' + γ) b)
      (hSt (H' + γ) (by linarith [hb.1]) b).1
  choose! Δ hΔ hnext using hstep
  -- the injective map
  have hinj : ∀ H' : ℝ, D.H₀ ≤ H' → ∃ y : ℝ → ℝ, Function.Injective y ∧
      ∀ b, |y b - (D.orb.nextB h b + Δ H' b)| ≤ H' ^ (-(2 : ℝ)) := fun H' hH =>
    exists_injective_near _ (Real.rpow_pos_of_pos (by linarith [D.eight_le]) _)
  choose! y hyinj hy using hinj
  choose! S' hS' hrel using hnext
  let St' : ℝ → ℝ → ClassState M := fun H' b' =>
    if hb : ∃ b, band H' b ∧ y H' b = b' then
      S' H' hb.choose (y H' hb.choose - (D.orb.nextB h hb.choose + Δ H' hb.choose))
    else ClassState.zero M
  have hSt'_eq : ∀ H' b, band H' b →
      St' H' (y H' b) = S' H' b (y H' b - (D.orb.nextB h b + Δ H' b)) := by
    intro H' b hb
    have hex : ∃ b₀, band H' b₀ ∧ y H' b₀ = y H' b := ⟨b, hb, rfl⟩
    have heq : hex.choose = b := hyinj H' hb.1 hex.choose_spec.2
    simp only [St']
    rw [dite_eq_left hex, heq]
  have hpush : ∀ H' b, band H' b → ∀ (m : ℕ) [NeZero m], LevelPeriod M D.L D.Cadm H' m →
      ∃ c : ℝ, 0 < c ∧ ∀ V : TorusConfig M m,
        oneStepPushforwardWeight M (groupSpec M hM D.L D.hL D.δ D.hδ D.hδ_le) m b
          (D.weight h (H' + γ) b (St (H' + γ) b) (m * D.L)) V =
        c * D.weight (h + 1) H' (y H' b) (St' H' (y H' b)) m V := by
    intro H' b hb m _ hm
    obtain ⟨c, hc, hV⟩ := hrel H' b hb _ (hy H' hb.1 b) m hm
    refine ⟨c, hc, fun V => ?_⟩
    rw [hSt'_eq H' b hb]
    have harg : D.orb.nextB h b + Δ H' b + (y H' b - (D.orb.nextB h b + Δ H' b)) = y H' b := by ring
    have h1 := hV V
    rw [harg] at h1
    exact h1
  refine ⟨St', fun H' b => y H' b - D.orb.nextB h b, ?_, ?_⟩
  · intro H' hH b'
    by_cases hb : ∃ b, band H' b ∧ y H' b = b'
    · obtain ⟨b, hb, rfl⟩ := hb
      refine ⟨by rw [hSt'_eq H' b hb]; exact hS' H' b hb _ (hy H' hH b), fun n _ hn V => ?_⟩
      obtain ⟨c, hc, hV⟩ := hpush H' b hb n hn
      have h1 : 0 ≤ c * D.weight (h + 1) H' (y H' b) (St' H' (y H' b)) n V := by
        rw [← hV V]
        exact oneStepPushforwardWeight_nonneg M _ n b (fun U => D.weight_nonneg h
          ((hSt (H' + γ) (by linarith) b).2 (n * D.L) (D.levelPeriod_mul hH hn)) U) V
      have h2 : 0 ≤ D.weight (h + 1) H' (y H' b) (St' H' (y H' b)) n V :=
        nonneg_of_mul_nonneg_right h1 hc
      exact nonneg_of_mul_nonneg_right h2 (Real.exp_pos _)
    · have hz : St' H' b' = ClassState.zero M := by simp only [St']; rw [dite_eq_right hb]
      rw [hz]
      exact ⟨ClassState.zero_inClass T D.L D.Cadm D.P (by linarith [D.eight_le]),
        fun n _ _ V => ClassState.zero_coverPart_nonneg D.P H' n V⟩
  · intro H' hH b hb1 hb2
    have hb : band H' b := ⟨hH, hb1, hb2⟩
    constructor
    · have h1 := hy H' hH b
      have h2 := hΔ H' b hb
      have h3 : H' ^ (-(2 : ℝ)) ≤ H' ^ (-(1.05 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [D.eight_le]) (by norm_num)
      calc |y H' b - D.orb.nextB h b|
          = |(y H' b - (D.orb.nextB h b + Δ H' b)) + Δ H' b| := by congr 1; ring
        _ ≤ |y H' b - (D.orb.nextB h b + Δ H' b)| + |Δ H' b| := abs_add_le _ _
        _ ≤ 2 * H' ^ (-(1.05 : ℝ)) := by linarith
    · intro m _ hm
      have harg : D.orb.nextB h b + (y H' b - D.orb.nextB h b) = y H' b := by ring
      rw [harg]
      exact hpush H' b hb m hm

open Classical in
/-- The first layer. -/
theorem StepSystem.first_layer (D : StepSystem M hM T) :
    ∃ St : ℝ → ℝ → ClassState M, D.LayerOK St ∧
      ∀ H : ℝ, D.H₀ ≤ H → ∀ b : ℝ, H / 2 ≤ b → b ≤ 2 * H →
      ∀ (n : ℕ) [NeZero n], LevelPeriod M D.L D.Cadm H n → ∀ V : TorusConfig M n,
        D.weight 0 H b (St H b) n V = torusBoltzmannWeight M n b V := by
  let band : ℝ → ℝ → Prop := fun H b => D.H₀ ≤ H ∧ H / 2 ≤ b ∧ b ≤ 2 * H
  have hinit : ∀ H b, band H b → _ := fun H b hb => D.init H hb.1 b hb.2.1 hb.2.2
  choose! S hS hW using hinit
  let St : ℝ → ℝ → ClassState M := fun H b => if band H b then S H b else ClassState.zero M
  have hSt : ∀ H b, band H b → St H b = S H b := fun H b hb => by simp only [St]; rw [ite_eq_left hb]
  have hweight : ∀ H b, band H b → ∀ (n : ℕ) [NeZero n], LevelPeriod M D.L D.Cadm H n →
      ∀ V : TorusConfig M n, D.weight 0 H b (St H b) n V = torusBoltzmannWeight M n b V := by
    intro H b hb n _ hn V
    rw [hSt H b hb]
    exact hW H b hb n hn V
  refine ⟨St, fun H hH b => ?_, fun H hH b h1 h2 n _ hn V => hweight H b ⟨hH, h1, h2⟩ n hn V⟩
  by_cases hb : band H b
  · refine ⟨by rw [hSt H b hb]; exact hS H b hb, fun n _ hn V => ?_⟩
    have h1 : 0 ≤ D.weight 0 H b (St H b) n V := by
      rw [hweight H b hb n hn V]
      exact (Real.exp_pos _).le
    exact nonneg_of_mul_nonneg_right h1 (Real.exp_pos _)
  · have hz : St H b = ClassState.zero M := by simp only [St]; rw [ite_eq_right hb]
    rw [hz]
    exact ⟨ClassState.zero_inClass T D.L D.Cadm D.P (by linarith [D.eight_le]),
      fun n _ _ V => ClassState.zero_coverPart_nonneg D.P H n V⟩

/-- All layers at once. -/
theorem StepSystem.exists_layers (D : StepSystem M hM T) :
    ∃ (St : ℕ → ℝ → ℝ → ClassState M) (dl : ℕ → ℝ → ℝ → ℝ), (∀ h, D.LayerOK (St h)) ∧
      (∀ h, D.StepRel h (St h) (St (h + 1)) (dl h)) ∧
      ∀ H : ℝ, D.H₀ ≤ H → ∀ b : ℝ, H / 2 ≤ b → b ≤ 2 * H →
      ∀ (n : ℕ) [NeZero n], LevelPeriod M D.L D.Cadm H n → ∀ V : TorusConfig M n,
        D.weight 0 H b (St 0 H b) n V = torusBoltzmannWeight M n b V := by
  obtain ⟨St₀, hSt₀, hW⟩ := D.first_layer
  choose nx dlx hnx hrel using fun (h : ℕ) (St : ℝ → ℝ → ClassState M) (hSt : D.LayerOK St) =>
    D.next_layer h St hSt
  let seq : ℕ → {St : ℝ → ℝ → ClassState M // D.LayerOK St} := fun h =>
    Nat.rec ⟨St₀, hSt₀⟩ (fun k prev => ⟨nx k prev.1 prev.2, hnx k prev.1 prev.2⟩) h
  exact ⟨fun h => (seq h).1, fun h => dlx h (seq h).1 (seq h).2, fun h => (seq h).2,
    fun h => hrel h (seq h).1 (seq h).2, hW⟩

end Layers

/-! ### 4. The record -/

lemma two_le_log_rpow {H P : ℝ} (hH : 8 ≤ H) (hP : 2 ≤ P) : 2 ≤ (Real.log H) ^ P := by
  have hlog : 2 ≤ Real.log H := by
    have h1 : Real.exp 2 ≤ 8 := by
      have he : Real.exp 1 ≤ 2.72 := by have := Real.exp_one_lt_d9; linarith
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ ≤ 2.72 * 2.72 := mul_le_mul he he (Real.exp_pos 1).le (by norm_num)
        _ ≤ 8 := by norm_num
    have h2 := Real.log_le_log (Real.exp_pos 2) (h1.trans hH)
    rwa [Real.log_exp] at h2
  calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
    _ ≤ 2 ^ P := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ (Real.log H) ^ P := Real.rpow_le_rpow (by norm_num) hlog (by linarith)

lemma terminalCutoff_pos' {H P : ℝ} (hH : 8 ≤ H) (hP : 2 ≤ P) : 0 < terminalCutoff P H :=
  mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith [two_le_log_rpow hH hP])

/-- On the small ball no bond is bad (`v1.tex:1336`). -/
lemma badBonds_small_ball (M : PCMGroupRep) (n : ℕ) [NeZero n] {H P : ℝ} (hH : 8 ≤ H) (hP : 2 ≤ P)
    (V : TorusConfig M n) (hV : torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ))) :
    badBonds M n (terminalCutoff P H) V = ∅ := by
  have hpos : 0 < H ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have ht : 2 * H ^ (-(1 / 2 : ℝ)) ≤ terminalCutoff P H := by
    unfold terminalCutoff
    nlinarith [two_le_log_rpow hH hP]
  have hsite : ∀ x, M.chordDist (V x) 1 ≤ H ^ (-(1 / 2 : ℝ)) := fun x =>
    (Finset.le_sup' (fun x : TorusSite n => M.chordDist (V x) 1) (Finset.mem_univ x)).trans hV
  ext e
  simp only [badBonds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_lt]
  have htri : M.chordDist (V (bondEnd1 e)) (V (bondEnd2 e)) ≤
      M.chordDist (V (bondEnd1 e)) 1 + M.chordDist 1 (V (bondEnd2 e)) :=
    chordDist_triangle M _ _ _
  have hsymm := chordDist_symm_def M 1 (V (bondEnd2 e))
  have h1 := hsite (bondEnd1 e)
  have h2 := hsite (bondEnd2 e)
  change M.chordDist (V (bondEnd1 e)) (V (bondEnd2 e)) ≤ _
  linarith

section Record

variable {M : PCMGroupRep} {hM : IsSimpleNonAbelianModel M}
  {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

open Classical in
/-- A step system gives the record `RenewedStepCoreData`, with `α_h = sectionFourAlpha`. -/
theorem StepSystem.exists_core (D : StepSystem M hM T) :
    ∃ (C : RenewedStepCoreData M hM) (fam : ScalarBlockOperatorFamily smoothL5Profile1D C.L),
      SectionFourRates fam ∧ ∀ h : ℕ, C.alpha h = sectionFourAlpha M T C.hL6 fam h := by
  obtain ⟨St, dl, hSt, hrel, hinit⟩ := D.exists_layers
  have h8 := D.eight_le
  have hγ0 : 0 ≤ blockGamma M D.L := blockGamma_nonneg M D.L
  have hc0 := D.fam.hc0
  have hR : 0 < maskLen D.fam := div_pos (by norm_num) D.fam.hm_op
  have hd0c : D.d0 ≤ D.fam.c0 / 2 := by linarith [D.hd0_lt]
  -- the level is a function of the cutoff
  let valid : ℝ → Prop := fun t => ∃ H, D.H₀ ≤ H ∧ terminalCutoff D.P H = t
  let lev : ℝ → ℝ := fun t => if ht : valid t then ht.choose else 0
  have hinjt := (terminalCutoff_strictAntiOn D.hP).injOn
  have hlev : ∀ H, D.H₀ ≤ H → valid (terminalCutoff D.P H) ∧ lev (terminalCutoff D.P H) = H := by
    intro H hH
    have hv : valid (terminalCutoff D.P H) := ⟨H, hH, rfl⟩
    refine ⟨hv, ?_⟩
    simp only [lev]
    rw [dite_eq_left hv]
    exact hinjt (lt_of_lt_of_le D.exp_lt hv.choose_spec.1) (lt_of_lt_of_le D.exp_lt hH)
      hv.choose_spec.2
  let errorPos : ∀ (m : ℕ) [NeZero m], ℕ → ℝ → ℝ → TorusConfig M m → ℝ := fun m _ h' t b =>
    if valid t ∧ LevelPeriod M D.L D.Cadm (lev t) m then
      (St (h' + 1) (lev t) b).regularPart T (D.orb.lists (h' + 1)) D.P (lev t) b m
    else fun _ => 0
  let coverPos : ∀ (m : ℕ) [NeZero m], ℕ → ℝ → ℝ → TorusConfig M m → ℝ := fun m _ h' t b =>
    if valid t ∧ LevelPeriod M D.L D.Cadm (lev t) m then
      (St (h' + 1) (lev t) b).coverPart D.P (lev t) m
    else fun _ => 1
  have herr : ∀ (m : ℕ) [NeZero m] (h' : ℕ) (H b : ℝ), D.H₀ ≤ H → LevelPeriod M D.L D.Cadm H m →
      errorPos m h' (terminalCutoff D.P H) b =
        (St (h' + 1) H b).regularPart T (D.orb.lists (h' + 1)) D.P H b m := by
    intro m _ h' H b hH hm
    simp only [errorPos]
    rw [(hlev H hH).2, ite_eq_left ⟨(hlev H hH).1, hm⟩]
  have hcov : ∀ (m : ℕ) [NeZero m] (h' : ℕ) (H b : ℝ), D.H₀ ≤ H → LevelPeriod M D.L D.Cadm H m →
      coverPos m h' (terminalCutoff D.P H) b = (St (h' + 1) H b).coverPart D.P H m := by
    intro m _ h' H b hH hm
    simp only [coverPos]
    rw [(hlev H hH).2, ite_eq_left ⟨(hlev H hH).1, hm⟩]
  have hvalid_ge : ∀ t, valid t → D.H₀ ≤ lev t := by
    rintro t ⟨H, hH, rfl⟩
    rw [(hlev H hH).2]; exact hH
  -- bounds of the coefficients
  let ρ : ℝ := max (1 / 2) D.orb.rho
  have hρ0 : 0 ≤ ρ := le_trans (by norm_num) (le_max_left _ _)
  let Cc : ℝ := max D.CA D.orb.B
  have hCc : 0 ≤ Cc := D.hCA.trans (le_max_left _ _)
  let CL : ℝ := max 5 (D.CA + D.orb.B)
  have hCL5 : 5 ≤ CL := le_max_left _ _
  -- the shift, as a function of the input level
  let dr : ℕ → ℝ → ℝ → ℝ := fun h Hj b =>
    if D.H₀ + blockGamma M D.L ≤ Hj ∧ Hj / 2 ≤ b ∧ b ≤ 2 * Hj then dl h (Hj - blockGamma M D.L) b else 0
  have hdr : ∀ h Hj b, D.H₀ ≤ Hj → Hj / 2 ≤ b → b ≤ 2 * Hj →
      |dr h Hj b| ≤ CL * Hj ^ (-(1.05 : ℝ)) := by
    intro h Hj b hHj h1 h2
    have hHjpos : 0 < Hj := by linarith
    simp only [dr]
    split_ifs with hc
    · set H' := Hj - blockGamma M D.L with hH'
      have hH'0 : D.H₀ ≤ H' := by linarith [hc.1]
      have hsum : H' + blockGamma M D.L = Hj := by rw [hH']; ring
      have hb := (hrel h H' hH'0 b (by rw [hsum]; exact h1) (by rw [hsum]; exact h2)).1
      have hhalf : Hj / 2 ≤ H' := by linarith [D.gamma_le]
      have h3 : H' ^ (-(1.05 : ℝ)) ≤ (Hj / 2) ^ (-(1.05 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hhalf (by norm_num)
      have h4 : (Hj / 2) ^ (-(1.05 : ℝ)) = 2 ^ (1.05 : ℝ) * Hj ^ (-(1.05 : ℝ)) := by
        rw [Real.div_rpow hHjpos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        rw [div_inv_eq_mul, mul_comm]
      have h5 : (2 : ℝ) ^ (1.05 : ℝ) ≤ 5 / 2 := by
        have h6 : (2 : ℝ) ^ (1.05 : ℝ) ≤ 2 ^ (1.25 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have h7 : (2 : ℝ) ^ (1.25 : ℝ) ≤ 5 / 2 := by
          have h8 : ((2 : ℝ) ^ (1.25 : ℝ)) ^ (4 : ℕ) = 32 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          by_contra hcon
          push Not at hcon
          have h9 : (5 / 2 : ℝ) ^ (4 : ℕ) < ((2 : ℝ) ^ (1.25 : ℝ)) ^ (4 : ℕ) :=
            pow_lt_pow_left₀ hcon (by norm_num) (by norm_num)
          rw [h8] at h9
          norm_num at h9
        exact h6.trans h7
      have h10 : 0 < Hj ^ (-(1.05 : ℝ)) := Real.rpow_pos_of_pos hHjpos _
      calc |dl h H' b| ≤ 2 * H' ^ (-(1.05 : ℝ)) := hb
        _ ≤ 2 * (2 ^ (1.05 : ℝ) * Hj ^ (-(1.05 : ℝ))) := by rw [← h4]; linarith
        _ ≤ 5 * Hj ^ (-(1.05 : ℝ)) := by nlinarith
        _ ≤ CL * Hj ^ (-(1.05 : ℝ)) := mul_le_mul_of_nonneg_right hCL5 h10.le
    · rw [abs_zero]
      exact mul_nonneg (by linarith) (Real.rpow_nonneg hHjpos.le _)
  refine ⟨{
    L := D.L, hL6 := D.hL, hL_dyadic := D.dyadic, L_neZero := D.neZero
    δ_obs := D.δ, hδ_pos := D.hδ
    hδ_le := D.hδ_le.trans (by linarith [generalTubeMaxRadius_pos M hM])
    c0 := D.fam.c0, hc0 := hc0, hc0_le := D.fam.hc0_le_one
    d0 := D.d0, hd0 := D.hd0, hd0_half := hd0c
    R_star := maskLen D.fam, hR_star := hR
    R_pad_of_t := fun t => maskReadingRadius M t (maskLen D.fam), hRpad := fun _ _ => le_rfl
    C_adm := D.Cadm, hC_adm := D.hCadm, P := D.P, hP := D.hP, H0 := D.H₀, hH0 := h8
    CL := CL, hCL := by linarith
    CR := D.CR, hCR := D.hCR, CXi := 1, hCXi := by norm_num, CE := D.CE, hCE := D.hCE
    alpha := sectionFourAlpha M T D.hL D.fam, kappa_seq := D.orb.kappa
    alpha_kappa_bound := fun h =>
      (add_le_add (D.alpha_bound h) (D.orb.kappa_bound h)).trans (le_max_right _ _)
    alpha_lim := D.alpha_lim, kappa_lim := D.orb.kappa_lim
    Cconv := Cc, hCconv := hCc, rho_conv := ρ, hrho_nonneg := hρ0
    hrho_lt_one := max_lt (by norm_num) D.orb.rho_lt_one
    alpha_exp_conv := fun h => (D.alpha_conv h).trans
      (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) h)
        (by positivity) hCc)
    kappa_exp_conv := fun h => (D.orb.kappa_conv h).trans
      (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ D.orb.rho_nonneg (le_max_right _ _) h)
        (pow_nonneg D.orb.rho_nonneg h) hCc)
    delta_rem := dr, delta_bound := hdr
    energyPos := fun m _ h' t => kinEnergy D.fam D.d0 (h' + 1) m t
    errorPos := fun m _ => errorPos m
    coverPos := fun m _ => coverPos m
    energyPos_meas := fun m _ h' t => kinEnergy_measurable D.fam D.d0 (h' + 1) m t
    errorPos_meas := ?_
    coverPos_meas := ?_
    energyPos_lower := fun m _ h' t V ht => kinEnergy_lower D.fam D.hd0 D.hd0_lt (h' + 1) m ht V
    errorPos_bound := ?_
    coverPos_nonneg := ?_
    coverPos_upper := ?_
    small_ball_pos := ?_
    one_step_pointwise_factorization := ?_ }, D.fam, D.rates, fun h => rfl⟩
  · intro m _ h' t b
    simp only [errorPos]
    split_ifs with hc
    · exact regularPart_measurable M T D.hσ D.L D.Cadm D.P (lev t) b D.hP
        (h8.trans (hvalid_ge t hc.1)) _ _ (hSt (h' + 1) (lev t) (hvalid_ge t hc.1) b).1 m hc.2
    · exact measurable_const
  · intro m _ h' t b
    simp only [coverPos]
    split_ifs with hc
    · exact coverPart_measurable M T D.L D.Cadm D.P (lev t)
        (by linarith [hvalid_ge t hc.1]) _ (hSt (h' + 1) (lev t) (hvalid_ge t hc.1) b).1 m hc.2
    · exact measurable_const
  · intro m _ h' H b V hH h1 h2
    by_cases hm : LevelPeriod M D.L D.Cadm H m
    · rw [herr m h' H b hH hm]
      exact D.reg_bound H hH b h1 h2 (h' + 1) _ (hSt (h' + 1) H hH b).1 m hm V
    · simp only [errorPos]
      rw [(hlev H hH).2, ite_eq_right (fun hc => hm hc.2), abs_zero]
      exact mul_nonneg D.hCR (sq_nonneg _)
  · intro m _ h' t b V
    simp only [coverPos]
    split_ifs with hc
    · exact (hSt (h' + 1) (lev t) (hvalid_ge t hc.1) b).2 m hc.2 V
    · exact zero_le_one
  · intro m _ h' H b V hH h1 h2
    by_cases hm : LevelPeriod M D.L D.Cadm H m
    · rw [hcov m h' H b hH hm, one_mul]
      exact (le_abs_self _).trans (coverPart_bound M T D.L D.Cadm D.P (by linarith) _
        (hSt (h' + 1) H hH b).1 m hm V)
    · simp only [coverPos]
      rw [(hlev H hH).2, ite_eq_right (fun hc => hm hc.2)]
      exact Real.one_le_exp (by positivity)
  · intro m _ h' H b V hH h1 h2 hV
    refine ⟨?_, D.energy_small (h' + 1) m D.P H V D.hP (h8.trans hH) hV⟩
    by_cases hm : LevelPeriod M D.L D.Cadm H m
    · rw [hcov m h' H b hH hm]
      unfold ClassState.coverPart
      rw [badBonds_small_ball M m (h8.trans hH) D.hP V hV, mandatorySum_empty]
    · simp only [coverPos]
      rw [(hlev H hH).2, ite_eq_right (fun hc => hm hc.2)]
  · intro spec m _ h j H b hm hj hH hb1 hb2 Hj Hprev t_in t_out b' E_in R_in Xi_in W_in W_out
    have hsum : Hprev + blockGamma M D.L = Hj := by
      simp only [Hj, Hprev, blockHj]
      rw [Nat.cast_sub hj]
      push_cast; ring
    have hHprev : D.H₀ ≤ Hprev := by
      have h1 : 0 ≤ blockGamma M D.L * ((j - 1 : ℕ) : ℝ) := by positivity
      simp only [Hprev, blockHj]
      linarith
    have hHj : D.H₀ ≤ Hj := by linarith
    have hmL : LevelPeriod M D.L D.Cadm Hprev m := by
      unfold LevelPeriod
      rw [hsum]
      exact hm
    have hmL' : LevelPeriod M D.L D.Cadm Hj (m * D.L) := by
      rw [← hsum]
      exact D.levelPeriod_mul hHprev hmL
    obtain ⟨-, hpush⟩ := hrel h Hprev hHprev b (by rw [hsum]; exact hb1) (by rw [hsum]; exact hb2)
    obtain ⟨c, hc, hV⟩ := hpush m hmL
    have hdrval : dr h Hj b = dl h Hprev b := by
      have h1 : D.H₀ + blockGamma M D.L ≤ Hj ∧ Hj / 2 ≤ b ∧ b ≤ 2 * Hj :=
        ⟨by linarith, hb1, hb2⟩
      simp only [dr]
      rw [ite_eq_left h1]
      congr 1
      linarith
    have hb' : b' = D.orb.nextB h b + dl h Hprev b := by
      simp only [b', CanonOrbit.nextB]
      rw [hdrval]
    have hWout : W_out = D.weight (h + 1) Hprev (D.orb.nextB h b + dl h Hprev b)
        (St (h + 1) Hprev (D.orb.nextB h b + dl h Hprev b)) m := by
      simp only [W_out, t_out]
      rw [herr m h Hprev b' hHprev hmL, hcov m h Hprev b' hHprev hmL, hb']
      rfl
    have hWin : W_in = D.weight h (Hprev + blockGamma M D.L) b (St h (Hprev + blockGamma M D.L) b)
        (m * D.L) := by
      rw [hsum]
      cases h with
      | zero =>
        funext U
        rw [hinit Hj hHj b hb1 hb2 (m * D.L) hmL' U]
        exact (printedH0Ext_all_initial_fields M (m * D.L) hc0 D.fam.hc0_le_one D.hd0 hd0c hR
          (fun t => maskReadingRadius M t (maskLen D.fam)) (fun _ _ => le_rfl)).1 t_in b U
      | succ h' =>
        simp only [W_in, E_in, R_in, Xi_in, t_in]
        rw [herr (m * D.L) h' Hj b hHj hmL', hcov (m * D.L) h' Hj b hHj hmL']
        rfl
    refine ⟨c, hc, fun V => ?_⟩
    rw [hWin, hWout]
    exact hV V

end Record

/-! ### 5. The results -/

/-- **Proposition 3.1, in the form used by Section 4.** For the frame `T` there is a record
`RenewedStepCoreData` together with one operator family at the same `L` that satisfies the rates of
Section 4, and its coefficients are `sectionFourAlpha` for this family. -/
theorem exists_renewed_core (S4 : SharpO4ClusterBlockInputs) (G_kp : KoteckyPreissFacts)
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) :
    ∃ (C : RenewedStepCoreData M hM) (fam : ScalarBlockOperatorFamily smoothL5Profile1D C.L),
      SectionFourRates fam ∧ ∀ h : ℕ, C.alpha h = sectionFourAlpha M T C.hL6 fam h := by
  obtain ⟨D⟩ := exists_stepSystem S4 G_kp M hM T hT
  exact D.exists_core

/-- The joint block record, pinned torus system and drift inputs of Sections 3 and 4, from the outside
inputs alone and the statements proved in the files of Sections 3 and 4. -/
theorem exists_block_and_drift_inputs (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (G_blk : GeneralClusterBlockFacts) (S4 : SharpO4ClusterBlockInputs) (G_kp : KoteckyPreissFacts)
    (G_lap : GeneralLaplaceWickGreenFacts) :
    ∃ (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M),
      Nonempty (DriftExternalInputs M B PT) := by
  obtain ⟨T, hT⟩ := exists_isLieFrame M hM
  obtain ⟨C, fam, hrates, halpha⟩ := exists_renewed_core S4 G_kp M hM T hT
  exact exists_drift_inputs_of_core M hM G_blk G_lap T hT.skew hT.orth hT.exp_mem hT.mem_span
    hT.closed hT.simple hT.casimir C fam hrates halpha

end PCMMassGap
