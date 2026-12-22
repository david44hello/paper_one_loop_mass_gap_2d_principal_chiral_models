-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Module.Basic
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.Hilbert
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.PinnedCellExternalDefs
public import PCMMassGap.Defs.LiuStatements
public import PCMMassGap.Defs.PolymerGasDefs
public import PCMMassGap.Defs.SharpO4Operators
public import PCMMassGap.Defs.NonVacuity

/-!
# Comparator Challenge File — Exact Statement Parity Against `PCMMassGap.Paper.Statements`

Contains the exact target theorem signatures (zero proof imports) checked by `lake comparator`.
-/

public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

public theorem ricci_one_loop_relation (M : PCMGroupRep) :
    2 * Real.pi / M.ricciCoeff = M.oneLoopCoeff ∧
    M.oneLoopCoeff = 8 * Real.pi / M.cG ∧
    0 < M.ricciCoeff ∧
    0 < M.oneLoopCoeff := by
  sorry

public theorem suN_adjoint_casimir (N : ℕ) (hN : 2 ≤ N) :
    (∀ X Y : Matrix (Fin N) (Fin N) ℂ,
      adOperatorTrace X Y = 2 * (N : ℂ) * (X * Y).trace - 2 * X.trace * Y.trace) ∧
    (∀ X Y : Matrix (Fin N) (Fin N) ℂ, IsInSuN X → IsInSuN Y →
      -adOperatorTrace X Y = 2 * (N : ℂ) * (-(X * Y).trace)) ∧
    (suNGroupRep N hN).cG = 2 * (N : ℝ) ∧
    (suNGroupRep N hN).ricciCoeff = (N : ℝ) / 2 ∧
    (suNGroupRep N hN).oneLoopCoeff = 4 * Real.pi / (N : ℝ) := by
  sorry

public theorem liu_prop_6_4_sqrt_correction (I : LiuWeightedSumInputs) :
    (I.C3_raw * I.ω ^ 2 *
      (∑ j : I.J, ∑ i ∈ I.I_freq, ∑ l ∈ I.I_freq,
        I.b j * ((Real.sqrt (I.w i)) ^ 2 * (Real.sqrt (I.w l)) ^ 2) * I.E_mode_r' j (i + l)) ≤
      (I.C3_raw * I.Cconv_w) * I.ω ^ 2 * I.Tw * I.Ur' + I.err) ∧
    max I.Ur I.Ur' ≤
      (8 * I.C1 * I.C2 / I.ω₀ ^ 2 + 8 * I.C1 * (I.C3_raw * I.Cconv_w) +
        4 * Real.sqrt (2 * I.C1 / I.ω₀ ^ 2) + 4) * I.v * (I.v + I.Tw) ∧
    (∀ Cw h : ℝ, 0 ≤ Cw → 2 ≤ I.v → h < I.v → I.Tw ≤ Cw * (1 + h) →
      I.v * (I.v + I.Tw) ≤ (1 + 2 * Cw) * I.v ^ 2) ∧
    (∀ Cs : ℝ, 0 ≤ Cs → I.Tw ≤ Cs →
      I.v * (I.v + I.Tw) ≤ (1 + Cs) * I.v * (I.v + 1)) := by
  sorry

public theorem ordered_dual2_and_five_term :
    (∀ {A : Type*} [CommRing A] (S : OrderedDerivationSystem A) (F : A),
      S.E (S.si * F) = S.E (S.Dg (S.Df F))) ∧
    (∀ {A : Type*} [CommRing A] (S : OrderedDerivationSystem A) (Zu Zw : A),
      S.E (S.si * S.sj Zu Zw) =
        S.E (S.Df Zu * S.Dg Zw + S.Dg Zu * S.Df Zw +
             Zw * S.Dg (S.Df Zu) + Zu * S.Dg (S.Df Zw) -
             S.Dg (S.Df (S.Du Zw)))) ∧
    (∀ {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ),
      (∑ i : Fin m, ∑ j : Fin m, D i j ^ 2) +
        (∑ i : Fin m, ∑ j : Fin m, D i j * D j i) ≤
      2 * ∑ i : Fin m, ∑ j : Fin m, D i j ^ 2) := by
  sorry

public theorem screening_variance_and_telescoping :
    (∀ v Λ T eps Cvar : ℝ, 0 < v → 0 < Λ → 0 ≤ eps → 0 ≤ Cvar →
      Λ / 2 - eps / v - (Cvar / 4) * (T ^ 2 / v + 1) ≤
        (v * Λ - eps) ^ 2 / (2 * v ^ 2 * Λ + Cvar * (v * T ^ 2 + v ^ 2))) ∧
    (∀ cG B h₀ A₀ Cb : ℝ,
      0 < cG → 16 ≤ B → 0 ≤ h₀ → 0 ≤ Cb →
      ((32 * Real.pi / cG) * (Cb + 1)) ^ 2 ≤ A₀ →
      (cG / (8 * Real.pi)) ^ 2 ≤ A₀ →
      let stepDec : ℝ → ℝ := fun h =>
        (cG / (8 * Real.pi)) * Real.sqrt (h * Real.log B) - Cb * Real.log B
      let hSeq : ℕ → ℝ := Nat.rec h₀ (fun _ h =>
        if A₀ * Real.log B ≤ h then h - stepDec h else h)
      ∃ K : ℕ,
        (K : ℝ) ≤ (32 * Real.pi / cG) * Real.sqrt (h₀ / Real.log B) + 1 ∧
        (∀ k ≤ K, 0 ≤ hSeq k) ∧
        hSeq K ≤ A₀ * Real.log B ∧
        ∑ k ∈ Finset.range K, Real.sqrt (hSeq k * Real.log B) ≤
          (8 * Real.pi / cG) * h₀ +
          (256 * Real.pi ^ 2 / cG ^ 2) * Cb * Real.sqrt (h₀ * Real.log B) +
          (8 * Real.pi / cG) * (Cb + A₀) * Real.log B) := by
  sorry

public theorem prop_2_1_screening (M : PCMGroupRep) (S : ScreeningExternalInputs M) :
    ∃ (a : ℝ → ℝ) (Casymp β₀ : ℝ),
      0 < Casymp ∧ 2 ≤ β₀ ∧
      (∀ β > 0, 0 < a β) ∧
      (∀ β > 0, ∀ (G_sub : FiniteSubgraphData M β) (A : Finset LatticeSite) (r : ℕ)
        (F : LocalObs M.G) (normF : ℝ),
        A ⊆ G_sub.sites →
        SetsSeparatedBy A G_sub.pins r →
        Measurable F →
        SupportedOn A F →
        BoundedObs normF F →
        0 ≤ normF →
        HasZeroLeftOrRightAvg M F →
        ‖finVolExpect M G_sub F‖ ≤
          S.Cscreen * (A.card : ℝ) * normF * Real.exp (-a β * (r : ℝ))) ∧
      (∀ β ≥ β₀, -Real.log (a β) ≤
        (8 * Real.pi / M.cG) * β + Casymp * Real.sqrt (β * Real.log β)) := by
  sorry

public theorem cor_2_2_infinite_screening (M : PCMGroupRep)
    (S : ScreeningExternalInputs M) :
    ∃ (a : ℝ → ℝ) (Casymp β₀ : ℝ),
      0 < Casymp ∧ 2 ≤ β₀ ∧
      (∀ β > 0, 0 < a β) ∧
      (∀ β ≥ β₀, -Real.log (a β) ≤
        (8 * Real.pi / M.cG) * β + Casymp * Real.sqrt (β * Real.log β)) ∧
      (∀ (β : ℝ) (hβ : 0 < β) (μ : Measure (LatticeConfig M.G)),
        IsGibbsState M (le_of_lt hβ) μ →
        ∀ (A D : Finset LatticeSite) (r : ℕ)
          (F H : LocalObs M.G) (normF normH : ℝ),
          1 ≤ r → SetsSeparatedBy A D r →
          Measurable F → Measurable H →
          SupportedOn A F → SupportedOn D H →
          BoundedObs normF F → BoundedObs normH H → 0 ≤ normF → 0 ≤ normH →
          HasZeroLeftOrRightAvg M F →
          ‖∫ ω, F ω * H ω ∂μ‖ ≤
            S.Cscreen * (A.card : ℝ) * normF * normH * Real.exp (-a β * (r : ℝ))) ∧
      (∀ (β : ℝ) (hβ : 0 < β) (μ : Measure (LatticeConfig M.G)),
        IsGibbsState M (le_of_lt hβ) μ →
        ∀ (A : Finset LatticeSite) (F : LocalObs M.G) (normF : ℝ),
          Measurable F → SupportedOn A F → BoundedObs normF F → 0 ≤ normF →
          HasZeroLeftOrRightAvg M F →
          ∫ ω, F ω ∂μ = 0) := by
  sorry

public theorem group_block_geometry_checks :
    (∀ {N : ℕ} (A X : Matrix (Fin N) (Fin N) ℂ), Xᴴ = -X →
      frobInner (Aᴴ - 1) X = -frobInner (A - 1) X) ∧
    (∀ {N : ℕ} (gSub : Set (Matrix (Fin N) (Fin N) ℂ)) (v w : Matrix (Fin N) (Fin N) ℂ),
      v ∈ gSub → (∀ X ∈ gSub, frobInner w X = 0) → frobInner v w = 0) ∧
    (∀ {ι : Type*} [Fintype ι] {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      (b : ι → ℝ) (q : ι → E),
      (∀ x, 0 ≤ b x) → (∑ x : ι, b x = 1) →
      (∀ z : ι, ‖(∑ x : ι, b x • q x) - q z‖ ≤ ∑ x : ι, b x * ‖q x - q z‖) ∧
      ∑ z : ι, b z * ‖(∑ x : ι, b x • q x) - q z‖ ≤
        ∑ x : ι, ∑ z : ι, b x * b z * ‖q x - q z‖) ∧
    (∀ (M : PCMGroupRep) (m : ℕ) [NeZero m] (H t : ℝ) (V : TorusConfig M m),
      0 < H → torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
      torusCappedChordSum M t V ≤ 8 * (m : ℝ) ^ 2 / H) := by
  sorry

public theorem prop_3_1_block_closure (M : PCMGroupRep)
    (B : BlockClosureExternalInputs M) :
    2 ≤ B.L ∧ (∃ q : ℕ, 1 ≤ q ∧ B.L = 2 ^ q) ∧ 2 ≤ B.P ∧ 8 ≤ B.H0 ∧
    (∀ (m : ℕ) [NeZero m] (t β : ℝ) (V : TorusConfig M m),
      B.retainedError m 0 t β V = 0 ∧
      retainedDensityWeight β (B.retainedEnergy m 0 t)
        (B.retainedError m 0 t β) (B.retainedCover m 0 t β) V =
        torusBoltzmannWeight M m β V) ∧
    (∀ (m : ℕ) [NeZero m] (h j : ℕ) (H b : ℝ),
      IsAdmittedPeriodAt B.C_adm (blockHj M B.L H j) m → 1 ≤ j → B.H0 ≤ H →
      blockHj M B.L H j / 2 ≤ b → b ≤ 2 * blockHj M B.L H j →
      let Hj := blockHj M B.L H j
      let Hprev := blockHj M B.L H (j - 1)
      let b' := b + B.alpha h + B.kappa_seq h / b + B.delta_rem h Hj b
      let W_in := B.layerWeight (m * B.L) h Hj b
      let W_out := B.layerWeight m (h + 1) Hprev b'
      let Z_in := ∫ V, W_in V ∂(M.productHaar (TorusSite (m * B.L)))
      let Z_out := ∫ V, W_out V ∂(M.productHaar (TorusSite m))
      |B.alpha h| + |B.kappa_seq h| ≤ B.CL ∧
      |B.delta_rem h Hj b| ≤ B.CL * Hj ^ (-(1.05 : ℝ)) ∧
      |b' - b| ≤ B.CL + 2 * B.CL / Hj + B.CL * Hj ^ (-(1.05 : ℝ)) ∧
      0 < Z_in ∧ 0 < Z_out ∧
      ((M.productHaar (TorusSite (m * B.L))).withDensity
        (fun V => ENNReal.ofReal (W_in V / Z_in))).bind (B.oneStepBlockKernel m b) =
      (M.productHaar (TorusSite m)).withDensity
        (fun V => ENNReal.ofReal (W_out V / Z_out))) ∧
    (∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ h : ℕ, |B.alpha h - B.alpha_lim| ≤ B.Cconv * ρ ^ h ∧
               |B.kappa_seq h - B.kappa_lim| ≤ B.Cconv * ρ ^ h) := by
  sorry

public theorem cor_3_2_terminal_density (M : PCMGroupRep)
    (B : BlockClosureExternalInputs M)
    (hdrift : ∃ C₀ ≥ 0, ∀ s : ℕ,
      |(∑ h ∈ Finset.range s, B.alpha h) + blockGamma M B.L * (s : ℝ)| ≤ C₀) :
    ∃ (β₀ Clog : ℝ), 16 ≤ β₀ ∧ 0 < Clog ∧
      ∀ β ≥ β₀,
        let H := Real.sqrt β
        let N := Nat.floor ((β - H) / blockGamma M B.L)
        let b_term := blockCouplingSeq M B β H N N
        B.H0 ≤ H ∧
        blockHj M B.L H N ≤ β ∧
        (∀ k ≤ N,
          blockHj M B.L H (N - k) / 2 ≤ blockCouplingSeq M B β H N k ∧
          blockCouplingSeq M B β H N k ≤ 2 * blockHj M B.L H (N - k)) ∧
        |b_term - H| ≤ Clog * Real.log β ∧
        |(N : ℝ) * Real.log (B.L : ℝ) - (8 * Real.pi / M.cG) * β| ≤
          (8 * Real.pi / M.cG) * Real.sqrt β + Real.log (B.L : ℝ) ∧
        (∀ (m : ℕ) [NeZero m], IsAdmittedPeriodAt B.C_adm β m →
          let W_m := B.terminalWeight m N H b_term
          let Z_m := ∫ V, W_m V ∂(M.productHaar (TorusSite m))
          0 < Z_m ∧
          (torusGibbsMeasure M (torusDim m B.L N) β).bind (B.iteratedBlockKernel m β H N) =
            (M.productHaar (TorusSite m)).withDensity
              (fun V => ENNReal.ofReal (W_m V / Z_m))) ∧
        (∀ (m : ℕ) [NeZero m] (V : TorusConfig M m),
          0 ≤ B.terminalWeight m N H b_term V ∧
          B.terminalWeight m N H b_term V ≤
            Real.exp (B.CW * (m : ℝ) ^ 2 -
              B.cW * H * torusCappedChordSum M (terminalCutoff B.P H) V)) ∧
        (∀ (m : ℕ) [NeZero m] (V : TorusConfig M m),
          torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
          Real.exp (-B.CW * (m : ℝ) ^ 2) ≤ B.terminalWeight m N H b_term V) := by
  sorry

public theorem torus_green_determinant_identity (n : ℕ) [NeZero n] (T : TorusGreenData n) :
    T.bracketHaarSum = -3 * T.G 0 - (n : ℝ) ^ 2 * (torusRN n) ^ 2 / 2 := by
  sorry

public theorem bch_fourth_order_chord_identity {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    chordFourthCoeff X Y =
      -(1 / 12 : ℝ) * (frobNormSq (matAd X Y) + (((Y - X) ^ 4).trace).re) := by
  sorry

public theorem lemma_4_1_pinned_torus (M : PCMGroupRep) (PT : PinnedTorusSystem M)
    (n : ℕ) [NeZero n] (hn : 4 ≤ n) :
    PT.A_val n =
      cRhoConst M PT.quarticTraceExpect * (n : ℝ) ^ 2 * (torusRN n) ^ 2 -
        ((M.dim : ℝ) * M.cG / 8) * (PT.T_green n hn).G 0 := by
  sorry

public theorem doubling_cancellation_and_winding_sum :
    (∀ n : ℕ, 1 ≤ n →
      4 * (n : ℝ) ^ 2 * (torusRN n) ^ 2 - (2 * (n : ℝ)) ^ 2 * (torusRN (2 * n)) ^ 2 =
        -(3 / 2 : ℝ) + 15 / (16 * (n : ℝ) ^ 2)) ∧
    (∀ (m L : ℕ) (c Cw : ℝ), 1 ≤ m → 2 ≤ L → 0 < c → 1 ≤ Cw →
      Summable (fun j : ℕ =>
        (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ j) ^ 2 * Cw ^ (j + 1) *
          Real.exp (-c * (m : ℝ) * (L : ℝ) ^ j))) := by
  sorry

public theorem prop_4_2_drift (M : PCMGroupRep)
    (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M)
    (DR : DriftExternalInputs M B PT) :
    ∃ C₀ ≥ 0, ∀ s : ℕ,
      |(∑ h ∈ Finset.range s, B.alpha h) + blockGamma M B.L * (s : ℝ)| ≤ C₀ := by
  sorry

public theorem lemma_5_1_terminal_entropy (M : PCMGroupRep)
    (B : BlockClosureExternalInputs M) :
    ∃ Cent > 0,
      (∀ (β : ℝ) (hβ : 0 < β) (H : ℝ) (N : ℕ) (dir : CoordDir),
        AdmittedTerminalDepth M B β H N →
        0 < terminalCutoff B.P H → terminalCutoff B.P H ≤ 1 →
        (∀ (m : ℕ) [NeZero m], IsAdmittedPeriodAt B.C_adm β m →
          let W_m := B.terminalWeight m N H (blockCouplingSeq M B β H N N)
          let Z_m := ∫ V, W_m V ∂(M.productHaar (TorusSite m))
          0 < Z_m ∧
          (torusGibbsMeasure M (torusDim m B.L N) β).bind (B.iteratedBlockKernel m β H N) =
            (M.productHaar (TorusSite m)).withDensity
              (fun V => ENNReal.ofReal (W_m V / Z_m))) →
        ∀ (μ : Measure (LatticeConfig M.G)),
          IsGibbsState M (le_of_lt hβ) μ →
          IsTranslationInvariant M μ →
          terminalSqEdgeExpect M B μ β H N dir ≤ Cent * Real.log H / (H * terminalCutoff B.P H)) ∧
      (∀ η > 0, ∃ H₁ ≥ B.H0, ∀ H ≥ H₁,
        0 < terminalCutoff B.P H ∧ terminalCutoff B.P H ≤ 1 ∧
        Cent * Real.log H / (H * terminalCutoff B.P H) ≤ η) := by
  sorry

public theorem effective_action_kernel {G : Type*} [Group G] :
    ∀ p : G × G, (∀ u : G, leftRightAct p u = u) ↔ p ∈ diagCenter G := by
  sorry

public theorem lemma_5_2_effective_types (M : PCMGroupRep)
    (ET : EffectiveTypesExternalInputs M) :
    ∀ π : EffectiveIrrep M, Nonempty (TypeRealization M π) := by
  sorry

public theorem os_contraction_and_spectral_bounds :
    (∀ (M : PCMGroupRep) (β : ℝ) (μ : RPState M β),
      (∀ x y : ReflectionHilbert M μ,
        inner ℂ (transferOp M μ x) y = inner ℂ x (transferOp M μ y)) ∧
      (∀ x : ReflectionHilbert M μ, 0 ≤ (inner ℂ x (transferOp M μ x)).re) ∧
      (∀ x : ReflectionHilbert M μ, ‖transferOp M μ x‖ ≤ ‖x‖)) ∧
    (∀ {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
      (T : ℋ →L[ℂ] ℋ) (K : Submodule ℂ ℋ) (D_dense : Set ℋ) (a : ℝ),
      (∀ x y, inner ℂ (T x) y = inner ℂ x (T y)) →
      0 < a →
      D_dense ⊆ (K : Set ℋ) →
      (K : Set ℋ) ⊆ closure D_dense →
      (∀ v ∈ D_dense, ∃ Cv > 0, ∀ n : ℕ, 1 ≤ n → ‖(T ^ n) v‖ ^ 2 ≤ Cv * Real.exp (-2 * (n : ℝ) * a)) →
      restrictedOpNorm T K ≤ Real.exp (-a)) ∧
    (∀ (r supNorm : ℝ) (ℓ : ℕ), 0 ≤ r → r ≤ 1 → 1 ≤ supNorm → 1 ≤ ℓ →
      (1 / 2 : ℝ) ≤ supNorm ^ 2 * r ^ (2 * ℓ + 1) →
      0 < r ∧ spectralGap r ≤ Real.log (2 * supNorm ^ 2) / (2 * (ℓ : ℝ) + 1)) := by
  sorry

public theorem thm_1_1_a_invariance (M : PCMGroupRep) (S : ScreeningExternalInputs M) :
    ∀ β > 0, ∀ μ : RPState M β, IsGeffInvariant M μ.measure := by
  sorry

public theorem thm_1_1_b_charged_gap (M : PCMGroupRep) (S : ScreeningExternalInputs M) :
    ∀ β > 0, ∀ μ : RPState M β,
      ∃ hInv : IsGeffInvariant M μ.measure,
        restrictedOpNorm (transferOp M μ) (H_charged M μ hInv) < 1 := by
  sorry

public theorem thm_1_1_c_sector_occurrence_and_gap (M : PCMGroupRep)
    (S : ScreeningExternalInputs M) (ET : EffectiveTypesExternalInputs M) :
    ∀ β > 0, ∀ μ : RPState M β, ∀ π : EffectiveIrrep M, π.IsNontrivial →
      ∃ hInv : IsGeffInvariant M μ.measure,
        H_sector M μ hInv π ≠ ⊥ ∧
        0 < restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π) ∧
        restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π) < 1 ∧
        0 < spectralGap (restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π)) := by
  sorry

public theorem thm_1_1_d_sector_log_law (M : PCMGroupRep)
    (S : ScreeningExternalInputs M)
    (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M)
    (DR : DriftExternalInputs M B PT) (ET : EffectiveTypesExternalInputs M) :
    ∀ π : EffectiveIrrep M, π.IsNontrivial →
      TendstoUniformlyAtTop (State := fun β => RPState M β)
        (fun β μ => -Real.log (sectorGap M μ π) / β)
        (8 * Real.pi / M.cG) := by
  sorry

public theorem thm_1_1_e_complement_log_law (M : PCMGroupRep)
    (S : ScreeningExternalInputs M)
    (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M)
    (DR : DriftExternalInputs M B PT) (ET : EffectiveTypesExternalInputs M) :
    TendstoUniformlyAtTop (State := fun β => RPState M β)
      (fun β μ => -Real.log (chargedGap M μ) / β)
      (8 * Real.pi / M.cG) ∧
    TendstoUniformlyAtTop (State := fun β => RPState M β)
      (fun β μ => -Real.log (leftChargedGap M μ) / β)
      (8 * Real.pi / M.cG) := by
  sorry

public theorem thm_1_1_suN_defining (N : ℕ) (hN : 2 ≤ N)
    (S : ScreeningExternalInputs (suNGroupRep N hN))
    (B : BlockClosureExternalInputs (suNGroupRep N hN))
    (PT : PinnedTorusSystem (suNGroupRep N hN))
    (DR : DriftExternalInputs (suNGroupRep N hN) B PT)
    (ET : EffectiveTypesExternalInputs (suNGroupRep N hN)) :
    (∀ π : EffectiveIrrep (suNGroupRep N hN), π.IsNontrivial →
      TendstoUniformlyAtTop (State := fun β => RPState (suNGroupRep N hN) β)
        (fun β μ => -Real.log (sectorGap (suNGroupRep N hN) μ π) / β)
        (4 * Real.pi / (N : ℝ))) ∧
    TendstoUniformlyAtTop (State := fun β => RPState (suNGroupRep N hN) β)
      (fun β μ => -Real.log (chargedGap (suNGroupRep N hN) μ) / β)
      (4 * Real.pi / (N : ℝ)) ∧
    TendstoUniformlyAtTop (State := fun β => RPState (suNGroupRep N hN) β)
      (fun β μ => -Real.log (leftChargedGap (suNGroupRep N hN) μ) / β)
      (4 * Real.pi / (N : ℝ)) := by
  sorry

public theorem nonvacuity_torus_green_4 : Nonempty (TorusGreenData 4) := by
  sorry

public theorem nonvacuity_su2_physical_sanity : Nonempty SU2PhysicalSanityWitness := by
  sorry

public theorem suN_is_simple_nonabelian_model (N : ℕ) (hN : 2 ≤ N) :
    IsSimpleNonAbelianModel (suNGroupRep N hN) := by
  sorry

public theorem model_screening_application (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (L_scr : LiuStatements) :
    Nonempty (ScreeningExternalInputs M) := by
  sorry

public theorem scalar_block_operators : SharpO4ScalarOperators := by
  sorry

public theorem model_block_pinned_and_drift_application (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) :
    ∃ (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M),
      Nonempty (DriftExternalInputs M B PT) := by
  sorry

public theorem model_rpstate_and_effective_types_application (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) :
    Nonempty (EffectiveTypesExternalInputs M) ∧
    (∀ β > 0,
      (∃ μ : RPState M β, IsEvenSquareSubseqLimit M β μ.measure) ∧
      (∀ μ : Measure (LatticeConfig M.G), IsEvenSquareSubseqLimit M β μ →
        ∃ r : RPState M β, r.measure = μ)) := by
  sorry

public theorem thm_1_1_model_from_general_facts (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M)
    (L_scr : LiuStatements) :
    (∀ β > 0, ∀ μ : RPState M β, IsGeffInvariant M μ.measure) ∧
    (∀ β > 0, ∀ μ : RPState M β,
      ∃ hInv : IsGeffInvariant M μ.measure,
        restrictedOpNorm (transferOp M μ) (H_charged M μ hInv) < 1) ∧
    (∀ β > 0, ∀ μ : RPState M β, ∀ π : EffectiveIrrep M, π.IsNontrivial →
      ∃ hInv : IsGeffInvariant M μ.measure,
        H_sector M μ hInv π ≠ ⊥ ∧
        0 < restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π) ∧
        restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π) < 1 ∧
        0 < spectralGap (restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π))) ∧
    (∀ π : EffectiveIrrep M, π.IsNontrivial →
      TendstoUniformlyAtTop (State := fun β => RPState M β)
        (fun β μ => -Real.log (sectorGap M μ π) / β)
        (8 * Real.pi / M.cG)) ∧
    TendstoUniformlyAtTop (State := fun β => RPState M β)
      (fun β μ => -Real.log (chargedGap M μ) / β)
      (8 * Real.pi / M.cG) ∧
    TendstoUniformlyAtTop (State := fun β => RPState M β)
      (fun β μ => -Real.log (leftChargedGap M μ) / β)
      (8 * Real.pi / M.cG) := by
  sorry

public theorem thm_1_1_suN_from_general_facts (N : ℕ) (hN : 2 ≤ N)
    (L_scr : LiuStatements) :
    (∀ π : EffectiveIrrep (suNGroupRep N hN), π.IsNontrivial →
      TendstoUniformlyAtTop (State := fun β => RPState (suNGroupRep N hN) β)
        (fun β μ => -Real.log (sectorGap (suNGroupRep N hN) μ π) / β)
        (4 * Real.pi / (N : ℝ))) ∧
    TendstoUniformlyAtTop (State := fun β => RPState (suNGroupRep N hN) β)
      (fun β μ => -Real.log (chargedGap (suNGroupRep N hN) μ) / β)
      (4 * Real.pi / (N : ℝ)) ∧
    TendstoUniformlyAtTop (State := fun β => RPState (suNGroupRep N hN) β)
      (fun β μ => -Real.log (leftChargedGap (suNGroupRep N hN) μ) / β)
      (4 * Real.pi / (N : ℝ)) := by
  sorry

end PCMMassGap
