-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Module.Basic
public import PCMMassGap.Defs.All
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.Hilbert
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.PinnedCellExternalDefs
public import PCMMassGap.Defs.LiuStatements
public import PCMMassGap.Defs.PolymerGasDefs
public import PCMMassGap.Defs.SharpO4Operators
public import PCMMassGap.Defs.NonVacuity
import PCMMassGap.Proofs.Casimir
import PCMMassGap.Proofs.Screening
import PCMMassGap.Proofs.BlockGeometry
import PCMMassGap.Proofs.TorusDrift
import PCMMassGap.Proofs.PhysicalFoundations
import PCMMassGap.Proofs.NonVacuityProof
import PCMMassGap.Proofs.ScreeningAndTerminal
import PCMMassGap.Proofs.EffectiveTypesAndOS
import PCMMassGap.Proofs.TerminalEntropy
import PCMMassGap.Proofs.MainMassGap
import PCMMassGap.Proofs.SU_N_Model
import PCMMassGap.Proofs.RPStateAndTypes
import PCMMassGap.Proofs.ConcretePhysicalAssembly29
import PCMMassGap.Proofs.SectionThreeClose30B
import PCMMassGap.Proofs.OutsideFacts
import PCMMassGap.Proofs.LiuInterpolation
import PCMMassGap.Proofs.BlockOpsMain

/-!
# Formalized Statements for 2D Principal Chiral Model Mass Gap

One Lean theorem per main result, numbered proposition, lemma, corollary, and core internal
deduction of *One-Loop Mass-Gap Law Proven in Every Charged Sector of 2D Principal Chiral
Models*, stated directly on the concrete physical lattice measures, Boltzmann weights,
DLR Gibbs states, torus block Markov kernels, relative entropy, `EffectiveGroup` intertwiners,
and Osterwalder–Schrader reflection Hilbert space & transfer operator.

All qualifications of the paper are preserved: no invariant-sector gap, no mass ratios,
and no uniqueness of Gibbs states are assumed or claimed.

The theorems for single sections take records as hypotheses, for example `ScreeningExternalInputs M`. The three model applications
below construct these records, the first one from `LiuStatements`, the other two without any outside hypothesis. The exception is
`LiuWeightedSumInputs` in `liu_prop_6_4_sqrt_correction`. It is not constructed, and the main theorems do not use it.
-/

public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### Section 1 & Abstract: Ricci relation and `SU(N)` defining adjoint Casimir -/

/-- Abstract / Section 1: with `λ = c_G / 4`, the one-loop coefficient `2π / λ` equals `8π / c_G`. The number `λ`
(`ricciCoeff`) is defined as `c_G / 4`. That it is the Ricci coefficient of the trace metric is not formalized. -/
public theorem ricci_one_loop_relation (M : PCMGroupRep) :
    2 * Real.pi / M.ricciCoeff = M.oneLoopCoeff ∧
    M.oneLoopCoeff = 8 * Real.pi / M.cG ∧
    0 < M.ricciCoeff ∧
    0 < M.oneLoopCoeff :=
  Proofs.ricci_one_loop_relation_proof M

/-- Abstract / Section 1 (`SU(N)` defining representation): For `N ≥ 2` and any `X, Y ∈ M_N(ℂ)`,
`Tr_{M_N(ℂ)}(ad_X ∘ ad_Y) = 2 N Tr(X Y) - 2 Tr(X) Tr(Y)`. For `X, Y` in `𝔰𝔲(N)` (traceless
skew-Hermitian matrices) this is `2 N Tr(X Y)`. That the trace of `ad_X ∘ ad_Y` over `𝔰𝔲(N)` is the same number is not formalized.
`suNGroupRep N hN` is defined with `c_G = 2 N`, so `λ = N / 2` and `2π / λ = 8π / c_G = 4π / N`. That `2 N` is the
Casimir number is proved in `suN_is_simple_nonabelian_model`. -/
public theorem suN_adjoint_casimir (N : ℕ) (hN : 2 ≤ N) :
    (∀ X Y : Matrix (Fin N) (Fin N) ℂ,
      adOperatorTrace X Y = 2 * (N : ℂ) * (X * Y).trace - 2 * X.trace * Y.trace) ∧
    (∀ X Y : Matrix (Fin N) (Fin N) ℂ, IsInSuN X → IsInSuN Y →
      -adOperatorTrace X Y = 2 * (N : ℂ) * (-(X * Y).trace)) ∧
    (suNGroupRep N hN).cG = 2 * (N : ℝ) ∧
    (suNGroupRep N hN).ricciCoeff = (N : ℝ) / 2 ∧
    (suNGroupRep N hN).oneLoopCoeff = 4 * Real.pi / (N : ℝ) :=
  Proofs.suN_adjoint_casimir_proof N hN

/-! ### Section 2: Screening, square-root weight correction, ordered dual2, telescoping -/

/-- Section 2.1 (Weight normalization — square-root correction to Liu Proposition 6.4, p. 14):
Starting from the `i`-indexed `√w(k_i)` directions and the explicit `i + l` sum-frequency
crossed sum, regrouping by `n = i + l` and applying `[O4, (3.38)]` (`w * w ≤ C_conv T_w w`)
proves the crossed-term bound
`C3_raw ω² ∑_j ∑_{i,l} b_j (√w(i))² (√w(l))² E_j(i + l) ≤ C3_raw C_conv_w ω² T_w U_{r'} + err`.
Cauchy–Schwarz yields `max(U_r, U_{r'}) ≤ C v (v + T_w)`. If `T_w ≤ C_w (1 + h)` with `C_w ≥ 0`, `v ≥ 2` and `h < v`,
the right side is at most `C' v²` (long steps). If `T_w ≤ C_s` with `C_s ≥ 0`, it is at most `C' v (v + 1)` (short
steps). The hypotheses are the numerical bounds of the record `LiuWeightedSumInputs`. -/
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
      I.v * (I.v + I.Tw) ≤ (1 + Cs) * I.v * (I.v + 1)) :=
  Proofs.liu_prop_6_4_sqrt_correction_proof I

/-- Section 2.3: Ordered second-derivative duality (`eq:dual2`) and five-term pair expansion
(`eq:five`), from integration by parts for `D_f` and `D_g`, without any commutation relation among `D_f, D_g, D_u`, and the
contact-tensor transpose contraction bound `‖D‖² + ⟨D, Dᵀ⟩ ≤ 2 ‖D‖²`. -/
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
      2 * ∑ i : Fin m, ∑ j : Fin m, D i j ^ 2) :=
  Proofs.ordered_dual2_and_five_term_proof

/-- Section 2.4, two facts about numbers. (1) A lower bound for the Cauchy–Schwarz quotient. (2) The long steps, for
`c_G > 0`, `B ≥ 16`, `h₀ ≥ 0` and `C_b ≥ 0`: if `((32π / c_G) (C_b + 1))² ≤ A₀` and `(c_G / (8π))² ≤ A₀` (no negative overshoot), they reach `h ≤ A₀ log B`
with total log-scale at most `(8π / c_G) h₀ + O(√(h₀ log B) + log B)`. -/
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
          (8 * Real.pi / cG) * (Cb + A₀) * Real.log B) :=
  Proofs.screening_variance_and_telescoping_proof

/-- Proposition 2.1 (`prop:screen`), given the record `ScreeningExternalInputs M`: Quantitative finite-volume screening for the concrete
nearest-neighbor Boltzmann expectation `finVolExpect M G_sub F` on square-lattice subgraphs
with arbitrary pin sets, arbitrary pin values, and signed edge couplings `|β_e| ≤ β`, for
every bounded measurable local observable with concrete zero left/right Haar average
`HasZeroLeftOrRightAvg M F`. Proved by establishing `pinnedHessianSup β R ≤ B^{-D₀}` via
integer-scale long-step telescoping + `[Liu, Prop. 6.6]` short-step reduction before invoking
`[Liu, §7]` disagreement percolation. -/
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
        (8 * Real.pi / M.cG) * β + Casymp * Real.sqrt (β * Real.log β)) :=
  Proofs.prop_2_1_screening_proof M S

/-- Corollary 2.2 (`cor:infinite`), given the record `ScreeningExternalInputs M`: For ANY infinite-volume DLR Gibbs probability measure `μ` at `β > 0`
(`IsGibbsState M hβ μ`, without stationarity or reflection positivity) and bounded measurable
local functions `F, H` on `A, D` at distance `r ≥ 1` with `F` of concrete zero left or zero
right Haar average, `‖∫ F * H ∂μ‖ ≤ C |A| ‖F‖_∞ ‖H‖_∞ e^{-a_β r}` and `∫ F ∂μ = 0`.
Proved directly from Proposition 2.1 and the DLR specification. -/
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
          ∫ ω, F ω ∂μ = 0) :=
  Proofs.cor_2_2_infinite_screening_proof M S

/-! ### Section 3: Group-target block integration and terminal density -/

/-- Section 3 (Group-target geometry checks): For skew-Hermitian `X` the inner products of `A* - 1` and `A - 1`
with `X` are opposite, and a tangent and a normal matrix are orthogonal. (The paper uses this for the parity
`y(q^*) = -y(q)` and for the cubic projection vertex.) Also the convex block-mean chord bound (`eq:block-mean-cost`), and small-ball capped-chord bound
`torusCappedChordSum M t V ≤ 8 m² / H` whenever `H > 0` and `torusMaxDistId M V ≤ H^{-1/2}`. -/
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
      torusCappedChordSum M t V ≤ 8 * (m : ℝ) ^ 2 / H) :=
  Proofs.group_block_geometry_checks_proof

/-- Proposition 3.1 (`prop:block-closure`): One-step group-target block integration through
the coupling-dependent Markov kernel `B.oneStepBlockKernel m b` on scale-admitted dyadic periods
`IsAdmittedPeriodAt B.C_adm H_j m` (with dyadic blocking factor `L = 2^q`) renews the retained
density class from cutoff `t_{H_j}` to `t_{H_{j-1}}`, starting from the exact bare torus Boltzmann
weight at `h = 0` (`R = 0`, cutoff-dependent cover `Ξ_{0, t, β}`), with
`b' = b + α_h + κ_h / b + Δ`, `|α_h| + |κ_h| ≤ C_L`, `|Δ| ≤ C_L H_j^{-1.05}`, and exponential
convergence of BOTH `α_h → α_lim` AND `κ_h → κ_lim` in `h`. The renewal is for `j ≥ 1`, `H ≥ H₀` and
`H_j / 2 ≤ b ≤ 2 H_j`. It is a field of the record `B`, which `model_block_pinned_and_drift_application` constructs. -/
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
               |B.kappa_seq h - B.kappa_lim| ≤ B.Cconv * ρ ^ h) :=
  Proofs.prop_3_1_block_closure_proof M B

/-- Corollary 3.2 (`cor:terminal-density`), for a record `B : BlockClosureExternalInputs M`: Given the bulk drift `∑_{h < s} α_h = -γ s + O_L(1)`,
for `β` sufficiently large with `H = √β` and `N = ⌊(β - H) / γ⌋`, all `N` steps stay in their
admitted bands, the terminal inverse coupling is `H + O_L(log β)`,
`N log L = (8π / c_G) β + o(β)`, pushing forward the ACTUAL bare torus Gibbs measure
`torusGibbsMeasure M (torusDim m B.L N) β` through the trajectory-indexed Markov kernel
`B.iteratedBlockKernel m β H N` on scale-admitted dyadic periods `IsAdmittedPeriodAt B.C_adm β m`
produces the normalized terminal density `W_m / Z_m`, and `W_m(V)` satisfies both the global
upper bound and the small-ball lower bound uniformly in `m, β`. -/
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
          Real.exp (-B.CW * (m : ℝ) ^ 2) ≤ B.terminalWeight m N H b_term V) :=
  Proofs.cor_3_2_terminal_density_proof M B hdrift

/-! ### Section 4: Pinned torus coefficient and drift -/

/-- Section 4 (Exact finite torus Green-function determinant identity): On `(ℤ / nℤ)²`
(`n ≥ 4`), `∑_{⟨x,y⟩} (C_{xx} C_{yy} - C_{xy}²) - ∑_x C_{xx} = -3 𝒢_n(0) - n² r_n² / 2`. -/
public theorem torus_green_determinant_identity (n : ℕ) [NeZero n] (T : TorusGreenData n) :
    T.bracketHaarSum = -3 * T.G 0 - (n : ℝ) ^ 2 * (torusRN n) ^ 2 / 2 :=
  Proofs.torus_green_determinant_identity_proof n T

/-- Section 4 (Degree-4 skew-Hermitian chord coefficient): For skew-Hermitian `X, Y` the number
`chordFourthCoeff X Y` equals `-(1/12) (‖[X, Y]‖_HS² + Re Tr((Y - X)⁴))`. It is defined by the formula for the
`t⁴` coefficient of `‖exp(t X) - exp(t Y)‖_HS²`. That formula is not derived in Lean. -/
public theorem bch_fourth_order_chord_identity {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    chordFourthCoeff X Y =
      -(1 / 12 : ℝ) * (frobNormSq (matAd X Y) + (((Y - X) ^ 4).trace).re) :=
  Proofs.bch_fourth_order_chord_identity_proof X Y hX hY

/-- Lemma 4.1: On an `n × n` torus (`n ≥ 4`), the actual `β⁻¹` coefficient `A(n)` of
`Real.log (pinnedTorusZ M n β)` equals `C_ρ n² r_n² - (d c_G / 8) 𝒢_n(0)` where
`C_ρ = q / 12 - d c_G / 48` and `r_n = (1 - n⁻²) / 2`. Here `q` is the number `quarticTraceExpect` of the record
`PT`. It stands for `E[Tr Z⁴]`. The record contains the Laplace expansion, and
`model_block_pinned_and_drift_application` constructs it. -/
public theorem lemma_4_1_pinned_torus (M : PCMGroupRep) (PT : PinnedTorusSystem M)
    (n : ℕ) [NeZero n] (hn : 4 ≤ n) :
    PT.A_val n =
      cRhoConst M PT.quarticTraceExpect * (n : ℝ) ^ 2 * (torusRN n) ^ 2 -
        ((M.dim : ℝ) * M.cG / 8) * (PT.T_green n hn).G 0 :=
  Proofs.lemma_4_1_pinned_torus_proof M PT n hn

/-- Section 4 (Doubling cancellation & winding series convergence):
`4 n² r_n² - (2n)² r_{2n}² = -3/2 + 15/(16 n²)` for `n ≥ 1`, and the winding-error series converges for `m ≥ 1`, `L ≥ 2`, `c > 0` and
`C_w ≥ 1`. -/
public theorem doubling_cancellation_and_winding_sum :
    (∀ n : ℕ, 1 ≤ n →
      4 * (n : ℝ) ^ 2 * (torusRN n) ^ 2 - (2 * (n : ℝ)) ^ 2 * (torusRN (2 * n)) ^ 2 =
        -(3 / 2 : ℝ) + 15 / (16 * (n : ℝ) ^ 2)) ∧
    (∀ (m L : ℕ) (c Cw : ℝ), 1 ≤ m → 2 ≤ L → 0 < c → 1 ≤ Cw →
      Summable (fun j : ℕ =>
        (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ j) ^ 2 * Cw ^ (j + 1) *
          Real.exp (-c * (m : ℝ) * (L : ℝ) ^ j))) :=
  Proofs.doubling_cancellation_and_winding_sum_proof

/-- Proposition 4.2 (`prop:drift`), given the records `BlockClosureExternalInputs M`, `PinnedTorusSystem M` and
`DriftExternalInputs M B PT`: Using Lemma 4.1 on the same pinned torus partition
function `pinnedTorusZ M n β` (`PT`), the bulk drift coefficients satisfy
`∑_{h < s} α_h = -s (c_G log L / (8π)) + O_L(1)` uniformly in `s`. -/
public theorem prop_4_2_drift (M : PCMGroupRep)
    (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M)
    (DR : DriftExternalInputs M B PT) :
    ∃ C₀ ≥ 0, ∀ s : ℕ,
      |(∑ h ∈ Finset.range s, B.alpha h) + blockGamma M B.L * (s : ℝ)| ≤ C₀ :=
  Proofs.prop_4_2_drift_proof M B PT DR

/-! ### Section 5: Relative entropy alignment, effective types, transfer operator, Theorem 1.1 -/

/-- Lemma 5.1 (`lem:terminal-entropy`), for a record `B : BlockClosureExternalInputs M`: In every translation-invariant infinite-volume DLR
Gibbs state `μ` (without reflection positivity), for BOTH coordinate directions
`dir ∈ {time, space}`, the concrete expected squared adjacent terminal chord
`terminalSqEdgeExpect M B μ N dir` satisfies `≤ C (log H) / (H t_H)` uniformly in `μ` and
admitted depth `N`, tending to `0` as `H → ∞`. Here `H = √β`, `0 < t_H ≤ 1`, and the density identity of
Corollary 3.2 is a hypothesis. Proved directly via Mathlib's
`InformationTheory.klDiv` and `InformationTheory.klDiv_comp_right_le` on the common
block kernel `B.iteratedBlockKernel` + Corollary 3.2 density bounds (no `RelativeEntropyInputs`). -/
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
        Cent * Real.log H / (H * terminalCutoff B.P H) ≤ η) :=
  Proofs.lemma_5_1_terminal_entropy_proof M B

/-- Section 5.3 (Kernel of the left-right action): For any group `G`, the kernel of
`(a, b) · u = a u b⁻¹` on `G` is exactly `diag Z(G)`. -/
public theorem effective_action_kernel {G : Type*} [Group G] :
    ∀ p : G × G, (∀ u : G, leftRightAct p u = u) ↔ p ∈ diagCenter G :=
  Proofs.effective_action_kernel_proof

/-- Lemma 5.2 (`lem:effective-types`), given the record `EffectiveTypesExternalInputs M`: For EVERY continuous irreducible unitary representation
`π : EffectiveIrrep M` of `G_eff` (including the trivial representation), there exist a finite
`k ≥ 1` and a chord-Lipschitz matrix-entry polynomial `f : G^k → ℂ` with genuine
`EffectiveGroup M.G`-intertwiner realization (`TransformsAsType M π f`) and exact product
Haar `L²` norm `haarL2Sq M f = 1`. -/
public theorem lemma_5_2_effective_types (M : PCMGroupRep)
    (ET : EffectiveTypesExternalInputs M) :
    ∀ π : EffectiveIrrep M, Nonempty (TypeRealization M π) :=
  Proofs.lemma_5_2_effective_types_proof M ET

/-- Section 5.2–5.3: Concrete Osterwalder–Schrader transfer operator properties on
`ReflectionHilbert M μ` (symmetry, positivity, contraction), dense-subspace even-moment
passage to the uniform operator-norm bound `‖T|_K‖ ≤ e^{-a}`, and an upper bound for `-log r`,
given the overlap bound `1/2 ≤ supNorm² r^(2ℓ+1)`. -/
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
      0 < r ∧ spectralGap r ≤ Real.log (2 * supNorm ^ 2) / (2 * (ℓ : ℝ) + 1)) :=
  Proofs.os_contraction_and_spectral_bounds_proof

/-- Theorem 1.1(a), given the record `ScreeningExternalInputs M`: At every `β > 0`, every translation-invariant site/bond reflection-positive
DLR Gibbs state `μ : RPState M β` is invariant under `EffectiveGroup M.G` (`IsGeffInvariant`).
Proved directly from Corollary 2.2. -/
public theorem thm_1_1_a_invariance (M : PCMGroupRep) (S : ScreeningExternalInputs M) :
    ∀ β > 0, ∀ μ : RPState M β, IsGeffInvariant M μ.measure := by
  rcases cor_2_2_infinite_screening M S with ⟨_, _, _, _, _, _, _, _, hZero⟩
  exact Proofs.thm_1_1_a_invariance_helper M hZero

/-- Theorem 1.1(b), given the record `ScreeningExternalInputs M`: At every `β > 0`, for every `μ : RPState M β`, on the concrete orthogonal
complement `H_charged = H_invᗮ` of `G_eff`-invariant vectors in `ReflectionHilbert M μ`,
the restricted transfer operator norm `‖T|_{ℋ_1^⊥}‖` is strictly below `1`. -/
public theorem thm_1_1_b_charged_gap (M : PCMGroupRep) (S : ScreeningExternalInputs M) :
    ∀ β > 0, ∀ μ : RPState M β,
      ∃ hInv : IsGeffInvariant M μ.measure,
        restrictedOpNorm (transferOp M μ) (H_charged M μ hInv) < 1 := by
  rcases cor_2_2_infinite_screening M S with ⟨a, _, _, _, _, ha_pos, _, hScreen, hZero⟩
  have hInvAll := Proofs.thm_1_1_a_invariance_helper M hZero
  have hOS := os_contraction_and_spectral_bounds
  intro β hβ μ
  have hInv : IsGeffInvariant M μ.measure := hInvAll β hβ μ
  refine ⟨hInv, ?_⟩
  have hle : restrictedOpNorm (transferOp M μ) (H_charged M μ hInv) ≤ Real.exp (-a β) :=
    Proofs.charged_norm_le_exp_neg_a M hβ μ hInv (ha_pos β hβ) S.hCscreen
      (hScreen β hβ μ.measure μ.gibbs) (hOS.1 M β μ).1
      (fun K D h1 h2 h3 => hOS.2.1 (transferOp M μ) K D (a β) (hOS.1 M β μ).1 (ha_pos β hβ) h1 h2 h3)
  exact lt_of_le_of_lt hle (Real.exp_lt_one_iff.mpr (by linarith [ha_pos β hβ]))

/-- Theorem 1.1(c), given the records `ScreeningExternalInputs M` and `EffectiveTypesExternalInputs M`: At every `β > 0`, for every `μ : RPState M β` and every nontrivial
irreducible unitary representation `π : EffectiveIrrep M` of `G_eff`, the concrete closed
isotypic space `H_sector M μ hInv π` is nonzero (`≠ ⊥`), `0 < ‖T|_{ℋ_π}‖ < 1`, and the gap
`m_π = -log ‖T|_{ℋ_π}‖` is strictly positive and finite. Proved via two-slice DLR conditioning,
exact finite polynomial expansion of the conjugate matrix-entry polynomial, and exponential-series
positivity. -/
public theorem thm_1_1_c_sector_occurrence_and_gap (M : PCMGroupRep)
    (S : ScreeningExternalInputs M) (ET : EffectiveTypesExternalInputs M) :
    ∀ β > 0, ∀ μ : RPState M β, ∀ π : EffectiveIrrep M, π.IsNontrivial →
      ∃ hInv : IsGeffInvariant M μ.measure,
        H_sector M μ hInv π ≠ ⊥ ∧
        0 < restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π) ∧
        restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π) < 1 ∧
        0 < spectralGap (restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π)) := by
  intro β hβ μ π hπ
  rcases thm_1_1_b_charged_gap M S β hβ μ with ⟨hInv, hlt1⟩
  obtain ⟨R⟩ := lemma_5_2_effective_types M ET π
  exact ⟨hInv, Proofs.thm_1_1_c_sector_occurrence_and_gap_helper M hβ μ hInv π hπ hlt1 R⟩

/-- Theorem 1.1(d), given the records `ScreeningExternalInputs M`, `BlockClosureExternalInputs M`, `PinnedTorusSystem M`, `DriftExternalInputs M B PT` and `EffectiveTypesExternalInputs M`: For each fixed nontrivial irreducible unitary representation
`π : EffectiveIrrep M` of `G_eff`, uniformly over all `μ : RPState M β` (threshold independent
of the state), `lim_{β → ∞} (-log m_π) / β = 8π / c_G` (`= 2π / λ`). Proved via Corollary 2.2
screening lower bound, Corollary 3.2 + Proposition 4.2 admitted depth, Lemma 5.1 KL alignment,
and separated-block Haar subtraction + 3-step `L²` overlap. -/
public theorem thm_1_1_d_sector_log_law (M : PCMGroupRep)
    (S : ScreeningExternalInputs M)
    (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M)
    (DR : DriftExternalInputs M B PT) (ET : EffectiveTypesExternalInputs M) :
    ∀ π : EffectiveIrrep M, π.IsNontrivial →
      TendstoUniformlyAtTop (State := fun β => RPState M β)
        (fun β μ => -Real.log (sectorGap M μ π) / β)
        (8 * Real.pi / M.cG) := by
  have hOS := os_contraction_and_spectral_bounds
  exact Proofs.thm_1_1_d_sector_log_law_helper M S B PT DR ET
    (cor_2_2_infinite_screening M S)
    (cor_3_2_terminal_density M B)
    (lemma_5_2_effective_types M ET)
    ⟨fun β μ => hOS.1 M β μ,
     fun β μ K D a hs ha h1 h2 h3 => hOS.2.1 (transferOp M μ) K D a hs ha h1 h2 h3,
     hOS.2.2⟩

/-- Theorem 1.1(e), given the same five records: The same uniform logarithmic mass-gap limit `8π / c_G` (`= 2π / λ`) holds
on the entire concrete charged complement `H_charged = H_invᗮ` and on the concrete
left-invariant complement `H_left_charged = H_left_invᗮ` (`§5.3`). -/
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
  have hOS := os_contraction_and_spectral_bounds
  exact Proofs.thm_1_1_e_complement_log_law_helper M S B PT DR ET
    (cor_2_2_infinite_screening M S)
    (lemma_5_2_effective_types M ET)
    ⟨fun β μ => hOS.1 M β μ,
     fun β μ K D a hs ha h1 h2 h3 => hOS.2.1 (transferOp M μ) K D a hs ha h1 h2 h3⟩
    (thm_1_1_d_sector_log_law M S B PT DR ET)

/-- Abstract / Introduction `SU(N)` defining representation specialization, given the same five records for `suNGroupRep N hN`:
For `SU(N) = Matrix.specialUnitaryGroup (Fin N) ℂ` (`N ≥ 2`) in its defining representation
`suNGroupRep N hN`, the uniform logarithmic mass-gap coefficient equals `4π / N`
(`= 2π / λ = 8π / c_G`) for every fixed nontrivial type `π`, on `ℋ_1^⊥`, and on `ℋ_left^⊥`. -/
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
      (4 * Real.pi / (N : ℝ)) :=
  Proofs.thm_1_1_suN_defining_helper N hN
    (thm_1_1_d_sector_log_law (suNGroupRep N hN) S B PT DR ET)
    (thm_1_1_e_complement_log_law (suNGroupRep N hN) S B PT DR ET)

/-! ### Non-vacuity & physical-model sanity witnesses -/

/-- Exact `4 × 4` discrete torus Green function witness (`TorusGreenData 4`, unconditional). -/
public theorem nonvacuity_torus_green_4 : Nonempty (TorusGreenData 4) :=
  Proofs.nonvacuity_torus_green_4_proof

/-- Unconditional concrete physical-model sanity witness on `SU(2) = suNGroupRep 2`:
`0 < finVolZ`, `finVolExpect _ _ 1 = 1`, `0 < pinnedTorusZ 4`, `haarL2Sq (√2 * U₀₀) = 1`,
and nontrivial `EffectiveGroup (SU 2)` action. -/
public theorem nonvacuity_su2_physical_sanity : Nonempty SU2PhysicalSanityWitness :=
  Proofs.nonvacuity_su2_physical_sanity_proof

/-! ### Physical-model eligibility, application obligations & model-level Theorem 1.1 (§1–§5) -/

/-- `SU(N)` with `N ≥ 2`, `dim = N² - 1` and `c_G = 2N` is one of the groups of the theorem. This needs no hypothesis from outside. -/
public theorem suN_is_simple_nonabelian_model (N : ℕ) (hN : 2 ≤ N) :
    IsSimpleNonAbelianModel (suNGroupRep N hN) :=
  Proofs.suN_is_simple_nonabelian_model_proof N hN

/-- Model application 1 (Section 2, screening): For every eligible simple non-Abelian compact
Lie group model `M`, given only the outside inputs `LiuStatements` from `[Liu]` (Prop. 5.1 with `κ` replaced by `repDim`, one
short step of §6.9, and Prop. 7.5; no sharp all-axis PCM long-step jump or score covariance is
assumed), a record `ScreeningExternalInputs M` exists. In the proof its Hessian is the actual pinned-cell
Hessian of the finite-volume Boltzmann measures `finVolExpect`, and its score numbers are explicit bounds for the
ordered-score moments (`v = h + 1`, `Cvar ≥ 1`). The statement does not say this. Note: the internal covariance estimate proves the lower-bound
direction needed by Cauchy–Schwarz in `[Liu, §6]` (one-sided lower covariance bound). -/
public theorem model_screening_application (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (L_scr : LiuStatements) :
    Nonempty (ScreeningExternalInputs M) :=
  screeningExternalInputs_of_liu_pinned_cell M hM L_scr.toPinnedCellInputs

/-- **`[SharpO4, Lemmas 4.1 and 4.2]`, the scalar block operators.** For every even, nonnegative smooth bump that is zero for
`|t| ≥ 1/5` and positive for `|t| ≤ 1/10` (`SmoothL5Profile1D`), and every large dyadic block size, the block
operators of all depths exist. The constants depend neither on the block size nor on the depth, except the two of the covariance, which may
depend on the block size. No hypothesis. -/
public theorem scalar_block_operators : SharpO4ScalarOperators :=
  sharpO4ScalarOperators

/-- Model application 2 (Sections 3–4, joint canonical block integration, pinned torus asymptotics, and fixed-period drift
matching): for every eligible model `M`, without any outside hypothesis, there are JOINTLY a
record `BlockClosureExternalInputs M` (dyadic `L = 2^q`, cutoff-dependent initialization,
scale-admitted periods, one-step renewal, and exponential `α_h, κ_h` convergence), a `PinnedTorusSystem M` on concrete `pinnedTorusZ`, and a
matching `DriftExternalInputs M B PT` linking the SAME `B` and `PT` at fixed admitted periods `m, 2 m`. In the proof the
kernel of `B` is the group block kernel of the paper. The statement does not say this. -/
public theorem model_block_pinned_and_drift_application (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) :
    ∃ (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M),
      Nonempty (DriftExternalInputs M B PT) :=
  exists_block_and_drift_inputs M hM generalClusterBlockFacts scalar_block_operators.toClusterBlockInputs koteckyPreissFacts
    generalLaplaceWickGreenFacts

/-- Model application 3 (Sections 1 & 5, compact-group effective types and even-square subsequential local-limit Gibbs states): every
eligible simple non-Abelian model `M` yields `EffectiveTypesExternalInputs M` (including a nontrivial left-acting irrep), and at every
`β > 0` admits at least one `RPState M β` obtained as an even-square subsequential local limit AND every even-square subsequential local
limit `IsEvenSquareSubseqLimit M β μ` defines an `RPState M β` (`§1`). -/
public theorem model_rpstate_and_effective_types_application (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) :
    Nonempty (EffectiveTypesExternalInputs M) ∧
    (∀ β > 0,
      (∃ μ : RPState M β, IsEvenSquareSubseqLimit M β μ.measure) ∧
      (∀ μ : Measure (LatticeConfig M.G), IsEvenSquareSubseqLimit M β μ →
        ∃ r : RPState M β, r.measure = μ)) :=
  Proofs.model_rpstate_and_effective_types_application_proof M hM generalCompactGroupFacts

/-- **Theorem 1.1 of the paper.** Let `M` be a compact connected group with a simple non-Abelian Lie algebra and a faithful unitary
representation, and assume the three statements of Liu. For every `β > 0` and every state in `RPState M β`:
(a) the state is invariant under `G_eff`;
(b) the norm of the transfer operator on the charged subspace is below one;
(c) for every nontrivial type `π` the sector is not zero, and the norm there lies strictly between zero and one, so the gap is positive
and finite.
For `β → ∞`:
(d) for every nontrivial type `π`, `-log(m_π) / β` tends to `8π / c_G`, uniformly in the states;
(e) the same limit holds for the gap on the charged subspace, and for the gap on the complement of the left-invariant vectors
(this last one is proved at the end of Section 5).
Nothing is claimed about the invariant sector, about ratios of masses, or about uniqueness of the states. -/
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
  obtain ⟨S⟩ := model_screening_application M hM L_scr
  rcases model_block_pinned_and_drift_application M hM with ⟨B, PT, ⟨DR⟩⟩
  rcases model_rpstate_and_effective_types_application M hM with ⟨⟨ET⟩, _⟩
  exact ⟨thm_1_1_a_invariance M S,
    thm_1_1_b_charged_gap M S,
    thm_1_1_c_sector_occurrence_and_gap M S ET,
    thm_1_1_d_sector_log_law M S B PT DR ET,
    thm_1_1_e_complement_log_law M S B PT DR ET⟩

/-- **The case `SU(N)`** for `N ≥ 2` in the defining representation, where `c_G = 2N`: the three limits of (d) and (e) are `4π / N`. The
clauses (a) to (c) follow from the theorem before and the theorem after this one. -/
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
  have hM : IsSimpleNonAbelianModel (suNGroupRep N hN) := suN_is_simple_nonabelian_model N hN
  obtain ⟨S⟩ := model_screening_application (suNGroupRep N hN) hM L_scr
  rcases model_block_pinned_and_drift_application (suNGroupRep N hN) hM with ⟨B, PT, ⟨DR⟩⟩
  rcases model_rpstate_and_effective_types_application (suNGroupRep N hN) hM with ⟨⟨ET⟩, _⟩
  exact thm_1_1_suN_defining N hN S B PT DR ET

/-- For every group of the theorem and every `β > 0` there is a state with all the properties of `RPState`, so the theorem is not empty.
This needs no hypothesis from outside. -/
public theorem exists_rpState (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) :
    ∀ β > 0, Nonempty (RPState M β) :=
  fun β hβ => ⟨((model_rpstate_and_effective_types_application M hM).2 β hβ).1.choose⟩

end PCMMassGap
