-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.Hilbert
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.NonVacuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Vacuity & Physical-Model Sanity Proofs

1. Unconditional exact integer-scaled witness for `TorusGreenData 4` on `(ℤ / 4ℤ)²`;
2. Small-ball torus capped-chord bound `torusCappedChordSum M t V ≤ 8 m² / H` (shared with §3);
3. Unconditional physical-model sanity witness on `SU(2) = suNGroupRep 2`:
   - `0 < finVolZ` for every finite subgraph and signed coupling bound;
   - `finVolExpect _ _ (fun _ => 1) = 1`;
   - `0 < pinnedTorusZ 4 β` for every `β : ℝ`;
   - exact Haar `L²` norm `haarL2Sq (√2 * U₀₀) = 1` proved via left-invariance under the
     `SU(2)` coordinate-swap matrix `[[0, -1], [1, 0]]`;
   - nontrivial action of `EffectiveGroup (SU 2)` on `√2 * U₀₀`.
-/

public section

namespace PCMMassGap.Proofs

open scoped BigOperators Matrix
open MeasureTheory

/-! ### Exact `4 × 4` discrete torus Green function (`TorusGreenData 4`) -/

private def g4z : ZMod 4 × ZMod 4 → ℤ
  | (0, 0) => 103
  | (1, 0) | (3, 0) | (0, 1) | (0, 3) => 13
  | (1, 1) | (1, 3) | (3, 1) | (3, 3) | (2, 0) | (0, 2) => -9
  | (1, 2) | (2, 1) | (2, 3) | (3, 2) => -19
  | (2, 2) => -25

private lemma g4z_even : ∀ x : ZMod 4 × ZMod 4, g4z (-x) = g4z x := by
  decide

private lemma g4z_mean_zero : ∑ x : ZMod 4 × ZMod 4, g4z x = 0 := by
  decide

private lemma g4z_axis_symm : g4z ((1, 0) : ZMod 4 × ZMod 4) = g4z ((0, 1) : ZMod 4 × ZMod 4) := by
  decide

private lemma g4z_poisson :
    ∀ x : ZMod 4 × ZMod 4,
      4 * g4z x - g4z (x + (1, 0)) - g4z (x - (1, 0)) - g4z (x + (0, 1)) - g4z (x - (0, 1)) =
        (if x = 0 then (384 : ℤ) else 0) - 24 := by
  decide

/-- Concrete exact rational `TorusGreenData 4` witness on `(ℤ / 4ℤ)²`. -/
public noncomputable def torusGreen4Witness : TorusGreenData 4 where
  hn := le_refl 4
  G := fun x => (g4z x : ℝ) / 384
  even := fun x => by
    have h := g4z_even x
    rw [h]
  mean_zero := by
    rw [← Finset.sum_div]
    have h : (∑ x : ZMod 4 × ZMod 4, (g4z x : ℝ)) = 0 := by
      exact_mod_cast g4z_mean_zero
    rw [h, zero_div]
  poisson := fun x => by
    unfold discreteLaplacian stepX stepY
    have h : ((4 * g4z x - g4z (x + (1, 0)) - g4z (x - (1, 0)) -
        g4z (x + (0, 1)) - g4z (x - (0, 1)) : ℤ) : ℝ) =
        (((if x = 0 then (384 : ℤ) else 0) - 24 : ℤ) : ℝ) := by
      exact_mod_cast g4z_poisson x
    split_ifs at h ⊢ <;> push_cast at h ⊢ <;> linarith
  axis_symm := by
    unfold stepX stepY
    rw [g4z_axis_symm]

/-- Proof of `PCMMassGap.nonvacuity_torus_green_4`. -/
public theorem nonvacuity_torus_green_4_proof : Nonempty (TorusGreenData 4) :=
  ⟨torusGreen4Witness⟩

/-! ### Small-ball torus capped-chord bound (shared with Section 3) -/

private lemma frobInner_symm {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner B A = frobInner A B := by
  unfold frobInner
  have h1 : (Bᴴ * A)ᴴ = Aᴴ * B := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h2 : (Aᴴ * B).trace = star (Bᴴ * A).trace := by
    rw [← h1, Matrix.trace_conjTranspose]
  rw [h2, Complex.star_def, Complex.conj_re]

private lemma frobNormSq_eq_sum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq A = ∑ i : Fin N, ∑ j : Fin N, ((A j i).re ^ 2 + (A j i).im ^ 2) := by
  unfold frobNormSq frobInner
  rw [Matrix.trace, Complex.re_sum]
  congr 1; ext i
  change ((Aᴴ * A) i i).re = _
  rw [Matrix.mul_apply, Complex.re_sum]
  congr 1; ext j
  simp [Matrix.conjTranspose_apply, Complex.mul_re]
  ring

private lemma frobNormSq_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum]
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))

private lemma frobNormSq_triangle {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (A + B)) ≤ Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) := by
  have hA : 0 ≤ frobNormSq A := frobNormSq_nonneg A
  have hB : 0 ≤ frobNormSq B := frobNormSq_nonneg B
  have hcs : frobInner A B ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
    have hsq : frobInner A B ^ 2 ≤ frobNormSq A * frobNormSq B := by
      by_cases hA0 : frobNormSq A = 0
      · have hzero : ∀ i j, A j i = 0 := by
          rw [frobNormSq_eq_sum] at hA0
          have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
            Finset.sum_nonneg (fun _ _ => by positivity))).mp hA0
          intro i j
          have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp
            (hall i (Finset.mem_univ i)) j (Finset.mem_univ j)
          apply Complex.ext
          · simp; nlinarith [sq_nonneg (A j i).im]
          · simp; nlinarith [sq_nonneg (A j i).re]
        have hAeq : A = 0 := by ext j i; exact hzero i j
        simp [hAeq, frobInner, frobNormSq]
      · have hApos : 0 < frobNormSq A := lt_of_le_of_ne hA (Ne.symm hA0)
        set t : ℝ := frobInner A B / frobNormSq A
        have hnn := frobNormSq_nonneg ((t : ℂ) • A - B)
        have hexp : frobNormSq ((t : ℂ) • A - B) =
            t ^ 2 * frobNormSq A - 2 * t * frobInner A B + frobNormSq B := by
          have h1 : ((t : ℂ) • A - B)ᴴ * ((t : ℂ) • A - B) =
              ((t * t : ℝ) : ℂ) • (Aᴴ * A) - (t : ℂ) • (Aᴴ * B) - (t : ℂ) • (Bᴴ * A) + Bᴴ * B := by
            rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
              Complex.conj_ofReal]
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
              smul_sub, smul_smul, Complex.ofReal_mul]
            abel
          have hsym := frobInner_symm A B
          unfold frobNormSq frobInner at hsym ⊢
          rw [h1]
          simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
            Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, hsym]
          ring
        rw [hexp] at hnn
        have hsimp : t ^ 2 * frobNormSq A - 2 * t * frobInner A B + frobNormSq B =
            frobNormSq B - frobInner A B ^ 2 / frobNormSq A := by
          dsimp only [t]
          field_simp [ne_of_gt hApos]
          ring
        rw [hsimp] at hnn
        have hdiv : frobInner A B ^ 2 / frobNormSq A ≤ frobNormSq B := by linarith
        have hmul := (div_le_iff₀ hApos).mp hdiv
        linarith
    have hprod : 0 ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by positivity
    nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]
  have hexp : frobNormSq (A + B) = frobNormSq A + 2 * frobInner A B + frobNormSq B := by
    have h1 : (A + B)ᴴ * (A + B) = Aᴴ * A + Aᴴ * B + Bᴴ * A + Bᴴ * B := by
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      abel
    have hsym := frobInner_symm A B
    unfold frobNormSq frobInner at hsym ⊢
    rw [h1]
    simp only [Matrix.trace_add, Complex.add_re, hsym]
    ring
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B))]
  apply Real.sqrt_le_sqrt
  rw [hexp]
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB, hcs]

/-- Shared proof of the small-ball capped-chord bound `torusCappedChordSum M t V ≤ 8 m² / H`. -/
public lemma torus_small_ball_capped_sum (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (H t : ℝ) (V : TorusConfig M m) (hH : 0 < H)
    (hmax : torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ))) :
    torusCappedChordSum M t V ≤ 8 * (m : ℝ) ^ 2 / H := by
  have hsite : ∀ x : TorusSite m, M.chordDist (V x) 1 ≤ H ^ (-(1 / 2 : ℝ)) := fun x =>
    le_trans (Finset.le_sup' (fun y : TorusSite m => M.chordDist (V y) 1) (Finset.mem_univ x)) hmax
  have hedge : ∀ x s : TorusSite m, torusEdgeChord M V x s ^ 2 ≤ 4 / H := by
    intro x s
    have hsym : M.chordDist (V (x + s)) 1 = Real.sqrt (frobNormSq (1 - M.ρ (V (x + s)))) := by
      unfold PCMGroupRep.chordDist frobNormSq frobInner
      rw [M.ρ.map_one]
      have hneg : (1 - M.ρ (V (x + s)))ᴴ * (1 - M.ρ (V (x + s))) =
          (M.ρ (V (x + s)) - 1)ᴴ * (M.ρ (V (x + s)) - 1) := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub]
        noncomm_ring
      rw [hneg]
    have htri : torusEdgeChord M V x s ≤ M.chordDist (V x) 1 + M.chordDist (V (x + s)) 1 := by
      rw [hsym]
      unfold torusEdgeChord PCMGroupRep.chordDist
      have hrew : M.ρ (V x) - M.ρ (V (x + s)) = (M.ρ (V x) - 1) + (1 - M.ρ (V (x + s))) := by abel
      rw [hrew, M.ρ.map_one]
      exact frobNormSq_triangle _ _
    have hle : torusEdgeChord M V x s ≤ 2 * H ^ (-(1 / 2 : ℝ)) := by
      linarith [hsite x, hsite (x + s)]
    have hsq : torusEdgeChord M V x s ^ 2 ≤ (2 * H ^ (-(1 / 2 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    have hpow : (2 * H ^ (-(1 / 2 : ℝ))) ^ 2 = 4 / H := by
      have h1 : (H ^ (-(1 / 2 : ℝ))) ^ 2 = H⁻¹ := by
        calc (H ^ (-(1 / 2 : ℝ))) ^ 2 = H ^ (-(1 / 2 : ℝ) * (2 : ℕ)) :=
              (Real.rpow_mul_natCast (le_of_lt hH) _ 2).symm
          _ = H ^ (-1 : ℝ) := by norm_num
          _ = H⁻¹ := Real.rpow_neg_one H
      calc (2 * H ^ (-(1 / 2 : ℝ))) ^ 2 = 4 * (H ^ (-(1 / 2 : ℝ))) ^ 2 := by ring
        _ = 4 * H⁻¹ := by rw [h1]
        _ = 4 / H := by ring
    linarith
  unfold torusCappedChordSum
  have hcard : (Fintype.card (TorusSite m) : ℝ) = (m : ℝ) ^ 2 := by
    simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
  calc ∑ x : TorusSite m,
        (min (torusEdgeChord M V x (stepX m) ^ 2) (t * torusEdgeChord M V x (stepX m)) +
         min (torusEdgeChord M V x (stepY m) ^ 2) (t * torusEdgeChord M V x (stepY m)))
      ≤ ∑ _x : TorusSite m, (4 / H + 4 / H) :=
        Finset.sum_le_sum (fun x _ => add_le_add (le_trans (min_le_left _ _) (hedge x (stepX m)))
          (le_trans (min_le_left _ _) (hedge x (stepY m))))
    _ = (Fintype.card (TorusSite m) : ℝ) * (4 / H + 4 / H) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 8 * (m : ℝ) ^ 2 / H := by rw [hcard]; ring

/-! ### Unconditional physical-model sanity witness on `SU(2) = suNGroupRep 2` -/

private lemma continuous_frobInner_comp {X : Type*} [TopologicalSpace X] {N : ℕ}
    {f g : X → Matrix (Fin N) (Fin N) ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => frobInner (f x) (g x)) := by
  unfold frobInner
  refine Complex.continuous_re.comp ?_
  have htr : ∀ (h : X → Matrix (Fin N) (Fin N) ℂ), Continuous h → Continuous (fun x => (h x).trace) := by
    intro h hh
    change Continuous (fun x => ∑ i : Fin N, h x i i)
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hh)
  have hct : Continuous (fun x => (f x)ᴴ) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hf))
  exact htr (fun x => (f x)ᴴ * g x) (hct.matrix_mul hg)

private lemma continuous_interaction_comp {X : Type*} [TopologicalSpace X] (M : PCMGroupRep)
    {f g : X → M.G} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => M.interaction (f x) (g x)) :=
  continuous_frobInner_comp (M.ρ_continuous.comp hf) (M.ρ_continuous.comp hg)

private lemma continuous_chordDist_comp {X : Type*} [TopologicalSpace X] (M : PCMGroupRep)
    {f g : X → M.G} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => M.chordDist (f x) (g x)) := by
  unfold PCMGroupRep.chordDist frobNormSq
  have hsub : Continuous (fun x => M.ρ (f x) - M.ρ (g x)) :=
    (M.ρ_continuous.comp hf).sub (M.ρ_continuous.comp hg)
  exact Real.continuous_sqrt.comp (continuous_frobInner_comp hsub hsub)

private lemma integral_pos_of_continuous_pos {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hf_int : Integrable f μ :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : ∫ _x, f x₀ ∂μ ≤ ∫ x, f x ∂μ :=
    integral_mono (integrable_const _) hf_int (fun x => hx₀ (Set.mem_univ x))
  have hconst : ∫ _x, f x₀ ∂μ = f x₀ := by simp
  linarith [hf_pos x₀, hle, hconst]

private lemma extendConfig_coord_continuous (M : PCMGroupRep) {β : ℝ}
    (G_sub : FiniteSubgraphData M β) (y : LatticeSite) :
    Continuous (fun η : {x // x ∈ G_sub.unpinned} → M.G => G_sub.extendConfig η y) := by
  by_cases hy : y ∈ G_sub.unpinned
  · have hfun : (fun η : {x // x ∈ G_sub.unpinned} → M.G => G_sub.extendConfig η y) =
        fun η => η ⟨y, hy⟩ := by
      funext η; simp [FiniteSubgraphData.extendConfig, hy]
    rw [hfun]; exact continuous_apply (⟨y, hy⟩ : {x // x ∈ G_sub.unpinned})
  · have hfun : (fun η : {x // x ∈ G_sub.unpinned} → M.G => G_sub.extendConfig η y) =
        fun _ => G_sub.pinValues y := by
      funext η; simp [FiniteSubgraphData.extendConfig, hy]
    rw [hfun]; exact continuous_const

private lemma finVolBoltzmann_continuous (M : PCMGroupRep) {β : ℝ}
    (G_sub : FiniteSubgraphData M β) :
    Continuous (finVolBoltzmann M G_sub) := by
  have htermX : ∀ x : LatticeSite, Continuous (fun η : {z // z ∈ G_sub.unpinned} → M.G =>
      if (x.1 + 1, x.2) ∈ G_sub.sites then
        G_sub.edgeCoupling x (x.1 + 1, x.2) *
          M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1 + 1, x.2))
      else 0) := by
    intro x
    by_cases hx : (x.1 + 1, x.2) ∈ G_sub.sites
    · have hfun : (fun η : {z // z ∈ G_sub.unpinned} → M.G =>
          if (x.1 + 1, x.2) ∈ G_sub.sites then
            G_sub.edgeCoupling x (x.1 + 1, x.2) *
              M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1 + 1, x.2))
          else 0) =
          fun η => G_sub.edgeCoupling x (x.1 + 1, x.2) *
            M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1 + 1, x.2)) := by
        funext η; simp [hx]
      rw [hfun]
      exact continuous_const.mul (continuous_interaction_comp M
        (extendConfig_coord_continuous M G_sub x)
        (extendConfig_coord_continuous M G_sub (x.1 + 1, x.2)))
    · have hfun : (fun η : {z // z ∈ G_sub.unpinned} → M.G =>
          if (x.1 + 1, x.2) ∈ G_sub.sites then
            G_sub.edgeCoupling x (x.1 + 1, x.2) *
              M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1 + 1, x.2))
          else 0) = fun _ => (0 : ℝ) := by
        funext η; simp [hx]
      rw [hfun]; exact continuous_const
  have htermY : ∀ x : LatticeSite, Continuous (fun η : {z // z ∈ G_sub.unpinned} → M.G =>
      if (x.1, x.2 + 1) ∈ G_sub.sites then
        G_sub.edgeCoupling x (x.1, x.2 + 1) *
          M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1, x.2 + 1))
      else 0) := by
    intro x
    by_cases hx : (x.1, x.2 + 1) ∈ G_sub.sites
    · have hfun : (fun η : {z // z ∈ G_sub.unpinned} → M.G =>
          if (x.1, x.2 + 1) ∈ G_sub.sites then
            G_sub.edgeCoupling x (x.1, x.2 + 1) *
              M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1, x.2 + 1))
          else 0) =
          fun η => G_sub.edgeCoupling x (x.1, x.2 + 1) *
            M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1, x.2 + 1)) := by
        funext η; simp [hx]
      rw [hfun]
      exact continuous_const.mul (continuous_interaction_comp M
        (extendConfig_coord_continuous M G_sub x)
        (extendConfig_coord_continuous M G_sub (x.1, x.2 + 1)))
    · have hfun : (fun η : {z // z ∈ G_sub.unpinned} → M.G =>
          if (x.1, x.2 + 1) ∈ G_sub.sites then
            G_sub.edgeCoupling x (x.1, x.2 + 1) *
              M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1, x.2 + 1))
          else 0) = fun _ => (0 : ℝ) := by
        funext η; simp [hx]
      rw [hfun]; exact continuous_const
  exact Real.continuous_exp.comp
    (continuous_finsetSum G_sub.sites fun x _ => (htermX x).add (htermY x))

private lemma finVolZ_pos_general (M : PCMGroupRep) {β : ℝ} (G_sub : FiniteSubgraphData M β) :
    0 < finVolZ M G_sub :=
  integral_pos_of_continuous_pos _ _ (finVolBoltzmann_continuous M G_sub)
    (fun _ => Real.exp_pos _)

private lemma finVolExpect_one_general (M : PCMGroupRep) {β : ℝ} (G_sub : FiniteSubgraphData M β) :
    finVolExpect M G_sub (fun _ => 1) = 1 := by
  unfold finVolExpect
  simp only [mul_one]
  have hint : Integrable (finVolBoltzmann M G_sub) (M.productHaar {x // x ∈ G_sub.unpinned}) :=
    (finVolBoltzmann_continuous M G_sub).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcomm := ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint
  have hint_eq : (∫ η, ((finVolBoltzmann M G_sub η : ℝ) : ℂ) ∂M.productHaar _) =
      ((finVolZ M G_sub : ℝ) : ℂ) := by
    exact hcomm
  rw [hint_eq]
  have hpos : (0 : ℝ) < finVolZ M G_sub := finVolZ_pos_general M G_sub
  have hne : ((finVolZ M G_sub : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hpos)
  exact inv_mul_cancel₀ hne

private lemma pinnedTorusZ_pos_general (M : PCMGroupRep) (n : ℕ) [NeZero n] (β : ℝ) :
    0 < pinnedTorusZ M n β := by
  unfold pinnedTorusZ
  refine integral_pos_of_continuous_pos _ _ ?_ (fun _ => Real.exp_pos _)
  unfold torusBoltzmannWeight torusSqChordEnergy torusEdgeChord
  have hcoord : ∀ y : TorusSite n,
      Continuous (fun V : {z : TorusSite n // z ≠ 0} → M.G =>
        if hy : y = 0 then (1 : M.G) else V ⟨y, hy⟩) := by
    intro y
    by_cases hy : y = 0
    · have hfun : (fun V : {z : TorusSite n // z ≠ 0} → M.G =>
          if h : y = 0 then (1 : M.G) else V ⟨y, h⟩) = fun _ => 1 := by
        funext V; simp [hy]
      rw [hfun]; exact continuous_const
    · have hfun : (fun V : {z : TorusSite n // z ≠ 0} → M.G =>
          if h : y = 0 then (1 : M.G) else V ⟨y, h⟩) = fun V => V ⟨y, hy⟩ := by
        funext V; simp [hy]
      rw [hfun]; exact continuous_apply (⟨y, hy⟩ : {z : TorusSite n // z ≠ 0})
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun x _ =>
    ((continuous_chordDist_comp M (hcoord x) (hcoord (x + stepX n))).pow 2).add
    ((continuous_chordDist_comp M (hcoord x) (hcoord (x + stepY n))).pow 2)))

/-- Swap matrix `S = [[0, -1], [1, 0]] ∈ SU(2)`. -/
private def su2Swap : (suNGroupRep 2 (le_refl 2)).G :=
  ⟨!![(0 : ℂ), -1; 1, 0], by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.det_fin_two]⟩

private lemma su2_entry_haar_norm_one_proof :
    haarL2Sq (suNGroupRep 2 (le_refl 2))
      (fun u : Fin 1 → (suNGroupRep 2 (le_refl 2)).G =>
        ((Real.sqrt 2 : ℝ) : ℂ) * ((u 0 : Matrix.specialUnitaryGroup (Fin 2) ℂ).1 0 0)) = 1 := by
  let M := suNGroupRep 2 (le_refl 2)
  let e0 : Fin M.repDim := ⟨0, M.repDim_pos⟩
  let e1 : Fin M.repDim := ⟨1, by show 1 < 2; norm_num⟩
  change ∫ u : Fin 1 → M.G,
      ‖((Real.sqrt 2 : ℝ) : ℂ) * (M.ρ (u 0) e0 e0)‖ ^ 2
      ∂(Measure.pi fun _ : Fin 1 => M.haarProb) = 1
  have hfun : (fun u : Fin 1 → M.G => ‖((Real.sqrt 2 : ℝ) : ℂ) * (M.ρ (u 0) e0 e0)‖ ^ 2) =
      fun u : Fin 1 → M.G => 2 * ‖M.ρ (u 0) e0 e0‖ ^ 2 := by
    funext u
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hfun]
  have hcont0 : Continuous (fun U : M.G => ‖M.ρ U e0 e0‖ ^ 2) :=
    (continuous_norm.comp ((continuous_apply e0).comp ((continuous_apply e0).comp M.ρ_continuous))).pow 2
  have hcont1 : Continuous (fun U : M.G => ‖M.ρ U e1 e0‖ ^ 2) :=
    (continuous_norm.comp ((continuous_apply e0).comp ((continuous_apply e1).comp M.ρ_continuous))).pow 2
  have hmp : MeasurePreserving (Function.eval (0 : Fin 1))
      (Measure.pi fun _ : Fin 1 => M.haarProb) M.haarProb :=
    measurePreserving_eval (fun _ : Fin 1 => M.haarProb) (0 : Fin 1)
  have hpull : (∫ u : Fin 1 → M.G, 2 * ‖M.ρ (u 0) e0 e0‖ ^ 2
      ∂(Measure.pi fun _ : Fin 1 => M.haarProb)) =
      ∫ U : M.G, 2 * ‖M.ρ U e0 e0‖ ^ 2 ∂M.haarProb := by
    have hmap := hmp.map_eq
    have hmeas : Measurable (fun U : M.G => 2 * ‖M.ρ U e0 e0‖ ^ 2) :=
      (continuous_const.mul hcont0).measurable
    have hEq : ∫ U : M.G, 2 * ‖M.ρ U e0 e0‖ ^ 2 ∂M.haarProb =
        ∫ U : M.G, 2 * ‖M.ρ U e0 e0‖ ^ 2
          ∂(Measure.map (Function.eval (0 : Fin 1)) (Measure.pi fun _ : Fin 1 => M.haarProb)) := by
      rw [hmap]
    rw [hEq, integral_map (measurable_pi_apply (0 : Fin 1)).aemeasurable hmeas.aestronglyMeasurable]
  rw [hpull, integral_const_mul]
  have hint0 : Integrable (fun U : M.G => ‖M.ρ U e0 e0‖ ^ 2) M.haarProb :=
    hcont0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint1 : Integrable (fun U : M.G => ‖M.ρ U e1 e0‖ ^ 2) M.haarProb :=
    hcont1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hswap_eq :
      ∫ U : M.G, ‖M.ρ U e0 e0‖ ^ 2 ∂M.haarProb =
      ∫ U : M.G, ‖M.ρ U e1 e0‖ ^ 2 ∂M.haarProb := by
    have hleft : Measure.map (su2Swap * ·) M.haarProb = M.haarProb :=
      map_mul_left_eq_self M.haarProb su2Swap
    have hEq : ∫ U : M.G, ‖M.ρ U e0 e0‖ ^ 2 ∂M.haarProb =
        ∫ U : M.G, ‖M.ρ U e0 e0‖ ^ 2 ∂(Measure.map (su2Swap * ·) M.haarProb) := by
      rw [hleft]
    rw [hEq, integral_map (continuous_const_mul su2Swap).measurable.aemeasurable
      hcont0.measurable.aestronglyMeasurable]
    congr 1; funext U
    have hmul : M.ρ (su2Swap * U) e0 e0 = -(M.ρ U e1 e0) := by
      change (su2Swap.1 * U.1) 0 0 = -(U.1 1 0)
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp [su2Swap]
    rw [hmul, norm_neg]
  have hsum : ∀ U : M.G, ‖M.ρ U e0 e0‖ ^ 2 + ‖M.ρ U e1 e0‖ ^ 2 = 1 := by
    intro U
    have hU : (M.ρ U)ᴴ * M.ρ U = 1 := M.ρ_unitary U
    have h00 : ((M.ρ U)ᴴ * M.ρ U) e0 e0 = 1 := by rw [hU]; simp
    change ((U.1)ᴴ * U.1) 0 0 = 1 at h00
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
    have hre := congrArg Complex.re h00
    change ‖U.1 0 0‖ ^ 2 + ‖U.1 1 0‖ ^ 2 = 1
    simp only [Complex.add_re, Complex.one_re, Matrix.conjTranspose_apply,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.sq_norm, Complex.normSq_apply] at hre ⊢
    linarith
  have htot :
      (∫ U : M.G, ‖M.ρ U e0 e0‖ ^ 2 ∂M.haarProb) +
      (∫ U : M.G, ‖M.ρ U e1 e0‖ ^ 2 ∂M.haarProb) = 1 := by
    rw [← integral_add hint0 hint1]
    simp_rw [hsum]
    simp
  linarith

/-- Proof of `PCMMassGap.nonvacuity_su2_physical_sanity`. -/
public theorem nonvacuity_su2_physical_sanity_proof : Nonempty SU2PhysicalSanityWitness := by
  refine ⟨{
    finVolZ_pos := fun β G_sub => finVolZ_pos_general _ G_sub
    finVolExpect_one := fun β G_sub => finVolExpect_one_general _ G_sub
    pinnedTorusZ_pos := fun β => pinnedTorusZ_pos_general _ 4 β
    su2_entry_haar_norm_one := su2_entry_haar_norm_one_proof
    su2_entry_noninvariant := by
      let gNeg : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
        ⟨-(1 : Matrix (Fin 2) (Fin 2) ℂ), by
          rw [Matrix.mem_specialUnitaryGroup_iff]
          exact ⟨by rw [Matrix.mem_unitaryGroup_iff']; simp,
            by rw [Matrix.det_neg, Matrix.det_one]; norm_num⟩⟩
      refine ⟨QuotientGroup.mk (gNeg, 1), fun _ => 1, ?_⟩
      change ((Real.sqrt 2 : ℝ) : ℂ) * ((gNeg * 1 * 1⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ).1 0 0) ≠
        ((Real.sqrt 2 : ℝ) : ℂ) * ((1 : Matrix.specialUnitaryGroup (Fin 2) ℂ).1 0 0)
      simp only [mul_one, inv_one]
      have hl : gNeg.1 0 0 = -1 := by simp [gNeg]
      have hr : ((1 : Matrix.specialUnitaryGroup (Fin 2) ℂ).1 0 0) = 1 := rfl
      rw [hl, hr]
      intro h
      have hre := congrArg Complex.re h
      simp only [mul_neg, mul_one, Complex.neg_re, Complex.ofReal_re] at hre
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      linarith
  }⟩

end PCMMassGap.Proofs
