-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.GroupObservationKernel
public import PCMMassGap.Proofs.TorusDrift
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 Matching Bridge: `torusZ = pinnedTorusZ`, Uniqueness, and Quartic Trace Formula

Bridge from the pinned torus of Section 4 (`PinnedTorusApplication.lean`) to the matching of layers:
1. `torusZ_eq_pinnedTorusZ`: exact equality `torusZ M n β = pinnedTorusZ M n β` on `(ℤ / nℤ)²`
   by product-measure splitting at the origin `0`, Fubini, left Haar invariance, and unitary
   chord invariance (`chordDist_mul_left`).
2. `torusZ_asymptotic_of_pinnedTorusSystem`: transfers `PT.A_is_inv_beta_coeff` directly to
   `Real.log (torusZ M n β)`.
3. `torusGreenData_unique`, `pinnedTorusSystem_A_val_unique`, and
   `pinnedTorusSystem_quarticTraceExpect_unique`: uniqueness of `T.G`, `c_gauss n`, `A_val n`,
   `quarticTraceExpect`, and `cRhoConst M PT.quarticTraceExpect` across all `PinnedTorusSystem M`.
4. `threePairingQuarticTrace`, `threePairingQuarticTrace_basis_invariant`, and
   `gaussian_quarticTrace_eq_threePairing`: explicit three-pairing quartic trace contraction on
   any orthonormal real Lie-algebra basis `T`, proved independent of basis choice and equal to
   the standard tangent Gaussian expectation `E[Re Tr(Z⁴)]`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Exact Equality `torusZ M n β = pinnedTorusZ M n β` -/

private lemma torusSqChordEnergy_mul_left (M : PCMGroupRep) {n : ℕ} [NeZero n]
    (g : M.G) (V : TorusConfig M n) :
    torusSqChordEnergy M (fun x => g * V x) = torusSqChordEnergy M V := by
  unfold torusSqChordEnergy torusEdgeChord
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [chordDist_mul_left, chordDist_mul_left]

private lemma torusBoltzmannWeight_mul_left (M : PCMGroupRep) (n : ℕ) [NeZero n]
    (β : ℝ) (g : M.G) (V : TorusConfig M n) :
    torusBoltzmannWeight M n β (fun x => g * V x) = torusBoltzmannWeight M n β V := by
  unfold torusBoltzmannWeight
  rw [torusSqChordEnergy_mul_left]

private lemma productHaar_map_mul_left (M : PCMGroupRep) (ι : Type*) [Fintype ι] (g : M.G) :
    Measure.map (fun (V : ι → M.G) (x : ι) => g * V x) (M.productHaar ι) = M.productHaar ι := by
  classical
  have hmeas_L : Measurable (fun (V : ι → M.G) (x : ι) => g * V x) :=
    Measurable.of_eval fun x => (measurable_const_mul g).comp (measurable_pi_apply x)
  have hmp : MeasurePreserving (fun (V : ι → M.G) (x : ι) => g * V x)
      (Measure.pi fun _ : ι => M.haarProb) (Measure.pi fun _ : ι => M.haarProb) := by
    refine ⟨hmeas_L, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hmeas_L (MeasurableSet.univ_pi hs)]
    have hpre : (fun (V : ι → M.G) (x : ι) => g * V x) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun x => (fun v : M.G => g * v) ⁻¹' s x) := by
      ext V; simp
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun x _ => ?_
    have hmap : Measure.map (fun v : M.G => g * v) M.haarProb = M.haarProb :=
      MeasureTheory.map_mul_left_eq_self M.haarProb g
    have h1 := congrArg (fun ν : Measure M.G => ν (s x)) hmap
    rw [Measure.map_apply (measurable_const_mul g) (hs x)] at h1
    exact h1
  exact hmp.map_eq

/-- Exact equality between the unpinned torus partition function `torusZ M n β` and the
origin-pinned torus partition function `pinnedTorusZ M n β` on `(ℤ / nℤ)²`, proved by
splitting off the origin site `0`, Fubini, left Haar invariance on `{x ≠ 0} → G`, and
unitary left-invariance of the chord energy (`§4`, Lemma 4.1). -/
public theorem torusZ_eq_pinnedTorusZ (M : PCMGroupRep) (n : ℕ) [NeZero n] (β : ℝ) :
    torusZ M n β = pinnedTorusZ M n β := by
  classical
  let P : TorusSite n → Prop := fun x => x = 0
  let e : TorusConfig M n ≃ᵐ
      (({x : TorusSite n // P x} → M.G) × ({x : TorusSite n // ¬P x} → M.G)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : TorusSite n => M.G) P
  have hmp : MeasurePreserving e (M.productHaar (TorusSite n))
      ((M.productHaar {x : TorusSite n // P x}).prod (M.productHaar {x : TorusSite n // ¬P x})) := by
    unfold PCMGroupRep.productHaar
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : TorusSite n => M.haarProb) P
  have hmp_symm : MeasurePreserving e.symm
      ((M.productHaar {x : TorusSite n // P x}).prod (M.productHaar {x : TorusSite n // ¬P x}))
      (M.productHaar (TorusSite n)) :=
    hmp.symm
  -- Continuity and integrability of `torusBoltzmannWeight` on compact `TorusConfig M n`
  have hcont_w : Continuous (torusBoltzmannWeight M n β) := by
    have hcont_frob : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => frobNormSq A) := by
      unfold frobNormSq frobInner
      have hct : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
        continuous_pi fun i => continuous_pi fun j =>
          continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
      have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
        unfold Matrix.trace Matrix.diag
        exact continuous_finsetSum _ fun i _ =>
          (continuous_apply i).comp (continuous_apply i)
      exact Complex.continuous_re.comp (htr.comp (hct.matrix_mul continuous_id))
    have hcont_cd : ∀ s : TorusSite n, ∀ x : TorusSite n,
        Continuous (fun V : TorusConfig M n => torusEdgeChord M V x s) := by
      intro s x
      unfold torusEdgeChord PCMGroupRep.chordDist
      exact Real.continuous_sqrt.comp (hcont_frob.comp
        ((M.ρ_continuous.comp (continuous_apply x)).sub
          (M.ρ_continuous.comp (continuous_apply (x + s)))))
    unfold torusBoltzmannWeight torusSqChordEnergy
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun x _ => ?_))
    exact ((hcont_cd (stepX n) x).pow 2).add ((hcont_cd (stepY n) x).pow 2)
  have hint_prod : Integrable (fun p => torusBoltzmannWeight M n β (e.symm p))
      ((M.productHaar {x : TorusSite n // P x}).prod (M.productHaar {x : TorusSite n // ¬P x})) := by
    have hint_orig : Integrable (torusBoltzmannWeight M n β) (M.productHaar (TorusSite n)) :=
      hcont_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact hmp_symm.integrable_comp_of_integrable hint_orig
  unfold torusZ
  rw [← hmp_symm.integral_comp' (g := torusBoltzmannWeight M n β)]
  rw [MeasureTheory.integral_prod _ hint_prod]
  -- Evaluate the inner integral for each fixed `p₀ : {x // x = 0} → M.G`
  have hinner : ∀ p₀ : {x : TorusSite n // P x} → M.G,
      ∫ V' : {x : TorusSite n // ¬P x} → M.G,
        torusBoltzmannWeight M n β (e.symm (p₀, V'))
        ∂(M.productHaar {x : TorusSite n // ¬P x}) = pinnedTorusZ M n β := by
    intro p₀
    let g₀ : M.G := p₀ ⟨0, rfl⟩
    let Lmul : ({x : TorusSite n // ¬P x} → M.G) → ({x : TorusSite n // ¬P x} → M.G) :=
      fun V' x => g₀ * V' x
    have hLmul_mp : MeasurePreserving Lmul
        (M.productHaar {x : TorusSite n // ¬P x}) (M.productHaar {x : TorusSite n // ¬P x}) :=
      ⟨Measurable.of_eval fun x => (measurable_const_mul g₀).comp (measurable_pi_apply x),
        productHaar_map_mul_left M {x : TorusSite n // ¬P x} g₀⟩
    have hLmul_me : MeasurableEmbedding Lmul := by
      let Linv : ({x : TorusSite n // ¬P x} → M.G) → ({x : TorusSite n // ¬P x} → M.G) :=
        fun V' x => g₀⁻¹ * V' x
      let eqv : ({x : TorusSite n // ¬P x} → M.G) ≃ᵐ ({x : TorusSite n // ¬P x} → M.G) :=
        { toFun := Lmul
          invFun := Linv
          left_inv := fun V' => funext fun x => by simp [Lmul, Linv]
          right_inv := fun V' => funext fun x => by simp [Lmul, Linv]
          measurable_toFun :=
            Measurable.of_eval fun x => (measurable_const_mul g₀).comp (measurable_pi_apply x)
          measurable_invFun :=
            Measurable.of_eval fun x => (measurable_const_mul g₀⁻¹).comp (measurable_pi_apply x) }
      exact eqv.measurableEmbedding
    rw [← hLmul_mp.integral_comp hLmul_me
      (fun V' => torusBoltzmannWeight M n β (e.symm (p₀, V')))]
    unfold pinnedTorusZ
    refine integral_congr_ae (Filter.Eventually.of_forall fun V' => ?_)
    have hcfg : e.symm (p₀, Lmul V') =
        fun x => g₀ * (if hx : x = 0 then (1 : M.G) else V' ⟨x, hx⟩) := by
      funext x
      by_cases hx : x = 0
      · subst hx
        simp [e, g₀, P]
      · have hPx : ¬P x := hx
        simp only [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hPx, ↓reduceDIte, hx, Lmul]
    dsimp only
    rw [hcfg, torusBoltzmannWeight_mul_left]
  simp_rw [hinner]
  have : IsProbabilityMeasure (M.productHaar {x : TorusSite n // P x}) := by
    unfold PCMGroupRep.productHaar; infer_instance
  simp

/-- Direct asymptotic expansion of `Real.log (torusZ M n β)` inherited from any
`PinnedTorusSystem M` via `torusZ_eq_pinnedTorusZ`. -/
public theorem torusZ_asymptotic_of_pinnedTorusSystem (M : PCMGroupRep)
    (PT : PinnedTorusSystem M) (n : ℕ) [NeZero n] (hn : 4 ≤ n) :
    ∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
      |β * (Real.log (torusZ M n β) -
          (PT.c_gauss n - ((M.dim : ℝ) * ((n : ℝ) ^ 2 - 1) / 2) * Real.log β)) - PT.A_val n| < ε := by
  intro ε hε
  simpa only [torusZ_eq_pinnedTorusZ M n] using PT.A_is_inv_beta_coeff n hn ε hε

/-! ### 2. Uniqueness of `TorusGreenData` and `PinnedTorusSystem` Invariants -/

private lemma torus_sum_shift_b {n : ℕ} [NeZero n] (f : TorusSite n → ℝ) (s : TorusSite n) :
    ∑ x : TorusSite n, f (x + s) = ∑ x : TorusSite n, f x :=
  Equiv.sum_comp (Equiv.addRight s) f

private lemma torus_dirichlet_edge_b {n : ℕ} [NeZero n] (f : TorusSite n → ℝ) (s : TorusSite n) :
    ∑ x : TorusSite n, (f (x + s) - f x) ^ 2 =
      ∑ x : TorusSite n, f x * (2 * f x - f (x + s) - f (x - s)) := by
  have hsq : ∑ x : TorusSite n, (f (x + s) - f x) ^ 2 =
      (∑ x : TorusSite n, f (x + s) ^ 2) - 2 * (∑ x : TorusSite n, f (x + s) * f x) +
      ∑ x : TorusSite n, f x ^ 2 := by
    have hpt : ∀ x : TorusSite n, (f (x + s) - f x) ^ 2 =
        f (x + s) ^ 2 - 2 * (f (x + s) * f x) + f x ^ 2 := fun x => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hshift1 : ∑ x : TorusSite n, f (x + s) ^ 2 = ∑ x : TorusSite n, f x ^ 2 :=
    torus_sum_shift_b (fun x => f x ^ 2) s
  have hshift2 : ∑ x : TorusSite n, f (x + s) * f x = ∑ x : TorusSite n, f x * f (x - s) := by
    have h := torus_sum_shift_b (fun y => f y * f (y - s)) s
    simpa [add_sub_cancel_right] using h
  have hshift3 : ∑ x : TorusSite n, f (x + s) * f x = ∑ x : TorusSite n, f x * f (x + s) := by
    congr 1; ext x; ring
  have hrhs : ∑ x : TorusSite n, f x * (2 * f x - f (x + s) - f (x - s)) =
      2 * (∑ x : TorusSite n, f x ^ 2) - (∑ x : TorusSite n, f x * f (x + s)) -
      ∑ x : TorusSite n, f x * f (x - s) := by
    have hpt : ∀ x : TorusSite n,
        f x * (2 * f x - f (x + s) - f (x - s)) =
        2 * f x ^ 2 - f x * f (x + s) - f x * f (x - s) := fun x => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsq, hshift1, hrhs]
  linarith [hshift2, hshift3]

/-- Uniqueness of the mean-zero discrete torus Green function `TorusGreenData n` on `(ℤ / nℤ)²`. -/
public theorem torusGreenData_unique {n : ℕ} [NeZero n] (T₁ T₂ : TorusGreenData n) :
    T₁.G = T₂.G := by
  let f : TorusSite n → ℝ := fun x => T₁.G x - T₂.G x
  have hlap : ∀ x : TorusSite n, discreteLaplacian f x = 0 := by
    intro x
    have h1 := T₁.poisson x
    have h2 := T₂.poisson x
    unfold discreteLaplacian at h1 h2 ⊢
    dsimp only [f]
    linarith
  have hdir : ∑ x : TorusSite n, ((f (x + stepX n) - f x) ^ 2 + (f (x + stepY n) - f x) ^ 2) = 0 := by
    rw [Finset.sum_add_distrib, torus_dirichlet_edge_b f (stepX n),
      torus_dirichlet_edge_b f (stepY n), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hpt : f x * (2 * f x - f (x + stepX n) - f (x - stepX n)) +
        f x * (2 * f x - f (x + stepY n) - f (x - stepY n)) = f x * discreteLaplacian f x := by
      unfold discreteLaplacian; ring
    rw [hpt, hlap x, mul_zero]
  have hstep : ∀ x : TorusSite n, f (x + stepX n) = f x ∧ f (x + stepY n) = f x := by
    intro x
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
      add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hdir x (Finset.mem_univ x)
    have hx : (f (x + stepX n) - f x) ^ 2 = 0 := by
      nlinarith [sq_nonneg (f (x + stepX n) - f x), sq_nonneg (f (x + stepY n) - f x)]
    have hy : (f (x + stepY n) - f x) ^ 2 = 0 := by
      nlinarith [sq_nonneg (f (x + stepX n) - f x), sq_nonneg (f (x + stepY n) - f x)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hx), sub_eq_zero.mp (sq_eq_zero_iff.mp hy)⟩
  have hrow : ∀ a : ℕ, f ((a : ZMod n), 0) = f 0 := by
    intro a
    induction a with
    | zero =>
      have hz : (((0 : ℕ) : ZMod n), (0 : ZMod n)) = (0 : TorusSite n) := by ext <;> simp
      rw [hz]
    | succ a ih =>
      have h1 := (hstep ((a : ZMod n), 0)).1
      have hc : ((a : ZMod n), (0 : ZMod n)) + stepX n = (((a + 1 : ℕ) : ZMod n), 0) := by
        ext <;> simp [stepX]
      rw [hc] at h1
      rw [h1, ih]
  have hcol : ∀ (a : ZMod n) (b : ℕ), f (a, (b : ZMod n)) = f (a, 0) := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
      have h2 := (hstep (a, (b : ZMod n))).2
      have hc : (a, (b : ZMod n)) + stepY n = (a, ((b + 1 : ℕ) : ZMod n)) := by
        ext <;> simp [stepY]
      rw [hc] at h2
      rw [h2, ih]
  have hconst : ∀ x : TorusSite n, f x = f 0 := by
    intro ⟨x1, x2⟩
    have hx1 : (x1.val : ZMod n) = x1 := ZMod.natCast_zmod_val x1
    have hx2 : (x2.val : ZMod n) = x2 := ZMod.natCast_zmod_val x2
    rw [← hx2, hcol x1 x2.val, ← hx1, hrow x1.val]
  have hmean : ∑ x : TorusSite n, f x = 0 := by
    simp only [f, Finset.sum_sub_distrib, T₁.mean_zero, T₂.mean_zero, sub_self]
  have hf0 : f 0 = 0 := by
    simp_rw [hconst] at hmean
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hmean
    have hcard : (0 : ℝ) < (Fintype.card (TorusSite n) : ℝ) := by
      simp only [TorusSite, Fintype.card_prod, ZMod.card, Nat.cast_mul]
      have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (NeZero.pos n)
      positivity
    exact (mul_eq_zero.mp hmean).resolve_left hcard.ne'
  funext x
  exact sub_eq_zero.mp (by change f x = 0; rw [hconst x, hf0])

/-- Uniqueness of `c_gauss n` and `A_val n` across all `PinnedTorusSystem M` (since both are
uniquely determined by the `β → ∞` asymptotic expansion of `Real.log (pinnedTorusZ M n β)`). -/
public theorem pinnedTorusSystem_A_val_unique (M : PCMGroupRep)
    (PT₁ PT₂ : PinnedTorusSystem M) (n : ℕ) [NeZero n] (hn : 4 ≤ n) :
    PT₁.c_gauss n = PT₂.c_gauss n ∧ PT₁.A_val n = PT₂.A_val n := by
  have hc : PT₁.c_gauss n = PT₂.c_gauss n := by
    by_contra hne
    have hpos : 0 < |PT₁.c_gauss n - PT₂.c_gauss n| := abs_pos.mpr (sub_ne_zero.mpr hne)
    rcases PT₁.A_is_inv_beta_coeff n hn 1 zero_lt_one with ⟨β₁, hβ₁, hb1⟩
    rcases PT₂.A_is_inv_beta_coeff n hn 1 zero_lt_one with ⟨β₂, hβ₂, hb2⟩
    let β : ℝ := max (max β₁ β₂) ((|PT₁.A_val n - PT₂.A_val n| + 3) / |PT₁.c_gauss n - PT₂.c_gauss n|)
    have hβ_pos : 0 < β := lt_of_lt_of_le hβ₁ ((le_max_left _ _).trans (le_max_left _ _))
    have h1 := hb1 β ((le_max_left _ _).trans (le_max_left _ _))
    have h2 := hb2 β ((le_max_right _ _).trans (le_max_left _ _))
    have hdiff :
        β * (PT₂.c_gauss n - PT₁.c_gauss n) - (PT₁.A_val n - PT₂.A_val n) =
        (β * (Real.log (pinnedTorusZ M n β) -
            (PT₁.c_gauss n - ((M.dim : ℝ) * ((n : ℝ) ^ 2 - 1) / 2) * Real.log β)) - PT₁.A_val n) -
        (β * (Real.log (pinnedTorusZ M n β) -
            (PT₂.c_gauss n - ((M.dim : ℝ) * ((n : ℝ) ^ 2 - 1) / 2) * Real.log β)) - PT₂.A_val n) := by
      ring
    have htri : |β * (PT₂.c_gauss n - PT₁.c_gauss n) - (PT₁.A_val n - PT₂.A_val n)| < 2 := by
      rw [hdiff]
      have := abs_sub
        (β * (Real.log (pinnedTorusZ M n β) -
            (PT₁.c_gauss n - ((M.dim : ℝ) * ((n : ℝ) ^ 2 - 1) / 2) * Real.log β)) - PT₁.A_val n)
        (β * (Real.log (pinnedTorusZ M n β) -
            (PT₂.c_gauss n - ((M.dim : ℝ) * ((n : ℝ) ^ 2 - 1) / 2) * Real.log β)) - PT₂.A_val n)
      linarith
    have hlow : β * |PT₁.c_gauss n - PT₂.c_gauss n| ≤
        |β * (PT₂.c_gauss n - PT₁.c_gauss n) - (PT₁.A_val n - PT₂.A_val n)| +
          |PT₁.A_val n - PT₂.A_val n| := by
      have hsub := abs_sub_abs_le_abs_sub (β * (PT₂.c_gauss n - PT₁.c_gauss n))
        (PT₁.A_val n - PT₂.A_val n)
      rw [abs_mul, abs_of_pos hβ_pos, abs_sub_comm (PT₂.c_gauss n)] at hsub
      linarith
    have hβ_ge : (|PT₁.A_val n - PT₂.A_val n| + 3) / |PT₁.c_gauss n - PT₂.c_gauss n| ≤ β :=
      le_max_right _ _
    have hmul : |PT₁.A_val n - PT₂.A_val n| + 3 ≤ β * |PT₁.c_gauss n - PT₂.c_gauss n| := by
      rwa [div_le_iff₀ hpos] at hβ_ge
    linarith
  refine ⟨hc, ?_⟩
  by_contra hne
  have hpos : 0 < |PT₁.A_val n - PT₂.A_val n| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let ε : ℝ := |PT₁.A_val n - PT₂.A_val n| / 3
  have hε : 0 < ε := by positivity
  rcases PT₁.A_is_inv_beta_coeff n hn ε hε with ⟨β₁, _, hb1⟩
  rcases PT₂.A_is_inv_beta_coeff n hn ε hε with ⟨β₂, _, hb2⟩
  let β : ℝ := max β₁ β₂
  have h1 := hb1 β (le_max_left _ _)
  have h2 := hb2 β (le_max_right _ _)
  rw [hc] at h1
  have hdiff : PT₂.A_val n - PT₁.A_val n =
      (β * (Real.log (pinnedTorusZ M n β) -
          (PT₂.c_gauss n - ((M.dim : ℝ) * ((n : ℝ) ^ 2 - 1) / 2) * Real.log β)) - PT₁.A_val n) -
      (β * (Real.log (pinnedTorusZ M n β) -
          (PT₂.c_gauss n - ((M.dim : ℝ) * ((n : ℝ) ^ 2 - 1) / 2) * Real.log β)) - PT₂.A_val n) := by
    ring
  have habs : |PT₁.A_val n - PT₂.A_val n| < 2 * ε := by
    rw [abs_sub_comm, hdiff]
    have := abs_sub
      (β * (Real.log (pinnedTorusZ M n β) -
          (PT₂.c_gauss n - ((M.dim : ℝ) * ((n : ℝ) ^ 2 - 1) / 2) * Real.log β)) - PT₁.A_val n)
      (β * (Real.log (pinnedTorusZ M n β) -
          (PT₂.c_gauss n - ((M.dim : ℝ) * ((n : ℝ) ^ 2 - 1) / 2) * Real.log β)) - PT₂.A_val n)
    linarith
  dsimp only [ε] at habs
  linarith

/-- Uniqueness of `PT.quarticTraceExpect` and `cRhoConst M PT.quarticTraceExpect` across ALL
`PinnedTorusSystem M`. -/
public theorem pinnedTorusSystem_quarticTraceExpect_unique (M : PCMGroupRep)
    (PT₁ PT₂ : PinnedTorusSystem M) :
    PT₁.quarticTraceExpect = PT₂.quarticTraceExpect ∧
      cRhoConst M PT₁.quarticTraceExpect = cRhoConst M PT₂.quarticTraceExpect := by
  have : NeZero (4 : ℕ) := ⟨by decide⟩
  have h4 : (4 : ℕ) ≤ 4 := le_rfl
  have hA := (pinnedTorusSystem_A_val_unique M PT₁ PT₂ 4 h4).2
  have hG : (PT₁.T_green 4 h4).G 0 = (PT₂.T_green 4 h4).G 0 :=
    congrFun (torusGreenData_unique (PT₁.T_green 4 h4) (PT₂.T_green 4 h4)) 0
  have h1 := PCMMassGap.Proofs.lemma_4_1_pinned_torus_proof M PT₁ 4 h4
  have h2 := PCMMassGap.Proofs.lemma_4_1_pinned_torus_proof M PT₂ 4 h4
  have hfac : ((4 : ℕ) : ℝ) ^ 2 * (torusRN 4) ^ 2 ≠ 0 := by
    unfold torusRN; norm_num
  have hcRho : cRhoConst M PT₁.quarticTraceExpect = cRhoConst M PT₂.quarticTraceExpect := by
    have hsub : (cRhoConst M PT₁.quarticTraceExpect - cRhoConst M PT₂.quarticTraceExpect) *
        (((4 : ℕ) : ℝ) ^ 2 * (torusRN 4) ^ 2) = 0 := by
      have hdiff : PT₁.A_val 4 - PT₂.A_val 4 =
          (cRhoConst M PT₁.quarticTraceExpect - cRhoConst M PT₂.quarticTraceExpect) *
            (((4 : ℕ) : ℝ) ^ 2 * (torusRN 4) ^ 2) := by
        rw [h1, h2, hG]; ring
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hfac)
  refine ⟨?_, hcRho⟩
  unfold cRhoConst at hcRho
  linarith

/-! ### 3. Explicit Three-Pairing Quartic Trace Formula & Basis Invariance -/

/-- Explicit three-pairing quartic trace contraction on an orthonormal real Lie-algebra basis `T`:
`∑_{a,b,c,d} (δ_{ab} δ_{cd} + δ_{ac} δ_{bd} + δ_{ad} δ_{bc}) Re Tr(T_a T_b T_c T_d)` (`§4`, Lemma 4.1). -/
noncomputable def threePairingQuarticTrace (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ℝ :=
  ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
    ((if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
     (if a = c then 1 else 0) * (if b = d then 1 else 0) +
     (if a = d then 1 else 0) * (if b = c then 1 else 0)) *
      ((T a * T b * T c * T d).trace).re

private lemma frobInner_add_left_b {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  unfold frobInner
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

private lemma frobInner_add_right_b {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  unfold frobInner
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

private lemma frobInner_smul_left_b {N : ℕ} (r : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner ((r : ℂ) • A) B = r * frobInner A B := by
  unfold frobInner
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma frobInner_smul_right_b {N : ℕ} (r : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A ((r : ℂ) • B) = r * frobInner A B := by
  unfold frobInner
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma frobInner_sum_left_b {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (∑ i ∈ s, f i) B = ∑ i ∈ s, frobInner (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold frobInner; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_left_b, ih]

private lemma frobInner_sum_right_b {N : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin N) (Fin N) ℂ) (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (∑ i ∈ s, f i) = ∑ i ∈ s, frobInner A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold frobInner; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_right_b, ih]

private lemma span_expand_orthonormal_b {N d : ℕ}
    (T : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : X ∈ Submodule.span ℝ (Set.range T)) :
    X = ∑ a : Fin d, (frobInner (T a) X : ℂ) • T a := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨a, rfl⟩
    symm
    rw [Finset.sum_eq_single a]
    · rw [horth a a]; simp
    · intro b _ hba; rw [horth b a]; simp [hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · symm
    refine Finset.sum_eq_zero fun a _ => ?_
    have hz : frobInner (T a) 0 = 0 := by unfold frobInner; simp
    rw [hz]; simp
  · intro x y _ _ ihx ihy
    conv_lhs => rw [ihx, ihy]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frobInner_add_right_b, Complex.ofReal_add, add_smul]
  · intro r x _ ihx
    conv_lhs => rw [ihx]
    change (r : ℂ) • ∑ a : Fin d, (frobInner (T a) x : ℂ) • T a =
      ∑ a : Fin d, (frobInner (T a) ((r : ℂ) • x) : ℂ) • T a
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frobInner_smul_right_b, Complex.ofReal_mul, smul_smul]

/-- Basis invariance of `threePairingQuarticTrace`: any two orthonormal real bases `T, T'`
spanning the same Lie algebra `𝔤` give the exact same value of `threePairingQuarticTrace`. -/
public theorem threePairingQuarticTrace_basis_invariant (M : PCMGroupRep)
    (T T' : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (horth' : ∀ a b, frobInner (T' a) (T' b) = if a = b then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range T) = Submodule.span ℝ (Set.range T')) :
    threePairingQuarticTrace M T' = threePairingQuarticTrace M T := by
  let O : Fin M.dim → Fin M.dim → ℝ := fun a i => frobInner (T a) (T' i)
  have hT'_exp : ∀ i, T' i = ∑ a : Fin M.dim, (O a i : ℂ) • T a := fun i =>
    span_expand_orthonormal_b T horth (T' i) (by rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩)
  have hT_exp : ∀ a, T a = ∑ i : Fin M.dim, (frobInner (T' i) (T a) : ℂ) • T' i := fun a =>
    span_expand_orthonormal_b T' horth' (T a) (by rw [← hspan]; exact Submodule.subset_span ⟨a, rfl⟩)
  have hO_symm : ∀ a i, frobInner (T' i) (T a) = O a i := by
    intro a i
    unfold O frobInner
    have h : ((T' i)ᴴ * T a).trace = star ((T a)ᴴ * T' i).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [h, Complex.star_def, Complex.conj_re]
  have hO_orth : ∀ a b : Fin M.dim, ∑ i : Fin M.dim, O a i * O b i = if a = b then 1 else 0 := by
    intro a b
    have h1 := horth a b
    rw [hT_exp b, frobInner_sum_right_b] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frobInner_smul_right_b, hO_symm b i, mul_comm]
  -- Simplify `threePairingQuarticTrace` into its 3 explicit double-sum pieces
  have hsplit : ∀ U : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      threePairingQuarticTrace M U =
        (∑ i : Fin M.dim, ∑ j : Fin M.dim, ((U i * U i * U j * U j).trace).re) +
        (∑ i : Fin M.dim, ∑ j : Fin M.dim, ((U i * U j * U i * U j).trace).re) +
        (∑ i : Fin M.dim, ∑ j : Fin M.dim, ((U i * U j * U j * U i).trace).re) := by
    intro U
    unfold threePairingQuarticTrace
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single c]
          · simp
          · intro d _ hdc; simp [Ne.symm hdc]
          · intro hc; exact absurd (Finset.mem_univ c) hc
        · intro b _ hba
          refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
          simp [Ne.symm hba]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro d _ hdb; simp [Ne.symm hdb]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro c _ hca
          refine Finset.sum_eq_zero fun d _ => ?_
          simp [Ne.symm hca]
        · intro ha; exact absurd (Finset.mem_univ a) ha
    · refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro d _ hda; simp [Ne.symm hda]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro c _ hcb
        refine Finset.sum_eq_zero fun d _ => ?_
        simp [Ne.symm hcb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
  -- Helper: real scalar pullout on 4-fold matrix product trace (preserving `a, b, c, d` order)
  have htr4_gen : ∀ (f₁ f₂ f₃ f₄ : Fin M.dim → ℝ),
      (((∑ a : Fin M.dim, (f₁ a : ℂ) • T a) * (∑ b : Fin M.dim, (f₂ b : ℂ) • T b) *
        (∑ c : Fin M.dim, (f₃ c : ℂ) • T c) * (∑ d : Fin M.dim, (f₄ d : ℂ) • T d)).trace).re =
        ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
          f₁ a * f₂ b * f₃ c * f₄ d * ((T a * T b * T c * T d).trace).re := by
    intro f₁ f₂ f₃ f₄
    have hmul4 :
        (∑ a : Fin M.dim, (f₁ a : ℂ) • T a) * (∑ b : Fin M.dim, (f₂ b : ℂ) • T b) *
        (∑ c : Fin M.dim, (f₃ c : ℂ) • T c) * (∑ d : Fin M.dim, (f₄ d : ℂ) • T d) =
        ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
          (((f₁ a * f₂ b * f₃ c * f₄ d : ℝ) : ℂ)) • (T a * T b * T c * T d) := by
      have step1 : (∑ a : Fin M.dim, (f₁ a : ℂ) • T a) * (∑ b : Fin M.dim, (f₂ b : ℂ) • T b) =
          ∑ a, ∑ b, ((f₁ a : ℂ) * (f₂ b : ℂ)) • (T a * T b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have step2 : (∑ a, ∑ b, ((f₁ a : ℂ) * (f₂ b : ℂ)) • (T a * T b)) *
          (∑ c : Fin M.dim, (f₃ c : ℂ) • T c) =
          ∑ a, ∑ b, ∑ c, ((f₁ a : ℂ) * (f₂ b : ℂ) * (f₃ c : ℂ)) • (T a * T b * T c) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [step1, step2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1; push_cast; ring
    rw [hmul4]
    simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have htr4 : ∀ (i j k l : Fin M.dim),
      ((T' i * T' j * T' k * T' l).trace).re =
        ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
          O a i * O b j * O c k * O d l * ((T a * T b * T c * T d).trace).re := fun i j k l => by
    rw [hT'_exp i, hT'_exp j, hT'_exp k, hT'_exp l]
    exact htr4_gen (fun a => O a i) (fun b => O b j) (fun c => O c k) (fun d => O d l)
  -- Helper: pull a single outer sum inside 4 inner sums
  have hswap1_4 : ∀ (F : Fin M.dim → Fin M.dim → Fin M.dim → Fin M.dim → Fin M.dim → ℝ),
      ∑ i, ∑ a, ∑ b, ∑ c, ∑ d, F i a b c d = ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, F i a b c d := by
    intro F
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
  have hswap2_4 : ∀ (F : Fin M.dim → Fin M.dim → Fin M.dim → Fin M.dim → Fin M.dim → Fin M.dim → ℝ),
      ∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ d, F i j a b c d =
        ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, F i j a b c d := by
    intro F
    calc ∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ d, F i j a b c d
        = ∑ i, ∑ a, ∑ b, ∑ c, ∑ d, ∑ j, F i j a b c d :=
          Finset.sum_congr rfl fun i _ => hswap1_4 (fun j a b c d => F i j a b c d)
      _ = ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, F i j a b c d :=
          hswap1_4 (fun i a b c d => ∑ j, F i j a b c d)
  rw [hsplit T', hsplit T]
  have hpiece1 :
      ∑ i : Fin M.dim, ∑ j : Fin M.dim, ((T' i * T' i * T' j * T' j).trace).re =
        ∑ a : Fin M.dim, ∑ c : Fin M.dim, ((T a * T a * T c * T c).trace).re := by
    simp_rw [htr4]
    rw [hswap2_4]
    have hfac : ∀ a b c d : Fin M.dim,
        ∑ i, ∑ j, O a i * O b i * O c j * O d j * ((T a * T b * T c * T d).trace).re =
          (∑ i, O a i * O b i) * (∑ j, O c j * O d j) * ((T a * T b * T c * T d).trace).re := by
      intro a b c d
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hfac, hO_orth]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single c]
      · simp
      · intro d _ hdc; simp [Ne.symm hdc]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    · intro b _ hba
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
      simp [Ne.symm hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hpiece2 :
      ∑ i : Fin M.dim, ∑ j : Fin M.dim, ((T' i * T' j * T' i * T' j).trace).re =
        ∑ a : Fin M.dim, ∑ b : Fin M.dim, ((T a * T b * T a * T b).trace).re := by
    simp_rw [htr4]
    rw [hswap2_4]
    have hfac : ∀ a b c d : Fin M.dim,
        ∑ i, ∑ j, O a i * O b j * O c i * O d j * ((T a * T b * T c * T d).trace).re =
          (∑ i, O a i * O c i) * (∑ j, O b j * O d j) * ((T a * T b * T c * T d).trace).re := by
      intro a b c d
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hfac, hO_orth]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro d _ hdb; simp [Ne.symm hdb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro c _ hca
      refine Finset.sum_eq_zero fun d _ => ?_
      simp [Ne.symm hca]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hpiece3 :
      ∑ i : Fin M.dim, ∑ j : Fin M.dim, ((T' i * T' j * T' j * T' i).trace).re =
        ∑ a : Fin M.dim, ∑ b : Fin M.dim, ((T a * T b * T b * T a).trace).re := by
    simp_rw [htr4]
    rw [hswap2_4]
    have hfac : ∀ a b c d : Fin M.dim,
        ∑ i, ∑ j, O a i * O b j * O c j * O d i * ((T a * T b * T c * T d).trace).re =
          (∑ i, O a i * O d i) * (∑ j, O b j * O c j) * ((T a * T b * T c * T d).trace).re := by
      intro a b c d
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hfac, hO_orth]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro d _ hda; simp [Ne.symm hda]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro c _ hcb
      refine Finset.sum_eq_zero fun d _ => ?_
      simp [Ne.symm hcb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  rw [hpiece1, hpiece2, hpiece3]

/-- Exact Gaussian identification: for any standard centered tangent Gaussian vector
`Z(ω) = ∑ a, Z_a(ω) • T_a` satisfying the Isserlis 4th-moment identity,
`E[Re Tr(Z⁴)] = threePairingQuarticTrace M T`. -/
public theorem gaussian_quarticTrace_eq_threePairing (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Fin M.dim → Ω → ℝ)
    (hZ_int4 : ∀ a b c d : Fin M.dim,
      Integrable (fun ω => Z a ω * Z b ω * Z c ω * Z d ω) P)
    (hZ_m4 : ∀ a b c d : Fin M.dim,
      ∫ ω, Z a ω * Z b ω * Z c ω * Z d ω ∂P =
        (if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
        (if a = c then 1 else 0) * (if b = d then 1 else 0) +
        (if a = d then 1 else 0) * (if b = c then 1 else 0)) :
    ∫ ω, (((∑ a : Fin M.dim, (Z a ω : ℂ) • T a) ^ 4).trace).re ∂P =
      threePairingQuarticTrace M T := by
  have hexpand : ∀ ω : Ω,
      (((∑ a : Fin M.dim, (Z a ω : ℂ) • T a) ^ 4).trace).re =
        ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
          (Z a ω * Z b ω * Z c ω * Z d ω) * ((T a * T b * T c * T d).trace).re := by
    intro ω
    have hpow : (∑ a : Fin M.dim, (Z a ω : ℂ) • T a) ^ 4 =
        ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
          (((Z a ω * Z b ω * Z c ω * Z d ω : ℝ) : ℂ)) • (T a * T b * T c * T d) := by
      have h4 : (∑ a : Fin M.dim, (Z a ω : ℂ) • T a) ^ 4 =
          (∑ a, (Z a ω : ℂ) • T a) * (∑ b, (Z b ω : ℂ) • T b) *
          (∑ c, (Z c ω : ℂ) • T c) * (∑ d, (Z d ω : ℂ) • T d) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      have step1 : (∑ a : Fin M.dim, (Z a ω : ℂ) • T a) * (∑ b : Fin M.dim, (Z b ω : ℂ) • T b) =
          ∑ a, ∑ b, ((Z a ω : ℂ) * (Z b ω : ℂ)) • (T a * T b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have step2 : (∑ a, ∑ b, ((Z a ω : ℂ) * (Z b ω : ℂ)) • (T a * T b)) *
          (∑ c : Fin M.dim, (Z c ω : ℂ) • T c) =
          ∑ a, ∑ b, ∑ c, ((Z a ω : ℂ) * (Z b ω : ℂ) * (Z c ω : ℂ)) • (T a * T b * T c) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [h4, step1, step2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1; push_cast; ring
    rw [hpow]
    simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [hexpand]
  have hint_d : ∀ a b c : Fin M.dim, ∀ d ∈ (Finset.univ : Finset (Fin M.dim)),
      Integrable (fun ω => (Z a ω * Z b ω * Z c ω * Z d ω) * ((T a * T b * T c * T d).trace).re) P :=
    fun a b c d _ => (hZ_int4 a b c d).mul_const _
  have hint_c : ∀ a b : Fin M.dim, ∀ c ∈ (Finset.univ : Finset (Fin M.dim)),
      Integrable (fun ω => ∑ d : Fin M.dim,
        (Z a ω * Z b ω * Z c ω * Z d ω) * ((T a * T b * T c * T d).trace).re) P :=
    fun a b c _ => integrable_finsetSum _ (hint_d a b c)
  have hint_b : ∀ a : Fin M.dim, ∀ b ∈ (Finset.univ : Finset (Fin M.dim)),
      Integrable (fun ω => ∑ c : Fin M.dim, ∑ d : Fin M.dim,
        (Z a ω * Z b ω * Z c ω * Z d ω) * ((T a * T b * T c * T d).trace).re) P :=
    fun a b _ => integrable_finsetSum _ (hint_c a b)
  have hint_a : ∀ a ∈ (Finset.univ : Finset (Fin M.dim)),
      Integrable (fun ω => ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
        (Z a ω * Z b ω * Z c ω * Z d ω) * ((T a * T b * T c * T d).trace).re) P :=
    fun a _ => integrable_finsetSum _ (hint_b a)
  rw [integral_finsetSum _ hint_a]
  unfold threePairingQuarticTrace
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (hint_b a)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ (hint_c a b)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ (hint_d a b c)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_mul_const, hZ_m4 a b c d]

end PCMMassGap
