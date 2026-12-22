-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasOldDirect30B
public import PCMMassGap.Proofs.SectionThreeGasOldLabel30B
import Mathlib

/-!
# Section 3, the gas of one step: the integrated old error of one winding label

`v1.tex` lines 1118-1122 and 1230-1254, `[SharpO4, Lemma 5.5]`.

* `oldw_long`: a winding label has a load `s` with `200 s > L`, so its price is `C`, without a factor `1 / L³`.
* `oldw_guard`: if the Gaussian field is at most `c p` on the support, all cutoffs are one, and `old_direct` bounds the
  derivatives by the norm of the label times `(1 + s) ^ 64`.
* `oldw_env`: for every field the envelope of `env_old` holds, with a power of `R`.
* `old_label_W`: the second case is paid by the second moment of the field, which gives a factor `1 / p²`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology ContDiff
open MeasureTheory Classical Filter

/-! ### 1. Calculus -/

/-- The mixed derivative is at most the norm of the derivative. -/
lemma oldw_apply_le {r : ℕ} (F : (Fin r → ℝ) → ℝ) (x : Fin r → ℝ) :
    |iteratedFDeriv ℝ r F x (fun i => Pi.single i 1)| ≤ ‖iteratedFDeriv ℝ r F x‖ := by
  have hop := (iteratedFDeriv ℝ r F x).le_opNorm (fun i => Pi.single i 1)
  have hone : ∏ i : Fin r, ‖(Pi.single i (1 : ℝ) : Fin r → ℝ)‖ = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Pi.norm_single]; simp
  rwa [hone, mul_one, Real.norm_eq_abs] at hop

/-- Composition with `exp(-a) - 1`. The derivatives may be larger than the value by the factor `Q`. -/
lemma oldw_exp_sm {Q : ℝ} (hQ : 1 ≤ Q) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℕ) (h : (Fin r → ℝ) → ℝ) (x : Fin r → ℝ) (N : ℝ),
    0 < N → N ≤ 1 → OldSm h x (Q * N) → ‖h x‖ ≤ N → OldSm (fun y => Real.exp (-h y) - 1) x (C * N) := by
  have hΨ : ContDiff ℝ 8 fun a : ℝ => Real.exp (-a) - 1 := (contDiff_neg.exp).sub contDiff_const
  obtain ⟨B, hB1, hB⟩ := old_sm_bound (F := ℝ) (r := 2) two_pos hΨ.contDiffOn
  have hQ8 : 1 ≤ Q ^ 8 := one_le_pow₀ hQ
  have h81 : (1 : ℝ) ≤ (8 : ℕ).factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 8)
  refine ⟨(8 : ℕ).factorial * (Q ^ 8 * B), one_le_mul_of_one_le_of_one_le h81 (one_le_mul_of_one_le_of_one_le hQ8 hB1),
    fun r h x N hN hN1 hh hx => ?_⟩
  have hmem : h x ∈ Metric.closedBall (0 : ℝ) (2 / 2) := mem_closedBall_zero_iff.mpr (by linarith)
  have hQN : 0 < Q * N := by positivity
  have h2 := old_sm_comp_scaled (Ψ := fun a : ℝ => Real.exp (-a) - 1) (K := Q ^ 8 * B * N) hQN hh hΨ.contDiffAt
    fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
        have h3 := old_sm_value (Ψ := fun a : ℝ => Real.exp (-a) - 1) (r := 2) two_pos hΨ.contDiffOn (by simp)
          (hB 1 (by norm_num)) (a := h x) (by linarith)
        refine h3.trans (mul_le_mul ?_ hx (norm_nonneg _) (by positivity))
        exact le_mul_of_one_le_left (by linarith) hQ8
      · calc (Q * N) ^ j * ‖iteratedFDeriv ℝ j (fun a : ℝ => Real.exp (-a) - 1) (h x)‖ ≤ (Q ^ 8 * N) * B := by
              refine mul_le_mul ?_ (hB j hj _ hmem) (norm_nonneg _) (by positivity)
              rw [mul_pow]
              refine mul_le_mul (pow_le_pow_right₀ hQ hj) ?_ (by positivity) (by positivity)
              calc N ^ j ≤ N ^ 1 := pow_le_pow_of_le_one hN.le hN1 hj0
                _ = N := pow_one N
          _ = _ := by ring
  exact h2.mono (le_of_eq (by ring))

/-- **The letter `exp(-f) - 1`** of a function with bound at most one. -/
lemma oldw_exp : ∃ C : ℝ, 1 ≤ C ∧ ∀ {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    {S : Type} {dist : S → ℝ} {t : ℝ} {dom : Set (S → M.G)} {f : (S → M.G) → ℝ} {N : ℝ}, 0 ≤ N → N ≤ 1 →
    C8Bound M T dist t dom f N → C8Bound M T dist t dom (fun q => Real.exp (-f q) - 1) (C * N) := by
  obtain ⟨C, hC, hsm⟩ := oldw_exp_sm (Q := 8 ^ 8) (one_le_pow₀ (by norm_num))
  refine ⟨C, hC, ?_⟩
  intro M T S dist t dom f N hN0 hN1 hf r v hv q hq
  have h1 := (hf r v hv q hq).1
  refine ⟨h1.neg.exp.sub contDiffAt_const, fun hr => ?_⟩
  have hr8 : (r : ℝ) ≤ 8 := by exact_mod_cast hr
  have hd : ∀ i : ℕ, i ≤ 8 → ‖iteratedFDeriv ℝ i (fun θ : Fin r → ℝ => f (moveCfg M T v θ q)) 0‖ ≤ 8 ^ 8 * N :=
    fun i hi => (hf.norm_iteratedFDeriv_le hq v hv hi).trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) hr8 i).trans (pow_le_pow_right₀ (by norm_num) hi)) hN0)
  have hval : ‖f (moveCfg M T v 0 q)‖ ≤ N := by
    rw [moveCfg_zero, Real.norm_eq_abs]; exact hf.abs_le hq
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → N ≤ ε →
      |iteratedFDeriv ℝ r (fun θ : Fin r → ℝ => Real.exp (-f (moveCfg M T v θ q)) - 1) 0
        (fun i => Pi.single i 1)| ≤ C * ε := fun ε h0 h1' hNε =>
    (oldw_apply_le _ _).trans ((hsm r (fun θ => f (moveCfg M T v θ q)) 0 ε h0 h1'
      ⟨h1, fun i hi => (hd i hi).trans (mul_le_mul_of_nonneg_left hNε (by positivity))⟩ (hval.trans hNε)).2 r hr)
  rcases hN0.eq_or_lt with h0 | h0
  · subst h0
    rw [mul_zero]
    by_contra hcon
    push Not at hcon
    set w := |iteratedFDeriv ℝ r (fun θ : Fin r → ℝ => Real.exp (-f (moveCfg M T v θ q)) - 1) 0
      (fun i => Pi.single i 1)| with hw
    have hC0 : 0 < C := by linarith
    have h2 := key (min 1 (w / (2 * C))) (by positivity) (min_le_left _ _) (by positivity)
    have h3 : C * min 1 (w / (2 * C)) ≤ w / 2 := by
      calc C * min 1 (w / (2 * C)) ≤ C * (w / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC0.le
        _ = w / 2 := by field_simp
    linarith
  · exact key N h0 hN1 le_rfl

section Sums

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- **The sum over the loads** has `C8Bound` with the sum of the bounds. -/
lemma oldw_tsum (hT : IsLieFrame M T) {S : Type} {dist : S → ℝ} {t : ℝ} {dom : Set (S → M.G)} (ht : 0 < t)
    (X : Finset S) (hdist : ∀ x ∈ X, 0 ≤ dist x)
    (hdom : ∀ (r : ℕ) (v : Fin r → S → Fin M.dim → ℝ), ∀ q ∈ dom,
      ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), moveCfg M T v θ q ∈ dom)
    {g : ℕ → (S → M.G) → ℝ} {k : ℕ → ℝ} (hg : ∀ s, C8Bound M T dist t dom (g s) (k s))
    (hX : ∀ s, DependsOnSites X (g s)) (hk : Summable k) :
    C8Bound M T dist t dom (fun q => ∑' s, g s q) (∑' s, k s) := by
  refine C8Bound.tsum hg hk fun r v _ q hq => ?_
  obtain ⟨ρ, C, hρ, -, h⟩ := old_local hT ht X hdist v q (hdom r v q hq)
  exact ⟨ρ, hρ, fun s => C * k s, hk.mul_left C, fun s => h (g s) (k s) (hg s) (hX s)⟩

/-- The domain of small bonds is open along every finite number of directions. -/
lemma oldw_open (hE : Continuous (expG M T)) {n : ℕ} [NeZero n] {ρ : ℝ} (X : Finset (TorusSite n)) (r : ℕ)
    (v : Fin r → TorusSite n → Fin M.dim → ℝ) (q : TorusConfig M n) (hq : SmallOnTorus M n ρ X q) :
    ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), SmallOnTorus M n ρ X (moveCfg M T v θ q) := by
  have h1 : ∀ x, Continuous fun θ : Fin r → ℝ => moveCfg M T v θ q x := fun x => by
    have h2 : Continuous fun θ : Fin r → ℝ => fun a : Fin M.dim => ∑ i, θ i * v i x a := by fun_prop
    exact (hE.comp h2).mul continuous_const
  refine Filter.eventually_all.mpr fun e => ?_
  by_cases he : bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X
  · have h2 : Continuous fun θ : Fin r → ℝ => torusBondChord M n (moveCfg M T v θ q) e :=
      Continuous.comp (g := fun p : M.G × M.G => M.chordDist p.1 p.2)
        (f := fun θ : Fin r → ℝ => (moveCfg M T v θ q (bondEnd1 e), moveCfg M T v θ q (bondEnd2 e)))
        (Extract.continuous_chord M) ((h1 _).prodMk (h1 _))
    have h3 : torusBondChord M n (moveCfg M T v 0 q) e < ρ := by rw [moveCfg_zero]; exact hq e he.1 he.2
    filter_upwards [h2.continuousAt.eventually (gt_mem_nhds h3)] with θ hθ _ _
    exact hθ
  · exact Filter.Eventually.of_forall fun θ h1 h2 => absurd ⟨h1, h2⟩ he

end Sums

/-! ### 2. Sums over the loads -/

/-- Powers of the load are summable against the class exponent. -/
lemma oldw_load_summable {k : ℕ → ℝ} (hk : ∀ s, 0 ≤ k s) {cap : ℝ}
    (h : ∀ Λ : Finset ℕ, ∑ s ∈ Λ, Real.exp (classExponent * s) * k s ≤ cap) :
    Summable k ∧ ∑' s, k s ≤ cap ∧ ∀ D : ℕ, Summable fun s : ℕ => (1 + (s : ℝ)) ^ D * k s := by
  have h0 : Summable fun s : ℕ => Real.exp (classExponent * s) * k s :=
    summable_of_sum_le (fun s => mul_nonneg (Real.exp_pos _).le (hk s)) h
  have h1 : ∀ s : ℕ, k s ≤ Real.exp (classExponent * s) * k s := fun s =>
    le_mul_of_one_le_left (hk s) (Real.one_le_exp (by unfold classExponent; positivity))
  have h2 : Summable k := Summable.of_nonneg_of_le hk h1 h0
  refine ⟨h2, (h2.tsum_le_tsum h1 h0).trans (h0.tsum_le_of_sum_le h), fun D => ?_⟩
  refine Summable.of_nonneg_of_le (fun s => mul_nonneg (by positivity) (hk s)) (fun s => ?_)
    (h0.mul_left ((D.factorial : ℝ) * Real.exp 1))
  have h3 := Real.pow_div_factorial_le_exp (1 + (s : ℝ)) (by positivity) D
  rw [div_le_iff₀ (by positivity)] at h3
  have h4 : Real.exp (1 + (s : ℝ)) ≤ Real.exp 1 * Real.exp (classExponent * s) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    unfold classExponent; linarith
  calc (1 + (s : ℝ)) ^ D * k s ≤ (Real.exp 1 * Real.exp (classExponent * s) * D.factorial) * k s :=
        mul_le_mul_of_nonneg_right (h3.trans (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _))) (hk s)
    _ = _ := by ring

/-- Powers of the smallest load go under the sum. -/
lemma oldw_shift {k : ℕ → ℝ} (hk : ∀ s, 0 ≤ k s) {s₀ : ℕ} (hs : ∀ s, k s ≠ 0 → s₀ ≤ s) (a b : ℕ)
    (hb : Summable fun s : ℕ => (1 + (s : ℝ)) ^ b * k s)
    (hab : Summable fun s : ℕ => (1 + (s : ℝ)) ^ (a + b) * k s) :
    (1 + (s₀ : ℝ)) ^ a * ∑' s : ℕ, (1 + (s : ℝ)) ^ b * k s ≤ ∑' s : ℕ, (1 + (s : ℝ)) ^ (a + b) * k s := by
  rw [← tsum_mul_left]
  refine (hb.mul_left _).tsum_le_tsum (fun s => ?_) hab
  by_cases h : k s = 0
  · rw [h]; simp
  · have h1 : (s₀ : ℝ) ≤ s := by exact_mod_cast hs s h
    have h2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + s₀) (by linarith : 1 + (s₀ : ℝ) ≤ 1 + s) a
    calc (1 + (s₀ : ℝ)) ^ a * ((1 + (s : ℝ)) ^ b * k s) ≤ (1 + (s : ℝ)) ^ a * ((1 + (s : ℝ)) ^ b * k s) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg (by positivity) (hk s))
      _ = _ := by rw [pow_add]; ring

/-! ### 3. The letter of a winding label without seeds -/

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- The weight of a single winding label is a Gaussian mean. -/
lemma oldw_phi (τ : ℝ) (x : TorusSite (m * 𝒟.L)) (X : Finset (TorusSite (m * 𝒟.L))) (V : TorusConfig M m) :
    𝒟.phi m τ {.oldW x X} V = ∫ Z, 𝒟.atomVal m τ ∅ V (fun _ => 1) (fun _ => (⟨0, NeZero.pos _⟩,
      ⟨0, NeZero.pos _⟩)) Z (.oldW x X) ∂(𝒟.law m ∅) := by
  have hprob : IsProbabilityMeasure (𝒟.law m ∅) := by unfold law; infer_instance
  have hP : patOf ({.oldW x X} : Finset (Atom m 𝒟.L)) = ∅ := by
    unfold patOf
    refine Finset.filter_eq_empty_iff.2 fun s _ hs => ?_
    exact absurd (Finset.mem_singleton.1 hs) (by simp)
  have hC : covBonds ({.oldW x X} : Finset (Atom m 𝒟.L)) = ∅ := by
    unfold covBonds; rw [Finset.singleton_biUnion]; rfl
  have hA : 𝒟.Adm m {.oldW x X} := by
    have hc : ∀ α ∈ ({.oldW x X} : Finset (Atom m 𝒟.L)), ¬α.IsCov := fun α hα h => by
      rw [Finset.mem_singleton.1 hα] at h; exact h
    refine ⟨fun α hα => ?_, fun α hα h => absurd h (hc α hα), fun α hα β _ h => absurd h (hc α hα),
      by rw [hC]; simp⟩
    rw [Finset.mem_singleton.1 hα]; exact trivial
  have hval : ∀ (u : TorusConfig M (m * 𝒟.L)) tag (Z : Field M m 𝒟.L), 𝒟.atomVal m τ ∅ V u tag Z (.oldW x X) =
      𝒟.atomVal m τ ∅ V (fun _ => 1) (fun _ => (⟨0, NeZero.pos _⟩, ⟨0, NeZero.pos _⟩)) Z (.oldW x X) := by
    intro u tag Z
    simp only [atomVal, ang_empty, spins_empty]
  unfold phi
  rw [ite_eq_left hA, hP, hC]
  simp_rw [coreVal_empty, one_mul, Finset.prod_singleton, hval]
  rw [← Finset.sum_mul, sum_tag_weights, one_mul]
  have h2 := integral_prod_smul (μ := M.productHaar (TorusSite (m * 𝒟.L))) (ν := 𝒟.law m ∅)
    (fun _ : TorusConfig M (m * 𝒟.L) => (1 : ℝ)) (fun Z => 𝒟.atomVal m τ ∅ V (fun _ => 1)
      (fun _ => (⟨0, NeZero.pos _⟩, ⟨0, NeZero.pos _⟩)) Z (.oldW x X))
  simpa using h2

/-- Without seeds the mask of a winding label is the smooth cutoff. -/
lemma oldw_gate (q : TorusConfig M (m * 𝒟.L)) (X : Finset (TorusSite (m * 𝒟.L))) :
    𝒟.torGate m ∅ q X = torCut M (m * 𝒟.L) 𝒟.t X q := by
  unfold torGate
  refine ite_eq_right fun h => ?_
  obtain ⟨e, -, -, he⟩ := h
  exact Finset.notMem_empty _ he

/-- The letter is a measurable function of the field. -/
lemma oldw_meas (x : TorusSite (m * 𝒟.L)) (X : Finset (TorusSite (m * 𝒟.L)))
    (hw : ∀ s, Measurable (𝒟.S.err.wind (m * 𝒟.L) x X s)) (τ : ℝ) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) :
    Measurable fun Z : Field M m 𝒟.L => 𝒟.atomVal m τ ∅ V u tag Z (.oldW x X) := by
  have hE := 𝒟.chart.exp_cont
  have hs : Measurable Real.smoothTransition := Real.smoothTransition.continuous.measurable
  have hξ : ∀ y a, Measurable fun Z : Field M m 𝒟.L => 𝒟.ang m ∅ V u Z y a := fun y a => by
    have h : (fun Z : Field M m 𝒟.L => 𝒟.ang m ∅ V u Z y a) =
        fun Z => 𝒟.mean m ∅ V u y a + Real.sqrt 𝒟.b⁻¹ * Z (y, a) := by
      funext Z
      unfold ang
      rw [hole_empty, ite_eq_right (Finset.notMem_empty y)]
    rw [h]
    exact (((EuclideanSpace.proj (y, a) : Field M m 𝒟.L →L[ℝ] ℝ).continuous.measurable).const_mul _).const_add _
  have hq : Measurable fun Z : Field M m 𝒟.L => 𝒟.spins m ∅ V u Z := measurable_pi_iff.2 fun y => by
    have h : (fun Z : Field M m 𝒟.L => 𝒟.spins m ∅ V u Z y) =
        fun Z => expG M 𝒟.T (𝒟.ang m ∅ V u Z y) * V (blockOfFine m 𝒟.L y) := by
      funext Z
      unfold spins
      rw [hole_empty, ite_eq_right (Finset.notMem_empty y)]
    rw [h]
    exact (hE.measurable.comp (measurable_pi_iff.2 fun a => hξ y a)).mul_const _
  have hatt : Measurable fun Z : Field M m 𝒟.L => 𝒟.attach m ∅ (𝒟.ang m ∅ V u Z) X := by
    unfold attach cutOn StepModel.angleCut
    refine Finset.measurable_prod _ fun y _ => hs.comp ?_
    exact measurable_const.sub ((Finset.measurable_sum _ fun a _ => (hξ y a).pow_const 2).div_const _)
  have hgate : Measurable fun Z : Field M m 𝒟.L => 𝒟.torGate m ∅ (𝒟.spins m ∅ V u Z) X := by
    simp_rw [oldw_gate]
    unfold torCut chordCut
    refine Finset.measurable_prod _ fun e _ => hs.comp ?_
    exact (measurable_const.sub ((((Extract.measurable_chord (M := M) (bondEnd1 e) (bondEnd2 e)).comp
      hq).pow_const 2).div_const _)).div_const _
  change Measurable fun Z : Field M m 𝒟.L => 𝒟.attach m ∅ (𝒟.ang m ∅ V u Z) X *
    (Real.exp (-(𝒟.torGate m ∅ (𝒟.spins m ∅ V u Z) X *
      ∑' s : ℕ, 𝒟.S.err.wind (m * 𝒟.L) x X s (𝒟.spins m ∅ V u Z))) - 1)
  exact hatt.mul ((hgate.mul (Measurable.tsum fun s => (hw s).comp hq)).neg.exp.sub_const 1)

variable {𝒟}

/-- On the guard all cutoffs are one. -/
lemma oldw_value (ht : 0 < 𝒟.t) (hR : (0 : ℝ) < 𝒟.R) {x : TorusSite (m * 𝒟.L)} {X : Finset (TorusSite (m * 𝒟.L))}
    {τ : ℝ} {V : TorusConfig M m} {u : TorusConfig M (m * 𝒟.L)} {tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L}
    {Z : Field M m 𝒟.L} (h1 : ∀ z ∈ X, ∑ a, 𝒟.ang m ∅ V u Z z a ^ 2 ≤ (𝒟.R * 𝒟.t / 2) ^ 2)
    (h2 : ∀ z ∈ X, ∀ z' ∈ X, torusSiteDist (m * 𝒟.L) z z' ≤ 1 →
      M.chordDist (𝒟.spins m ∅ V u Z z) (𝒟.spins m ∅ V u Z z') ≤ 1 / 2 * 𝒟.t) :
    𝒟.atomVal m τ ∅ V u tag Z (.oldW x X) =
      Real.exp (-∑' s : ℕ, 𝒟.S.err.wind (m * 𝒟.L) x X s (𝒟.spins m ∅ V u Z)) - 1 := by
  have hatt : 𝒟.attach m ∅ (𝒟.ang m ∅ V u Z) X = 1 := by
    unfold attach cutOn
    refine Finset.prod_eq_one fun z hz => ?_
    unfold StepModel.angleCut
    refine Real.smoothTransition.one_of_one_le ?_
    have h3 := h1 z (Finset.mem_sdiff.1 hz).1
    have h4 : (∑ a, 𝒟.ang m ∅ V u Z z a ^ 2) / (𝒟.R * 𝒟.t) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg ((𝒟.R : ℝ) * 𝒟.t)]
    linarith
  have hgate : 𝒟.torGate m ∅ (𝒟.spins m ∅ V u Z) X = 1 := by
    rw [oldw_gate]
    unfold torCut chordCut
    refine Finset.prod_eq_one fun e he => Real.smoothTransition.one_of_one_le ?_
    obtain ⟨-, he1, he2⟩ := Finset.mem_filter.1 he
    have h3 : torusBondChord M (m * 𝒟.L) (𝒟.spins m ∅ V u Z) e ≤ 1 / 2 * 𝒟.t :=
      h2 _ he1 _ he2 (torusSiteDist_bondEnds_le_one _ e)
    have h4 : 0 ≤ torusBondChord M (m * 𝒟.L) (𝒟.spins m ∅ V u Z) e := chordDist_nonneg_def M _ _
    have h5 : torusBondChord M (m * 𝒟.L) (𝒟.spins m ∅ V u Z) e ^ 2 / 𝒟.t ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ (1 / 2 * 𝒟.t) ^ 2 := pow_le_pow_left₀ h4 h3 2
        _ = _ := by ring
    rw [le_div_iff₀ (by norm_num)]
    linarith
  change 𝒟.attach m ∅ (𝒟.ang m ∅ V u Z) X * (Real.exp (-(𝒟.torGate m ∅ (𝒟.spins m ∅ V u Z) X *
      ∑' s : ℕ, 𝒟.S.err.wind (m * 𝒟.L) x X s (𝒟.spins m ∅ V u Z))) - 1) = _
  rw [hatt, hgate, one_mul, one_mul]

/-! ### 4. Shape of a winding label -/

variable {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {K : O4Consts} {A c : ℝ} {n : ℕ} {L₀ : ℕ → ℕ}

/-- **A winding label is long.** Its load is at least `m L / (64 R)`, and an admitted period has `m ≥ 64 R`. -/
lemma oldw_long (hF : 𝒟.OldFacts T K A c n L₀) (hm : 𝒟.Period m) {x : TorusSite (m * 𝒟.L)}
    {X : Finset (TorusSite (m * 𝒟.L))} {s : ℕ} (h : 𝒟.S.err.wind (m * 𝒟.L) x X s ≠ 0) : 𝒟.L < 200 * s := by
  obtain ⟨h1, h2, -⟩ := hF.inClass.err_reg.wind_shape _ (hF.period m hm) _ _ _ h
  have h3 := hF.period_ge m hm
  have h2' : m * 𝒟.L ≤ 64 * s * 𝒟.R := not_lt.mp h2
  have h4 : 64 * 𝒟.R * 𝒟.L ≤ 64 * 𝒟.R * s :=
    calc 64 * 𝒟.R * 𝒟.L ≤ m * 𝒟.L := Nat.mul_le_mul_right _ h3
      _ ≤ 64 * s * 𝒟.R := h2'
      _ = 64 * 𝒟.R * s := by ring
  have h6 := hF.hits.R'_ge
  have h7 := hF.hits.R'_le
  have h5 := Nat.le_of_mul_le_mul_left h4 (by omega)
  omega

/-- The norms of the loads of one support. -/
lemma oldw_norms (hF : 𝒟.OldFacts T K A c n L₀) (hm : 𝒟.Period m) (x : TorusSite (m * 𝒟.L))
    (X : Finset (TorusSite (m * 𝒟.L))) :
    (Summable fun s : ℕ => 𝒟.N.errW (m * 𝒟.L) x (X, s)) ∧ ∑' s : ℕ, 𝒟.N.errW (m * 𝒟.L) x (X, s) ≤ 1 ∧
      ∀ D : ℕ, Summable fun s : ℕ => (1 + (s : ℝ)) ^ D * 𝒟.N.errW (m * 𝒟.L) x (X, s) := by
  obtain ⟨h1, h2, h3⟩ := oldw_load_summable (k := fun s : ℕ => 𝒟.N.errW (m * 𝒟.L) x (X, s))
    (fun s => hF.norms.errW_nonneg _ _ _) (cap := errCap 𝒟.H) fun Λ => by
      have h := hF.norms.errW_sum (m * 𝒟.L) (hF.period m hm) x (Λ.image fun s => (X, s))
      rwa [Finset.sum_image fun a _ b _ hab => (Prod.ext_iff.mp hab).2] at h
  refine ⟨h1, h2.trans ?_, h3⟩
  unfold errCap
  exact Real.rpow_le_one_of_one_le_of_nonpos hF.hits.one_le_H (by norm_num)

/-- All sites within `R'` of a block of the support belong to the complete support. -/
lemma oldw_supp {x : TorusSite (m * 𝒟.L)} {X : Finset (TorusSite (m * 𝒟.L))} {z : TorusSite (m * 𝒟.L)} (hz : z ∈ X)
    {Y : TorusSite m} (hY : torusSiteDist m (blockOfFine m 𝒟.L z) Y ≤ 𝒟.R') : Y ∈ 𝒟.supp m (.oldW x X) :=
  (hit_mem_supp m).2 ⟨_, Finset.mem_image_of_mem _ hz, hY⟩

end GasData

/-! ### 5. The two bounds at a fixed field -/

section Main

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ)

include hT

/-- **On the Gaussian guard.** The derivatives are at most a constant times the norm, with a power of the load, and no power
of `R`. -/
theorem oldw_guard : ∃ c₁ C : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 1 ≤ C ∧
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (x : TorusSite (m * 𝒟.L)) (X : Finset (TorusSite (m * 𝒟.L))) (s₀ : ℕ),
      𝒟.S.err.wind (m * 𝒟.L) x X s₀ ≠ 0 →
      ∀ V : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.t') (𝒟.supp m (.oldW x X)) V → ∀ r : ℕ, r ≤ 8 →
      ∀ v : Fin r → TorusSite m → Fin M.dim → ℝ,
        (∀ i, DirectionLe (fun Y => (torusSiteDist m (blockOfFine m 𝒟.L x) Y : ℝ)) 𝒟.t' (v i)) →
      ∀ u tag (Z : GasData.Field M m 𝒟.L), (∀ z ∈ X, ‖oldZ Z z‖ ≤ c₁ * 𝒟.p) →
        |iteratedFDeriv ℝ r (fun θ : Fin r → ℝ =>
          𝒟.atomVal m (4 * 𝒟.t') ∅ (moveCfg M 𝒟.T v θ V) u tag Z (.oldW x X)) 0 (fun i => Pi.single i 1)| ≤
          C * ((1 + (s₀ : ℝ)) ^ 64 * ∑' s : ℕ, 𝒟.N.errW (m * 𝒟.L) x (X, s)) := by
  obtain ⟨c₁, C₁, hc0, hc1, hC₁, hdir⟩ := old_direct M hM T hT ch K d0 σ
  obtain ⟨c₂, hc2, hc21, hch⟩ := old_chord M hM T hT ch K d0 σ (κ := 1 / 2) (by norm_num)
  obtain ⟨C₂, hC₂, hexp⟩ := oldw_exp
  refine ⟨min c₁ c₂, C₁ * C₂, lt_min hc0 hc2, (min_le_left _ _).trans hc1,
    one_le_mul_of_one_le_of_one_le hC₁ hC₂, ?_⟩
  have hF0 := old_facts M hM T ch K d0 σ 1 (fun _ _ => 18 ^ 8) (fun _ _ => 1) (fun _ _ _ => one_pos) (fun _ => 0)
  refine (hF0.and (hdir.and hch)).mono ?_
  rintro 𝒟 ⟨hF, hdr, hcd⟩ m _ hm x X s₀ hs₀ V hV r hr v hv u tag Z hZ
  obtain rfl : 𝒟.T = T := hF.nums.T_eq
  have hreg := hF.inClass.err_reg
  have hper := hF.period m hm
  obtain ⟨-, -, hxX, -, hrec⟩ := hreg.wind_shape _ hper _ _ _ hs₀
  have ht : 0 < 𝒟.t := hF.nums.t_pos
  have hp := hF.nums.p_pos
  have hR18 : (18 : ℝ) ^ 8 ≤ 𝒟.R := (le_max_right _ _).trans hF.nums.A_le_R
  have hR1 : (1 : ℝ) ≤ 𝒟.R := (le_max_left _ _).trans hF.nums.A_le_R
  have hs0 : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
  obtain ⟨hk, hk1, -⟩ := GasData.oldw_norms m hF hm x X
  have hk0 : ∀ s : ℕ, 0 ≤ 𝒟.N.errW (m * 𝒟.L) x (X, s) := fun s => hF.norms.errW_nonneg _ _ _
  -- the function of the fine spins
  have hg : C8Bound M 𝒟.T (fun z => (torusSiteDist (m * 𝒟.L) x z : ℝ)) 𝒟.t
      {q | SmallOnTorus M (m * 𝒟.L) (4 * 𝒟.t) X q}
      (fun q => ∑' s : ℕ, 𝒟.S.err.wind (m * 𝒟.L) x X s q) (∑' s : ℕ, 𝒟.N.errW (m * 𝒟.L) x (X, s)) :=
    oldw_tsum hT ht X (fun _ _ => Nat.cast_nonneg _) (fun r v q hq => oldw_open 𝒟.chart.exp_cont X r v q hq)
      (fun s => hF.norms.errW_bound _ hper x X s) (fun s => hreg.wind_local _ hper x X s) hk
  have hf := hexp (tsum_nonneg hk0) hk1 hg
  have hloc : DependsOnSites X fun q : TorusSite (m * 𝒟.L) → M.G =>
      Real.exp (-∑' s : ℕ, 𝒟.S.err.wind (m * 𝒟.L) x X s q) - 1 := fun q q' h => by
    have h1 : ∑' s : ℕ, 𝒟.S.err.wind (m * 𝒟.L) x X s q = ∑' s : ℕ, 𝒟.S.err.wind (m * 𝒟.L) x X s q' :=
      tsum_congr fun s => hreg.wind_local _ hper x X s q q' h
    simp only [h1]
  have hball : ∀ W : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.t') (𝒟.supp m (.oldW x X)) W → ∀ z ∈ X,
      𝒟.OldBall m W (blockOfFine m 𝒟.L z) := fun W hW z hz e h1 h2 =>
    (hW e (GasData.oldw_supp m hz h1) (GasData.oldw_supp m hz h2)).le
  have hβ : (1 : ℝ) ≤ (1 + (s₀ : ℝ)) ^ 8 := one_le_pow₀ (by linarith)
  have hgeo : ∀ z ∈ X, 0 ≤ (torusSiteDist (m * 𝒟.L) x z : ℝ) ∧
      (torusSiteDist m (blockOfFine m 𝒟.L x) (blockOfFine m 𝒟.L z) : ℝ) ≤ (torusSiteDist (m * 𝒟.L) x z : ℝ) + 1 ∧
      (2 + (torusSiteDist (m * 𝒟.L) x z : ℝ) + 𝒟.R') ^ 8 ≤ (𝒟.R : ℝ) ^ 9 * (1 + (s₀ : ℝ)) ^ 8 := fun z hz => by
    have h1 : (torusSiteDist (m * 𝒟.L) x z : ℝ) ≤ 16 * 𝒟.R * s₀ := by exact_mod_cast hrec.dist_le hxX hz
    have h2 : (𝒟.R' : ℝ) ≤ 𝒟.R := by exact_mod_cast hF.hits.R'_le
    have h3 : (torusSiteDist m (blockOfFine m 𝒟.L x) (blockOfFine m 𝒟.L z) : ℝ) ≤ torusSiteDist (m * 𝒟.L) x z := by
      exact_mod_cast spin_block_dist _ x z le_rfl
    refine ⟨Nat.cast_nonneg _, by linarith, ?_⟩
    have h4 : 2 + (torusSiteDist (m * 𝒟.L) x z : ℝ) + 𝒟.R' ≤ 18 * (𝒟.R * (1 + (s₀ : ℝ))) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 𝒟.R) hs0]
    calc _ ≤ (18 * (𝒟.R * (1 + (s₀ : ℝ)))) ^ 8 := pow_le_pow_left₀ (by positivity) h4 8
      _ = 18 ^ 8 * ((𝒟.R : ℝ) ^ 8 * (1 + (s₀ : ℝ)) ^ 8) := by rw [mul_pow, mul_pow]
      _ ≤ 𝒟.R * ((𝒟.R : ℝ) ^ 8 * (1 + (s₀ : ℝ)) ^ 8) := mul_le_mul_of_nonneg_right hR18 (by positivity)
      _ = _ := by ring
  have hsm := hdr m hm (fun z : TorusSite (m * 𝒟.L) => (torusSiteDist (m * 𝒟.L) x z : ℝ)) (fun z => z) X
    (blockOfFine m 𝒟.L x) ((1 + (s₀ : ℝ)) ^ 8) hβ hgeo {q | SmallOnTorus M (m * 𝒟.L) (4 * 𝒟.t) X q} _ _
    (fun q h e h1 h2 => h _ h1 _ h2 (torusSiteDist_bondEnds_le_one _ e)) hf hloc V (hball V hV) r hr v hv u Z
    fun z hz => (hZ z hz).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le)
  have hev : (fun θ : Fin r → ℝ => 𝒟.atomVal m (4 * 𝒟.t') ∅ (moveCfg M 𝒟.T v θ V) u tag Z (.oldW x X)) =ᶠ[𝓝 0]
      fun θ => Real.exp (-∑' s : ℕ, 𝒟.S.err.wind (m * 𝒟.L) x X s
        (fun z => 𝒟.spins m ∅ (moveCfg M 𝒟.T v θ V) u Z z)) - 1 := by
    filter_upwards [oldw_open 𝒟.chart.exp_cont (𝒟.supp m (.oldW x X)) r v V hV] with θ hθ
    have h := fun z hz => hcd m hm _ z (hball _ hθ z hz) u Z
      ((hZ z hz).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le))
    exact GasData.oldw_value m ht (by linarith) (fun z hz => (h z hz).1) fun z hz z' hz' hd =>
      (h z hz).2 z' hd ((hZ z' hz').trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le))
  refine (oldw_apply_le _ _).trans (((hsm.congr hev).2 r hr).trans (le_of_eq ?_))
  ring

include hd0 hd0_lt hσ

/-- **For every field.** The letter is smooth, and its derivatives have the envelope of `env_old`. -/
theorem oldw_env :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (x : TorusSite (m * 𝒟.L)) (X : Finset (TorusSite (m * 𝒟.L))) (s₀ : ℕ),
      𝒟.S.err.wind (m * 𝒟.L) x X s₀ ≠ 0 →
      ∀ V : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.t') (𝒟.supp m (.oldW x X)) V → ∀ (r : ℕ)
        (v : Fin r → TorusSite m → Fin M.dim → ℝ),
        (∀ i, DirectionLe (fun Y => (torusSiteDist m (blockOfFine m 𝒟.L x) Y : ℝ)) 𝒟.t' (v i)) →
      ∀ u tag (Z : GasData.Field M m 𝒟.L),
        ContDiffAt ℝ 8 (fun θ : Fin r → ℝ =>
          𝒟.atomVal m (4 * 𝒟.t') ∅ (moveCfg M 𝒟.T v θ V) u tag Z (.oldW x X)) 0 ∧
        (r ≤ 8 → |iteratedFDeriv ℝ r (fun θ : Fin r → ℝ =>
          𝒟.atomVal m (4 * 𝒟.t') ∅ (moveCfg M 𝒟.T v θ V) u tag Z (.oldW x X)) 0 (fun i => Pi.single i 1)| ≤
          (𝒟.R : ℝ) ^ (𝒟.D + 65) *
            ((1 + (s₀ : ℝ)) ^ 64 * ∑' s : ℕ, (1 + (s : ℝ)) ^ 𝒟.D * 𝒟.N.errW (m * 𝒟.L) x (X, s))) := by
  have hF0 := old_facts M hM T ch K d0 σ 1 (fun _ _ => 20 ^ 64) (fun _ _ => 1) (fun _ _ _ => one_pos) (fun _ => 0)
  refine (hF0.and (env_old M hM T hT ch K hd0 hd0_lt hσ)).mono ?_
  rintro 𝒟 ⟨hF, henv⟩ m _ hm x X s₀ hs₀ V hV r v hv u tag Z
  obtain ⟨-, -, hxX, -, hrec⟩ := hF.inClass.err_reg.wind_shape _ (hF.period m hm) _ _ _ hs₀
  have ht' := hF.nums.t'_pos
  have hp := hF.nums.p_pos
  have hR20 : (20 : ℝ) ^ 64 ≤ 𝒟.R := (le_max_right _ _).trans hF.nums.A_le_R
  have hR1 : (1 : ℝ) ≤ 𝒟.R := (le_max_left _ _).trans hF.nums.A_le_R
  have hs0 : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
  have hRs : 0 ≤ (𝒟.R : ℝ) * s₀ := by positivity
  set B : ℝ := (20 * (𝒟.R * (1 + (s₀ : ℝ)))) ^ 8 with hB
  have hB1 : 1 ≤ B := one_le_pow₀ (by nlinarith)
  have hB0 : 0 ≤ B := by linarith
  have hdirs : ∀ i, ∀ Y ∈ 𝒟.supp m (.oldW x X), ∑ a, v i Y a ^ 2 ≤ (𝒟.t' * B) ^ 2 := fun i Y hY => by
    refine (hv i Y).trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ ht'.le) 2)
    refine pow_le_pow_left₀ (by positivity) ?_ 8
    obtain ⟨y, hy, hyY⟩ := (GasData.hit_mem_supp m).1 hY
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    have h1 : (torusSiteDist (m * 𝒟.L) x z : ℝ) ≤ 16 * 𝒟.R * s₀ := by exact_mod_cast hrec.dist_le hxX hz
    have h2 : (𝒟.R' : ℝ) ≤ 𝒟.R := by exact_mod_cast hF.hits.R'_le
    have h3 : (torusSiteDist m (blockOfFine m 𝒟.L x) (blockOfFine m 𝒟.L z) : ℝ) ≤ torusSiteDist (m * 𝒟.L) x z := by
      exact_mod_cast spin_block_dist _ x z le_rfl
    have h4 : (torusSiteDist m (blockOfFine m 𝒟.L x) Y : ℝ) ≤
        torusSiteDist m (blockOfFine m 𝒟.L x) (blockOfFine m 𝒟.L z) + 𝒟.R' := by
      exact_mod_cast (torusSiteDist_triangle m _ (blockOfFine m 𝒟.L z) Y).trans (Nat.add_le_add_left hyY _)
    nlinarith
  obtain ⟨h1, h2⟩ := ((henv m hm).2.2.2.2 x X).2 B hB1 r v (fun _ => 0) hdirs
    (fun i y _ => by simp only [PiLp.zero_apply]; simp; positivity) V hV u tag Z
  simp only [smul_zero, Finset.sum_const_zero, add_zero] at h1 h2
  refine ⟨h1, fun hr => (h2 hr).trans ?_⟩
  have hgrow : 𝒟.growth m (.oldW x X) = 0 := rfl
  have hmaj : 𝒟.maj m (.oldW x X) = (𝒟.R : ℝ) ^ 𝒟.D *
      ∑' s : ℕ, (1 + (s : ℝ)) ^ 𝒟.D * 𝒟.N.errW (m * 𝒟.L) x (X, s) := rfl
  rw [hgrow, zero_mul, Real.exp_zero, mul_one, hmaj]
  set N := ∑' s : ℕ, (1 + (s : ℝ)) ^ 𝒟.D * 𝒟.N.errW (m * 𝒟.L) x (X, s) with hN
  have hN0 : 0 ≤ N := tsum_nonneg fun s => mul_nonneg (by positivity) (hF.norms.errW_nonneg _ _ _)
  have hB8 : B ^ 8 ≤ (𝒟.R : ℝ) ^ 65 * (1 + (s₀ : ℝ)) ^ 64 := by
    calc B ^ 8 = 20 ^ 64 * ((𝒟.R : ℝ) ^ 64 * (1 + (s₀ : ℝ)) ^ 64) := by
          rw [hB, ← pow_mul, mul_pow, mul_pow]
      _ ≤ 𝒟.R * ((𝒟.R : ℝ) ^ 64 * (1 + (s₀ : ℝ)) ^ 64) := mul_le_mul_of_nonneg_right hR20 (by positivity)
      _ = _ := by rw [← mul_assoc, ← pow_succ']
  have hRD : 0 ≤ (𝒟.R : ℝ) ^ 𝒟.D * N := by positivity
  calc B ^ 8 * ((𝒟.R : ℝ) ^ 𝒟.D * N / 2) ≤ B ^ 8 * ((𝒟.R : ℝ) ^ 𝒟.D * N) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (𝒟.R : ℝ) ^ 65 * (1 + (s₀ : ℝ)) ^ 64 * ((𝒟.R : ℝ) ^ 𝒟.D * N) := mul_le_mul_of_nonneg_right hB8 hRD
    _ = _ := by rw [pow_add]; ring

/-! ### 6. The integral -/

/-- **Winding labels.** -/
theorem old_label_W : ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (x : TorusSite (m * 𝒟.L)) (X : Finset (TorusSite (m * 𝒟.L))),
      (∃ s : ℕ, 𝒟.S.err.wind (m * 𝒟.L) x X s ≠ 0) →
      C8Bound M 𝒟.T (fun Y => (torusSiteDist m (blockOfFine m 𝒟.L x) Y : ℝ)) 𝒟.t'
        {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.supp m (.oldW x X)) V} (𝒟.phi m (4 * 𝒟.t') {.oldW x X})
        (∑' s : ℕ, 𝒟.oldCost C k s * 𝒟.N.errW (m * 𝒟.L) x (X, s)) := by
  obtain ⟨c₁, C, hc0, hc1, hC, hguard⟩ := oldw_guard M hM T hT ch K (d0 := d0) (σ := σ)
  refine ⟨C + 1, 65, by linarith, ?_⟩
  have hF0 := old_facts M hM T ch K d0 σ 67
    (fun L _ => 289 * (M.dim * (holePrecLowerConst L / 2)⁻¹) / c₁ ^ 2) (fun _ _ => 1) (fun _ _ _ => one_pos)
    (fun _ => 0)
  refine (hF0.and (hguard.and (oldw_env M hM T hT ch K hd0 hd0_lt hσ))).mono ?_
  rintro 𝒟 ⟨hF, hg, he⟩ m _ hm x X hex
  obtain rfl : 𝒟.T = T := hF.nums.T_eq
  have hreg := hF.inClass.err_reg
  have hper := hF.period m hm
  have ht' := hF.nums.t'_pos
  have hp := hF.nums.p_pos
  have hR1 : (1 : ℝ) ≤ 𝒟.R := (le_max_left _ _).trans hF.nums.A_le_R
  -- the smallest load
  set s₀ : ℕ := sInf {s : ℕ | 𝒟.S.err.wind (m * 𝒟.L) x X s ≠ 0} with hs₀def
  have hs₀ : 𝒟.S.err.wind (m * 𝒟.L) x X s₀ ≠ 0 := Nat.sInf_mem (s := {s : ℕ | 𝒟.S.err.wind (m * 𝒟.L) x X s ≠ 0}) hex
  obtain ⟨-, -, -, -, hrec⟩ := hreg.wind_shape _ hper _ _ _ hs₀
  set k : ℕ → ℝ := fun s => 𝒟.N.errW (m * 𝒟.L) x (X, s) with hkdef
  have hk0 : ∀ s, 0 ≤ k s := fun s => hF.norms.errW_nonneg _ _ _
  have hkne : ∀ s, k s ≠ 0 → 𝒟.S.err.wind (m * 𝒟.L) x X s ≠ 0 := fun s h h' => h (hF.norms.errW_zero _ _ _ _ h')
  have hmin : ∀ s, k s ≠ 0 → s₀ ≤ s := fun s h => Nat.sInf_le (hkne s h)
  obtain ⟨hk, hk1, hkD⟩ := GasData.oldw_norms m hF hm x X
  have hs0 : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
  set N1 : ℝ := ∑' s : ℕ, k s with hN1
  set N2 : ℝ := ∑' s : ℕ, (1 + (s : ℝ)) ^ 𝒟.D * k s with hN2
  set S : ℝ := ∑' s : ℕ, (1 + (s : ℝ)) ^ (65 + 𝒟.D) * k s with hS
  have hN10 : 0 ≤ N1 := tsum_nonneg hk0
  have hN20 : 0 ≤ N2 := tsum_nonneg fun s => mul_nonneg (by positivity) (hk0 s)
  have hN12 : N1 ≤ N2 := hk.tsum_le_tsum (fun s => le_mul_of_one_le_left (hk0 s)
    (one_le_pow₀ (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]))) (hkD 𝒟.D)
  have hN2S : (1 + (s₀ : ℝ)) ^ 65 * N2 ≤ S := oldw_shift hk0 hmin 65 𝒟.D (hkD _) (hkD _)
  -- the bound at a fixed field
  set E : ℝ := (𝒟.R : ℝ) ^ (𝒟.D + 65) * ((1 + (s₀ : ℝ)) ^ 64 * N2) with hE
  have hE0 : 0 ≤ E := by positivity
  have hcp : 0 < c₁ * 𝒟.p := mul_pos hc0 hp
  have hCN : 0 ≤ C * ((1 + (s₀ : ℝ)) ^ 64 * N1) := by positivity
  have hsq0 : ∀ Z : GasData.Field M m 𝒟.L, 0 ≤ oldSq X Z := fun Z => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let Kf : GasData.Field M m 𝒟.L → ℝ := fun Z =>
    C * ((1 + (s₀ : ℝ)) ^ 64 * N1) + E / (c₁ * 𝒟.p) ^ 2 * oldSq X Z
  let u₀ : TorusConfig M (m * 𝒟.L) := fun _ => 1
  let tag₀ : TorusSite m → Fin 𝒟.L × Fin 𝒟.L := fun _ => (⟨0, NeZero.pos _⟩, ⟨0, NeZero.pos _⟩)
  have hbound : ∀ Z : GasData.Field M m 𝒟.L,
      C8Bound M 𝒟.T (fun Y => (torusSiteDist m (blockOfFine m 𝒟.L x) Y : ℝ)) 𝒟.t'
        {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.supp m (.oldW x X)) V}
        (fun V => 𝒟.atomVal m (4 * 𝒟.t') ∅ V u₀ tag₀ Z (.oldW x X)) (Kf Z) := by
    intro Z r v hv V hV
    obtain ⟨h1, h2⟩ := he m hm x X s₀ hs₀ V hV r v hv u₀ tag₀ Z
    refine ⟨h1, fun hr => ?_⟩
    have hq0 : 0 ≤ E / (c₁ * 𝒟.p) ^ 2 * oldSq X Z := mul_nonneg (by positivity) (hsq0 Z)
    by_cases hZ : ∀ z ∈ X, ‖oldZ Z z‖ ≤ c₁ * 𝒟.p
    · exact (hg m hm x X s₀ hs₀ V hV r hr v hv u₀ tag₀ Z hZ).trans (le_add_of_nonneg_right hq0)
    · push Not at hZ
      obtain ⟨z, hz, hlt⟩ := hZ
      refine (h2 hr).trans ?_
      have h3 : (c₁ * 𝒟.p) ^ 2 ≤ oldSq X Z := (pow_le_pow_left₀ hcp.le hlt.le 2).trans
        (Finset.single_le_sum (f := fun y => ‖oldZ Z y‖ ^ 2) (fun _ _ => sq_nonneg _) hz)
      have h4 : E ≤ E / (c₁ * 𝒟.p) ^ 2 * oldSq X Z := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h3 hE0
      exact h4.trans (le_add_of_nonneg_left hCN)
  -- the second moment
  have hcc : 0 < holePrecLowerConst 𝒟.L / 2 := half_pos (holePrecLowerConst_pos hF.nums.six_le)
  set Kc : ℝ := (holePrecLowerConst 𝒟.L / 2)⁻¹ with hKc
  have hKc0 : 0 ≤ Kc := (inv_pos.mpr hcc).le
  obtain ⟨hint, hmom⟩ := old_moment 𝒟 m hKc0 (fun y => (le_abs_self _).trans
    (GasData.abs_winCov_le 𝒟 m hF.nums.six_le hF.nums.hist hF.nums.prec ∅ y y)) X
  have hprob : IsProbabilityMeasure (𝒟.law m ∅) := by unfold GasData.law; infer_instance
  have hKf : Integrable Kf (𝒟.law m ∅) := (integrable_const _).add (hint.const_mul _)
  have hmain := old_integral (μ := 𝒟.law m ∅) hT ht' Finset.univ (fun _ _ => Nat.cast_nonneg _)
    (fun r v q hq => oldw_open 𝒟.chart.exp_cont _ r v q hq) hbound
    (fun Z q q' h => by rw [funext fun y => h y (Finset.mem_univ y)])
    (by intro q; intros; exact (𝒟.oldw_meas m x X (fun s => hreg.wind_meas _ hper x X s) _ q u₀ tag₀).aestronglyMeasurable)
    hKf
  refine (hmain.congr (funext fun V => 𝒟.oldw_phi m (4 * 𝒟.t') x X V)).weaken subset_rfl ?_
  -- the numbers
  have hIK : ∫ Z, Kf Z ∂(𝒟.law m ∅) = C * ((1 + (s₀ : ℝ)) ^ 64 * N1) +
      E / (c₁ * 𝒟.p) ^ 2 * ∫ Z, oldSq X Z ∂(𝒟.law m ∅) := by
    change ∫ Z, (C * ((1 + (s₀ : ℝ)) ^ 64 * N1) + E / (c₁ * 𝒟.p) ^ 2 * oldSq X Z) ∂(𝒟.law m ∅) = _
    rw [integral_add (integrable_const _) (hint.const_mul _), integral_const, integral_const_mul]
    simp
  have hcost : ∑' s : ℕ, 𝒟.oldCost (C + 1) 65 s * 𝒟.N.errW (m * 𝒟.L) x (X, s) = (C + 1) * S := by
    rw [hS, ← tsum_mul_left]
    refine tsum_congr fun s => ?_
    change 𝒟.oldCost (C + 1) 65 s * k s = _
    by_cases h : k s = 0
    · rw [h]; simp
    · have h1 := GasData.oldw_long m hF hm (hkne s h)
      unfold GasData.oldCost
      rw [ite_eq_right (by omega), add_comm 65 𝒟.D]
      ring
  rw [hIK, hcost]
  have hcard : (X.card : ℝ) ≤ 289 * (𝒟.R : ℝ) ^ 2 * (1 + (s₀ : ℝ)) := by
    have h1 : (X.card : ℝ) ≤ s₀ * (16 * 𝒟.R + 1) ^ 2 := by exact_mod_cast hrec.card_le
    have h2 : (16 * (𝒟.R : ℝ) + 1) ^ 2 ≤ (17 * 𝒟.R) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc (X.card : ℝ) ≤ s₀ * (16 * 𝒟.R + 1) ^ 2 := h1
      _ ≤ (1 + s₀) * (17 * 𝒟.R) ^ 2 := mul_le_mul (by linarith) h2 (by positivity) (by positivity)
      _ = _ := by ring
  have hsmall : E / (c₁ * 𝒟.p) ^ 2 * ∫ Z, oldSq X Z ∂(𝒟.law m ∅) ≤ (1 + (s₀ : ℝ)) ^ 65 * N2 := by
    set A₀ : ℝ := 289 * (M.dim * Kc) / c₁ ^ 2 with hA₀
    have hA00 : 0 ≤ A₀ := by positivity
    have hp1 : A₀ * (𝒟.R : ℝ) ^ (67 + 𝒟.D) ≤ 𝒟.p :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hF.p_ge
    have hp2 : 1 ≤ 𝒟.p := (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hR1)).trans hF.p_ge
    have h1 : E / (c₁ * 𝒟.p) ^ 2 * ∫ Z, oldSq X Z ∂(𝒟.law m ∅) ≤
        E / (c₁ * 𝒟.p) ^ 2 * (289 * (𝒟.R : ℝ) ^ 2 * (1 + (s₀ : ℝ)) * (M.dim * Kc)) :=
      mul_le_mul_of_nonneg_left (hmom.trans (mul_le_mul_of_nonneg_right hcard (by positivity))) (by positivity)
    refine h1.trans ?_
    have h2 : E / (c₁ * 𝒟.p) ^ 2 * (289 * (𝒟.R : ℝ) ^ 2 * (1 + (s₀ : ℝ)) * (M.dim * Kc)) =
        A₀ * (𝒟.R : ℝ) ^ (67 + 𝒟.D) / 𝒟.p ^ 2 * ((1 + (s₀ : ℝ)) ^ 65 * N2) := by
      rw [hE, hA₀, mul_pow, pow_add (𝒟.R : ℝ) 𝒟.D 65, pow_add (𝒟.R : ℝ) 67 𝒟.D]
      field_simp
    rw [h2]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one (by positivity)]
    refine hp1.trans ?_
    calc 𝒟.p = 𝒟.p * 1 := (mul_one _).symm
      _ ≤ 𝒟.p * 𝒟.p := mul_le_mul_of_nonneg_left hp2 hp.le
      _ = 𝒟.p ^ 2 := (sq _).symm
  have hlead : (1 + (s₀ : ℝ)) ^ 64 * N1 ≤ (1 + (s₀ : ℝ)) ^ 65 * N2 :=
    mul_le_mul (pow_le_pow_right₀ (by linarith) (by norm_num)) hN12 hN10 (by positivity)
  calc _ ≤ C * S + S := add_le_add (mul_le_mul_of_nonneg_left (hlead.trans hN2S) (by linarith)) (hsmall.trans hN2S)
    _ = _ := by ring

end Main

end PCMMassGap
