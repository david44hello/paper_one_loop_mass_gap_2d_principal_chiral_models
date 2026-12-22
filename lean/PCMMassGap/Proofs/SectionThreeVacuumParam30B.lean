-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeC8Calculus30B
public import PCMMassGap.Proofs.SectionThreeVacuumChart30B
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib

/-!
# Section 3, the vacuum part: derivatives of means

* `integral_param`: a mean of functions with uniformly bounded derivatives is as smooth as they are, and its
  derivatives have the same bounds.
* `FamC8`: a family of functions of the spins, one for each value of the field, with eight normalized
  derivatives, and with locally uniform bounds near every configuration.
* `FamC8.prod`, `FamC8.expSub`, `FamC8.integral`: products, letters, means.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Topology
open MeasureTheory Classical Filter

/-! ### 1. Means of smooth functions -/

section Param

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : Type} [Fintype κ]

/-- The derivative in the parameters is measurable in the field. -/
lemma aesm_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (κ → ℝ)} (hU : IsOpen U)
    {g : (κ → ℝ) → Ω → F} (hm : ∀ θ ∈ U, AEStronglyMeasurable (g θ) μ)
    (hd : ∀ ω, DifferentiableOn ℝ (fun θ => g θ ω) U) {θ : κ → ℝ} (hθ : θ ∈ U) :
    AEStronglyMeasurable (fun ω => fderiv ℝ (fun θ => g θ ω) θ) μ := by
  -- directional derivatives are limits of difference quotients
  have h1 : ∀ i : κ, AEStronglyMeasurable (fun ω => fderiv ℝ (fun θ => g θ ω) θ (Pi.single i 1)) μ := by
    intro i
    let e : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    have he : Tendsto e atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hepos : ∀ n, e n ≠ 0 := fun n => by positivity
    have hcurve : Tendsto (fun n => θ + e n • (Pi.single i 1 : κ → ℝ)) atTop (𝓝 θ) := by
      have h2 : Tendsto (fun n => θ + e n • (Pi.single i 1 : κ → ℝ)) atTop
          (𝓝 (θ + (0 : ℝ) • (Pi.single i 1 : κ → ℝ))) := tendsto_const_nhds.add (he.smul_const _)
      simpa using h2
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hcurve.eventually (hU.mem_nhds hθ))
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun n ω => (e (n + n₀))⁻¹ • (g (θ + e (n + n₀) • Pi.single i 1) ω - g θ ω)) (fun n => ?_)
      (Eventually.of_forall fun ω => ?_)
    · exact ((hm _ (hn₀ _ (by omega))).sub (hm θ hθ)).const_smul _
    · have h3 : HasFDerivAt (fun θ => g θ ω) (fderiv ℝ (fun θ => g θ ω) θ) θ :=
        ((hd ω).differentiableAt (hU.mem_nhds hθ)).hasFDerivAt
      have h4 := h3.hasLineDerivAt (Pi.single i 1)
      have h5 := h4.tendsto_slope_zero
      have h6 : Tendsto (fun n => e (n + n₀)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨he.comp (tendsto_add_atTop_nat n₀), Eventually.of_forall fun n => hepos _⟩
      exact h5.comp h6
  -- a linear map is the sum of its values on the basis
  have h2 : (fun ω => fderiv ℝ (fun θ => g θ ω) θ) = fun ω => ∑ i : κ,
      (ContinuousLinearMap.smulRightL ℝ (κ → ℝ) F
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i))
        (fderiv ℝ (fun θ => g θ ω) θ (Pi.single i 1)) := by
    funext ω
    refine ContinuousLinearMap.ext fun v => ?_
    rw [ContinuousLinearMap.sum_apply]
    have h3 : v = ∑ i, v i • (Pi.single i 1 : κ → ℝ) := pi_eq_sum_univ' v
    conv_lhs => rw [h3, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl
  rw [h2]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (ContinuousLinearMap.continuous _).comp_aestronglyMeasurable (h1 i)

/-- **Derivatives of a mean.** -/
theorem integral_param (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set (κ → ℝ)}, IsOpen U → ∀ {g : (κ → ℝ) → Ω → F} {K : ℝ},
    (∀ θ ∈ U, AEStronglyMeasurable (g θ) μ) → (∀ ω, ContDiffOn ℝ n (fun θ => g θ ω) U) →
    (∀ k ≤ n, ∀ θ ∈ U, ∀ ω, ‖iteratedFDeriv ℝ k (fun θ => g θ ω) θ‖ ≤ K) →
    ContDiffOn ℝ n (fun θ => ∫ ω, g θ ω ∂μ) U ∧
      ∀ θ ∈ U, ∀ k ≤ n, ∀ C : ℝ, (∀ ω, ‖iteratedFDeriv ℝ k (fun θ => g θ ω) θ‖ ≤ C) →
        ‖iteratedFDeriv ℝ k (fun θ => ∫ ω, g θ ω ∂μ) θ‖ ≤ C := by
  induction n with
  | zero =>
    intro F _ _ _ U hU g K hm hc hb
    have hb0 : ∀ θ ∈ U, ∀ ω, ‖g θ ω‖ ≤ K := fun θ hθ ω => by
      have h := hb 0 le_rfl θ hθ ω
      rwa [norm_iteratedFDeriv_zero] at h
    refine ⟨?_, fun θ hθ k hk C hC => ?_⟩
    · rw [Nat.cast_zero, contDiffOn_zero]
      exact continuousOn_of_dominated hm (fun θ hθ => Eventually.of_forall (hb0 θ hθ)) (integrable_const K)
        (Eventually.of_forall fun ω => (hc ω).continuousOn)
    · obtain rfl : k = 0 := by omega
      rw [norm_iteratedFDeriv_zero]
      refine (norm_integral_le_of_norm_le_const (C := C) (Eventually.of_forall fun ω => ?_)).trans (le_of_eq ?_)
      · have h := hC ω
        rwa [norm_iteratedFDeriv_zero] at h
      · simp
  | succ n ih =>
    intro F _ _ _ U hU g K hm hc hb
    have hdiff : ∀ ω, DifferentiableOn ℝ (fun θ => g θ ω) U := fun ω =>
      (hc ω).differentiableOn (by exact_mod_cast Nat.succ_ne_zero n)
    let g' : (κ → ℝ) → Ω → ((κ → ℝ) →L[ℝ] F) := fun θ ω => fderiv ℝ (fun θ => g θ ω) θ
    have hm' : ∀ θ ∈ U, AEStronglyMeasurable (g' θ) μ := fun θ hθ => aesm_fderiv hU hm hdiff hθ
    have hc' : ∀ ω, ContDiffOn ℝ n (fun θ => g' θ ω) U := fun ω =>
      ((contDiffOn_succ_iff_fderiv_of_isOpen hU).mp (by exact_mod_cast hc ω)).2.2
    have hb' : ∀ k ≤ n, ∀ θ ∈ U, ∀ ω, ‖iteratedFDeriv ℝ k (fun θ => g' θ ω) θ‖ ≤ K := fun k hk θ hθ ω => by
      rw [norm_iteratedFDeriv_fderiv]; exact hb (k + 1) (by omega) θ hθ ω
    have hK : ∀ θ ∈ U, ∀ ω, ‖g θ ω‖ ≤ K := fun θ hθ ω => by
      have h := hb 0 (by omega) θ hθ ω
      rwa [norm_iteratedFDeriv_zero] at h
    have hK' : ∀ θ ∈ U, ∀ ω, ‖g' θ ω‖ ≤ K := fun θ hθ ω => by
      have h := hb' 0 (by omega) θ hθ ω
      rwa [norm_iteratedFDeriv_zero] at h
    have hder : ∀ θ ∈ U, HasFDerivAt (fun θ => ∫ ω, g θ ω ∂μ) (∫ ω, g' θ ω ∂μ) θ := by
      intro θ hθ
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := U) (bound := fun _ => K)
        (hU.mem_nhds hθ) ?_ ?_ (hm' θ hθ) (Eventually.of_forall fun ω θ' hθ' => hK' θ' hθ' ω) (integrable_const K)
        (Eventually.of_forall fun ω θ' hθ' => ((hdiff ω).differentiableAt (hU.mem_nhds hθ')).hasFDerivAt)
      · filter_upwards [hU.mem_nhds hθ] with θ' hθ' using hm θ' hθ'
      · exact Integrable.of_bound (hm θ hθ) K (Eventually.of_forall (hK θ hθ))
    obtain ⟨i1, i2⟩ := ih hU (g := g') hm' hc' hb'
    have heq : ∀ θ ∈ U, fderiv ℝ (fun θ => ∫ ω, g θ ω ∂μ) θ = ∫ ω, g' θ ω ∂μ := fun θ hθ => (hder θ hθ).fderiv
    refine ⟨?_, fun θ hθ k hk C hC => ?_⟩
    · have h1 : ContDiffOn ℝ (n + 1) (fun θ => ∫ ω, g θ ω ∂μ) U := by
        rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
        exact ⟨fun θ hθ => (hder θ hθ).differentiableAt.differentiableWithinAt,
          fun h => absurd h (by simp), i1.congr heq⟩
      exact_mod_cast h1
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [norm_iteratedFDeriv_zero]
        refine (norm_integral_le_of_norm_le_const (C := C) (Eventually.of_forall fun ω => ?_)).trans (le_of_eq ?_)
        · have h := hC ω
          rwa [norm_iteratedFDeriv_zero] at h
        · simp
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [← norm_iteratedFDeriv_fderiv]
        have h1 : fderiv ℝ (fun θ => ∫ ω, g θ ω ∂μ) =ᶠ[𝓝 θ] fun θ => ∫ ω, g' θ ω ∂μ := by
          filter_upwards [hU.mem_nhds hθ] with θ' hθ' using heq θ' hθ'
        rw [(h1.iteratedFDeriv ℝ j).eq_of_nhds]
        refine i2 θ hθ j (by omega) C fun ω => ?_
        rw [norm_iteratedFDeriv_fderiv]; exact hC ω

end Param

/-! ### 2. Families of smooth functions of the spins -/

section Fam

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {S Ω : Type*}
  {dist : S → ℝ} {t : ℝ} {dom : Set (S → M.G)}

/-- A family of functions of the spins, indexed by the field. Along at most eight directions all derivatives through
order eight are at most `K`, uniformly in the field. Near every configuration of the domain there are bounds that are
uniform in the field. -/
def FamC8 (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (dist : S → ℝ) (t : ℝ)
    (dom : Set (S → M.G)) (f : Ω → (S → M.G) → ℝ) (K : ℝ) : Prop :=
  ∀ (r : ℕ) (v : Fin r → S → Fin M.dim → ℝ), (∀ i, DirectionLe dist t (v i)) → ∀ q ∈ dom,
    (∃ U : Set (Fin r → ℝ), IsOpen U ∧ (0 : Fin r → ℝ) ∈ U ∧ ∃ K' : ℝ, ∀ ω,
      ContDiffOn ℝ 8 (fun θ => f ω (moveCfg M T v θ q)) U ∧
      ∀ θ ∈ U, ∀ k ≤ 8, ‖iteratedFDeriv ℝ k (fun θ => f ω (moveCfg M T v θ q)) θ‖ ≤ K') ∧
    (r ≤ 8 → ∀ ω, ∀ k ≤ 8, ‖iteratedFDeriv ℝ k (fun θ => f ω (moveCfg M T v θ q)) 0‖ ≤ K)

lemma FamC8.weaken {f : Ω → (S → M.G) → ℝ} {K K' : ℝ} {dom' : Set (S → M.G)} (h : FamC8 M T dist t dom f K)
    (hd : dom' ⊆ dom) (hK : K ≤ K') : FamC8 M T dist t dom' f K' := fun r v hv q hq =>
  ⟨(h r v hv q (hd hq)).1, fun hr ω k hk => ((h r v hv q (hd hq)).2 hr ω k hk).trans hK⟩

/-- Fewer directions. -/
lemma FamC8.mono {dist' : S → ℝ} {t' : ℝ} {f : Ω → (S → M.G) → ℝ} {K : ℝ} (h : FamC8 M T dist t dom f K)
    (hd : ∀ x, 0 ≤ t' * (1 + dist' x) ^ 8 ∧ t' * (1 + dist' x) ^ 8 ≤ t * (1 + dist x) ^ 8) :
    FamC8 M T dist' t' dom f K := fun r v hv q hq => h r v (fun i => (hv i).mono hd) q hq

/-- **The mean of a family.** -/
theorem FamC8.integral [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → (S → M.G) → ℝ} {K : ℝ}
    (h : FamC8 M T dist t dom f K) (hm : ∀ q, AEStronglyMeasurable (fun ω => f ω q) μ) :
    C8Bound M T dist t dom (fun q => ∫ ω, f ω q ∂μ) K := by
  intro r v hv q hq
  obtain ⟨⟨U, hU, h0, K', hK'⟩, h2⟩ := h r v hv q hq
  obtain ⟨i1, i2⟩ := integral_param (μ := μ) 8 hU (g := fun θ ω => f ω (moveCfg M T v θ q)) (K := K')
    (fun θ _ => hm _) (fun ω => by exact_mod_cast (hK' ω).1) (fun k hk θ hθ ω => (hK' ω).2 θ hθ k hk)
  refine ⟨by exact_mod_cast i1.contDiffAt (hU.mem_nhds h0), fun hr => ?_⟩
  have h3 := i2 0 h0 r hr K fun ω => h2 hr ω r hr
  have h4 := (iteratedFDeriv ℝ r (fun θ : Fin r → ℝ => ∫ ω, f ω (moveCfg M T v θ q) ∂μ) 0).le_opNorm
    fun i => Pi.single i 1
  rw [Real.norm_eq_abs, Finset.prod_eq_one fun i _ => by rw [Pi.norm_single, norm_one], mul_one] at h4
  exact h4.trans h3

/-- The constant family. -/
lemma FamC8.one : FamC8 M T dist t dom (fun (_ : Ω) _ => 1) 1 := by
  have key : ∀ {r : ℕ} (θ : Fin r → ℝ) (k : ℕ), ‖iteratedFDeriv ℝ k (fun _ : Fin r → ℝ => (1 : ℝ)) θ‖ ≤ 1 := by
    intro r θ k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [norm_iteratedFDeriv_zero, norm_one]
    · rw [iteratedFDeriv_const_of_ne hk.ne']; simp
  exact fun r v _ q _ => ⟨⟨Set.univ, isOpen_univ, Set.mem_univ _, 1, fun ω =>
    ⟨contDiffOn_const, fun θ _ k _ => key θ k⟩⟩, fun _ ω k _ => key 0 k⟩

/-- Bounds of a product of functions with bounded derivatives. -/
lemma prod_deriv_le {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {g : ι → E → ℝ} {x : E}
    (hc : ∀ j ∈ s, ContDiffAt ℝ 8 (g j) x) {K : ι → ℝ}
    (hb : ∀ j ∈ s, ∀ k ≤ 8, ‖iteratedFDeriv ℝ k (g j) x‖ ≤ K j) {n : ℕ} (hn : n ≤ 8) :
    ‖iteratedFDeriv ℝ n (fun y => ∏ j ∈ s, g j y) x‖ ≤ ((s.card : ℝ) + 1) ^ 8 * ∏ j ∈ s, K j := by
  have hK : ∀ j ∈ s, 0 ≤ K j := fun j hj => (norm_nonneg _).trans (hb j hj 0 (by norm_num))
  have hP : 0 ≤ ∏ j ∈ s, K j := Finset.prod_nonneg hK
  refine (norm_iteratedFDeriv_prod_le_at s g hc hn).trans ?_
  calc ∑ p ∈ s.sym n, ((Multiset.countPerms (p : Multiset ι) : ℕ) : ℝ) *
        ∏ j ∈ s, ‖iteratedFDeriv ℝ ((p : Multiset ι).count j) (g j) x‖
      ≤ ∑ p ∈ s.sym n, ((Multiset.countPerms (p : Multiset ι) : ℕ) : ℝ) * ∏ j ∈ s, K j := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        refine prod_le_prod_nonneg _ (fun j _ => norm_nonneg _) fun j hj => hb j hj _ ?_
        refine (Multiset.count_le_card j _).trans ?_
        rw [Sym.card_coe]; exact hn
    _ = (s.card : ℝ) ^ n * ∏ j ∈ s, K j := by
        rw [← Finset.sum_mul]
        congr 1
        have h1 := sum_sym_countPerms s n
        exact_mod_cast h1
    _ ≤ ((s.card : ℝ) + 1) ^ 8 * ∏ j ∈ s, K j := by
        refine mul_le_mul_of_nonneg_right ?_ hP
        calc (s.card : ℝ) ^ n ≤ ((s.card : ℝ) + 1) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) n
          _ ≤ ((s.card : ℝ) + 1) ^ 8 := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ _)]) hn

/-- Finite products of families. -/
theorem FamC8.prod {ι : Type*} (s : Finset ι) {f : ι → Ω → (S → M.G) → ℝ} {K : ι → ℝ}
    (h : ∀ j ∈ s, FamC8 M T dist t dom (f j) (K j)) :
    FamC8 M T dist t dom (fun ω q => ∏ j ∈ s, f j ω q) (((s.card : ℝ) + 1) ^ 8 * ∏ j ∈ s, K j) := by
  intro r v hv q hq
  have h1 : ∀ j ∈ s, ∃ U : Set (Fin r → ℝ), IsOpen U ∧ (0 : Fin r → ℝ) ∈ U ∧ ∃ K' : ℝ, ∀ ω,
      ContDiffOn ℝ 8 (fun θ => f j ω (moveCfg M T v θ q)) U ∧
      ∀ θ ∈ U, ∀ k ≤ 8, ‖iteratedFDeriv ℝ k (fun θ => f j ω (moveCfg M T v θ q)) θ‖ ≤ K' :=
    fun j hj => (h j hj r v hv q hq).1
  choose! U hUo hU0 K' hK' using h1
  have hW : IsOpen (⋂ j ∈ s, U j) := isOpen_biInter_finset hUo
  have hW0 : (0 : Fin r → ℝ) ∈ ⋂ j ∈ s, U j := Set.mem_iInter₂.mpr hU0
  have hin : ∀ θ ∈ ⋂ j ∈ s, U j, ∀ j ∈ s, θ ∈ U j := fun θ hθ => Set.mem_iInter₂.mp hθ
  refine ⟨⟨_, hW, hW0, ((s.card : ℝ) + 1) ^ 8 * ∏ j ∈ s, K' j, fun ω => ⟨?_, fun θ hθ k hk => ?_⟩⟩,
    fun hr ω k hk => ?_⟩
  · exact contDiffOn_prod fun j hj => ((hK' j hj ω).1).mono fun θ hθ => hin θ hθ j hj
  · exact prod_deriv_le s (g := fun j θ => f j ω (moveCfg M T v θ q))
      (fun j hj => ((hK' j hj ω).1).contDiffAt ((hUo j hj).mem_nhds (hin θ hθ j hj)))
      (fun j hj i hi => (hK' j hj ω).2 θ (hin θ hθ j hj) i hi) hk
  · exact prod_deriv_le s (g := fun j θ => f j ω (moveCfg M T v θ q))
      (fun j hj => ((hK' j hj ω).1).contDiffAt ((hUo j hj).mem_nhds (hU0 j hj)))
      (fun j hj i hi => (h j hj r v hv q hq).2 hr ω i hi) hk

/-! ### 3. Letters -/

/-- Derivatives of `x ↦ exp(-c x) - 1` for `0 ≤ c ≤ 1`. -/
lemma expSub_deriv_le {c x : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y : ℝ => Real.exp (-(c * y)) - 1) x‖ ≤ c * ((|x| + 1) * Real.exp |x|) := by
  have he : Real.exp (-(c * x)) ≤ Real.exp |x| := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : -(c * x) ≤ c * |x| := by nlinarith [neg_abs_le x]
    exact h1.trans (mul_le_of_le_one_left (abs_nonneg x) hc1)
  have h1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    -- mean value bound
    have h2 : |Real.exp (-(c * x)) - 1| ≤ |c * x| * Real.exp |c * x| := by
      rw [abs_le]
      have h3 := Real.add_one_le_exp (-(c * x))
      have h4 := Real.add_one_le_exp (c * x)
      have h5 : 1 ≤ Real.exp |c * x| := Real.one_le_exp (abs_nonneg _)
      constructor
      · nlinarith [le_abs_self (c * x), abs_nonneg (c * x)]
      · have h6 : Real.exp (-(c * x)) ≤ Real.exp |c * x| := Real.exp_le_exp.mpr (neg_le_abs _)
        have h7 : Real.exp (-(c * x)) * (1 + c * x) ≤ 1 := by
          calc _ ≤ Real.exp (-(c * x)) * Real.exp (c * x) :=
                mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add]; simp
        have h8 : -(c * x) * Real.exp (-(c * x)) ≤ |c * x| * Real.exp |c * x| :=
          (mul_le_mul_of_nonneg_right (neg_le_abs _) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_left h6 (abs_nonneg _))
        nlinarith
    have h3 : |c * x| ≤ |x| := by
      rw [abs_mul, abs_of_nonneg hc]; exact mul_le_of_le_one_left (abs_nonneg x) hc1
    calc _ ≤ |c * x| * Real.exp |c * x| := h2
      _ ≤ (c * |x|) * Real.exp |x| := by
          refine mul_le_mul (le_of_eq ?_) (Real.exp_le_exp.mpr h3) (Real.exp_pos _).le (by positivity)
          rw [abs_mul, abs_of_nonneg hc]
      _ ≤ c * ((|x| + 1) * Real.exp |x|) := by
          have : 0 ≤ c * Real.exp |x| := by positivity
          nlinarith
  · have h2 : (fun y : ℝ => Real.exp (-(c * y)) - 1) = (fun y : ℝ => Real.exp (-c * y)) + fun _ => (-1 : ℝ) := by
      funext y; simp only [Pi.add_apply]; ring_nf
    have h3 : ContDiff ℝ k fun y : ℝ => Real.exp (-c * y) := by fun_prop
    rw [h2, iteratedFDeriv_add_apply h3.contDiffAt contDiffAt_const, iteratedFDeriv_const_of_ne hk.ne',
      Pi.zero_apply, add_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul,
      Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg hc, abs_of_pos (Real.exp_pos _)]
    have h4 : c ^ k ≤ c := by
      calc c ^ k ≤ c ^ 1 := pow_le_pow_of_le_one hc hc1 hk
        _ = c := pow_one c
    have h5 : Real.exp (-c * x) ≤ Real.exp |x| := by rw [neg_mul]; exact he
    refine (mul_le_mul h4 h5 (Real.exp_pos _).le hc).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc
    nlinarith [abs_nonneg x, Real.exp_pos |x|]

lemma expSub_smooth (c : ℝ) : ContDiff ℝ 8 fun y : ℝ => Real.exp (-(c * y)) - 1 := by fun_prop

/-- Derivatives of a letter at one point. -/
lemma letter_deriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E} {κ u : ℝ}
    (hκ : 0 < κ) (hu : 0 ≤ u) (huκ : u * κ ≤ 1) (hf : ContDiffAt ℝ 8 f x)
    (hb : ∀ k ≤ 8, ‖iteratedFDeriv ℝ k f x‖ ≤ κ) {k : ℕ} (hk : k ≤ 8) :
    ‖iteratedFDeriv ℝ k (fun y => Real.exp (-(u * f y)) - 1) x‖ ≤ 40320 * (6 * (u * κ)) := by
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hk
  let φ : E → ℝ := fun y => κ⁻¹ * f y
  have hφ : ContDiffAt ℝ 8 φ x := contDiffAt_const.mul hf
  have hφb : ∀ i ≤ 8, ‖iteratedFDeriv ℝ i φ x‖ ≤ 1 := fun i hi => by
    have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hi
    have h1 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := i) (a := κ⁻¹) (x := x) (hf.of_le hi')
    change ‖iteratedFDeriv ℝ i (κ⁻¹ • f) x‖ ≤ 1
    rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hκ, mul_one]
    exact hb i hi
  have hx : |φ x| ≤ 1 := by
    have h1 := hφb 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  have heq : (fun y => Real.exp (-(u * f y)) - 1) = (fun y : ℝ => Real.exp (-(u * κ * y)) - 1) ∘ φ := by
    funext y
    simp only [Function.comp, φ]
    congr 3
    field_simp
  rw [heq]
  have h2 := norm_iteratedFDeriv_comp_at (n := k) hk (expSub_smooth (u * κ)).contDiffAt hφ
    (C := 6 * (u * κ)) (D := 1) (fun i _ => ?_) (fun i _ hi => by rw [one_pow]; exact hφb i (hi.trans hk))
  · refine h2.trans ?_
    rw [one_pow, mul_one]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (Nat.factorial_le hk).trans (le_of_eq (by decide))
  · refine (expSub_deriv_le (by positivity) huκ i).trans ?_
    have h3 : (|φ x| + 1) * Real.exp |φ x| ≤ 6 := by
      have h4 : Real.exp |φ x| ≤ 3 := (Real.exp_le_exp.mpr hx).trans (by linarith [Real.exp_one_lt_d9])
      nlinarith [abs_nonneg (φ x), Real.exp_pos |φ x|]
    calc u * κ * ((|φ x| + 1) * Real.exp |φ x|) ≤ u * κ * 6 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring

/-- **The letters of a small family.** -/
theorem FamC8.expSub {f : Ω → (S → M.G) → ℝ} {κ u : ℝ} (hκ : 0 < κ) (hu : 0 ≤ u) (huκ : u * κ ≤ 1)
    (h : FamC8 M T dist t dom f κ) :
    FamC8 M T dist t dom (fun ω q => Real.exp (-(u * f ω q)) - 1) (40320 * (6 * (u * κ))) := by
  intro r v hv q hq
  obtain ⟨⟨U, hU, h0, K', hK'⟩, h2⟩ := h r v hv q hq
  refine ⟨⟨U, hU, h0, ?_⟩, fun hr ω k hk => ?_⟩
  · -- crude bounds near the configuration
    set A : ℝ := max 1 (max 1 K' * max 1 u) with hA
    refine ⟨40320 * ((1 + 1) * (A * ((A + 1) * Real.exp A)) + 1) * A ^ 8, fun ω => ⟨?_, fun θ hθ k hk => ?_⟩⟩
    · exact (expSub_smooth u).comp_contDiffOn (hK' ω).1
    · have hA1 : 1 ≤ A := le_max_left _ _
      have hc := ((hK' ω).1).contDiffAt (hU.mem_nhds hθ)
      have hbK := (hK' ω).2 θ hθ
      set g : (Fin r → ℝ) → ℝ := fun θ => u * f ω (moveCfg M T v θ q) with hg
      have hgc : ContDiffAt ℝ 8 g θ := contDiffAt_const.mul hc
      have hKA : u * max 1 K' ≤ A := by
        refine le_trans ?_ (le_max_right _ _)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      have hgb : ∀ i ≤ 8, ‖iteratedFDeriv ℝ i g θ‖ ≤ A := fun i hi => by
        have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hi
        have h1 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := i) (a := u) (x := θ) (hc.of_le hi')
        change ‖iteratedFDeriv ℝ i (u • fun θ => f ω (moveCfg M T v θ q)) θ‖ ≤ A
        rw [h1, norm_smul, Real.norm_of_nonneg hu]
        exact (mul_le_mul_of_nonneg_left ((hbK i hi).trans (le_max_right _ _)) hu).trans hKA
      have hgx : |g θ| ≤ A := by
        have h1 := hgb 0 (by norm_num)
        rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
      have heq : (fun θ => Real.exp (-(u * f ω (moveCfg M T v θ q))) - 1) =
          (fun y : ℝ => Real.exp (-(1 * y)) - 1) ∘ g := by
        funext θ; simp [hg]
      rw [heq]
      have h3 := norm_iteratedFDeriv_comp_at (n := k) hk (expSub_smooth 1).contDiffAt hgc
        (C := (1 + 1) * (A * ((A + 1) * Real.exp A)) + 1) (D := A) (fun i _ => ?_)
        (fun i hi1 hi => (hgb i (hi.trans hk)).trans (le_self_pow₀ hA1 (by omega)))
      · refine h3.trans ?_
        refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity)) (pow_le_pow_right₀ hA1 hk)
          (by positivity) (by positivity)
        exact_mod_cast (Nat.factorial_le hk).trans (le_of_eq (by decide))
      · refine (expSub_deriv_le zero_le_one le_rfl i).trans ?_
        rw [one_mul]
        have h4 : (|g θ| + 1) * Real.exp |g θ| ≤ (A + 1) * Real.exp A :=
          mul_le_mul (by linarith) (Real.exp_le_exp.mpr hgx) (Real.exp_pos _).le (by positivity)
        have h5 : 0 ≤ (A + 1) * Real.exp A := by positivity
        nlinarith
  · exact letter_deriv_le hκ hu huκ (((hK' ω).1).contDiffAt (hU.mem_nhds h0)) (fun i hi => h2 hr ω i hi) hk

end Fam

end PCMMassGap
