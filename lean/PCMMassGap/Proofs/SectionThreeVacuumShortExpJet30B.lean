-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumPoly30B
public import PCMMassGap.Proofs.SectionThreeVacuumParam30B
public import PCMMassGap.Proofs.SectionThreeOrbitExpect30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexJet30B
import Mathlib

/-!
# Section 3, the vacuum part: connected expectations of functions with eight derivatives

* `vacx_jet_integral`: a mean of functions with integrable bounds of eight derivatives.
* `vacx_cexp_jet`: if the factors are bounded in `L⁴` with eight derivatives and change by `δ` in `L⁴`, the connected
  expectation changes by `C δ`, with eight derivatives. The constant depends on nothing else.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Topology
open MeasureTheory Classical Filter

/-! ### 1. Rules -/

section Rules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E}

lemma vacx_jet_iff {f : E → ℝ} {K : ℝ} : JetLe D K f ↔ ∀ y ∈ D, EnvJet f y 1 K := by
  unfold JetLe EnvJet
  simp only [one_pow, one_mul]

lemma vacx_jet_const {c K : ℝ} (h : |c| ≤ K) : JetLe D K fun _ : E => c :=
  vacx_jet_iff.mpr fun _ _ => envv_jet_const zero_le_one c (by rwa [Real.norm_eq_abs])

lemma vacx_jet_neg {f : E → ℝ} {K : ℝ} (h : JetLe D K f) : JetLe D K fun y => -f y :=
  vacx_jet_iff.mpr fun y hy => envv_jet_neg (vacx_jet_iff.mp h y hy)

lemma vacx_jet_sub {f g : E → ℝ} {K K' : ℝ} (h : JetLe D K f) (h' : JetLe D K' g) :
    JetLe D (K + K') fun y => f y - g y :=
  vacx_jet_iff.mpr fun y hy => envv_jet_sub (vacx_jet_iff.mp h y hy) (vacx_jet_iff.mp h' y hy)

lemma vacx_jet_abs {f : E → ℝ} {K : ℝ} (h : JetLe D K f) {y : E} (hy : y ∈ D) : |f y| ≤ K := by
  have h1 := envv_jet_size (vacx_jet_iff.mp h y hy)
  rwa [Real.norm_eq_abs] at h1

lemma vacx_jet_mul {f g : E → ℝ} {K K' : ℝ} (h : JetLe D K f) (h' : JetLe D K' g) :
    JetLe D (256 * (K * K')) fun y => f y * g y :=
  vacx_jet_iff.mpr fun y hy => envv_jet_mul zero_le_one (vacx_jet_iff.mp h y hy) (vacx_jet_iff.mp h' y hy)

variable {κ : Type*} [DecidableEq κ] {f h : κ → E → ℝ} {A Δ : κ → ℝ}

lemma vacx_jet_prod (S : Finset κ) (hf : ∀ t ∈ S, JetLe D (A t) (f t)) :
    JetLe D (256 ^ S.card * ∏ t ∈ S, A t) fun y => ∏ t ∈ S, f t y := by
  induction S using Finset.induction_on with
  | empty => simpa using vacx_jet_const (D := D) (c := 1) (K := 1) (by simp)
  | insert a S ha ih =>
    have h1 := vacx_jet_mul (hf a (Finset.mem_insert_self _ _)) (ih fun t ht => hf t (Finset.mem_insert_of_mem ht))
    refine (h1.mono (le_of_eq ?_)).congr fun y => Finset.prod_insert ha
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha]; ring

lemma vacx_jet_prod_sub (S : Finset κ) (hf : ∀ t ∈ S, JetLe D (A t) (f t)) (hh : ∀ t ∈ S, JetLe D (A t) (h t))
    (hd : ∀ t ∈ S, JetLe D (Δ t) fun y => f t y - h t y) :
    JetLe D (256 ^ S.card * ∑ s ∈ S, Δ s * ∏ t ∈ S.erase s, A t) fun y => ∏ t ∈ S, f t y - ∏ t ∈ S, h t y := by
  induction S using Finset.induction_on with
  | empty => simpa using vacx_jet_const (D := D) (c := 0) (K := 0) (by simp)
  | insert a S ha ih =>
    have hs : ∀ t ∈ S, t ∈ insert a S := fun t ht => Finset.mem_insert_of_mem ht
    have h1 := vacx_jet_mul (hd a (Finset.mem_insert_self _ _)) (vacx_jet_prod S fun t ht => hf t (hs t ht))
    have h2 := vacx_jet_mul (hh a (Finset.mem_insert_self _ _)) (ih (fun t ht => hf t (hs t ht))
      (fun t ht => hh t (hs t ht)) fun t ht => hd t (hs t ht))
    refine ((h1.add h2).mono (le_of_eq ?_)).congr fun y => ?_
    · rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Finset.erase_insert ha]
      have h3 : ∑ s ∈ S, Δ s * ∏ t ∈ (insert a S).erase s, A t = A a * ∑ s ∈ S, Δ s * ∏ t ∈ S.erase s, A t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs' => ?_
        have hsa : a ≠ s := fun h => ha (h ▸ hs')
        rw [Finset.erase_insert_of_ne hsa, Finset.prod_insert fun h => ha (Finset.mem_of_mem_erase h)]
        ring
      rw [h3]; ring
    · rw [Finset.prod_insert ha, Finset.prod_insert ha]; ring

end Rules

/-! ### 2. Products of at most four numbers -/

lemma vacx_prod_le_four {κ : Type*} (S : Finset κ) (hS : S.card ≤ 4) {x : κ → ℝ} (hx : ∀ t ∈ S, 0 ≤ x t) :
    ∏ t ∈ S, x t ≤ 1 + ∑ t ∈ S, x t ^ 4 := by
  set W := 1 + ∑ t ∈ S, x t ^ 4 with hW
  have hs : 0 ≤ ∑ t ∈ S, x t ^ 4 := Finset.sum_nonneg fun t _ => by positivity
  have hW1 : 1 ≤ W := by linarith
  set w := W ^ (1 / 4 : ℝ) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow hW1 (by norm_num)
  have hw4 : w ^ 4 = W := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have h1 : ∀ t ∈ S, x t ≤ w := fun t ht => by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by linarith) ?_
    rw [hw4, hW]
    have := Finset.single_le_sum (f := fun t => x t ^ 4) (fun t _ => by positivity) ht
    linarith
  calc ∏ t ∈ S, x t ≤ ∏ _t ∈ S, w := prod_le_prod_nonneg _ (fun t ht => hx t ht) h1
    _ = w ^ S.card := by rw [Finset.prod_const]
    _ ≤ w ^ 4 := pow_le_pow_right₀ hw1 hS
    _ = W := hw4

/-! ### 3. Means -/

section Mean

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Derivatives of a mean, with an integrable bound. -/
theorem vacx_integral_param {κ : Type} [Fintype κ] (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {U : Set (κ → ℝ)}, IsOpen U → ∀ {g : (κ → ℝ) → Ω → F} {K : Ω → ℝ}, Integrable K μ →
    (∀ θ ∈ U, AEStronglyMeasurable (g θ) μ) → (∀ ω, ContDiffOn ℝ n (fun θ => g θ ω) U) →
    (∀ k ≤ n, ∀ θ ∈ U, ∀ ω, ‖iteratedFDeriv ℝ k (fun θ => g θ ω) θ‖ ≤ K ω) →
    ContDiffOn ℝ n (fun θ => ∫ ω, g θ ω ∂μ) U ∧
      ∀ θ ∈ U, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun θ => ∫ ω, g θ ω ∂μ) θ‖ ≤ ∫ ω, K ω ∂μ := by
  induction n with
  | zero =>
    intro F _ _ _ U hU g K hK hm hc hb
    have hb0 : ∀ θ ∈ U, ∀ ω, ‖g θ ω‖ ≤ K ω := fun θ hθ ω => by
      have h := hb 0 le_rfl θ hθ ω
      rwa [norm_iteratedFDeriv_zero] at h
    refine ⟨?_, fun θ hθ k hk => ?_⟩
    · rw [Nat.cast_zero, contDiffOn_zero]
      exact continuousOn_of_dominated hm (fun θ hθ => Eventually.of_forall (hb0 θ hθ)) hK
        (Eventually.of_forall fun ω => (hc ω).continuousOn)
    · obtain rfl : k = 0 := by omega
      rw [norm_iteratedFDeriv_zero]
      exact norm_integral_le_of_norm_le hK (Eventually.of_forall (hb0 θ hθ))
  | succ n ih =>
    intro F _ _ _ U hU g K hK hm hc hb
    have hdiff : ∀ ω, DifferentiableOn ℝ (fun θ => g θ ω) U := fun ω =>
      (hc ω).differentiableOn (by exact_mod_cast Nat.succ_ne_zero n)
    let g' : (κ → ℝ) → Ω → ((κ → ℝ) →L[ℝ] F) := fun θ ω => fderiv ℝ (fun θ => g θ ω) θ
    have hm' : ∀ θ ∈ U, AEStronglyMeasurable (g' θ) μ := fun θ hθ => aesm_fderiv hU hm hdiff hθ
    have hc' : ∀ ω, ContDiffOn ℝ n (fun θ => g' θ ω) U := fun ω =>
      ((contDiffOn_succ_iff_fderiv_of_isOpen hU).mp (by exact_mod_cast hc ω)).2.2
    have hb' : ∀ k ≤ n, ∀ θ ∈ U, ∀ ω, ‖iteratedFDeriv ℝ k (fun θ => g' θ ω) θ‖ ≤ K ω := fun k hk θ hθ ω => by
      rw [norm_iteratedFDeriv_fderiv]; exact hb (k + 1) (by omega) θ hθ ω
    have hK0 : ∀ θ ∈ U, ∀ ω, ‖g θ ω‖ ≤ K ω := fun θ hθ ω => by
      have h := hb 0 (by omega) θ hθ ω
      rwa [norm_iteratedFDeriv_zero] at h
    have hK' : ∀ θ ∈ U, ∀ ω, ‖g' θ ω‖ ≤ K ω := fun θ hθ ω => by
      have h := hb' 0 (by omega) θ hθ ω
      rwa [norm_iteratedFDeriv_zero] at h
    have hder : ∀ θ ∈ U, HasFDerivAt (fun θ => ∫ ω, g θ ω ∂μ) (∫ ω, g' θ ω ∂μ) θ := by
      intro θ hθ
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := U) (bound := K)
        (hU.mem_nhds hθ) ?_ ?_ (hm' θ hθ) (Eventually.of_forall fun ω θ' hθ' => hK' θ' hθ' ω) hK
        (Eventually.of_forall fun ω θ' hθ' => ((hdiff ω).differentiableAt (hU.mem_nhds hθ')).hasFDerivAt)
      · filter_upwards [hU.mem_nhds hθ] with θ' hθ' using hm θ' hθ'
      · exact hK.mono' (hm θ hθ) (Eventually.of_forall (hK0 θ hθ))
    obtain ⟨i1, i2⟩ := ih hU (g := g') hK hm' hc' hb'
    have heq : ∀ θ ∈ U, fderiv ℝ (fun θ => ∫ ω, g θ ω ∂μ) θ = ∫ ω, g' θ ω ∂μ := fun θ hθ => (hder θ hθ).fderiv
    refine ⟨?_, fun θ hθ k hk => ?_⟩
    · have h1 : ContDiffOn ℝ (n + 1) (fun θ => ∫ ω, g θ ω ∂μ) U := by
        rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
        exact ⟨fun θ hθ => (hder θ hθ).differentiableAt.differentiableWithinAt,
          fun h => absurd h (by simp), i1.congr heq⟩
      exact_mod_cast h1
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [norm_iteratedFDeriv_zero]
        exact norm_integral_le_of_norm_le hK (Eventually.of_forall (hK0 θ hθ))
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [← norm_iteratedFDeriv_fderiv]
        have h1 : fderiv ℝ (fun θ => ∫ ω, g θ ω ∂μ) =ᶠ[𝓝 θ] fun θ => ∫ ω, g' θ ω ∂μ := by
          filter_upwards [hU.mem_nhds hθ] with θ' hθ' using heq θ' hθ'
        rw [(h1.iteratedFDeriv ℝ j).eq_of_nhds]
        exact i2 θ hθ j (by omega)

/-- Fields as functions of one index. -/
noncomputable def vacxCurry (B : Type) [Fintype B] (d : ℕ) : (B × Fin d → ℝ) ≃ₗᵢ[ℝ] (B → Fin d → ℝ) :=
  { LinearEquiv.curry ℝ ℝ B (Fin d) with
    norm_map' := fun y => by
      refine le_antisymm ?_ ?_
      · refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun x => (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr
          fun a => norm_le_pi_norm y (x, a)
      · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun p => ?_
        exact (norm_le_pi_norm ((LinearEquiv.curry ℝ ℝ B (Fin d)) y p.1) p.2).trans
          (norm_le_pi_norm ((LinearEquiv.curry ℝ ℝ B (Fin d)) y) p.1) }

/-- **Eight derivatives of a mean.** -/
theorem vacx_jet_integral {B : Type} [Fintype B] {d : ℕ} {D : Set (B → Fin d → ℝ)} (hD : IsOpen D)
    {f : Ω → (B → Fin d → ℝ) → ℝ} {K : Ω → ℝ} (hK : Integrable K μ)
    (hm : ∀ y ∈ D, AEStronglyMeasurable (fun ω => f ω y) μ) (h : ∀ ω, JetLe D (K ω) (f ω)) :
    JetLe D (∫ ω, K ω ∂μ) fun y => ∫ ω, f ω y ∂μ := by
  let e := vacxCurry B d
  have hU : IsOpen (e ⁻¹' D) := hD.preimage e.continuous
  obtain ⟨h1, h2⟩ := vacx_integral_param (μ := μ) 8 hU (g := fun θ ω => f ω (e θ)) hK (fun θ hθ => hm _ hθ)
    (fun ω => fun θ hθ => (((h ω _ hθ).1.comp θ e.contDiff.contDiffAt)).contDiffWithinAt) fun k hk θ hθ ω => by
      have h3 := e.norm_iteratedFDeriv_comp_right (f ω) θ k
      change ‖iteratedFDeriv ℝ k (f ω ∘ e) θ‖ ≤ _
      rw [h3]
      exact (h ω _ hθ).2 k hk
  intro y hy
  have hy' : e.symm y ∈ e ⁻¹' D := by
    change e (e.symm y) ∈ D
    rwa [e.apply_symm_apply]
  have hfun : (fun y => ∫ ω, f ω y ∂μ) = (fun θ => ∫ ω, f ω (e θ) ∂μ) ∘ e.symm := by
    funext z; simp only [Function.comp_apply, e.apply_symm_apply]
  rw [hfun]
  refine ⟨(h1.contDiffAt (hU.mem_nhds hy')).comp y e.symm.contDiff.contDiffAt, fun k hk => ?_⟩
  rw [e.symm.norm_iteratedFDeriv_comp_right]
  exact h2 _ hy' k hk

end Mean

/-! ### 4. Connected expectations -/

section Conn

/-- Bounds of connected parts with eight derivatives. -/
lemma vacx_ursell_jet (n : ℕ) (K : ℝ) (hK : 1 ≤ K) : ∀ k : ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {δ : ℝ}, 0 ≤ δ →
    ∀ (N N' P P' : E → Finset (Fin n) → ℝ), (∀ S, JetLe D K fun y => N y S) → (∀ S, JetLe D K fun y => N' y S) →
      (∀ S, JetLe D K fun y => P y S) → (∀ S, JetLe D K fun y => P' y S) →
      (∀ S, JetLe D (K * δ) fun y => N y S - N' y S) → (∀ S, JetLe D (K * δ) fun y => P y S - P' y S) →
      ∀ S : Finset (Fin n), S.card ≤ k → JetLe D C (fun y => ursell (N y) (P y) S) ∧
        JetLe D C (fun y => ursell (N' y) (P' y) S) ∧
        JetLe D (C * δ) fun y => ursell (N y) (P y) S - ursell (N' y) (P' y) S := by
  intro k
  induction k with
  | zero =>
    refine ⟨K, hK, fun {E _ _ D δ} hδ N N' P P' h1 h2 _ _ h5 _ S hS => ?_⟩
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    have h0 : ∀ N D : Finset (Fin n) → ℝ, ursell N D ∅ = N ∅ := fun N D => by
      rw [ursell_eq, Finset.sum_eq_zero fun T hT => absurd (Finset.mem_ssubsets.mp hT) (Finset.not_ssubset_empty T),
        sub_zero]
    simp only [h0]
    exact ⟨h1 _, h2 _, h5 _⟩
  | succ k ih =>
    obtain ⟨C, hC, ih⟩ := ih
    set W : ℝ := 2 ^ n * (256 * (C * K)) with hW
    have hW0 : 0 ≤ W := by positivity
    refine ⟨C + K + 2 * W, by linarith, fun {E _ _ D δ} hδ N N' P P' h1 h2 h3 h4 h5 h6 S hS => ?_⟩
    by_cases hSk : S.card ≤ k
    · obtain ⟨a1, a2, a3⟩ := ih hδ N N' P P' h1 h2 h3 h4 h5 h6 S hSk
      have hle : C ≤ C + K + 2 * W := by linarith
      exact ⟨a1.mono hle, a2.mono hle, a3.mono (mul_le_mul_of_nonneg_right hle hδ)⟩
    have hsub : ∀ T ∈ S.ssubsets, T.card ≤ k := fun T hT => by
      have := Finset.card_lt_card (Finset.mem_ssubsets.mp hT); omega
    have hcard : ((S.ssubsets.card : ℕ) : ℝ) ≤ 2 ^ n := by
      have h7 : S.ssubsets.card ≤ 2 ^ n := by
        refine (Finset.card_le_card (Finset.subset_univ _)).trans ?_
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      exact_mod_cast h7
    have hsum : ∀ X : ℝ, 0 ≤ X → ∑ _T ∈ S.ssubsets, X ≤ 2 ^ n * X := fun X hX => by
      rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard hX
    have hone : ∀ (N P : E → Finset (Fin n) → ℝ), (∀ S, JetLe D K fun y => N y S) → (∀ S, JetLe D K fun y => P y S) →
        (∀ T ∈ S.ssubsets, JetLe D C fun y => ursell (N y) (P y) T) →
        JetLe D (C + K + 2 * W) fun y => ursell (N y) (P y) S := fun N P hN hP hU => by
      have h8 := vacx_jet_sub (hN S) (JetLe.sum S.ssubsets fun T hT => vacx_jet_mul (hU T hT) (hP (S \ T)))
      refine (h8.mono ?_).congr fun y => ursell_eq _ _ S
      have h9 := hsum (256 * (C * K)) (by positivity)
      linarith
    refine ⟨hone N P h1 h3 fun T hT => (ih hδ N N' P P' h1 h2 h3 h4 h5 h6 T (hsub T hT)).1,
      hone N' P' h2 h4 fun T hT => (ih hδ N N' P P' h1 h2 h3 h4 h5 h6 T (hsub T hT)).2.1, ?_⟩
    have hterm : ∀ T ∈ S.ssubsets, JetLe D (2 * (256 * (C * K)) * δ) fun y =>
        ursell (N y) (P y) T * P y (S \ T) - ursell (N' y) (P' y) T * P' y (S \ T) := fun T hT => by
      obtain ⟨a1, a2, a3⟩ := ih hδ N N' P P' h1 h2 h3 h4 h5 h6 T (hsub T hT)
      refine (((vacx_jet_mul a3 (h3 (S \ T))).add (vacx_jet_mul a2 (h6 (S \ T)))).mono (le_of_eq (by ring))).congr
        fun y => by ring
    have h8 := vacx_jet_sub (h5 S) (JetLe.sum S.ssubsets hterm)
    refine (h8.mono ?_).congr fun y => ?_
    · have h9 := hsum (2 * (256 * (C * K)) * δ) (by positivity)
      calc _ ≤ K * δ + 2 ^ n * (2 * (256 * (C * K)) * δ) := by linarith
        _ = (K + 2 * W) * δ := by rw [hW]; ring
        _ ≤ (C + K + 2 * W) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ
    · rw [ursell_eq (N y), ursell_eq (N' y), Finset.sum_sub_distrib]; ring

/-- **Connected expectations are Lipschitz in `L⁴`, with eight derivatives.** -/
theorem vacx_cexp_jet (n : ℕ) (hn : n ≤ 3) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {B : Type} [Fintype B] {d : ℕ}
      {D : Set (B → Fin d → ℝ)}, IsOpen D → ∀ {δ : ℝ}, 0 < δ →
    ∀ (f h : Fin (n + 1) → Ω → (B → Fin d → ℝ) → ℝ) (A Δ : Fin (n + 1) → Ω → ℝ),
      (∀ t ω, 0 ≤ A t ω) → (∀ t ω, 0 ≤ Δ t ω) →
      (∀ t, Integrable (fun ω => A t ω ^ 4) μ) → (∀ t, ∫ ω, A t ω ^ 4 ∂μ ≤ 1) →
      (∀ t, Integrable (fun ω => Δ t ω ^ 4) μ) → (∀ t, ∫ ω, Δ t ω ^ 4 ∂μ ≤ δ ^ 4) →
      (∀ t, ∀ y ∈ D, AEStronglyMeasurable (fun ω => f t ω y) μ) →
      (∀ t, ∀ y ∈ D, AEStronglyMeasurable (fun ω => h t ω y) μ) →
      (∀ t ω, JetLe D (A t ω) (f t ω)) → (∀ t ω, JetLe D (A t ω) (h t ω)) →
      (∀ t ω, JetLe D (Δ t ω) fun y => f t ω y - h t ω y) →
      JetLe D (C * δ) fun y => cexp μ (fun t ω => f t ω y) - cexp μ fun t ω => h t ω y := by
  set K : ℝ := 256 ^ 4 * 40 with hK
  obtain ⟨C, hC, hU⟩ := vacx_ursell_jet n K (by rw [hK]; norm_num) n
  refine ⟨C, hC, fun {Ω _} μ _ {B _ d D} hD {δ} hδ f h A Δ hA0 hΔ0 hA hA1 hΔ hΔ1 hfm hhm hf hh hd => ?_⟩
  -- the factors as one product over a set of labels
  have hcard : ∀ S : Finset (Fin (n + 1)), S.card ≤ 4 := fun S =>
    (Finset.card_le_univ S).trans (by rw [Fintype.card_fin]; omega)
  have h256 : ∀ S : Finset (Fin (n + 1)), (256 : ℝ) ^ S.card ≤ 256 ^ 4 := fun S =>
    pow_le_pow_right₀ (by norm_num) (hcard S)
  let Q : Ω → ℝ := fun ω => 1 + ∑ t, A t ω ^ 4
  let Q' : Ω → ℝ := fun ω => 1 + ∑ t, A t ω ^ 4 + ∑ t, (δ ^ 4)⁻¹ * Δ t ω ^ 4
  have hQint : Integrable Q μ := (integrable_const 1).add (integrable_finsetSum _ fun t _ => hA t)
  have hQ'int : Integrable Q' μ := hQint.add (integrable_finsetSum _ fun t _ => (hΔ t).const_mul _)
  have hn1 : ((n : ℝ) + 1) ≤ 4 := by have : (n : ℝ) ≤ 3 := by exact_mod_cast hn
                                     linarith
  have hsumle : ∀ x : Fin (n + 1) → ℝ, (∀ t, x t ≤ 1) → ∑ t, x t ≤ 4 := fun x hx => by
    calc ∑ t, x t ≤ ∑ _t : Fin (n + 1), (1 : ℝ) := Finset.sum_le_sum fun t _ => hx t
      _ ≤ 4 := by simpa using hn1
  have hQ1 : ∫ ω, Q ω ∂μ ≤ 5 := by
    have h1 : ∫ ω, Q ω ∂μ = 1 + ∑ t, ∫ ω, A t ω ^ 4 ∂μ := by
      rw [integral_add (integrable_const 1) (integrable_finsetSum _ fun t _ => hA t), integral_finsetSum _ fun t _ => hA t]
      simp
    rw [h1]; linarith [hsumle _ hA1]
  have hQ'1 : ∫ ω, Q' ω ∂μ ≤ 9 := by
    have h1 : ∫ ω, Q' ω ∂μ = ∫ ω, Q ω ∂μ + ∑ t, (δ ^ 4)⁻¹ * ∫ ω, Δ t ω ^ 4 ∂μ := by
      have h2 := integral_add hQint (integrable_finsetSum (μ := μ) Finset.univ fun t _ => (hΔ t).const_mul (δ ^ 4)⁻¹)
      rw [integral_finsetSum _ fun t _ => (hΔ t).const_mul _] at h2
      simp only [integral_const_mul] at h2
      exact h2
    have h3 : ∑ t, (δ ^ 4)⁻¹ * ∫ ω, Δ t ω ^ 4 ∂μ ≤ 4 := hsumle _ fun t => by
      rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact hΔ1 t
    linarith
  have hQ0 : ∀ ω, 0 ≤ Q ω := fun ω => add_nonneg zero_le_one (Finset.sum_nonneg fun t _ => by positivity)
  -- one product
  have hprodle : ∀ (S : Finset (Fin (n + 1))) ω, 256 ^ S.card * ∏ t ∈ S, A t ω ≤ 256 ^ 4 * Q ω := fun S ω => by
    refine mul_le_mul (h256 S) ?_ (Finset.prod_nonneg fun t _ => hA0 t ω) (by positivity)
    refine (vacx_prod_le_four S (hcard S) fun t _ => hA0 t ω).trans ?_
    exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun t _ _ => by positivity) 1
  have hdiffle : ∀ (S : Finset (Fin (n + 1))) ω,
      256 ^ S.card * ∑ s ∈ S, Δ s ω * ∏ t ∈ S.erase s, A t ω ≤ 256 ^ 4 * (4 * (δ * Q' ω)) := fun S ω => by
    have h1 : ∀ s ∈ S, Δ s ω * ∏ t ∈ S.erase s, A t ω ≤ δ * Q' ω := fun s hs => by
      let x : Fin (n + 1) → ℝ := Function.update (fun t => A t ω) s (δ⁻¹ * Δ s ω)
      have hx0 : ∀ t, 0 ≤ x t := fun t => by
        by_cases hts : t = s
        · subst hts; simp only [x, Function.update_self]; exact mul_nonneg (inv_nonneg.mpr hδ.le) (hΔ0 _ _)
        · simp only [x, Function.update_of_ne hts]; exact hA0 _ _
      have h2 := vacx_prod_le_four S (hcard S) fun t _ => hx0 t
      have h3 : ∏ t ∈ S, x t = δ⁻¹ * Δ s ω * ∏ t ∈ S.erase s, A t ω := by
        rw [← Finset.mul_prod_erase S x hs]
        congr 1
        · simp only [x, Function.update_self]
        · exact Finset.prod_congr rfl fun t ht => by
            simp only [x, Function.update_of_ne (Finset.ne_of_mem_erase ht)]
      have h4 : ∑ t ∈ S, x t ^ 4 ≤ ∑ t, A t ω ^ 4 + ∑ t, (δ ^ 4)⁻¹ * Δ t ω ^ 4 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun t _ _ => pow_nonneg (hx0 t) 4).trans ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun t _ => ?_
        have i1 : 0 ≤ A t ω ^ 4 := pow_nonneg (hA0 _ _) 4
        have i2 : 0 ≤ (δ ^ 4)⁻¹ * Δ t ω ^ 4 := mul_nonneg (by positivity) (pow_nonneg (hΔ0 _ _) 4)
        by_cases hts : t = s
        · subst hts
          simp only [x, Function.update_self]
          rw [mul_pow, inv_pow]; linarith
        · simp only [x, Function.update_of_ne hts]; linarith
      rw [h3] at h2
      have h5 : δ⁻¹ * Δ s ω * ∏ t ∈ S.erase s, A t ω ≤ Q' ω := by
        refine h2.trans ?_
        change _ ≤ 1 + ∑ t, A t ω ^ 4 + ∑ t, (δ ^ 4)⁻¹ * Δ t ω ^ 4
        linarith
      calc Δ s ω * ∏ t ∈ S.erase s, A t ω = δ * (δ⁻¹ * Δ s ω * ∏ t ∈ S.erase s, A t ω) := by field_simp
        _ ≤ δ * Q' ω := mul_le_mul_of_nonneg_left h5 hδ.le
    have hQ'0 : 0 ≤ δ * Q' ω := mul_nonneg hδ.le (add_nonneg (hQ0 ω)
      (Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (pow_nonneg (hΔ0 _ _) 4)))
    refine mul_le_mul (h256 S) ?_ (Finset.sum_nonneg fun s _ => mul_nonneg (hΔ0 _ _)
      (Finset.prod_nonneg fun t _ => hA0 _ _)) (by positivity)
    calc _ ≤ ∑ _s ∈ S, δ * Q' ω := Finset.sum_le_sum h1
      _ = S.card * (δ * Q' ω) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (δ * Q' ω) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard S) hQ'0
  -- moments
  have hmom : ∀ (f : Fin (n + 1) → Ω → (B → Fin d → ℝ) → ℝ), (∀ t, ∀ y ∈ D, AEStronglyMeasurable (fun ω => f t ω y) μ) →
      (∀ t ω, JetLe D (A t ω) (f t ω)) → ∀ S : Finset (Fin (n + 1)),
        JetLe D K fun y => ∫ ω, ∏ t ∈ S, f t ω y ∂μ := fun f hfm hf S => by
    have h1 := vacx_jet_integral (μ := μ) hD (f := fun ω y => ∏ t ∈ S, f t ω y) (hQint.const_mul (256 ^ 4))
      (fun y hy => Finset.aestronglyMeasurable_fun_prod S fun t _ => hfm t y hy)
      fun ω => (vacx_jet_prod S fun t _ => hf t ω).mono (hprodle S ω)
    refine h1.mono ?_
    rw [integral_const_mul, hK]; nlinarith
  have hmomd : ∀ S : Finset (Fin (n + 1)), JetLe D (K * δ) fun y =>
      ∫ ω, ∏ t ∈ S, f t ω y ∂μ - ∫ ω, ∏ t ∈ S, h t ω y ∂μ := fun S => by
    have h1 := vacx_jet_integral (μ := μ) hD (f := fun ω y => ∏ t ∈ S, f t ω y - ∏ t ∈ S, h t ω y)
      (((hQ'int.const_mul δ).const_mul 4).const_mul (256 ^ 4))
      (fun y hy => (Finset.aestronglyMeasurable_fun_prod S fun t _ => hfm t y hy).sub
        (Finset.aestronglyMeasurable_fun_prod S fun t _ => hhm t y hy))
      fun ω => (vacx_jet_prod_sub S (fun t _ => hf t ω) (fun t _ => hh t ω) fun t _ => hd t ω).mono (hdiffle S ω)
    intro y hy
    have hint : ∀ (f : Fin (n + 1) → Ω → (B → Fin d → ℝ) → ℝ),
        (∀ t, ∀ y ∈ D, AEStronglyMeasurable (fun ω => f t ω y) μ) → (∀ t ω, JetLe D (A t ω) (f t ω)) → ∀ y ∈ D,
          Integrable (fun ω => ∏ t ∈ S, f t ω y) μ := fun f hfm hf y hy =>
      (hQint.const_mul (256 ^ 4)).mono' (Finset.aestronglyMeasurable_fun_prod S fun t _ => hfm t y hy)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]
          exact vacx_jet_abs ((vacx_jet_prod S fun t _ => hf t ω).mono (hprodle S ω)) hy)
    have h2 : (fun y => ∫ ω, ∏ t ∈ S, f t ω y ∂μ - ∫ ω, ∏ t ∈ S, h t ω y ∂μ) =ᶠ[𝓝 y]
        fun y => ∫ ω, (∏ t ∈ S, f t ω y - ∏ t ∈ S, h t ω y) ∂μ := by
      filter_upwards [hD.mem_nhds hy] with z hz
      rw [integral_sub (hint f hfm hf z hz) (hint h hhm hh z hz)]
    have h3 := envv_jet_congr (vacx_jet_iff.mp h1 y hy) h2
    have h4 : JetLe {y} (K * δ) fun y => ∫ ω, ∏ t ∈ S, f t ω y ∂μ - ∫ ω, ∏ t ∈ S, h t ω y ∂μ := by
      refine vacx_jet_iff.mpr fun z hz => ?_
      rw [Set.mem_singleton_iff.mp hz]
      refine envv_jet_mono zero_le_one le_rfl ?_ h3
      rw [integral_const_mul, integral_const_mul, integral_const_mul, hK]; nlinarith
    exact h4 y rfl
  -- the two families of moments of a connected expectation
  let e : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
  have h0 : ∀ S : Finset (Fin n), (0 : Fin (n + 1)) ∉ S.map e := fun S hS => by
    obtain ⟨t, _, ht⟩ := Finset.mem_map.mp hS
    exact Fin.succ_ne_zero t ht
  have hD' : ∀ (f : Fin (n + 1) → Ω → (B → Fin d → ℝ) → ℝ) y (S : Finset (Fin n)),
      ∫ ω, ∏ t ∈ S, f t.succ ω y ∂μ = ∫ ω, ∏ t ∈ S.map e, f t ω y ∂μ := fun f y S => by
    simp only [Finset.prod_map]; rfl
  have hN' : ∀ (f : Fin (n + 1) → Ω → (B → Fin d → ℝ) → ℝ) y (S : Finset (Fin n)),
      ∫ ω, f 0 ω y * ∏ t ∈ S, f t.succ ω y ∂μ = ∫ ω, ∏ t ∈ insert 0 (S.map e), f t ω y ∂μ := fun f y S => by
    simp only [Finset.prod_insert (h0 S), Finset.prod_map]; rfl
  have hfin := (hU (D := D) hδ.le (fun y S => ∫ ω, f 0 ω y * ∏ t ∈ S, f t.succ ω y ∂μ)
    (fun y S => ∫ ω, h 0 ω y * ∏ t ∈ S, h t.succ ω y ∂μ) (fun y S => ∫ ω, ∏ t ∈ S, f t.succ ω y ∂μ)
    (fun y S => ∫ ω, ∏ t ∈ S, h t.succ ω y ∂μ) (fun S => by simp only [hN' f]; exact hmom f hfm hf _)
    (fun S => by simp only [hN' h]; exact hmom h hhm hh _) (fun S => by simp only [hD' f]; exact hmom f hfm hf _)
    (fun S => by simp only [hD' h]; exact hmom h hhm hh _) (fun S => by simp only [hN' f, hN' h]; exact hmomd _)
    (fun S => by simp only [hD' f, hD' h]; exact hmomd _) Finset.univ (by simp)).2.2
  exact hfin

end Conn

end PCMMassGap
