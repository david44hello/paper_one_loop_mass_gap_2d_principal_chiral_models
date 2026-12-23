-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaDefs30B
import Mathlib

/-!
# Section 3, the canonical orbit: the exponential chart around a general base point

* `alb_exists_chart`: the exponential chart at the identity with its Haar density.
* `alb_box`: the integral over a set of angles in the chart `q_x = exp(ξ_x) v_x`, weighted with the Haar density, is a
  multiple of the Haar integral over the image. The factor does not depend on the base point `v`.
* `alb_near`: right translation by an element near the identity moves the angles by little.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory

/-- An exponential chart at the identity with its Haar density, for the configurations on a torus. -/
structure AlbChart (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) where
  r₀ : ℝ
  W₀ : Set M.G
  psi : M.G → Fin M.dim → ℝ
  c₀ : ℝ
  r₀_pos : 0 < r₀
  W₀_open : IsOpen W₀
  c₀_pos : 0 < c₀
  psi_meas : Measurable psi
  psi_cont : ContinuousOn psi W₀
  exp_cont : Continuous (expG M T)
  det_pos : ∀ y ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀,
    0 < (dexpBasisMat T (∑ a : Fin M.dim, (y a : ℂ) • T a) 1).det
  exp_psi : ∀ u ∈ W₀, psi u ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀ ∧ expG M T (psi u) = u
  psi_exp : ∀ y ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀, expG M T y ∈ W₀ ∧ psi (expG M T y) = y
  haar : ∀ {L : ℕ} [NeZero L] (m : ℕ) [NeZero m] (Hole : Finset (TorusSite (m * L)))
    (q0 : {x // x ∈ holeExteriorSites m L Hole} → M.G)
    (F : ({x // x ∈ holeExteriorSites m L Hole} → M.G) → ℝ), Measurable F →
    ∫ U in Set.univ.pi (fun x : {x // x ∈ holeExteriorSites m L Hole} => (fun g => g * q0 x) '' W₀),
        F U ∂(M.productHaar {x // x ∈ holeExteriorSites m L Hole}) =
      c₀ ^ Fintype.card {x // x ∈ holeExteriorSites m L Hole} *
        ∫ y in Set.univ.pi (fun _ : {x // x ∈ holeExteriorSites m L Hole} =>
            Metric.ball (0 : Fin M.dim → ℝ) r₀),
          (∏ x, (dexpBasisMat T (∑ a : Fin M.dim, (y x a : ℂ) • T a) 1).det) *
            F (fun x => expG M T (y x) * q0 x)
          ∂(Measure.pi fun _ : {x // x ∈ holeExteriorSites m L Hole} =>
            (volume : Measure (Fin M.dim → ℝ)))

lemma alb_exists_chart {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hT : IsLieFrame M T) : Nonempty (AlbChart M T) := by
  obtain ⟨r₀, hr₀, W₀, hW₀, h1, ψ, expMap, c₀, hc₀, hψm, hψc, hexpc, hρ, -, hdet, -, hchart⟩ :=
    exterior_right_product_haar_chart M T hT.skew hT.orth hT.exp_mem hT.mem_span hT.closed
  have hE : expMap = expG M T := by
    funext y
    apply M.ρ_faithful
    rw [hρ, hT.rho_expG]
  subst hE
  -- the one-site statements, read off a torus with one exterior site
  have hsite := hchart (L := 1) 1 (∅ : Finset (TorusSite (1 * 1))) (fun _ => 1)
  obtain ⟨-, -, h2, h3, -⟩ := hsite
  have hx0 : ((0 : TorusSite (1 * 1)) ∈ holeExteriorSites 1 1 (∅ : Finset (TorusSite (1 * 1)))) := by
    simp [holeExteriorSites]
  refine ⟨{ r₀ := r₀, W₀ := W₀, psi := ψ, c₀ := c₀, r₀_pos := hr₀, W₀_open := hW₀,
            c₀_pos := hc₀, psi_meas := hψm, psi_cont := hψc, exp_cont := hexpc, det_pos := hdet,
            exp_psi := fun u hu => ?_, psi_exp := fun y hy => ?_, haar := ?_ }⟩
  · have hmem : (fun _ : {x // x ∈ holeExteriorSites 1 1 (∅ : Finset (TorusSite (1 * 1)))} => u) ∈
        Set.univ.pi (fun _ : {x // x ∈ holeExteriorSites 1 1 (∅ : Finset (TorusSite (1 * 1)))} =>
          (fun g => g * (1 : M.G)) '' W₀) := fun _ _ => ⟨u, hu, mul_one u⟩
    obtain ⟨h4, h5⟩ := h2 _ hmem
    have h6 := h4 ⟨0, hx0⟩ (Set.mem_univ _)
    have h7 := congrFun h5 ⟨0, hx0⟩
    simp only [inv_one, mul_one] at h6 h7
    exact ⟨h6, h7⟩
  · have hmem : (fun _ : {x // x ∈ holeExteriorSites 1 1 (∅ : Finset (TorusSite (1 * 1)))} => y) ∈
        Set.univ.pi (fun _ : {x // x ∈ holeExteriorSites 1 1 (∅ : Finset (TorusSite (1 * 1)))} =>
          Metric.ball (0 : Fin M.dim → ℝ) r₀) := fun _ _ => hy
    obtain ⟨h4, h5⟩ := h3 _ hmem
    obtain ⟨u, hu, hue⟩ := h4 ⟨0, hx0⟩ (Set.mem_univ _)
    have h7 := congrFun h5 ⟨0, hx0⟩
    simp only [mul_one, inv_one] at hue h7
    exact ⟨hue ▸ hu, h7⟩
  · intro L _ m _ Hole q0 F hF
    exact (hchart m Hole q0).2.2.2.2 F hF

/-- Configurations on a full subset of the sites are configurations on all sites. -/
lemma alb_full {A κ : Type} [Fintype A] [MeasurableSpace κ] (μ : Measure κ) [SigmaFinite μ]
    (S : Finset A) (hS : ∀ x, x ∈ S) :
    MeasurePreserving (fun (U : {x // x ∈ S} → κ) (x : A) => U ⟨x, hS x⟩)
      (Measure.pi fun _ : {x // x ∈ S} => μ) (Measure.pi fun _ : A => μ) := by
  classical
  let e : {x // x ∈ S} ≃ A := Equiv.subtypeUnivEquiv hS
  have h := measurePreserving_piCongrLeft (α := fun _ : A => κ) (fun _ : A => μ) e
  have h1 : (MeasurableEquiv.piCongrLeft (fun _ : A => κ) e : ({x // x ∈ S} → κ) → A → κ) =
      fun U x => U ⟨x, hS x⟩ := by
    funext U x
    exact Equiv.piCongrLeft_apply_apply (fun _ : A => κ) e U ⟨x, hS x⟩
  rwa [h1] at h

section Chart

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- The density of the Haar measure at `y`. -/
noncomputable def albJ (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (y : Fin M.dim → ℝ) : ℝ :=
  (dexpBasisMat T (∑ a, (y a : ℂ) • T a) 1).det

/-- The spins with angles in `A` in the chart with the base point `v`. -/
def albImg (c : AlbChart M T) {ι : Type} (v : ι → M.G) (A : Set (ι → Fin M.dim → ℝ)) : Set (ι → M.G) :=
  {U | (∀ x, U x * (v x)⁻¹ ∈ c.W₀) ∧ (fun x => c.psi (U x * (v x)⁻¹)) ∈ A}

lemma alb_img_meas (c : AlbChart M T) {ι : Type} [Fintype ι] (v : ι → M.G) {A : Set (ι → Fin M.dim → ℝ)}
    (hA : MeasurableSet A) : MeasurableSet (albImg c v A) := by
  have h1 : ∀ x : ι, Measurable fun U : ι → M.G => U x * (v x)⁻¹ := fun x =>
    (continuous_id.mul continuous_const : Continuous fun g : M.G => g * (v x)⁻¹).measurable.comp
      (measurable_pi_apply x)
  refine MeasurableSet.inter ?_ ?_
  · have : {U : ι → M.G | ∀ x, U x * (v x)⁻¹ ∈ c.W₀} = ⋂ x, {U | U x * (v x)⁻¹ ∈ c.W₀} := by ext U; simp
    change MeasurableSet {U : ι → M.G | ∀ x, U x * (v x)⁻¹ ∈ c.W₀}
    rw [this]
    exact MeasurableSet.iInter fun x => h1 x c.W₀_open.measurableSet
  · exact (measurable_pi_iff.2 fun x => c.psi_meas.comp (h1 x)) hA

/-- **The integral over a set of angles in the chart with base point `v`.** -/
lemma alb_box (c : AlbChart M T) {L : ℕ} [NeZero L] (m : ℕ) [NeZero m] (v : TorusSite (m * L) → M.G)
    {A : Set (TorusSite (m * L) → Fin M.dim → ℝ)} (hA : MeasurableSet A) (hAb : ∀ y ∈ A, ∀ x, ‖y x‖ < c.r₀)
    (F : (TorusSite (m * L) → M.G) → ℝ) (hF : Measurable F) :
    ∫ U in albImg c v A, F U ∂(M.productHaar (TorusSite (m * L))) =
      c.c₀ ^ Fintype.card {x // x ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L)))} *
        ∫ y in A, (∏ x, albJ T (y x)) * F (fun x => expG M T (y x) * v x) := by
  set S := holeExteriorSites m L (∅ : Finset (TorusSite (m * L))) with hSdef
  have hS : ∀ x, x ∈ S := fun x => by simp [hSdef, holeExteriorSites]
  let up {κ : Type} (U : {x // x ∈ S} → κ) (x : TorusSite (m * L)) : κ := U ⟨x, hS x⟩
  have hG : MeasurePreserving (up (κ := M.G)) (M.productHaar {x // x ∈ S}) (M.productHaar (TorusSite (m * L))) :=
    alb_full M.haarProb S hS
  have hV : MeasurePreserving (up (κ := Fin M.dim → ℝ)) (Measure.pi fun _ : {x // x ∈ S} => volume)
      (volume : Measure (TorusSite (m * L) → Fin M.dim → ℝ)) :=
    alb_full (volume : Measure (Fin M.dim → ℝ)) S hS
  have hup : ∀ {κ : Type} [MeasurableSpace κ], MeasurableEmbedding (up (κ := κ)) := by
    intro κ _
    refine MeasurableEmbedding.of_measurable_inverse (g := fun U x => U x.1)
      (measurable_pi_iff.2 fun x => measurable_pi_apply _) ?_
      (measurable_pi_iff.2 fun x => measurable_pi_apply _) fun U => rfl
    have : Set.range (up (κ := κ)) = Set.univ :=
      Set.range_eq_univ.2 fun U => ⟨fun x => U x.1, rfl⟩
    rw [this]; exact MeasurableSet.univ
  have hW := alb_img_meas c v hA
  -- the function that is integrated over the whole chart region
  have h1 := c.haar m ∅ (fun x => v x.1) (fun U => (albImg c v A).indicator F (up U))
    ((hF.indicator hW).comp hG.measurable)
  have h2 : ∫ U in Set.univ.pi (fun x : {x // x ∈ S} => (fun g => g * v x.1) '' c.W₀),
      (albImg c v A).indicator F (up U) ∂(M.productHaar {x // x ∈ S}) =
      ∫ U in albImg c v A, F U ∂(M.productHaar (TorusSite (m * L))) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, hG.integral_comp hup, integral_indicator hW]
    intro U hU
    refine Set.indicator_of_notMem (fun h => hU fun x _ => ⟨U x * (v x.1)⁻¹, h.1 x.1, by simp⟩) _
  have h3 : ∫ y in Set.univ.pi (fun _ : {x // x ∈ S} => Metric.ball (0 : Fin M.dim → ℝ) c.r₀),
      (∏ x, (dexpBasisMat T (∑ a : Fin M.dim, (y x a : ℂ) • T a) 1).det) *
        (albImg c v A).indicator F (up fun x => expG M T (y x) * v x.1)
      ∂(Measure.pi fun _ : {x // x ∈ S} => (volume : Measure (Fin M.dim → ℝ))) =
      ∫ y in A, (∏ x, albJ T (y x)) * F (fun x => expG M T (y x) * v x) := by
    let Φ : (TorusSite (m * L) → Fin M.dim → ℝ) → ℝ := fun y =>
      (∏ x, albJ T (y x)) * F (fun x => expG M T (y x) * v x)
    rw [← integral_indicator hA, ← hV.integral_comp hup,
      ← integral_indicator (MeasurableSet.univ_pi fun _ => Metric.isOpen_ball.measurableSet)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce
    have hprod : ∏ x : {x // x ∈ S}, (dexpBasisMat T (∑ a : Fin M.dim, (y x a : ℂ) • T a) 1).det =
        ∏ x, albJ T (up y x) :=
      Fintype.prod_equiv (Equiv.subtypeUnivEquiv hS) _ _ fun x => rfl
    by_cases hy : ∀ x : {x // x ∈ S}, ‖y x‖ < c.r₀
    · have hb : ∀ x, up y x ∈ Metric.ball (0 : Fin M.dim → ℝ) c.r₀ := fun x =>
        mem_ball_zero_iff.2 (hy ⟨x, hS x⟩)
      have hpsi : (fun x => c.psi (expG M T (up y x) * v x * (v x)⁻¹)) = up y := by
        funext x
        rw [mul_inv_cancel_right]
        exact (c.psi_exp _ (hb x)).2
      have hiff : (up fun x : {x // x ∈ S} => expG M T (y x) * v x.1) ∈ albImg c v A ↔ up y ∈ A := by
        constructor
        · intro h
          have h' := h.2
          change (fun x => c.psi (expG M T (up y x) * v x * (v x)⁻¹)) ∈ A at h'
          rwa [hpsi] at h'
        · intro h
          refine ⟨fun x => ?_, ?_⟩
          · change expG M T (up y x) * v x * (v x)⁻¹ ∈ c.W₀
            rw [mul_inv_cancel_right]
            exact (c.psi_exp _ (hb x)).1
          · change (fun x => c.psi (expG M T (up y x) * v x * (v x)⁻¹)) ∈ A
            rwa [hpsi]
      have hyB : y ∈ Set.univ.pi fun _ : {x // x ∈ S} => Metric.ball (0 : Fin M.dim → ℝ) c.r₀ :=
        fun x _ => mem_ball_zero_iff.2 (hy x)
      rw [Set.indicator_of_mem hyB, hprod]
      by_cases hyA : up y ∈ A
      · rw [Set.indicator_of_mem (hiff.2 hyA), Set.indicator_of_mem hyA]
      · rw [Set.indicator_of_notMem (fun h => hyA (hiff.1 h)), Set.indicator_of_notMem hyA, mul_zero]
    · have hyB : y ∉ Set.univ.pi fun _ : {x // x ∈ S} => Metric.ball (0 : Fin M.dim → ℝ) c.r₀ :=
        fun h => hy fun x => mem_ball_zero_iff.1 (h x (Set.mem_univ _))
      have hyA : up y ∉ A := fun h => hy fun x => hAb _ h x.1
      rw [Set.indicator_of_notMem hyB, Set.indicator_of_notMem hyA]
  rw [← h2, h1, h3]

/-- Right translation by an element near the identity moves the angles by little. -/
lemma alb_near (c : AlbChart M T) {r ε : ℝ} (hr : r < c.r₀) (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 (1 : M.G), ∀ ξ : Fin M.dim → ℝ, ‖ξ‖ ≤ r →
      expG M T ξ * v ∈ c.W₀ ∧ ‖c.psi (expG M T ξ * v) - ξ‖ < ε := by
  have h := (isCompact_closedBall (0 : Fin M.dim → ℝ) r).eventually_forall_of_forall_eventually
    (x₀ := (1 : M.G)) (P := fun v ξ => expG M T ξ * v ∈ c.W₀ ∧ ‖c.psi (expG M T ξ * v) - ξ‖ < ε) ?_
  · exact h.mono fun v hv ξ hξ => hv ξ (mem_closedBall_zero_iff.2 hξ)
  · intro ξ hξ
    have hξ' : ξ ∈ Metric.ball (0 : Fin M.dim → ℝ) c.r₀ :=
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hξ).trans_lt hr)
    obtain ⟨h1, h2⟩ := c.psi_exp ξ hξ'
    have hm : Continuous fun z : M.G × (Fin M.dim → ℝ) => expG M T z.2 * z.1 :=
      (c.exp_cont.comp continuous_snd).mul continuous_fst
    have hW : c.W₀ ∈ 𝓝 (expG M T ξ * 1) := c.W₀_open.mem_nhds (by rwa [mul_one])
    have hc1 : ContinuousAt c.psi (expG M T ξ * 1) := c.psi_cont.continuousAt hW
    have hc2 : ContinuousAt (fun z : M.G × (Fin M.dim → ℝ) => ‖c.psi (expG M T z.2 * z.1) - z.2‖) (1, ξ) :=
      ((ContinuousAt.comp (g := c.psi) (f := fun z : M.G × (Fin M.dim → ℝ) => expG M T z.2 * z.1)
        (x := (1, ξ)) hc1 hm.continuousAt).sub continuous_snd.continuousAt).norm
    have hm1 : ∀ᶠ z : M.G × (Fin M.dim → ℝ) in 𝓝 (1, ξ), expG M T z.2 * z.1 ∈ c.W₀ :=
      (hm.continuousAt (x := (1, ξ))).preimage_mem_nhds hW
    refine hm1.and (hc2.eventually (gt_mem_nhds ?_))
    change ‖c.psi (expG M T ξ * 1) - ξ‖ < ε
    rw [mul_one, h2, sub_self, norm_zero]
    exact hε

lemma alb_exp_log (c : AlbChart M T) {ι : Type} [Fintype ι] {y : ι → Fin M.dim → ℝ} (hy : ∀ x, ‖y x‖ < c.r₀) :
    Real.exp (-∑ x, logHaar M T (y x)) = ∏ x, albJ T (y x) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun x _ => ?_
  unfold logHaar
  rw [neg_neg]
  exact Real.exp_log (c.det_pos _ (mem_ball_zero_iff.2 (hy x)))

end Chart

end PCMMassGap
