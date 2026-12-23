-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvDefaultLetter30B
import Mathlib

/-!
# Section 3, the gas of one step: the opened default of an input bond

`v1.tex` lines 1041-1066, `[SharpO4, (5.16), (5.27), Appendix D.1]`. The predicted chord is at most `t / 8`, so a chord of
at least `t / 4` forces a field of size `p`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open Classical Filter

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The profile of an input default is `1` below `t / 4`. -/
lemma envd_edgeProf_one {t r : ℝ} (ht : 0 < t) (hr0 : 0 ≤ r) (hr : r ≤ t / 4) : edgeProf t r = 1 := by
  unfold edgeProf
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : r ^ 2 / t ^ 2 ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity)]
    calc r ^ 2 ≤ (t / 4) ^ 2 := pow_le_pow_left₀ hr0 hr 2
      _ = 1 / 16 * t ^ 2 := by ring
  linarith

/-- The value of the default of two matrices. -/
lemma envd_edgeProf_eq (M : PCMGroupRep) {t : ℝ} (u v : M.G) : edgeProf t (M.chordDist u v) =
    Real.smoothTransition (4 / 3 - 16 / 3 * (t⁻¹) ^ 2 * frobNormSq (M.ρ u - M.ρ v)) := by
  unfold edgeProf
  rw [chordDist_sq_def]
  congr 1
  rw [inv_pow]; ring

/-- **Envelope of the opened default of an input bond.** -/
theorem envd_letter_edge (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m → ∀ e, 𝒟.LetterBound m (.edge e) := by
  obtain ⟨Cl, hCl, hlip⟩ := envd_exp_lip hT
  obtain ⟨Ce, hCe, hexp⟩ := envd_exp hT 1
  obtain ⟨Cs, hCs, hstep⟩ := envd_step M.repDim Ce
  let A : ℝ := 2 ^ 15 * Cl ^ 2 + (Cs + 1) * 6 ^ 8
  refine ((((envd_pred_edge M hM T hT ch K hd0 hd0_lt hσ).and (mean_size M hM T hT ch K hd0 hd0_lt hσ)).and
    (spins_along M hM T hT ch K hd0 hd0_lt hσ)).and
      ((envd_nums M hM T ch K d0 σ 1 fun _ _ _ _ => A).and (envd_pred_nums M hM T ch K d0 σ 0 0))).mono ?_
  rintro 𝒟 ⟨⟨⟨hpred, hmean⟩, hspin⟩, N, N'⟩ m _ hm e
  have hCl2 : 1 ≤ Cl ^ 2 := one_le_pow₀ hCl
  have hA1 : (1 : ℝ) ≤ A := by
    have : 0 ≤ (Cs + 1) * 6 ^ 8 := by positivity
    change (1 : ℝ) ≤ 2 ^ 15 * Cl ^ 2 + (Cs + 1) * 6 ^ 8
    linarith
  rw [max_eq_right hA1] at N
  have hAl : 2 ^ 15 * Cl ^ 2 ≤ A := le_add_of_nonneg_right (by positivity)
  have hAs : (Cs + 1) * 6 ^ 8 ≤ A := le_add_of_nonneg_left (by positivity)
  have hA64 : 64 ≤ A := le_trans (by linarith) hAl
  have hA0 : 0 < A := by linarith
  have ht := N.t_pos
  have hTe := N'.T_eq
  set B₀ := seedSites m 𝒟.L (.inl e) with hB₀
  have hmem1 : bondEnd1 e ∈ B₀ := Finset.mem_insert_self _ _
  have hmem2 : bondEnd2 e ∈ B₀ := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hX : ∀ z ∈ B₀, ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L z) Y ≤ 𝒟.R' / 4 → Y ∈ 𝒟.supp m (.edge e) :=
    fun z hz Y hY => Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, Finset.mem_image_of_mem _ hz,
      hY.trans (Nat.div_le_self _ _)⟩
  have hsupp : ∀ z ∈ B₀, blockOfFine m 𝒟.L z ∈ 𝒟.supp m (.edge e) := fun z hz =>
    hX z hz _ (by rw [torusSiteDist_self]; exact Nat.zero_le _)
  -- a failed test forces a large field
  have hgain : ∀ (Pt : Finset (Seed m 𝒟.L)), ¬𝒟.near m Pt 14 B₀ → ∀ V : TorusConfig M m,
      (∀ e' : TorusBond m, bondEnd1 e' ∈ 𝒟.supp m (.edge e) → bondEnd2 e' ∈ 𝒟.supp m (.edge e) →
        (.inr (.inr e') : Seed m 𝒟.L) ∉ Pt → torusBondChord M m V e' ≤ 4 * 𝒟.t') → ∀ u Z,
      𝒟.t / 4 ≤ torusBondChord M (m * 𝒟.L) (𝒟.spins m Pt V u Z) e →
        64 * (𝒟.R : ℝ) ^ 4 * 𝒟.p ≤ 𝒟.fieldSq m (.edge e) Z := by
    intro Pt hfar V hV u Z hfail
    have hdev : ∀ z ∈ B₀, M.chordDist (𝒟.spins m Pt V u Z z)
        (expG M 𝒟.T (𝒟.mean m Pt V u z) * V (blockOfFine m 𝒟.L z)) ≤
        Cl * (Real.sqrt 𝒟.b⁻¹ * Real.sqrt (𝒟.fieldSq m (.edge e) Z)) := fun z hz => by
      refine 𝒟.envd_spin_dev m (𝒟.envd_not_hole m hfar hz) (hsupp z hz) (by linarith) (by rw [hTe]; exact hlip) ?_ Z
      refine (hmean m hm Pt z _ (hX z hz) V hV u).trans ?_
      have := N.mean_small zero_le_one hA1
      rwa [one_mul] at this
    have h1 := hpred m hm Pt e hfar V hV u
    have h2 := hdev _ hmem1
    have h3 := hdev _ hmem2
    have h4 := chordDist_triangle M (𝒟.spins m Pt V u Z (bondEnd1 e))
      (expG M 𝒟.T (𝒟.mean m Pt V u (bondEnd1 e)) * V (blockOfFine m 𝒟.L (bondEnd1 e))) (𝒟.spins m Pt V u Z (bondEnd2 e))
    have h5 := chordDist_triangle M (expG M 𝒟.T (𝒟.mean m Pt V u (bondEnd1 e)) * V (blockOfFine m 𝒟.L (bondEnd1 e)))
      (expG M 𝒟.T (𝒟.mean m Pt V u (bondEnd2 e)) * V (blockOfFine m 𝒟.L (bondEnd2 e))) (𝒟.spins m Pt V u Z (bondEnd2 e))
    rw [chordDist_symm_def] at h1
    rw [chordDist_symm_def] at h3
    have h6 : torusBondChord M (m * 𝒟.L) (𝒟.spins m Pt V u Z) e =
        M.chordDist (𝒟.spins m Pt V u Z (bondEnd1 e)) (𝒟.spins m Pt V u Z (bondEnd2 e)) := torusBondChord_eq _ _ _ _
    rw [h6] at hfail
    refine N.gain_t hA0 (c := 16 * Cl) (by linarith) (le_trans (le_of_eq (by ring)) hAl)
      (𝒟.envd_fieldSq_nonneg m _ Z) ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hval : ∀ (τ : ℝ) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) u tag Z,
      𝒟.atomVal m τ Pt V u tag Z (.edge e) =
        edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) (𝒟.spins m Pt V u Z) e) - 1 := fun _ _ _ _ _ _ => rfl
  have hmaj : 𝒟.maj m (.edge e) = Real.exp (-(2 * 𝒟.p)) := rfl
  have hgrow : 𝒟.growth m (.edge e) = ((𝒟.R : ℝ) ^ 4)⁻¹ := rfl
  have hchord0 : ∀ q : TorusConfig M (m * 𝒟.L), 0 ≤ torusBondChord M (m * 𝒟.L) q e := fun q =>
    torusBondChord_nonneg _ _ _ _
  refine ⟨fun τ hτ Pt hfree V hV u tag Z => ?_, fun B hB r v z hv hz V hV u tag Z => ?_⟩
  · -- the size
    rw [hval, hmaj, hgrow]
    have hτ4 : τ ≤ 4 * 𝒟.t' := by have := N'.t'_pos; rcases hτ with rfl | rfl <;> linarith
    by_cases hc : torusBondChord M (m * 𝒟.L) (𝒟.spins m Pt V u Z) e ≤ 𝒟.t / 4
    · rw [envd_edgeProf_one ht (hchord0 _) hc, sub_self, abs_zero]; positivity
    · refine N.pay_size ?_ (hgain Pt hfree V (fun e' h1 h2 h3 => (hV e' h1 h2 h3).trans hτ4) u Z (not_le.mp hc).le)
      have h1 := envd_transition_mem ((1 / 4 - torusBondChord M (m * 𝒟.L) (𝒟.spins m Pt V u Z) e ^ 2 / 𝒟.t ^ 2) / (3 / 16))
      unfold edgeProf
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  · -- the derivatives
    simp only [hval]
    rw [hmaj, hgrow]
    set S := 𝒟.fieldSq m (.edge e) Z with hS
    have hfar := envd_far_empty 𝒟 m 14 B₀
    have hVgood := envd_small_good hV (∅ : Finset (Seed m 𝒟.L))
    set q₀ := 𝒟.spins m ∅ V u Z with hq₀
    have hcurve : ∀ i ∈ B₀, _ := fun i hi => hspin m hm i (𝒟.supp m (.edge e)) (hX i hi) B hB r v z
      (fun k Y hY => hv k Y hY) (fun k => hz k i (hsupp i hi)) V hV u Z
    obtain ⟨y₁, hy₁, hy₁0, hy₁e, hy₁D⟩ := hcurve _ hmem1
    obtain ⟨y₂, hy₂, hy₂0, hy₂e, hy₂D⟩ := hcurve _ hmem2
    have hExp : expG M 𝒟.T = expG M T := by rw [hTe]
    rw [hExp] at hy₁e hy₂e
    obtain ⟨hz₁, hz₁D⟩ := envd_ofLp hy₁
    obtain ⟨hz₂, hz₂D⟩ := envd_ofLp hy₂
    set f : (Fin r → ℝ) → ℝ := fun θ => edgeProf 𝒟.t
      (torusBondChord M (m * 𝒟.L) (𝒟.spins m ∅ (moveCfg M 𝒟.T v θ V) u (Z + ∑ k, θ k • z k)) e) - 1 with hf
    -- the family near zero
    have hfe : f =ᶠ[𝓝 0] fun θ => Real.smoothTransition (4 / 3 - 16 / 3 * (𝒟.t⁻¹) ^ 2 *
        frobNormSq (M.ρ (expG M T (y₁ θ) * q₀ (bondEnd1 e)) - M.ρ (expG M T (y₂ θ) * q₀ (bondEnd2 e)))) + (-1) := by
      filter_upwards [hy₁e, hy₂e] with θ h1 h2
      have h3 : torusBondChord M (m * 𝒟.L) (𝒟.spins m ∅ (moveCfg M 𝒟.T v θ V) u (Z + ∑ k, θ k • z k)) e =
          M.chordDist (expG M T (y₁ θ) * q₀ (bondEnd1 e)) (expG M T (y₂ θ) * q₀ (bondEnd2 e)) := by
        rw [envd_chord_ends, h1, h2]
      simp only [hf]
      rw [h3, envd_edgeProf_eq]; ring
    have hs1 : (1 : ℝ) ≤ 6 * (𝒟.t⁻¹) ^ 2 := by
      have := one_le_pow₀ (n := 2) N.one_le_tinv; linarith
    have hjet : ∀ D : ℝ, 1 ≤ D → (∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j y₁ 0‖ ≤ D ^ j) →
        (∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j y₂ 0‖ ≤ D ^ j) → EnvdJet f 0 (Cs + 1) (6 * (𝒟.t⁻¹) ^ 2 * D) := by
      intro D hD h1 h2
      have hD0 : 0 ≤ D := by linarith
      have e1 := hexp hD0 hz₁ (by rw [hy₁0]; simp) (fun j hj1 hj => by
        rw [one_mul]; exact (hz₁D j hj).trans (h1 j hj1 hj)) (q₀ (bondEnd1 e))
      have e2 := hexp hD0 hz₂ (by rw [hy₂0]; simp) (fun j hj1 hj => by
        rw [one_mul]; exact (hz₂D j hj).trans (h2 j hj1 hj)) (q₀ (bondEnd2 e))
      have e3 := hstep (c₀ := 4 / 3) (c₁ := 16 / 3 * (𝒟.t⁻¹) ^ 2) hD0 hs1
        (by rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg (𝒟.t⁻¹)]) e1 e2
      exact (e3.add (envd_jet_const (-1 : ℝ) (by simp) (by positivity))).congr hfe
    by_cases hc : torusBondChord M (m * 𝒟.L) q₀ e < 𝒟.t / 4
    · -- the default holds near the base point
      have hcont : ContinuousAt (fun θ => torusBondChord M (m * 𝒟.L)
          (𝒟.spins m ∅ (moveCfg M 𝒟.T v θ V) u (Z + ∑ k, θ k • z k)) e) 0 := by
        have h3 := envd_chord_cont (envd_spin_cont ch hz₁.continuousAt (q₀ (bondEnd1 e)))
          (envd_spin_cont ch hz₂.continuousAt (q₀ (bondEnd2 e)))
        refine h3.congr ?_
        filter_upwards [hy₁e, hy₂e] with θ g1 g2
        rw [envd_chord_ends, g1, g2]
      have h0 : torusBondChord M (m * 𝒟.L) (𝒟.spins m ∅ (moveCfg M 𝒟.T v 0 V) u (Z + ∑ k, (0 : Fin r → ℝ) k • z k)) e =
          torusBondChord M (m * 𝒟.L) q₀ e := by
        rw [moveCfg_zero]; simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]; rfl
      have hzero : f =ᶠ[𝓝 0] fun _ => 0 := by
        have h1 := hcont.eventually_lt (continuousAt_const (y := 𝒟.t / 4)) (by rw [h0]; exact hc)
        filter_upwards [h1] with θ hθ
        simp only [hf]
        rw [envd_edgeProf_one ht (hchord0 _) hθ.le, sub_self]
      have hj := (envd_jet_const (E := Fin r → ℝ) (x := 0) (K := 0) (D := 0) (0 : ℝ) (by simp) le_rfl).congr hzero
      refine ⟨hj.1, fun hr => (hj.mixed hr).trans ?_⟩
      rw [zero_mul]; positivity
    · have hSbig := hgain ∅ hfar V hVgood u Z (not_lt.mp hc)
      constructor
      · obtain ⟨D, hD1, hD⟩ := envd_exists_rate (fun i : Bool => if i then y₁ else y₂) 0
        exact (hjet D hD1 (hD true) (hD false)).1
      · intro hr
        set D := (𝒟.R : ℝ) ^ 12 * B * Real.exp (𝒟.R * 𝒟.envdAng S) with hDdef
        have hang0 : 0 ≤ 𝒟.envdAng S := by unfold GasData.envdAng; positivity
        have hR := N.one_le_R
        have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) hB) (Real.one_le_exp (by positivity))
        have hangle : ∀ i ∈ B₀, ‖𝒟.ang m ∅ V u Z i‖ ≤ 𝒟.envdAng S := fun i hi =>
          𝒟.envd_ang_le m (𝒟.envd_not_hole m hfar hi) (hsupp i hi) (hmean m hm ∅ i _ (hX i hi) V hVgood u) Z
        have hrate : ∀ i ∈ B₀, ∀ j : ℕ, ((𝒟.R : ℝ) ^ 12 * B * Real.exp (𝒟.R * ‖𝒟.ang m ∅ V u Z i‖)) ^ j * 𝒟.t ≤ D ^ j := by
          intro i hi j
          have h1 : (𝒟.R : ℝ) ^ 12 * B * Real.exp (𝒟.R * ‖𝒟.ang m ∅ V u Z i‖) ≤ D :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (hangle i hi) (by linarith))) (by positivity)
          exact (mul_le_of_le_one_right (by positivity) N.t_le_one).trans (pow_le_pow_left₀ (by positivity) h1 j)
        refine N.finish hr hB (hjet D hD1 (fun j hj1 hj => (hy₁D hr j hj1 hj).trans (hrate _ hmem1 j))
          fun j hj1 hj => (hy₂D hr j hj1 hj).trans (hrate _ hmem2 j)) (by positivity) (c := 6) (by norm_num) ?_ hAs hA64 hSbig
        have h1 : (𝒟.t⁻¹) ^ 2 ≤ (𝒟.t⁻¹) ^ 3 := pow_le_pow_right₀ N.one_le_tinv (by norm_num)
        calc 6 * (𝒟.t⁻¹) ^ 2 * D ≤ 6 * (𝒟.t⁻¹) ^ 3 * D := by gcongr
          _ = _ := by rw [hDdef]; ring

end PCMMassGap
