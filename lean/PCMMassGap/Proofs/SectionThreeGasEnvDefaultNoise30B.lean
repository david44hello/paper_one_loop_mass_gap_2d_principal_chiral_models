-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvDefaultLetter30B
public import PCMMassGap.Proofs.SectionThreeProjSmooth30B
import Mathlib

/-!
# Section 3, the gas of one step: the opened default of an observation

`v1.tex` lines 847-852 and 1041-1066, `[SharpO4, (5.16), (5.27), Appendix D.1]`. The predicted block mean is at most `C t`
away from the block spin, with `C` fixed before the noise threshold `W`. So a mean that is `W t / 2` away, or half the
tube radius, forces a large field.

* `envdNoise`: the default as a function of the spins of one block.
* `envd_noise_one`: it is `1` if the block mean is close to the block spin.
* `envd_noise_calc`: eight derivatives, with a constant that depends on the group and the tube radius only.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open Classical Filter
open LogCurve (Mat)

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The default of an observation as a function of the spins of its block, with the threshold `τ`. -/
noncomputable def envdNoise {M : PCMGroupRep} {L : ℕ} (spec : GroupObsSpec M L) (τ : ℝ) (v : M.G)
    (cfg : Fin L × Fin L → M.G) : ℝ :=
  if inObsTube M spec cfg then
    Real.smoothTransition ((9 / 16 - frobNormSq (blockMatrixMean M spec cfg -
      M.ρ (spec.proj (blockMatrixMean M spec cfg))) / spec.δ ^ 2) / (5 / 16)) *
      Real.smoothTransition ((4 - M.chordDist v (spec.proj (blockMatrixMean M spec cfg)) ^ 2 / τ ^ 2) / 3)
  else 0

lemma envd_noise_mem {M : PCMGroupRep} {L : ℕ} (spec : GroupObsSpec M L) (τ : ℝ) (v : M.G)
    (cfg : Fin L × Fin L → M.G) : 0 ≤ envdNoise spec τ v cfg ∧ envdNoise spec τ v cfg ≤ 1 := by
  unfold envdNoise
  split_ifs
  · exact ⟨mul_nonneg (envd_transition_mem _).1 (envd_transition_mem _).1,
      mul_le_one₀ (envd_transition_mem _).2 (envd_transition_mem _).1 (envd_transition_mem _).2⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- **The default holds** if the block mean is close to the block spin. -/
lemma envd_noise_one {M : PCMGroupRep} {L : ℕ} (spec : GroupObsSpec M L) {τ : ℝ} (hτ : 0 < τ) (v : M.G)
    (cfg : Fin L × Fin L → M.G) (h1 : fnorm (blockMatrixMean M spec cfg - M.ρ v) ≤ spec.δ / 2)
    (h2 : fnorm (blockMatrixMean M spec cfg - M.ρ v) ≤ τ / 2) : envdNoise spec τ v cfg = 1 := by
  have hδ := spec.hδ_pos
  set A := blockMatrixMean M spec cfg with hA
  have h3 : frobNormSq (A - M.ρ v) ≤ (spec.δ / 2) ^ 2 := by
    rw [← fnorm_sq]; exact pow_le_pow_left₀ (fnorm_nonneg _) h1 2
  have htube : ∃ g : M.G, frobNormSq (A - M.ρ g) < spec.δ ^ 2 := ⟨v, lt_of_le_of_lt h3 (by nlinarith)⟩
  have h4 := spec.proj_nearest A htube v
  have h5 : fnorm (A - M.ρ (spec.proj A)) ≤ fnorm (A - M.ρ v) := Real.sqrt_le_sqrt h4
  have h6 : M.chordDist v (spec.proj A) ≤ τ := by
    rw [← fnorm_rho_sub]
    have h7 : M.ρ v - M.ρ (spec.proj A) = (A - M.ρ (spec.proj A)) - (A - M.ρ v) := by abel
    rw [h7]
    exact (fnorm_sub_le _ _).trans (by linarith)
  unfold envdNoise
  rw [ite_eq_left (show inObsTube M spec cfg from htube), ← hA, Real.smoothTransition.one_of_one_le,
    Real.smoothTransition.one_of_one_le, one_mul]
  · have h7 : M.chordDist v (spec.proj A) ^ 2 / τ ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) h6 2)
    linarith
  · have h7 : frobNormSq (A - M.ρ (spec.proj A)) / spec.δ ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ (spec.δ / 2) ^ 2 := h4.trans h3
        _ = _ := by ring
    linarith

section Near

variable {X : Type*} [TopologicalSpace X] {x : X} {M : PCMGroupRep} {L : ℕ} (spec : GroupObsSpec M L)
  {cfg : X → Fin L × Fin L → M.G}

/-- Well inside the tube the block mean stays inside the tube. -/
lemma envd_noise_in (hc : ∀ p, ContinuousAt (fun θ => cfg θ p) x) {g : M.G}
    (hg : frobNormSq (blockMatrixMean M spec (cfg x) - M.ρ g) ≤ (7 / 8 * spec.δ) ^ 2) :
    ∀ᶠ θ in 𝓝 x, inObsTube M spec (cfg θ) := by
  have hδ := spec.hδ_pos
  have h1 : ContinuousAt (fun θ => fnorm (blockMatrixMean M spec (cfg θ) - M.ρ g)) x :=
    envd_fnorm_cont fun i j => (envd_blockMean_cont spec hc i j).sub continuousAt_const
  have h2 : fnorm (blockMatrixMean M spec (cfg x) - M.ρ g) < spec.δ :=
    (fnorm_le_of_sq_le (by positivity) hg).trans_lt (by linarith)
  filter_upwards [h1.eventually_lt (continuousAt_const (y := spec.δ)) h2] with θ hθ
  refine ⟨g, ?_⟩
  rw [← fnorm_sq]
  exact pow_lt_pow_left₀ hθ (fnorm_nonneg _) (by norm_num)

/-- Far from the group the default vanishes. -/
lemma envd_noise_far (hc : ∀ p, ContinuousAt (fun θ => cfg θ p) x) (v : X → M.G) (τ : ℝ)
    (hfar : ∀ g : M.G, (7 / 8 * spec.δ) ^ 2 < frobNormSq (blockMatrixMean M spec (cfg x) - M.ρ g)) :
    ∀ᶠ θ in 𝓝 x, envdNoise spec τ (v θ) (cfg θ) = 0 := by
  have hδ := spec.hδ_pos
  have h1 : ContinuousAt (fun θ => fnorm (blockMatrixMean M spec (cfg x) - blockMatrixMean M spec (cfg θ))) x :=
    envd_fnorm_cont fun i j => ContinuousAt.sub continuousAt_const (envd_blockMean_cont spec hc i j)
  have h0 : fnorm (blockMatrixMean M spec (cfg x) - blockMatrixMean M spec (cfg x)) < spec.δ / 8 := by
    rw [sub_self, fnorm_zero]; positivity
  filter_upwards [h1.eventually_lt (continuousAt_const (y := spec.δ / 8)) h0] with θ hθ
  unfold envdNoise
  split_ifs with hin
  · set A := blockMatrixMean M spec (cfg θ)
    set A₀ := blockMatrixMean M spec (cfg x)
    set g := spec.proj A
    have h2 : 7 / 8 * spec.δ < fnorm (A₀ - M.ρ g) := by
      have h3 := hfar g
      rw [← fnorm_sq] at h3
      exact lt_of_pow_lt_pow_left₀ 2 (fnorm_nonneg _) h3
    have h3 : fnorm (A₀ - M.ρ g) ≤ fnorm (A₀ - A) + fnorm (A - M.ρ g) := by
      have h4 : A₀ - M.ρ g = (A₀ - A) + (A - M.ρ g) := by abel
      rw [h4]; exact fnorm_add_le _ _
    have h4 : 3 / 4 * spec.δ ≤ fnorm (A - M.ρ g) := by linarith
    have h5 : 9 / 16 ≤ frobNormSq (A - M.ρ g) / spec.δ ^ 2 := by
      rw [le_div_iff₀ (by positivity), ← fnorm_sq]
      calc 9 / 16 * spec.δ ^ 2 = (3 / 4 * spec.δ) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h4 2
    rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
  · rfl

omit [TopologicalSpace X] in
/-- The value of the default inside the tube, with the nearest point `P`. -/
lemma envd_noise_value {τ : ℝ} {v P : M.G} {c : Fin L × Fin L → M.G} (hin : inObsTube M spec c)
    (hP : spec.proj (blockMatrixMean M spec c) = P) : envdNoise spec τ v c =
      Real.smoothTransition (9 / 5 - 16 / 5 / spec.δ ^ 2 * frobNormSq (blockMatrixMean M spec c - M.ρ P)) *
        Real.smoothTransition (4 / 3 - (τ⁻¹) ^ 2 / 3 * frobNormSq (M.ρ v - M.ρ P)) := by
  unfold envdNoise
  rw [ite_eq_left hin, hP, chordDist_sq_def]
  congr 2
  · ring
  · rw [inv_pow]; ring

end Near

/-- **Eight derivatives of the default of an observation**, for spins that move on the left by exponentials. The constant
`C` depends on the group and the tube radius only. -/
theorem envd_noise_calc (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ generalTubeMaxRadius M hM / 2) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {L : ℕ} (hL : 6 ≤ L) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (y : Fin L × Fin L → E → Fin M.dim → ℝ) (w : E → Fin M.dim → ℝ) (x : E) (D : ℝ), 1 ≤ D →
      (∀ p, ContDiffAt ℝ 8 (y p) x) → (∀ p, y p x = 0) →
      (∀ p, ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j (y p) x‖ ≤ D ^ j) →
      ContDiffAt ℝ 8 w x → w x = 0 → (∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j w x‖ ≤ D ^ j) →
      ∀ (cfg : Fin L × Fin L → M.G) (v : M.G) (τ s : ℝ), 1 ≤ s → (τ⁻¹) ^ 2 ≤ s →
      EnvdJet (fun θ => envdNoise (groupSpec M hM L hL δ hδ hδ_le) τ (expG M T (w θ) * v)
        (fun p => expG M T (y p θ) * cfg p)) x C ((4 / δ ^ 2 + 1) * s * D) := by
  obtain ⟨Cp, hCp, hproj⟩ := proj_smooth M hM T hT ch δ hδ hδ_le
  obtain ⟨Ce, hCe, hexp⟩ := envd_exp hT 1
  set KF : ℝ := (8 : ℕ).factorial * Cp * Ce ^ 8 with hKF
  obtain ⟨CP, hCP, hexpF⟩ := envd_exp hT KF
  set K₁ := max Ce CP with hK₁
  obtain ⟨Cs, hCs, hstep⟩ := envd_step M.repDim K₁
  obtain ⟨Cm, hCm, hmul⟩ := envd_jet_mul Cs
  refine ⟨Cm, hCm, fun {L} hL {E} _ _ y w x D hD hy hy0 hyD hw hw0 hwD cfg v τ s hs hτs => ?_⟩
  have hD0 : 0 ≤ D := by linarith
  set spec := groupSpec M hM L hL δ hδ hδ_le with hspec
  set k : ℝ := 4 / δ ^ 2 + 1 with hk
  have hk0 : 0 ≤ 4 / δ ^ 2 := by positivity
  have hk1 : 1 ≤ k := by linarith
  have hks : 1 ≤ k * s := one_le_mul_of_one_le_of_one_le hk1 hs
  have hRate : 0 ≤ k * s * D := by positivity
  -- the block mean
  set A : E → Mat M := fun θ => ∑ p, spec.b_wt p • M.ρ (expG M T (y p θ) * cfg p) with hA
  have hAeq : ∀ θ, blockMatrixMean M spec (fun p => expG M T (y p θ) * cfg p) = A θ := fun θ =>
    Finset.sum_congr rfl fun p _ => Complex.coe_smul (spec.b_wt p) (M.ρ (expG M T (y p θ) * cfg p))
  have hAj : EnvdJet A x Ce D := envd_jet_mean spec.b_wt spec.hb_nonneg spec.hb_sum fun p =>
    hexp hD0 (hy p) (by rw [hy0]; simp) (fun j hj1 hj => by rw [one_mul]; exact hyD p j hj1 hj) (cfg p)
  have hAc : ContinuousAt A x := hAj.1.continuousAt
  have hcfg : ∀ p, ContinuousAt (fun θ => expG M T (y p θ) * cfg p) x := fun p =>
    envd_spin_cont ch (hy p).continuousAt (cfg p)
  have hVj : EnvdJet (fun θ => M.ρ (expG M T (w θ) * v)) x Ce D :=
    hexp hD0 hw (by rw [hw0]; simp) (fun j hj1 hj => by rw [one_mul]; exact hwD j hj1 hj) v
  by_cases htube : ∃ g : M.G, frobNormSq (A x - M.ρ g) ≤ (7 / 8 * δ) ^ 2
  · -- well inside the tube the nearest point is smooth
    obtain ⟨F, hF, hF0, hFe, hFD⟩ := hproj L hL (A x) htube
    set P₀ := spec.proj (A x) with hP₀
    have hFAc : ContDiffAt ℝ 8 (fun θ => F (A θ)) x := hF.comp x hAj.1
    have hFAD : ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j (fun θ => F (A θ)) x‖ ≤ KF * D ^ j := by
      intro j _ hj
      have h1 := norm_iteratedFDeriv_comp_le_at (g := F) (u := A) hF hAj.1 hj (C := Cp) (D := Ce * D)
        (fun i hi => hFD i (hi.trans hj)) (fun i hi1 hi => by
          refine (hAj.2 i (hi.trans hj)).trans ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (le_self_pow₀ hCe (by omega)) (pow_nonneg hD0 i))
      refine h1.trans ?_
      have h2 : (j.factorial : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.factorial_le hj
      rw [mul_pow, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hD0 j)
      exact mul_le_mul (mul_le_mul_of_nonneg_right h2 (by linarith)) (pow_le_pow_right₀ hCe hj) (by positivity)
        (by positivity)
    have hKF0 : 0 ≤ KF := by positivity
    have hPj : EnvdJet (fun θ => M.ρ (expG M T (F (A θ)) * P₀)) x CP D :=
      hexpF hD0 hFAc (by rw [hF0, norm_zero]; exact hKF0) hFAD P₀
    have hA1 := hAj.mono hD0 (le_max_left Ce CP) le_rfl
    have hP1 := hPj.mono hD0 (le_max_right Ce CP) le_rfl
    have hV1 := hVj.mono hD0 (le_max_left Ce CP) le_rfl
    have e1 := hstep (c₀ := 9 / 5) (c₁ := 16 / 5 / δ ^ 2) hD0 hks (by
      rw [abs_of_nonneg (by positivity)]
      have h1 : 16 / 5 / δ ^ 2 ≤ 4 / δ ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have h2 : k ≤ k * s := le_mul_of_one_le_right (by linarith) hs
      linarith) hA1 hP1
    have e2 := hstep (c₀ := 4 / 3) (c₁ := (τ⁻¹) ^ 2 / 3) hD0 hks (by
      rw [abs_of_nonneg (by positivity)]
      have h1 : s ≤ k * s := le_mul_of_one_le_left (by linarith) hk1
      have h2 := sq_nonneg (τ⁻¹)
      linarith) hV1 hP1
    refine (hmul hRate e1 e2).congr ?_
    -- near the base point the default has this form
    have hin : ∀ᶠ θ in 𝓝 x, inObsTube M spec (fun p => expG M T (y p θ) * cfg p) := by
      obtain ⟨g, hg⟩ := htube
      exact envd_noise_in spec (cfg := fun θ p => expG M T (y p θ) * cfg p) hcfg (g := g) (by rw [hAeq]; exact hg)
    filter_upwards [hin, hAc.eventually hFe] with θ h1 h2
    have h3 : spec.proj (blockMatrixMean M spec (fun p => expG M T (y p θ) * cfg p)) = expG M T (F (A θ)) * P₀ := by
      rw [hAeq]; exact h2
    have h4 : spec.δ = δ := rfl
    rw [envd_noise_value spec h1 h3, hAeq, h4]
  · -- far from the tube the default vanishes
    have hfar : ∀ g : M.G, (7 / 8 * spec.δ) ^ 2 <
        frobNormSq (blockMatrixMean M spec (fun p => expG M T (y p x) * cfg p) - M.ρ g) := fun g => by
      rw [hAeq]; exact not_le.mp fun h => htube ⟨g, h⟩
    refine (envd_jet_const (E := E) (x := x) (K := Cm) (D := k * s * D) (0 : ℝ) (by rw [norm_zero]; linarith)
      hRate).congr ?_
    exact envd_noise_far spec (cfg := fun θ p => expG M T (y p θ) * cfg p) hcfg (fun θ => expG M T (w θ) * v) τ hfar

/-- The constant of `envd_noise_calc` as a function of the tube radius. -/
noncomputable def envdNoiseC (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T) (δ : ℝ) : ℝ :=
  if h : 0 < δ ∧ δ ≤ generalTubeMaxRadius M hM / 2 then (envd_noise_calc M hM T hT ch δ h.1 h.2).choose else 1

/-- **Envelope of the opened default of an observation.** -/
theorem envd_letter_noise (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m → ∀ Y, 𝒟.LetterBound m (.noise Y) := by
  obtain ⟨Cl, hCl, hlip⟩ := envd_exp_lip hT
  obtain ⟨C₁, hC₁, hpredR⟩ := envd_pred_mean M hM T hT ch K hd0 hd0_lt hσ
  let Aδ : ℝ → ℝ := fun δ => 2048 * Cl ^ 2 + 1024 * (Cl / δ) ^ 2 + 4 * C₁ / δ +
    (|envdNoiseC M hM T hT ch δ| + 1) * (16 * (4 / δ ^ 2 + 1)) ^ 8
  refine (((hpredR.and (mean_size M hM T hT ch K hd0 hd0_lt hσ)).and
    (spins_along M hM T hT ch K hd0 hd0_lt hσ)).and
      ((envd_nums M hM T ch K d0 σ (4 * C₁) fun _ δ _ _ => Aδ δ).and (envd_pred_nums M hM T ch K d0 σ 0 0))).mono ?_
  rintro 𝒟 ⟨⟨⟨hpred, hmean⟩, hspin⟩, N, N'⟩ m _ hm Y
  obtain ⟨δ, hL, hδ, hδ_le, hspec, hspecδ⟩ := N.spec_eq
  rw [hspecδ] at N
  -- the constants
  obtain ⟨hCn1, hcalc⟩ := (envd_noise_calc M hM T hT ch δ hδ hδ_le).choose_spec
  set Cn := (envd_noise_calc M hM T hT ch δ hδ hδ_le).choose with hCn
  have hCnC : envdNoiseC M hM T hT ch δ = Cn := by unfold envdNoiseC; rw [dite_eq_left ⟨hδ, hδ_le⟩]
  set k : ℝ := 4 / δ ^ 2 + 1 with hk
  have hk1 : 1 ≤ k := le_add_of_nonneg_left (by positivity)
  set A := max 1 (Aδ δ) with hAdef
  have hAval : Aδ δ = 2048 * Cl ^ 2 + 1024 * (Cl / δ) ^ 2 + 4 * C₁ / δ + (Cn + 1) * (16 * k) ^ 8 := by
    change 2048 * Cl ^ 2 + 1024 * (Cl / δ) ^ 2 + 4 * C₁ / δ +
      (|envdNoiseC M hM T hT ch δ| + 1) * (16 * (4 / δ ^ 2 + 1)) ^ 8 = _
    rw [hCnC, abs_of_nonneg (by linarith)]
  have hpA : Aδ δ ≤ A := le_max_right _ _
  have p1 : 0 ≤ 2048 * Cl ^ 2 := by positivity
  have p2 : 0 ≤ 1024 * (Cl / δ) ^ 2 := by positivity
  have p3 : 0 ≤ 4 * C₁ / δ := by positivity
  have p4 : 0 ≤ (Cn + 1) * (16 * k) ^ 8 := by positivity
  have hA1 : 2048 * Cl ^ 2 ≤ A := by linarith
  have hA2 : 1024 * (Cl / δ) ^ 2 ≤ A := by linarith
  have hA3 : 4 * C₁ / δ ≤ A := by linarith
  have hA4 : (Cn + 1) * (16 * k) ^ 8 ≤ A := by linarith
  have hCl2 : 1 ≤ Cl ^ 2 := one_le_pow₀ hCl
  have hA64 : 64 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  have ht := N.t_pos
  have hW := N.one_le_W
  have hTe := N'.T_eq
  have hWt : 0 < 𝒟.W * 𝒟.t := by positivity
  -- the block
  set B₀ := blockSites m 𝒟.L Y with hB₀
  have hpt : ∀ p, blockPt m 𝒟.L Y p ∈ B₀ := fun p => Finset.mem_filter.mpr ⟨Finset.mem_univ _, blockOf_blockPt Y p⟩
  have hX' : ∀ Y', torusSiteDist m Y Y' ≤ 𝒟.R' / 4 → Y' ∈ 𝒟.supp m (.noise Y) := fun Y' hY' =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Y, Finset.mem_singleton_self _, hY'.trans (Nat.div_le_self _ _)⟩
  have hX : ∀ p, ∀ Y', torusSiteDist m (blockOfFine m 𝒟.L (blockPt m 𝒟.L Y p)) Y' ≤ 𝒟.R' / 4 →
      Y' ∈ 𝒟.supp m (.noise Y) := fun p Y' hY' => hX' Y' (by rwa [blockOf_blockPt] at hY')
  have hYs : Y ∈ 𝒟.supp m (.noise Y) := hX' Y (by rw [torusSiteDist_self]; exact Nat.zero_le _)
  have hsupp : ∀ p, blockOfFine m 𝒟.L (blockPt m 𝒟.L Y p) ∈ 𝒟.supp m (.noise Y) := fun p => by
    rw [blockOf_blockPt]; exact hYs
  have hval : ∀ (τ : ℝ) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) u tag Z,
      𝒟.atomVal m τ Pt V u tag Z (.noise Y) = envdNoise 𝒟.spec (𝒟.W * 𝒟.t) (V Y)
        (fun p => 𝒟.spins m Pt V u Z (blockPt m 𝒟.L Y p)) - 1 := fun _ _ _ _ _ _ => rfl
  have hmaj : 𝒟.maj m (.noise Y) = Real.exp (-(2 * 𝒟.p)) := rfl
  have hgrow : 𝒟.growth m (.noise Y) = ((𝒟.R : ℝ) ^ 4)⁻¹ := rfl
  -- a failed test forces a large field
  have hgain : ∀ (Pt : Finset (Seed m 𝒟.L)), ¬𝒟.near m Pt 14 B₀ → ∀ V : TorusConfig M m,
      (∀ e' : TorusBond m, bondEnd1 e' ∈ 𝒟.supp m (.noise Y) → bondEnd2 e' ∈ 𝒟.supp m (.noise Y) →
        (.inr (.inr e') : Seed m 𝒟.L) ∉ Pt → torusBondChord M m V e' ≤ 4 * 𝒟.t') → ∀ u Z,
      ¬(fnorm (blockMatrixMean M 𝒟.spec (fun p => 𝒟.spins m Pt V u Z (blockPt m 𝒟.L Y p)) - M.ρ (V Y)) < δ / 2 ∧
        fnorm (blockMatrixMean M 𝒟.spec (fun p => 𝒟.spins m Pt V u Z (blockPt m 𝒟.L Y p)) - M.ρ (V Y)) <
          𝒟.W * 𝒟.t / 2) →
        64 * (𝒟.R : ℝ) ^ 4 * 𝒟.p ≤ 𝒟.fieldSq m (.noise Y) Z := by
    intro Pt hfar V hV u Z hfail
    set S := 𝒟.fieldSq m (.noise Y) Z with hS
    have hS0 : 0 ≤ S := 𝒟.envd_fieldSq_nonneg m _ Z
    set z := Real.sqrt 𝒟.b⁻¹ * Real.sqrt S with hz
    have hdev : ∀ p, M.chordDist (𝒟.spins m Pt V u Z (blockPt m 𝒟.L Y p))
        (expG M 𝒟.T (𝒟.mean m Pt V u (blockPt m 𝒟.L Y p)) * V Y) ≤ Cl * z := fun p => by
      have h1 := 𝒟.envd_spin_dev m (C := Cl) (u := u) (𝒟.envd_not_hole m hfar (hpt p)) (hsupp p) (by linarith)
        (by rw [hTe]; exact hlip) ((hmean m hm Pt _ _ (hX p) V hV u).trans (by
          have := N.mean_small zero_le_one (by linarith : (1 : ℝ) ≤ A)
          rwa [one_mul] at this)) Z
      rwa [blockOf_blockPt] at h1
    have h1 := hpred m hm Pt Y hfar V hV u
    have h2 : fnorm (blockMatrixMean M 𝒟.spec (fun p => 𝒟.spins m Pt V u Z (blockPt m 𝒟.L Y p)) - M.ρ (V Y)) ≤
        Cl * z + C₁ * 𝒟.t := by
      have h3 : blockMatrixMean M 𝒟.spec (fun p => 𝒟.spins m Pt V u Z (blockPt m 𝒟.L Y p)) - M.ρ (V Y) =
          ∑ p, (𝒟.spec.b_wt p : ℂ) • (M.ρ (𝒟.spins m Pt V u Z (blockPt m 𝒟.L Y p)) -
            M.ρ (expG M 𝒟.T (𝒟.mean m Pt V u (blockPt m 𝒟.L Y p)) * V Y)) +
          (∑ p, (𝒟.spec.b_wt p : ℂ) • M.ρ (expG M 𝒟.T (𝒟.mean m Pt V u (blockPt m 𝒟.L Y p)) * V Y) - M.ρ (V Y)) := by
        unfold blockMatrixMean
        simp_rw [smul_sub, Finset.sum_sub_distrib]
        abel
      rw [h3]
      refine (fnorm_add_le _ _).trans (add_le_add ?_ h1)
      refine (fnorm_sum_smul_le _ _ _).trans ?_
      calc _ ≤ ∑ p, 𝒟.spec.b_wt p * (Cl * z) := Finset.sum_le_sum fun p _ => by
            rw [abs_of_nonneg (𝒟.spec.hb_nonneg p)]
            exact mul_le_mul_of_nonneg_left (hdev p) (𝒟.spec.hb_nonneg p)
        _ = Cl * z := by rw [← Finset.sum_mul, 𝒟.spec.hb_sum, one_mul]
    rw [not_and_or, not_lt, not_lt] at hfail
    rcases hfail with hfail | hfail
    · -- half the tube radius
      have h3 := N.t_small p3 hA3
      have h4 : C₁ * 𝒟.t ≤ δ / 4 := by
        rw [div_mul_eq_mul_div, div_le_one hδ] at h3; linarith
      refine N.gain_one hA0 (κ := δ / (4 * Cl)) (by positivity) ?_ hS0 ?_
      · have h5 : (Cl / δ) ^ 2 * (δ / (4 * Cl)) ^ 2 = 1 / 16 := by
          have : Cl ≠ 0 := by linarith
          field_simp
          norm_num
        have h6 := mul_le_mul_of_nonneg_right hA2 (sq_nonneg (δ / (4 * Cl)))
        linarith
      · rw [div_le_iff₀ (by positivity)]; linarith
    · -- the noise threshold
      have h4 : C₁ * 𝒟.t ≤ 𝒟.W * 𝒟.t / 4 := by
        have := mul_le_mul_of_nonneg_right N.A₀_le_W ht.le; linarith
      have h5 : 𝒟.t ≤ 𝒟.W * 𝒟.t := le_mul_of_one_le_left ht.le hW
      refine N.gain_t hA0 (c := 4 * Cl) (by positivity) (le_trans (le_of_eq (by ring)) hA1) hS0 ?_
      rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨fun τ hτ Pt hfree V hV u tag Z => ?_, fun B hB r v z hv hz V hV u tag Z => ?_⟩
  · -- the size
    rw [hval, hmaj, hgrow]
    have hτ4 : τ ≤ 4 * 𝒟.t' := by have := N'.t'_pos; rcases hτ with rfl | rfl <;> linarith
    by_cases hc : fnorm (blockMatrixMean M 𝒟.spec (fun p => 𝒟.spins m Pt V u Z (blockPt m 𝒟.L Y p)) - M.ρ (V Y)) < δ / 2 ∧
        fnorm (blockMatrixMean M 𝒟.spec (fun p => 𝒟.spins m Pt V u Z (blockPt m 𝒟.L Y p)) - M.ρ (V Y)) < 𝒟.W * 𝒟.t / 2
    · rw [envd_noise_one 𝒟.spec hWt _ _ (by rw [hspecδ]; exact hc.1.le) hc.2.le, sub_self, abs_zero]; positivity
    · refine N.pay_size ?_ (hgain Pt hfree V (fun e' h1 h2 h3 => (hV e' h1 h2 h3).trans hτ4) u Z hc)
      have h1 := envd_noise_mem 𝒟.spec (𝒟.W * 𝒟.t) (V Y) (fun p => 𝒟.spins m Pt V u Z (blockPt m 𝒟.L Y p))
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  · -- the derivatives
    simp only [hval]
    rw [hmaj, hgrow]
    set S := 𝒟.fieldSq m (.noise Y) Z with hS
    have hfar := envd_far_empty 𝒟 m 14 B₀
    have hVgood := envd_small_good hV (∅ : Finset (Seed m 𝒟.L))
    set q₀ := 𝒟.spins m ∅ V u Z with hq₀
    have hcurve : ∀ p, _ := fun p => hspin m hm (blockPt m 𝒟.L Y p) (𝒟.supp m (.noise Y)) (hX p) B hB r v z
      (fun k Y' hY' => hv k Y' hY') (fun k => hz k _ (hsupp p)) V hV u Z
    choose y hy hy0 hye hyD using hcurve
    rw [hTe] at hye
    have hyc : ∀ p, ContDiffAt ℝ 8 (fun θ => (WithLp.ofLp (y p θ) : Fin M.dim → ℝ)) 0 := fun p => (envd_ofLp (hy p)).1
    -- the block spin
    set w : (Fin r → ℝ) → Fin M.dim → ℝ := fun θ a => ∑ i, θ i * v i Y a with hw
    have hw0 : w 0 = 0 := by funext a; simp [hw]
    have hvb : ∀ i a, |v i Y a| ≤ 𝒟.t' * B := fun i a => by
      refine abs_le_of_sq_le_sq ?_ (by have := N'.t'_pos; positivity)
      exact (Finset.single_le_sum (f := fun a => v i Y a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans
        (hv i Y hYs)
    obtain ⟨hwc, hwD⟩ := envd_linear_rate (fun i a => v i Y a) (by have := N'.t'_pos; positivity) hvb
    set f : (Fin r → ℝ) → ℝ := fun θ => envdNoise 𝒟.spec (𝒟.W * 𝒟.t) (moveCfg M 𝒟.T v θ V Y)
      (fun p => 𝒟.spins m ∅ (moveCfg M 𝒟.T v θ V) u (Z + ∑ k, θ k • z k) (blockPt m 𝒟.L Y p)) - 1 with hf
    -- the family near zero
    have hcfg : ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), (fun p => 𝒟.spins m ∅ (moveCfg M 𝒟.T v θ V) u (Z + ∑ k, θ k • z k)
        (blockPt m 𝒟.L Y p)) = fun p => expG M T (y p θ) * q₀ (blockPt m 𝒟.L Y p) := by
      filter_upwards [eventually_all.mpr hye] with θ hθ
      funext p
      rw [← hθ p, hTe]
    have hmove : ∀ θ, moveCfg M 𝒟.T v θ V Y = expG M T (w θ) * V Y := fun θ => by rw [hTe]; rfl
    have hτs : ((𝒟.W * 𝒟.t)⁻¹) ^ 2 ≤ (𝒟.t⁻¹) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hWt.le) (inv_anti₀ ht (le_mul_of_one_le_left ht.le hW)) 2
    have hjet : ∀ D : ℝ, 1 ≤ D → (∀ p, ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j (y p) 0‖ ≤ D ^ j) →
        (∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j w 0‖ ≤ D ^ j) →
        EnvdJet f 0 (Cn + 1) (k * (𝒟.t⁻¹) ^ 2 * D) := by
      intro D hD h1 h2
      have h3 := hcalc hL (fun p θ => (WithLp.ofLp (y p θ) : Fin M.dim → ℝ)) w 0 D hD hyc
        (fun p => by simp only [hy0]; rfl) (fun p j hj1 hj => ((envd_ofLp (hy p)).2 j hj).trans (h1 p j hj1 hj))
        hwc.contDiffAt hw0 h2 (fun p => q₀ (blockPt m 𝒟.L Y p)) (V Y) (𝒟.W * 𝒟.t) ((𝒟.t⁻¹) ^ 2)
        (one_le_pow₀ N.one_le_tinv) hτs
      refine (h3.add (envd_jet_const (-1 : ℝ) (by simp) (by positivity))).congr ?_
      filter_upwards [hcfg] with θ hθ
      simp only [hf]
      rw [hθ, hmove, hspec]; ring
    by_cases hc : fnorm (blockMatrixMean M 𝒟.spec (fun p => q₀ (blockPt m 𝒟.L Y p)) - M.ρ (V Y)) < δ / 2 ∧
        fnorm (blockMatrixMean M 𝒟.spec (fun p => q₀ (blockPt m 𝒟.L Y p)) - M.ρ (V Y)) < 𝒟.W * 𝒟.t / 2
    · -- the default holds near the base point
      have hcont : ContinuousAt (fun θ => fnorm (blockMatrixMean M 𝒟.spec (fun p => expG M T (y p θ) *
          q₀ (blockPt m 𝒟.L Y p)) - M.ρ (expG M T (w θ) * V Y))) 0 := by
        refine envd_fnorm_cont fun i j => ContinuousAt.sub (envd_blockMean_cont 𝒟.spec (fun p => ?_) i j)
          (envd_rho_cont (envd_spin_cont ch hwc.continuous.continuousAt (V Y)) i j)
        exact envd_spin_cont ch (hyc p).continuousAt _
      have h0 : fnorm (blockMatrixMean M 𝒟.spec (fun p => expG M T (y p 0) * q₀ (blockPt m 𝒟.L Y p)) -
          M.ρ (expG M T (w 0) * V Y)) = fnorm (blockMatrixMean M 𝒟.spec (fun p => q₀ (blockPt m 𝒟.L Y p)) - M.ρ (V Y)) := by
        have h1 : ∀ p, expG M T (y p 0) = 1 := fun p => by rw [hy0]; exact expG_zero M T
        simp only [h1, hw0, expG_zero, one_mul]
      have hzero : f =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [hcfg, hcont.eventually_lt (continuousAt_const (y := δ / 2)) (by rw [h0]; exact hc.1),
          hcont.eventually_lt (continuousAt_const (y := 𝒟.W * 𝒟.t / 2)) (by rw [h0]; exact hc.2)] with θ h1 h2 h3
        simp only [hf]
        rw [h1, hmove, envd_noise_one 𝒟.spec hWt _ _ (by rw [hspecδ]; exact h2.le) h3.le, sub_self]
      have hj := (envd_jet_const (E := Fin r → ℝ) (x := 0) (K := 0) (D := 0) (0 : ℝ) (by simp) le_rfl).congr hzero
      refine ⟨hj.1, fun hr => (hj.mixed hr).trans ?_⟩
      rw [zero_mul]; positivity
    · have hSbig := hgain ∅ hfar V hVgood u Z hc
      constructor
      · obtain ⟨D₁, hD1, hD₁⟩ := envd_exists_rate y 0
        obtain ⟨D₂, hD2, hD₂⟩ := envd_exists_rate (fun _ : Unit => w) 0
        exact (hjet (max D₁ D₂) (hD1.trans (le_max_left _ _))
          (fun p j hj1 hj => (hD₁ p j hj1 hj).trans (pow_le_pow_left₀ (by linarith) (le_max_left _ _) j))
          (fun j hj1 hj => (hD₂ () j hj1 hj).trans (pow_le_pow_left₀ (by linarith) (le_max_right _ _) j))).1
      · intro hr
        set D := 16 * ((𝒟.R : ℝ) ^ 12 * B * Real.exp (𝒟.R * 𝒟.envdAng S)) with hDdef
        have hang0 : 0 ≤ 𝒟.envdAng S := by unfold GasData.envdAng; positivity
        have hR := N.one_le_R
        have hE1 : 1 ≤ Real.exp (𝒟.R * 𝒟.envdAng S) := Real.one_le_exp (by positivity)
        have hG1 : B ≤ (𝒟.R : ℝ) ^ 12 * B * Real.exp (𝒟.R * 𝒟.envdAng S) := by
          have h1 : B ≤ (𝒟.R : ℝ) ^ 12 * B := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hR)
          exact h1.trans (le_mul_of_one_le_right (by positivity) hE1)
        have hD1 : 1 ≤ D := by linarith
        refine N.finish hr hB (hjet D hD1 (fun p j hj1 hj => (hyD p hr j hj1 hj).trans ?_)
          fun j hj1 hj => (hwD hr j hj1).trans ?_) (by positivity) (c := 16 * k) (by linarith) ?_ hA4 hA64 hSbig
        · have h1 : ‖𝒟.ang m ∅ V u Z (blockPt m 𝒟.L Y p)‖ ≤ 𝒟.envdAng S :=
            𝒟.envd_ang_le m (𝒟.envd_not_hole m hfar (hpt p)) (hsupp p) (hmean m hm ∅ _ _ (hX p) V hVgood u) Z
          have h2 : (𝒟.R : ℝ) ^ 12 * B * Real.exp (𝒟.R * ‖𝒟.ang m ∅ V u Z (blockPt m 𝒟.L Y p)‖) ≤ D := by
            have h3 : (𝒟.R : ℝ) ^ 12 * B * Real.exp (𝒟.R * ‖𝒟.ang m ∅ V u Z (blockPt m 𝒟.L Y p)‖) ≤
                (𝒟.R : ℝ) ^ 12 * B * Real.exp (𝒟.R * 𝒟.envdAng S) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 (by linarith))) (by positivity)
            linarith
          exact (mul_le_of_le_one_right (by positivity) N.t_le_one).trans (pow_le_pow_left₀ (by positivity) h2 j)
        · refine pow_le_pow_left₀ (by have := N'.t'_pos; positivity) ?_ j
          have h1 : 𝒟.t' ≤ 2 := by linarith [N'.t'_le, N.t_le_one]
          have h2 : 𝒟.t' * B ≤ 2 * B := mul_le_mul_of_nonneg_right h1 (by linarith)
          linarith
        · have h1 : (𝒟.t⁻¹) ^ 2 ≤ (𝒟.t⁻¹) ^ 3 := pow_le_pow_right₀ N.one_le_tinv (by norm_num)
          calc k * (𝒟.t⁻¹) ^ 2 * D ≤ k * (𝒟.t⁻¹) ^ 3 * D := by gcongr
            _ = _ := by rw [hDdef]; ring

end PCMMassGap
