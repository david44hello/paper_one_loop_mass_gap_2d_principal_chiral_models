-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvelope30B
public import PCMMassGap.Proofs.SectionThreeGasHitsInt30B
public import PCMMassGap.Proofs.SectionThreeGasHitsGauss30B
public import PCMMassGap.Proofs.SectionThreeGasHitsCov30B
public import PCMMassGap.Proofs.SectionThreeGasHitsDiam30B
import Mathlib

/-!
# Section 3, the gas of one step: a family of letters without seeds

* `HitEnv`: the conclusion of `letter_envelope`.
* `HitSmooth`: the inequalities between the scales for the Gaussian mean of the growth factors.
* `hit_letter_c8`: a letter has eight derivatives in the output spins at a fixed Gaussian field.
* `hit_letter_cont`: a letter is continuous in the Gaussian field.
* `hit_growth_mean`: the mean of the product of the growth factors.
* `hit_family`: the joint bound.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical Filter

/-- The chord distance is continuous. -/
lemma hit_chord_cont {X : Type*} [TopologicalSpace X] (M : PCMGroupRep) {f g : X → M.G} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => M.chordDist (f x) (g x) := by
  have h : Continuous fun x => M.ρ (f x) - M.ρ (g x) := (M.ρ_continuous.comp hf).sub (M.ρ_continuous.comp hg)
  have hentry : ∀ i j, Continuous fun x => (M.ρ (f x) - M.ρ (g x)) i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp h)
  unfold PCMGroupRep.chordDist frobNormSq frobInner
  refine Real.continuous_sqrt.comp ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
  exact (continuous_star.comp (hentry j i)).mul (hentry j i)

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ)

/-- The conclusion of `letter_envelope`. -/
def HitEnv (m : ℕ) [NeZero m] : Prop :=
  ∀ α : Atom m 𝒟.L, ¬α.IsCov → (∀ s, α ≠ .seed s) →
      (∀ τ : ℝ, τ = 𝒟.t' ∨ τ = 4 * 𝒟.t' → ∀ (Pt : Finset (Seed m 𝒟.L)), 𝒟.Free m Pt α →
        ∀ V : TorusConfig M m, (∀ e : TorusBond m, bondEnd1 e ∈ 𝒟.supp m α → bondEnd2 e ∈ 𝒟.supp m α →
          (.inr (.inr e) : Seed m 𝒟.L) ∉ Pt → torusBondChord M m V e ≤ τ) →
        ∀ u tag Z, |𝒟.atomVal m τ Pt V u tag Z α| ≤
          𝒟.maj m α / 2 * Real.exp (𝒟.growth m α * 𝒟.fieldSq m α Z)) ∧
      ∀ (B : ℝ), 1 ≤ B → ∀ (r : ℕ)
        (v : Fin r → TorusSite m → Fin M.dim → ℝ) (z : Fin r → GasData.Field M m 𝒟.L),
        (∀ i, ∀ Y ∈ 𝒟.supp m α, ∑ a, v i Y a ^ 2 ≤ (𝒟.t' * B) ^ 2) →
        (∀ i x, blockOfFine m 𝒟.L x ∈ 𝒟.supp m α → ∑ a, z i (x, a) ^ 2 ≤ (𝒟.p * B) ^ 2) →
        ∀ V : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.t') (𝒟.supp m α) V → ∀ u tag Z,
          ContDiffAt ℝ 8 (fun θ : Fin r → ℝ =>
            𝒟.atomVal m (4 * 𝒟.t') ∅ (moveCfg M 𝒟.T v θ V) u tag (Z + ∑ i, θ i • z i) α) 0 ∧
          (r ≤ 8 → |iteratedFDeriv ℝ r (fun θ : Fin r → ℝ =>
            𝒟.atomVal m (4 * 𝒟.t') ∅ (moveCfg M 𝒟.T v θ V) u tag (Z + ∑ i, θ i • z i) α) 0
              (fun i => Pi.single i 1)| ≤
            B ^ 8 * (𝒟.maj m α / 2) * Real.exp (𝒟.growth m α * 𝒟.fieldSq m α Z))

/-- Coercivity of the cut precision that is used for the window covariance. -/
noncomputable def hitCoer : ℝ := holePrecLowerConst 𝒟.L / 2

/-- Inequalities between the scales for families without seeds. -/
structure HitSmooth : Prop where
  D_ge : 150 ≤ 𝒟.D
  t'_pos : 0 < 𝒟.t'
  frame : IsLieFrame M 𝒟.T
  hist : 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350
  cut : famKExpConst 𝒟.fam * Real.exp (-(𝒟.fam.m_op * (4 * (kernelRange 𝒟.R : ℝ)))) ≤ 𝒟.hitCoer
  big : 10 ^ 7 * ((M.dim : ℝ) + 1) * (𝒟.L : ℝ) ^ 2 / 𝒟.hitCoer ≤ 𝒟.R'

variable {𝒟} {m : ℕ} [NeZero m]

lemma HitSmooth.coer_pos (hf : 𝒟.HitFacts) : 0 < 𝒟.hitCoer := by
  have := holePrecLowerConst_pos (L := 𝒟.L) (by have := hf.L_ge; omega)
  unfold hitCoer; linarith

/-! ### 1. Letters at a fixed field -/

/-- Without seeds the letters do not depend on the frozen spins. -/
lemma hit_atomVal_u (τ : ℝ) (V : TorusConfig M m) (u u' : TorusConfig M (m * 𝒟.L))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : Field M m 𝒟.L) (α : Atom m 𝒟.L) :
    𝒟.atomVal m τ ∅ V u tag Z α = 𝒟.atomVal m τ ∅ V u' tag Z α := by
  have h1 : 𝒟.ang m ∅ V u Z = 𝒟.ang m ∅ V u' Z := by rw [ang_empty, ang_empty]
  have h2 : 𝒟.spins m ∅ V u Z = 𝒟.spins m ∅ V u' Z := by rw [spins_empty, spins_empty]
  have h3 : 𝒟.mean m ∅ V u = 𝒟.mean m ∅ V u' := by rw [mean_empty, mean_empty]
  have h4 : 𝒟.statRow m ∅ V u = 𝒟.statRow m ∅ V u' := by
    unfold statRow; rw [h3, holeAngle_empty, holeAngle_empty]
  unfold atomVal
  rw [h1, h2, h3, h4]

/-- A letter at a fixed field, as a function of the output spins. The directions are `c` times smaller than
in the claim, so that they are at most `t'` on the support. -/
lemma hit_letter_c8 (he : 𝒟.HitEnv m) (hs : 𝒟.HitSmooth) {α : Atom m 𝒟.L} (hc : ¬α.IsCov)
    (hseed : ∀ s, α ≠ .seed s) {O : TorusSite m} {c : ℝ} (hc1 : 1 ≤ c)
    (hdist : ∀ Y ∈ 𝒟.supp m α, (1 + (torusSiteDist m O Y : ℝ)) ^ 8 ≤ c) {X : Finset (TorusSite m)}
    (hX : 𝒟.supp m α ⊆ X) (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (Z : Field M m 𝒟.L) :
    C8Bound M 𝒟.T (fun x => (torusSiteDist m O x : ℝ)) (𝒟.t' / c)
      {V | SmallOnTorus M m (4 * 𝒟.t') X V} (fun V => 𝒟.atomVal m (4 * 𝒟.t') ∅ V u tag Z α)
      (𝒟.maj m α / 2 * Real.exp (𝒟.growth m α * 𝒟.fieldSq m α Z)) := by
  intro r v hv V hV
  have ht := hs.t'_pos
  have hc0 : 0 < c := by linarith
  have h := (he α hc hseed).2 1 le_rfl r v (fun _ => 0) (fun i Y hY => by
    refine (hv i Y).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    calc 𝒟.t' / c * (1 + (torusSiteDist m O Y : ℝ)) ^ 8 ≤ 𝒟.t' / c * c := by
          have := hdist Y hY; gcongr
      _ = 𝒟.t' * 1 := by field_simp) (fun i x _ => by
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity) V (fun e h1 h2 => hV e (hX h1) (hX h2)) u tag Z
  simpa only [smul_zero, Finset.sum_const_zero, add_zero, one_pow, one_mul] using h

/-- A letter is continuous in the Gaussian field. -/
lemma hit_letter_cont (he : 𝒟.HitEnv m) (hp : 0 < 𝒟.p) {α : Atom m 𝒟.L} (hc : ¬α.IsCov)
    (hseed : ∀ s, α ≠ .seed s) {V : TorusConfig M m} (hV : SmallOnTorus M m (4 * 𝒟.t') (𝒟.supp m α) V)
    (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) :
    Continuous fun Z => 𝒟.atomVal m (4 * 𝒟.t') ∅ V u tag Z α := by
  let e : Fin (Fintype.card (TorusSite (m * 𝒟.L) × Fin M.dim)) ≃ TorusSite (m * 𝒟.L) × Fin M.dim :=
    (Fintype.equivFin _).symm
  let z : Fin (Fintype.card (TorusSite (m * 𝒟.L) × Fin M.dim)) → Field M m 𝒟.L := fun i =>
    EuclideanSpace.single (e i) (1 : ℝ)
  have hz : ∀ i x, ∑ a, z i (x, a) ^ 2 ≤ 1 := by
    intro i x
    have h1 : ∑ q, z i q ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq]; simp [z]
    rw [← h1, Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun x => ∑ a, z i (x, a) ^ 2)
      (fun x _ => Finset.sum_nonneg fun a _ => sq_nonneg _) (Finset.mem_univ x)
  have hB : 1 ≤ 𝒟.p * max 1 𝒟.p⁻¹ := by
    calc 1 = 𝒟.p * 𝒟.p⁻¹ := (mul_inv_cancel₀ hp.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hp.le
  rw [continuous_iff_continuousAt]
  intro Z₀
  have h := ((he α hc hseed).2 (max 1 𝒟.p⁻¹) (le_max_left _ _) _ (fun _ _ _ => 0) z
    (fun i Y _ => by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]; positivity)
    (fun i x _ => (hz i x).trans (one_le_pow₀ hB)) V hV u tag Z₀).1.continuousAt
  have hmove : ∀ θ, moveCfg M 𝒟.T (fun (_ : Fin (Fintype.card (TorusSite (m * 𝒟.L) × Fin M.dim))) _ _ => 0) θ V
      = V := fun θ => by
    funext x
    have h0 : (fun a : Fin M.dim => ∑ i, θ i * (0 : ℝ)) = 0 := by funext a; simp
    unfold moveCfg
    rw [h0, expG_zero, one_mul]
  simp only [hmove] at h
  let co : Field M m 𝒟.L → Fin (Fintype.card (TorusSite (m * 𝒟.L) × Fin M.dim)) → ℝ := fun Z i =>
    Z (e i) - Z₀ (e i)
  have hco : Continuous co := by fun_prop
  have hco0 : co Z₀ = 0 := by funext i; simp [co]
  have hsum : ∀ Z, Z₀ + ∑ i, co Z i • z i = Z := by
    intro Z
    ext q
    have h1 : (∑ i, co Z i • z i) q = ∑ i, co Z i * z i q := by simp
    rw [PiLp.add_apply, h1]
    rw [Finset.sum_eq_single (e.symm q) (fun i _ hi => by
      have h2 : q ≠ e i := fun h => hi (by rw [h, Equiv.symm_apply_apply])
      simp [z, h2]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [z, co]
  have h3 : ContinuousAt (fun Z => 𝒟.atomVal m (4 * 𝒟.t') ∅ V u tag (Z₀ + ∑ i, co Z i • z i) α) Z₀ :=
    ContinuousAt.comp (f := co)
      (g := fun θ => 𝒟.atomVal m (4 * 𝒟.t') ∅ V u tag (Z₀ + ∑ i, θ i • z i) α) (by rw [hco0]; exact h)
      hco.continuousAt
  simpa only [hsum] using h3

/-- The domain is open along every family of directions. -/
lemma hit_dom_open (X : Finset (TorusSite m)) (r : ℕ)
    (v : Fin r → TorusSite m → Fin M.dim → ℝ) (V : TorusConfig M m)
    (hV : V ∈ {V | SmallOnTorus M m (4 * 𝒟.t') X V}) :
    ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), moveCfg M 𝒟.T v θ V ∈ {V | SmallOnTorus M m (4 * 𝒟.t') X V} := by
  have hmove : ∀ x, Continuous fun θ : Fin r → ℝ => moveCfg M 𝒟.T v θ V x := fun x => by
    unfold moveCfg
    exact (𝒟.chart.exp_cont.comp (by fun_prop)).mul continuous_const
  have hchord : ∀ e : TorusBond m, Continuous fun θ : Fin r → ℝ =>
      torusBondChord M m (moveCfg M 𝒟.T v θ V) e := fun e =>
    hit_chord_cont M (hmove _) (hmove _)
  refine eventually_all.2 fun e => ?_
  by_cases h : bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X
  · have h0 : torusBondChord M m (moveCfg M 𝒟.T v 0 V) e < 4 * 𝒟.t' := by
      rw [moveCfg_zero]; exact hV e h.1 h.2
    filter_upwards [(hchord e).continuousAt.eventually_lt continuousAt_const h0] with θ hθ _ _ using hθ
  · exact Eventually.of_forall fun θ h1 h2 => absurd ⟨h1, h2⟩ h

/-! ### 2. The mean of the growth factors -/

/-- **Mean of the growth factors.** -/
lemma hit_growth_mean (hf : 𝒟.HitFacts) (hst : 𝒟.HitState m) (hs : 𝒟.HitSmooth) (Γ : Finset (Atom m 𝒟.L))
    (hΓ : ∀ α ∈ Γ, 𝒟.maj m α ≠ 0) (hg : ∀ α : Atom m 𝒟.L, 0 ≤ 𝒟.maj m α) :
    ∫⁻ Z, ENNReal.ofReal (Real.exp (∑ α ∈ Γ, 𝒟.growth m α * 𝒟.fieldSq m α Z)) ∂(𝒟.law m ∅) ≤
      ENNReal.ofReal (2 ^ Γ.card) := by
  have hκ := HitSmooth.coer_pos hf
  have hρ := hf.R'_pos
  have hρ3 : (3 : ℝ) ≤ 𝒟.R' := by exact_mod_cast hf.R'_ge
  have hR1 : (𝒟.R' : ℝ) ≤ 𝒟.R := by exact_mod_cast hf.R'_le
  have hR2 : (𝒟.R : ℝ) ≤ 2 * 𝒟.R' := by exact_mod_cast hf.R_le
  have hR0 : (0 : ℝ) < 𝒟.R := by linarith
  have hL1 : (1 : ℝ) ≤ (𝒟.L : ℝ) ^ 2 :=
    one_le_pow₀ (by have := hf.L_ge; exact_mod_cast (by omega : 1 ≤ 𝒟.L))
  have hd0 : (0 : ℝ) ≤ M.dim := Nat.cast_nonneg _
  have hbig : 10 ^ 7 * ((M.dim : ℝ) + 1) * (𝒟.L : ℝ) ^ 2 ≤ 𝒟.R' * 𝒟.hitCoer := (div_le_iff₀ hκ).1 hs.big
  have hg0 := fun α : Atom m 𝒟.L => hit_growth_nonneg α
  have hR4 : ((𝒟.R : ℝ) ^ 4)⁻¹ ≤ ((𝒟.R' : ℝ) ^ 4)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
  set c : ℝ := 𝒟.hitCoer⁻¹ * ((2 * 𝒟.R + 1 : ℕ) : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc5 : c ≤ 𝒟.hitCoer⁻¹ * (5 * 𝒟.R') := by
    rw [hc]; push_cast; gcongr; linarith
  let b : TorusSite (m * 𝒟.L) → ℝ := fun x =>
    ∑ α ∈ Γ, if blockOfFine m 𝒟.L x ∈ 𝒟.supp m α then 𝒟.growth m α else 0
  have hb0 : ∀ x, 0 ≤ b x := fun x => Finset.sum_nonneg fun α _ => by
    split_ifs; exacts [hg0 α, le_rfl]
  -- the exponent as a diagonal form
  have hform : ∀ Z : Field M m 𝒟.L, ∑ α ∈ Γ, 𝒟.growth m α * 𝒟.fieldSq m α Z =
      ∑ i : TorusSite (m * 𝒟.L) × Fin M.dim, b i.1 * Z i ^ 2 := by
    intro Z
    rw [Fintype.sum_prod_type]
    calc ∑ α ∈ Γ, 𝒟.growth m α * 𝒟.fieldSq m α Z
        = ∑ α ∈ Γ, ∑ x, (if blockOfFine m 𝒟.L x ∈ 𝒟.supp m α then 𝒟.growth m α else 0) *
            ∑ a, Z (x, a) ^ 2 := by
          refine Finset.sum_congr rfl fun α _ => ?_
          unfold fieldSq
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> simp
      _ = ∑ x, b x * ∑ a, Z (x, a) ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
      _ = _ := Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
  -- the covariance
  have hquad := hit_winCov_quad 𝒟 m hκ (hit_cutPrec_lower 𝒟.fam 𝒟.h m 𝒟.R
    (by have := hf.L_ge; omega) hs.hist hs.cut)
  have hS : ∀ v : TorusSite (m * 𝒟.L) × Fin M.dim → ℝ,
      v ⬝ᵥ (Matrix.of fun a a' : TorusSite (m * 𝒟.L) × Fin M.dim =>
        if a.2 = a'.2 then 𝒟.winCov m ∅ a.1 a'.1 else 0) *ᵥ v ≤ c * ∑ i, v i ^ 2 := by
    intro v
    have h1 : v ⬝ᵥ (Matrix.of fun a a' : TorusSite (m * 𝒟.L) × Fin M.dim =>
        if a.2 = a'.2 then 𝒟.winCov m ∅ a.1 a'.1 else 0) *ᵥ v =
        ∑ a, ∑ x, ∑ y, v (x, a) * 𝒟.winCov m ∅ x y * v (y, a) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
      ring
    rw [h1, Fintype.sum_prod_type_right, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hquad fun x => v (x, a)
  -- the rates at one site
  have he4 : Real.exp 4 ≤ 55 := by
    have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    calc Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 4
      _ ≤ 55 := by norm_num
  have hb1 : ∀ x, b x ≤ 22001 * (𝒟.L : ℝ) ^ 2 / (𝒟.R' : ℝ) ^ 2 := by
    intro x
    refine (hit_growth_site hf hst (blockOfFine m 𝒟.L x) Γ hΓ hg).trans ?_
    have h1 : (((16 * 𝒟.R' + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (𝒟.L : ℝ) ^ 2 / (𝒟.R' : ℝ) ^ 2 := by
      rw [inv_eq_one_div]
      refine div_le_div₀ (by positivity) hL1 (by positivity) ?_
      push_cast; gcongr; linarith
    have h2 : ((𝒟.R : ℝ) ^ 4)⁻¹ * (Real.exp 4 * (4 * 𝒟.hitLam)) ≤
        22000 * (𝒟.L : ℝ) ^ 2 / (𝒟.R' : ℝ) ^ 2 := by
      have hlam := hf.lam_pos
      calc _ ≤ ((𝒟.R' : ℝ) ^ 4)⁻¹ * (55 * (4 * 𝒟.hitLam)) := by gcongr
        _ = _ := by unfold hitLam; field_simp; ring
    calc _ ≤ (𝒟.L : ℝ) ^ 2 / (𝒟.R' : ℝ) ^ 2 + 22000 * (𝒟.L : ℝ) ^ 2 / (𝒟.R' : ℝ) ^ 2 := add_le_add h1 h2
      _ = _ := by ring
  have hac : ∀ i : TorusSite (m * 𝒟.L) × Fin M.dim, 4 * c * b i.1 ≤ 1 := by
    intro i
    have h1 := hb1 i.1
    have h2 := hb0 i.1
    calc 4 * c * b i.1 ≤ 4 * (𝒟.hitCoer⁻¹ * (5 * 𝒟.R')) * (22001 * (𝒟.L : ℝ) ^ 2 / (𝒟.R' : ℝ) ^ 2) := by
          gcongr
      _ = 440020 * (𝒟.L : ℝ) ^ 2 / (𝒟.R' * 𝒟.hitCoer) := by field_simp; ring
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          refine le_trans ?_ hbig
          nlinarith
  -- the total rate
  have htot : 2 * c * ∑ i : TorusSite (m * 𝒟.L) × Fin M.dim, b i.1 ≤ Γ.card * (1 / 2) := by
    have h1 : ∑ i : TorusSite (m * 𝒟.L) × Fin M.dim, b i.1 = M.dim * ∑ x, b x := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by simp
    have h2 : ∑ x, b x ≤ Γ.card * ((𝒟.L : ℝ) ^ 2 * (17 * 𝒟.R') ^ 2 * ((𝒟.R' : ℝ) ^ 4)⁻¹) := by
      rw [Finset.sum_comm, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun α hα => ?_
      have h3 : ∑ x : TorusSite (m * 𝒟.L), (if blockOfFine m 𝒟.L x ∈ 𝒟.supp m α then 𝒟.growth m α else 0) ≤
          (𝒟.L : ℝ) ^ 2 * ∑ Y, if Y ∈ 𝒟.supp m α then 𝒟.growth m α else 0 :=
        hit_sum_fine (F := fun Y => if Y ∈ 𝒟.supp m α then 𝒟.growth m α else 0) fun Y => by
          split_ifs; exacts [hg0 α, le_rfl]
      have h4 : (∑ Y, if Y ∈ 𝒟.supp m α then 𝒟.growth m α else 0) = (𝒟.supp m α).card * 𝒟.growth m α := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 3
        ext Y; simp
      rw [h4] at h3
      have h5 := card_supp_le (𝒟 := 𝒟) m α
      have h6 := hit_growth_load hf (hΓ α hα)
      have h7 := hg0 α
      calc _ ≤ (𝒟.L : ℝ) ^ 2 * ((𝒟.supp m α).card * 𝒟.growth m α) := h3
        _ ≤ (𝒟.L : ℝ) ^ 2 * (((16 * 𝒟.R' + 1 : ℕ) : ℝ) ^ 2 * (𝒟.load m α : ℝ) * 𝒟.growth m α) := by gcongr
        _ = (𝒟.L : ℝ) ^ 2 * ((16 * 𝒟.R' + 1 : ℕ) : ℝ) ^ 2 * (𝒟.growth m α * (𝒟.load m α : ℝ)) := by ring
        _ ≤ (𝒟.L : ℝ) ^ 2 * (17 * 𝒟.R') ^ 2 * ((𝒟.R' : ℝ) ^ 4)⁻¹ := by
            refine mul_le_mul ?_ (h6.trans hR4) (mul_nonneg h7 (Nat.cast_nonneg _)) (by positivity)
            push_cast; gcongr; linarith
    rw [h1]
    have hsb : 0 ≤ ∑ x, b x := Finset.sum_nonneg fun x _ => hb0 x
    calc 2 * c * (M.dim * ∑ x, b x) ≤ 2 * (𝒟.hitCoer⁻¹ * (5 * 𝒟.R')) *
          (M.dim * (Γ.card * ((𝒟.L : ℝ) ^ 2 * (17 * 𝒟.R') ^ 2 * ((𝒟.R' : ℝ) ^ 4)⁻¹))) := by gcongr
      _ = Γ.card * (2890 * M.dim * (𝒟.L : ℝ) ^ 2 / (𝒟.R' * 𝒟.hitCoer)) := by field_simp; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [div_le_iff₀ (by positivity)]
          have h8 : 0 ≤ (M.dim : ℝ) * (𝒟.L : ℝ) ^ 2 := by positivity
          nlinarith
  have hmain := hit_gauss_quad hc0 (fun _ => hS) (a := fun i => b i.1) (fun i => hb0 i.1) hac
  simp only [hform]
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  calc Real.exp (2 * c * ∑ i : TorusSite (m * 𝒟.L) × Fin M.dim, b i.1) ≤ Real.exp (Γ.card * (1 / 2)) :=
        Real.exp_le_exp.2 htot
    _ = Real.exp (1 / 2) ^ Γ.card := Real.exp_nat_mul _ _
    _ ≤ 2 ^ Γ.card := by
        refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
        have h9 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have h10 := Real.exp_one_lt_d9
        nlinarith [Real.exp_pos (1 / 2)]

/-! ### 3. The family -/

/-- A family without seeds has no covering labels, and all its letters are free. -/
lemma hit_no_cov {Γ : Finset (Atom m 𝒟.L)} (ha : 𝒟.Adm m Γ) (hp : patOf Γ = ∅) :
    (∀ α ∈ Γ, ¬α.IsCov) ∧ (∀ α ∈ Γ, ∀ s, α ≠ .seed s) ∧ covBonds Γ = ∅ := by
  have h1 : ∀ s, Atom.seed s ∉ Γ := fun s hs => by
    have : s ∈ patOf Γ := Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩
    rw [hp] at this; exact Finset.notMem_empty s this
  refine ⟨fun α hα hc => ?_, fun α hα s h => h1 s (h ▸ hα), ?_⟩
  · obtain ⟨s, hs⟩ := seed_of_cov m ha hα hc
    exact h1 s hs
  · refine Finset.eq_empty_of_forall_notMem fun e he => ?_
    have h := ha.2.2.2 e he
    unfold inSeed at h
    rw [hp] at h; exact Finset.notMem_empty _ h

/-- The weight of a family without seeds as a mean over the tags and the Gaussian field. -/
lemma hit_phi_eq (τ : ℝ) {Γ : Finset (Atom m 𝒟.L)} (ha : 𝒟.Adm m Γ) (hpat : patOf Γ = ∅) (V : TorusConfig M m) :
    𝒟.phi m τ Γ V = ∑ tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L, (∏ Y, 𝒟.spec.b_wt (tag Y)) *
      ∫ Z, ∏ α ∈ Γ, 𝒟.atomVal m τ ∅ V (fun _ => 1) tag Z α ∂(𝒟.law m ∅) := by
  have hprob : IsProbabilityMeasure (𝒟.law m ∅) := by unfold law; infer_instance
  have hcb := (hit_no_cov ha hpat).2.2
  unfold phi
  rw [ite_eq_left ha, hpat, hcb]
  simp_rw [coreVal_empty, one_mul]
  refine Finset.sum_congr rfl fun tag _ => ?_
  congr 1
  have h1 : ∀ ω : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L, ∏ α ∈ Γ, 𝒟.atomVal m τ ∅ V ω.1 tag ω.2 α =
      (1 : ℝ) • ∏ α ∈ Γ, 𝒟.atomVal m τ ∅ V (fun _ => 1) tag ω.2 α := fun ω => by
    rw [one_smul]
    exact Finset.prod_congr rfl fun α _ => hit_atomVal_u τ V _ _ tag ω.2 α
  simp_rw [h1]
  have h2 := integral_prod_smul (μ := M.productHaar (TorusSite (m * 𝒟.L))) (ν := 𝒟.law m ∅)
    (fun _ : TorusConfig M (m * 𝒟.L) => (1 : ℝ)) (fun Z => ∏ α ∈ Γ, 𝒟.atomVal m τ ∅ V (fun _ => 1) tag Z α)
  rw [h2]
  simp

/-- The radius is large. -/
lemma hit_five_le (hf : 𝒟.HitFacts) : (5 : ℝ) ≤ 𝒟.R := by
  have hR1 : (1 : ℝ) ≤ 𝒟.R := by
    have := hf.R'_ge; have := hf.R'_le; exact_mod_cast (by omega : 1 ≤ 𝒟.R)
  have hT : 5 ≤ 𝒟.hitT := by
    have h := hf.T_ge
    have h1 := hit_rate_one hf
    have h2 : 0 ≤ (𝒟.L : ℝ) ^ 2 * 𝒟.hitRate := by positivity
    change 2 * (hitA + 4 + (𝒟.L : ℝ) ^ 2 * 𝒟.hitRate) ≤ 𝒟.hitT at h
    rw [hit_A_eq] at h; linarith
  refine hT.trans ?_
  calc 𝒟.hitT ≤ (𝒟.R : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    _ = 𝒟.R := Real.rpow_one _

/-- The polynomial losses are inside `famBound`. -/
lemma hit_losses {R ρ l : ℝ} {n D : ℕ} (hR : 5 ≤ R) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ R) (hn : (n : ℝ) ≤ l) (hD : 150 ≤ D) :
    ((1 + 4 * ρ * l) ^ 8) ^ 8 * (8 ^ 8 * ((n : ℝ) + 1) ^ 8) ≤ R ^ D * (1 + l) ^ D := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hl : 0 ≤ l := hn0.trans hn
  have h1 : 1 + 4 * ρ * l ≤ 5 * R * (1 + l) := by nlinarith [mul_le_mul_of_nonneg_right hρ hl]
  have h2 : (8 : ℝ) ^ 8 * 5 ^ 64 ≤ R ^ 76 := by
    calc (8 : ℝ) ^ 8 * 5 ^ 64 ≤ 5 ^ 76 := by norm_num
      _ ≤ R ^ 76 := by gcongr
  have h3 : 0 ≤ 1 + 4 * ρ * l := by positivity
  have h4 : ((n : ℝ) + 1) ^ 8 ≤ (1 + l) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
  calc ((1 + 4 * ρ * l) ^ 8) ^ 8 * (8 ^ 8 * ((n : ℝ) + 1) ^ 8)
      ≤ ((5 * R * (1 + l)) ^ 8) ^ 8 * (8 ^ 8 * (1 + l) ^ 8) := by
        gcongr
    _ = (8 ^ 8 * 5 ^ 64) * R ^ 64 * (1 + l) ^ 72 := by ring
    _ ≤ R ^ 76 * R ^ 64 * (1 + l) ^ 72 := by gcongr
    _ = R ^ 140 * (1 + l) ^ 72 := by ring
    _ ≤ R ^ D * (1 + l) ^ D := by
        refine mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega))
          (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity) (by positivity)

/-- The number that turns the directions of the claim into directions of size `t'` on the support, and the
losses it costs. -/
lemma hit_scale (hf : 𝒟.HitFacts) (hst : 𝒟.HitState m) (hs : 𝒟.HitSmooth) {Γ : Finset (Atom m 𝒟.L)}
    (hconn : IsSuppConnected (𝒟.supp m) Γ) (hnc : ∀ α ∈ Γ, ¬α.IsCov) (hns : ∀ α ∈ Γ, ∀ s, α ≠ .seed s)
    (hg : ∀ α : Atom m 𝒟.L, 0 ≤ 𝒟.maj m α) {O : TorusSite m} (hO : O ∈ 𝒟.hull m Γ) :
    ∃ c : ℝ, 1 ≤ c ∧ (∀ Y ∈ 𝒟.hull m Γ, (1 + (torusSiteDist m O Y : ℝ)) ^ 8 ≤ c) ∧
      c ^ 8 * (8 ^ 8 * ((Γ.card : ℝ) + 1) ^ 8 * ∏ α ∈ Γ, 𝒟.maj m α) ≤ 𝒟.famBound m Γ := by
  by_cases hz : ∃ α ∈ Γ, 𝒟.maj m α = 0
  · obtain ⟨α, hα, h0⟩ := hz
    have hP : ∏ α ∈ Γ, 𝒟.maj m α = 0 := Finset.prod_eq_zero hα h0
    have hsum0 : (0 : ℝ) ≤ ∑ Y, (torusSiteDist m O Y : ℝ) := Finset.sum_nonneg fun Y _ => Nat.cast_nonneg _
    refine ⟨(1 + ∑ Y, (torusSiteDist m O Y : ℝ)) ^ 8, one_le_pow₀ (by linarith), fun Y _ => ?_, ?_⟩
    · have h1 : (torusSiteDist m O Y : ℝ) ≤ ∑ Y, (torusSiteDist m O Y : ℝ) :=
        Finset.single_le_sum (f := fun Y => (torusSiteDist m O Y : ℝ)) (fun Y _ => Nat.cast_nonneg _)
          (Finset.mem_univ Y)
      gcongr
    · unfold famBound
      rw [hP]; simp
  · push Not at hz
    set l : ℝ := (𝒟.loadOf m Γ : ℝ) with hl
    have hl0 : 0 ≤ l := Nat.cast_nonneg _
    have hcard : (Γ.card : ℝ) ≤ l := by
      have : Γ.card ≤ 𝒟.loadOf m Γ := by
        unfold loadOf
        calc Γ.card = ∑ _α ∈ Γ, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun α _ => hit_load_pos α
      exact Nat.cast_le.2 this
    refine ⟨(1 + 4 * 𝒟.R' * l) ^ 8, one_le_pow₀ (by have := hf.R'_pos; nlinarith [mul_nonneg this.le hl0]),
      fun Y hY => ?_, ?_⟩
    · have h1 := hit_conn_dist (torusSiteDist m) (torusSiteDist_triangle m) (𝒟.supp m)
        (fun α => 4 * 𝒟.R' * 𝒟.load m α) hconn
        (fun α hα x hx y hy => hit_supp_diam hf hst (hz α hα) (hnc α hα) (hns α hα) hx hy) hO hY
      rw [← Finset.mul_sum] at h1
      have h2 : (torusSiteDist m O Y : ℝ) ≤ 4 * 𝒟.R' * l := by
        have h3 : ((torusSiteDist m O Y : ℕ) : ℝ) ≤ ((4 * 𝒟.R' * ∑ α ∈ Γ, 𝒟.load m α : ℕ) : ℝ) :=
          Nat.cast_le.2 h1
        rw [Nat.cast_mul, Nat.cast_mul] at h3
        exact h3
      gcongr
    · have h1 := hit_losses (R := 𝒟.R) (ρ := 𝒟.R') (l := l) (n := Γ.card) (D := 𝒟.D) (hit_five_le hf)
        hf.R'_pos.le (by exact_mod_cast hf.R'_le) hcard hs.D_ge
      have hP : 0 ≤ ∏ α ∈ Γ, 𝒟.maj m α := Finset.prod_nonneg fun α _ => hg α
      unfold famBound
      calc _ = ((1 + 4 * 𝒟.R' * l) ^ 8) ^ 8 * (8 ^ 8 * ((Γ.card : ℝ) + 1) ^ 8) * ∏ α ∈ Γ, 𝒟.maj m α := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hP

/-- Mean of the product of the envelopes at a fixed field. -/
lemma hit_env_mean (hf : 𝒟.HitFacts) (hst : 𝒟.HitState m) (hs : 𝒟.HitSmooth) (Γ : Finset (Atom m 𝒟.L))
    (hg : ∀ α : Atom m 𝒟.L, 0 ≤ 𝒟.maj m α) :
    Integrable (fun Z => ∏ α ∈ Γ, (𝒟.maj m α / 2 * Real.exp (𝒟.growth m α * 𝒟.fieldSq m α Z))) (𝒟.law m ∅) ∧
      ∫ Z, ∏ α ∈ Γ, (𝒟.maj m α / 2 * Real.exp (𝒟.growth m α * 𝒟.fieldSq m α Z)) ∂(𝒟.law m ∅) ≤
        ∏ α ∈ Γ, 𝒟.maj m α := by
  by_cases hz : ∃ α ∈ Γ, 𝒟.maj m α = 0
  · obtain ⟨α, hα, h0⟩ := hz
    have h1 : (fun Z : Field M m 𝒟.L => ∏ α ∈ Γ, (𝒟.maj m α / 2 *
        Real.exp (𝒟.growth m α * 𝒟.fieldSq m α Z))) = fun _ => 0 := by
      funext Z; exact Finset.prod_eq_zero hα (by rw [h0]; simp)
    rw [h1, Finset.prod_eq_zero hα h0]
    simp
  · push Not at hz
    have hP : 0 ≤ ∏ α ∈ Γ, 𝒟.maj m α := Finset.prod_nonneg fun α _ => hg α
    let G : Field M m 𝒟.L → ℝ := fun Z => Real.exp (∑ α ∈ Γ, 𝒟.growth m α * 𝒟.fieldSq m α Z)
    have hfun : (fun Z : Field M m 𝒟.L => ∏ α ∈ Γ, (𝒟.maj m α / 2 *
        Real.exp (𝒟.growth m α * 𝒟.fieldSq m α Z))) = fun Z => (∏ α ∈ Γ, 𝒟.maj m α) * (2 ^ Γ.card)⁻¹ * G Z := by
      funext Z
      rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, ← Real.exp_sum, div_eq_mul_inv]
    have hG0 : ∀ Z, 0 ≤ G Z := fun Z => (Real.exp_pos _).le
    have hGc : Continuous G := by
      refine Real.continuous_exp.comp (continuous_finsetSum _ fun α _ => continuous_const.mul ?_)
      unfold fieldSq
      fun_prop
    have hGm : AEStronglyMeasurable G (𝒟.law m ∅) := hGc.aestronglyMeasurable
    have hmean := hit_growth_mean hf hst hs Γ hz hg
    have hGi : Integrable G (𝒟.law m ∅) := by
      refine ⟨hGm, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hG0)]
      exact hmean.trans_lt ENNReal.ofReal_lt_top
    have hGint : ∫ Z, G Z ∂(𝒟.law m ∅) ≤ 2 ^ Γ.card := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hG0) hGm]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmean
    rw [hfun]
    refine ⟨hGi.const_mul _, ?_⟩
    rw [integral_const_mul]
    calc (∏ α ∈ Γ, 𝒟.maj m α) * (2 ^ Γ.card)⁻¹ * ∫ Z, G Z ∂(𝒟.law m ∅)
        ≤ (∏ α ∈ Γ, 𝒟.maj m α) * (2 ^ Γ.card)⁻¹ * 2 ^ Γ.card := by gcongr
      _ = _ := by field_simp

/-- **The joint bound of a family without seeds.** -/
theorem hit_family (he : 𝒟.HitEnv m) (hf : 𝒟.HitFacts) (hst : 𝒟.HitState m) (hs : 𝒟.HitSmooth)
    (hg : ∀ α : Atom m 𝒟.L, 0 ≤ 𝒟.maj m α) {Γ : Finset (Atom m 𝒟.L)} (ha : 𝒟.Adm m Γ)
    (hconn : IsSuppConnected (𝒟.supp m) Γ) (hpat : patOf Γ = ∅) {O : TorusSite m} (hO : O ∈ 𝒟.hull m Γ) :
    C8Bound M 𝒟.T (fun x => (torusSiteDist m O x : ℝ)) 𝒟.t'
      {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.hull m Γ) V} (𝒟.phi m (4 * 𝒟.t') Γ) (𝒟.famBound m Γ) := by
  obtain ⟨hnc, hns, -⟩ := hit_no_cov ha hpat
  obtain ⟨c, hc1, hcdist, hcfam⟩ := hit_scale hf hst hs hconn hnc hns hg hO
  have hc0 : 0 < c := by linarith
  have ht : 0 < 𝒟.t' / c := div_pos hs.t'_pos hc0
  have hp : 0 < 𝒟.p := by
    have h1 : 𝒟.hitEps ≤ 1 := by
      have hR : (1 : ℝ) ≤ 𝒟.R' := by have := hf.R'_ge; exact_mod_cast (by omega : 1 ≤ 𝒟.R')
      have hL : (1 : ℝ) ≤ 𝒟.L := by have := hf.L_ge; exact_mod_cast (by omega : 1 ≤ 𝒟.L)
      refine inv_le_one_of_one_le₀ ?_
      have h2 : (1 : ℝ) ≤ (𝒟.L : ℝ) ^ 2 := one_le_pow₀ hL
      have h3 : (1 : ℝ) ≤ (𝒟.R' : ℝ) ^ 4 := one_le_pow₀ hR
      calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
        _ ≤ 10 ^ 8 * (𝒟.L : ℝ) ^ 2 * (𝒟.R' : ℝ) ^ 4 := by gcongr; norm_num
    have h4 := hf.f_seed.trans h1
    rw [← Real.exp_add, Real.exp_le_one_iff, hit_A_eq] at h4
    linarith
  have hsub : ∀ α ∈ Γ, 𝒟.supp m α ⊆ 𝒟.hull m Γ := fun α hα => Finset.subset_biUnion_of_mem _ hα
  let k : Atom m 𝒟.L → Field M m 𝒟.L → ℝ := fun α Z => 𝒟.maj m α / 2 * Real.exp (𝒟.growth m α * 𝒟.fieldSq m α Z)
  obtain ⟨hki, hkm⟩ := hit_env_mean hf hst hs Γ hg
  have hC0 : (0 : ℝ) ≤ 8 ^ 8 * ((Γ.card : ℝ) + 1) ^ 8 := by positivity
  -- the integral for fixed tags
  have htag : ∀ tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L,
      C8Bound M 𝒟.T (fun x => (torusSiteDist m O x : ℝ)) (𝒟.t' / c)
        {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.hull m Γ) V}
        (fun V => ∫ Z, ∏ α ∈ Γ, 𝒟.atomVal m (4 * 𝒟.t') ∅ V (fun _ => 1) tag Z α ∂(𝒟.law m ∅))
        (8 ^ 8 * ((Γ.card : ℝ) + 1) ^ 8 * ∏ α ∈ Γ, 𝒟.maj m α) := by
    intro tag
    have h1 := hit_c8_integral (μ := 𝒟.law m ∅) (T := 𝒟.T) (dist := fun x => (torusSiteDist m O x : ℝ))
      (dom := {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.hull m Γ) V})
      (g := fun Z V => ∏ α ∈ Γ, 𝒟.atomVal m (4 * 𝒟.t') ∅ V (fun _ => 1) tag Z α)
      (K := fun Z => 8 ^ 8 * ((Γ.card : ℝ) + 1) ^ 8 * ∏ α ∈ Γ, k α Z) hs.frame ht (fun x => Nat.cast_nonneg _)
      (fun r v V hV => hit_dom_open (𝒟.hull m Γ) r v V hV)
      (fun Z => C8Bound.prod Γ fun α hα => hit_letter_c8 he hs (hnc α hα) (hns α hα) hc1
        (fun Y hY => hcdist Y (hsub α hα hY)) (hsub α hα) _ tag Z)
      (hki.const_mul _) (fun V hV => (continuous_finsetProd _ fun α hα =>
        hit_letter_cont he hp (hnc α hα) (hns α hα) (fun e h1 h2 => hV e (hsub α hα h1) (hsub α hα h2))
          _ tag).aestronglyMeasurable)
    refine h1.weaken subset_rfl ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hkm hC0
  -- the mean over the tags
  have hsum := C8Bound.sum (Finset.univ : Finset (TorusSite m → Fin 𝒟.L × Fin 𝒟.L)) fun tag _ =>
    (htag tag).const_mul (∏ Y, 𝒟.spec.b_wt (tag Y))
  have hw : ∑ tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L, |∏ Y, 𝒟.spec.b_wt (tag Y)| *
      (8 ^ 8 * ((Γ.card : ℝ) + 1) ^ 8 * ∏ α ∈ Γ, 𝒟.maj m α) =
      8 ^ 8 * ((Γ.card : ℝ) + 1) ^ 8 * ∏ α ∈ Γ, 𝒟.maj m α := by
    rw [← Finset.sum_mul]
    have h2 : ∑ tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L, |∏ Y, 𝒟.spec.b_wt (tag Y)| = 1 := by
      rw [← sum_tag_weights 𝒟 m]
      exact Finset.sum_congr rfl fun tag _ => abs_of_nonneg (Finset.prod_nonneg fun Y _ => 𝒟.spec.hb_nonneg _)
    rw [h2, one_mul]
  rw [hw] at hsum
  refine ((hsum.rescale hc1).weaken subset_rfl hcfam).congr ?_
  funext V
  exact hit_phi_eq _ ha hpat V

end GasData

/-- The radius of a level tends to infinity. -/
lemma hit_rad_tendsto : Tendsto (fun y : ℝ => (levelRad y : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun y => Nat.le_ceil _) ?_
  exact (tendsto_pow_atTop two_ne_zero).comp Real.tendsto_log_atTop

/-- The inequalities for families without seeds hold in the regime of the constants. -/
theorem hit_smooth_facts (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) (d0 σ : ℝ) : GasRegime M hM T ch K d0 σ fun 𝒟 => 𝒟.HitSmooth := by
  refine ⟨1, 150, one_pos, fun W D _ hD δ hδ hδ_le => ⟨16, le_rfl, fun L hL neL hL16 _ fam _ hrate B => ?_⟩⟩
  refine ⟨0, 0, fun Cadm P _ _ => ?_⟩
  have hκ : 0 < holePrecLowerConst L / 2 := by have := holePrecLowerConst_pos hL; linarith
  have hshift : Tendsto (fun y : ℝ => y + blockGamma M L) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hk : Tendsto (fun y : ℝ => (kernelRange (levelRad y) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun y : ℝ => (levelRad y : ℝ) * (1 / 1000) + (-1)) (fun y => ?_)
      (tendsto_atTop_add_const_right _ _ (hit_rad_tendsto.atTop_mul_const (by norm_num)))
    have h1 : levelRad y ≤ 1000 * (levelRad y / 1000 + 1) := (Nat.lt_mul_div_succ _ (by norm_num)).le
    have h2 : (levelRad y : ℝ) ≤ 1000 * ((kernelRange (levelRad y) : ℝ) + 1) := by
      unfold kernelRange; exact_mod_cast h1
    linarith
  have hcut : ∀ᶠ y : ℝ in atTop, famKExpConst fam *
      Real.exp (-(fam.m_op * (4 * (kernelRange (levelRad y) : ℝ)))) ≤ holePrecLowerConst L / 2 := by
    have h1 : Tendsto (fun y : ℝ => famKExpConst fam *
        Real.exp (-(fam.m_op * (4 * (kernelRange (levelRad y) : ℝ))))) atTop (𝓝 (famKExpConst fam * 0)) := by
      refine Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      exact (hk.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).const_mul_atTop fam.hm_op
    rw [mul_zero] at h1
    exact h1.eventually (eventually_le_nhds hκ)
  have hev := (hshift.eventually hcut).and ((hit_rad_tendsto.eventually (eventually_ge_atTop
    (10 ^ 7 * ((M.dim : ℝ) + 1) * (L : ℝ) ^ 2 / (holePrecLowerConst L / 2)))).and (eventually_gt_atTop (1 : ℝ)))
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 hev
  refine ⟨H₀, fun H' hH' h lists _ _ b _ _ S _ N _ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hH₀ H' hH'
  have hlog : 0 < Real.log H' := Real.log_pos h3
  refine ⟨hD, ?_, hT, ?_, h1, h2⟩
  · change 0 < H' ^ (-(1 / 2 : ℝ)) * Real.log H' ^ P
    have : 0 < H' := by linarith
    positivity
  · refine le_trans ?_ hrate.hist_small
    have hm := fam.hm_op
    have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    refine div_le_div_of_nonneg_left fam.hC_hist (by positivity) ?_
    refine mul_le_mul_of_nonneg_right ?_ hL0.le
    nlinarith [sq_nonneg fam.m_op]

end PCMMassGap
