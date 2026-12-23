-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvDefaultPred30B
public import PCMMassGap.Proofs.SectionThreeGasEnvDefaultCalc30B
import Mathlib

/-!
# Section 3, the gas of one step: common steps for the three classes of opened defaults

`v1.tex` lines 1041-1066.

* `envd_ang_le`: the angle at a free site is at most `R⁹ t + b^{-1/2} (∑ |Z|²)^{1/2}`.
* `envd_spin_dev`: the spin differs from the predicted one by at most a multiple of the second term.
* `envd_gain_*`: a failed test forces `∑ |Z|² ≥ 64 R⁴ p`.
* `envd_finish`: then all derivatives are paid.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open Classical Filter

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] {Pt : Finset (Seed m 𝒟.L)}

lemma envd_fieldSq_nonneg (α : Atom m 𝒟.L) (Z : Field M m 𝒟.L) : 0 ≤ 𝒟.fieldSq m α Z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The field at one site above the support. -/
lemma envd_field_site {α : Atom m 𝒟.L} {x : TorusSite (m * 𝒟.L)} (hx : blockOfFine m 𝒟.L x ∈ 𝒟.supp m α)
    (Z : Field M m 𝒟.L) : ∑ a, Z (x, a) ^ 2 ≤ 𝒟.fieldSq m α Z :=
  Finset.single_le_sum (f := fun x => ∑ a, Z (x, a) ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

/-- Size of the angles at a free site. -/
noncomputable def envdAng (S : ℝ) : ℝ := (𝒟.R : ℝ) ^ 9 * 𝒟.t + Real.sqrt 𝒟.b⁻¹ * Real.sqrt S

lemma envd_ang_eq {x : TorusSite (m * 𝒟.L)} (hx : x ∉ 𝒟.hole m Pt) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (Z : Field M m 𝒟.L) : 𝒟.ang m Pt V u Z x = fun a => 𝒟.mean m Pt V u x a + Real.sqrt 𝒟.b⁻¹ * Z (x, a) := by
  funext a; unfold ang; rw [ite_eq_right hx]

lemma envd_spins_eq {x : TorusSite (m * 𝒟.L)} (hx : x ∉ 𝒟.hole m Pt) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (Z : Field M m 𝒟.L) : 𝒟.spins m Pt V u Z x =
      expG M 𝒟.T (fun a => 𝒟.mean m Pt V u x a + Real.sqrt 𝒟.b⁻¹ * Z (x, a)) * V (blockOfFine m 𝒟.L x) := by
  unfold spins; rw [ite_eq_right hx, 𝒟.envd_ang_eq m hx]

/-- **Size of the angles.** -/
lemma envd_ang_le {α : Atom m 𝒟.L} {x : TorusSite (m * 𝒟.L)} (hx : x ∉ 𝒟.hole m Pt)
    (hxα : blockOfFine m 𝒟.L x ∈ 𝒟.supp m α) {V : TorusConfig M m} {u : TorusConfig M (m * 𝒟.L)}
    (hmean : ‖𝒟.mean m Pt V u x‖ ≤ (𝒟.R : ℝ) ^ 9 * 𝒟.t) (Z : Field M m 𝒟.L) :
    ‖𝒟.ang m Pt V u Z x‖ ≤ 𝒟.envdAng (𝒟.fieldSq m α Z) := by
  rw [𝒟.envd_ang_eq m hx]
  have h0 : 0 ≤ Real.sqrt 𝒟.b⁻¹ * Real.sqrt (𝒟.fieldSq m α Z) := by positivity
  refine (pi_norm_le_iff_of_nonneg (add_nonneg ((norm_nonneg _).trans hmean) h0)).mpr fun a => ?_
  refine (norm_add_le _ _).trans (add_le_add ((norm_le_pi_norm (𝒟.mean m Pt V u x) a).trans hmean) ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  exact (Finset.single_le_sum (f := fun a => Z (x, a) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans
    (𝒟.envd_field_site m hxα Z)

/-- **Deviation from the prediction.** -/
lemma envd_spin_dev {α : Atom m 𝒟.L} {x : TorusSite (m * 𝒟.L)} (hx : x ∉ 𝒟.hole m Pt)
    (hxα : blockOfFine m 𝒟.L x ∈ 𝒟.supp m α) {V : TorusConfig M m} {u : TorusConfig M (m * 𝒟.L)} {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ (μ ζ : Fin M.dim → ℝ) (v : M.G), ‖μ‖ ≤ 1 →
      M.chordDist (expG M 𝒟.T (fun a => μ a + ζ a) * v) (expG M 𝒟.T μ * v) ≤ C * Real.sqrt (∑ a, ζ a ^ 2))
    (hmean : ‖𝒟.mean m Pt V u x‖ ≤ 1) (Z : Field M m 𝒟.L) :
    M.chordDist (𝒟.spins m Pt V u Z x) (expG M 𝒟.T (𝒟.mean m Pt V u x) * V (blockOfFine m 𝒟.L x)) ≤
      C * (Real.sqrt 𝒟.b⁻¹ * Real.sqrt (𝒟.fieldSq m α Z)) := by
  rw [𝒟.envd_spins_eq m hx]
  refine (hlip _ _ _ hmean).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have h1 : ∑ a, (Real.sqrt 𝒟.b⁻¹ * Z (x, a)) ^ 2 = Real.sqrt 𝒟.b⁻¹ ^ 2 * ∑ a, Z (x, a) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => mul_pow _ _ _
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (𝒟.envd_field_site m hxα Z)) (Real.sqrt_nonneg _)

end GasData

namespace GasData.EnvdNums

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {hM : IsSimpleNonAbelianModel M} {r₀ A₀ A : ℝ}
  (N : 𝒟.EnvdNums hM r₀ A₀ A)

include N

lemma b_pos (hA : 0 < A) : 0 < 𝒟.b := by
  have h1 := N.one_le_R
  have h2 := N.one_le_p
  exact lt_of_lt_of_le (by positivity) N.field

/-- A lower bound of the deviation gives a lower bound of the field. -/
lemma gain_sq (hA : 0 < A) {κ S : ℝ} (hκ : 0 ≤ κ) (hS : 0 ≤ S) (h : κ ≤ Real.sqrt 𝒟.b⁻¹ * Real.sqrt S) :
    𝒟.b * κ ^ 2 ≤ S := by
  have hb := N.b_pos hA
  have h1 := pow_le_pow_left₀ hκ h 2
  rw [mul_pow, Real.sq_sqrt (inv_pos.mpr hb).le, Real.sq_sqrt hS] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hb.le
  rwa [mul_inv_cancel_left₀ hb.ne'] at h2

/-- **A deviation of size `t / c`** forces a large field. -/
lemma gain_t (hA : 0 < A) {c S : ℝ} (hc : 0 < c) (hcA : 128 * c ^ 2 ≤ A) (hS : 0 ≤ S)
    (h : 𝒟.t / c ≤ Real.sqrt 𝒟.b⁻¹ * Real.sqrt S) : 64 * (𝒟.R : ℝ) ^ 4 * 𝒟.p ≤ S := by
  have h1 := N.gain_sq hA (div_nonneg N.t_pos.le hc.le) hS h
  have hp := N.one_le_p
  have hR4 : 0 ≤ (𝒟.R : ℝ) ^ 4 := by positivity
  have h2 : 128 * c ^ 2 * (𝒟.R : ℝ) ^ 4 * 𝒟.p ≤ 𝒟.p ^ 2 := by
    rw [sq 𝒟.p]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hcA hR4).trans N.rate) (by linarith)
  have h3 := N.width
  have h4 : 𝒟.b * (𝒟.t / c) ^ 2 * c ^ 2 = 𝒟.b * 𝒟.t ^ 2 := by field_simp
  have h5 := mul_le_mul_of_nonneg_right h1 (sq_nonneg c)
  have h6 : 64 * (𝒟.R : ℝ) ^ 4 * 𝒟.p * c ^ 2 ≤ S * c ^ 2 := by linarith
  exact le_of_mul_le_mul_right h6 (by positivity)

/-- **A deviation of a fixed size** forces a very large field. -/
lemma gain_one (hA : 0 < A) {κ S : ℝ} (hκ : 0 < κ) (hκA : 64 ≤ A * κ ^ 2) (hS : 0 ≤ S)
    (h : κ ≤ Real.sqrt 𝒟.b⁻¹ * Real.sqrt S) : 64 * (𝒟.R : ℝ) ^ 4 * 𝒟.p ≤ S := by
  have h1 := N.gain_sq hA hκ.le hS h
  have hp := N.one_le_p
  have h2 := mul_le_mul_of_nonneg_right N.field (sq_nonneg κ)
  have h3 : 64 * ((𝒟.R : ℝ) ^ 4 * 𝒟.p) ≤ A * κ ^ 2 * ((𝒟.R : ℝ) ^ 4 * 𝒟.p) :=
    mul_le_mul_of_nonneg_right hκA (by positivity)
  linarith

/-- Small multiples of the predicted angles. -/
lemma mean_small {c : ℝ} (hc : 0 ≤ c) (hcA : c ≤ A) : c * ((𝒟.R : ℝ) ^ 9 * 𝒟.t) ≤ 1 := by
  have hR := N.one_le_R
  have ht := N.t_pos
  refine le_trans (mul_le_mul hcA ?_ (by positivity) (hc.trans hcA)) N.small
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by norm_num)) ht.le

lemma t_small {c : ℝ} (hc : 0 ≤ c) (hcA : c ≤ A) : c * 𝒟.t ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc) (N.mean_small hc hcA)
  exact le_mul_of_one_le_left N.t_pos.le (one_le_pow₀ N.one_le_R)

lemma one_le_tinv : 1 ≤ 𝒟.t⁻¹ := (one_le_inv₀ N.t_pos).mpr N.t_le_one

/-- **Payment of the size.** -/
lemma pay_size {S x : ℝ} (hx : |x| ≤ 1) (hS : 64 * (𝒟.R : ℝ) ^ 4 * 𝒟.p ≤ S) :
    |x| ≤ Real.exp (-(2 * 𝒟.p)) / 2 * Real.exp (((𝒟.R : ℝ) ^ 4)⁻¹ * S) :=
  hx.trans (envd_pay_one N.one_le_R N.one_le_p hS)

/-- **Payment of the derivatives.** -/
lemma finish {r : ℕ} (hr : r ≤ 8) {f : (Fin r → ℝ) → ℝ} {B S C D c : ℝ} (hB : 1 ≤ B) (hj : EnvdJet f 0 C D)
    (hD0 : 0 ≤ D) (hc : 1 ≤ c)
    (hD : D ≤ c * B * ((𝒟.R : ℝ) ^ 12 * Real.exp (𝒟.R * 𝒟.envdAng S) * (𝒟.t⁻¹) ^ 3)) (hCA : C * c ^ 8 ≤ A) (hA : 64 ≤ A)
    (hS : 64 * (𝒟.R : ℝ) ^ 4 * 𝒟.p ≤ S) :
    |iteratedFDeriv ℝ r f 0 (fun i => Pi.single i 1)| ≤
      B ^ 8 * (Real.exp (-(2 * 𝒟.p)) / 2) * Real.exp (((𝒟.R : ℝ) ^ 4)⁻¹ * S) := by
  have hR := N.one_le_R
  have ht := N.t_pos
  have hb := N.b_pos (by linarith : 0 < A)
  have hS0 : 0 ≤ S := le_trans (by have := N.one_le_p; positivity) hS
  set G := (𝒟.R : ℝ) ^ 12 * Real.exp (𝒟.R * 𝒟.envdAng S) * (𝒟.t⁻¹) ^ 3 with hG
  have hang : 0 ≤ 𝒟.envdAng S := by unfold GasData.envdAng; positivity
  have hG1 : 1 ≤ G := by
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) ?_)
      (one_le_pow₀ N.one_le_tinv)
    exact Real.one_le_exp (by positivity)
  have hpay := envd_pay (m := 𝒟.envdAng S) (c := 1) hR N.one_le_p hb ht hA (by linarith) N.field N.small
    N.pow N.rate hS (by unfold GasData.envdAng; rw [one_mul])
  have hbig : 1 ≤ c * B * G := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hB) hG1
  have h1 : D ^ r ≤ (c * B * G) ^ 8 :=
    (pow_le_pow_left₀ hD0 hD r).trans (pow_le_pow_right₀ hbig hr)
  calc |iteratedFDeriv ℝ r f 0 (fun i => Pi.single i 1)| ≤ C * D ^ r := hj.mixed hr
    _ ≤ C * (c * B * G) ^ 8 := mul_le_mul_of_nonneg_left h1 hj.nonneg
    _ = B ^ 8 * (C * c ^ 8 * G ^ 8) := by ring
    _ ≤ B ^ 8 * (A * G ^ 8) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCA (by positivity)) (by positivity)
    _ ≤ B ^ 8 * (Real.exp (-(2 * 𝒟.p)) / 2 * Real.exp (((𝒟.R : ℝ) ^ 4)⁻¹ * S)) :=
        mul_le_mul_of_nonneg_left hpay (by positivity)
    _ = _ := by ring

end GasData.EnvdNums

/-- Every finite collection of smooth families has some rate. -/
lemma envd_exists_rate {ι : Type} [Fintype ι] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (y : ι → E → F) (x : E) : ∃ D : ℝ, 1 ≤ D ∧ ∀ i, ∀ j : ℕ, 1 ≤ j → j ≤ 8 →
      ‖iteratedFDeriv ℝ j (y i) x‖ ≤ D ^ j := by
  let Q : ℝ := ∑ i, ∑ j ∈ Finset.range 9, ‖iteratedFDeriv ℝ j (y i) x‖
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨1 + Q, by linarith, fun i j hj1 hj => ?_⟩
  have h1 : ‖iteratedFDeriv ℝ j (y i) x‖ ≤ Q :=
    (Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j (y i) x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (by omega : j < 9))).trans
    (Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range 9, ‖iteratedFDeriv ℝ j (y i) x‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have h2 : 1 + Q ≤ (1 + Q) ^ j := le_self_pow₀ (by linarith) (by omega)
  linarith

/-- Derivatives of a linear family of coordinates. -/
lemma envd_linear_rate {r d : ℕ} (c : Fin r → Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s) (hc : ∀ k a, |c k a| ≤ s) :
    ContDiff ℝ 8 (fun θ : Fin r → ℝ => fun a : Fin d => ∑ k, θ k * c k a) ∧ (r ≤ 8 → ∀ j : ℕ, 1 ≤ j →
      ‖iteratedFDeriv ℝ j (fun θ : Fin r → ℝ => fun a : Fin d => ∑ k, θ k * c k a) 0‖ ≤ (8 * s) ^ j) := by
  let ℓ : (Fin r → ℝ) →L[ℝ] (Fin d → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun θ a => ∑ k, θ k * c k a
      map_add' := fun θ θ' => by funext a; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun t θ => by funext a; simp [Finset.mul_sum, mul_assoc] }
  have hℓ : (fun θ : Fin r → ℝ => fun a : Fin d => ∑ k, θ k * c k a) = ℓ := rfl
  rw [hℓ]
  refine ⟨ℓ.contDiff, fun hr j hj => ?_⟩
  have hℓn : ‖ℓ‖ ≤ 8 * s := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun θ => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
    have hr' : (r : ℝ) ≤ 8 := by exact_mod_cast hr
    calc ‖ℓ θ a‖ = |∑ k, θ k * c k a| := rfl
      _ ≤ ∑ k, |θ k * c k a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin r, ‖θ‖ * s := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          exact mul_le_mul (norm_le_pi_norm θ k) (hc k a) (abs_nonneg _) (norm_nonneg _)
      _ = r * (‖θ‖ * s) := by simp
      _ ≤ 8 * (‖θ‖ * s) := mul_le_mul_of_nonneg_right hr' (by positivity)
      _ = 8 * s * ‖θ‖ := by ring
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hfd : fderiv ℝ ℓ = fun _ => ℓ := by funext y; exact ℓ.fderiv
  rw [← norm_iteratedFDeriv_fderiv, hfd]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [norm_iteratedFDeriv_zero, zero_add, pow_one]; exact hℓn
  · rw [iteratedFDeriv_const_of_ne hn.ne']
    simp only [Pi.zero_apply, norm_zero]
    positivity

/-! ### Continuity, through the entries of the matrices -/

section Continuity

variable {X : Type*} [TopologicalSpace X] {x : X} {M : PCMGroupRep}

lemma envd_fnorm_cont {N : ℕ} {A : X → Matrix (Fin N) (Fin N) ℂ} (h : ∀ i j, ContinuousAt (fun θ => A θ i j) x) :
    ContinuousAt (fun θ => fnorm (A θ)) x := by
  have h1 : (fun θ => fnorm (A θ)) = fun θ => Real.sqrt (∑ j, ∑ i, Complex.normSq (A θ i j)) := by
    funext θ; unfold fnorm; rw [frobNormSq_eq_sum_normSq]
  rw [h1]
  refine Real.continuous_sqrt.continuousAt.comp ?_
  exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ => Complex.continuous_normSq.continuousAt.comp (h i j)

lemma envd_rho_cont {a : X → M.G} (ha : ContinuousAt a x) (i j : Fin M.repDim) :
    ContinuousAt (fun θ => M.ρ (a θ) i j) x := by
  have h1 : Continuous fun g : M.G => M.ρ g i j :=
    (continuous_apply j).comp ((continuous_apply i).comp M.ρ_continuous)
  exact h1.continuousAt.comp ha

lemma envd_spin_cont {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ch : LieChart M T)
    {η : X → Fin M.dim → ℝ} (hη : ContinuousAt η x) (g : M.G) : ContinuousAt (fun θ => expG M T (η θ) * g) x :=
  (ch.exp_cont.continuousAt.comp hη).mul continuousAt_const

lemma envd_chord_cont {a b : X → M.G} (ha : ContinuousAt a x) (hb : ContinuousAt b x) :
    ContinuousAt (fun θ => M.chordDist (a θ) (b θ)) x :=
  envd_fnorm_cont (A := fun θ => M.ρ (a θ) - M.ρ (b θ)) fun i j => (envd_rho_cont ha i j).sub (envd_rho_cont hb i j)

lemma envd_blockMean_cont {L : ℕ} (spec : GroupObsSpec M L) {cfg : X → Fin L × Fin L → M.G}
    (h : ∀ p, ContinuousAt (fun θ => cfg θ p) x) (i j : Fin M.repDim) :
    ContinuousAt (fun θ => blockMatrixMean M spec (cfg θ) i j) x := by
  have h1 : (fun θ => blockMatrixMean M spec (cfg θ) i j) = fun θ => ∑ p, (spec.b_wt p : ℂ) * M.ρ (cfg θ p) i j := by
    funext θ
    unfold blockMatrixMean
    rw [Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => rfl
  rw [h1]
  exact tendsto_finsetSum _ fun p _ => continuousAt_const.mul (envd_rho_cont (h p) i j)

end Continuity

/-- The chord of a bond through its two ends. -/
lemma envd_chord_ends {M : PCMGroupRep} {n : ℕ} [NeZero n] (q : TorusConfig M n) (e : TorusBond n) :
    torusBondChord M n q e = M.chordDist (q (bondEnd1 e)) (q (bondEnd2 e)) := rfl

/-- The step function is between zero and one. -/
lemma envd_transition_mem (w : ℝ) : 0 ≤ Real.smoothTransition w ∧ Real.smoothTransition w ≤ 1 :=
  ⟨Real.smoothTransition.nonneg w, Real.smoothTransition.le_one w⟩

/-- Good output bonds from the domain of the derivatives. -/
lemma envd_small_good {M : PCMGroupRep} {m : ℕ} [NeZero m] {L : ℕ} {τ : ℝ} {X : Finset (TorusSite m)} {V : TorusConfig M m}
    (h : SmallOnTorus M m τ X V) (Pt : Finset (Seed m L)) : ∀ e : TorusBond m, bondEnd1 e ∈ X → bondEnd2 e ∈ X →
      (.inr (.inr e) : Seed m L) ∉ Pt → torusBondChord M m V e ≤ τ := fun e h1 h2 _ => (h e h1 h2).le

/-- Without seeds nothing is near a seed. -/
lemma envd_far_empty {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (r : ℝ)
    (B : Finset (TorusSite (m * 𝒟.L))) : ¬𝒟.near m ∅ r B := by
  rintro ⟨s, hs, -⟩; exact absurd hs (Finset.notMem_empty s)

end PCMMassGap
