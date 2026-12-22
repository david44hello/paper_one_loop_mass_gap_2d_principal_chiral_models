-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvOldSpin30B
public import PCMMassGap.Proofs.SectionThreeGasEnvOldScale30B
public import PCMMassGap.Proofs.SectionThreeGasSpins30B
import Mathlib

/-!
# Section 3, the gas of one step: angles and fine spins of the empty pattern along curves

`GasData.EnvoCurve`: the angle and the fine spin at a site along moved output spins and a moved field, with one number
`D` for the cost of a derivative. `envo_curve` gives it from the shared lemmas, `envo_att` gives the attached profile.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] {r : ℕ}

/-- The angle at `x` along moved output spins and a moved field, for the empty pattern. -/
noncomputable def envoAng (v : Fin r → TorusSite m → Fin M.dim → ℝ) (z : Fin r → Field M m 𝒟.L)
    (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (Z : Field M m 𝒟.L) (θ : Fin r → ℝ) :
    TorusSite (m * 𝒟.L) → Fin M.dim → ℝ :=
  𝒟.ang m ∅ (moveCfg M 𝒟.T v θ V) u (Z + ∑ k, θ k • z k)

/-- The fine spins along moved output spins and a moved field, for the empty pattern. -/
noncomputable def envoSpin (v : Fin r → TorusSite m → Fin M.dim → ℝ) (z : Fin r → Field M m 𝒟.L)
    (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (Z : Field M m 𝒟.L) (θ : Fin r → ℝ) :
    TorusConfig M (m * 𝒟.L) :=
  𝒟.spins m ∅ (moveCfg M 𝒟.T v θ V) u (Z + ∑ k, θ k • z k)

/-- Angle and spin at `x` along the family. A derivative costs at most a factor `D`. The spin is controlled
only if the angle at the base point is at most `√2 R t`. -/
def EnvoCurve (v : Fin r → TorusSite m → Fin M.dim → ℝ) (z : Fin r → Field M m 𝒟.L)
    (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (Z : Field M m 𝒟.L) (x : TorusSite (m * 𝒟.L)) (D : ℝ) :
    Prop :=
  ContDiffAt ℝ 8 (fun θ => 𝒟.envoAng m v z V u Z θ x) 0 ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ 8 →
    ‖iteratedFDeriv ℝ j (fun θ => 𝒟.envoAng m v z V u Z θ x) 0‖ ≤ D ^ j * (𝒟.R * 𝒟.t)) ∧
  (∑ a, 𝒟.envoAng m v z V u Z 0 x a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2 →
    ∃ y : (Fin r → ℝ) → EuclideanSpace ℝ (Fin M.dim), EnvoY y 0 D 𝒟.t ∧
      ∀ᶠ θ in 𝓝 0, 𝒟.envoSpin m v z V u Z θ x = expG M 𝒟.T (y θ) * 𝒟.envoSpin m v z V u Z 0 x)

variable {𝒟 m}

lemma envo_hole_empty : 𝒟.hole m ∅ = ∅ := by
  unfold hole near; simp

lemma envo_zero_arg (z : Fin r → Field M m 𝒟.L) (Z : Field M m 𝒟.L) :
    Z + ∑ k, (0 : Fin r → ℝ) k • z k = Z := by simp

lemma envoAng_zero {v : Fin r → TorusSite m → Fin M.dim → ℝ} {z : Fin r → Field M m 𝒟.L}
    {V : TorusConfig M m} {u : TorusConfig M (m * 𝒟.L)} {Z : Field M m 𝒟.L} :
    𝒟.envoAng m v z V u Z 0 = 𝒟.ang m ∅ V u Z := by
  unfold envoAng
  rw [moveCfg_zero, envo_zero_arg]

lemma envoSpin_zero {v : Fin r → TorusSite m → Fin M.dim → ℝ} {z : Fin r → Field M m 𝒟.L}
    {V : TorusConfig M m} {u : TorusConfig M (m * 𝒟.L)} {Z : Field M m 𝒟.L} :
    𝒟.envoSpin m v z V u Z 0 = 𝒟.spins m ∅ V u Z := by
  unfold envoSpin
  rw [moveCfg_zero, envo_zero_arg]

/-- The angle is the prediction plus a linear function of the parameters. -/
lemma envoAng_eq (v : Fin r → TorusSite m → Fin M.dim → ℝ) (z : Fin r → Field M m 𝒟.L)
    (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (Z : Field M m 𝒟.L) (x : TorusSite (m * 𝒟.L)) :
    (fun θ => 𝒟.envoAng m v z V u Z θ x) = fun θ => 𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x +
      (envoDir (fun k a => Real.sqrt 𝒟.b⁻¹ * z k (x, a)) θ + fun a => Real.sqrt 𝒟.b⁻¹ * Z (x, a)) := by
  funext θ a
  unfold envoAng ang
  rw [envo_hole_empty, ite_eq_right (Finset.notMem_empty x)]
  simp only [Pi.add_apply, envoDir_apply]
  have h1 : (Z + ∑ k, θ k • z k) (x, a) = Z (x, a) + ∑ k, θ k * z k (x, a) := by
    simp [WithLp.ofLp_sum, Finset.sum_apply]
  rw [h1, mul_add, Finset.mul_sum, add_comm (Real.sqrt 𝒟.b⁻¹ * Z (x, a))]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by ring

lemma EnvoCurve.mono {v : Fin r → TorusSite m → Fin M.dim → ℝ} {z : Fin r → Field M m 𝒟.L}
    {V : TorusConfig M m} {u : TorusConfig M (m * 𝒟.L)} {Z : Field M m 𝒟.L} {x : TorusSite (m * 𝒟.L)} {D D' : ℝ}
    (h : 𝒟.EnvoCurve m v z V u Z x D) (hD : 0 ≤ D) (hDD : D ≤ D') (ht : 0 ≤ 𝒟.t) :
    𝒟.EnvoCurve m v z V u Z x D' := by
  have hp : ∀ j : ℕ, D ^ j ≤ D' ^ j := fun j => pow_le_pow_left₀ hD hDD j
  refine ⟨h.1, fun j hj1 hj => (h.2.1 j hj1 hj).trans
    (mul_le_mul_of_nonneg_right (hp j) (mul_nonneg (Nat.cast_nonneg _) ht)), fun h0 => ?_⟩
  obtain ⟨y, hy, he⟩ := h.2.2 h0
  exact ⟨y, ⟨hy.1, hy.2.1, fun j hj1 hj => (hy.2.2 j hj1 hj).trans (mul_le_mul_of_nonneg_right (hp j) ht)⟩, he⟩

end GasData

/-- A smooth function has derivatives at most `D ^ j * τ` for some `D`. -/
lemma envo_exists_cost {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x₀ : E) {τ : ℝ} (hτ : 0 < τ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j f x₀‖ ≤ D ^ j * τ := by
  have h0 : ∀ j ∈ Finset.range 9, 0 ≤ ‖iteratedFDeriv ℝ j f x₀‖ / τ := fun j _ => by positivity
  refine ⟨1 + ∑ j ∈ Finset.range 9, ‖iteratedFDeriv ℝ j f x₀‖ / τ, le_add_of_nonneg_right (Finset.sum_nonneg h0),
    fun j hj1 hj => ?_⟩
  have h1 := Finset.single_le_sum h0 (Finset.mem_range.mpr (by omega : j < 9))
  have h2 : (1 : ℝ) ≤ 1 + ∑ j ∈ Finset.range 9, ‖iteratedFDeriv ℝ j f x₀‖ / τ :=
    le_add_of_nonneg_right (Finset.sum_nonneg h0)
  rw [← div_le_iff₀ hτ]
  exact (h1.trans (by linarith)).trans (le_self_pow₀ h2 (by omega))

/-- **Angles and spins along the family**, from `mean_along` and `spins_along`. For at most eight directions a
derivative costs a power of `R`. For more directions there is some bound. -/
theorem envo_curve (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (s : Finset (TorusSite (m * 𝒟.L))) (X : Finset (TorusSite m)),
      (∀ x ∈ s, ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 4 → Y ∈ X) →
      ∀ B : ℝ, 1 ≤ B → ∀ (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ)
        (z : Fin r → GasData.Field M m 𝒟.L),
        (∀ k, ∀ Y ∈ X, ∑ a, v k Y a ^ 2 ≤ (𝒟.t' * B) ^ 2) →
        (∀ k x, blockOfFine m 𝒟.L x ∈ X → ∑ a, z k (x, a) ^ 2 ≤ (𝒟.p * B) ^ 2) →
        ∀ V : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.t') X V → ∀ u (Z : GasData.Field M m 𝒟.L),
          (∃ D, 1 ≤ D ∧ ∀ x ∈ s, 𝒟.EnvoCurve m v z V u Z x D) ∧
          (r ≤ 8 → ∀ x ∈ s, 𝒟.EnvoCurve m v z V u Z x (𝒟.R ^ 13 * B)) := by
  refine (((mean_along M hM T hT ch K hd0 hd0_lt hσ).and (spins_along M hM T hT ch K hd0 hd0_lt hσ)).and
    (gas_nums M hM T ch K d0 σ 2 (fun _ _ => 17))).mono fun 𝒟 h m _ hm s X hsX B hB r v z hv hz V hV u Z => ?_
  obtain ⟨⟨hmean, hspin⟩, hN⟩ := h
  have hB0 : 0 < B := by linarith
  have ht := hN.t_pos
  have hR17 : (17 : ℝ) ≤ 𝒟.R := (le_max_right _ _).trans hN.A_le_R
  have hR1 : (1 : ℝ) ≤ 𝒟.R := by linarith
  have hR0 : (0 : ℝ) < 𝒟.R := by linarith
  have hRt : 0 < (𝒟.R : ℝ) * 𝒟.t := by positivity
  have hsmall : 17 * ((𝒟.R : ℝ) ^ 2 * 𝒟.t) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hN.small
  have hxX : ∀ x ∈ s, blockOfFine m 𝒟.L x ∈ X := fun x hx =>
    hsX x hx _ (by rw [torusSiteDist_self]; exact Nat.zero_le _)
  -- the field part of the angle
  have hfield : ∀ x ∈ s, ‖envoDir (fun k a => Real.sqrt 𝒟.b⁻¹ * z k (x, a))‖ ≤ r * (2 * 𝒟.t * B) := fun x hx => by
    refine envoDir_norm (by positivity) fun k => ?_
    have h1 : ∑ a, (Real.sqrt 𝒟.b⁻¹ * z k (x, a)) ^ 2 = Real.sqrt 𝒟.b⁻¹ ^ 2 * ∑ a, z k (x, a) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [h1]
    calc Real.sqrt 𝒟.b⁻¹ ^ 2 * ∑ a, z k (x, a) ^ 2 ≤ Real.sqrt 𝒟.b⁻¹ ^ 2 * (𝒟.p * B) ^ 2 :=
          mul_le_mul_of_nonneg_left (hz k x (hxX x hx)) (sq_nonneg _)
      _ = (Real.sqrt 𝒟.b⁻¹ * 𝒟.p * B) ^ 2 := by ring
      _ ≤ (2 * 𝒟.t * B) ^ 2 := by
          have := hN.p_pos
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hN.noise hB0.le) 2
  have hdir : ∀ x, ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => envoDir (fun k a => Real.sqrt 𝒟.b⁻¹ * z k (x, a)) θ +
      fun a => Real.sqrt 𝒟.b⁻¹ * Z (x, a)) 0 := fun x =>
    (envoDir fun k a => Real.sqrt 𝒟.b⁻¹ * z k (x, a)).contDiff.contDiffAt.add contDiffAt_const
  have hang : ∀ x ∈ s, ContDiffAt ℝ 8 (fun θ => 𝒟.envoAng m v z V u Z θ x) 0 := fun x hx => by
    rw [GasData.envoAng_eq]
    exact (hmean m hm x X (hsX x hx) B hB r v hv V hV u).1.add (hdir x)
  constructor
  · -- some bound for every number of directions
    have hone : ∀ x ∈ s, ∃ D, 1 ≤ D ∧ 𝒟.EnvoCurve m v z V u Z x D := by
      intro x hx
      obtain ⟨D₁, hD₁, h1⟩ := envo_exists_cost (fun θ => 𝒟.envoAng m v z V u Z θ x) 0 hRt
      obtain ⟨y, hy1, hy2, hy3, -⟩ := hspin m hm x X (hsX x hx) B hB r v z hv (fun k => hz k x (hxX x hx)) V hV u Z
      obtain ⟨D₂, hD₂, h2⟩ := envo_exists_cost y 0 ht
      refine ⟨max D₁ D₂, hD₁.trans (le_max_left _ _), hang x hx, fun j hj1 hj => (h1 j hj1 hj).trans ?_, fun _ =>
        ⟨y, ⟨hy1, hy2, fun j hj1 hj => (h2 j hj1 hj).trans ?_⟩, ?_⟩⟩
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (le_max_left _ _) j) hRt.le
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (le_max_right _ _) j) ht.le
      · rw [GasData.envoSpin_zero]; exact hy3
    choose! D hD1 hD using hone
    have h0 : ∀ x ∈ s, 0 ≤ D x := fun x hx => by linarith [hD1 x hx]
    refine ⟨1 + ∑ x ∈ s, D x, le_add_of_nonneg_right (Finset.sum_nonneg h0), fun x hx => ?_⟩
    refine (hD x hx).mono (h0 x hx) ?_ ht.le
    have := Finset.single_le_sum h0 hx
    linarith
  · intro hr x hx
    have hr' : (r : ℝ) ≤ 8 := by exact_mod_cast hr
    refine ⟨hang x hx, fun j hj1 hj => ?_, fun h0 => ?_⟩
    · have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj
      obtain ⟨c1, h1⟩ := hmean m hm x X (hsX x hx) B hB r v hv V hV u
      have h2 := h1 hr j hj
      rw [GasData.envoAng_eq]
      have h3 := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := j) (x := (0 : Fin r → ℝ)) (c1.of_le hj') ((hdir x).of_le hj')
      change ‖iteratedFDeriv ℝ j ((fun θ : Fin r → ℝ => 𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x) +
        fun θ => envoDir (fun k a => Real.sqrt 𝒟.b⁻¹ * z k (x, a)) θ + fun a => Real.sqrt 𝒟.b⁻¹ * Z (x, a)) 0‖ ≤ _
      rw [h3]
      have h4 : ‖iteratedFDeriv ℝ j (fun θ : Fin r → ℝ => envoDir (fun k a => Real.sqrt 𝒟.b⁻¹ * z k (x, a)) θ +
          fun a => Real.sqrt 𝒟.b⁻¹ * Z (x, a)) 0‖ ≤ 8 * (2 * 𝒟.t * B) := by
        have h5 := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := j) (x := (0 : Fin r → ℝ))
          (f := fun θ => envoDir (fun k a => Real.sqrt 𝒟.b⁻¹ * z k (x, a)) θ)
          (g := fun _ => fun a => Real.sqrt 𝒟.b⁻¹ * Z (x, a))
          (envoDir fun k a => Real.sqrt 𝒟.b⁻¹ * z k (x, a)).contDiff.contDiffAt contDiffAt_const
        rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero] at h5
        change ‖iteratedFDeriv ℝ j ((fun θ => envoDir (fun k a => Real.sqrt 𝒟.b⁻¹ * z k (x, a)) θ) +
          fun _ => fun a => Real.sqrt 𝒟.b⁻¹ * Z (x, a)) 0‖ ≤ _
        rw [h5]
        refine (envo_linear_deriv _ 0 hj1).trans ((hfield x hx).trans ?_)
        exact mul_le_mul_of_nonneg_right hr' (by positivity)
      have h5 : B ≤ B ^ j := le_self_pow₀ hB (by omega)
      have h6 : (𝒟.R : ℝ) ^ 9 ≤ (𝒟.R ^ 9) ^ j := le_self_pow₀ (one_le_pow₀ hR1) (by omega)
      have h7 : (1 : ℝ) ≤ (𝒟.R ^ 10) ^ j := one_le_pow₀ (one_le_pow₀ hR1)
      have h8 : (𝒟.R : ℝ) ^ 10 ≤ 𝒟.R ^ 13 := pow_le_pow_right₀ hR1 (by norm_num)
      calc _ ≤ (𝒟.R * B) ^ j * (𝒟.R ^ 9 * 𝒟.t) + 8 * (2 * 𝒟.t * B) := (norm_add_le _ _).trans (add_le_add h2 h4)
        _ ≤ (𝒟.R * B) ^ j * ((𝒟.R ^ 9) ^ j * 𝒟.t) + 16 * ((𝒟.R ^ 10) ^ j * B ^ j * 𝒟.t) := by
            refine add_le_add (by gcongr) ?_
            have : B ≤ (𝒟.R ^ 10) ^ j * B ^ j := h5.trans (le_mul_of_one_le_left (by positivity) h7)
            nlinarith
        _ = 17 * ((𝒟.R ^ 10 * B) ^ j * 𝒟.t) := by
            have : (𝒟.R : ℝ) ^ 10 = 𝒟.R ^ 9 * 𝒟.R := by ring
            rw [mul_pow, mul_pow, this, mul_pow]; ring
        _ ≤ 𝒟.R * ((𝒟.R ^ 13 * B) ^ j * 𝒟.t) := by gcongr
        _ = (𝒟.R ^ 13 * B) ^ j * (𝒟.R * 𝒟.t) := by ring
    · obtain ⟨y, hy1, hy2, hy3, hy4⟩ := hspin m hm x X (hsX x hx) B hB r v z hv (fun k => hz k x (hxX x hx)) V hV u Z
      rw [GasData.envoAng_zero] at h0
      have h1 : ‖𝒟.ang m ∅ V u Z x‖ ≤ 2 * (𝒟.R * 𝒟.t) := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
        rw [Real.norm_eq_abs]
        refine abs_le_of_sq_le_sq ?_ (by positivity)
        have h2 := Finset.single_le_sum (f := fun a => 𝒟.ang m ∅ V u Z x a ^ 2) (fun a _ => sq_nonneg _)
          (Finset.mem_univ a)
        nlinarith [sq_nonneg (𝒟.R * 𝒟.t : ℝ)]
      have h2 : Real.exp (𝒟.R * ‖𝒟.ang m ∅ V u Z x‖) ≤ 2 := by
        have h3 : 𝒟.R * ‖𝒟.ang m ∅ V u Z x‖ ≤ 1 / 2 := by
          calc _ ≤ 𝒟.R * (2 * (𝒟.R * 𝒟.t)) := mul_le_mul_of_nonneg_left h1 hR0.le
            _ = 2 * (𝒟.R ^ 2 * 𝒟.t) := by ring
            _ ≤ 1 / 2 := by linarith
        refine (Real.exp_le_exp.mpr h3).trans ?_
        have h4 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
        norm_num at h4 ⊢
        exact h4
      refine ⟨y, ⟨hy1, hy2, fun j hj1 hj => (hy4 hr j hj1 hj).trans ?_⟩, ?_⟩
      · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ j) ht.le
        calc 𝒟.R ^ 12 * B * Real.exp (𝒟.R * ‖𝒟.ang m ∅ V u Z x‖) ≤ 𝒟.R ^ 12 * B * 𝒟.R := by
              gcongr
              linarith
          _ = 𝒟.R ^ 13 * B := by ring
      · rw [GasData.envoSpin_zero]; exact hy3

/-- **The attached profile along the family.** Either it vanishes near the base point, or all angles are small and the
profile has eight derivatives. -/
lemma envo_att (M : PCMGroupRep) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {σ : ℝ} (𝒟 : GasData M σ)
    (m : ℕ) [NeZero m] {r : ℕ} (v : Fin r → TorusSite m → Fin M.dim → ℝ) (z : Fin r → GasData.Field M m 𝒟.L)
    (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (Z : GasData.Field M m 𝒟.L)
    (s : Finset (TorusSite (m * 𝒟.L))) (D : ℝ), 0 ≤ D → 0 < 𝒟.R * 𝒟.t →
    (∀ x ∈ s, 𝒟.EnvoCurve m v z V u Z x D) →
    ((fun θ => 𝒟.attach m ∅ (𝒟.envoAng m v z V u Z θ) s) =ᶠ[𝓝 0] fun _ => 0) ∨
      ((∀ x ∈ s, ∑ a, 𝒟.envoAng m v z V u Z 0 x a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2) ∧
        EnvoD (fun θ => 𝒟.attach m ∅ (𝒟.envoAng m v z V u Z θ) s) 0 1 (s.card * (C * D))) := by
  obtain ⟨C, hC1, hC⟩ := envo_angle M.dim
  refine ⟨C, hC1, fun {σ} 𝒟 m _ {r} v z V u Z s D hD hRt h => ?_⟩
  have hform : (fun θ => 𝒟.attach m ∅ (𝒟.envoAng m v z V u Z θ) s) =
      fun θ => ∏ x ∈ s, StepModel.angleCut (𝒟.R * 𝒟.t) (𝒟.envoAng m v z V u Z θ x) := by
    funext θ
    unfold GasData.attach GasData.cutOn
    rw [GasData.envo_hole_empty, Finset.sdiff_empty]
  rw [hform]
  by_cases hs : ∀ x ∈ s, ∑ a, 𝒟.envoAng m v z V u Z 0 x a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2
  · exact Or.inr ⟨hs, envo_D_prod s (by positivity) fun x hx =>
      hC 0 (fun θ => 𝒟.envoAng m v z V u Z θ x) D _ hD hRt (h x hx).1 (h x hx).2.1 (hs x hx)⟩
  · left
    push Not at hs
    obtain ⟨x, hx, hlong⟩ := hs
    filter_upwards [envo_angle_zero (ξ := fun θ => 𝒟.envoAng m v z V u Z θ x) hRt (h x hx).1.continuousAt hlong]
      with θ hθ
    exact Finset.prod_eq_zero hx hθ

end PCMMassGap
