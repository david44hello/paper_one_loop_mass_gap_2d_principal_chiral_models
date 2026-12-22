-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaDefs30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, the lists through order two

A relative coordinate is the difference of the fields up to the second order. So the lists `P₄` and `I₂` give their
leading values at the order `g²`, and the other five lists start at the order `g³`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Relative coordinates -/

section Norm

open scoped Matrix.Norms.Operator

/-- The exponential through order one. -/
lemma alc_exp_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {X : A} (hX : ‖X‖ ≤ 1) :
    ‖NormedSpace.exp X - 1 - X‖ ≤ ‖X‖ ^ 2 := by
  have h1 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • X ^ k) (NormedSpace.exp X) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  have h3 := (hasSum_nat_add_iff' 2).mpr h1
  have h4 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * ‖X‖ ^ k) (Real.exp ‖X‖) := by
    have h5 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖
    rw [← Real.exp_eq_exp_ℝ] at h5
    exact h5
  have h6 := (hasSum_nat_add_iff' 2).mpr h4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
    inv_one, pow_zero, pow_one, one_smul, one_mul, zero_add] at h3 h6
  have h7 : ‖NormedSpace.exp X - (1 + X)‖ ≤ Real.exp ‖X‖ - (1 + ‖X‖) := by
    rw [← h3.tsum_eq, ← h6.tsum_eq]
    refine tsum_of_norm_bounded h6.summable.hasSum fun k => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' _ (by omega)) (by positivity)
  have h8 := Real.abs_exp_sub_one_sub_id_le (x := ‖X‖) (by rwa [abs_of_nonneg (norm_nonneg _)])
  rw [sub_sub]
  refine h7.trans ?_
  have := (abs_le.mp h8).2
  linarith

/-- A linear functional on a space of finite dimension is bounded. -/
lemma alc_lin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, |f x| ≤ c * ‖x‖ :=
  ⟨‖LinearMap.toContinuousLinearMap f‖, norm_nonneg _, fun x => (LinearMap.toContinuousLinearMap f).le_opNorm x⟩

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- **Relative coordinates through order one.** -/
lemma alc_rel (hT : IsLieFrame M T) : ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ R : ℝ, 0 ≤ R → R ≤ r →
    ∀ v w : Fin M.dim → ℝ, ‖v‖ ≤ R → ‖w‖ ≤ R → ∀ a,
      |frobInner (T a) (M.ρ (expG M T v) * (M.ρ (expG M T w))ᴴ - 1) - (v a - w a)| ≤ C * R ^ 2 := by
  classical
  have : CompleteSpace (Matrix (Fin M.repDim) (Fin M.repDim) ℂ) := FiniteDimensional.complete ℝ _
  -- a coordinate is a bounded functional
  have hfun : ∀ a, ∃ c : ℝ, 0 ≤ c ∧ ∀ A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, |frobInner (T a) A| ≤ c * ‖A‖ := fun a => by
    let f : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun A => frobInner (T a) A
        map_add' := fun A B => frobInner_add_right_oc _ _ _
        map_smul' := fun c A => by
          have h1 : c • A = (c : ℂ) • A := by ext i j; simp
          rw [h1, frobInner_smul_right_oc]; rfl }
    exact alc_lin f
  choose c hc hcb using hfun
  set b : ℝ := ∑ a, ‖T a‖ + 1 with hb
  have hb1 : 0 < b := by positivity
  have hle : ∀ v : Fin M.dim → ℝ, ∀ R, ‖v‖ ≤ R → ‖lieElt T v‖ ≤ b * R := fun v R hv => by
    have hR : 0 ≤ R := (norm_nonneg v).trans hv
    unfold lieElt
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a, ‖(v a : ℂ) • T a‖ ≤ ∑ a, ‖T a‖ * R := Finset.sum_le_sum fun a _ => by
          rw [norm_smul, Complex.norm_real, mul_comm]
          exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm v a).trans hv) (norm_nonneg _)
      _ = (∑ a, ‖T a‖) * R := (Finset.sum_mul _ _ _).symm
      _ ≤ b * R := mul_le_mul_of_nonneg_right (by rw [hb]; linarith) hR
  refine ⟨(∑ a, c a) * (6 * b ^ 2), 1 / b, mul_nonneg (Finset.sum_nonneg fun a _ => hc a) (by positivity),
    by positivity, fun R hR hRr v w hv hw a => ?_⟩
  have hbR : b * R ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hb1).mp hRr
  have hbR0 : 0 ≤ b * R := by positivity
  have hskew : (lieElt T w)ᴴ = -lieElt T w := by
    unfold lieElt
    rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hT.skew d, smul_neg]
  have e1 : M.ρ (expG M T v) = NormedSpace.exp (lieElt T v) := hT.rho_expG v
  have e2 : (M.ρ (expG M T w))ᴴ = NormedSpace.exp (-lieElt T w) := by
    rw [show M.ρ (expG M T w) = NormedSpace.exp (lieElt T w) from hT.rho_expG w, ← Matrix.exp_conjTranspose, hskew]
  set V := lieElt T v
  set W := -lieElt T w
  have nV : ‖V‖ ≤ b * R := hle v R hv
  have nW : ‖W‖ ≤ b * R := by rw [norm_neg]; exact hle w R hw
  have hsq : ∀ {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}, ‖A‖ ≤ b * R →
      ‖NormedSpace.exp A - 1 - A‖ ≤ (b * R) ^ 2 ∧ ‖NormedSpace.exp A - 1‖ ≤ 2 * (b * R) := fun {A} hA => by
    have h1 := (alc_exp_le (hA.trans hbR)).trans (pow_le_pow_left₀ (norm_nonneg _) hA 2)
    refine ⟨h1, ?_⟩
    have h2 : NormedSpace.exp A - 1 = (NormedSpace.exp A - 1 - A) + A := by abel
    rw [h2]
    have h3 : (b * R) ^ 2 ≤ b * R := by rw [sq]; exact mul_le_of_le_one_left hbR0 hbR
    exact (norm_add_le _ _).trans ((add_le_add (h1.trans h3) hA).trans (le_of_eq (by ring)))
  have e3 : frobInner (T a) (V + W) = v a - w a := by
    rw [frobInner_add_right_oc]
    have h1 : W = ((-1 : ℝ) : ℂ) • lieElt T w := by simp [W]
    rw [h1, frobInner_smul_right_oc, frobInner_lieElt hT.orth, frobInner_lieElt hT.orth]; ring
  have e4 : NormedSpace.exp V * NormedSpace.exp W - 1 - (V + W) = (NormedSpace.exp V - 1 - V) +
      (NormedSpace.exp W - 1 - W) + (NormedSpace.exp V - 1) * (NormedSpace.exp W - 1) := by noncomm_ring
  rw [e1, e2, ← e3, ← frobInner_sub_right_oc, e4]
  refine (hcb a _).trans ?_
  have h5 : ‖(NormedSpace.exp V - 1 - V) + (NormedSpace.exp W - 1 - W) +
      (NormedSpace.exp V - 1) * (NormedSpace.exp W - 1)‖ ≤ 6 * b ^ 2 * R ^ 2 := by
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_mul_le _ _)).trans ?_)
    have h6 := mul_le_mul (hsq nV).2 (hsq nW).2 (norm_nonneg _) (by positivity)
    exact (add_le_add (add_le_add (hsq nV).1 (hsq nW).1) h6).trans (le_of_eq (by ring))
  calc c a * _ ≤ c a * (6 * b ^ 2 * R ^ 2) := mul_le_mul_of_nonneg_left h5 (hc a)
    _ ≤ (∑ a, c a) * (6 * b ^ 2 * R ^ 2) := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun d _ => hc d) (Finset.mem_univ a)) (by positivity)
    _ = (∑ a, c a) * (6 * b ^ 2) * R ^ 2 := by ring

end Norm

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- The difference of a field on a torus, seen from `O`. -/
def alcDel {d m : ℕ} (X : TorusSite m → Fin d → ℝ) (O : TorusSite m) (z : LatticeSite) (a : Fin d) : ℝ :=
  X (O + projTorus m z) a - X O a

lemma alc_proj_zero (m : ℕ) : projTorus m ((0, 0) : LatticeSite) = 0 := by unfold projTorus; ext <;> simp

/-- Relative coordinates of a small configuration. -/
lemma alc_rc (hT : IsLieFrame M T) (m : ℕ) [NeZero m] : ∃ C r : ℝ, 1 ≤ C ∧ 0 < r ∧ r ≤ 1 ∧
    ∀ ξ : TorusSite m → Fin M.dim → ℝ, ‖ξ‖ ≤ r → ∀ O z a,
      |relCoord M T (anchoredCfg (cfgOf T ξ) O) z a - alcDel ξ O z a| ≤ C * ‖ξ‖ * ‖ξ‖ ∧
        |relCoord M T (anchoredCfg (cfgOf T ξ) O) z a| ≤ C * ‖ξ‖ ∧ |alcDel ξ O z a| ≤ C * ‖ξ‖ := by
  obtain ⟨C, r, hC, hr, h⟩ := alc_rel hT
  refine ⟨C + 2, min r 1, by linarith, lt_min hr one_pos, min_le_right _ _, fun ξ hξ O z a => ?_⟩
  have h0 := norm_nonneg ξ
  have h1 := h ‖ξ‖ h0 (hξ.trans (min_le_left _ _)) (ξ (O + projTorus m z)) (ξ O) (norm_le_pi_norm ξ _)
    (norm_le_pi_norm ξ _) a
  have h2 : relCoord M T (anchoredCfg (cfgOf T ξ) O) z a =
      frobInner (T a) (M.ρ (expG M T (ξ (O + projTorus m z))) * (M.ρ (expG M T (ξ O)))ᴴ - 1) := by
    unfold relCoord anchoredCfg cfgOf
    rw [alc_proj_zero, add_zero]
  have h3 : ∀ x, |ξ x a| ≤ ‖ξ‖ := fun x => (norm_le_pi_norm (ξ x) a).trans (norm_le_pi_norm ξ x)
  have h4 : |alcDel ξ O z a| ≤ 2 * ‖ξ‖ := by
    unfold alcDel
    refine (abs_sub _ _).trans ?_
    linarith [h3 (O + projTorus m z), h3 O]
  have h5 : ‖ξ‖ * ‖ξ‖ ≤ ‖ξ‖ := mul_le_of_le_one_right h0 (hξ.trans (min_le_right _ _))
  have h6 : |relCoord M T (anchoredCfg (cfgOf T ξ) O) z a - alcDel ξ O z a| ≤ C * (‖ξ‖ * ‖ξ‖) := by
    rw [h2]; unfold alcDel; rw [← sq]; exact h1
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg h0 h0]
  · have h7 : relCoord M T (anchoredCfg (cfgOf T ξ) O) z a =
      (relCoord M T (anchoredCfg (cfgOf T ξ) O) z a - alcDel ξ O z a) + alcDel ξ O z a := by ring
    rw [h7]
    refine (abs_add_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h5 hC]
  · nlinarith

/-! ### 2. Products and sums -/

lemma alc_prod_le {k : ℕ} {f : Fin k → ℝ} {A : ℝ} (hf : ∀ i, |f i| ≤ A) : |∏ i, f i| ≤ A ^ k := by
  rw [Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hf i).trans (le_of_eq ?_)
  simp

lemma alc_prod_sub {A ε : ℝ} (hA : 0 ≤ A) : ∀ {k : ℕ} {f g : Fin k → ℝ}, (∀ i, |f i| ≤ A) →
    (∀ i, |g i| ≤ A) → (∀ i, |f i - g i| ≤ A * ε) → |∏ i, f i - ∏ i, g i| ≤ k * A ^ k * ε
  | 0, f, g, _, _, _ => by simp
  | k + 1, f, g, hf, hg, hfg => by
    have ih := alc_prod_sub hA (fun i => hf (Fin.succ i)) (fun i => hg (Fin.succ i)) fun i => hfg (Fin.succ i)
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h1 : f 0 * ∏ i, f (Fin.succ i) - g 0 * ∏ i, g (Fin.succ i) =
        (f 0 - g 0) * ∏ i, f (Fin.succ i) + g 0 * (∏ i, f (Fin.succ i) - ∏ i, g (Fin.succ i)) := by ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h2 := mul_le_mul (hfg 0) (alc_prod_le fun i => hf (Fin.succ i)) (abs_nonneg _) ((abs_nonneg _).trans (hfg 0))
    have h3 := mul_le_mul (hg 0) ih (abs_nonneg _) hA
    refine (add_le_add h2 h3).trans (le_of_eq ?_)
    push_cast; ring

/-- Sums over a list with terms of a common size. -/
lemma alc_tsum {ι : Type*} {w : ι → ℝ} (c : WeightedL1 ι w) {f : ι → ℝ} {K : ℝ} (hf : ∀ p, |f p| ≤ K * w p) :
    Summable (fun p => c.coeff p * f p) ∧ |∑' p, c.coeff p * f p| ≤ K * weightedL1Norm c := by
  have h1 : ∀ p, |c.coeff p * f p| ≤ K * (|c.coeff p| * w p) := fun p => by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (hf p) (abs_nonneg _)).trans (le_of_eq (by ring))
  have h2 := c.summable.mul_left K
  have h3 : Summable (fun p => |c.coeff p * f p|) := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) h1 h2
  refine ⟨h3.of_abs, ?_⟩
  unfold weightedL1Norm
  rw [← tsum_mul_left]
  have h4 := norm_tsum_le_tsum_norm (f := fun p => c.coeff p * f p) h3
  exact h4.trans (h3.tsum_le_tsum h1 h2)

lemma alc_pathWeight {σ u : ℝ} (hσ : 0 ≤ σ) (hu : 0 ≤ u) : 1 ≤ pathWeight σ u := by
  unfold pathWeight
  have h1 : 1 ≤ Real.exp (σ * u) := Real.one_le_exp (mul_nonneg hσ hu)
  have h2 : 1 ≤ (1 + u) ^ 2 := by nlinarith
  nlinarith

lemma alc_pathParam {n : ℕ} (r : Fin n → LatticeSite) : 0 ≤ pathParam r := by
  unfold pathParam
  have : 0 ≤ ∑ i, ((|(r i).1| + |(r i).2| : ℤ) : ℝ) :=
    Finset.sum_nonneg fun i _ => by exact_mod_cast add_nonneg (abs_nonneg _) (abs_nonneg _)
  linarith

lemma alc_quadWeight {σ : ℝ} (hσ : 0 ≤ σ) (rs : LatticeSite × LatticeSite) :
    1 + |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)| ≤ quadPacketWeight σ rs := by
  unfold quadPacketWeight
  have h1 : (0 : ℝ) ≤ 1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) := by
    have : (0 : ℝ) ≤ ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) := by
      exact_mod_cast add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)
    linarith
  refine add_le_add (alc_pathWeight hσ h1) ?_
  exact le_mul_of_one_le_right (abs_nonneg _) (alc_pathWeight hσ (by norm_num))

/-! ### 3. The lists of tensors -/

variable {σ : ℝ}

/-- A list of degree `k` at small fields. -/
lemma alc_color (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (m : ℕ) [NeZero m] {k : ℕ} (c : ColorList M k σ) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r ≤ 1 ∧ ∀ ξ : TorusSite m → Fin M.dim → ℝ, ‖ξ‖ ≤ r → ∀ O,
      |evalColor T c (fun _ => True) (anchoredCfg (cfgOf T ξ) O)| ≤ C * ‖ξ‖ ^ k ∧
      |evalColor T c (fun _ => True) (anchoredCfg (cfgOf T ξ) O) -
        ∑' p, c.coeff p * ∏ i, alcDel ξ O (p.2 i) (p.1 i)| ≤ C * ‖ξ‖ ^ (k + 1) := by
  obtain ⟨C, r, hC, hr, hr1, h⟩ := alc_rc hT m
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hw : ∀ p : (Fin k → Fin M.dim) × (Fin k → LatticeSite), 1 ≤ pathWeight σ (pathParam p.2) := fun p =>
    alc_pathWeight hσ (alc_pathParam _)
  have hc := weightedL1Norm_nonneg (fun p => zero_le_one.trans (hw p)) c
  refine ⟨(k + 1) * C ^ k * weightedL1Norm c, r, by positivity, hr, hr1, fun ξ hξ O => ?_⟩
  have h0 := norm_nonneg ξ
  have hA : 0 ≤ C * ‖ξ‖ := by positivity
  have h1 : evalColor T c (fun _ => True) (anchoredCfg (cfgOf T ξ) O) =
      ∑' p, c.coeff p * ∏ i, relCoord M T (anchoredCfg (cfgOf T ξ) O) (p.2 i) (p.1 i) := by
    unfold evalColor
    simp only [ite_true]
  have h2 := alc_tsum c (f := fun p => ∏ i, relCoord M T (anchoredCfg (cfgOf T ξ) O) (p.2 i) (p.1 i))
    (K := (C * ‖ξ‖) ^ k) fun p => (alc_prod_le fun i => (h ξ hξ O _ _).2.1).trans
      (le_mul_of_one_le_right (by positivity) (hw p))
  have h3 := alc_tsum c (f := fun p => ∏ i, alcDel ξ O (p.2 i) (p.1 i))
    (K := (C * ‖ξ‖) ^ k) fun p => (alc_prod_le fun i => (h ξ hξ O _ _).2.2).trans
      (le_mul_of_one_le_right (by positivity) (hw p))
  have h4 := alc_tsum c (f := fun p => ∏ i, relCoord M T (anchoredCfg (cfgOf T ξ) O) (p.2 i) (p.1 i) -
      ∏ i, alcDel ξ O (p.2 i) (p.1 i)) (K := k * (C * ‖ξ‖) ^ k * ‖ξ‖) fun p =>
    (alc_prod_sub hA (fun i => (h ξ hξ O _ _).2.1) (fun i => (h ξ hξ O _ _).2.2) fun i => (h ξ hξ O _ _).1).trans
      (le_mul_of_one_le_right (by positivity) (hw p))
  constructor
  · rw [h1]
    refine h2.2.trans ?_
    have h5 : (C * ‖ξ‖) ^ k * weightedL1Norm c = 1 * (C ^ k * weightedL1Norm c * ‖ξ‖ ^ k) := by rw [mul_pow]; ring
    have h6 : (k + 1) * C ^ k * weightedL1Norm c * ‖ξ‖ ^ k = (k + 1) * (C ^ k * weightedL1Norm c * ‖ξ‖ ^ k) := by ring
    rw [h5, h6]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  · rw [h1, ← h2.1.tsum_sub h3.1]
    simp only [← mul_sub]
    refine h4.2.trans ?_
    have h5 : k * (C * ‖ξ‖) ^ k * ‖ξ‖ * weightedL1Norm c = k * (C ^ k * weightedL1Norm c * ‖ξ‖ ^ (k + 1)) := by
      rw [mul_pow, pow_succ]; ring
    have h6 : (k + 1) * C ^ k * weightedL1Norm c * ‖ξ‖ ^ (k + 1) =
      (k + 1) * (C ^ k * weightedL1Norm c * ‖ξ‖ ^ (k + 1)) := by ring
    rw [h5, h6]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma alc_quart_eq (c : ColorList M 4 σ) {m : ℕ} (X : TorusSite m → Fin M.dim → ℝ) (O : TorusSite m) :
    alpQuart c (alpSee X O) = ∑' p, c.coeff p * ∏ i, alcDel X O (p.2 i) (p.1 i) := by
  unfold alpQuart
  refine tsum_congr fun p => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold alpSee alcDel
  have h1 : O + projTorus m (0 : LatticeSite) = O := by
    rw [show (0 : LatticeSite) = (0, 0) from rfl, alc_proj_zero, add_zero]
  rw [h1]

/-! ### 4. The lists of packets -/

/-- A packet as a function of the differences. -/
noncomputable def alcPk {d : ℕ} (F : LatticeSite → Fin d → ℝ) (rs : LatticeSite × LatticeSite) : ℝ :=
  (1 / 8 : ℝ) * ∑ g : Fin 8, ∑ a, F (squareSym g rs.1) a * F (squareSym g rs.2) a -
    ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) * ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, ∑ a, F e a ^ 2)

/-- Difference of two packets. With `G = 0` this is a bound of one packet. -/
lemma alc_pk_sub {d : ℕ} {F G : LatticeSite → Fin d → ℝ} {B : ℝ}
    (h : ∀ z z' a, |F z a * F z' a - G z a * G z' a| ≤ B) (rs : LatticeSite × LatticeSite) :
    |alcPk F rs - alcPk G rs| ≤ d * B * (1 + |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)|) := by
  have hcard : unitSteps2D.card = 4 := by decide
  have h1 : alcPk F rs - alcPk G rs =
      (1 / 8 : ℝ) * ∑ g : Fin 8, ∑ a, (F (squareSym g rs.1) a * F (squareSym g rs.2) a -
          G (squareSym g rs.1) a * G (squareSym g rs.2) a) -
        ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
          ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, ∑ a, (F e a * F e a - G e a * G e a)) := by
    unfold alcPk
    simp only [Finset.sum_sub_distrib, sq]
    ring
  have h2 : |∑ g : Fin 8, ∑ a, (F (squareSym g rs.1) a * F (squareSym g rs.2) a -
      G (squareSym g rs.1) a * G (squareSym g rs.2) a)| ≤ 8 * (d * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun g _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => h _ _ a)).trans (le_of_eq ?_))
    simp
  have h3 : |∑ e ∈ unitSteps2D, ∑ a, (F e a * F e a - G e a * G e a)| ≤ 4 * (d * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => h _ _ a)).trans (le_of_eq ?_))
    simp [hcard]
  rw [h1]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, show |(1 / 8 : ℝ)| = 1 / 8 by norm_num, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
  set q := |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)|
  have hq : 0 ≤ q := abs_nonneg _
  have h4 := mul_le_mul_of_nonneg_left h3 hq
  nlinarith

lemma alc_pk_zero {d : ℕ} (rs : LatticeSite × LatticeSite) : alcPk (fun _ (_ : Fin d) => (0 : ℝ)) rs = 0 := by
  unfold alcPk; simp

lemma alc_evalQuad (c : FullQuadCoeffSpace σ) (q : LatticeSite → M.G) :
    evalQuad T c (fun _ => True) q = ∑' rs, c.coeff rs * alcPk (relCoord M T q) rs := by
  unfold evalQuad
  simp only [ite_true]
  rfl

/-- The field value of the packets, one color after the other or all colors at once. -/
lemma alc_quadComp (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) {m : ℕ} [NeZero m] {d : ℕ} (X : TorusSite m → Fin d → ℝ) :
    ∑ a, evalTorusQuadComp m c (fun x => X x a) = ∑ O, ∑' rs, c.coeff rs * alcPk (alcDel X O) rs := by
  unfold evalTorusQuadComp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun O _ => ?_
  -- one color is a packet of a field with one color
  have h1 : ∀ a rs, torusSquareAvgQuadPacket m (fun x => X x a) O rs.1 rs.2 =
      alcPk (fun z (_ : Fin 1) => alcDel X O z a) rs := fun a rs => by
    unfold torusSquareAvgQuadPacket alcPk alcDel
    simp
  have h2 : ∀ a, Summable fun rs => c.coeff rs * torusSquareAvgQuadPacket m (fun x => X x a) O rs.1 rs.2 := fun a => by
    simp only [h1]
    have hb : ∀ z z' (e : Fin 1), |alcDel X O z a * alcDel X O z' a - 0 * 0| ≤ (2 * ‖X‖) * (2 * ‖X‖) := fun z z' _ => by
      have h3 : ∀ z, |alcDel X O z a| ≤ 2 * ‖X‖ := fun z => by
        unfold alcDel
        refine (abs_sub _ _).trans ?_
        have h4 : ∀ x, |X x a| ≤ ‖X‖ := fun x => (norm_le_pi_norm (X x) a).trans (norm_le_pi_norm X x)
        linarith [h4 (O + projTorus m z), h4 O]
      rw [mul_zero, sub_zero, abs_mul]
      exact mul_le_mul (h3 z) (h3 z') (abs_nonneg _) (by positivity)
    refine (alc_tsum c (K := (1 : ℕ) * ((2 * ‖X‖) * (2 * ‖X‖))) fun rs => ?_).1
    have h5 := alc_pk_sub (F := fun z (_ : Fin 1) => alcDel X O z a) (G := fun _ _ => 0) hb rs
    rw [alc_pk_zero, sub_zero] at h5
    exact h5.trans (mul_le_mul_of_nonneg_left (alc_quadWeight hσ rs) (by positivity))
  rw [← Summable.tsum_finsetSum fun a _ => h2 a]
  refine tsum_congr fun rs => ?_
  rw [← Finset.mul_sum]
  congr 1
  unfold torusSquareAvgQuadPacket alcPk alcDel
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_comm (s := Finset.univ) (t := unitSteps2D)]

/-- A list of packets at small fields. -/
lemma alc_quad (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (m : ℕ) [NeZero m] (c : FullQuadCoeffSpace σ) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r ≤ 1 ∧ ∀ ξ : TorusSite m → Fin M.dim → ℝ, ‖ξ‖ ≤ r → ∀ O,
      |evalQuad T c (fun _ => True) (anchoredCfg (cfgOf T ξ) O)| ≤ C * ‖ξ‖ ^ 2 ∧
      |evalQuad T c (fun _ => True) (anchoredCfg (cfgOf T ξ) O) - ∑' rs, c.coeff rs * alcPk (alcDel ξ O) rs| ≤
        C * ‖ξ‖ ^ 3 := by
  obtain ⟨C, r, hC, hr, hr1, h⟩ := alc_rc hT m
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hc := weightedL1Norm_nonneg (fun rs => (quadPacketWeight_pos σ rs).le) c
  refine ⟨2 * M.dim * C ^ 2 * weightedL1Norm c, r, by positivity, hr, hr1, fun ξ hξ O => ?_⟩
  have h0 := norm_nonneg ξ
  have hA : 0 ≤ C * ‖ξ‖ := by positivity
  have hone : ∀ {F : LatticeSite → Fin M.dim → ℝ}, (∀ z a, |F z a| ≤ C * ‖ξ‖) → ∀ rs,
      |alcPk F rs| ≤ M.dim * ((C * ‖ξ‖) * (C * ‖ξ‖)) * quadPacketWeight σ rs := fun {F} hF rs => by
    have h5 := alc_pk_sub (F := F) (G := fun _ _ => 0) (B := (C * ‖ξ‖) * (C * ‖ξ‖)) (fun z z' a => by
      rw [mul_zero, sub_zero, abs_mul]
      exact mul_le_mul (hF z a) (hF z' a) (abs_nonneg _) hA) rs
    rw [alc_pk_zero, sub_zero] at h5
    exact h5.trans (mul_le_mul_of_nonneg_left (alc_quadWeight hσ rs) (by positivity))
  have h2 := alc_tsum c (hone fun z a => (h ξ hξ O z a).2.1)
  have h3 := alc_tsum c (hone fun z a => (h ξ hξ O z a).2.2)
  have h4 := alc_tsum c (f := fun rs => alcPk (relCoord M T (anchoredCfg (cfgOf T ξ) O)) rs - alcPk (alcDel ξ O) rs)
    (K := M.dim * (2 * (C * ‖ξ‖) * (C * ‖ξ‖ * ‖ξ‖))) fun rs => by
      refine (alc_pk_sub (B := 2 * (C * ‖ξ‖) * (C * ‖ξ‖ * ‖ξ‖)) (fun z z' a => ?_) rs).trans
        (mul_le_mul_of_nonneg_left (alc_quadWeight hσ rs) (by positivity))
      obtain ⟨a1, a2, a3⟩ := h ξ hξ O z a
      obtain ⟨b1, b2, b3⟩ := h ξ hξ O z' a
      set f := relCoord M T (anchoredCfg (cfgOf T ξ) O) z a
      set f' := relCoord M T (anchoredCfg (cfgOf T ξ) O) z' a
      have e1 : f * f' - alcDel ξ O z a * alcDel ξ O z' a =
        (f - alcDel ξ O z a) * f' + alcDel ξ O z a * (f' - alcDel ξ O z' a) := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have e2 := mul_le_mul a1 b2 (abs_nonneg _) ((abs_nonneg _).trans a1)
      have e3 := mul_le_mul a3 b1 (abs_nonneg _) hA
      linarith
  rw [alc_evalQuad]
  constructor
  · refine h2.2.trans ?_
    have h5 : M.dim * ((C * ‖ξ‖) * (C * ‖ξ‖)) * weightedL1Norm c = 1 * (M.dim * C ^ 2 * weightedL1Norm c * ‖ξ‖ ^ 2) := by
      ring
    have h6 : 2 * M.dim * C ^ 2 * weightedL1Norm c * ‖ξ‖ ^ 2 = 2 * (M.dim * C ^ 2 * weightedL1Norm c * ‖ξ‖ ^ 2) := by
      ring
    rw [h5, h6]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · rw [← h2.1.tsum_sub h3.1]
    simp only [← mul_sub]
    refine h4.2.trans (le_of_eq (by ring))

/-! ### 5. All lists -/

/-- **The lists through order two.** -/
theorem alc_lists (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (l : CanonLists M σ) (m : ℕ) [NeZero m] :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r ≤ 1 ∧ ∀ b : ℝ, 0 < b → ∀ ξ : TorusSite m → Fin M.dim → ℝ, ‖ξ‖ ≤ r →
      |∑ x, listsAt T l b (fun _ => True) (anchoredCfg (cfgOf T ξ) x)| ≤ C * (b * ‖ξ‖ ^ 4 + 1 + b⁻¹) ∧
      |∑ x, listsAt T l b (fun _ => True) (anchoredCfg (cfgOf T ξ) x) -
        (b * ∑ x, alpQuart l.P4 (alpSee ξ x) + ∑ a, evalTorusQuadComp m l.I2 fun x => ξ x a)| ≤
          C * (b * ‖ξ‖ ^ 5 + ‖ξ‖ ^ 3 + b⁻¹ * ‖ξ‖ ^ 2) := by
  obtain ⟨C₁, r₁, hC₁, hr₁, hr₁', h₁⟩ := alc_color hT hσ m l.P4
  obtain ⟨C₂, r₂, hC₂, hr₂, hr₂', h₂⟩ := alc_quad hT hσ m l.I2
  obtain ⟨C₃, r₃, hC₃, hr₃, hr₃', h₃⟩ := alc_color hT hσ m l.P5
  obtain ⟨C₄, r₄, hC₄, hr₄, hr₄', h₄⟩ := alc_color hT hσ m l.I3
  obtain ⟨C₅, r₅, hC₅, hr₅, hr₅', h₅⟩ := alc_color hT hσ m l.P6
  obtain ⟨C₆, r₆, hC₆, hr₆, hr₆', h₆⟩ := alc_color hT hσ m l.I4
  obtain ⟨C₇, r₇, hC₇, hr₇, hr₇', h₇⟩ := alc_quad hT hσ m l.J2
  set S : ℝ := C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + C₇ with hS
  have hS0 : 0 ≤ S := by positivity
  refine ⟨∑ _x : TorusSite m, S, min r₁ (min r₂ (min r₃ (min r₄ (min r₅ (min r₆ r₇))))), by positivity,
    lt_min hr₁ (lt_min hr₂ (lt_min hr₃ (lt_min hr₄ (lt_min hr₅ (lt_min hr₆ hr₇))))), (min_le_left _ _).trans hr₁',
    fun b hb ξ hξ => ?_⟩
  simp only [le_min_iff] at hξ
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇⟩ := hξ
  have h0 := norm_nonneg ξ
  have h1 : ‖ξ‖ ≤ 1 := g₁.trans hr₁'
  have hbi : 0 < b⁻¹ := inv_pos.mpr hb
  set t := ‖ξ‖
  have tp : ∀ {i j : ℕ}, j ≤ i → t ^ i ≤ t ^ j := fun hij => pow_le_pow_of_le_one h0 h1 hij
  have tq : ∀ i : ℕ, 0 ≤ t ^ i := fun i => pow_nonneg h0 i
  -- one anchor
  have key : ∀ x, |listsAt T l b (fun _ => True) (anchoredCfg (cfgOf T ξ) x)| ≤ S * (b * t ^ 4 + 1 + b⁻¹) ∧
      |listsAt T l b (fun _ => True) (anchoredCfg (cfgOf T ξ) x) -
        (b * alpQuart l.P4 (alpSee ξ x) + ∑' rs, l.I2.coeff rs * alcPk (alcDel ξ x) rs)| ≤
          S * (b * t ^ 5 + t ^ 3 + b⁻¹ * t ^ 2) := fun x => by
    obtain ⟨a1, b1⟩ := h₁ ξ g₁ x
    obtain ⟨a2, b2⟩ := h₂ ξ g₂ x
    have a3 := (h₃ ξ g₃ x).1
    have a4 := (h₄ ξ g₄ x).1
    have a5 := (h₅ ξ g₅ x).1
    have a6 := (h₆ ξ g₆ x).1
    have a7 := (h₇ ξ g₇ x).1
    rw [← alc_quart_eq] at b1
    unfold listsAt
    set q := anchoredCfg (cfgOf T ξ) x
    -- products with powers of `b`
    have m1 : ∀ {v C : ℝ} {k j : ℕ}, 0 ≤ C → j ≤ k → |v| ≤ C * t ^ k → |b * v| ≤ C * (b * t ^ j) := fun {v C k j} hC hkj hv => by
      rw [abs_mul, abs_of_pos hb]
      calc b * |v| ≤ b * (C * t ^ k) := mul_le_mul_of_nonneg_left hv hb.le
        _ ≤ b * (C * t ^ j) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (tp hkj) hC) hb.le
        _ = C * (b * t ^ j) := by ring
    have m2 : ∀ {v C : ℝ} {k j : ℕ}, 0 ≤ C → j ≤ k → |v| ≤ C * t ^ k → |v| ≤ C * t ^ j := fun hC hkj hv =>
      hv.trans (mul_le_mul_of_nonneg_left (tp hkj) hC)
    have m3 : ∀ {v C : ℝ} {k j : ℕ}, 0 ≤ C → j ≤ k → |v| ≤ C * t ^ k → |b⁻¹ * v| ≤ C * (b⁻¹ * t ^ j) := fun {v C k j} hC hkj hv => by
      rw [abs_mul, abs_of_pos hbi]
      calc b⁻¹ * |v| ≤ b⁻¹ * (C * t ^ k) := mul_le_mul_of_nonneg_left hv hbi.le
        _ ≤ b⁻¹ * (C * t ^ j) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (tp hkj) hC) hbi.le
        _ = C * (b⁻¹ * t ^ j) := by ring
    constructor
    · have c1 := m1 (j := 4) hC₁ le_rfl a1
      have c2 := m2 (j := 0) hC₂ (by norm_num) a2
      have c3 := m1 (j := 4) hC₃ (by norm_num) a3
      have c4 := m2 (j := 0) hC₄ (by norm_num) a4
      have c5 := m1 (j := 4) hC₅ (by norm_num) a5
      have c6 := m2 (j := 0) hC₆ (by norm_num) a6
      have c7 := m3 (j := 0) hC₇ (by norm_num) a7
      simp only [pow_zero, mul_one] at c2 c4 c6 c7
      have p1 : 0 ≤ b * t ^ 4 := mul_nonneg hb.le (tq 4)
      have e1 : S * (b * t ^ 4 + 1 + b⁻¹) =
          (C₁ * (b * t ^ 4) + C₂ + C₃ * (b * t ^ 4) + C₄ + C₅ * (b * t ^ 4) + C₆ + C₇ * b⁻¹) +
          (C₂ * (b * t ^ 4) + C₄ * (b * t ^ 4) + C₆ * (b * t ^ 4) + C₇ * (b * t ^ 4) + C₁ + C₃ + C₅ + C₇ +
            (C₁ + C₂ + C₃ + C₄ + C₅ + C₆) * b⁻¹) := by rw [hS]; ring
      have e2 : 0 ≤ C₂ * (b * t ^ 4) + C₄ * (b * t ^ 4) + C₆ * (b * t ^ 4) + C₇ * (b * t ^ 4) + C₁ + C₃ + C₅ + C₇ +
            (C₁ + C₂ + C₃ + C₄ + C₅ + C₆) * b⁻¹ := by positivity
      rw [e1]
      rw [abs_le] at c1 c2 c3 c4 c5 c6 c7 ⊢
      constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c5.1, c5.2, c6.1, c6.2, c7.1, c7.2]
    · have c1 := m1 (j := 5) hC₁ le_rfl b1
      have c2 := m2 (j := 3) hC₂ le_rfl b2
      have c3 := m1 (j := 5) hC₃ le_rfl a3
      have c4 := m2 (j := 3) hC₄ le_rfl a4
      have c5 := m1 (j := 5) hC₅ (by norm_num) a5
      have c6 := m2 (j := 3) hC₆ (by norm_num) a6
      have c7 := m3 (j := 2) hC₇ le_rfl a7
      have p1 : 0 ≤ b * t ^ 5 := mul_nonneg hb.le (tq 5)
      have p2 : 0 ≤ t ^ 3 := tq 3
      have p3 : 0 ≤ b⁻¹ * t ^ 2 := mul_nonneg hbi.le (tq 2)
      have e1 : S * (b * t ^ 5 + t ^ 3 + b⁻¹ * t ^ 2) =
          (C₁ * (b * t ^ 5) + C₂ * t ^ 3 + C₃ * (b * t ^ 5) + C₄ * t ^ 3 + C₅ * (b * t ^ 5) + C₆ * t ^ 3 +
            C₇ * (b⁻¹ * t ^ 2)) + ((C₂ + C₄ + C₆ + C₇) * (b * t ^ 5) + (C₁ + C₃ + C₅ + C₇) * t ^ 3 +
            (C₁ + C₂ + C₃ + C₄ + C₅ + C₆) * (b⁻¹ * t ^ 2)) := by rw [hS]; ring
      have e2 : 0 ≤ (C₂ + C₄ + C₆ + C₇) * (b * t ^ 5) + (C₁ + C₃ + C₅ + C₇) * t ^ 3 +
            (C₁ + C₂ + C₃ + C₄ + C₅ + C₆) * (b⁻¹ * t ^ 2) := by positivity
      rw [e1]
      rw [mul_sub] at c1
      rw [abs_le] at c1 c2 c3 c4 c5 c6 c7 ⊢
      constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c5.1, c5.2, c6.1, c6.2, c7.1, c7.2]
  constructor
  · rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => (key x).1)
  · rw [alc_quadComp hσ, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => (key x).2)

/-! ### 6. Scaling -/

lemma alc_del_smul {d m : ℕ} (g : ℝ) (X : TorusSite m → Fin d → ℝ) (O : TorusSite m) (z : LatticeSite) (a : Fin d) :
    alcDel (fun x a => g * X x a) O z a = g * alcDel X O z a := by
  unfold alcDel; ring

lemma alc_quart_smul (c : ColorList M 4 σ) {m : ℕ} (g : ℝ) (X : TorusSite m → Fin M.dim → ℝ) (O : TorusSite m) :
    alpQuart c (alpSee (fun x a => g * X x a) O) = g ^ 4 * alpQuart c (alpSee X O) := by
  rw [alc_quart_eq, alc_quart_eq, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  simp only [alc_del_smul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

lemma alc_comp_smul (c : FullQuadCoeffSpace σ) {m : ℕ} [NeZero m] (g : ℝ) (v : TorusSite m → ℝ) :
    evalTorusQuadComp m c (fun x => g * v x) = g ^ 2 * evalTorusQuadComp m c v := by
  unfold evalTorusQuadComp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun O _ => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun rs => ?_
  have h1 : torusSquareAvgQuadPacket m (fun x => g * v x) O rs.1 rs.2 =
      g ^ 2 * torusSquareAvgQuadPacket m v O rs.1 rs.2 := by
    unfold torusSquareAvgQuadPacket
    have e1 : ∀ x y : TorusSite m, (g * v x - g * v O) * (g * v y - g * v O) =
      g ^ 2 * ((v x - v O) * (v y - v O)) := fun x y => by ring
    have e2 : ∀ x : TorusSite m, (g * v x - g * v O) ^ 2 = g ^ 2 * (v x - v O) ^ 2 := fun x => by ring
    simp only [e1, e2, ← Finset.mul_sum]
    ring
  rw [h1]; ring

end PCMMassGap
