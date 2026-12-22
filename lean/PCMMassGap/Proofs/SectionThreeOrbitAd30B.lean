-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitPlaneCoef30B
import Mathlib

/-!
# Section 3, the canonical orbit: the adjoint action

`adCoord M T u` is an orthogonal matrix. It turns the coordinates of Lie algebra elements and the tangent coordinates of any
matrix under conjugation with `ρ u`, and the Haar density does not change. Kernel sums of matrices commute with products.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

section Adjoint

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- Adjoint action on coordinates. -/
noncomputable def adAct (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (u : M.G)
    (x : Fin M.dim → ℝ) (a : Fin M.dim) : ℝ := ∑ b, adCoord M T u a b * x b

lemma rho_inv_oc (u : M.G) : M.ρ u⁻¹ = (M.ρ u)ᴴ := by
  have h2 : (M.ρ u)ᴴ * M.ρ u = 1 := M.ρ_unitary u
  have h3 : M.ρ u * M.ρ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  calc M.ρ u⁻¹ = ((M.ρ u)ᴴ * M.ρ u) * M.ρ u⁻¹ := by rw [h2, one_mul]
    _ = _ := by rw [mul_assoc, h3, mul_one]

lemma frobInner_mul_left_oc {N : ℕ} (U A B : Matrix (Fin N) (Fin N) ℂ) (hU : Uᴴ * U = 1) :
    frobInner (U * A) (U * B) = frobInner A B := by
  unfold frobInner
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]

lemma frobInner_mul_right_oc {N : ℕ} (W A B : Matrix (Fin N) (Fin N) ℂ) (hW : W * Wᴴ = 1) :
    frobInner (A * W) (B * W) = frobInner A B := by
  unfold frobInner
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hW,
    Matrix.mul_one]

lemma frobInner_two_sided {N : ℕ} (U W A B : Matrix (Fin N) (Fin N) ℂ) (hU : Uᴴ * U = 1) (hW : W * Wᴴ = 1) :
    frobInner (U * A * W) (U * B * W) = frobInner A B := by
  rw [frobInner_mul_right_oc _ _ _ hW, frobInner_mul_left_oc _ _ _ hU]

/-- Conjugation keeps the Lie algebra. -/
lemma conj_mem_span (hT : IsLieFrame M T) (u : M.G) (b : Fin M.dim) :
    M.ρ u * T b * (M.ρ u)ᴴ ∈ Submodule.span ℝ (Set.range T) := by
  refine hT.mem_span _ ?_ fun t => ?_
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hT.skew,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · obtain ⟨g, hg⟩ := hT.exp_mem b t
    refine ⟨u * g * u⁻¹, ?_⟩
    rw [map_mul, map_mul, hg, rho_inv_oc]
    have hunit : IsUnit (M.ρ u) := (Group.isUnit u).map M.ρ
    have hinv : (M.ρ u)⁻¹ = (M.ρ u)ᴴ := Matrix.inv_eq_left_inv (M.ρ_unitary u)
    have h1 := Matrix.exp_conj (M.ρ u) ((t : ℂ) • T b) hunit
    rw [hinv] at h1
    rw [← h1]
    congr 1
    rw [Matrix.mul_smul, Matrix.smul_mul]

lemma conj_basis (hT : IsLieFrame M T) (u : M.G) (b : Fin M.dim) :
    M.ρ u * T b * (M.ρ u)ᴴ = lieElt T fun a => adCoord M T u a b :=
  (lieElt_of_mem_span hT.orth (conj_mem_span hT u b)).symm

lemma adCoord_inv (u : M.G) (a b : Fin M.dim) : adCoord M T u⁻¹ a b = adCoord M T u b a := by
  unfold adCoord
  rw [rho_inv_oc, Matrix.conjTranspose_conjTranspose]
  have h1 := frobInner_two_sided (M.ρ u) (M.ρ u)ᴴ (T a) ((M.ρ u)ᴴ * T b * M.ρ u) (M.ρ_unitary u) (by
    rw [Matrix.conjTranspose_conjTranspose]; exact M.ρ_unitary u)
  rw [← h1, frobInner_comm_oc]
  congr 1
  have h2 : M.ρ u * (M.ρ u)ᴴ = 1 := mul_rho_conjTranspose_oc M u
  calc M.ρ u * ((M.ρ u)ᴴ * T b * M.ρ u) * (M.ρ u)ᴴ
      = (M.ρ u * (M.ρ u)ᴴ) * T b * (M.ρ u * (M.ρ u)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = T b := by rw [h2, Matrix.one_mul, Matrix.mul_one]

lemma lieElt_adAct (hT : IsLieFrame M T) (u : M.G) (x : Fin M.dim → ℝ) :
    lieElt T (adAct T u x) = M.ρ u * lieElt T x * (M.ρ u)ᴴ := by
  have h1 : M.ρ u * lieElt T x * (M.ρ u)ᴴ = ∑ b, (x b : ℂ) • (M.ρ u * T b * (M.ρ u)ᴴ) := by
    unfold lieElt
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [h1]
  simp only [conj_basis hT]
  unfold lieElt adAct
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  push_cast
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun b _ => by rw [smul_smul, mul_comm]

/-- Tangent coordinates of a conjugated matrix. -/
lemma frobInner_conj (hT : IsLieFrame M T) (u : M.G) (R : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (a : Fin M.dim) :
    frobInner (T a) (M.ρ u * R * (M.ρ u)ᴴ) = adAct T u (fun b => frobInner (T b) R) a := by
  have hU : M.ρ u * (M.ρ u)ᴴ = 1 := mul_rho_conjTranspose_oc M u
  have h1 := frobInner_two_sided (M.ρ u)ᴴ (M.ρ u) (T a) (M.ρ u * R * (M.ρ u)ᴴ)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact hU) hU
  have h2 : (M.ρ u)ᴴ * (M.ρ u * R * (M.ρ u)ᴴ) * M.ρ u = R := by
    calc _ = ((M.ρ u)ᴴ * M.ρ u) * R * ((M.ρ u)ᴴ * M.ρ u) := by simp only [Matrix.mul_assoc]
      _ = R := by rw [M.ρ_unitary u, Matrix.one_mul, Matrix.mul_one]
  rw [h2] at h1
  rw [← h1]
  have h3 := conj_basis hT u⁻¹ a
  rw [rho_inv_oc, Matrix.conjTranspose_conjTranspose] at h3
  rw [h3]
  unfold lieElt adAct
  rw [frobInner_sum_left_oc]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [frobInner_smul_left_oc]
  change adCoord M T u⁻¹ b a * _ = _
  rw [adCoord_inv]

lemma sum_adAct_mul (hT : IsLieFrame M T) (u : M.G) (x y : Fin M.dim → ℝ) :
    ∑ a, adAct T u x a * adAct T u y a = ∑ a, x a * y a := by
  have h : ∀ x y : Fin M.dim → ℝ, frobInner (lieElt T x) (lieElt T y) = ∑ a, x a * y a := fun x y => by
    unfold lieElt
    rw [frobInner_sum_left_oc]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frobInner_sum_right_oc]
    simp only [frobInner_smul_left_oc, frobInner_smul_right_oc, hT.orth]
    simp [mul_comm]
  rw [← h, ← h, lieElt_adAct hT, lieElt_adAct hT]
  exact frobInner_two_sided _ _ _ _ (M.ρ_unitary u) (by
    rw [Matrix.conjTranspose_conjTranspose]; exact M.ρ_unitary u)

lemma expMat_adAct (hT : IsLieFrame M T) (u : M.G) (x : Fin M.dim → ℝ) :
    expMat T (adAct T u x) = M.ρ u * expMat T x * (M.ρ u)ᴴ := by
  unfold expMat
  rw [lieElt_adAct hT]
  have hunit : IsUnit (M.ρ u) := (Group.isUnit u).map M.ρ
  have hinv : (M.ρ u)⁻¹ = (M.ρ u)ᴴ := Matrix.inv_eq_left_inv (M.ρ_unitary u)
  have h1 := Matrix.exp_conj (M.ρ u) (lieElt T x) hunit
  rwa [hinv] at h1

lemma adAct_one (x : Fin M.dim → ℝ) (hT : IsLieFrame M T) : adAct T (1 : M.G) x = x := by
  funext a
  unfold adAct adCoord
  rw [map_one]
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hT.orth]
  simp

lemma adAct_add (u : M.G) (x y : Fin M.dim → ℝ) (a : Fin M.dim) :
    adAct T u (fun b => x b + y b) a = adAct T u x a + adAct T u y a := by
  unfold adAct; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by ring

lemma adAct_smul (u : M.G) (c : ℝ) (x : Fin M.dim → ℝ) (a : Fin M.dim) :
    adAct T u (fun b => c * x b) a = c * adAct T u x a := by
  unfold adAct; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring

lemma adAct_sum {κ : Type} (S : Finset κ) (u : M.G) (x : κ → Fin M.dim → ℝ) (a : Fin M.dim) :
    adAct T u (fun b => ∑ k ∈ S, x k b) a = ∑ k ∈ S, adAct T u (x k) a := by
  unfold adAct
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

lemma adAct_tsum {κ : Type} (u : M.G) (x : κ → Fin M.dim → ℝ) (hx : ∀ b, Summable fun k => x k b)
    (a : Fin M.dim) : adAct T u (fun b => ∑' k, x k b) a = ∑' k, adAct T u (x k) a := by
  unfold adAct
  rw [Summable.tsum_finsetSum fun b _ => (hx b).mul_left _]
  exact Finset.sum_congr rfl fun b _ => (tsum_mul_left).symm

/-- The Haar density is a class function. -/
lemma logHaar_adAct (hT : IsLieFrame M T) (u : M.G) (x : Fin M.dim → ℝ) :
    logHaar M T (adAct T u x) = logHaar M T x := by
  unfold logHaar
  congr 2
  -- the adjoint matrix
  set A : Matrix (Fin M.dim) (Fin M.dim) ℝ := Matrix.of fun a b => adCoord M T u a b with hA
  have hA1 : Aᵀ * A = 1 := by
    ext b c
    rw [Matrix.mul_apply]
    have h1 := sum_adAct_mul hT u (Pi.single b 1) (Pi.single c 1)
    have h2 : ∀ (d a : Fin M.dim), adAct T u (Pi.single d 1) a = adCoord M T u a d := fun d a => by
      unfold adAct; simp [Pi.single_apply]
    simp only [h2] at h1
    simp only [Matrix.transpose_apply, hA, Matrix.of_apply]
    rw [h1, Matrix.one_apply]
    simp [Pi.single_apply, eq_comm]
  have hA2 : A * Aᵀ = 1 := mul_eq_one_comm.mp hA1
  have hU : (M.ρ u)ᴴ * M.ρ u = 1 := M.ρ_unitary u
  have hconj : adBasisMat T (lieElt T (adAct T u x)) = A * adBasisMat T (lieElt T x) * Aᵀ := by
    ext a c
    -- `ad (U X U*) = Ad ad X Ad*`
    have h1 : T c = M.ρ u * lieElt T (fun b => adCoord M T u c b) * (M.ρ u)ᴴ := by
      have h2 := conj_basis hT u⁻¹ c
      rw [rho_inv_oc, Matrix.conjTranspose_conjTranspose] at h2
      have h3 : lieElt T (fun b => adCoord M T u c b) = (M.ρ u)ᴴ * T c * M.ρ u := by
        rw [h2]; congr 1; funext b; exact (adCoord_inv u b c).symm
      rw [h3]
      have h4 : M.ρ u * (M.ρ u)ᴴ = 1 := mul_rho_conjTranspose_oc M u
      calc T c = (M.ρ u * (M.ρ u)ᴴ) * T c * (M.ρ u * (M.ρ u)ᴴ) := by rw [h4, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    set X := lieElt T x with hX
    set S := lieElt T (fun b => adCoord M T u c b) with hS
    have h5 : matAd (lieElt T (adAct T u x)) (T c) = M.ρ u * matAd X S * (M.ρ u)ᴴ := by
      rw [lieElt_adAct hT, ← hX, h1]
      unfold matAd
      have e : ∀ P Q : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          M.ρ u * P * (M.ρ u)ᴴ * (M.ρ u * Q * (M.ρ u)ᴴ) = M.ρ u * (P * Q) * (M.ρ u)ᴴ := fun P Q => by
        calc _ = M.ρ u * P * ((M.ρ u)ᴴ * M.ρ u) * Q * (M.ρ u)ᴴ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [e, e, Matrix.mul_sub, Matrix.sub_mul]
    change frobInner (T a) (matAd (lieElt T (adAct T u x)) (T c)) = _
    rw [h5, frobInner_conj hT]
    have h6 : ∀ b, frobInner (T b) (matAd X S) = ∑ d, adCoord M T u c d * adBasisMat T X b d := fun b => by
      have h7 : matAd X S = ∑ d, (adCoord M T u c d : ℂ) • matAd X (T d) := by
        rw [hS]; unfold matAd lieElt
        rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun d _ => by rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      rw [h7, frobInner_sum_right_oc]
      exact Finset.sum_congr rfl fun d _ => by rw [frobInner_smul_right_oc]; rfl
    unfold adAct
    rw [Matrix.mul_apply]
    simp only [h6, Matrix.mul_apply, Matrix.transpose_apply, hA, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by ring
  unfold dexpBasisMat
  rw [hconj]
  have hinv : A⁻¹ = Aᵀ := Matrix.inv_eq_right_inv hA2
  have hser : dexpSeries M.dim (A * adBasisMat T (lieElt T x) * Aᵀ) 1 =
      A * dexpSeries M.dim (adBasisMat T (lieElt T x)) 1 * Aᵀ := by
    set Y := adBasisMat T (lieElt T x) with hY
    have hpow : ∀ k : ℕ, (A * Y * Aᵀ) ^ k = A * Y ^ k * Aᵀ := fun k => by
      induction k with
      | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hA2]
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        calc _ = A * Y ^ k * (Aᵀ * A) * Y * Aᵀ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hA1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    unfold dexpSeries
    let _ := Matrix.linftyOpNormedRing (n := Fin M.dim) (α := ℝ)
    let _ := Matrix.linftyOpNormedAlgebra (n := Fin M.dim) (R := ℝ) (α := ℝ)
    have : CompleteSpace (Matrix (Fin M.dim) (Fin M.dim) ℝ) := FiniteDimensional.complete ℝ _
    have hs : Summable fun k : ℕ => ((-(1 : ℝ)) ^ k / ((k + 1).factorial : ℝ)) • Y ^ k := by
      refine Summable.of_norm_bounded_eventually_nat (Real.summable_pow_div_factorial ‖Y‖) ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
      have hf : (1 : ℝ) / ((k + 1).factorial : ℝ) ≤ 1 / (k.factorial : ℝ) :=
        one_div_le_one_div_of_le (by exact_mod_cast k.factorial_pos)
          (by exact_mod_cast Nat.factorial_le (Nat.le_succ k))
      calc _ ≤ 1 / (k.factorial : ℝ) * ‖Y‖ ^ k :=
            mul_le_mul hf (norm_pow_le' Y hk) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    simp only [hpow]
    rw [← hs.tsum_mul_left, ← (hs.mul_left A).tsum_mul_right]
    exact tsum_congr fun k => by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hser, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hA2, Matrix.det_one, one_mul]

end Adjoint

/-! ### Kernel sums and products -/

section Kernel

variable {κ : Type} {N : ℕ} {a : κ → ℝ} {W : κ → Matrix (Fin N) (Fin N) ℂ} {C : ℝ}

lemma hasSum_ksM (ha : Summable fun j => |a j|) (hW : ∀ j k, |matCoord (W j) k| ≤ C) :
    HasSum (fun j => ((a j : ℝ) : ℂ) • W j) (ksM a W) := by
  have hs : ∀ k, Summable fun j => a j * matCoord (W j) k := fun k =>
    Summable.of_norm_bounded (ha.mul_right C) fun j => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hW j k) (abs_nonneg _)
  refine Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => ?_
  rw [Complex.hasSum_iff]
  have h1 := (hs (i, j, false)).hasSum
  have h2 := (hs (i, j, true)).hasSum
  constructor
  · refine (h1.congr_fun ?_ : HasSum _ _)
    intro k; simp [matCoord]
  · refine (h2.congr_fun ?_ : HasSum _ _)
    intro k; simp [matCoord]

lemma matCoord_mul_bdd {A B : Matrix (Fin N) (Fin N) ℂ} {b c : ℝ} (hA : ∀ k, |matCoord A k| ≤ b)
    (hB : ∀ k, |matCoord B k| ≤ c) (k : MatIdx N) : |matCoord (A * B) k| ≤ N * (2 * (b * c)) := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (hA k)
  obtain ⟨i, j, t⟩ := k
  have h1 : ∀ x y z w : ℝ, |x| ≤ b → |y| ≤ c → |z| ≤ b → |w| ≤ c → |x * y| + |z * w| ≤ 2 * (b * c) :=
    fun x y z w hx hy hz hw => by
      rw [abs_mul, abs_mul]
      have := mul_le_mul hx hy (abs_nonneg _) hb
      have := mul_le_mul hz hw (abs_nonneg _) hb
      linarith
  cases t
  · rw [UM.matCoord_mul_re]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _l : Fin N, 2 * (b * c) := Finset.sum_le_sum fun l _ =>
          (abs_sub _ _).trans (h1 _ _ _ _ (hA _) (hB _) (hA _) (hB _))
      _ = _ := by simp
  · rw [UM.matCoord_mul_im]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _l : Fin N, 2 * (b * c) := Finset.sum_le_sum fun l _ =>
          (abs_add_le _ _).trans (h1 _ _ _ _ (hA _) (hB _) (hA _) (hB _))
      _ = _ := by simp

lemma exists_matCoord_bdd (A : Matrix (Fin N) (Fin N) ℂ) : ∃ c : ℝ, ∀ k, |matCoord A k| ≤ c :=
  ⟨∑ k, |matCoord A k|, fun k => Finset.single_le_sum (f := fun k => |matCoord A k|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ k)⟩

/-- Fixed factors on both sides of a kernel sum. -/
lemma ksM_two_sided (ha : Summable fun j => |a j|) (hW : ∀ j k, |matCoord (W j) k| ≤ C)
    (U V : Matrix (Fin N) (Fin N) ℂ) : ksM a (fun j => U * W j * V) = U * ksM a W * V := by
  obtain ⟨u, hu⟩ := exists_matCoord_bdd U
  obtain ⟨v, hv⟩ := exists_matCoord_bdd V
  have h1 := ((hasSum_ksM ha hW).mul_left U).mul_right V
  have h2 := hasSum_ksM (a := a) (W := fun j => U * W j * V) ha
    fun j k => matCoord_mul_bdd (matCoord_mul_bdd hu (hW j)) hv k
  refine h2.unique ?_
  refine Eq.mp (congrArg (fun F => HasSum F _) (funext fun j => ?_)) h1
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Entries of a unitary matrix are at most one. -/
lemma matCoord_unitary {U : Matrix (Fin N) (Fin N) ℂ} (hU : Uᴴ * U = 1) (k : MatIdx N) : |matCoord U k| ≤ N := by
  have h1 : frobNormSq U = N := by
    unfold frobNormSq frobInner
    rw [hU]; simp
  have h2 : matCoord U k * matCoord U k ≤ frobNormSq U := by
    change _ ≤ frobInner U U
    rw [UM.frobInner_eq_matCoord]
    exact Finset.single_le_sum (f := fun j => matCoord U j * matCoord U j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  rw [h1] at h2
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · exact k.1.elim0
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hpos
    exact abs_le_of_sq_le_sq (by nlinarith) hN

end Kernel

end PCMMassGap
