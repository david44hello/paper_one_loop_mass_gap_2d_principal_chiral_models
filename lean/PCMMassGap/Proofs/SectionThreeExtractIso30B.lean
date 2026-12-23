-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeExtractFrame30B
import Mathlib

/-!
# Section 3, extraction: the affine Hessian of an invariant error

A regular error that is invariant under `q ↦ u q v` and under the symmetries of the square has a second
derivative `h (|A₁|² + |A₂|²)` along the affine field `x₁ A₁ + x₂ A₂`, with one number `h`, and
`|h| ≤ t⁻² N`.
-/

@[expose] public section

namespace PCMMassGap

namespace Extract

open scoped BigOperators Matrix ContDiff
open Classical

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- Slopes of affine fields. -/
abbrev Slopes (M : PCMGroupRep) : Type := Fin 2 → Fin M.dim → ℝ

/-- The affine field with slopes `A`. -/
def aff (A : Slopes M) (x : LatticeSite) (a : Fin M.dim) : ℝ := (x.1 : ℝ) * A 0 a + (x.2 : ℝ) * A 1 a

/-- `F` on the affine fields spanned by `A₁, …, A_r`. -/
noncomputable def onAff (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F : (LatticeSite → M.G) → ℝ) {r : ℕ} (A : Fin r → Slopes M) (θ : Fin r → ℝ) : ℝ :=
  F fun x => expG M T (aff (∑ i, θ i • A i) x)

lemma aff_sum {r : ℕ} (A : Fin r → Slopes M) (θ : Fin r → ℝ) (x : LatticeSite) (a : Fin M.dim) :
    aff (∑ i, θ i • A i) x a = ∑ i, θ i * aff (A i) x a := by
  unfold aff
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma onAff_eq_move (F : (LatticeSite → M.G) → ℝ) {r : ℕ} (A : Fin r → Slopes M) (θ : Fin r → ℝ) :
    onAff T F A θ = F (moveCfg M T (fun i => aff (A i)) θ fun _ => 1) := by
  unfold onAff moveCfg
  congr 1
  funext x
  rw [mul_one]
  congr 1
  funext a
  exact aff_sum A θ x a

/-- An affine field of small slope is a direction. -/
lemma aff_direction {A : Slopes M} {s t : ℝ} (hs : 0 ≤ s) (hA : ∀ i, ∑ a, A i a ^ 2 ≤ s ^ 2) (hst : 2 * s ≤ t) :
    DirectionLe latNorm t (aff A) := fun x => by
  have hx := latNorm_nonneg x
  have h1 : ∀ a, aff A x a ^ 2 ≤ 2 * latNorm x ^ 2 * (A 0 a ^ 2 + A 1 a ^ 2) := fun a => by
    have h2 : (x.1 : ℝ) ^ 2 ≤ latNorm x ^ 2 ∧ (x.2 : ℝ) ^ 2 ≤ latNorm x ^ 2 := by
      have e : latNorm x = |(x.1 : ℝ)| + |(x.2 : ℝ)| := by unfold latNorm; push_cast; rfl
      rw [e]
      constructor
      · rw [← sq_abs (x.1 : ℝ)]; gcongr; linarith [abs_nonneg (x.2 : ℝ)]
      · rw [← sq_abs (x.2 : ℝ)]; gcongr; linarith [abs_nonneg (x.1 : ℝ)]
    unfold aff
    nlinarith [sq_nonneg ((x.1 : ℝ) * A 0 a - (x.2 : ℝ) * A 1 a), mul_le_mul_of_nonneg_right h2.1 (sq_nonneg (A 0 a)),
      mul_le_mul_of_nonneg_right h2.2 (sq_nonneg (A 1 a))]
  have h3 : ∑ a, aff A x a ^ 2 ≤ (2 * s * latNorm x) ^ 2 := by
    refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    nlinarith [hA 0, hA 1, sq_nonneg (latNorm x)]
  refine h3.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  have h4 : latNorm x ≤ (1 + latNorm x) ^ 8 :=
    (by linarith : latNorm x ≤ 1 + latNorm x).trans (le_self_pow₀ (by linarith) (by norm_num))
  exact mul_le_mul hst h4 hx (by linarith)

section

variable {F : (LatticeSite → M.G) → ℝ} {t N : ℝ} {dom : Set (LatticeSite → M.G)}

lemma onAff_smul (c : ℝ) {r : ℕ} (A : Fin r → Slopes M) (θ : Fin r → ℝ) :
    onAff T F (fun i => c • A i) θ = onAff T F A (c • θ) := by
  unfold onAff
  have h : ∑ i, θ i • c • A i = ∑ i, (c • θ) i • A i :=
    Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, smul_smul, mul_comm]
  rw [h]

/-- Smoothness and the bound along at most eight directions. -/
lemma c8_at (hF : C8Bound M T latNorm t dom F N) {r : ℕ} (hr : r ≤ 8) (v : Fin r → LatticeSite → Fin M.dim → ℝ)
    (hv : ∀ i, DirectionLe latNorm t (v i)) {q : LatticeSite → M.G} (hq : q ∈ dom) :
    ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => F (moveCfg M T v θ q)) 0 ∧
      |iteratedFDeriv ℝ r (fun θ : Fin r → ℝ => F (moveCfg M T v θ q)) 0 (fun i => Pi.single i 1)| ≤ N := by
  first
    | exact ⟨(hF r v hv q hq).1, (hF r v hv q hq).2 hr⟩
    | exact hF r hr v hv q hq

/-- `F` is smooth on every affine field at the identity. -/
lemma contDiffAt_onAff (hF : C8Bound M T latNorm t dom F N) (ht : 0 < t) (h1 : (fun _ => (1 : M.G)) ∈ dom)
    {r : ℕ} (hr : r ≤ 8) (A : Fin r → Slopes M) : ContDiffAt ℝ 8 (onAff T F A) 0 := by
  set s : ℝ := 1 + ∑ i, ∑ j, ∑ a, A i j a ^ 2 with hs
  have hs1 : 1 ≤ s := le_add_of_nonneg_right (by positivity)
  set c : ℝ := t / (2 * s) with hc
  have hc0 : 0 < c := by positivity
  have hdir : ∀ i, DirectionLe latNorm t (aff (c • A i)) := fun i => by
    refine aff_direction (s := c * s) (by positivity) (fun j => ?_) (by rw [hc]; field_simp; exact le_rfl)
    have h2 : ∑ a, A i j a ^ 2 ≤ s := by
      have e1 : ∑ a, A i j a ^ 2 ≤ ∑ j, ∑ a, A i j a ^ 2 :=
        Finset.single_le_sum (f := fun j => ∑ a, A i j a ^ 2) (fun j _ => by positivity) (Finset.mem_univ j)
      have e2 : ∑ j, ∑ a, A i j a ^ 2 ≤ ∑ i, ∑ j, ∑ a, A i j a ^ 2 :=
        Finset.single_le_sum (f := fun i => ∑ j, ∑ a, A i j a ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
      linarith
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have h3 : s ≤ s ^ 2 := le_self_pow₀ hs1 (by norm_num)
    gcongr
    exact h2.trans h3
  have h2 := (c8_at hF hr (fun i => aff (c • A i)) hdir h1).1
  have h3 : (fun θ : Fin r → ℝ => F (moveCfg M T (fun i => aff (c • A i)) θ fun _ => 1)) =
      fun θ => onAff T F A (c • θ) := by
    funext θ
    rw [← onAff_eq_move F (fun i => c • A i), onAff_smul]
  rw [h3] at h2
  have h4 : onAff T F A = (fun θ => onAff T F A (c • θ)) ∘ fun θ => c⁻¹ • θ := by
    funext θ; simp [smul_smul, mul_inv_cancel₀ hc0.ne']
  rw [h4]
  refine ContDiffAt.comp (0 : Fin r → ℝ) ?_ (contDiff_const_smul c⁻¹).contDiffAt
  rw [smul_zero]; exact h2

/-- The mixed second derivative at the identity along two affine fields. -/
noncomputable def hess (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F : (LatticeSite → M.G) → ℝ) (A A' : Slopes M) : ℝ :=
  iteratedFDeriv ℝ 2 (onAff T F ![A, A']) 0 ![Pi.single 0 1, Pi.single 1 1]

lemma hess_eq (hF : C8Bound M T latNorm t dom F N) (ht : 0 < t) (h1 : (fun _ => (1 : M.G)) ∈ dom)
    {r : ℕ} (hr : r ≤ 8) (A : Fin r → Slopes M) (c c' : Fin r → ℝ) :
    iteratedFDeriv ℝ 2 (onAff T F A) 0 ![c, c'] = hess T F (∑ i, c i • A i) (∑ i, c' i • A i) := by
  let g : (Fin 2 → ℝ) →L[ℝ] (Fin r → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight c +
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight c'
  have hg : ∀ θ, g θ = θ 0 • c + θ 1 • c' := fun θ => rfl
  have h2 : onAff T F ![∑ i, c i • A i, ∑ i, c' i • A i] = onAff T F A ∘ g := by
    funext θ
    unfold onAff
    simp only [Function.comp, hg]
    have h3 : ∑ i : Fin 2, θ i • (![∑ i, c i • A i, ∑ i, c' i • A i] : Fin 2 → Slopes M) i =
        ∑ i, (θ 0 • c + θ 1 • c') i • A i := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.smul_sum, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib]
    rw [h3]
  unfold hess
  have h4 : ContDiffAt ℝ 8 (onAff T F A) (g 0) := by rw [map_zero]; exact contDiffAt_onAff hF ht h1 hr A
  rw [h2, iteratedFDeriv_comp_linear_at g h4 (by norm_num), map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> simp [hg]

lemma second_apply (f : (Fin 3 → ℝ) → ℝ) (c c' : Fin 3 → ℝ) :
    iteratedFDeriv ℝ 2 f 0 ![c, c'] = fderiv ℝ (fderiv ℝ f) 0 c c' := by
  rw [iteratedFDeriv_two_apply]; rfl

lemma hess_add_left (hF : C8Bound M T latNorm t dom F N) (ht : 0 < t) (h1 : (fun _ => (1 : M.G)) ∈ dom)
    (A B C : Slopes M) : hess T F (A + B) C = hess T F A C + hess T F B C := by
  have h := hess_eq (r := 3) hF ht h1 (by norm_num) ![A, B, C]
  have e1 := h ![1, 1, 0] ![0, 0, 1]
  have e2 := h ![1, 0, 0] ![0, 0, 1]
  have e3 := h ![0, 1, 0] ![0, 0, 1]
  rw [second_apply] at e1 e2 e3
  have hc : (![1, 1, 0] : Fin 3 → ℝ) = ![1, 0, 0] + ![0, 1, 0] := by
    funext i; fin_cases i <;> simp
  rw [hc, map_add, add_apply, e2, e3] at e1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.add_apply, one_smul, zero_smul, add_zero, zero_add] at e1
  exact e1.symm

lemma hess_smul_left (hF : C8Bound M T latNorm t dom F N) (ht : 0 < t) (h1 : (fun _ => (1 : M.G)) ∈ dom)
    (k : ℝ) (A C : Slopes M) : hess T F (k • A) C = k * hess T F A C := by
  have h := hess_eq (r := 3) hF ht h1 (by norm_num) ![A, 0, C]
  have e1 := h ![k, 0, 0] ![0, 0, 1]
  have e2 := h ![1, 0, 0] ![0, 0, 1]
  rw [second_apply] at e1 e2
  have hc : (![k, 0, 0] : Fin 3 → ℝ) = k • ![1, 0, 0] := by
    funext i; fin_cases i <;> simp
  rw [hc, map_smul, smul_apply, e2] at e1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero, one_smul, zero_smul, add_zero, zero_add] at e1
  exact e1.symm

lemma hess_symm (hF : C8Bound M T latNorm t dom F N) (ht : 0 < t) (h1 : (fun _ => (1 : M.G)) ∈ dom)
    (A C : Slopes M) : hess T F A C = hess T F C A := by
  have h := hess_eq (r := 3) hF ht h1 (by norm_num) ![A, 0, C]
  have e1 := h ![1, 0, 0] ![0, 0, 1]
  have e2 := h ![0, 0, 1] ![1, 0, 0]
  rw [second_apply] at e1 e2
  have h2 := (contDiffAt_onAff (r := 3) hF ht h1 (by norm_num) ![A, 0, C]).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)
  rw [h2.eq, e2] at e1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_smul, zero_smul, add_zero, zero_add] at e1
  exact e1.symm

/-- The second derivative along one affine field. -/
lemma hess_self (hF : C8Bound M T latNorm t dom F N) (ht : 0 < t) (h1 : (fun _ => (1 : M.G)) ∈ dom)
    (A₁ A₂ : Fin M.dim → ℝ) : ContDiffAt ℝ 2 (fun θ => F (affCfg M T A₁ A₂ θ)) 0 ∧
      iteratedDeriv 2 (fun θ => F (affCfg M T A₁ A₂ θ)) 0 = hess T F ![A₁, A₂] ![A₁, A₂] := by
  let A : Fin 1 → Slopes M := ![![A₁, A₂]]
  let g : ℝ →L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (fun _ => 1)
  have hg : ∀ θ, g θ = fun _ => θ := fun θ => by funext i; simp [g]
  have h2 : (fun θ => F (affCfg M T A₁ A₂ θ)) = onAff T F A ∘ g := by
    funext θ
    simp only [Function.comp, hg]
    unfold onAff affCfg
    congr 1
    funext x
    congr 1
    funext a
    rw [aff_sum]
    simp [A, aff]
  have h3 : ContDiffAt ℝ 8 (onAff T F A) (g 0) := by
    rw [map_zero]; exact contDiffAt_onAff hF ht h1 (by norm_num) A
  rw [h2]
  refine ⟨(h3.comp 0 g.contDiff.contDiffAt).of_le (by norm_num), ?_⟩
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_comp_linear_at g h3 (by norm_num), map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h4 := hess_eq (r := 1) hF ht h1 (by norm_num) A (fun _ => 1) (fun _ => 1)
  have h5 : (fun i : Fin 2 => g ((fun _ => 1 : Fin 2 → ℝ) i)) = ![fun _ => 1, fun _ => 1] := by
    funext i; fin_cases i <;> exact hg 1
  rw [h5, h4]
  simp [A]

/-- The Hessian is bounded by the norm. -/
lemma abs_hess_le (hF : C8Bound M T latNorm t dom F N) (ht : 0 < t) (h1 : (fun _ => (1 : M.G)) ∈ dom)
    {A : Slopes M} (hA : ∀ i, ∑ a, A i a ^ 2 ≤ 1) : |hess T F A A| ≤ 4 * (t ^ 2)⁻¹ * N := by
  have hdir : DirectionLe latNorm t (aff ((t / 2) • A)) :=
    aff_direction (s := t / 2) (by positivity) (fun j => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      exact mul_le_of_le_one_right (by positivity) (hA j)) (by linarith)
  have h2 := (c8_at hF (by norm_num) (fun _ : Fin 2 => aff ((t / 2) • A)) (fun _ => hdir) h1).2
  have h3 : (fun θ : Fin 2 → ℝ => F (moveCfg M T (fun _ => aff ((t / 2) • A)) θ fun _ => 1)) =
      onAff T F ![(t / 2) • A, (t / 2) • A] := by
    funext θ
    rw [onAff_eq_move]
    congr 2
    funext i; fin_cases i <;> rfl
  have h4 : (fun i : Fin 2 => (Pi.single i 1 : Fin 2 → ℝ)) = ![Pi.single 0 1, Pi.single 1 1] := by
    funext i; fin_cases i <;> rfl
  rw [h3, h4] at h2
  have h5 : hess T F ((t / 2) • A) ((t / 2) • A) = (t / 2) ^ 2 * hess T F A A := by
    rw [hess_smul_left hF ht h1, hess_symm hF ht h1, hess_smul_left hF ht h1]; ring
  change |hess T F ((t / 2) • A) ((t / 2) • A)| ≤ N at h2
  rw [h5, abs_mul, abs_of_nonneg (by positivity)] at h2
  have h6 : |hess T F A A| = 4 * (t ^ 2)⁻¹ * ((t / 2) ^ 2 * |hess T F A A|) := by
    field_simp; norm_num
  rw [h6]
  gcongr

/-! ### Invariance -/

lemma hess_congr {A A' B B' : Slopes M} (h : ∀ c c' : ℝ,
    F (fun x => expG M T (aff (c • A + c' • A') x)) = F (fun x => expG M T (aff (c • B + c' • B') x))) :
    hess T F A A' = hess T F B B' := by
  have h1 : onAff T F ![A, A'] = onAff T F ![B, B'] := by
    funext θ
    unfold onAff
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact h (θ 0) (θ 1)
  unfold hess
  rw [h1]

/-- The adjoint action on slopes. -/
noncomputable def adSlopes (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (g : M.G) (A : Slopes M) :
    Slopes M := fun i => adVec T g (A i)

lemma aff_adSlopes (g : M.G) (A : Slopes M) (x : LatticeSite) :
    aff (adSlopes T g A) x = adVec T g (aff A x) := by
  funext a
  unfold aff adSlopes adVec
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma hess_ad (hT : IsLieFrame M T) (hspin : ∀ (u v : M.G) q, F (fun x => u * q x * v) = F q) (g : M.G)
    (A A' : Slopes M) : hess T F (adSlopes T g A) (adSlopes T g A') = hess T F A A' := by
  refine hess_congr fun c c' => ?_
  have h1 : c • adSlopes T g A + c' • adSlopes T g A' = adSlopes T g (c • A + c' • A') := by
    funext i a
    simp only [adSlopes, adVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h1]
  simp only [aff_adSlopes, expG_adVec hT]
  exact hspin g g⁻¹ _

lemma hess_sym (hsym : ∀ (g : Fin 8) q, F (fun x => q (squareSym g x)) = F q) (g : Fin 8) {A B : Slopes M}
    (h : ∀ x, aff B x = aff A (squareSym g x)) : hess T F B B = hess T F A A := by
  refine hess_congr fun c c' => ?_
  have h1 : ∀ x, aff (c • B + c' • B) x = aff (c • A + c' • A) (squareSym g x) := fun x => by
    funext a
    have h2 := congrFun (h x) a
    unfold aff at h2 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (c + c') * h2
  simp only [h1]
  exact hsym g fun x => expG M T (aff (c • A + c' • A) x)

section Deriv

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Derivative of the adjoint action at the identity. -/
lemma hasDerivAt_adCoord (hT : IsLieFrame M T) (y : Fin M.dim → ℝ) (a b : Fin M.dim) :
    HasDerivAt (fun s : ℝ => adCoord M T (expG M T (s • y)) a b)
      (frobInner (T a) (matAd (lie T y) (T b))) 0 := by
  have h0 : ∀ s : ℝ, M.ρ (expG M T (s • y)) = NormedSpace.exp (s • lie T y) := fun s => by
    have h1 : M.ρ (expG M T (s • y)) = NormedSpace.exp (lie T (s • y)) := hT.rho_expG _
    rw [h1, ← lieL_apply, map_smul]; rfl
  have h0' : ∀ s : ℝ, (M.ρ (expG M T (s • y)))ᴴ = NormedSpace.exp (s • -lie T y) := fun s => by
    rw [rho_star, ← expG_neg hT]
    have h1 : M.ρ (expG M T (-(s • y))) = NormedSpace.exp (lie T (-(s • y))) := hT.rho_expG _
    rw [h1, lie_neg, smul_neg, ← lieL_apply, map_smul]; rfl
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (lie T y) 0
  have h3 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-lie T y) 0
  have h4 := (h2.mul_const (T b)).mul h3
  have h5 := (LinearMap.toContinuousLinearMap (pairL (T a))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
  rw [zero_smul, zero_smul, NormedSpace.exp_zero, one_mul, one_mul, one_mul, mul_one] at h5
  have h6 : (fun s : ℝ => adCoord M T (expG M T (s • y)) a b) =
      (LinearMap.toContinuousLinearMap (pairL (T a))) ∘
        ((fun s : ℝ => NormedSpace.exp (s • lie T y) * T b) * fun s : ℝ => NormedSpace.exp (s • -lie T y)) := by
    funext s
    rw [adCoord_eq, h0', h0]; rfl
  rw [h6]
  refine h5.congr_deriv ?_
  change frobInner (T a) _ = _
  congr 1
  unfold matAd
  rw [mul_neg, ← sub_eq_add_neg]

end Deriv

/-- Slopes as elements of the Lie algebra. -/
noncomputable def coSlopes (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    (Fin 2 → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →ₗ[ℝ] Slopes M where
  toFun u i a := frobInner (T a) (u i)
  map_add' u v := by funext i a; exact frobInner_add_right' _ _ _
  map_smul' c u := by funext i a; exact frobInner_smul_right' _ _ _

/-- **One number describes the affine Hessian.** -/
theorem exists_affine_hessian (hT : IsLieFrame M T) (hF : C8Bound M T latNorm t dom F N) (ht : 0 < t)
    (h1 : (fun _ => (1 : M.G)) ∈ dom) (hspin : ∀ (u v : M.G) q, F (fun x => u * q x * v) = F q)
    (hsym : ∀ (g : Fin 8) q, F (fun x => q (squareSym g x)) = F q) :
    ∃ h : ℝ, |h| ≤ 4 * (t ^ 2)⁻¹ * N ∧ ∀ A₁ A₂ : Fin M.dim → ℝ,
      ContDiffAt ℝ 2 (fun θ => F (affCfg M T A₁ A₂ θ)) 0 ∧
      iteratedDeriv 2 (fun θ => F (affCfg M T A₁ A₂ θ)) 0 = h * ∑ a, (A₁ a ^ 2 + A₂ a ^ 2) := by
  have hadd := hess_add_left hF ht h1
  have hsm := hess_smul_left hF ht h1
  have hsy := hess_symm hF ht h1
  let H : Slopes M →ₗ[ℝ] Slopes M →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (hess T F) hadd hsm
    (fun A B C => by rw [hsy, hadd, hsy B, hsy C]) (fun k A C => by rw [hsy, hsm, hsy C, smul_eq_mul])
  have hH : ∀ A C, H A C = hess T F A C := fun A C => rfl
  let Q := H.compl₁₂ (coSlopes T) (coSlopes T)
  have hQ : ∀ u v, Q u v = hess T F (coSlopes T u) (coSlopes T v) := fun u v => rfl
  have hco : ∀ (u₀ u₁ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ), coSlopes T ![u₀, u₁] =
      ![fun a => frobInner (T a) u₀, fun a => frobInner (T a) u₁] := fun u₀ u₁ => by
    funext i a; fin_cases i <;> rfl
  have hneg : ∀ (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) a, frobInner (T a) (-X) = -frobInner (T a) X :=
    fun X a => (pairL (T a)).map_neg X
  have hQ_ad : ∀ X ∈ Submodule.span ℝ (Set.range T), ∀ u v : Fin 2 → Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      (∀ i, u i ∈ Submodule.span ℝ (Set.range T)) → (∀ i, v i ∈ Submodule.span ℝ (Set.range T)) →
      Q (fun i => matAd X (u i)) v + Q u (fun i => matAd X (v i)) = 0 := by
    intro X hX u v hu hv
    set y := fun a => frobInner (T a) X with hy
    have hX' : lie T y = X := lie_coord hT hX
    -- the slopes turned by `exp(s X)`
    have hd : ∀ w : Fin 2 → Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        (∀ i, w i ∈ Submodule.span ℝ (Set.range T)) →
        HasDerivAt (fun s : ℝ => adSlopes T (expG M T (s • y)) (coSlopes T w))
          (coSlopes T fun i => matAd X (w i)) 0 := by
      intro w hw
      rw [hasDerivAt_pi]
      intro i
      rw [hasDerivAt_pi]
      intro a
      have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun b (_ : b ∈ Finset.univ) =>
        (hasDerivAt_adCoord hT y a b).mul_const (coSlopes T w i b)
      refine h2.congr_deriv ?_
      change _ = frobInner (T a) (matAd X (w i))
      conv_rhs => rw [← lie_coord hT (hw i), lie_eq]
      have h3 : matAd X (∑ b, frobInner (T b) (w i) • T b) = ∑ b, frobInner (T b) (w i) • matAd X (T b) := by
        unfold matAd
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      rw [h3, frobInner_sum_right', hX']
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [frobInner_smul_right', mul_comm]; rfl
    have h4 := (H.toContinuousBilinearMap).hasFDerivAt_of_bilinear (hd u hu).hasFDerivAt (hd v hv).hasFDerivAt
    have h5 := h4.hasDerivAt
    have h6 : (fun s : ℝ => H.toContinuousBilinearMap (adSlopes T (expG M T (s • y)) (coSlopes T u))
        (adSlopes T (expG M T (s • y)) (coSlopes T v))) = fun _ => hess T F (coSlopes T u) (coSlopes T v) := by
      funext s
      exact hess_ad hT hspin _ _ _
    rw [h6] at h5
    have h7 := h5.unique (hasDerivAt_const (0 : ℝ) _)
    have h8 : ∀ A : Slopes M, adSlopes T (expG M T ((0 : ℝ) • y)) A = A := fun A => by
      funext i a
      unfold adSlopes adVec
      rw [zero_smul, expG_zero]
      simp [adCoord_eq, hT.orth]
    simp only [h8] at h7
    simpa [hQ, hH, add_comm] using h7
  have hQ_refl : ∀ u₀ u₁, u₀ ∈ Submodule.span ℝ (Set.range T) → u₁ ∈ Submodule.span ℝ (Set.range T) →
      Q ![-u₀, u₁] ![-u₀, u₁] = Q ![u₀, u₁] ![u₀, u₁] := by
    intro u₀ u₁ _ _
    rw [hQ, hQ, hco, hco]
    refine hess_sym hsym 6 fun x => ?_
    funext a
    simp [aff, squareSym, hneg]
  have hQ_rot : ∀ u₀ u₁, u₀ ∈ Submodule.span ℝ (Set.range T) → u₁ ∈ Submodule.span ℝ (Set.range T) →
      Q ![-u₁, u₀] ![-u₁, u₀] = Q ![u₀, u₁] ![u₀, u₁] := by
    intro u₀ u₁ _ _
    rw [hQ, hQ, hco, hco]
    refine hess_sym hsym 3 fun x => ?_
    funext a
    simp [aff, squareSym, hneg]
    ring
  obtain ⟨c, hc⟩ := ad_invariant_spatial_quad_isotropic M T hT.skew hT.orth hT.closed hT.simple Q
    (fun u v _ _ => by rw [hQ, hQ, hsy]) hQ_ad hQ_refl hQ_rot
  have hval : ∀ A₁ A₂ : Fin M.dim → ℝ, hess T F ![A₁, A₂] ![A₁, A₂] = c * ∑ a, (A₁ a ^ 2 + A₂ a ^ 2) := by
    intro A₁ A₂
    have h2 := hc (lie T A₁) (lie_mem_span A₁) (lie T A₂) (lie_mem_span A₂)
    rw [hQ, hco] at h2
    simp only [coord_lie hT] at h2
    rw [h2]
    unfold frobNormSq
    rw [frobInner_lie_lie hT, frobInner_lie_lie hT, ← Finset.sum_add_distrib]
    simp only [sq]
  refine ⟨c, ?_, fun A₁ A₂ => ?_⟩
  · let e : Fin M.dim → ℝ := Pi.single ⟨0, M.dim_pos⟩ 1
    have he : ∑ a, e a ^ 2 = 1 := by simp [e, Pi.single_apply]
    have h2 := hval e 0
    have h3 : ∑ a, (e a ^ 2 + (0 : Fin M.dim → ℝ) a ^ 2) = 1 := by simpa using he
    rw [h3, mul_one] at h2
    rw [← h2]
    refine abs_hess_le hF ht h1 fun i => ?_
    fin_cases i
    · exact he.le
    · simp
  · obtain ⟨h2, h3⟩ := hess_self hF ht h1 A₁ A₂
    exact ⟨h2, h3.trans (hval A₁ A₂)⟩

end

end Extract

end PCMMassGap
