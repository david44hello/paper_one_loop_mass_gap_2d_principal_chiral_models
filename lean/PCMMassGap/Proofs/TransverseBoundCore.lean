-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.TransverseBoundRows

/-!
# The closing inequality for one rotation axis

Fix a unit axis `a`, a colour `B` orthogonal to `a`, a test field `f₀` and a family of angles `φ i`.
Put `F = J(B f₀)`, `Yᵢ = J([B, a] f₀ φᵢ)` and `U = ∑ᵢ E Yᵢ²`. The derivative of `F` along `φᵢ` is `Yᵢ`
up to an error, so `U` is the mean of `F` times the divergence `D` of `Y`. The second moment of `D`
is bounded by `C v U` plus the crossed term plus errors (TeX lines 324 to 350). There is no pairing
of two colours here: the crossed term contains `[[B, a], a]`, which is summed over an orthonormal
basis later.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

namespace TBCell

variable {M : PCMGroupRep} (X : TBCell M)

lemma CellBd.mono {X : TBCell M} {f : Fin 2 → ℝ → ℝ → ℝ} {N O N' O' : Fin X.L × Fin X.L → ℝ}
    (h : X.CellBd f N O) (hN : ∀ c, N c ≤ N' c) (hO : ∀ c, O c ≤ O' c) : X.CellBd f N' O' where
  N0 c := (h.N0 c).trans (hN c)
  O0 c := (h.O0 c).trans (hO c)
  val c μ x y h1 h2 h3 h4 := (h.val c μ x y h1 h2 h3 h4).trans (hN c)
  osc c μ x y h1 h2 h3 h4 := (h.osc c μ x y h1 h2 h3 h4).trans (hO c)
  stepx c μ x y h1 h2 h3 h4 := (h.stepx c μ x y h1 h2 h3 h4).trans (hO c)
  stepy c μ x y h1 h2 h3 h4 := (h.stepy c μ x y h1 h2 h3 h4).trans (hO c)

lemma J_zero (f : Fin 2 → ℝ → ℝ → ℝ) (p : X.Om) : X.J 0 f p = 0 := by
  simpa using X.J_color_sum (∅ : Finset Unit) (fun _ => 0) (fun _ => 0) f p

lemma j_zero (f : Fin 2 → ℝ → ℝ → ℝ) (ω : X.Ring) : X.j 0 f ω = 0 := by
  have h1 : X.edge₁ (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (f 0) = fun _ => 0 := by
    funext p; unfold edge₁; simp
  have h2 : X.edge₂ (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (f 1) = fun _ => 0 := by
    funext p; unfold edge₂; simp
  unfold j
  rw [h1, h2]
  exact ringFieldCurrent_zero M X.C ω

omit X in
lemma matAd_self' (a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : matAd a a = 0 := by
  unfold matAd; exact sub_self _

/-- For the axis itself the ring part of the remainder has no endpoint average. -/
lemma ringErr_self {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) (f : Fin 2 → ℝ → ℝ → ℝ) (ω : X.Ring) :
    X.ringErr ha hφ a f ω = X.Rdet ha hφ a f ω := by
  change X.Rdet ha hφ a f ω + X.j (matAd a a) _ ω = _
  rw [matAd_self', X.j_zero, add_zero]

/-! ### The Hessian form -/

/-- The Hessian form without its noise part. -/
noncomputable def hess {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ ψ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) (ω : X.Ring) : ℝ :=
  (X.h + 1) * X.cornerMean (tbCd X.S φ) (tbCd X.S ψ) + X.Rdet ha hφ a (tbCd X.S ψ) ω

/-- The derivative of a score along another rotation about the same axis. -/
lemma D_score {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie) (ha1 : nrm a = 1)
    {φ ψ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) (hψ : X.Vanish ψ) (p : X.Om) :
    X.alg.D (X.dir ha hφ) (X.alg.Z (X.dir ha hψ)) p =
      X.hess ha (ψ := ψ) hφ p.1 + X.noiseErr ha hφ a (tbCd X.S ψ) p := by
  have h1 : frobInner a a = 1 := by
    have := nrm_sq a; rw [ha1] at this; change frobNormSq a = 1; linarith
  rw [X.score_dir ha hψ, X.D_J ha hφ ha, matAd_self', X.J_zero, X.ringErr_self ha hφ, h1]
  unfold hess; ring

lemma cornerMean_sum_left {ι : Type*} (s : Finset ι) (y : ι → ℝ) (f : ι → Fin 2 → ℝ → ℝ → ℝ)
    (g : Fin 2 → ℝ → ℝ → ℝ) :
    ∑ i ∈ s, y i * X.cornerMean (f i) g = X.cornerMean (fun μ x z => ∑ i ∈ s, y i * f i μ x z) g := by
  unfold cornerMean
  simp_rw [mul_left_comm (y _), ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma cornerMean_comm (f g : Fin 2 → ℝ → ℝ → ℝ) : X.cornerMean f g = X.cornerMean g f := by
  unfold cornerMean
  congr 1
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun μ _ => mul_comm _ _

/-- The Hessian form on a combination of the family. -/
lemma hess_quad {ι : Type*} [Fintype ι] {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ : ι → ℝ → ℝ → ℝ} (hφ : ∀ i, X.Vanish (φ i)) (y : ι → ℝ) (ω : X.Ring) :
    ∑ l, ∑ i, y l * y i * X.hess ha (ψ := φ i) (hφ l) ω =
      (X.h + 1) * X.cornerMean (tbCd X.S (fun x z => ∑ i, y i * φ i x z))
          (tbCd X.S (fun x z => ∑ i, y i * φ i x z)) +
        X.Rdet ha (X.vanish_sum hφ y) a (tbCd X.S (fun x z => ∑ i, y i * φ i x z)) ω := by
  have hcd : tbCd X.S (fun x z => ∑ i, y i * φ i x z) =
      fun μ x z => ∑ i, y i * tbCd X.S (φ i) μ x z := by
    funext μ x z; exact tbCd_sum _ _ _ _ _ _ _
  have h1 : ∀ l, ∑ i, y l * y i * X.hess ha (ψ := φ i) (hφ l) ω =
      y l * ((X.h + 1) * X.cornerMean (tbCd X.S (φ l)) (tbCd X.S (fun x z => ∑ i, y i * φ i x z)) +
        X.Rdet ha (hφ l) a (tbCd X.S (fun x z => ∑ i, y i * φ i x z)) ω) := by
    intro l
    rw [hcd, ← X.Rdet_sum_right ha (hφ l) y a (fun i => tbCd X.S (φ i)) ω, X.cornerMean_comm,
      ← X.cornerMean_sum_left Finset.univ y (fun i => tbCd X.S (φ i)), Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [X.cornerMean_comm]; unfold hess; ring
  simp_rw [h1, mul_add, Finset.sum_add_distrib]
  rw [X.Rdet_sum_left ha hφ y a _ ω]
  congr 1
  simp_rw [mul_left_comm (y _), ← Finset.mul_sum]
  congr 1
  rw [X.cornerMean_sum_left Finset.univ y (fun i => tbCd X.S (φ i)), ← hcd]

/-- The Hessian form is at most `C v` up to a small error, for every ring. -/
theorem hess_le (hM : IsSimpleNonAbelianModel M) (hLiu : LiuMomentBound) :
    ∃ Ch : ℝ, 0 < Ch ∧ ∀ (X : TBCell M) {ι : Type} [Fintype ι] {φ : ι → ℝ → ℝ → ℝ} {s : ι → ℝ}
      {κ Cs : ℝ} (F : X.Fam φ s κ Cs) {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
      (ha : a ∈ X.lie) (_ : nrm a = 1) (y : ι → ℝ) (ω : X.Ring),
        ∑ l, ∑ i, y l * y i * X.hess ha (ψ := φ i) (F.van l) ω ≤
          (2 * Cs ^ 2 * (X.h + 1) + Ch * (Cs ^ 2 * X.Q ^ 3 * κ)) * ∑ i, y i ^ 2 := by
  obtain ⟨C₂, hC₂, h2⟩ := abs_Rdet_le hM hLiu
  refine ⟨3 * C₂, by positivity, fun X ι _ φ s κ Cs F a ha ha1 y ω => ?_⟩
  have hL := X.L_pos
  have hκ0 := F.κ0
  have hκ1 := F.κ1
  have hCs : 0 < Cs := lt_of_lt_of_le one_pos F.Cs1
  have hQ := X.Q_pos
  have hh := X.hh
  have hZ := en_nonneg y
  rw [X.hess_quad ha F.van y ω, ← en_sq y]
  obtain ⟨N, O, hNO, hN2, hO2⟩ := F.synth y
  have b1 := h2 X ha ha (X.vanish_sum F.van y) hNO hNO ω
  rw [ha1, one_mul, mul_one] at b1
  have e1 := X.cell_mul_le (by positivity) (by positivity) hO2 hN2
  have e2 : ∑ c, (O c * (N c + O c) + N c * O c) ≤ 3 * κ * (Cs * X.L * en y) ^ 2 := by
    have e3 : ∑ c, (O c * (N c + O c) + N c * O c) = 2 * ∑ c, O c * N c + ∑ c, O c ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    have e4 : (κ * Cs * X.L * en y) ^ 2 ≤ κ * (Cs * X.L * en y) ^ 2 := by
      have : (κ * Cs * X.L * en y) ^ 2 = κ * (κ * (Cs * X.L * en y) ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hκ1) hκ0
    rw [e3]
    have e5 : κ * Cs * X.L * en y * (Cs * X.L * en y) = κ * (Cs * X.L * en y) ^ 2 := by ring
    rw [e5] at e1
    linarith
  have hR : X.Rdet ha (X.vanish_sum F.van y) a (tbCd X.S (fun x z => ∑ i, y i * φ i x z)) ω ≤
      3 * C₂ * (Cs ^ 2 * X.Q ^ 3 * κ) * en y ^ 2 := by
    refine (le_abs_self _).trans (b1.trans ?_)
    calc _ ≤ C₂ * X.Q ^ 3 * (((X.L : ℝ) ^ 2)⁻¹ * (3 * κ * (Cs * X.L * en y) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (by positivity)) (by positivity)
      _ = _ := by field_simp
  have hG : X.cornerMean (tbCd X.S (fun x z => ∑ i, y i * φ i x z))
      (tbCd X.S (fun x z => ∑ i, y i * φ i x z)) ≤ 2 * Cs ^ 2 * en y ^ 2 := by
    unfold cornerMean
    rw [inv_mul_le_iff₀ (by positivity)]
    have e3 : ∀ c, ∑ μ : Fin 2, tbCd X.S (fun x z => ∑ i, y i * φ i x z) μ ((c.1.1 : ℝ) / (X.L : ℝ))
        ((c.2.1 : ℝ) / (X.L : ℝ)) * tbCd X.S (fun x z => ∑ i, y i * φ i x z) μ
          ((c.1.1 : ℝ) / (X.L : ℝ)) ((c.2.1 : ℝ) / (X.L : ℝ)) ≤ 2 * N c ^ 2 := by
      intro c
      have a0 := sq_le_sq.mpr ((hNO.corner c 0).trans (le_abs_self _))
      have a1 := sq_le_sq.mpr ((hNO.corner c 1).trans (le_abs_self _))
      rw [Fin.sum_univ_two]
      simp only [← sq]
      linarith
    refine (Finset.sum_le_sum fun c _ => e3 c).trans ?_
    rw [← Finset.mul_sum]
    calc _ ≤ 2 * (Cs * X.L * en y) ^ 2 := by linarith
      _ = _ := by ring
  have hG' := mul_le_mul_of_nonneg_left hG (by linarith : 0 ≤ X.h + 1)
  calc _ ≤ (X.h + 1) * (2 * Cs ^ 2 * en y ^ 2) + 3 * C₂ * (Cs ^ 2 * X.Q ^ 3 * κ) * en y ^ 2 :=
        add_le_add hG' hR
    _ = _ := by ring

/-! ### The noise part of the Hessian and the commutator -/

/-- The square sum of the noise coefficients of a current. -/
lemma sum_gJ_sq_le {B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {f : Fin 2 → ℝ → ℝ → ℝ} (ω : X.Ring)
    {K : ℝ} (h : ∀ c, dotProduct
        ((subcellSqrtMat M X.C X.h X.T ω c).mulVec ((X.anc B f c) ∘ finProdFinEquiv.symm))
        ((subcellSqrtMat M X.C X.h X.T ω c).mulVec ((X.anc B f c) ∘ finProdFinEquiv.symm)) ≤ K) :
    ∑ i, X.gJ B f i ω ^ 2 ≤ K := by
  have hL := X.L_pos
  rw [Fintype.sum_prod_type]
  have hcell : ∀ c : Fin X.L × Fin X.L, ∑ k : Fin 2 × Fin M.dim, X.gJ B f (c, k) ω ^ 2 ≤
      ((X.L : ℝ) ^ 2)⁻¹ * K := by
    intro c
    have h1 : ∑ k : Fin 2 × Fin M.dim, X.gJ B f (c, k) ω ^ 2 =
        ((X.L : ℝ) ^ 2)⁻¹ * dotProduct
          ((subcellSqrtMat M X.C X.h X.T ω c).mulVec ((X.anc B f c) ∘ finProdFinEquiv.symm))
          ((subcellSqrtMat M X.C X.h X.T ω c).mulVec ((X.anc B f c) ∘ finProdFinEquiv.symm)) := by
      unfold gJ
      rw [dotProduct, ← Equiv.sum_comp finProdFinEquiv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_pow, inv_pow, sq (Matrix.mulVec _ _ _)]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (h c) (by positivity)
  refine (Finset.sum_le_sum fun c _ => hcell c).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- The square sum of `L⁻¹ E_c(u) F_c`, with the square sum of the corner bounds. -/
lemma sum_WE_sq_le' (d : ConcreteRotDir M X.R X.L) {B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hB : B ∈ X.lie) {f : Fin 2 → ℝ → ℝ → ℝ} {N O : Fin X.L × Fin X.L → ℝ} (hf : X.CellBd f N O)
    (ω : X.Ring) {E : ℝ} (hE : ∀ c, Real.sqrt (realFrobNormSq (X.Ec d ω c)) ≤ E) :
    ∑ i, X.WE d B f i ω ^ 2 ≤ ((X.L : ℝ) ^ 2)⁻¹ * (2 * E ^ 2 * nrm B ^ 2 * ∑ c, N c ^ 2) := by
  have hL := X.L_pos
  rw [Fintype.sum_prod_type]
  have hcell : ∀ c : Fin X.L × Fin X.L, ∑ k : Fin 2 × Fin M.dim, X.WE d B f (c, k) ω ^ 2 ≤
      ((X.L : ℝ) ^ 2)⁻¹ * (2 * E ^ 2 * nrm B ^ 2 * N c ^ 2) := by
    intro c
    have h1 : ∑ k : Fin 2 × Fin M.dim, X.WE d B f (c, k) ω ^ 2 =
        ((X.L : ℝ) ^ 2)⁻¹ * dotProduct
          ((X.Ec d ω c).mulVec ((X.anc B f c) ∘ finProdFinEquiv.symm))
          ((X.Ec d ω c).mulVec ((X.anc B f c) ∘ finProdFinEquiv.symm)) := by
      unfold WE
      rw [dotProduct, ← Equiv.sum_comp finProdFinEquiv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_pow, inv_pow, sq (Matrix.mulVec _ _ _)]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (dotProduct_mulVec_sq_le_frob _ _).trans ?_
    have h2 : dotProduct ((X.anc B f c) ∘ finProdFinEquiv.symm) ((X.anc B f c) ∘ finProdFinEquiv.symm) ≤
        2 * nrm B ^ 2 * N c ^ 2 := by
      rw [X.dot_anc hB hB]
      have e0 := sq_le_sq.mpr ((hf.corner c 0).trans (le_abs_self (N c)))
      have e1 := sq_le_sq.mpr ((hf.corner c 1).trans (le_abs_self (N c)))
      rw [Fin.sum_univ_two, nrm_sq]
      have hB0 := frobNormSq_nonneg B
      change frobNormSq B * _ ≤ _
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add e0 e1) hB0]
    have h3 : realFrobNormSq (X.Ec d ω c) ≤ E ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hE c) 2
      rwa [Real.sq_sqrt (realFrobNormSq_nonneg _)] at this
    have h4 : 0 ≤ dotProduct ((X.anc B f c) ∘ finProdFinEquiv.symm)
        ((X.anc B f c) ∘ finProdFinEquiv.symm) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    calc _ ≤ E ^ 2 * (2 * nrm B ^ 2 * N c ^ 2) := mul_le_mul h3 h2 h4 (sq_nonneg _)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun c _ => hcell c).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]

lemma WE_sum {ι : Type*} [Fintype ι] (d : ConcreteRotDir M X.R X.L)
    (a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (y : ι → ℝ) (f : ι → Fin 2 → ℝ → ℝ → ℝ)
    (k : CellNoiseIdx M X.L) (ω : X.Ring) :
    ∑ i, y i * X.WE d a (f i) k ω = X.WE d a (fun μ x z => ∑ i, y i * f i μ x z) k ω := by
  unfold WE
  have h1 : (X.anc a (fun μ x z => ∑ i, y i * f i μ x z) k.1) ∘ finProdFinEquiv.symm =
      ∑ i, y i • ((X.anc a (f i) k.1) ∘ finProdFinEquiv.symm) := by
    funext l
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, anc]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, Matrix.mulVec_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- For every ring, the remaining noise expression is small compared with the size of the means. -/
theorem noise_form_le (hM : IsSimpleNonAbelianModel M) (hLiu : LiuMomentBound) :
    ∃ Cn : ℝ, 0 < Cn ∧ ∀ (X : TBCell M) {ι : Type} [Fintype ι] {φ : ι → ℝ → ℝ → ℝ} {s : ι → ℝ}
      {κ Cs : ℝ} (F : X.Fam φ s κ Cs) {a B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
      (ha : a ∈ X.lie) (_ : nrm a = 1) (_ : B ∈ X.lie) {f : Fin 2 → ℝ → ℝ → ℝ} {V : ℝ}, 0 ≤ V →
      X.CellBd f (fun _ => V) (fun _ => κ * V) → ∀ (y : ι → ℝ) (ω : X.Ring),
        ∑ l, ∑ i, y i * ∑ k, X.gJ B (fun μ x z => f μ x z * φ l x z) k ω *
            X.WE (X.dir ha (F.van l)) a (tbCd X.S (φ i)) k ω ≤
          Cn * (Cs ^ 4 * X.Q ^ 6 * (X.h + 1) * κ * (nrm B * V)) * en y := by
  obtain ⟨C₃, hC₃, h3⟩ := Ec_frob_le hM hLiu
  obtain ⟨C₄, hC₄, h4⟩ := sqrt_anc_le hM hLiu
  refine ⟨3 * C₃ * (1 + C₄), by positivity, fun X ι _ φ s κ Cs F a B ha ha1 hB f V hV hf y ω => ?_⟩
  have hL := X.L_pos
  have hκ0 := F.κ0
  have hCs : 0 < Cs := lt_of_lt_of_le one_pos F.Cs1
  have hQ := X.Q_pos
  have hh := X.hh
  have hnB := nrm_nonneg B
  have hZ := en_nonneg y
  obtain ⟨N, O, hNO, hN2, _⟩ := F.synth y
  set P : ℝ := (1 + C₄) * (X.h + 1) * X.Q ^ 3 with hP
  have hP0 : 0 < P := by positivity
  have hP1 : 1 ≤ P := by
    have e1 : 1 ≤ X.Q ^ 3 := one_le_pow₀ X.Q_facts.1
    have e2 : 1 ≤ (1 + C₄) * (X.h + 1) := by nlinarith
    exact one_le_mul_of_one_le_of_one_le e2 e1
  have hterm : ∀ l, ∑ i, y i * ∑ k, X.gJ B (fun μ x z => f μ x z * φ l x z) k ω *
      X.WE (X.dir ha (F.van l)) a (tbCd X.S (φ i)) k ω ≤
      (P * (nrm B * (V * (Cs * s l)))) * (3 * C₃ * X.Q ^ 3 * Cs ^ 2 * (X.L : ℝ)⁻¹ * en y) := by
    intro l
    have e1 : ∑ i, y i * ∑ k, X.gJ B (fun μ x z => f μ x z * φ l x z) k ω *
        X.WE (X.dir ha (F.van l)) a (tbCd X.S (φ i)) k ω =
        ∑ k, X.gJ B (fun μ x z => f μ x z * φ l x z) k ω *
          X.WE (X.dir ha (F.van l)) a (tbCd X.S (fun x z => ∑ i, y i * φ i x z)) k ω := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hcd : tbCd X.S (fun x z => ∑ i, y i * φ i x z) =
          fun μ x z => ∑ i, y i * tbCd X.S (φ i) μ x z := by
        funext μ x z; exact tbCd_sum _ _ _ _ _ _ _
      rw [hcd, ← X.WE_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1]
    have hs := F.s0 l
    -- the two square sums
    have g1 : ∑ k, X.gJ B (fun μ x z => f μ x z * φ l x z) k ω ^ 2 ≤
        (P * (nrm B * (V * (Cs * s l)))) ^ 2 := by
      refine X.sum_gJ_sq_le ω fun c => ?_
      refine (h4 X hB (hf.mul (F.val l)) ω c).trans ?_
      have e2 : C₄ * (X.h + 1) * X.Q ^ 3 ≤ P ^ 2 := by
        have e3 : C₄ * (X.h + 1) * X.Q ^ 3 ≤ P := by
          rw [hP]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
            (by positivity)
        nlinarith
      rw [mul_pow P]
      exact mul_le_mul_of_nonneg_right e2 (sq_nonneg _)
    have g2 : ∑ k, X.WE (X.dir ha (F.van l)) a (tbCd X.S (fun x z => ∑ i, y i * φ i x z)) k ω ^ 2 ≤
        (3 * C₃ * X.Q ^ 3 * Cs ^ 2 * (X.L : ℝ)⁻¹ * en y) ^ 2 := by
      have hE : ∀ c, Real.sqrt (realFrobNormSq (X.Ec (X.dir ha (F.van l)) ω c)) ≤
          C₃ * X.Q ^ 3 * ((X.L : ℝ)⁻¹ * (2 * Cs)) := fun c => by
        have := h3 X ha (F.van l) (F.single l) ω c
        rw [ha1, mul_one] at this
        exact this.trans (le_of_eq (by ring))
      refine (X.sum_WE_sq_le' _ ha hNO ω hE).trans ?_
      rw [ha1, one_pow, mul_one]
      have e2 : ((X.L : ℝ) ^ 2)⁻¹ * (2 * (C₃ * X.Q ^ 3 * ((X.L : ℝ)⁻¹ * (2 * Cs))) ^ 2 * ∑ c, N c ^ 2) ≤
          ((X.L : ℝ) ^ 2)⁻¹ * (2 * (C₃ * X.Q ^ 3 * ((X.L : ℝ)⁻¹ * (2 * Cs))) ^ 2 *
            (Cs * X.L * en y) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN2 (by positivity)) (by positivity)
      refine e2.trans ?_
      have e3 : ((X.L : ℝ) ^ 2)⁻¹ * (2 * (C₃ * X.Q ^ 3 * ((X.L : ℝ)⁻¹ * (2 * Cs))) ^ 2 *
            (Cs * X.L * en y) ^ 2) = 8 * (C₃ * X.Q ^ 3 * Cs ^ 2 * (X.L : ℝ)⁻¹ * en y) ^ 2 := by
        field_simp; ring
      have e4 : (3 * C₃ * X.Q ^ 3 * Cs ^ 2 * (X.L : ℝ)⁻¹ * en y) ^ 2 =
          9 * (C₃ * X.Q ^ 3 * Cs ^ 2 * (X.L : ℝ)⁻¹ * en y) ^ 2 := by ring
      rw [e3, e4]
      nlinarith [sq_nonneg (C₃ * X.Q ^ 3 * Cs ^ 2 * (X.L : ℝ)⁻¹ * en y)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k => X.gJ B (fun μ x z => f μ x z * φ l x z) k ω)
      (fun k => X.WE (X.dir ha (F.van l)) a (tbCd X.S (fun x z => ∑ i, y i * φ i x z)) k ω)
    have h5 := hcs.trans (mul_le_mul g1 g2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    rw [← mul_pow] at h5
    exact (abs_le_of_sq_le_sq' h5 (by positivity)).2
  refine (Finset.sum_le_sum fun l _ => hterm l).trans ?_
  have e1 : ∑ l, (P * (nrm B * (V * (Cs * s l)))) * (3 * C₃ * X.Q ^ 3 * Cs ^ 2 * (X.L : ℝ)⁻¹ * en y) =
      (P * (nrm B * V * Cs) * (3 * C₃ * X.Q ^ 3 * Cs ^ 2 * (X.L : ℝ)⁻¹ * en y)) * ∑ l, s l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [e1]
  refine (mul_le_mul_of_nonneg_left F.sum_s (by positivity)).trans (le_of_eq ?_)
  rw [hP]; field_simp

end TBCell

end PCMMassGap
