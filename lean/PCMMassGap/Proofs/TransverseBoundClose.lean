-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.TransverseBoundCore

/-!
# The second moment of the divergence and the duality step

* `div_sq_le`: the second moment of `D = ∑ᵢ (Z(uᵢ) Yᵢ - D_{uᵢ} Yᵢ)` for `Yᵢ = J(A f φᵢ)`, where `A` is
  orthogonal to the axis: `C v U`, twice the crossed term, and a small error.
* `duality_le`: the bound of `U` by the second moments of `J(B f)` and of `D`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

namespace TBCell

variable {M : PCMGroupRep} (X : TBCell M)

lemma hess_smooth {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie) (ha1 : nrm a = 1)
    {φ ψ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) (hψ : X.Vanish ψ) :
    X.alg.Smooth (fun p => X.hess ha (ψ := ψ) hφ p.1) := by
  have h : (fun p : X.Om => X.hess ha (ψ := ψ) hφ p.1) = fun p =>
      X.alg.D (X.dir ha hφ) (X.alg.Z (X.dir ha hψ)) p - X.noiseErr ha hφ a (tbCd X.S ψ) p := by
    funext p; rw [X.D_score ha ha1 hφ hψ p]; ring
  rw [h]
  exact X.alg.smooth_sub (X.alg.smooth_D _ (X.alg.smooth_Z _)) (X.noiseErr_smooth ha hφ a _)

/-- The derivative of a current of a colour orthogonal to the axis. -/
lemma D_J_orth {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) {B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hB : B ∈ X.lie) (haB : frobInner a B = 0) (f : Fin 2 → ℝ → ℝ → ℝ) (p : X.Om) :
    X.alg.D (X.dir ha hφ) (X.J B f) p =
      X.J (matAd B a) (fun μ x y => f μ x y * φ x y) p +
        (X.ringErr ha hφ B f p.1 + X.noiseErr ha hφ B f p) := by
  rw [X.D_J ha hφ hB f p, haB]; ring

omit X in
private lemma sum_three {ι : Type} [Fintype ι] (x y z : ι → ι → ℝ) :
    ∑ l, ∑ i, (x l i + y l i + z l i) = ∑ l, ∑ i, x l i + ∑ l, ∑ i, y l i + ∑ l, ∑ i, z l i := by
  simp only [Finset.sum_add_distrib]

/-- The scale of the errors. -/
noncomputable def errG (κ Cs V : ℝ) (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ℝ :=
  (Cs * X.Q) ^ 9 * (X.h + 1) * κ * (1 + nrm B * V) ^ 2

lemma errG_nonneg {κ Cs V : ℝ} (hκ : 0 ≤ κ) (hCs : 0 ≤ Cs)
    (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : 0 ≤ X.errG κ Cs V B := by
  have := X.Q_pos; have := X.hh
  unfold errG; positivity

/-- Each error of the three terms is at most the scale `errG`. -/
private lemma err_arith {κ Cs t : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hCs1 : 1 ≤ Cs) (ht : 0 ≤ t) :
    Cs ^ 2 * X.Q ^ 3 * κ ≤ (Cs * X.Q) ^ 9 * (X.h + 1) * κ * (1 + t) ^ 2 ∧
    Cs ^ 4 * X.Q ^ 6 * (X.h + 1) * κ * t ≤ (Cs * X.Q) ^ 9 * (X.h + 1) * κ * (1 + t) ^ 2 ∧
    Cs ^ 9 * X.Q ^ 6 * (X.h + 1) * κ ^ 2 * t ^ 2 ≤ (Cs * X.Q) ^ 9 * (X.h + 1) * κ * (1 + t) ^ 2 := by
  have hh := X.hh
  have hQ1 := X.Q_facts.1
  have hQ := X.Q_pos
  have hCs : 0 < Cs := by linarith
  have c2 : Cs ^ 2 ≤ Cs ^ 9 := pow_le_pow_right₀ hCs1 (by norm_num)
  have c4 : Cs ^ 4 ≤ Cs ^ 9 := pow_le_pow_right₀ hCs1 (by norm_num)
  have q3 : X.Q ^ 3 ≤ X.Q ^ 9 := X.Q_pow_le (by norm_num)
  have q6 : X.Q ^ 6 ≤ X.Q ^ 9 := X.Q_pow_le (by norm_num)
  have t1 : 1 ≤ (1 + t) ^ 2 := by nlinarith
  have t2 : t ≤ (1 + t) ^ 2 := by nlinarith
  have t3 : t ^ 2 ≤ (1 + t) ^ 2 := by nlinarith
  have h1 : (1 : ℝ) ≤ X.h + 1 := by linarith
  have k2 : κ ^ 2 ≤ κ := by nlinarith
  rw [mul_pow]
  refine ⟨?_, ?_, ?_⟩
  · calc Cs ^ 2 * X.Q ^ 3 * κ = Cs ^ 2 * X.Q ^ 3 * 1 * κ * 1 := by ring
      _ ≤ _ := by gcongr
  · gcongr
  · gcongr

/-- The second moment of the divergence. -/
theorem div_sq_le (hM : IsSimpleNonAbelianModel M) (hLiu : LiuMomentBound) :
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ (X : TBCell M) {ι : Type} [Fintype ι] {φ : ι → ℝ → ℝ → ℝ} {s : ι → ℝ}
      {κ Cs : ℝ} (F : X.Fam φ s κ Cs) {a A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
      (ha : a ∈ X.lie) (_ : nrm a = 1) (_ : A ∈ X.lie) (_ : frobInner a A = 0)
      {f : Fin 2 → ℝ → ℝ → ℝ} {V : ℝ}, 0 ≤ V → X.CellBd f (fun _ => V) (fun _ => κ * V) →
        ∫ p, (∑ i, X.alg.adj (X.dir ha (F.van i)) (X.J A (fun μ x z => f μ x z * φ i x z)) p) ^ 2 ∂X.mu ≤
          (2 * Cs ^ 2 * (X.h + 1) + Cd * X.errG κ Cs V A) *
              ∑ i, ∫ p, X.J A (fun μ x z => f μ x z * φ i x z) p ^ 2 ∂X.mu +
            2 * ∑ l, ∑ i, ∫ p, X.J (matAd A a) (fun μ x z => f μ x z * φ i x z * φ l x z) p ^ 2 ∂X.mu +
            Cd * X.errG κ Cs V A := by
  obtain ⟨Ch, hCh, hh⟩ := hess_le hM hLiu
  obtain ⟨Cn, hCn, hn⟩ := noise_form_le hM hLiu
  obtain ⟨Cr, hCr, hr⟩ := row_bound hM hLiu
  refine ⟨Ch + 2 * Cn + 8 * Cr, by positivity,
    fun X ι _ φ s κ Cs F a A ha ha1 hA haA f V hV hf => ?_⟩
  have hκ0 := F.κ0
  have hCs : 0 < Cs := lt_of_lt_of_le one_pos F.Cs1
  have hQ := X.Q_pos
  have hh0 := X.hh
  have hnA := nrm_nonneg A
  set fi : ι → Fin 2 → ℝ → ℝ → ℝ := fun i μ x z => f μ x z * φ i x z with hfi
  set U : ℝ := ∑ i, ∫ p, X.J A (fi i) p ^ 2 ∂X.mu with hU
  set G : ℝ := X.errG κ Cs V A with hG
  have hG0 : 0 ≤ G := X.errG_nonneg hκ0 hCs.le A
  have hsY := fun i => X.J_smooth A (fi i)
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun i _ => integral_nonneg fun p => sq_nonneg _
  obtain ⟨g1, g2, g3⟩ := X.err_arith hκ0 F.κ1 F.Cs1 (mul_nonneg hnA hV)
  change _ ≤ G at g1
  change _ ≤ G at g2
  change _ ≤ G at g3
  have hUint : ∫ p, ∑ i, X.J A (fi i) p ^ 2 ∂X.mu = U :=
    X.alg.integral_sum' _ fun i _ => X.smooth_sq (hsY i)
  rw [X.alg.integral_sum_adj_sq (fun i => X.dir ha (F.van i)) hsY]
  -- split the score derivative into the Hessian form and its noise part
  have hsplit : ∀ l i, ∫ p, X.J A (fi l) p * X.alg.D (X.dir ha (F.van l)) (X.alg.Z (X.dir ha (F.van i))) p *
      X.J A (fi i) p ∂X.mu =
      (∫ p, X.J A (fi l) p * X.J A (fi i) p * X.hess ha (ψ := φ i) (F.van l) p.1 ∂X.mu) +
        ∫ p, X.J A (fi l) p * X.J A (fi i) p * X.noiseErr ha (F.van l) a (tbCd X.S (φ i)) p ∂X.mu := by
    intro l i
    have s1 := X.alg.smooth_mul (hsY l) (hsY i)
    rw [← integral_add (X.alg.smooth_integrable (X.alg.smooth_mul s1 (X.hess_smooth ha ha1 (F.van l) (F.van i))))
      (X.alg.smooth_integrable (X.alg.smooth_mul s1 (X.noiseErr_smooth ha (F.van l) a _)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [X.D_score ha ha1 (F.van l) (F.van i) p]; ring
  have hre : ∀ l i, (∫ p, X.J A (fi l) p * X.alg.D (X.dir ha (F.van l)) (X.alg.Z (X.dir ha (F.van i))) p *
        X.J A (fi i) p ∂X.mu) +
      (∫ p, X.alg.D (X.dir ha (F.van i)) (X.J A (fi l)) p *
        X.alg.D (X.dir ha (F.van l)) (X.J A (fi i)) p ∂X.mu) +
      (∫ p, X.J A (fi l) p * (X.alg.D (X.dir ha (F.van i)) (X.alg.D (X.dir ha (F.van l)) (X.J A (fi i))) p -
        X.alg.D (X.dir ha (F.van l)) (X.alg.D (X.dir ha (F.van i)) (X.J A (fi i))) p) ∂X.mu) =
      (∫ p, X.J A (fi l) p * X.J A (fi i) p * X.hess ha (ψ := φ i) (F.van l) p.1 ∂X.mu) +
      (∫ p, X.alg.D (X.dir ha (F.van i)) (X.J A (fi l)) p *
        X.alg.D (X.dir ha (F.van l)) (X.J A (fi i)) p ∂X.mu) +
      ((∫ p, X.J A (fi l) p * X.J A (fi i) p * X.noiseErr ha (F.van l) a (tbCd X.S (φ i)) p ∂X.mu) +
        ∫ p, X.J A (fi l) p * (X.alg.D (X.dir ha (F.van i)) (X.alg.D (X.dir ha (F.van l)) (X.J A (fi i))) p -
        X.alg.D (X.dir ha (F.van l)) (X.alg.D (X.dir ha (F.van i)) (X.J A (fi i))) p) ∂X.mu) := by
    intro l i; rw [hsplit l i]; ring
  simp_rw [hre]
  refine (le_of_eq (sum_three _ _ _)).trans ?_
  -- the Hessian form
  have T1 : ∑ l, ∑ i, ∫ p, X.J A (fi l) p * X.J A (fi i) p * X.hess ha (ψ := φ i) (F.van l) p.1 ∂X.mu ≤
      (2 * Cs ^ 2 * (X.h + 1) + Ch * G) * U := by
    have hsm : ∀ l i, X.alg.Smooth (fun p => X.J A (fi l) p * X.J A (fi i) p *
        X.hess ha (ψ := φ i) (F.van l) p.1) := fun l i =>
      X.alg.smooth_mul (X.alg.smooth_mul (hsY l) (hsY i)) (X.hess_smooth ha ha1 (F.van l) (F.van i))
    have e1 : ∑ l, ∑ i, ∫ p, X.J A (fi l) p * X.J A (fi i) p * X.hess ha (ψ := φ i) (F.van l) p.1 ∂X.mu =
        ∫ p, ∑ l, ∑ i, X.J A (fi l) p * X.J A (fi i) p * X.hess ha (ψ := φ i) (F.van l) p.1 ∂X.mu := by
      rw [X.alg.integral_sum' _ fun l _ => X.alg.smooth_sum _ fun i _ => hsm l i]
      exact Finset.sum_congr rfl fun l _ => (X.alg.integral_sum' _ fun i _ => hsm l i).symm
    rw [e1, ← hUint, ← integral_const_mul]
    refine integral_mono (X.alg.smooth_integrable (X.alg.smooth_sum _ fun l _ => X.alg.smooth_sum _
      fun i _ => hsm l i)) ((X.alg.smooth_integrable (X.alg.smooth_sum _ fun i _ =>
        X.smooth_sq (hsY i))).const_mul _) fun p => ?_
    refine (hh X F ha ha1 (fun i => X.J A (fi i) p) p.1).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have := mul_le_mul_of_nonneg_left g1 hCh.le
    linarith
  -- the noise part and the commutator
  have T3 : ∑ l, ∑ i, ((∫ p, X.J A (fi l) p * X.J A (fi i) p *
        X.noiseErr ha (F.van l) a (tbCd X.S (φ i)) p ∂X.mu) +
        ∫ p, X.J A (fi l) p * (X.alg.D (X.dir ha (F.van i)) (X.alg.D (X.dir ha (F.van l)) (X.J A (fi i))) p -
        X.alg.D (X.dir ha (F.van l)) (X.alg.D (X.dir ha (F.van i)) (X.J A (fi i))) p) ∂X.mu) ≤
      2 * Cn * G * (1 + U) := by
    rw [X.noise_add_commutator ha F.van A fi]
    have hsj := fun i => X.smooth_of_ring (X.j_smooth A (fi i))
    have hsT : X.alg.Smooth (fun p : X.Om => ∑ l, ∑ i, X.j A (fi i) p.1 *
        ∑ k, X.gJ A (fi l) k p.1 * X.WE (X.dir ha (F.van l)) a (tbCd X.S (φ i)) k p.1) :=
      X.alg.smooth_sum _ fun l _ => X.alg.smooth_sum _ fun i _ => X.alg.smooth_mul (hsj i)
        (X.alg.smooth_sum _ fun k _ => X.alg.smooth_mul (X.smooth_of_ring (X.gJ_smooth A (fi l) k))
          (X.smooth_of_ring (X.WE_smooth _ a _ k)))
    have hpt : ∀ p : X.Om, ∑ l, ∑ i, X.j A (fi i) p.1 *
        ∑ k, X.gJ A (fi l) k p.1 * X.WE (X.dir ha (F.van l)) a (tbCd X.S (φ i)) k p.1 ≤
        Cn * G * (1 + ∑ i, X.j A (fi i) p.1 ^ 2) := by
      intro p
      refine (hn X F ha ha1 hA hV hf (fun i => X.j A (fi i) p.1) p.1).trans ?_
      have hen := en_nonneg fun i => X.j A (fi i) p.1
      have hen2 := en_sq fun i => X.j A (fi i) p.1
      rw [← hen2]
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hCn.le) (by nlinarith) hen (by positivity)
      exact g2
    have hsj2 : X.alg.Smooth (fun p : X.Om => ∑ i, X.j A (fi i) p.1 ^ 2) :=
      X.alg.smooth_sum _ fun i _ => X.smooth_sq (hsj i)
    have h1 : ∫ p : X.Om, ∑ l, ∑ i, X.j A (fi i) p.1 *
        ∑ k, X.gJ A (fi l) k p.1 * X.WE (X.dir ha (F.van l)) a (tbCd X.S (φ i)) k p.1 ∂X.mu ≤
        Cn * G * (1 + U) := by
      refine (integral_mono (X.alg.smooth_integrable hsT) (X.alg.smooth_integrable
        (X.alg.smooth_smul (Cn * G) (X.alg.smooth_add (X.alg.smooth_const 1) hsj2))) hpt).trans ?_
      have h2 : ∫ p : X.Om, Cn * G * (1 + ∑ i, X.j A (fi i) p.1 ^ 2) ∂X.mu =
          Cn * G * (1 + ∫ p : X.Om, ∑ i, X.j A (fi i) p.1 ^ 2 ∂X.mu) := by
        rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) (X.alg.smooth_integrable hsj2),
          integral_const, probReal_univ, one_smul]
      refine h2.le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h3 : ∫ p : X.Om, ∑ i, X.j A (fi i) p.1 ^ 2 ∂X.mu ≤ U := by
        rw [X.alg.integral_sum' _ fun i _ => X.smooth_sq (hsj i), hU]
        refine Finset.sum_le_sum fun i _ => ?_
        have := X.integral_const_sq_le (X.j_smooth A (fi i)) (X.gJ_smooth A (fi i))
        rwa [← X.J_eq_aff] at this
      linarith
    calc _ ≤ 2 * (Cn * G * (1 + U)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = _ := by ring
  -- the crossed term
  set X2 : ℝ := ∑ l, ∑ i, ∫ p, X.J (matAd A a) (fun μ x z => f μ x z * φ i x z * φ l x z) p ^ 2 ∂X.mu
    with hX2
  have hAd := X.ad_mem hA ha
  have hsD : ∀ l i, X.alg.Smooth (X.alg.D (X.dir ha (F.van l)) (X.J A (fi i))) := fun l i =>
    X.alg.smooth_D _ (hsY i)
  have T2 : ∑ l, ∑ i, ∫ p, X.alg.D (X.dir ha (F.van i)) (X.J A (fi l)) p *
        X.alg.D (X.dir ha (F.van l)) (X.J A (fi i)) p ∂X.mu ≤ 2 * X2 + 8 * Cr * G := by
    have e1 : ∀ l i, ∫ p, X.alg.D (X.dir ha (F.van i)) (X.J A (fi l)) p *
        X.alg.D (X.dir ha (F.van l)) (X.J A (fi i)) p ∂X.mu ≤
        1 / 2 * (∫ p, X.alg.D (X.dir ha (F.van i)) (X.J A (fi l)) p ^ 2 ∂X.mu) +
          1 / 2 * ∫ p, X.alg.D (X.dir ha (F.van l)) (X.J A (fi i)) p ^ 2 ∂X.mu := by
      intro l i
      have i1 := X.alg.smooth_integrable (X.smooth_sq (hsD i l))
      have i2 := X.alg.smooth_integrable (X.smooth_sq (hsD l i))
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (i1.const_mul (1 / 2)) (i2.const_mul (1 / 2))]
      refine integral_mono (X.alg.smooth_integrable (X.alg.smooth_mul (hsD i l) (hsD l i)))
        ((i1.const_mul (1 / 2)).add (i2.const_mul (1 / 2))) fun p => ?_
      change _ ≤ 1 / 2 * _ + 1 / 2 * _
      nlinarith [sq_nonneg (X.alg.D (X.dir ha (F.van i)) (X.J A (fi l)) p -
        X.alg.D (X.dir ha (F.van l)) (X.J A (fi i)) p)]
    have e2 : ∑ l, ∑ i, ∫ p, X.alg.D (X.dir ha (F.van i)) (X.J A (fi l)) p *
        X.alg.D (X.dir ha (F.van l)) (X.J A (fi i)) p ∂X.mu ≤
        ∑ l, ∑ i, ∫ p, X.alg.D (X.dir ha (F.van l)) (X.J A (fi i)) p ^ 2 ∂X.mu := by
      refine (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ => e1 l i).trans ?_
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have e3 : ∑ l, ∑ i, ∫ p, X.alg.D (X.dir ha (F.van i)) (X.J A (fi l)) p ^ 2 ∂X.mu =
          ∑ l, ∑ i, ∫ p, X.alg.D (X.dir ha (F.van l)) (X.J A (fi i)) p ^ 2 ∂X.mu := Finset.sum_comm
      rw [e3]; linarith
    have e4 : ∀ l i, ∫ p, X.alg.D (X.dir ha (F.van l)) (X.J A (fi i)) p ^ 2 ∂X.mu ≤
        2 * (∫ p, X.J (matAd A a) (fun μ x z => f μ x z * φ i x z * φ l x z) p ^ 2 ∂X.mu) +
          2 * ∫ p, (X.ringErr ha (F.van l) A (fi i) p.1 + X.noiseErr ha (F.van l) A (fi i) p) ^ 2 ∂X.mu := by
      intro l i
      have i1 := X.alg.smooth_integrable (X.smooth_sq (X.J_smooth (matAd A a)
        (fun μ x z => f μ x z * φ i x z * φ l x z)))
      have i2 := X.alg.smooth_integrable (X.smooth_sq (X.alg.smooth_add
        (X.ringErr_smooth ha (F.van l) hA (fi i)) (X.noiseErr_smooth ha (F.van l) A (fi i))))
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
      refine integral_mono (X.alg.smooth_integrable (X.smooth_sq (hsD l i)))
        ((i1.const_mul 2).add (i2.const_mul 2)) fun p => ?_
      change _ ≤ 2 * _ + 2 * _
      rw [X.D_J_orth ha (F.van l) hA haA (fi i) p]
      nlinarith [sq_nonneg (X.J (matAd A a) (fun μ x z => f μ x z * φ i x z * φ l x z) p -
        (X.ringErr ha (F.van l) A (fi i) p.1 + X.noiseErr ha (F.van l) A (fi i) p))]
    have e5 : ∀ i, ∑ l, ∫ p, (X.ringErr ha (F.van l) A (fi i) p.1 +
        X.noiseErr ha (F.van l) A (fi i) p) ^ 2 ∂X.mu ≤
        Cr * ((Cs * X.Q) ^ 6 * (κ * nrm A * (2 * (V * (Cs * s i)))) ^ 2) := by
      intro i
      have hs := F.s0 i
      have hb : X.CellBd (fi i) (fun _ => 2 * (V * (Cs * s i))) (fun _ => κ * (2 * (V * (Cs * s i)))) := by
        refine (hf.mul (F.val i)).mono (fun c => ?_) (fun c => ?_)
        · have : 0 ≤ V * (Cs * s i) := by positivity
          linarith
        · exact le_of_eq (by ring)
      exact hr X F ha ha1 hA (by positivity) hb
    have e6 : ∑ l, ∑ i, ∫ p, (X.ringErr ha (F.van l) A (fi i) p.1 +
        X.noiseErr ha (F.van l) A (fi i) p) ^ 2 ∂X.mu ≤ 4 * Cr * G := by
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun i _ => e5 i).trans ?_
      have e7 : ∑ i, Cr * ((Cs * X.Q) ^ 6 * (κ * nrm A * (2 * (V * (Cs * s i)))) ^ 2) =
          4 * Cr * (Cs ^ 8 * X.Q ^ 6 * κ ^ 2 * (nrm A * V) ^ 2) * ∑ i, s i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e7]
      refine (mul_le_mul_of_nonneg_left F.sum_sq (by positivity)).trans ?_
      calc _ = 4 * Cr * (Cs ^ 9 * X.Q ^ 6 * (X.h + 1) * κ ^ 2 * (nrm A * V) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left g3 (by positivity)
    refine e2.trans ((Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ => e4 l i).trans ?_)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hfin : (2 * Cs ^ 2 * (X.h + 1) + Ch * G) * U + (2 * X2 + 8 * Cr * G) + 2 * Cn * G * (1 + U) ≤
      (2 * Cs ^ 2 * (X.h + 1) + (Ch + 2 * Cn + 8 * Cr) * G) * U + 2 * X2 + (Ch + 2 * Cn + 8 * Cr) * G := by
    have a1 : 0 ≤ Cr * G * U := by positivity
    have a2 : 0 ≤ Ch * G := by positivity
    nlinarith
  have hall := add_le_add (add_le_add T1 T2) T3
  exact hall.trans hfin

/-- The duality step. -/
theorem duality_le (hM : IsSimpleNonAbelianModel M) (hLiu : LiuMomentBound) :
    ∃ Cr : ℝ, 0 < Cr ∧ ∀ (X : TBCell M) {ι : Type} [Fintype ι] {φ : ι → ℝ → ℝ → ℝ} {s : ι → ℝ}
      {κ Cs : ℝ} (F : X.Fam φ s κ Cs) {a B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
      (ha : a ∈ X.lie) (_ : nrm a = 1) (_ : B ∈ X.lie) (_ : frobInner a B = 0)
      {f : Fin 2 → ℝ → ℝ → ℝ} {V : ℝ}, 0 ≤ V → X.CellBd f (fun _ => V) (fun _ => κ * V) →
      ∀ lam : ℝ, 0 < lam →
        ∑ i, ∫ p, X.J (matAd B a) (fun μ x z => f μ x z * φ i x z) p ^ 2 ∂X.mu ≤
          lam * (∫ p, X.J B f p ^ 2 ∂X.mu) +
            lam⁻¹ * (∫ p, (∑ i, X.alg.adj (X.dir ha (F.van i))
              (X.J (matAd B a) (fun μ x z => f μ x z * φ i x z)) p) ^ 2 ∂X.mu) +
            Cr * X.errG κ Cs V B := by
  obtain ⟨Cr, hCr, hr⟩ := row_bound hM hLiu
  refine ⟨Cr, hCr, fun X ι _ φ s κ Cs F a B ha ha1 hB haB f V hV hf lam hlam => ?_⟩
  have hκ0 := F.κ0
  have hCs : 0 < Cs := lt_of_lt_of_le one_pos F.Cs1
  have hQ := X.Q_pos
  have hh0 := X.hh
  have hnB := nrm_nonneg B
  set Y : ι → X.Om → ℝ := fun i => X.J (matAd B a) (fun μ x z => f μ x z * φ i x z) with hY
  set E : ι → X.Om → ℝ := fun i p => X.ringErr ha (F.van i) B f p.1 + X.noiseErr ha (F.van i) B f p with hE
  have hsY : ∀ i, X.alg.Smooth (Y i) := fun i => X.J_smooth _ _
  have hsE : ∀ i, X.alg.Smooth (E i) := fun i =>
    X.alg.smooth_add (X.ringErr_smooth ha (F.van i) hB f) (X.noiseErr_smooth ha (F.van i) B f)
  have hsF := X.J_smooth B f
  set D : X.Om → ℝ := fun p => ∑ i, X.alg.adj (X.dir ha (F.van i)) (Y i) p with hD
  have hsD : X.alg.Smooth D := X.alg.smooth_sum _ fun i _ => X.alg.smooth_adj _ (hsY i)
  have hrow := hr X F ha ha1 hB hV hf
  change ∑ i, ∫ p, E i p ^ 2 ∂X.mu ≤ _ at hrow
  have hdual := X.alg.integral_mul_sum_adj (fun i => X.dir ha (F.van i)) hsY hsF
  have h1 : ∀ i, 1 / 2 * (∫ p, Y i p ^ 2 ∂X.mu) - 1 / 2 * (∫ p, E i p ^ 2 ∂X.mu) ≤
      ∫ p, X.alg.D (X.dir ha (F.van i)) (X.J B f) p * Y i p ∂X.mu := by
    intro i
    have i1 := X.alg.smooth_integrable (X.smooth_sq (hsY i))
    have i2 := X.alg.smooth_integrable (X.smooth_sq (hsE i))
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (i1.const_mul (1 / 2)) (i2.const_mul (1 / 2))]
    refine integral_mono ((i1.const_mul (1 / 2)).sub (i2.const_mul (1 / 2)))
      (X.alg.smooth_integrable (X.alg.smooth_mul (X.alg.smooth_D _ hsF) (hsY i))) fun p => ?_
    change 1 / 2 * _ - 1 / 2 * _ ≤ _
    dsimp only
    rw [X.D_J_orth ha (F.van i) hB haB f p]
    change _ ≤ (Y i p + E i p) * Y i p
    nlinarith [sq_nonneg (Y i p + E i p)]
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) => h1 i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hdual] at h2
  have h3 : ∫ p, X.J B f p * D p ∂X.mu ≤
      1 / 2 * (lam * ∫ p, X.J B f p ^ 2 ∂X.mu) + 1 / 2 * (lam⁻¹ * ∫ p, D p ^ 2 ∂X.mu) := by
    have i1 := X.alg.smooth_integrable (X.smooth_sq hsF)
    have i2 := X.alg.smooth_integrable (X.smooth_sq hsD)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((i1.const_mul lam).const_mul (1 / 2)) ((i2.const_mul lam⁻¹).const_mul (1 / 2))]
    refine integral_mono (X.alg.smooth_integrable (X.alg.smooth_mul hsF hsD))
      (((i1.const_mul lam).const_mul (1 / 2)).add ((i2.const_mul lam⁻¹).const_mul (1 / 2))) fun p => ?_
    change _ ≤ 1 / 2 * (lam * _) + 1 / 2 * (lam⁻¹ * _)
    have e1 : 1 / 2 * (lam * X.J B f p ^ 2) + 1 / 2 * (lam⁻¹ * D p ^ 2) - X.J B f p * D p =
        1 / 2 * lam⁻¹ * (lam * X.J B f p - D p) ^ 2 := by field_simp; ring
    have e2 : 0 ≤ 1 / 2 * lam⁻¹ * (lam * X.J B f p - D p) ^ 2 := by positivity
    linarith
  have h4 : Cr * ((Cs * X.Q) ^ 6 * (κ * nrm B * V) ^ 2) ≤ Cr * X.errG κ Cs V B := by
    refine mul_le_mul_of_nonneg_left ?_ hCr.le
    unfold errG
    have hCQ : 1 ≤ Cs * X.Q := one_le_mul_of_one_le_of_one_le F.Cs1 X.Q_facts.1
    have p1 : (Cs * X.Q) ^ 6 ≤ (Cs * X.Q) ^ 9 := pow_le_pow_right₀ hCQ (by norm_num)
    have p2 : (κ * nrm B * V) ^ 2 ≤ (X.h + 1) * κ * (1 + nrm B * V) ^ 2 := by
      have t0 : 0 ≤ nrm B * V := by positivity
      have t1 : (nrm B * V) ^ 2 ≤ (1 + nrm B * V) ^ 2 := by nlinarith
      have t2 : κ ^ 2 ≤ (X.h + 1) * κ := by nlinarith [F.κ1]
      calc _ = κ ^ 2 * (nrm B * V) ^ 2 := by ring
        _ ≤ _ := mul_le_mul t2 t1 (sq_nonneg _) (by positivity)
    calc _ ≤ (Cs * X.Q) ^ 9 * ((X.h + 1) * κ * (1 + nrm B * V) ^ 2) :=
          mul_le_mul p1 p2 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  change ∑ i, ∫ p, Y i p ^ 2 ∂X.mu ≤ lam * _ + lam⁻¹ * (∫ p, D p ^ 2 ∂X.mu) + _
  linarith

end TBCell

end PCMMassGap
