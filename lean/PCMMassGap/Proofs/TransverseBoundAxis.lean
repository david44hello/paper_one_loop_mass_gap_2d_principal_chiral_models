-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.TransverseBoundConv

/-!
# The bound for one axis, summed over the colours

For a basis element `T b` as axis, the closing inequality is summed over all colours `[T α, T b]`.
The crossed term contains `[[T α, T b], T b]`, which is a combination of the same colours with bounded
coefficients, so the sum closes on itself. This replaces the pairing of the two colours of an
eigenplane in TeX lines 312 to 350 and needs no spectral decomposition.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

namespace TBCell

variable {M : PCMGroupRep} (X : TBCell M)

/-- Expansion of an element of the Lie algebra in the basis. -/
lemma expand {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hA : A ∈ X.lie) :
    A = ∑ b : Fin M.dim, ((frobInner (X.T b) A : ℝ) : ℂ) • X.T b := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨a, rfl⟩
    symm; rw [Finset.sum_eq_single a]
    · simp [X.horth a a]
    · intro b _ hba; simp [X.horth b a, hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · symm; refine Finset.sum_eq_zero fun a _ => ?_
    have hz : frobInner (X.T a) 0 = 0 := by unfold frobInner; simp
    simp [hz]
  · intro Y Z _ _ hY hZ
    have hadd : ∀ b, frobInner (X.T b) (Y + Z) = frobInner (X.T b) Y + frobInner (X.T b) Z := by
      intro b; unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    simp_rw [hadd]
    push_cast
    simp_rw [add_smul, Finset.sum_add_distrib]
    rw [← hY, ← hZ]
  · intro r Y _ hY
    have hsm : ∀ b, frobInner (X.T b) (r • Y) = r * frobInner (X.T b) Y := by
      intro b
      have : r • Y = ((r : ℝ) : ℂ) • Y := rfl
      rw [this]; unfold frobInner
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    simp_rw [hsm]
    push_cast
    simp_rw [mul_smul, ← Finset.smul_sum]
    rw [← hY]; rfl

omit X in
lemma matAd_sum_smul_left {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (Y : ι → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (Z : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    matAd (∑ i ∈ s, ((d i : ℝ) : ℂ) • Y i) Z = ∑ i ∈ s, ((d i : ℝ) : ℂ) • matAd (Y i) Z := by
  unfold matAd
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- The second moment for a combination of colours. -/
lemma integral_J_comb_sq_le {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (Y : ι → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (g : Fin 2 → ℝ → ℝ → ℝ) :
    ∫ p, X.J (∑ i ∈ s, ((d i : ℝ) : ℂ) • Y i) g p ^ 2 ∂X.mu ≤
      (∑ i ∈ s, d i ^ 2) * ∑ i ∈ s, ∫ p, X.J (Y i) g p ^ 2 ∂X.mu := by
  have hsm : ∀ i ∈ s, X.alg.Smooth (fun p => X.J (Y i) g p ^ 2) := fun i _ =>
    X.smooth_sq (X.J_smooth _ _)
  rw [← X.alg.integral_sum' s hsm, ← integral_const_mul]
  refine integral_mono (X.int_J_sq _ _) ((X.alg.smooth_integrable (X.alg.smooth_sum _ hsm)).const_mul _)
    fun p => ?_
  change X.J _ g p ^ 2 ≤ _
  rw [X.J_color_sum]
  exact Finset.sum_mul_sq_le_sq_mul_sq s d fun i => X.J (Y i) g p

lemma nrm_T (a : Fin M.dim) : nrm (X.T a) = 1 := by
  unfold nrm frobNormSq; rw [X.horth a a]; simp

/-- The bound for one axis: the colours `[T α, T b]` together. -/
theorem axis_bound (hM : IsSimpleNonAbelianModel M) (hLiu : LiuMomentBound) :
    ∃ Ca Cz : ℝ, 0 < Ca ∧ 0 < Cz ∧ ∀ (X : TBCell M) {m : ℕ} {Mc H K κ : ℝ} (_ : X.Par m Mc H K κ)
      (b : Fin M.dim) {η : ℝ → ℝ → ℝ} (_ : X.Vanish η) {V : ℝ} (_ : 0 ≤ V) (_ : V ≤ 40)
      (_ : X.CellBd (tbCd X.S η) (fun _ => V) (fun _ => κ * V))
      (_ : ∀ μ x y, |tbCd X.S η μ x y| ≤ V)
      (_ : Cz * (X.Q ^ 9 * (X.h + 1) * κ) ≤ 1)
      (_ : 72 * K ^ 2 * Real.exp (-(K / H)) *
        (640 * (X.h + 1) * X.Q ^ 2 * (X.S : ℝ) ^ 2 * 80 ^ 2) ≤ 1),
        ∑ α : Fin M.dim, ∑ i : Idx K, ∫ p, X.J (matAd (X.T α) (X.T b))
          (fun μ x z => tbCd X.S η μ x z * phi m Mc H K i x z) p ^ 2 ∂X.mu ≤ Ca * (X.h + 1) ^ 2 := by
  obtain ⟨Cd, hCd, hdiv⟩ := div_sq_le hM hLiu
  obtain ⟨Cr, hCr, hdual⟩ := duality_le hM hLiu
  obtain ⟨Cg, hCg, hgrad⟩ := grad_sq_le hM hLiu
  set d : ℝ := (M.dim : ℝ) with hd
  have hd1 : 1 ≤ d := by rw [hd]; exact_mod_cast M.dim_pos
  set c9 : ℝ := 200 ^ 9 * 81 ^ 2 with hc9
  set C5 : ℝ := 80001 + 24576 * d with hC5
  refine ⟨19200 * d * C5 + 4 * d, c9 * (Cd + Cr) + Cg, by positivity, by positivity,
    fun X m Mc H K κ P b η hη V hV hV40 hc hVb hz1 hz2 => ?_⟩
  have F := X.fam_phi P
  have hκ0 := P.κ0
  have hκ1 := P.κ1
  have hh := X.hh
  have hQ := X.Q_pos
  have hQ1 := X.Q_facts.1
  have hTb := X.T_mem b
  have hnb := X.nrm_T b
  set f : Fin 2 → ℝ → ℝ → ℝ := tbCd X.S η with hf
  set g : ℝ := X.Q ^ 9 * (X.h + 1) * κ with hg
  have hg0 : 0 ≤ g := by positivity
  -- smallness of the errors
  have hG : ∀ B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, nrm B ≤ 2 → X.errG κ 200 V B ≤ c9 * g := by
    intro B hB
    have hB0 := nrm_nonneg B
    unfold errG
    have h1 : (1 + nrm B * V) ^ 2 ≤ 81 ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have := mul_le_mul hB hV40 hV (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    calc _ ≤ (200 * X.Q) ^ 9 * (X.h + 1) * κ * 81 ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = c9 * g := by rw [hc9, hg]; ring
  have hc90 : 0 ≤ c9 * g := by positivity
  have hsmall : Cd * (c9 * g) ≤ 1 ∧ Cr * (c9 * g) ≤ 1 ∧ Cg * g ≤ 1 := by
    have e : (c9 * (Cd + Cr) + Cg) * g = Cd * (c9 * g) + Cr * (c9 * g) + Cg * g := by ring
    rw [e] at hz1
    have a1 : 0 ≤ Cd * (c9 * g) := by positivity
    have a2 : 0 ≤ Cr * (c9 * g) := by positivity
    have a3 : 0 ≤ Cg * g := by positivity
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨z1, z2, z3⟩ := hsmall
  -- the quantities
  let A : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun α => matAd (X.T α) (X.T b)
  have hA : ∀ α, A α ∈ X.lie := fun α => X.ad_mem (X.T_mem α) hTb
  have hnA : ∀ α, nrm (A α) ≤ 2 := fun α => by
    have := nrm_ad_le (X.T α) (X.T b)
    rw [X.nrm_T, X.nrm_T] at this; linarith
  let U : Fin M.dim → ℝ := fun α => ∑ i : Idx K, ∫ p, X.J (A α)
    (fun μ x z => f μ x z * phi m Mc H K i x z) p ^ 2 ∂X.mu
  let Y : Fin M.dim → ℝ := fun α => ∑ l : Idx K, ∑ i : Idx K, ∫ p, X.J (A α)
    (fun μ x z => f μ x z * phi m Mc H K i x z * phi m Mc H K l x z) p ^ 2 ∂X.mu
  let X2 : Fin M.dim → ℝ := fun α => ∑ l : Idx K, ∑ i : Idx K, ∫ p, X.J (matAd (A α) (X.T b))
    (fun μ x z => f μ x z * phi m Mc H K i x z * phi m Mc H K l x z) p ^ 2 ∂X.mu
  have hU0 : ∀ α, 0 ≤ U α := fun α => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hY0 : ∀ α, 0 ≤ Y α := fun α => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hX20 : ∀ α, 0 ≤ X2 α := fun α => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  change ∑ α, U α ≤ _
  -- the crossed term
  have hYle : ∀ α, Y α ≤ 3072 * (X.h + 1) * (U α + 1) := by
    intro α
    refine (X.crossed_le P (hA α) hVb).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine add_le_add le_rfl (le_trans ?_ hz2)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine pow_le_pow_left₀ (mul_nonneg (nrm_nonneg _) hV) ?_ 2
    have := mul_le_mul (hnA α) hV40 hV (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hX2le : ∀ α, X2 α ≤ 4 * ∑ γ, Y γ := by
    intro α
    have hexp : matAd (A α) (X.T b) = ∑ γ, ((frobInner (X.T γ) (A α) : ℝ) : ℂ) • A γ := by
      conv_lhs => rw [X.expand (hA α)]
      exact matAd_sum_smul_left _ _ _ _
    have hsq : ∑ γ, frobInner (X.T γ) (A α) ^ 2 ≤ 4 := by
      rw [frobNormSq_eq_sum_frobInner_sq M X.T X.hskew X.horth (A α) (hA α), ← nrm_sq]
      have := pow_le_pow_left₀ (nrm_nonneg _) (hnA α) 2
      linarith
    have h1 : ∀ l i : Idx K, ∫ p, X.J (matAd (A α) (X.T b))
        (fun μ x z => f μ x z * phi m Mc H K i x z * phi m Mc H K l x z) p ^ 2 ∂X.mu ≤
        4 * ∑ γ, ∫ p, X.J (A γ)
          (fun μ x z => f μ x z * phi m Mc H K i x z * phi m Mc H K l x z) p ^ 2 ∂X.mu := by
      intro l i
      rw [hexp]
      exact (X.integral_J_comb_sq_le _ _ _ _).trans (mul_le_mul_of_nonneg_right hsq
        (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))
    refine (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ => h1 l i).trans (le_of_eq ?_)
    simp_rw [← Finset.mul_sum]
    congr 1
    dsimp only [Y]
    rw [Finset.sum_comm]
    have h2 : ∀ i : Idx K, ∑ l : Idx K, ∑ γ, ∫ p, X.J (A γ)
        (fun μ x z => f μ x z * phi m Mc H K i x z * phi m Mc H K l x z) p ^ 2 ∂X.mu =
        ∑ γ, ∑ l : Idx K, ∫ p, X.J (A γ)
          (fun μ x z => f μ x z * phi m Mc H K i x z * phi m Mc H K l x z) p ^ 2 ∂X.mu :=
      fun i => Finset.sum_comm
    simp_rw [h2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun γ _ => Finset.sum_comm
  -- the gradient bound
  have hF2 : ∀ α, ∫ p, X.J (X.T α) f p ^ 2 ∂X.mu ≤ 4800 * (X.h + 1) := by
    intro α
    refine (hgrad X (X.T_mem α) hη hκ0 hκ1 hV hc).trans ?_
    rw [X.nrm_T, one_mul]
    have h1 : X.Q ^ 3 * κ ≤ g := by
      have q : X.Q ^ 3 ≤ X.Q ^ 9 := X.Q_pow_le (by norm_num)
      calc X.Q ^ 3 * κ = X.Q ^ 3 * 1 * κ := by ring
        _ ≤ X.Q ^ 9 * (X.h + 1) * κ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul q (by linarith) zero_le_one (by positivity)) hκ0
    have h2 : Cg * (X.Q ^ 3 * κ) ≤ 1 := (mul_le_mul_of_nonneg_left h1 hCg.le).trans z3
    have h3 : V ^ 2 ≤ 1600 := by nlinarith
    calc _ ≤ 1600 * (3 * (X.h + 1)) := mul_le_mul h3 (by linarith) (by positivity) (by norm_num)
      _ = _ := by ring
  -- one colour
  set lam : ℝ := 2 * C5 * (X.h + 1) with hlam
  have hlam0 : 0 < lam := by positivity
  have hone : ∀ α, U α ≤ lam * (4800 * (X.h + 1)) +
      lam⁻¹ * (80001 * (X.h + 1) * U α + 2 * X2 α + 1) + 1 := by
    intro α
    by_cases hαb : α = b
    · have hz : A α = 0 := by dsimp only [A]; rw [hαb]; exact matAd_self' _
      have hU : U α = 0 := by
        dsimp only [U]
        rw [hz]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [X.J_zero]
      rw [hU]
      have := hX20 α
      positivity
    · have horth : frobInner (X.T b) (X.T α) = 0 := by rw [X.horth]; simp [Ne.symm hαb]
      have h1 := hdual X F hTb hnb (X.T_mem α) horth hV hc lam hlam0
      have horth2 : frobInner (X.T b) (A α) = 0 := by
        dsimp only [A]
        rw [frobInner_matAd_skew_adj _ _ _ (X.hskew b) (X.hskew b), matAd_self']
        simp [frobInner]
      have h2 := hdiv X F hTb hnb (hA α) horth2 hV hc
      have e1 := (mul_le_mul_of_nonneg_left (hG (X.T α) (by rw [X.nrm_T]; norm_num)) hCr.le).trans z2
      have e2 := (mul_le_mul_of_nonneg_left (hG (A α) (hnA α)) hCd.le).trans z1
      change U α ≤ _ at h1
      have h3 : (2 * (200 : ℝ) ^ 2 * (X.h + 1) + Cd * X.errG κ 200 V (A α)) * U α ≤
          80001 * (X.h + 1) * U α := mul_le_mul_of_nonneg_right (by linarith) (hU0 α)
      have h4 : ∫ p, (∑ i, X.alg.adj (X.dir hTb (F.van i)) (X.J (matAd (X.T α) (X.T b))
          (fun μ x z => f μ x z * phi m Mc H K i x z)) p) ^ 2 ∂X.mu ≤
          80001 * (X.h + 1) * U α + 2 * X2 α + 1 := by
        refine h2.trans ?_
        change (2 * (200 : ℝ) ^ 2 * (X.h + 1) + Cd * X.errG κ 200 V (A α)) * U α + 2 * X2 α +
          Cd * X.errG κ 200 V (A α) ≤ _
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hlam0.le)
      have h6 := mul_le_mul_of_nonneg_left (hF2 α) hlam0.le
      linarith
  -- sum over the colours
  set US : ℝ := ∑ α, U α with hUS
  have hUS0 : 0 ≤ US := Finset.sum_nonneg fun α _ => hU0 α
  have hcard : ∀ r : ℝ, ∑ _α : Fin M.dim, r = d * r := fun r => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hYS : ∑ γ, Y γ ≤ 3072 * (X.h + 1) * (US + d) := by
    refine (Finset.sum_le_sum fun γ _ => hYle γ).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hcard 1, mul_one]
  have hXS : ∑ α, X2 α ≤ d * (4 * (3072 * (X.h + 1) * (US + d))) := by
    refine (Finset.sum_le_sum fun α _ => hX2le α).trans ?_
    rw [hcard]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYS (by norm_num)) (by linarith)
  have hsum : US ≤ d * (lam * (4800 * (X.h + 1))) +
      lam⁻¹ * (80001 * (X.h + 1) * US + 2 * ∑ α, X2 α + d * 1) + d * 1 := by
    refine (Finset.sum_le_sum fun α _ => hone α).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcard]
    rw [hUS]
  have hbr : 80001 * (X.h + 1) * US + 2 * ∑ α, X2 α + d * 1 ≤ lam * (US / 2 + d) := by
    have e1 : 80001 * (X.h + 1) * US + 2 * (d * (4 * (3072 * (X.h + 1) * (US + d)))) + d * 1 =
        C5 * (X.h + 1) * US + 24576 * d * d * (X.h + 1) + d := by rw [hC5]; ring
    have e2 : lam * (US / 2 + d) = C5 * (X.h + 1) * US + 2 * C5 * (X.h + 1) * d := by rw [hlam]; ring
    have e3 : 24576 * d * d * (X.h + 1) + d ≤ 2 * C5 * (X.h + 1) * d := by
      rw [hC5]
      have hdh : 0 ≤ d * X.h := by positivity
      have hddh : 0 ≤ d * d * X.h := by positivity
      nlinarith
    linarith
  have hbr2 := mul_le_mul_of_nonneg_left hbr (inv_nonneg.mpr hlam0.le)
  rw [← mul_assoc lam⁻¹ lam, inv_mul_cancel₀ hlam0.ne', one_mul] at hbr2
  have hlast : US ≤ 2 * (d * (lam * (4800 * (X.h + 1)))) + 4 * d := by linarith
  refine hlast.trans ?_
  have e1 : 2 * (d * (lam * (4800 * (X.h + 1)))) = 19200 * d * C5 * (X.h + 1) ^ 2 := by rw [hlam]; ring
  rw [e1, add_mul]
  have e2 : 4 * d ≤ 4 * d * (X.h + 1) ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
  linarith

end TBCell

end PCMMassGap
