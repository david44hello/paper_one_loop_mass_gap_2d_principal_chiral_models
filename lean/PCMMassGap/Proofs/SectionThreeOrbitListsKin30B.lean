-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitListsList30B
import Mathlib

/-!
# Section 3, the canonical orbit: order two of the kinetic energy

`lst_rep_kin`: the kinetic energy at the anchor `0` is a polynomial of degree two, bounded in the pair norm uniformly in the depth.
`lst_inv_kin`: it is invariant. `lst_rep_kFam`: the coefficients of the anchored logarithm.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β : ℝ}

/-! ### 1. The coefficients of the anchored logarithm -/

lemma lst_mem_degs {k n : ℕ} (h1 : n ≤ k + 2) (h2 : n % 2 = k % 2) :
    n ∈ (Finset.range (k + 3)).filter fun n => n % 2 = k % 2 :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2⟩

/-- **The coefficients of the anchored logarithm** are polynomials of this kind, uniformly in the depth. -/
theorem lst_rep_kFam (H : StepCtx M T L fam spec τ) {B : ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρτ : 192 * ρ < τ) :
    ∃ B' : ℝ, 0 ≤ B' ∧ ∀ (s : DI M L σ β) (V : Fin 4 → Fam (Leg M.dim)) (r : ℝ), VertexOrders M T fam spec s τ B r V →
      ∀ k, LstRep ((Finset.range (k + 3)).filter fun n => n % 2 = k % 2) s.A ρ B'
        (fun Y => ((kFam L (planeCov fam s.h) V k).ev Y).1) fun Y => ((kFam L (planeCov fam s.h) V k).ev Y).2 := by
  obtain ⟨B', hB', h⟩ := exists_kFam_norm (σ := σ) (β := β) H (B := B) hρ hρτ
  refine ⟨B', hB', fun s V r hV k => ⟨kFam L (planeCov fam s.h) V k, ?_, fun i hi => ?_, fun Y _ => rfl⟩⟩
  · exact h s V hV.norm (fun j i => by have := (hV.len j i).1; omega) k
  · obtain ⟨h1, h2⟩ := kFam_length (planeCov fam s.h) hV.len k i hi
    exact lst_mem_degs h1 h2

/-! ### 2. The kinetic energy as a polynomial -/

/-- One row of the kinetic energy at two consecutive depths. -/
noncomputable def lst_row (M : PCMGroupRep) {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (g : Fin 8)
    (e : Fin 4) (a : Fin M.dim) : Fam (CLeg M.dim) :=
  ⟨LatticeSite, fun y => (fam.X_ker h (e, 0) y, fam.X_ker (h + 1) (e, 0) y), fun y => [(tC g y, a)]⟩

lemma lst_row_norm (H : StepCtx M T L fam spec τ) {h : ℕ} {A : ℝ} (hA : 0 ≤ A) (hh : A * (L : ℝ) ^ (-(h : ℤ)) ≤ 1)
    (g : Fin 8) (e : Fin 4) (a : Fin M.dim) :
    (lst_row M fam h g e a).NormLe A (cwt τ) (2 * rowConst fam.m_op fam.C_M + rowConst fam.m_op fam.C_hist) := fun S => by
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) (X_pair_sum H h hA hh e 0 S)
  refine mul_le_mul_of_nonneg_left ?_ (pairNorm_nonneg hA _)
  change mprod (cwt τ) [((tC g y, a) : CLeg M.dim)] ≤ _
  rw [mprod_cons, mprod_nil, mul_one]
  unfold cwt
  have h1 : latDist 0 (tC g y) = latDist 0 y := by
    have := latDist_tC g 0 y; rwa [tC_zero] at this
  rw [h1]
  exact le_self_pow₀ (Real.one_le_exp (mul_nonneg H.τ_pos.le (latDist_nonneg_oc _ _))) (by norm_num)

omit [NeZero L] in
lemma lst_row_summable (h : ℕ) (g : Fin 8) (e : Fin 4) (a : Fin M.dim) {Y : CLeg M.dim → ℝ}
    (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) : Summable fun y => fam.X_ker h (e, 0) y * Y (tC g y, a) := by
  obtain ⟨R, hR⟩ := hY
  refine Summable.of_norm_bounded ((X_row_summable fam h e 0).mul_right R) fun y => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hR _) (abs_nonneg _)

omit [NeZero L] in
lemma lst_row_hasSum (h : ℕ) (g : Fin 8) (e : Fin 4) (a : Fin M.dim) {Y : CLeg M.dim → ℝ}
    (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) : HasSum ((lst_row M fam h g e a).term Y)
      (∑' y, fam.X_ker h (e, 0) y * Y (tC g y, a), ∑' y, fam.X_ker (h + 1) (e, 0) y * Y (tC g y, a)) := by
  have h1 := (lst_row_summable (fam := fam) h g e a hY).hasSum.prodMk (lst_row_summable (fam := fam) (h + 1) g e a hY).hasSum
  have h2 : (fun y => ((fam.X_ker h (e, 0) y * Y (tC g y, a), fam.X_ker (h + 1) (e, 0) y * Y (tC g y, a)) : RPair)) =
      (lst_row M fam h g e a).term Y := by
    funext y
    change _ = mprod Y [((tC g y, a) : CLeg M.dim)] • ((fam.X_ker h (e, 0) y, fam.X_ker (h + 1) (e, 0) y) : RPair)
    rw [mprod_cons, mprod_nil, mul_one]
    ext
    · exact mul_comm _ _
    · exact mul_comm _ _
  rwa [h2] at h1

/-- **The kinetic energy** as a polynomial, uniformly in the depth and in the pair norm. -/
theorem lst_rep_kin (H : StepCtx M T L fam spec τ) : ∃ B' : ℝ, 0 ≤ B' ∧ ∀ (h : ℕ) (A : ℝ), 0 ≤ A →
    A * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 → LstRep {2} A τ B' (lst_kin M fam h) (lst_kin M fam (h + 1)) := by
  set K : ℝ := 2 * rowConst fam.m_op fam.C_M + rowConst fam.m_op fam.C_hist with hK
  refine ⟨Fintype.card (Fin 8 × Fin 4 × Fin M.dim) * (1 / 16 * (K * K)),
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (mul_self_nonneg K)), fun h A hA hh => ?_⟩
  have hw : ∀ y : CLeg M.dim, 0 ≤ cwt τ y := fun y => (cwt_pos τ y).le
  let G : Fin 8 × Fin 4 × Fin M.dim → Fam (CLeg M.dim) := fun i =>
    ((lst_row M fam h i.1 i.2.1 i.2.2).mul (lst_row M fam h i.1 i.2.1 i.2.2)).smul (1 / 16, 1 / 16)
  refine ⟨Fam.sigma G, Fam.sigma_normLe_fin hA hw fun i => ?_, fun i _ => Finset.mem_singleton.mpr rfl, fun Y hY => ?_⟩
  · have h1 := lst_row_norm (M := M) H hA hh i.1 i.2.1 i.2.2
    exact Fam.smul_normLe hA hw (by rw [pairNorm_diag, abs_of_pos (by norm_num)]) (Fam.mul_normLe hA hw h1 h1)
  · have hs : ∀ i : Fin 8 × Fin 4 × Fin M.dim, Summable fun y => ‖(lst_row M fam h i.1 i.2.1 i.2.2).term Y y‖ := fun i =>
      (lst_row_hasSum (fam := fam) h i.1 i.2.1 i.2.2 hY.1).summable.norm
    have hms : ∀ i : Fin 8 × Fin 4 × Fin M.dim,
        Summable (((lst_row M fam h i.1 i.2.1 i.2.2).mul (lst_row M fam h i.1 i.2.1 i.2.2)).term Y) := fun i => by
      refine (summable_mul_of_summable_norm (hs i) (hs i)).congr fun p => ?_
      change (mprod Y [((tC i.1 p.1, i.2.2) : CLeg M.dim)] • _) * (mprod Y [((tC i.1 p.2, i.2.2) : CLeg M.dim)] • _) =
        mprod Y ([((tC i.1 p.1, i.2.2) : CLeg M.dim)] ++ [((tC i.1 p.2, i.2.2) : CLeg M.dim)]) • _
      rw [mprod_append, smul_mul_smul_comm]; rfl
    have hGs : ∀ i, Summable ((G i).term Y) := fun i => by
      refine ((hms i).mul_left ((1 / 16, 1 / 16) : RPair)).congr fun p => ?_
      unfold Fam.term
      simp only [G, Fam.smul, mul_smul_comm]
    rw [(Fam.sigma_ev_sum hGs).1]
    have hG : ∀ i : Fin 8 × Fin 4 × Fin M.dim, (G i).ev Y =
        ((1 / 2 : ℝ) * (StepModel.rowWeight * ∑' y, fam.X_ker h (i.2.1, 0) y * Y (tC i.1 y, i.2.2)) ^ 2,
          (1 / 2 : ℝ) * (StepModel.rowWeight * ∑' y, fam.X_ker (h + 1) (i.2.1, 0) y * Y (tC i.1 y, i.2.2)) ^ 2) := fun i => by
      have h2 := (lst_row_hasSum (fam := fam) h i.1 i.2.1 i.2.2 hY.1).tsum_eq
      change (lst_row M fam h i.1 i.2.1 i.2.2).ev Y = _ at h2
      rw [Fam.smul_ev _ _ _ (hms i), Fam.mul_ev (hs i) (hs i), h2]
      have h3 : ∀ x : ℝ, 1 / 16 * (x * x) = 1 / 2 * (StepModel.rowWeight * x) ^ 2 := fun x => by
        rw [mul_pow, sq StepModel.rowWeight, rowWeight_sq]; ring
      exact Prod.ext (h3 _) (h3 _)
    have hkin : ∀ h' : ℕ, lst_kin M fam h' Y = ∑ i : Fin 8 × Fin 4 × Fin M.dim,
        (1 / 2 : ℝ) * (StepModel.rowWeight * ∑' y, fam.X_ker h' (i.2.1, 0) y * Y (tC i.1 y, i.2.2)) ^ 2 := fun h' => by
      unfold lst_kin
      rw [← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Fintype.sum_prod_type]
    rw [hkin h, hkin (h + 1), Finset.sum_congr rfl fun i _ => hG i]
    exact Prod.ext Prod.fst_sum Prod.snd_sum

/-! ### 3. Invariance -/

lemma lst_sqMul_inj (g₀ : Fin 8) : Function.Injective (sqMul g₀) := by revert g₀; decide

omit [NeZero L] in
/-- The kinetic energy is invariant. -/
theorem lst_inv_kin (hT : IsLieFrame M T) (h : ℕ) : LstInv T (lst_kin M fam h) := by
  refine ⟨fun u Y hY => ?_, fun g₀ Y hY => ?_⟩
  · unfold lst_kin
    congr 1
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun e _ => ?_
    set v : Fin M.dim → ℝ := fun b => ∑' y, fam.X_ker h (e, 0) y * Y (tC g y, b) with hv
    have h1 : ∀ a, ∑' y, fam.X_ker h (e, 0) y * cAd T u Y (tC g y, a) = adAct T u v a := fun a => by
      rw [hv, adAct_tsum u _ fun b => lst_row_summable (fam := fam) h g e b hY.1]
      refine tsum_congr fun y => ?_
      change _ * ∑ b, adCoord M T u a b * Y (tC g y, b) = ∑ b, adCoord M T u a b * (_ * Y (tC g y, b))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [h1, mul_pow, ← Finset.mul_sum]
    congr 1
    have h2 := sum_adAct_mul hT u v v
    simp only [sq]
    exact h2
  · unfold lst_kin
    congr 1
    have h1 : ∀ g (y : LatticeSite) (a : Fin M.dim), cSq g₀ Y (tC g y, a) = Y (tC (sqMul g₀ g) y, a) := fun g y a => by
      unfold cSq
      rw [tC_mul]
    simp only [h1]
    exact (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (lst_sqMul_inj g₀))).sum_comp fun g =>
      ∑ e : Fin 4, ∑ a : Fin M.dim, (StepModel.rowWeight * ∑' y : LatticeSite, fam.X_ker h (e, 0) y * Y (tC g y, a)) ^ 2

end PCMMassGap
