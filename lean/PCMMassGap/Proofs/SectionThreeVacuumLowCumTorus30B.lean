-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExp30B
import Mathlib

/-!
# Section 3, the vacuum part: `lowAnchor` on a torus

* `vacl_lowAnchor`: on every large torus `lowAnchor` is the sum of the marked connected sums over unions in the ball.
* `vacl_count`: the number of terms, with the weights of the logarithm, is a fixed power of `R'`.
* `vacl_open`: the domain of the normalized angles is open.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical Filter

set_option linter.unusedSectionVars false

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : VacData M σ}

/-- The ball around the anchor `0`, placed on the torus. -/
noncomputable def vaclBall (𝒟 : VacData M σ) (m : ℕ) : Finset (TorusSite m) := 𝒟.ball.image (torMap (0 : TorusSite m))

/-- Unions through the anchor `0` inside the ball. -/
noncomputable def vaclUnions (𝒟 : VacData M σ) (m : ℕ) [NeZero m] : Finset (Finset (TorusSite m)) :=
  Finset.univ.filter fun Y => (0 : TorusSite m) ∈ Y ∧ Y ⊆ vaclBall 𝒟 m

/-- Sites near the anchor are placements of a ball of `ℤ²`. -/
lemma vacl_mem_image {m : ℕ} [NeZero m] {O : TorusSite m} {n : ℕ} (h : torusSiteDist m 0 O ≤ n) :
    ∃ x ∈ latticeBall n, torMap (0 : TorusSite m) x = O := by
  obtain ⟨x, hx, hd⟩ := exists_torMap_eq (0 : TorusSite m) O
  refine ⟨x, ?_, hx⟩
  rw [Extract.mem_ball]
  have h7 : Extract.len x = latDistNat x (0, 0) := by unfold Extract.len latDistNat; rw [sub_zero, sub_zero]
  rw [h7, hd]; exact h

lemma vacl_mem_ball {m : ℕ} [NeZero m] {O : TorusSite m} (h : torusSiteDist m 0 O ≤ 64 * 𝒟.R') : O ∈ vaclBall 𝒟 m :=
  Finset.mem_image.mpr (vacl_mem_image h)

/-- The anchors that the connected expectations with at most four factors reach. -/
lemma vacl_mem_near {m : ℕ} [NeZero m] {O : TorusSite m} (h : torusSiteDist m 0 O ≤ 6 * 𝒟.R') : O ∈ 𝒟.nearTor m := by
  obtain ⟨x, hx, hO⟩ := vacl_mem_image (n := 8 * 𝒟.R') (h.trans (Nat.mul_le_mul_right _ (by norm_num)))
  refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
  rw [← hO]; unfold torMap; rw [zero_add]

/-- Marked connected sums at the anchor `0` live on unions in the ball, for all functions. -/
lemma vacl_mark_support {m : ℕ} [NeZero m] (hm : 4 ≤ m) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {w : StepModel.VacIdx m 𝒟.L → Ω → ℝ} {Y : Finset (TorusSite m)}
    (h : markLow (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') μ w (fun i => StepModel.vacAnchor m i = 0) Y ≠ 0) :
    Y ∈ vaclUnions 𝒟 m := by
  have ho : (0 : TorusSite m) ∈ Y := by
    by_contra h1
    exact h (markLow_eq_zero fun i hi ho => h1 (ho ▸ hi (anchor_mem_supp i)))
  have h2 : ∃ u, famLow (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') μ w u Y ≠ 0 := by
    by_contra h1; push Not at h1; exact h (markLow_eq_zero_of h1)
  obtain ⟨u, hu⟩ := h2
  obtain ⟨s, hs, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have h4 := record_of_clusG le_rfl (fun n r => ursOf_ne_zero_of_logCoef)
    (fun X s => TorusRecord m 𝒟.R' X s) (fun X Y s s' h1 h2 p hp hp' => h1.union h2 hp hp') (fun X s h5 => by
      obtain ⟨A, hA, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h5
      exact (famsOf_shape (L := 𝒟.L) hm (A := A) (by exact hA)).2.2.2) h3
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, fun y hy => vacl_mem_ball ?_⟩
  have h5 := h4.dist_le ho hy
  have h6 : s ≤ 4 := by have := Finset.mem_range.mp hs; omega
  have h8 : 16 * 𝒟.R' * s ≤ 16 * 𝒟.R' * 4 := Nat.mul_le_mul_left _ h6
  omega

lemma vacl_mark_sum {m : ℕ} [NeZero m] (hm : 4 ≤ m) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (w : StepModel.VacIdx m 𝒟.L → Ω → ℝ) :
    ∑ Y : Finset (TorusSite m), markLow (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') μ w
        (fun i => StepModel.vacAnchor m i = 0) Y =
      ∑ Y ∈ vaclUnions 𝒟 m, markLow (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') μ w
        (fun i => StepModel.vacAnchor m i = 0) Y := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun Y _ hY => ?_
  by_contra h
  exact hY (vacl_mark_support hm h)

/-- **`lowAnchor` on a torus.** -/
theorem vacl_lowAnchor (hF : 𝒟.LetterFacts) {m : ℕ} [NeZero m] (hm : 2 ^ 20 * (𝒟.R' + 1) ≤ m)
    (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) : 𝒟.lowAnchor (𝒟.expCfg 𝒟.g (𝒟.extBall y)) =
      ∑ Y ∈ vaclUnions 𝒟 m, markLow (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') (𝒟.model.law m)
        (𝒟.cutV m (𝒟.torV m y)) (fun i => StepModel.vacAnchor m i = 0) Y := by
  obtain ⟨pm, hpm⟩ := hF.plane
  have hfit := VacData.ball_fits (𝒟 := 𝒟) hm
  have h1 := VacData.sum_lowAt (𝒟 := 𝒟) hm (𝒟.torV m y) 0 fun _ => 1
  simp only [one_mul] at h1
  rw [VacData.lowAnchor_eq hpm, ← vacl_mark_sum (by omega)]
  refine Eq.trans ?_ (h1.symm.trans (Finset.sum_congr rfl fun Y _ => VacData.lowAt_eq m _ 0 Y))
  refine Finset.sum_congr rfl fun X hX => ?_
  have hX' := hfit.mono (Finset.mem_powerset.mp hX)
  rw [VacData.lowAt_image hpm hX'.large hX'.small]
  refine VacData.latMark_local hpm X _ _ fun x hx => ?_
  change expG M 𝒟.T (fun a => 𝒟.g * 𝒟.extBall y x a) =
    expG M 𝒟.T fun a => 𝒟.g * 𝒟.extBall y (cellLift (torMap (0 : TorusSite m) x)) a
  rw [hX'.cell hx]

/-- **The number of terms.** -/
theorem vacl_count (G_kp : KoteckyPreissFacts) (hR : 1 ≤ 𝒟.R') {m : ℕ} [NeZero m] :
    ∑ Y ∈ vaclUnions 𝒟 m, ∑ s ∈ Finset.range 5,
        clusG 1 absCoef (famMaj (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') 1) Y s ≤
      (81 * Real.exp 3 * (Fintype.card (LocIdx 𝒟.L) + 1)) ^ 4 * (𝒟.R' : ℝ) ^ 16 := by
  set supp := StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' with hsupp
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = (2 * 𝒟.R' + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (2 * 𝒟.R' + 1) ^ 2 * Fintype.card (LocIdx 𝒟.L) + 1 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (1 + 1 + 1) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by norm_num)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (hK ▸ Nat.one_le_pow _ _ (by omega) : 1 ≤ K)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = K * N * E := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by
    rw [hb]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK1 hN1) hE1
  have hb0 : 0 < b := by linarith
  have hKb : (K : ℝ) * (N * (b⁻¹ * E)) = 1 := by rw [hb]; field_simp
  have hν : 0 ≤ (N : ℝ) * (b⁻¹ * E) := by positivity
  have hν1 : (N : ℝ) * (b⁻¹ * E) ≤ 1 := by
    rw [← hKb]; exact le_mul_of_one_le_left hν hK1
  have hhit : PolyHit (1 + 1) (N * (b⁻¹ * E)) (famMaj supp b⁻¹) := by
    have h1 := fam_hit supp (K := K) (N := N) (β := b⁻¹) (A := 1 + 1) (fun i => ?_) (fun x => ?_) (by positivity)
      (by rw [← hE]; exact hKb.le)
    · rw [← hE] at h1; exact h1
    · rw [hK]; exact letterSupp_card i
    · rw [hN]; exact (card_hit_le 𝒟.R' x).trans (Nat.le_succ _)
  have hF0 : ∀ X s, 0 ≤ famMaj supp b⁻¹ X s := fun X s => mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hok : PolyOk (K : ℝ) (famMaj supp b⁻¹) := by
    intro X s h
    have h1 : (famsOf supp s X).card ≠ 0 := by exact_mod_cast left_ne_zero_of_mul h
    obtain ⟨A, hA⟩ := Finset.card_ne_zero.mp h1
    obtain ⟨h2, ⟨i, hi⟩, -, h4⟩ := mem_famsOf.mp hA
    refine ⟨⟨_, h4 ▸ Finset.mem_biUnion.mpr ⟨i, hi, anchor_mem_supp i⟩⟩, h2 ▸ Finset.card_pos.mpr ⟨i, hi⟩, ?_⟩
    have h5 : X.card ≤ s * K := by
      rw [← h4, ← h2, hK]
      exact Finset.card_biUnion_le_card_mul _ _ _ fun i _ => letterSupp_card i
    have h6 : (X.card : ℝ) ≤ ((s * K : ℕ) : ℝ) := by exact_mod_cast h5
    push_cast at h6; linarith
  have hclus := clus_hit G_kp (B := 1) (by linarith : (0 : ℝ) < K) hν hKb.le hF0 hok hhit
    (0 : TorusSite m) (vaclUnions 𝒟 m ×ˢ Finset.range 5)
  have hfil : (vaclUnions 𝒟 m ×ˢ Finset.range 5).filter (fun p : Finset (TorusSite m) × ℕ => (0 : TorusSite m) ∈ p.1) =
      vaclUnions 𝒟 m ×ˢ Finset.range 5 := Finset.filter_true_of_mem fun p hp =>
    (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2.1
  rw [hfil, Finset.sum_product] at hclus
  -- the weights
  have hscale : ∀ Y s, s ∈ Finset.range 5 → clusG 1 absCoef (famMaj supp 1) Y s ≤
      b ^ 4 * (Real.exp (1 * s) * clusG 1 absCoef (famMaj supp b⁻¹) Y s) := by
    intro Y s hs
    have h1 : clusG 1 absCoef (famMaj supp 1) Y s = b ^ s * clusG 1 absCoef (famMaj supp b⁻¹) Y s := by
      unfold clusG
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      have h2 : ∀ i, famMaj supp 1 (γ i).1 (γ i).2 = b ^ (γ i).2 * famMaj supp b⁻¹ (γ i).1 (γ i).2 := fun i => by
        unfold famMaj
        rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hb0.ne']
      rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        (mem_clusIdx.mp hγ).2]
      ring
    have h3 : 0 ≤ clusG 1 absCoef (famMaj supp b⁻¹) Y s := clusG_nonneg hF0 Y s
    have h4 : b ^ s ≤ b ^ 4 := pow_le_pow_right₀ hb1 (by have := Finset.mem_range.mp hs; omega)
    have h5 : (1 : ℝ) ≤ Real.exp (1 * s) := Real.one_le_exp (by positivity)
    rw [h1]
    exact mul_le_mul h4 (le_mul_of_one_le_left h3 h5) h3 (by positivity)
  have h1 : ∑ Y ∈ vaclUnions 𝒟 m, ∑ s ∈ Finset.range 5, clusG 1 absCoef (famMaj supp 1) Y s ≤ b ^ 4 * 1 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hclus.trans hν1) (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun Y _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s hs => hscale Y s hs
  refine h1.trans ?_
  rw [mul_one]
  have hR1 : (1 : ℝ) ≤ 𝒟.R' := by exact_mod_cast hR
  have hKR : (K : ℝ) ≤ 9 * (𝒟.R' : ℝ) ^ 2 := by
    rw [hK]; push_cast
    calc (2 * (𝒟.R' : ℝ) + 1) ^ 2 ≤ (3 * (𝒟.R' : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = _ := by ring
  have hNR : (N : ℝ) ≤ 9 * (𝒟.R' : ℝ) ^ 2 * (Fintype.card (LocIdx 𝒟.L) + 1) := by
    have h2 : (N : ℝ) = K * Fintype.card (LocIdx 𝒟.L) + 1 := by rw [hN, hK]; push_cast; ring
    rw [h2]
    have h3 : (0 : ℝ) ≤ Fintype.card (LocIdx 𝒟.L) := Nat.cast_nonneg _
    have h4 : (1 : ℝ) ≤ 9 * (𝒟.R' : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hKR h3]
  have hbR : b ≤ 81 * Real.exp 3 * (Fintype.card (LocIdx 𝒟.L) + 1) * (𝒟.R' : ℝ) ^ 4 := by
    have hE3 : E = Real.exp 3 := by rw [hE]; norm_num
    rw [hb, hE3]
    calc (K : ℝ) * N * Real.exp 3 ≤ 9 * (𝒟.R' : ℝ) ^ 2 * (9 * (𝒟.R' : ℝ) ^ 2 * (Fintype.card (LocIdx 𝒟.L) + 1)) *
          Real.exp 3 := by gcongr
      _ = _ := by ring
  calc b ^ 4 ≤ (81 * Real.exp 3 * (Fintype.card (LocIdx 𝒟.L) + 1) * (𝒟.R' : ℝ) ^ 4) ^ 4 :=
        pow_le_pow_left₀ hb0.le hbR 4
    _ = _ := by rw [mul_pow _ ((𝒟.R' : ℝ) ^ 4), ← pow_mul]

/-- The domain of the normalized angles is open. -/
theorem vacl_open (𝒟 : VacData M σ) : IsOpen 𝒟.jetDom := by
  have h1 : 𝒟.jetDom = {y | ‖y‖ < 𝒟.jetRad} ∩ ⋂ e : 𝒟.ball ×ˢ (Finset.univ : Finset Bool),
      {y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ | ∀ h2 : latBondTip e.1 ∈ 𝒟.ball,
        ‖y ⟨e.1.1, (Finset.mem_product.mp e.2).1⟩ - y ⟨latBondTip e.1, h2⟩‖ < Real.sqrt 𝒟.R' * 𝒟.pn} := by
    ext y
    simp only [VacData.jetDom, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    refine and_congr Iff.rfl ⟨fun h e h2 => h e.1 _ h2, fun h e h1 h2 => ?_⟩
    exact h ⟨e, Finset.mem_product.mpr ⟨h1, Finset.mem_univ _⟩⟩ h2
  rw [h1]
  refine (isOpen_lt continuous_norm continuous_const).inter (isOpen_iInter_of_finite fun e => ?_)
  by_cases h2 : latBondTip e.1 ∈ 𝒟.ball
  · have h3 : {y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ | ∀ h2 : latBondTip e.1 ∈ 𝒟.ball,
        ‖y ⟨e.1.1, (Finset.mem_product.mp e.2).1⟩ - y ⟨latBondTip e.1, h2⟩‖ < Real.sqrt 𝒟.R' * 𝒟.pn} =
        {y | ‖y ⟨e.1.1, (Finset.mem_product.mp e.2).1⟩ - y ⟨latBondTip e.1, h2⟩‖ < Real.sqrt 𝒟.R' * 𝒟.pn} := by
      ext y; exact ⟨fun h => h h2, fun h _ => h⟩
    rw [h3]
    have h4 : Continuous fun y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ =>
        y ⟨e.1.1, (Finset.mem_product.mp e.2).1⟩ - y ⟨latBondTip e.1, h2⟩ := by fun_prop
    exact isOpen_lt h4.norm continuous_const
  · have h3 : {y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ | ∀ h2 : latBondTip e.1 ∈ 𝒟.ball,
        ‖y ⟨e.1.1, (Finset.mem_product.mp e.2).1⟩ - y ⟨latBondTip e.1, h2⟩‖ < Real.sqrt 𝒟.R' * 𝒟.pn} = Set.univ :=
      Set.eq_univ_of_forall fun y h => absurd h h2
    rw [h3]; exact isOpen_univ

end PCMMassGap
