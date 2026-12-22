-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededBase30B
import Mathlib

/-!
# Section 3, families with seeds: the core factor unfolded

* `see_core_tests`: the core factor vanishes unless the closed tests hold.
* `see_core_le_exp`: all profiles lie between zero and one, so the core is at most its exponential.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- The part of the exponent of the core that the reserve controls. -/
noncomputable def seeEnergy (τ : ℝ) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (q : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) : ℝ :=
  𝒟.b * (𝒟.model.assignedRows m 𝒟.d0 𝒟.t τ 𝒟.R V q tag Pt - 𝒟.model.selectedSquares m 𝒟.R V ξ Pt Pt)

/-- The list terms of the core. -/
noncomputable def seeLists (Pt : Finset (Seed m 𝒟.L)) (q : TorusConfig M (m * 𝒟.L)) : ℝ :=
  ∑ x : TorusSite (m * 𝒟.L), if 𝒟.near m Pt 14 {x} then
    listsAt 𝒟.T 𝒟.lists 𝒟.b (ballMask M 𝒟.t 𝒟.R (anchoredCfg q x)) (anchoredCfg q x) else 0

/-- Normalization of the frozen sites and leading change of the determinant. -/
noncomputable def seeNorm (Pt : Finset (Seed m 𝒟.L)) : ℝ :=
  ((𝒟.chart.c₀ * (2 * Real.pi / 𝒟.b) ^ ((M.dim : ℝ) / 2)) ^ (𝒟.hole m Pt).card)⁻¹ *
    Real.exp ((M.dim : ℝ) / 2 * ∑ x, (𝒟.detLead m Pt x - 𝒟.detLead m ∅ x))

end GasData

/-! ### 1. The profiles -/

lemma seeh_edge_one {t r : ℝ} (ht : 0 < t) (hr0 : 0 ≤ r) (hr : r < t / 4) : edgeProf t r = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : r ^ 2 / t ^ 2 ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [le_div_iff₀ (by norm_num)]; linarith

lemma seeh_edge_le {t r : ℝ} (ht : 0 < t) (hne : edgeProf t r ≠ 0) : r ≤ t / 2 := by
  by_contra hr
  push Not at hr
  refine hne (Real.smoothTransition.zero_of_nonpos ?_)
  have h1 : 1 / 4 ≤ r ^ 2 / t ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)

lemma seeh_obs_one {W t r : ℝ} (ht : 0 < W * t) (hr0 : 0 ≤ r) (hr : r < W * t) : obsProf W t r = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : r ^ 2 / (W * t) ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [le_div_iff₀ (by norm_num)]; linarith

lemma seeh_obs_le {W t r : ℝ} (ht : 0 < W * t) (hne : obsProf W t r ≠ 0) : r ≤ 2 * W * t := by
  by_contra hr
  push Not at hr
  refine hne (Real.smoothTransition.zero_of_nonpos ?_)
  have h1 : 4 ≤ r ^ 2 / (W * t) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)

lemma seeh_angle_le {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {ξ : Fin d → ℝ} (hne : StepModel.angleCut ρ ξ ≠ 0) :
    ∑ a, ξ a ^ 2 ≤ 2 * ρ ^ 2 := by
  by_contra hr
  push Not at hr
  refine hne (Real.smoothTransition.zero_of_nonpos ?_)
  have h1 : 2 ≤ (∑ a, ξ a ^ 2) / ρ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; exact hr.le
  linarith

/-- A product of numbers between zero and one. -/
lemma seeh_prod_unit {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    obtain ⟨h1, h2⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨h3, h4⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact ⟨mul_nonneg h1 h3, (mul_le_of_le_one_left h3 h2).trans h4⟩

/-- The alignment profile lies between zero and one. -/
lemma GasData.seeh_attach_unit {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]
    (Pt : Finset (Seed m 𝒟.L)) (ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) (B : Finset (TorusSite (m * 𝒟.L))) :
    0 ≤ 𝒟.attach m Pt ξ B ∧ 𝒟.attach m Pt ξ B ≤ 1 :=
  seeh_prod_unit _ _ fun _ _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The input cutoff is positive. -/
lemma seeh_t_pos {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (h : SeeReg K 𝒟) : 0 < 𝒟.t := by
  have h1 : 0 < 𝒟.p := lt_of_lt_of_le (pow_pos (by linarith [h.ell_ge]) _) h.p_lo
  rw [h.t_eq]; exact mul_pos (Real.exp_pos _) h1

lemma seeh_b_pos {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (h : SeeReg K 𝒟) : 0 < 𝒟.b := by
  have h1 := h.b_lo
  rw [h.H_eq] at h1
  linarith [Real.exp_pos 𝒟.ell]

lemma seeh_R_pos {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (h : SeeReg K 𝒟) : (0 : ℝ) < 𝒟.R :=
  lt_of_lt_of_le (pow_pos (by linarith [h.ell_ge]) _) h.R_lo

/-! ### 2. The core -/

/-- The core factor vanishes unless the closed tests hold. -/
lemma see_core_tests {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (h : SeeReg K 𝒟) (m : ℕ) [NeZero m]
    {τ : ℝ} {Pt : Finset (Seed m 𝒟.L)} {cb : Finset (TorusBond (m * 𝒟.L))} {V : TorusConfig M m}
    {u : TorusConfig M (m * 𝒟.L)} {tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L} {Z : GasData.Field M m 𝒟.L}
    (hV : 𝒟.SeeOutOk m τ Pt V) (hne : 𝒟.coreVal m τ Pt cb V u tag Z ≠ 0) :
    𝒟.SeeCoreTests m τ Pt V (𝒟.spins m Pt V u Z) tag (𝒟.ang m Pt V u Z) := by
  have ht := seeh_t_pos h
  have hWt : 0 < 𝒟.W * 𝒟.t := mul_pos (by linarith [h.W_ge]) ht
  have hRt : 0 < 𝒟.R * 𝒟.t := mul_pos (seeh_R_pos h) ht
  unfold GasData.coreVal at hne
  dsimp only at hne
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
  have hC := right_ne_zero_of_mul h1
  have hA := left_ne_zero_of_mul (left_ne_zero_of_mul h1)
  have hB := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
  have hA' := Finset.prod_ne_zero_iff.1 hA
  have hB' := Finset.prod_ne_zero_iff.1 hB
  have hC' := Finset.prod_ne_zero_iff.1 hC
  refine ⟨⟨fun e he => ?_, fun Y hY => ?_, hV.1, fun s hs hn => ?_⟩, fun x hx hxh => ?_⟩
  · have h2 := hA' e (Finset.mem_univ e)
    have he' : 𝒟.inSeed m Pt e := he
    rw [ite_eq_left he'] at h2
    by_contra hlt
    push Not at hlt
    refine left_ne_zero_of_mul h2 ?_
    have h3 : edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) (𝒟.spins m Pt V u Z) e) = 1 :=
      seeh_edge_one ht (Real.sqrt_nonneg _) hlt
    rw [h3, sub_self]
  · have h2 := hB' Y (Finset.mem_univ Y)
    rw [ite_eq_left hY] at h2
    by_contra hlt
    push Not at hlt
    refine h2 ?_
    have h3 : obsProf 𝒟.W 𝒟.t (M.chordDist (V Y) (𝒟.model.obsCenter m (𝒟.spins m Pt V u Z) tag Y)) = 1 :=
      seeh_obs_one hWt (Real.sqrt_nonneg _) hlt
    rw [h3, sub_self]
  · rcases s with e | Y | e
    · have h2 := hA' e (Finset.mem_univ e)
      have he' : ¬𝒟.inSeed m Pt e := hs
      have hn' : 𝒟.near m Pt 14 (seedSites m 𝒟.L (.inl e)) := hn
      rw [ite_eq_right he', ite_eq_left hn'] at h2
      exact seeh_edge_le ht h2
    · have h2 := hB' Y (Finset.mem_univ Y)
      have hn' : 𝒟.near m Pt 14 (blockSites m 𝒟.L Y) := hn
      rw [ite_eq_right hs, ite_eq_left hn'] at h2
      exact seeh_obs_le hWt h2
    · exact hV.2 e hs hn
  · exact seeh_angle_le hRt
      (hC' x (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩, hxh⟩))

/-- Three profiles, a positive normalization and an exponential. -/
lemma seeh_core_arith {A B C N D E E' : ℝ} (hA : 0 ≤ A ∧ A ≤ 1) (hB : 0 ≤ B ∧ B ≤ 1) (hC : 0 ≤ C ∧ C ≤ 1)
    (hN : 0 < N * D) (hE : 0 ≤ E) (hE' : E ≤ E') : |A * B * C * N * D * E| ≤ N * D * E' := by
  have h1 : 0 ≤ A * B * C := mul_nonneg (mul_nonneg hA.1 hB.1) hC.1
  have h2 : A * B * C ≤ 1 := (mul_le_of_le_one_left hC.1 ((mul_le_of_le_one_left hB.1 hA.2).trans hB.2)).trans hC.2
  have h3 : 0 ≤ N * D * E := mul_nonneg hN.le hE
  rw [show A * B * C * N * D * E = A * B * C * (N * D * E) by ring, abs_of_nonneg (mul_nonneg h1 h3)]
  exact (mul_le_of_le_one_left h3 h2).trans (mul_le_mul_of_nonneg_left hE' hN.le)

/-- The core factor is at most its exponential. -/
lemma see_core_le_exp {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (h : SeeReg K 𝒟) (m : ℕ) [NeZero m]
    {τ : ℝ} {Pt : Finset (Seed m 𝒟.L)} {cb : Finset (TorusBond (m * 𝒟.L))} {V : TorusConfig M m}
    {u : TorusConfig M (m * 𝒟.L)} {tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L} {Z : GasData.Field M m 𝒟.L}
    (hN : 0 < 𝒟.seeNorm m Pt) :
    |𝒟.coreVal m τ Pt cb V u tag Z| ≤ 𝒟.seeNorm m Pt * Real.exp (-(𝒟.seeEnergy m τ Pt V (𝒟.spins m Pt V u Z) tag
      (𝒟.ang m Pt V u Z) + 𝒟.seeLists m Pt (𝒟.spins m Pt V u Z))) := by
  have hb := seeh_b_pos h
  have hT : ∀ x : ℝ, 0 ≤ Real.smoothTransition x ∧ Real.smoothTransition x ≤ 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  unfold GasData.coreVal
  dsimp only
  refine seeh_core_arith (seeh_prod_unit _ _ fun e _ => ?_) (seeh_prod_unit _ _ fun Y _ => ?_)
    (𝒟.seeh_attach_unit m Pt _ _) hN (Real.exp_pos _).le (Real.exp_le_exp.2 (neg_le_neg ?_))
  · have h1 : ∀ r, 0 ≤ edgeProf 𝒟.t r ∧ edgeProf 𝒟.t r ≤ 1 := fun r => hT _
    split_ifs
    · rw [mul_one]
      exact ⟨by linarith [(h1 (torusBondChord M (m * 𝒟.L) (𝒟.spins m Pt V u Z) e)).2],
        by linarith [(h1 (torusBondChord M (m * 𝒟.L) (𝒟.spins m Pt V u Z) e)).1]⟩
    · rw [mul_zero]; exact ⟨le_rfl, zero_le_one⟩
    · exact h1 _
    · exact ⟨zero_le_one, le_rfl⟩
  · have h1 : ∀ r, 0 ≤ obsProf 𝒟.W 𝒟.t r ∧ obsProf 𝒟.W 𝒟.t r ≤ 1 := fun r => hT _
    split_ifs
    · exact ⟨by linarith [(h1 (M.chordDist (V Y) (𝒟.model.obsCenter m (𝒟.spins m Pt V u Z) tag Y))).2],
        by linarith [(h1 (M.chordDist (V Y) (𝒟.model.obsCenter m (𝒟.spins m Pt V u Z) tag Y))).1]⟩
    · exact h1 _
    · exact ⟨zero_le_one, le_rfl⟩
  · have h1 : 0 ≤ 𝒟.b / 2 * (∑ i : GasData.Row m 𝒟.L, if 𝒟.near m Pt 8 (GasData.rowCell i) then
        ∑ a, 𝒟.statRow m Pt V u i a ^ 2 else 0) := by
      refine mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => ?_)
      split_ifs
      · exact Finset.sum_nonneg fun a _ => sq_nonneg _
      · exact le_rfl
    unfold GasData.seeEnergy GasData.seeLists
    linarith

end PCMMassGap
