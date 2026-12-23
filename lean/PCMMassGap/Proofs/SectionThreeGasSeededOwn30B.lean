-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededEnv30B
import Mathlib

/-!
# Section 3, families with seeds: derivatives of the chart default, of the linear term, of the determinant

Envelopes that are powers of `exp (-p)` or `exp (-R^{3/4})` may be lost completely in a letter that is differentiated. So a crude
bound of the derivatives is enough here, together with the size of the letter from `letter_envelope`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

/-! ### 1. Composition with a function that has bounded derivatives everywhere -/

/-- The value of the inner function plays no role if the outer function has bounded derivatives everywhere. -/
lemma SeeJet.comp_shift {r : ℕ} {F F₁ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] {G : F → F₁} (hG : ContDiff ℝ 8 G) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, ∀ j ≤ 8, ‖iteratedFDeriv ℝ j G x‖ ≤ C) {f : (Fin r → ℝ) → F} {a D : ℝ}
    (hf : SeeJet (fun θ => f θ - f 0) a D) (ha : 0 ≤ a) (hD : 0 ≤ D) :
    SeeJet (fun θ => G (f θ)) C (40320 * (1 + a) * D) := by
  have h1 := hf.comp_at (G := fun y => G (y + f 0)) ha hD (hG.comp (contDiff_id.add contDiff_const)).contDiffAt hC0
    fun j hj => by
      rw [iteratedFDeriv_comp_add_right]; exact hC _ j hj
  simpa using h1

/-- The cutoff of one angle has bounded derivatives everywhere. -/
lemma see_cut_global (d : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ContDiff ℝ 8 (StepModel.angleCut (d := d) 1) ∧
    ∀ ξ : Fin d → ℝ, ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (StepModel.angleCut (d := d) 1) ξ‖ ≤ C := by
  have hsm : ContDiff ℝ 8 (StepModel.angleCut (d := d) 1) := by
    unfold StepModel.angleCut
    refine Real.smoothTransition.contDiff.comp (contDiff_const.sub (ContDiff.div_const ?_ _))
    exact ContDiff.sum fun a _ => by fun_prop
  obtain ⟨C, hC0, hC⟩ := see_compact_bound isOpen_univ hsm.contDiffOn
    (isCompact_closedBall (0 : Fin d → ℝ) 2) (Set.subset_univ _)
  refine ⟨C + 1, by linarith, hsm, fun ξ j hj => ?_⟩
  by_cases hξ : ξ ∈ Metric.closedBall (0 : Fin d → ℝ) 2
  · linarith [hC ξ hξ j hj]
  · -- outside of the ball the cutoff is zero near the point
    have hopen : IsOpen (Metric.closedBall (0 : Fin d → ℝ) 2)ᶜ := Metric.isClosed_closedBall.isOpen_compl
    have h0 : StepModel.angleCut (d := d) 1 =ᶠ[𝓝 ξ] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hξ] with η hη
      have hη' : 2 < ‖η‖ := by simpa using hη
      obtain ⟨a, ha⟩ : ∃ a, 2 < |η a| := by
        by_contra hcon
        push Not at hcon
        exact absurd ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun a => by
          rw [Real.norm_eq_abs]; exact hcon a) (not_le.mpr hη')
      have h1 := Finset.single_le_sum (f := fun a => η a ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a)
      have h2 : 4 ≤ η a ^ 2 := by rw [← sq_abs]; nlinarith
      unfold StepModel.angleCut
      refine Real.smoothTransition.zero_of_nonpos ?_
      rw [one_pow, div_one]
      have h3 : η a ^ 2 ≤ ∑ a, η a ^ 2 := h1
      linarith
    rw [(h0.iteratedFDeriv ℝ j).eq_of_nhds]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simp; linarith
    · rw [iteratedFDeriv_const_of_ne hj1.ne']; simp; linarith

/-- Cutoffs at another scale. -/
lemma see_cut_scale {d : ℕ} {ρ : ℝ} (ξ : Fin d → ℝ) :
    StepModel.angleCut ρ ξ = StepModel.angleCut 1 (ρ⁻¹ • ξ) := by
  unfold StepModel.angleCut
  congr 2
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [one_pow, div_one, inv_pow, div_eq_inv_mul]

/-- Change of the size to a small number `a`: the rates pay `C / a`. -/
lemma SeeJet.pay {r : ℕ} {f : (Fin r → ℝ) → ℝ} {C D a q : ℝ} (h : SeeJet f C D) (h0 : |f 0| ≤ a)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hq1 : 1 ≤ q) (hq : C ≤ a * q) : SeeJet f a (q * D) := by
  refine h.resize (by rwa [Real.norm_eq_abs]) hC hD ?_ (le_mul_of_one_le_left hD hq1)
  calc C * D ≤ a * q * D := mul_le_mul_of_nonneg_right hq hD
    _ = _ := by ring

/-! ### 2. The rows at the prediction -/

section Stat

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (m : ℕ) [NeZero m]

/-- The rows at the prediction are the affine rows at the angles without the field. -/
lemma see_statRow_eq (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (i : GasData.Row m 𝒟.L) (a : Fin M.dim) : 𝒟.statRow m Pt V u i a =
      if 𝒟.selRow m Pt i then 𝒟.affRow m V i a + 𝒟.linRow m (𝒟.ang m Pt V u 0) i a else 0 := by
  unfold GasData.statRow
  split_ifs
  · rw [add_assoc]
    congr 1
    rw [exa_linRow_eq, exa_linRow_eq, exa_linRow_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_add]
    congr 1
    by_cases hx : x ∈ 𝒟.hole m Pt
    · have h1 : 𝒟.mean m Pt V u x a = 0 := by
        unfold GasData.mean
        rw [neg_eq_zero]
        refine Finset.sum_eq_zero fun y _ => ?_
        have h2 : 𝒟.winCov m Pt x y = 0 := by
          by_contra h3; exact (exa_winCov_supp 𝒟 m h3).2.1 hx
        rw [h2, zero_mul]
      unfold GasData.ang
      rw [h1, add_zero, ite_eq_left hx]
    · unfold GasData.ang GasData.holeAngle
      rw [ite_eq_right hx, ite_eq_right hx]
      simp
  · rfl

end Stat

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ)

include hM hT hd0 hd0_lt hσ in
/-- **The gradient of the rows at the prediction** has size `exp p` after multiplication by `√b`. -/
theorem see_grad_jet : GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ (X : Finset (TorusSite m)) (V : TorusConfig M m) (B : ℝ) (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ),
      𝒟.SeeMoveOk m X V B v → ∀ (Pt : Finset (Seed m 𝒟.L)) (u : TorusConfig M (m * 𝒟.L)) (x : TorusSite (m * 𝒟.L)),
      (∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 2 → Y ∈ X) → ∀ a,
      SeeJet (fun θ : Fin r → ℝ => Real.sqrt 𝒟.b * 𝒟.gradRow m (𝒟.statRow m Pt (moveCfg M 𝒟.T v θ V) u) x a)
        (Real.exp 𝒟.p) (Real.exp 𝒟.p * B) := by
  refine (((aff_along M hM T hT ch K hd0 hd0_lt hσ).and (ang_along M hM T hT ch K hd0 hd0_lt hσ)).and
    (((see_reg hT).and (see_exa_scales M hM T hT ch K)).and
      (see_const (fun 𝒟 => opC 𝒟.fam + 1) fun _ _ _ _ _ _ _ => rfl))).mono ?_
  rintro 𝒟 ⟨⟨h1, h2⟩, ⟨hreg, h𝒟⟩, hop⟩ m _ hm X V B r v hv Pt u x hX a
  obtain ⟨hl, -, hp1, hR1, hR3, ht0, ht'0, hpe, -⟩ := see_nums hreg
  obtain ⟨hb, hbt, -⟩ := see_sqrt_b hreg
  have hl1 : (1 : ℝ) ≤ 𝒟.ell := by linarith
  have hB1 := hv.one_le
  have hEB : 0 ≤ Real.exp 𝒟.p * B := by positivity
  have hbud := h𝒟.budget
  have hkr := h𝒟.kr'
  have hrg := h𝒟.range
  have hop0 : 0 < opC 𝒟.fam := opC_pos 𝒟.fam
  have hRe : (𝒟.R : ℝ) ≤ Real.exp 𝒟.p := by
    have h4 := see_ell_pow hreg (n := 3) (by norm_num)
    have h5 : 𝒟.ell ^ 3 ≤ 𝒟.ell * 𝒟.ell ^ 3 := le_mul_of_one_le_left (by positivity) hl1
    linarith
  have hRB : (𝒟.R : ℝ) * B ≤ Real.exp 𝒟.p * B := mul_le_mul_of_nonneg_right hRe (by linarith)
  -- a site close to `x` is inside
  have hin : ∀ w, torusSiteDist (m * 𝒟.L) x w ≤ 𝒟.R → ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L w) Y ≤ 𝒟.R' / 4 →
      Y ∈ X := fun w hw Y hY => hX Y (by
    have h3 := h𝒟.fine (m := m) (x := x) (y := w) (by omega)
    have h4 := torusSiteDist_triangle m (blockOfFine m 𝒟.L x) (blockOfFine m 𝒟.L w) Y
    omega)
  set c₁ : ℝ := 𝒟.R ^ 2 * 𝒟.t' + 𝒟.ell * (𝒟.R ^ 9 * 𝒟.t) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  -- one row
  have hrow : ∀ i, 𝒟.rowMat m i x ≠ 0 →
      SeeJet (fun θ : Fin r → ℝ => 𝒟.statRow m Pt (moveCfg M 𝒟.T v θ V) u i a) c₁ (Real.exp 𝒟.p * B) := by
    intro i hi
    obtain ⟨z, hz, hzx⟩ := see_rowMat_fine m h𝒟.L_ge hi
    have hcell : ∀ w ∈ GasData.rowCell i, torusSiteDist (m * 𝒟.L) x w ≤ 4 * kernelRange 𝒟.R := by
      intro w hw
      have hzw : torusSiteDist (m * 𝒟.L) z w ≤ 2 * 𝒟.L := by
        rcases i with f | o
        · rw [Finset.mem_singleton.mp hz, Finset.mem_singleton.mp hw, torusSiteDist_self]; exact Nat.zero_le _
        · refine exa_same_block ?_
          rw [(Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp hw).2]
      have h3 := torusSiteDist_triangle (m * 𝒟.L) x z w
      rw [torusSiteDist_symm (m * 𝒟.L) x z] at h3
      omega
    simp only [see_statRow_eq]
    by_cases hs : 𝒟.selRow m Pt i
    swap
    · simp only [hs, ite_false]; exact SeeJet.const 0 hEB (by rw [norm_zero]; exact hc₁0)
    simp only [hs, ite_true]
    have j1 := (see_jet_of (h1 m hm i X (fun w hw Y hY => hin w ((hcell w hw).trans (by omega)) Y (by omega)) B hB1 r v
      hv.dir V hv.small)).apply a
    have j2 : SeeJet (fun θ : Fin r → ℝ => 𝒟.linRow m (𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u 0) i a)
        (∑ w, |𝒟.rowMat m i w| * (𝒟.R ^ 9 * 𝒟.t)) (Real.exp 𝒟.p * B) := by
      simp only [exa_linRow_eq]
      refine SeeJet.sum _ fun w _ => ?_
      by_cases hw : 𝒟.rowMat m i w = 0
      · simp only [hw, zero_mul, abs_zero]
        exact SeeJet.const 0 hEB (by simp)
      · obtain ⟨z', hz', hd⟩ := see_rowMat_fine m h𝒟.L_ge hw
        have h6 := torusSiteDist_triangle (m * 𝒟.L) x z' w
        have h7 := hcell z' hz'
        exact ((((see_jet_of (h2 m hm Pt w X (hin w (by omega)) B hB1 r v hv.dir V hv.small u)).apply a).mono
          (by positivity) le_rfl (by positivity) hRB)).const_mul _
    refine ((j1.mono (by positivity) le_rfl (by positivity) hRB).add j2).mono (add_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => by positivity)) ?_ hEB le_rfl
    rw [hc₁, ← Finset.sum_mul]
    have h8 := (𝒟.spin_rowMat_row m h𝒟.L_ge i).trans hop
    gcongr
  -- the sum over the rows
  have jsum : SeeJet (fun θ : Fin r → ℝ => 𝒟.gradRow m (𝒟.statRow m Pt (moveCfg M 𝒟.T v θ V) u) x a)
      (∑ i, |𝒟.rowMat m i x| * c₁) (Real.exp 𝒟.p * B) := by
    unfold GasData.gradRow
    refine SeeJet.sum _ fun i _ => ?_
    by_cases hi : 𝒟.rowMat m i x = 0
    · simp only [hi, zero_mul, abs_zero]
      exact SeeJet.const 0 hEB (by simp)
    · exact (hrow i hi).const_mul _
  refine (jsum.const_mul (Real.sqrt 𝒟.b)).mono (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)) ?_
    hEB le_rfl
  -- the size
  rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Finset.sum_mul]
  have h9 := 𝒟.rowMat_sum m h𝒟.L_ge x
  have h10 : 32 * (2 * (kernelRange 𝒟.R : ℝ) + 1) ^ 2 * opC 𝒟.fam + 8 ≤ 𝒟.ell ^ 9 := by
    have h11 : (1000 * kernelRange 𝒟.R : ℝ) ≤ 𝒟.R := by exact_mod_cast hkr
    have h12 : 2 * (kernelRange 𝒟.R : ℝ) + 1 ≤ 𝒟.ell ^ 3 := by
      have h20 : 𝒟.ell ≤ 𝒟.ell ^ 3 := le_self_pow₀ hl1 (by norm_num)
      linarith
    have h13 : (1 : ℝ) ≤ 𝒟.ell ^ 6 * 𝒟.ell := by
      have := one_le_pow₀ hl1 (n := 7); linarith [show 𝒟.ell ^ 6 * 𝒟.ell = 𝒟.ell ^ 7 by ring]
    calc 32 * (2 * (kernelRange 𝒟.R : ℝ) + 1) ^ 2 * opC 𝒟.fam + 8
        ≤ 32 * (𝒟.ell ^ 3) ^ 2 * 𝒟.ell + 8 * (𝒟.ell ^ 6 * 𝒟.ell) := by
          gcongr
          · linarith
          · linarith
      _ = 40 * 𝒟.ell ^ 7 := by ring
      _ ≤ 𝒟.ell ^ 2 * 𝒟.ell ^ 7 := by gcongr; nlinarith
      _ = _ := by ring
  have h14 : c₁ ≤ 3 * 𝒟.ell ^ 28 * 𝒟.t := by
    have h15 : (𝒟.R : ℝ) ^ 2 ≤ 𝒟.ell ^ 28 := by
      calc (𝒟.R : ℝ) ^ 2 ≤ (𝒟.ell ^ 3) ^ 2 := by gcongr
        _ = 𝒟.ell ^ 6 := by ring
        _ ≤ _ := pow_le_pow_right₀ hl1 (by norm_num)
    have h16 : 𝒟.ell * (𝒟.R : ℝ) ^ 9 ≤ 𝒟.ell ^ 28 := by
      calc 𝒟.ell * (𝒟.R : ℝ) ^ 9 ≤ 𝒟.ell * (𝒟.ell ^ 3) ^ 9 := by gcongr
        _ = _ := by ring
    calc c₁ ≤ 𝒟.ell ^ 28 * (2 * 𝒟.t) + 𝒟.ell ^ 28 * 𝒟.t := by
          rw [hc₁, ← mul_assoc 𝒟.ell]
          exact add_le_add (mul_le_mul h15 hreg.t'_le ht'0.le (by positivity)) (mul_le_mul_of_nonneg_right h16 ht0.le)
      _ = _ := by ring
  have h17 := see_ell_pow hreg (n := 38) (by norm_num)
  calc Real.sqrt 𝒟.b * ((∑ i, |𝒟.rowMat m i x|) * c₁) ≤ Real.sqrt 𝒟.b * (𝒟.ell ^ 9 * (3 * 𝒟.ell ^ 28 * 𝒟.t)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (h9.trans h10) h14 hc₁0 (by positivity)) (Real.sqrt_nonneg _)
    _ = Real.sqrt 𝒟.b * 𝒟.t * (3 * 𝒟.ell ^ 37) := by ring
    _ ≤ 2 * 𝒟.p * (3 * 𝒟.ell ^ 37) := mul_le_mul_of_nonneg_right hbt (by positivity)
    _ ≤ 𝒟.p ^ 2 / 2 := by
        have h18 : 12 * 𝒟.ell ^ 37 ≤ 𝒟.p := by
          calc 12 * 𝒟.ell ^ 37 ≤ 𝒟.ell ^ 2 * 𝒟.ell ^ 37 := by gcongr; nlinarith
            _ = 𝒟.ell * 𝒟.ell ^ 38 := by ring
            _ ≤ _ := h17
        nlinarith
    _ ≤ Real.exp 𝒟.p := by linarith [Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ 𝒟.p)]

end

end PCMMassGap
