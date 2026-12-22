-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitSlotsSub30B
import Mathlib

/-!
# Section 3, the canonical orbit: contraction of a color list

`v1.tex` lines 1190-1225, `[SharpO4, Lemma B.1]`. The substitution contracts by `1 / 12` for large `L`, its change between the depths `h`
and `h + 1` is at most `D L^(-h)`. Together with the norm of the part from the earlier slots this gives `slt_color_step_proof`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 5. Norms of pairs -/

section Sums

variable {ι : Type} (S : Finset ι)

lemma slc_sum4 {f₁ f₂ f₃ f₄ : ι → ℝ} {A b₁ b₂ b₃ b₄ : ℝ} (hA : 0 ≤ A) (h₁ : ∑ p ∈ S, f₁ p ≤ b₁) (h₂ : ∑ p ∈ S, f₂ p ≤ b₂)
    (h₃ : ∑ p ∈ S, f₃ p ≤ b₃) (h₄ : ∑ p ∈ S, f₄ p ≤ b₄) :
    ∑ p ∈ S, (f₁ p + f₂ p + A * f₃ p + A * f₄ p) ≤ b₁ + b₂ + A * b₃ + A * b₄ := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add (add_le_add (add_le_add h₁ h₂) (mul_le_mul_of_nonneg_left h₃ hA)) (mul_le_mul_of_nonneg_left h₄ hA)

lemma slc_sum7 {g : Fin 7 → ι → ℝ} {k b : ℝ} (hk : 0 ≤ k) (h : ∀ j, ∑ p ∈ S, g j p ≤ b) :
    ∑ p ∈ S, ∑ j : Fin 7, k * g j p ≤ 7 * (k * b) := by
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => k * b) fun j _ => ?_).trans (le_of_eq ?_)
  · rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (h j) hk
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

lemma slc_arith {θ A β N a b d : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1 / 12) (hβ : 0 ≤ β) (ha : a ≤ β) (hb : b ≤ β) (hd : A * d ≤ β) :
    θ * a + θ * b + A * (θ * d) + A * N ≤ β / 4 + A * N := by
  have e1 := mul_le_mul_of_nonneg_left ha hθ
  have e2 := mul_le_mul_of_nonneg_left hb hθ
  have e3 := mul_le_mul_of_nonneg_left hd hθ
  have e4 := mul_le_mul_of_nonneg_right hθ' hβ
  have e5 : A * (θ * d) = θ * (A * d) := by ring
  rw [e5]; linarith

lemma slc_arith7 {C s₀ q N : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s₀) (hq : 0 ≤ q) (hN : 0 ≤ N) :
    7 * (C * (s₀ * q) * (1 / 12 * N)) ≤ q * (7 * (C * s₀)) * N := by
  have e : 0 ≤ C * s₀ * q * N := by positivity
  linarith [show 7 * (C * (s₀ * q) * (1 / 12 * N)) = 7 / 12 * (C * s₀ * q * N) by ring,
    show q * (7 * (C * s₀)) * N = 7 * (C * s₀ * q * N) by ring]

lemma slc_arith_node {E C q l j : ℝ} (hE : 0 ≤ E) (hC : 0 ≤ C) (hq : 0 < q) (hl : 0 < l) (hj0 : 0 ≤ j) (hj : j ≤ 6) :
    |j / (24 * E * (C + 1) * l ^ 2 * q)| * (4 * E * (C * q)) ≤ 1 / l ^ 2 := by
  rcases hE.eq_or_lt with rfl | hE
  · simp only [mul_zero, zero_mul]; positivity
  have hs : 0 < 24 * E * (C + 1) * l ^ 2 * q := by positivity
  rw [abs_of_nonneg (div_nonneg hj0 hs.le), div_mul_eq_mul_div, div_le_div_iff₀ hs (by positivity)]
  have e2 : 0 ≤ 4 * E * (C * q) * l ^ 2 := by positivity
  have e3 : 0 ≤ E * q * l ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_right hj e2, show j * (4 * E * (C * q)) * l ^ 2 = j * (4 * E * (C * q) * l ^ 2) by ring,
    show 1 * (24 * E * (C + 1) * l ^ 2 * q) = 6 * (4 * E * (C * q) * l ^ 2) + 24 * (E * q * l ^ 2) by ring]

end Sums

attribute [local irreducible] slc_sub

section Pair

variable {M : PCMGroupRep} {n : ℕ} {σ A β : ℝ} {c c' : ColorList M n σ}

lemma slc_norm_nonneg (c : ColorList M n σ) : 0 ≤ weightedL1Norm c := by
  unfold weightedL1Norm
  exact tsum_nonneg fun p => mul_nonneg (abs_nonneg _) (pathWeight_pathParam_pos σ p.2).le

lemma slc_cap_norm (hA : 0 ≤ A) (hc : slt_capC A β c c') :
    weightedL1Norm c ≤ β ∧ weightedL1Norm c' ≤ β ∧ A * weightedL1Norm (c - c') ≤ β := by
  have hw : ∀ p : (Fin n → Fin M.dim) × (Fin n → LatticeSite), 0 ≤ pathWeight σ (pathParam p.2) := fun p =>
    (pathWeight_pathParam_pos σ p.2).le
  refine ⟨?_, ?_, ?_⟩
  · refine Real.tsum_le_of_sum_le (fun p => mul_nonneg (abs_nonneg _) (hw p)) fun S =>
      (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (hw p)).trans (hc S)
    exact (norm_fst_le (c.coeff p, c'.coeff p)).trans (norm_le_pairNorm hA _)
  · refine Real.tsum_le_of_sum_le (fun p => mul_nonneg (abs_nonneg _) (hw p)) fun S =>
      (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (hw p)).trans (hc S)
    exact (norm_snd_le (c.coeff p, c'.coeff p)).trans (norm_le_pairNorm hA _)
  · unfold weightedL1Norm
    rw [← tsum_mul_left]
    refine Real.tsum_le_of_sum_le (fun p => mul_nonneg hA (mul_nonneg (abs_nonneg _) (hw p))) fun S =>
      (Finset.sum_le_sum fun p _ => ?_).trans (hc S)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (diff_le_pairNorm (c.coeff p, c'.coeff p)) (hw p)

/-- The weighted sums of the value of a pair of lists. -/
lemma slc_bd_of_list (hσ : 0 ≤ σ) (hn : n ≤ 6) (hA : 0 ≤ A) (hc : slt_capC A β c c') :
    LstBd n σ A β (lst_val c) (lst_val c') := by
  intro S
  refine lst_coef_norm (F := lst_lfam c c') (D := {n}) hA hσ (fun k hk => by rw [Finset.mem_singleton.mp hk]; exact hn)
    (lst_lfam_norm hσ hA hc) (fun p _ => lst_lfam_deg c c' p) (fun Y hY => lst_lfam_ev hσ hA hc hY.1)
    (W' := fun p : (Fin n → Fin M.dim) × (Fin n → LatticeSite) => pathWeight σ (pathParam p.2)) (lst_pw_pos σ)
    (fun p => (pathWeight_pathParam_pos σ p.2).le) (fun p => le_of_eq ?_) hc S
  unfold lst_pw
  congr 1
  unfold pathParam
  congr 1
  refine (lst_sum_th (lst_lfam c c') (fun y => ((|y.1.1| + |y.1.2| : ℤ) : ℝ)) p).trans ?_
  change ((List.ofFn (lst_let p.1)).map _).sum = _
  rw [List.map_ofFn, List.sum_ofFn]; rfl

lemma slc_bd_add {β₁ β₂ : ℝ} (hA : 0 ≤ A) {P P' F F' G G' : (CLeg M.dim → ℝ) → ℝ} (h₁ : LstBd n σ A β₁ F F')
    (h₂ : LstBd n σ A β₂ G G') (hP : ∀ Y, LstFld Y → P Y = F Y + G Y) (hP' : ∀ Y, LstFld Y → P' Y = F' Y + G' Y) :
    LstBd n σ A (β₁ + β₂) P P' := fun S => by
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) ((Finset.sum_add_distrib).le.trans (add_le_add (h₁ S) (h₂ S)))
  rw [← add_mul, lst_coef_congr hP x, lst_coef_congr hP' x, lst_coef_add, lst_coef_add]
  exact mul_le_mul_of_nonneg_right (pairNorm_add_le hA (lst_coef F x, lst_coef F' x) (lst_coef G x, lst_coef G' x))
    (lst_pw_pos σ x).le

lemma slc_pair_le {x x' y z : ℝ} (hA : 0 ≤ A) (hz : z = x - x') :
    pairNorm A (x, y) ≤ |x| + |y| + A * |z| + A * |y - x'| := by
  have e1 : ‖((x, y) : RPair)‖ ≤ |x| + |y| := max_le_add_of_nonneg (abs_nonneg x) (abs_nonneg y)
  have e2 : |x - y| ≤ |z| + |y - x'| := by
    have h : x - y = z + -(y - x') := by rw [hz]; ring
    rw [h, ← abs_neg (y - x')]
    exact abs_add_le _ _
  have e3 := mul_le_mul_of_nonneg_left e2 hA
  unfold pairNorm
  dsimp only
  linarith

/-- Norm of a pair of substituted lists. -/
lemma slc_pair_sum {L : ℕ} {θ N : ℝ} {P₀ P₁ : LatticeSite → LatticeSite → ℝ} (hA : 0 ≤ A) (H₀ : SlcOp L n σ θ P₀)
    (H₁ : SlcOp L n σ θ P₁) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1 / 12) (hc : slt_capC A β c c')
    (hN : ∀ S, ∑ p ∈ S, |slc_sub L P₁ c' p - slc_sub L P₀ c' p| * pathWeight σ (pathParam p.2) ≤ N)
    (S : Finset ((Fin n → Fin M.dim) × (Fin n → LatticeSite))) :
    ∑ p ∈ S, pairNorm A (slc_sub L P₀ c p, slc_sub L P₁ c' p) * pathWeight σ (pathParam p.2) ≤ β / 4 + A * N := by
  obtain ⟨n1, n2, n3⟩ := slc_cap_norm hA hc
  have hβ : 0 ≤ β := (slc_norm_nonneg c).trans n1
  have h1 := H₀.color c S
  have h2 := H₁.color c' S
  have h3 := H₀.color (c - c') S
  calc _ ≤ ∑ p ∈ S, (|slc_sub L P₀ c p| * pathWeight σ (pathParam p.2) + |slc_sub L P₁ c' p| * pathWeight σ (pathParam p.2) +
        A * (|slc_sub L P₀ (c - c') p| * pathWeight σ (pathParam p.2)) +
        A * (|slc_sub L P₁ c' p - slc_sub L P₀ c' p| * pathWeight σ (pathParam p.2))) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have h := slc_pair_le hA (H₀.sub c c' p) (y := slc_sub L P₁ c' p)
        refine (mul_le_mul_of_nonneg_right h (pathWeight_pathParam_pos σ p.2).le).trans (le_of_eq ?_)
        ring
    _ ≤ θ * weightedL1Norm c + θ * weightedL1Norm c' + A * (θ * weightedL1Norm (c - c')) + A * N :=
        slc_sum4 S hA h1 h2 h3 (hN S)
    _ ≤ β / 4 + A * N := slc_arith hθ hθ' hβ n1 n2 n3

end Pair

/-! ### 6. The step -/

lemma slc_op (S4 : SharpO4ClusterBlockInputs) {m K₁ K₂ σ : ℝ} (hm : 0 < m) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hσ : 0 < σ)
    (hσm : σ ≤ m / 2) : ∃ L₀ : ℕ, 16 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ P : LatticeSite → LatticeSite → ℝ,
      SatisfiesAppB5 L m K₁ K₂ P → ∀ n : ℕ, 3 ≤ n → n ≤ 6 → SlcOp L n σ (1 / 12) P := by
  obtain ⟨L₀, C, hL₀, hC, H⟩ := fullHigherSubst_summable_and_bound S4 hm hK₁ hK₂ hσ hσm
  refine ⟨L₀ + ⌈12 * C⌉₊, by omega, fun L hL P hP n hn hn' => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := by linarith
  have hCL : 12 * C ≤ L := Nat.ceil_le.mp (by omega)
  have hw : ∀ u : Fin n → LatticeSite, 0 ≤ pathWeight σ (pathParam u) := fun u => (pathWeight_pathParam_pos σ u).le
  have hθ : C * (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) ≤ 1 / 12 := by
    have h1 : (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) ≤ (L : ℝ)⁻¹ := by
      rw [← zpow_neg_one]
      exact zpow_le_zpow_right₀ hL1 (by omega)
    refine (mul_le_mul_of_nonneg_left h1 hC.le).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hL0]
    linarith
  have h := fun c : FullPathCoeffSpace n σ => H L (by omega) P hP n hn hn' (0, 0) (fun _ => c) (weightedL1Norm c)
    (weightedL1Norm_nonneg hw c) fun _ _ => le_rfl
  refine ⟨fun o ho c u => (h c).1 o ho u, fun c S => ?_⟩
  refine ((h c).2.1.sum_le_tsum S fun u _ => mul_nonneg (abs_nonneg _) (hw u)).trans ((h c).2.2.trans ?_)
  exact mul_le_mul_of_nonneg_right hθ (weightedL1Norm_nonneg hw c)

/-- History of the substituted list. -/
lemma slc_hist (S4 : SharpO4ClusterBlockInputs) (K : O4Consts) {σ : ℝ} (hσ : 0 < σ) (hσK : σ ≤ K.m_op / 2) :
    ∃ L₀ : ℕ, 16 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∃ D : ℝ, 0 ≤ D ∧
      ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam → ∀ n : ℕ, 3 ≤ n → n ≤ 6 →
      (∀ h, SlcOp L n σ (1 / 12) (fam.P h)) ∧ ∀ (M : PCMGroupRep) (h : ℕ) (c : ColorList M n σ)
        (S : Finset ((Fin n → Fin M.dim) × (Fin n → LatticeSite))),
        ∑ p ∈ S, |slc_sub L (fam.P (h + 1)) c p - slc_sub L (fam.P h) c p| * pathWeight σ (pathParam p.2) ≤
          (L : ℝ) ^ (-(h : ℤ)) * D * weightedL1Norm c := by
  obtain ⟨L₀, hL₀, H⟩ := slc_op S4 K.m_op_pos (add_nonneg K.C1_nonneg zero_le_one) (add_nonneg K.C2_nonneg zero_le_one) hσ hσK
  refine ⟨L₀, hL₀, fun L hL => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := by linarith
  have hCh := K.C_hist_nonneg
  let s₀ : ℝ := 24 * Real.exp (2 * K.m_op) * (K.C_hist + 1) * (L : ℝ) ^ 2
  have hs₀ : 0 < s₀ := by positivity
  obtain ⟨C, hC, hint⟩ := slc_interp s₀
  refine ⟨7 * (C * s₀), by positivity, fun fam hfam n hn hn' => ?_⟩
  obtain ⟨f1, -, f3, f4, -, f6, -⟩ := hfam
  have hhist : ∀ (h : ℕ) (x : LatticeSite), ∀ S : Finset LatticeSite, ∑ z ∈ S, |fam.P (h + 1) x z - fam.P h x z| *
      Real.exp (K.m_op * siteDistToCoarse L x z) ≤ K.C_hist * (L : ℝ) ^ (-(h : ℤ)) := fun h x S => by
    rw [← f1, ← f6]; exact (fam.history_diff_bounds h (h + 1) (Nat.le_succ h)).1 x S
  have hB : ∀ h, SatisfiesAppB5 L K.m_op K.C1 K.C2 (fam.P h) := fun h => by
    rw [← f1, ← f3, ← f4]; exact fam.P_satisfiesAppB5 h
  have hop : ∀ (h : ℕ) (t : ℝ), |t| * (4 * Real.exp (2 * K.m_op) * (K.C_hist * (L : ℝ) ^ (-(h : ℤ)))) ≤ 1 / (L : ℝ) ^ 2 →
      SlcOp L n σ (1 / 12) (slc_lin (fam.P h) (fam.P (h + 1)) t) := fun h t ht =>
    H L hL _ (slc_b5 (by omega) K.m_op_pos.le (hB h) (hhist h) ht) n hn hn'
  have hop0 : ∀ h, SlcOp L n σ (1 / 12) (fam.P h) := fun h => by
    have h1 := hop h 0 (by rw [abs_zero, zero_mul]; positivity)
    have h2 : slc_lin (fam.P h) (fam.P (h + 1)) 0 = fam.P h := by
      funext x z; unfold slc_lin; rw [zero_mul, add_zero]
    rwa [h2] at h1
  refine ⟨hop0, fun M h c S => ?_⟩
  let q : ℝ := (L : ℝ) ^ (-(h : ℤ))
  have hq : 0 < q := zpow_pos hL0 _
  have hq1 : q ≤ 1 := zpow_le_one_of_nonpos₀ hL1 (by omega)
  let s : ℝ := s₀ * q
  have hs : 0 < s := mul_pos hs₀ hq
  obtain ⟨w, hw, hid⟩ := hint s hs (mul_le_of_le_one_right hs₀.le hq1)
  have hnode : ∀ j : Fin 7, SlcOp L n σ (1 / 12) (slc_lin (fam.P h) (fam.P (h + 1)) ((j : ℕ) / s)) := fun j => by
    have hj : ((j : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (show (j : ℕ) ≤ 6 by omega)
    exact hop h _ (slc_arith_node (Real.exp_pos _).le hCh hq hL0 (Nat.cast_nonneg _) hj)
  have hN : 0 ≤ weightedL1Norm c := slc_norm_nonneg c
  calc _ ≤ ∑ p ∈ S, ∑ j : Fin 7, C * s *
        (|slc_sub L (slc_lin (fam.P h) (fam.P (h + 1)) ((j : ℕ) / s)) c p| * pathWeight σ (pathParam p.2)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [slc_sub_interp hn' (hop0 h) (hop0 (h + 1)) hnode hid c p]
        refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pathWeight_pathParam_pos σ p.2).le).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hw j) (mul_nonneg (abs_nonneg _) (pathWeight_pathParam_pos σ p.2).le)
    _ ≤ 7 * (C * s * (1 / 12 * weightedL1Norm c)) := slc_sum7 S (mul_nonneg hC hs.le) fun j => (hnode j).color c S
    _ ≤ q * (7 * (C * s₀)) * weightedL1Norm c := slc_arith7 hC hs₀.le hq.le hN

/-- **Contraction of a color list.** The number `L₀` depends on the constants `K` and the rate only, `D` also on `L`. The functionals `P`, `P'`
are the coefficients at the depths `h`, `h + 1`, and `F`, `F'` their parts from the earlier slots. For `A = 0` the last term vanishes. -/
theorem slt_color_step_proof (S4 : SharpO4ClusterBlockInputs) (K : O4Consts) {σ ρ : ℝ} (hσ : 0 < σ) (hσK : σ ≤ K.m_op / 2)
    (hσρ : σ < ρ) : ∃ (L₀ : ℕ) (C : ℝ), 16 ≤ L₀ ∧ 1 ≤ C ∧ ∀ L : ℕ, L₀ ≤ L → ∃ D : ℝ, 0 ≤ D ∧
    ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam → ∀ (M : PCMGroupRep) (n : ℕ), 3 ≤ n → n ≤ 6 →
    ∀ (h : ℕ) (A : ℝ), 0 ≤ A → A * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 → ∀ (c c' : ColorList M n σ) (β ν : ℝ), slt_capC A β c c' →
      slt_capC 0 ν c c' → ∀ (Dg : Finset ℕ), (∀ k ∈ Dg, k ≤ 6) → ∀ (B : ℝ) (P P' F F' : (CLeg M.dim → ℝ) → ℝ),
      LstRep Dg A ρ B F F' → (∀ Y, LstFld Y → P Y = F Y + slt_col fam h c Y) →
      (∀ Y, LstFld Y → P' Y = F' Y + slt_col fam (h + 1) c' Y) →
      slt_capC A (β / 4 + C * B + A * (L : ℝ) ^ (-(h : ℤ)) * D * ν) (lst_color M n σ P) (lst_color M n σ P') := by
  obtain ⟨L₀, hL₀, H⟩ := slc_hist S4 K hσ hσK
  refine ⟨L₀, lst_C σ ρ, hL₀, one_le_lst_C hσ.le hσρ, fun L hL => ?_⟩
  obtain ⟨D, hD, H⟩ := H L hL
  refine ⟨D, hD, fun fam hfam M n hn hn' h A hA _ c c' β ν hc hν Dg hDg B P P' F F' hF hP hP' => ?_⟩
  obtain ⟨hop, hhist⟩ := H fam hfam n hn hn'
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hq : 0 ≤ (L : ℝ) ^ (-(h : ℤ)) * D := mul_nonneg (zpow_pos hL0 _).le hD
  have hsum := slc_pair_sum hA (hop h) (hop (h + 1)) (by norm_num) le_rfl hc (N := (L : ℝ) ^ (-(h : ℤ)) * D * ν) fun S =>
    (hhist M h c' S).trans (mul_le_mul_of_nonneg_left (slc_cap_norm le_rfl hν).2.1 hq)
  let e : ColorList M n σ := slc_mk ((hop h).color c)
  let e' : ColorList M n σ := slc_mk ((hop (h + 1)).color c')
  have h1 : LstBd n σ A (β / 4 + A * ((L : ℝ) ^ (-(h : ℤ)) * D * ν)) (lst_val e) (lst_val e') :=
    slc_bd_of_list hσ.le hn' hA hsum
  have h2 := slc_bd_add hA (lst_bd_of_rep hσ.le hσρ hDg hA hF n) h1
    (fun Y hY => (hP Y hY).trans (congrArg (F Y + ·) (slc_value fam h hσ.le c hY.1)))
    fun Y hY => (hP' Y hY).trans (congrArg (F' Y + ·) (slc_value fam (h + 1) hσ.le c' hY.1))
  intro S
  refine (h2.color hA S).trans (le_of_eq ?_)
  ring

end PCMMassGap
