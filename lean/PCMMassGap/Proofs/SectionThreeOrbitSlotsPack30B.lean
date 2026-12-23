-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitSlotsPackK30B
public import PCMMassGap.Proofs.SectionThreeOrbitSlotsPackV30B
public import PCMMassGap.Proofs.SectionThreeCommon30B
import Mathlib

/-!
# Section 3, the canonical orbit: contraction of a list of packets

`v1.tex` lines 1190-1225, `[SharpO4, Lemma B.1, Lemma 5.4]`.

* `slq_hist_fam`: change of the substitution between the depths `h` and `h + 1`, at most a constant times `L ^ (-h)`.
* `slq_pair`: the substituted lists of two consecutive depths in the pair norm.
* `slt_quad_step_proof`: the contraction for two consecutive depths.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

variable {L : ℕ} {σ κ : ℝ}

/-! ### 1. Two consecutive depths -/

/-- Constant of the change of the kernel. -/
noncomputable def slq_k0 (K : O4Consts) : ℝ := 4 * (Real.exp K.m_op * Real.exp K.m_op) * (K.C_hist + 1)

lemma slq_k0_pos (K : O4Consts) : 0 < slq_k0 K := by
  have := K.C_hist_nonneg
  unfold slq_k0; positivity

/-- Constant of the history term. -/
noncomputable def slq_D (K : O4Consts) (L : ℕ) (κ : ℝ) : ℝ :=
  (slq_k0 K * (L : ℝ) ^ 2 + 2 * (slq_k0 K * (L : ℝ) ^ 2) ^ 2) * κ

lemma slq_D_nonneg (K : O4Consts) (L : ℕ) (hκ : 0 ≤ κ) : 0 ≤ slq_D K L κ := by
  have := slq_k0_pos K
  unfold slq_D; positivity

lemma slq_fam_B5 {K : O4Consts} {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} (hK : K.For fam) (h : ℕ) :
    SatisfiesAppB5 L K.m_op K.C1 K.C2 (fam.P h) := by
  have h1 := fam.P_satisfiesAppB5 h
  rwa [hK.1, hK.2.2.1, hK.2.2.2.1] at h1

/-- **Change of the substitution between two consecutive depths.** -/
lemma slq_hist_fam {K : O4Consts} (hL : 1 ≤ L) {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} (hK : K.For fam)
    (hC : slq_Ctr L σ K.m_op (K.C1 + 1) (K.C2 + 1) κ) (hκ : 0 ≤ κ) (h : ℕ) (c : FullQuadCoeffSpace σ) {ν : ℝ}
    (hc : weightedL1Norm c ≤ ν) (S : Finset (LatticeSite × LatticeSite)) :
    ∑ uu ∈ S, |fullQuadSubstCoeff L (fam.P (h + 1)) (0, 0) (fun _ => c) uu -
      fullQuadSubstCoeff L (fam.P h) (0, 0) (fun _ => c) uu| * quadPacketWeight σ uu ≤
        (L : ℝ) ^ (-(h : ℤ)) * slq_D K L κ * ν := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hk := slq_k0_pos K
  have hm := K.m_op_pos.le
  have hCh := K.C_hist_nonneg
  set q : ℝ := (L : ℝ) ^ (-(h : ℤ)) with hq
  have hq0 : 0 < q := zpow_pos hL0 _
  have hq1 : q ≤ 1 := by
    rw [hq, zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  set k : ℝ := slq_k0 K * (L : ℝ) ^ 2 with hkdef
  have hk0 : 0 < k := by positivity
  set t₀ : ℝ := 1 / (k * q) with ht₀
  have ht : 0 < t₀ := by positivity
  have hν : 0 ≤ ν := (weightedL1Norm_nonneg (fun uu => (quadPacketWeight_pos σ uu).le) c).trans hc
  have hE : ∀ (x : LatticeSite) (S : Finset LatticeSite), ∑ y ∈ S, |fam.P (h + 1) x y - fam.P h x y| *
      Real.exp (K.m_op * siteDistToCoarse L x y) ≤ K.C_hist * q := fun x S => by
    have h1 := (fam.history_diff_bounds h (h + 1) (Nat.le_succ h)).1 x S
    rwa [hK.1, hK.2.2.2.2.2.1] at h1
  have hsmall : t₀ * (4 * (Real.exp K.m_op * Real.exp K.m_op) * (K.C_hist * q)) ≤ 1 / (L : ℝ) ^ 2 := by
    have e1 : t₀ * (4 * (Real.exp K.m_op * Real.exp K.m_op) * (K.C_hist * q)) =
        K.C_hist / (K.C_hist + 1) * (1 / (L : ℝ) ^ 2) := by
      have h2 : K.C_hist + 1 ≠ 0 := by positivity
      have h3 := (Real.exp_pos K.m_op).ne'
      rw [ht₀, hkdef]
      unfold slq_k0
      field_simp
    rw [e1]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith
  have h0 := slq_fam_B5 hK h
  have hB : ∀ t : ℝ, |t| = t₀ → SatisfiesAppB5 L K.m_op (K.C1 + 1) (K.C2 + 1)
      (slq_ker (fam.P h) (fun x y => fam.P (h + 1) x y - fam.P h x y) t) := fun t htt =>
    slq_B5 hL hm (by positivity) h0 hE (by rw [htt]; exact hsmall)
  refine (slq_hist hC ht (slq_B5_mono h0 (by linarith) (by linarith))
    (slq_B5_mono (slq_fam_B5 hK (h + 1)) (by linarith) (by linarith)) (hB _ (abs_of_pos ht))
    (hB _ (by rw [abs_neg, abs_of_pos ht])) c hc S).trans ?_
  have e2 : 1 / t₀ + 2 / t₀ ^ 2 = k * q + 2 * k ^ 2 * (q * q) := by
    rw [ht₀]; field_simp
  have e3 : q * q ≤ q := mul_le_of_le_one_left hq0.le hq1
  rw [e2]
  calc _ ≤ (k * q + 2 * k ^ 2 * q) * (κ * ν) := by gcongr
    _ = _ := by unfold slq_D; rw [← hkdef]; ring

lemma slq_norms {A β : ℝ} (hA : 0 ≤ A) {c c' : FullQuadCoeffSpace σ} (hc : slt_capQ A β c c') :
    weightedL1Norm c + weightedL1Norm c' + A * weightedL1Norm (c' - c) ≤ 2 * β := by
  have h1 := (c.summable.add c'.summable).add ((c' - c).summable.mul_left A)
  unfold weightedL1Norm
  rw [← tsum_mul_left, ← c.summable.tsum_add c'.summable, ← (c.summable.add c'.summable).tsum_add ((c' - c).summable.mul_left A)]
  refine h1.tsum_le_of_sum_le fun S => ?_
  refine le_trans (Finset.sum_le_sum fun rs _ => ?_) ((Finset.mul_sum _ _ _).symm.le.trans
    (mul_le_mul_of_nonneg_left (hc S) (by norm_num : (0 : ℝ) ≤ 2)))
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (quadPacketWeight_pos σ rs).le
  have h2 : |c.coeff rs| ≤ ‖((c.coeff rs, c'.coeff rs) : RPair)‖ := norm_fst_le ((c.coeff rs, c'.coeff rs) : RPair)
  have h3 : |c'.coeff rs| ≤ ‖((c.coeff rs, c'.coeff rs) : RPair)‖ := norm_snd_le ((c.coeff rs, c'.coeff rs) : RPair)
  have h4 : |(c' - c).coeff rs| = |c.coeff rs - c'.coeff rs| := by
    rw [abs_sub_comm]; rfl
  have h5 := mul_nonneg hA (abs_nonneg (c.coeff rs - c'.coeff rs))
  rw [h4]
  unfold pairNorm
  simp only
  linarith

lemma slq_norm_snd {ν : ℝ} {c c' : FullQuadCoeffSpace σ} (hc : slt_capQ 0 ν c c') : weightedL1Norm c' ≤ ν := by
  refine c'.summable.tsum_le_of_sum_le fun S => le_trans (Finset.sum_le_sum fun rs _ => ?_) (hc S)
  exact mul_le_mul_of_nonneg_right ((norm_snd_le ((c.coeff rs, c'.coeff rs) : RPair)).trans (norm_le_pairNorm le_rfl _))
    (quadPacketWeight_pos σ rs).le

/-- **The substituted lists of two consecutive depths** in the pair norm. -/
lemma slq_pair {K : O4Consts} (hL : 1 ≤ L) {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} (hK : K.For fam)
    (hC : slq_Ctr L σ K.m_op (K.C1 + 1) (K.C2 + 1) κ) (hκ : 0 ≤ κ) (h : ℕ) {A β ν : ℝ} (hA : 0 ≤ A)
    {c c' : FullQuadCoeffSpace σ} (hc : slt_capQ A β c c') (hν : slt_capQ 0 ν c c') (S : Finset (LatticeSite × LatticeSite)) :
    ∑ uu ∈ S, pairNorm A (fullQuadSubstCoeff L (fam.P h) (0, 0) (fun _ => c) uu,
      fullQuadSubstCoeff L (fam.P (h + 1)) (0, 0) (fun _ => c') uu) * quadPacketWeight σ uu ≤
        2 * κ * β + A * (L : ℝ) ^ (-(h : ℤ)) * slq_D K L κ * ν := by
  have h0 := slq_B5_mono (slq_fam_B5 hK h) (by linarith : K.C1 ≤ K.C1 + 1) (by linarith : K.C2 ≤ K.C2 + 1)
  have h1 := slq_B5_mono (slq_fam_B5 hK (h + 1)) (by linarith : K.C1 ≤ K.C1 + 1) (by linarith : K.C2 ≤ K.C2 + 1)
  have b1 := (hC _ h0 c _ le_rfl).2.2 S
  have b2 := (hC _ h1 c' _ le_rfl).2.2 S
  have b3 := (hC _ h0 (c' - c) _ le_rfl).2.2 S
  have b4 := slq_hist_fam hL hK hC hκ h c' (slq_norm_snd hν) S
  have hn := mul_le_mul_of_nonneg_left (slq_norms hA hc) hκ
  calc _ ≤ ∑ uu ∈ S, (|fullQuadSubstCoeff L (fam.P h) (0, 0) (fun _ => c) uu| * quadPacketWeight σ uu +
          |fullQuadSubstCoeff L (fam.P (h + 1)) (0, 0) (fun _ => c') uu| * quadPacketWeight σ uu +
          A * (|fullQuadSubstCoeff L (fam.P h) (0, 0) (fun _ => c' - c) uu| * quadPacketWeight σ uu) +
          A * (|fullQuadSubstCoeff L (fam.P (h + 1)) (0, 0) (fun _ => c') uu -
            fullQuadSubstCoeff L (fam.P h) (0, 0) (fun _ => c') uu| * quadPacketWeight σ uu)) :=
        Finset.sum_le_sum fun uu _ => by
          rw [slq_coeff_sub hC h0, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul, ← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ (quadPacketWeight_pos σ uu).le
          generalize fullQuadSubstCoeff L (fam.P h) (0, 0) (fun _ => c) uu = x
          generalize fullQuadSubstCoeff L (fam.P (h + 1)) (0, 0) (fun _ => c') uu = y
          generalize fullQuadSubstCoeff L (fam.P h) (0, 0) (fun _ => c') uu = z
          have e1 : |x - y| ≤ |z - x| + |y - z| := by
            rw [abs_sub_comm x y, add_comm]; exact abs_sub_le y z x
          have e2 : ‖((x, y) : RPair)‖ ≤ |x| + |y| := by
            rw [Prod.norm_def]
            exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
          unfold pairNorm
          have e3 := mul_le_mul_of_nonneg_left e1 hA
          simp only
          linarith
    _ ≤ κ * weightedL1Norm c + κ * weightedL1Norm c' + A * (κ * weightedL1Norm (c' - c)) +
          A * ((L : ℝ) ^ (-(h : ℤ)) * slq_D K L κ * ν) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact add_le_add (add_le_add (add_le_add b1 b2) (mul_le_mul_of_nonneg_left b3 hA)) (mul_le_mul_of_nonneg_left b4 hA)
    _ ≤ _ := by linarith

/-! ### 2. The step -/

lemma slq_raw_add {M : PCMGroupRep} {P F G : (CLeg M.dim → ℝ) → ℝ} (h : ∀ Y, LstFld Y → P Y = F Y + G Y)
    (rs : LatticeSite × LatticeSite) : lst_raw M P rs = lst_raw M F rs + lst_raw M G rs := by
  rw [lst_raw_congr h]
  unfold lst_raw
  simp only [lst_coef_add, Finset.sum_add_distrib, mul_add]

lemma slq_aff_add {M : PCMGroupRep} {P F G : (CLeg M.dim → ℝ) → ℝ} (hσ : 0 ≤ σ) (h : ∀ Y, LstFld Y → P Y = F Y + G Y)
    (hF : Summable fun rs => |lst_raw M F rs| * quadPacketWeight σ rs)
    (hG : Summable fun rs => |lst_raw M G rs| * quadPacketWeight σ rs) : lst_aff M P = lst_aff M F + lst_aff M G := by
  unfold lst_aff
  rw [← (lst_dot_summable hσ hF).tsum_add (lst_dot_summable hσ hG)]
  exact tsum_congr fun rs => by rw [slq_raw_add h, add_mul]

/-- **Contraction of a list of packets.** The substituted list has affine trace zero, so the affine trace comes from the earlier slots. -/
theorem slt_quad_step_proof (S4 : SharpO4ClusterBlockInputs) (K : O4Consts) {σ ρ : ℝ} (hσ : 0 < σ) (hσK : σ ≤ K.m_op / 2)
    (hσρ : σ < ρ) : ∃ (L₀ : ℕ) (C : ℝ), 16 ≤ L₀ ∧ 1 ≤ C ∧ ∀ L : ℕ, L₀ ≤ L → ∃ D : ℝ, 0 ≤ D ∧
    ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam → ∀ (M : PCMGroupRep)
      (h : ℕ) (A : ℝ), 0 ≤ A → A * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 → ∀ (c c' : FullQuadCoeffSpace σ) (β ν : ℝ), slt_capQ A β c c' →
      slt_capQ 0 ν c c' → ∀ (Dg Dk : Finset ℕ), (∀ k ∈ Dg, k ≤ 6) → (∀ k ∈ Dk, k ≤ 6) → ∀ (B B' : ℝ)
      (P P' F F' Kin Kin' : (CLeg M.dim → ℝ) → ℝ),
      LstRep Dg A ρ B F F' → LstRep Dk A ρ B' Kin Kin' → (∀ Y, LstFld Y → P Y = F Y + slt_qua fam h c Y) →
      (∀ Y, LstFld Y → P' Y = F' Y + slt_qua fam (h + 1) c' Y) →
      lst_aff M P = lst_aff M F ∧ lst_aff M P' = lst_aff M F' ∧ pairNorm A (lst_aff M P, lst_aff M P') ≤ C * B ∧
        slt_capQ A (β / 4 + C * B * (1 + C * B') + A * (L : ℝ) ^ (-(h : ℤ)) * D * ν) (lst_pack M σ Kin P)
          (lst_pack M σ Kin' P') := by
  have hK1 : 0 ≤ K.C1 + 1 := by linarith [K.C1_nonneg]
  have hK2 : 0 ≤ K.C2 + 1 := by linarith [K.C2_nonneg]
  obtain ⟨L₁, C₁, hL₁, hC₁, hctr⟩ := slq_ctr_exists S4 K.m_op_pos hK1 hK2 hσ hσK
  obtain ⟨L₂, -, htr⟩ := fullQuadSubstOp_raw_affine_trace_zero S4 K.m_op_pos hK1 hK2 hσ hσK
  obtain ⟨C, hC, hnorm⟩ := lst_quad_norm hσ.le hσρ
  refine ⟨max (max L₁ L₂) ⌈8 * C₁⌉₊, C, hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)), hC, fun L hL => ?_⟩
  have hLa : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hLb : L₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hLc : 8 * C₁ ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL)
  have hL1 : 1 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hκ : 0 ≤ C₁ / L := by positivity
  have hκ8 : C₁ / L ≤ 1 / 8 := by rw [div_le_iff₀ hL0]; linarith
  have hct := hctr L hLa
  refine ⟨slq_D K L (C₁ / L), slq_D_nonneg K L hκ, ?_⟩
  intro fam hfam M h A hA _ c c' β ν hc hν Dg Dk hDg hDk B B' P P' F F' Kin Kin' hF hKin hP hP'
  have hB5 := fun h => slq_B5_mono (slq_fam_B5 hfam h) (by linarith : K.C1 ≤ K.C1 + 1) (by linarith : K.C2 ≤ K.C2 + 1)
  have hw : ∀ rs : LatticeSite × LatticeSite, 0 ≤ quadPacketWeight σ rs := fun rs => (quadPacketWeight_pos σ rs).le
  -- the substituted lists
  have hop : ∀ h (c : FullQuadCoeffSpace σ), (fullQuadSubstOp L (fam.P h) (0, 0) fun _ => c).coeff =
      fullQuadSubstCoeff L (fam.P h) (0, 0) fun _ => c := fun h c => by
    unfold fullQuadSubstOp
    rw [dite_eq_left (hct _ (hB5 h) c _ le_rfl).2.1]
  set Q := fullQuadSubstOp L (fam.P h) (0, 0) fun _ => c with hQ
  set Q' := fullQuadSubstOp L (fam.P (h + 1)) (0, 0) fun _ => c' with hQ'
  have hβ : 0 ≤ β := by simpa using hc ∅
  set b := β / 4 + A * (L : ℝ) ^ (-(h : ℤ)) * slq_D K L (C₁ / L) * ν with hb
  have hcap : ∀ S, ∑ rs ∈ S, pairNorm A (Q.coeff rs, Q'.coeff rs) * quadPacketWeight σ rs ≤ b := fun S => by
    rw [hQ, hQ', hop, hop]
    refine (slq_pair hL1 hfam hct hκ h hA hc hν S).trans (add_le_add_left ?_ _)
    nlinarith
  -- values
  have hv : ∀ Y, LstFld Y → P Y = F Y + lst_qval Q Y := fun Y hY => by
    rw [hP Y hY, slq_value hσ.le hY.1 c Q (hop h c)]
  have hv' : ∀ Y, LstFld Y → P' Y = F' Y + lst_qval Q' Y := fun Y hY => by
    rw [hP' Y hY, slq_value hσ.le hY.1 c' Q' (hop (h + 1) c')]
  -- coefficients
  have hbF := lst_br_of_rep hσ.le hσρ hDg hA hF
  have hbK := lst_br_of_rep hσ.le hσρ hDk hA hKin
  have hbQ : LstBr σ A b (lst_qval (M := M) Q) (lst_qval Q') := by
    have h2 := (lst_bq_of_list (M := M) hσ.le hA Q Q' hcap).raw hA
    rwa [← mul_assoc, inv_mul_cancel₀ (lst_dim_pos M).ne', one_mul] at h2
  have hsF := hbF.summable hA
  have hsK := hbK.summable hA
  have hsQ := hbQ.summable hA
  have hsum : ∀ {P F G : (CLeg M.dim → ℝ) → ℝ}, (∀ Y, LstFld Y → P Y = F Y + G Y) →
      (Summable fun rs => |lst_raw M F rs| * quadPacketWeight σ rs) →
      (Summable fun rs => |lst_raw M G rs| * quadPacketWeight σ rs) →
      Summable fun rs => |lst_raw M P rs| * quadPacketWeight σ rs := fun hv h1 h2 =>
    Summable.of_nonneg_of_le (fun rs => mul_nonneg (abs_nonneg _) (hw rs)) (fun rs => by
      rw [slq_raw_add hv, ← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hw rs)) (h1.add h2)
  have a1 : lst_aff M P = lst_aff M F := by
    rw [slq_aff_add hσ.le hv hsF.1 hsQ.1, lst_aff_of_list hσ.le, htr L hLb fam h (hB5 h), add_zero]
  have a2 : lst_aff M P' = lst_aff M F' := by
    rw [slq_aff_add hσ.le hv' hsF.2 hsQ.2, lst_aff_of_list hσ.le, htr L hLb fam (h + 1) (hB5 (h + 1)), add_zero]
  obtain ⟨-, n2, n3⟩ := hnorm M Dg hDg A B hA F F' hF
  refine ⟨a1, a2, by rw [a1, a2]; exact n2, fun S => ?_⟩
  have p1 : ∀ rs, (lst_pack M σ Kin P).coeff rs = (lst_pack M σ Kin F).coeff rs + lst_raw M (lst_qval Q) rs := fun rs => by
    rw [lst_pack_coeff (hsum hv hsF.1 hsQ.1) hsK.1, lst_pack_coeff hsF.1 hsK.1, a1, slq_raw_add hv]; ring
  have p2 : ∀ rs, (lst_pack M σ Kin' P').coeff rs = (lst_pack M σ Kin' F').coeff rs + lst_raw M (lst_qval Q') rs := fun rs => by
    rw [lst_pack_coeff (hsum hv' hsF.2 hsQ.2) hsK.2, lst_pack_coeff hsF.2 hsK.2, a2, slq_raw_add hv']; ring
  calc _ ≤ ∑ rs ∈ S, (pairNorm A ((lst_pack M σ Kin F).coeff rs, (lst_pack M σ Kin' F').coeff rs) * quadPacketWeight σ rs +
          pairNorm A (lst_raw M (lst_qval Q) rs, lst_raw M (lst_qval Q') rs) * quadPacketWeight σ rs) :=
        Finset.sum_le_sum fun rs _ => by
          rw [p1, p2, ← add_mul]
          exact mul_le_mul_of_nonneg_right (pairNorm_add_le hA ((lst_pack M σ Kin F).coeff rs, (lst_pack M σ Kin' F').coeff rs)
            (lst_raw M (lst_qval Q) rs, lst_raw M (lst_qval Q') rs)) (hw rs)
    _ ≤ C * B * (1 + C * B') + b := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (n3 Dk hDk B' Kin Kin' hKin S) (hbQ S)
    _ = _ := by rw [hb]; ring

end PCMMassGap
