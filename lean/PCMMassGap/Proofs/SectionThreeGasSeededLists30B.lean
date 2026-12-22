-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededNormCard30B
public import PCMMassGap.Proofs.SectionThreeGasSeededTests30B
public import PCMMassGap.Proofs.SectionThreeExtractList30B
import Mathlib

/-!
# Section 3, families with seeds: the list terms near the pattern

`v1.tex` lines 896-908 and 1115-1130. Where the mask of a term holds, all chords in a ball that contains its paths are at
most `t`. So a term of degree `n` is at most a constant times `t ^ n`, and the lists at one site are at most a power of
`log H` times `H t ^ 3 + t ^ 2`, which is a small power of `1 / H`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Extract

section Small

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- A color list with its mask is at most `C t ^ 3`. -/
theorem seec_color_small (hT : IsLieFrame M T) {n : ℕ} (hn : 3 ≤ n) {σ : ℝ} (hσ : 0 < σ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (c : ColorList M n σ) (t : ℝ), 0 < t → t ≤ 1 → ∀ (R : ℕ) (q : LatticeSite → M.G),
      |evalColor T c (ballMask M t R q) q| ≤ C * weightedL1Norm c * t ^ 3 := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_c8_monomial hT n
  obtain ⟨C₂, hC₂, h2⟩ := exists_pow_le_exp (64 * n) hσ
  have hw : ∀ p : (Fin n → Fin M.dim) × (Fin n → LatticeSite), 0 ≤ pathWeight σ (pathParam p.2) :=
    fun p => by unfold pathWeight; positivity
  refine ⟨C₁ * C₂, one_le_mul_of_one_le_of_one_le hC₁ hC₂, fun c t ht ht1 R q => ?_⟩
  rw [evalColor_eq_sum (goodMask_ball t R)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ colIdx M.dim n R, |c.coeff p * if ballMask M t R q (pathParam p.2) then
        ∏ i, relCoord M T q (p.2 i) (p.1 i) else 0|
      ≤ ∑ p ∈ colIdx M.dim n R, C₁ * C₂ * t ^ 3 * (|c.coeff p| * pathWeight σ (pathParam p.2)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [abs_mul]
        have h3 : |if ballMask M t R q (pathParam p.2) then ∏ i, relCoord M T q (p.2 i) (p.1 i) else 0| ≤
            C₁ * t ^ 3 * (C₂ * pathWeight σ (pathParam p.2)) := by
          split_ifs with hm
          · have hsm : q ∈ {q | SmallOn M (4 * t) (latticeBall (listMaskRad R (pathParam p.2))) q} :=
              fun e he he' => (hm.2 e he he').trans_lt (by linarith)
            refine ((h1 t ht ht1 p.1 p.2 _ fun i => path_subset_of_mem_ball
              (ball_mono (by unfold listMaskRad; omega) (mem_colIdx.mp hp i))).abs_le hsm).trans ?_
            have h4 : ∏ i, (1 + latNorm (p.2 i)) ^ 64 ≤ C₂ * pathWeight σ (pathParam p.2) := by
              have h5 := one_le_pathParam p.2
              calc ∏ i, (1 + latNorm (p.2 i)) ^ 64 ≤ ∏ _i : Fin n, pathParam p.2 ^ 64 :=
                    prod_le_prod_nonneg _ (fun i _ => by have := latNorm_nonneg (p.2 i); positivity) fun i _ =>
                      pow_le_pow_left₀ (by have := latNorm_nonneg (p.2 i); positivity) (le_pathParam p.2 i) _
                _ = pathParam p.2 ^ (64 * n) := by
                    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
                _ ≤ C₂ * Real.exp (σ * pathParam p.2) := h2 _ (by linarith)
                _ ≤ C₂ * pathWeight σ (pathParam p.2) := by gcongr; exact exp_le_pathWeight σ (by linarith)
            have h6 : t ^ n ≤ t ^ 3 := pow_le_pow_of_le_one ht.le ht1 (by omega)
            have h7 : 0 ≤ ∏ i, (1 + latNorm (p.2 i)) ^ 64 :=
              Finset.prod_nonneg fun i _ => by have := latNorm_nonneg (p.2 i); positivity
            gcongr
          · rw [abs_zero]; have := hw p; positivity
        calc |c.coeff p| * _ ≤ |c.coeff p| * (C₁ * t ^ 3 * (C₂ * pathWeight σ (pathParam p.2))) := by gcongr
          _ = _ := by ring
    _ ≤ C₁ * C₂ * t ^ 3 * weightedL1Norm c := by rw [← Finset.mul_sum]; gcongr; exact sum_coeff_le hw c _
    _ = _ := by ring

/-- A list of packets with its mask is at most `C t ^ 2`. -/
theorem seec_quad_small (hT : IsLieFrame M T) {σ : ℝ} (hσ : 0 < σ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (c : FullQuadCoeffSpace σ) (t : ℝ), 0 < t → t ≤ 1 → ∀ R : ℕ, 1 ≤ R → ∀ q : LatticeSite → M.G,
      |evalQuad T c (ballMask M t R q) q| ≤ C * weightedL1Norm c * t ^ 2 := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_c8_packet hT T
  obtain ⟨C₂, hC₂, h2⟩ := exists_pow_le_exp 128 hσ
  have hw : ∀ p : LatticeSite × LatticeSite, 0 ≤ quadPacketWeight σ p := fun p => (quadPacketWeight_pos σ p).le
  have hwt : ∀ p : LatticeSite × LatticeSite, pairWt p ≤ C₂ * quadPacketWeight σ p := fun p => by
    have h4 : 0 ≤ pairPar p := by
      rw [pairPar_eq]; have := latNorm_nonneg p.1; have := latNorm_nonneg p.2; linarith
    calc pairWt p ≤ pairPar p ^ 128 := pairWt_le_par p
      _ ≤ C₂ * Real.exp (σ * pairPar p) := h2 _ h4
      _ ≤ C₂ * quadPacketWeight σ p := by
          gcongr; exact (exp_le_pathWeight σ h4).trans (pathWeight_le_quad p)
  refine ⟨C₁ * C₂, one_le_mul_of_one_le_of_one_le hC₁ hC₂, fun c t ht ht1 R hR q => ?_⟩
  rw [evalQuad_eq_sum (goodMask_ball t R)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ quadIdx R, |c.coeff p * if ballMask M t R q (pairPar p) then quadPacket M T q p else 0|
      ≤ ∑ p ∈ quadIdx R, C₁ * C₂ * t ^ 2 * (|c.coeff p| * quadPacketWeight σ p) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [abs_mul]
        have h3 : |if ballMask M t R q (pairPar p) then quadPacket M T q p else 0| ≤
            C₁ * t ^ 2 * (C₂ * quadPacketWeight σ p) := by
          split_ifs with hm
          · have hsm : q ∈ {q | SmallOn M (4 * t) (latticeBall (listMaskRad R (pairPar p))) q} :=
              fun e he he' => (hm.2 e he he').trans_lt (by linarith)
            obtain ⟨h5, h6⟩ := Finset.mem_product.mp hp
            have h7 : ∀ (g : Fin 8) {x : LatticeSite}, x ∈ latticeBall R →
                path (squareSym g x) ⊆ latticeBall (listMaskRad R (pairPar p)) := fun g x hx =>
              path_subset_of_mem_ball (ball_mono (by unfold listMaskRad; omega)
                (ball_image_sym R g ▸ Finset.mem_image_of_mem _ hx))
            refine ((h1 t ht ht1 p _ (ball_mono (by unfold listMaskRad; omega)) fun g =>
              ⟨reach_of_path (h7 g h5), reach_of_path (h7 g h6)⟩).abs_le hsm).trans ?_
            gcongr
            exact hwt p
          · rw [abs_zero]; have := hw p; positivity
        calc |c.coeff p| * _ ≤ |c.coeff p| * (C₁ * t ^ 2 * (C₂ * quadPacketWeight σ p)) := by gcongr
          _ = _ := by ring
    _ ≤ C₁ * C₂ * t ^ 2 * weightedL1Norm c := by rw [← Finset.mul_sum]; gcongr; exact sum_coeff_le hw c _
    _ = _ := by ring

/-- The seven lists at one site. -/
theorem seec_lists_small (hT : IsLieFrame M T) {σ : ℝ} (hσ : 0 < σ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (P : CanonLists M σ) (B b t : ℝ), 0 ≤ B → P.CapLe B → 1 ≤ b → 0 < t → t ≤ 1 → ∀ R : ℕ, 1 ≤ R →
      ∀ q : LatticeSite → M.G, |listsAt T P b (ballMask M t R q) q| ≤ C * B * (3 * (b * t ^ 3) + 4 * t ^ 2) := by
  obtain ⟨C₃, hC₃, h3⟩ := seec_color_small hT (n := 3) le_rfl hσ
  obtain ⟨C₄, hC₄, h4⟩ := seec_color_small hT (n := 4) (by norm_num) hσ
  obtain ⟨C₅, hC₅, h5⟩ := seec_color_small hT (n := 5) (by norm_num) hσ
  obtain ⟨C₆, hC₆, h6⟩ := seec_color_small hT (n := 6) (by norm_num) hσ
  obtain ⟨C₂, hC₂, h2⟩ := seec_quad_small hT hσ
  refine ⟨C₂ + C₃ + C₄ + C₅ + C₆, by linarith, fun P B b t hB hP hb ht ht1 R hR q => ?_⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hP
  set C := C₂ + C₃ + C₄ + C₅ + C₆ with hC
  have hb0 : 0 < b := by linarith
  have ht3 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have key : ∀ {x C' N s : ℝ}, |x| ≤ C' * N * s → 0 ≤ C' → C' ≤ C → N ≤ B → 0 ≤ s → |x| ≤ C * B * s := by
    intro x C' N s hx h0 h1 hN hs
    refine hx.trans (mul_le_mul_of_nonneg_right ?_ hs)
    exact (mul_le_mul_of_nonneg_left hN h0).trans (mul_le_mul_of_nonneg_right h1 hB)
  have e1 := key (h4 P.P4 t ht ht1 R q) (by linarith) (by linarith) p1 (by positivity)
  have e2 := key (h2 P.I2 t ht ht1 R hR q) (by linarith) (by linarith) p2 (by positivity)
  have e3 := key (h5 P.P5 t ht ht1 R q) (by linarith) (by linarith) p3 (by positivity)
  have e4 := key (h3 P.I3 t ht ht1 R q) (by linarith) (by linarith) p4 (by positivity)
  have e5 := key (h6 P.P6 t ht ht1 R q) (by linarith) (by linarith) p5 (by positivity)
  have e6 := key (h4 P.I4 t ht ht1 R q) (by linarith) (by linarith) p6 (by positivity)
  have e7 := key (h2 P.J2 t ht ht1 R hR q) (by linarith) (by linarith) p7 (by positivity)
  have hCB : 0 ≤ C * B := mul_nonneg (by linarith) hB
  have hmul : ∀ {x : ℝ}, |x| ≤ C * B * t ^ 3 → |b * x| ≤ C * B * (b * t ^ 3) := fun {x} hx => by
    rw [abs_mul, abs_of_pos hb0]
    calc b * |x| ≤ b * (C * B * t ^ 3) := mul_le_mul_of_nonneg_left hx hb0.le
      _ = _ := by ring
  have hinv : ∀ {x : ℝ}, |x| ≤ C * B * t ^ 2 → |b⁻¹ * x| ≤ C * B * t ^ 2 := fun {x} hx => by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hb0)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hb)).trans hx
  have ht32 : C * B * t ^ 3 ≤ C * B * t ^ 2 := mul_le_mul_of_nonneg_left ht3 hCB
  have f1 := hmul e1
  have f3 := hmul e3
  have f5 := hmul e5
  have f7 := hinv e7
  unfold listsAt
  rw [abs_le] at *
  constructor <;> linarith [f1.1, f1.2, f3.1, f3.2, f5.1, f5.2, f7.1, f7.2, e2.1, e2.2, e4.1, e4.2, e6.1, e6.2]

end Small

/-- The constant of `seec_lists_small`, as a function of the data of a step. -/
noncomputable def seecList {M : PCMGroupRep} {σ : ℝ} (hσ : 0 < σ) (𝒟 : GasData M σ) : ℝ :=
  if h : IsLieFrame M 𝒟.T then (seec_lists_small h hσ).choose else 0

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ)

include hT hd0 hd0_lt hσ in
/-- The list terms near the pattern are small, by their masks. -/
theorem see_core_lists : GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ (Pt : Finset (Seed m 𝒟.L)) (q : TorusConfig M (m * 𝒟.L)), |𝒟.seeLists m Pt q| ≤ Pt.card := by
  refine ((see_reg hT).and (see_const (fun 𝒟 => seecList hσ 𝒟) fun _ _ _ _ _ _ _ => rfl)).mono ?_
  rintro 𝒟 ⟨h, h3⟩ m _ hm Pt q
  have hl := h.ell_big
  have h0 : 0 < 𝒟.ell := by linarith
  unfold seecList at h3
  rw [dite_eq_left h.frame] at h3
  obtain ⟨hC1, hC⟩ := (seec_lists_small h.frame hσ).choose_spec
  set C := (seec_lists_small h.frame hσ).choose
  have hp1 : 𝒟.ell ^ 8 ≤ 𝒟.p := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans h.p_lo
  have hp0 : 1 ≤ 𝒟.p := (one_le_pow₀ (by linarith)).trans hp1
  have hp4 : 𝒟.p ^ 4 ≤ Real.exp (𝒟.ell / 100) := (pow_le_pow_right₀ hp0 (by norm_num)).trans h.p_hi
  set E := Real.exp (-(𝒟.ell / 2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE4 : E * 𝒟.p ^ 4 ≤ 1 := by
    calc E * 𝒟.p ^ 4 ≤ E * Real.exp (𝒟.ell / 100) := mul_le_mul_of_nonneg_left hp4 hE0.le
      _ = Real.exp (-(𝒟.ell / 2) + 𝒟.ell / 100) := (Real.exp_add _ _).symm
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have ht : 𝒟.t = E * 𝒟.p := h.t_eq
  have ht0 : 0 < 𝒟.t := by rw [ht]; positivity
  have ht1 : 𝒟.t ≤ 1 := by
    rw [ht]
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ hp0 (by norm_num)) hE0.le).trans hE4
  have hHE : 𝒟.H * E ^ 2 = 1 := by
    rw [h.H_eq, hE, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
    push_cast; ring
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hH1 : 2 ≤ 𝒟.H := by
    rw [h.H_eq]; linarith [Real.add_one_le_exp 𝒟.ell]
  have hb1 : 1 ≤ 𝒟.b := by linarith [h.b_lo]
  have hR : 1 ≤ 𝒟.R := by
    have : (1 : ℝ) ≤ 𝒟.R := (one_le_pow₀ (by linarith)).trans h.R_lo
    exact_mod_cast this
  have hbt : 𝒟.b * 𝒟.t ^ 3 ≤ 2 * (E * 𝒟.p ^ 3) := by
    calc 𝒟.b * 𝒟.t ^ 3 ≤ 2 * 𝒟.H * 𝒟.t ^ 3 := mul_le_mul_of_nonneg_right h.b_hi (by positivity)
      _ = 2 * ((𝒟.H * E ^ 2) * (E * 𝒟.p ^ 3)) := by rw [ht]; ring
      _ = _ := by rw [hHE, one_mul]
  have htt : 𝒟.t ^ 2 ≤ E * 𝒟.p ^ 3 := by
    calc 𝒟.t ^ 2 = E * E * 𝒟.p ^ 2 := by rw [ht]; ring
      _ ≤ E * 1 * 𝒟.p ^ 3 := by
          gcongr
          norm_num
      _ = _ := by ring
  have hterm : ∀ x : TorusSite (m * 𝒟.L), |listsAt 𝒟.T 𝒟.lists 𝒟.b (ballMask M 𝒟.t 𝒟.R (anchoredCfg q x))
      (anchoredCfg q x)| ≤ 10 * 𝒟.ell ^ 2 * (E * 𝒟.p ^ 3) := fun x => by
    refine (hC 𝒟.lists 𝒟.ell 𝒟.b 𝒟.t h0.le h.lists hb1 ht0 ht1 𝒟.R hR _).trans ?_
    calc C * 𝒟.ell * (3 * (𝒟.b * 𝒟.t ^ 3) + 4 * 𝒟.t ^ 2)
        ≤ 𝒟.ell * 𝒟.ell * (3 * (2 * (E * 𝒟.p ^ 3)) + 4 * (E * 𝒟.p ^ 3)) := by gcongr
      _ = _ := by ring
  unfold GasData.seeLists
  rw [← Finset.sum_filter]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => hterm x).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hn : (0 : ℝ) ≤ Pt.card := Nat.cast_nonneg _
  calc _ ≤ 𝒟.ell ^ 5 * Pt.card * (10 * 𝒟.ell ^ 2 * (E * 𝒟.p ^ 3)) :=
        mul_le_mul_of_nonneg_right (seec_card_near h m Pt (by norm_num) (by norm_num)) (by positivity)
    _ = 10 * 𝒟.ell ^ 7 * (E * 𝒟.p ^ 3) * Pt.card := by ring
    _ ≤ 𝒟.p * (E * 𝒟.p ^ 3) * Pt.card := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans ?_ hp1) (by positivity)) hn
        calc 10 * 𝒟.ell ^ 7 ≤ 𝒟.ell * 𝒟.ell ^ 7 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by ring
    _ = E * 𝒟.p ^ 4 * Pt.card := by ring
    _ ≤ 1 * Pt.card := mul_le_mul_of_nonneg_right hE4 hn
    _ = _ := one_mul _

end

end PCMMassGap
