-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededHard30B
public import PCMMassGap.Proofs.SectionThreeGasExactCore30B
import Mathlib

/-!
# Section 3, families with seeds: reading ranges at the fine scale

* `see_exa_scales`: the relations between the scales that the exact statements use.
* `see_mean_far`: farther than `4 R` from the pattern the predicted angle is that of the empty pattern.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

/-- Far bonds always pass a mask, with room. -/
theorem see_mask_far (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ k : ℕ, 𝒟.ell ^ 2 / 1000 ≤ k →
      2 * Real.sqrt (M.repDim : ℝ) ≤ 𝒟.t' * Real.exp ((k : ℝ) / maskLen 𝒟.fam) ∧
        2 * Real.sqrt (M.repDim : ℝ) ≤ 𝒟.t * Real.exp ((k : ℝ) / maskLen 𝒟.fam) := by
  refine ((see_reg hT).and ((see_const (fun 𝒟 => 2 * Real.sqrt (M.repDim : ℝ)) fun _ _ _ _ _ _ _ => rfl).and
    (see_const (fun 𝒟 => 1000 * |maskLen 𝒟.fam|) fun _ _ _ _ _ _ _ => rfl))).mono ?_
  rintro 𝒟 ⟨hreg, h1, h2⟩ k hk
  obtain ⟨hl, -, hp1, -, -, ht0, ht'0, -, -⟩ := see_nums hreg
  have hml : 0 < maskLen 𝒟.fam := by unfold maskLen; have := 𝒟.fam.hm_op; positivity
  rw [abs_of_pos hml] at h2
  have h4 : 𝒟.ell ≤ (k : ℝ) / maskLen 𝒟.fam := by
    rw [le_div_iff₀ hml]
    nlinarith
  have h5 : 2 * (2 * Real.sqrt (M.repDim : ℝ)) ≤ 𝒟.t * Real.exp ((k : ℝ) / maskLen 𝒟.fam) := by
    calc 2 * (2 * Real.sqrt (M.repDim : ℝ)) ≤ 2 * 𝒟.ell := by linarith
      _ ≤ Real.exp (𝒟.ell / 2) := by
          have := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ 𝒟.ell / 2)
          nlinarith
      _ ≤ 𝒟.p * Real.exp (𝒟.ell / 2) := le_mul_of_one_le_left (Real.exp_pos _).le hp1
      _ = 𝒟.t * Real.exp 𝒟.ell := by
          rw [hreg.t_eq, mul_comm (Real.exp _) 𝒟.p, mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h4) ht0.le
  have h6 : 0 ≤ Real.sqrt (M.repDim : ℝ) := Real.sqrt_nonneg _
  refine ⟨?_, by linarith⟩
  have h7 := mul_le_mul_of_nonneg_right hreg.t_le (Real.exp_pos ((k : ℝ) / maskLen 𝒟.fam)).le
  linarith

/-- **The relations between the scales of the exact statements.** -/
theorem see_exa_scales (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} : GasRegime M hM T ch K d0 σ fun 𝒟 => exa_Scales 𝒟 := by
  refine (((see_reg hT).and (see_mask_far M hM T hT ch K)).and ((hit_facts M hM T ch K d0 σ).and
    (see_const (fun 𝒟 => 10 ^ 6 * (𝒟.L : ℝ)) fun _ _ _ _ _ _ _ => rfl))).mono ?_
  rintro 𝒟 ⟨⟨hreg, hmask⟩, hfac, hL⟩
  obtain ⟨hl, -, -, -, -, ht0, ht'0, -, -⟩ := see_nums hreg
  have hL18 : 2 ^ 18 ≤ 𝒟.L := hfac.L_ge
  have hR1 : (𝒟.ell : ℝ) ^ 2 ≤ 𝒟.R := hreg.R_lo
  have hRL : 10 ^ 6 * 𝒟.L ≤ 𝒟.R := by
    have h1 : (10 ^ 6 * (𝒟.L : ℝ)) ≤ 𝒟.R := by nlinarith
    exact_mod_cast h1
  have hRR : 𝒟.R ≤ 2 * 𝒟.R' := by exact_mod_cast hreg.R'_lo
  have hR'R := hreg.R'_hi
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ht0, ht'0⟩
  · unfold kernelRange; omega
  · unfold exa_e; omega
  · unfold exa_e
    have h2 : 𝒟.R ≤ 180 * (𝒟.R' / 60) := by omega
    nlinarith [Nat.mul_le_mul_left (𝒟.R' / 60) hL18]
  · intro k hk
    refine (hmask k ?_).1
    have h3 : 𝒟.R ≤ 240 * k := by unfold exa_e at hk; omega
    have h4 : (𝒟.R : ℝ) ≤ 240 * k := by exact_mod_cast h3
    nlinarith
  · intro k hk
    refine (hmask k ?_).2
    have h4 : (𝒟.R : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith

section Far

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (m : ℕ) [NeZero m]

/-- Moving away from a seed. -/
lemma see_near_step {Pt : Finset (Seed m 𝒟.L)} {r r' : ℕ} {s : ℕ} {B : Finset (TorusSite (m * 𝒟.L))}
    {z x : TorusSite (m * 𝒟.L)} (hz : z ∈ B) (hd : torusSiteDist (m * 𝒟.L) z x ≤ s) (hr : r * 𝒟.R + s ≤ r' * 𝒟.R)
    (h : 𝒟.near m Pt r {x}) : 𝒟.near m Pt r' B := by
  obtain ⟨c, hc, y, hy, w, hw, h1⟩ := h
  rw [Finset.mem_singleton.mp hy, exa_L1] at h1
  refine ⟨c, hc, z, hz, w, hw, ?_⟩
  rw [exa_L1]
  have h2 : torusSiteDist (m * 𝒟.L) x w ≤ r * 𝒟.R := by exact_mod_cast h1
  have h3 := torusSiteDist_triangle (m * 𝒟.L) z x w
  exact_mod_cast (show torusSiteDist (m * 𝒟.L) z w ≤ r' * 𝒟.R by omega)

lemma see_not_hole {Pt : Finset (Seed m 𝒟.L)} {r' s : ℕ} {B : Finset (TorusSite (m * 𝒟.L))}
    {z x : TorusSite (m * 𝒟.L)} (hz : z ∈ B) (hd : torusSiteDist (m * 𝒟.L) z x ≤ s) (hr : 3 * 𝒟.R + s ≤ r' * 𝒟.R)
    (h : ¬𝒟.near m Pt r' B) : x ∉ 𝒟.hole m Pt := fun hx =>
  h (see_near_step m (r := 3) hz hd hr (by exact_mod_cast (Finset.mem_filter.mp hx).2))

lemma see_not_hole_empty (x : TorusSite (m * 𝒟.L)) : x ∉ 𝒟.hole m ∅ := by
  rw [GasData.hole_empty]; exact Finset.notMem_empty x

/-- A row reads the sites within the range of the kernels from its cell. -/
lemma see_rowMat_fine (hL : 6 ≤ 𝒟.L) {i : GasData.Row m 𝒟.L} {x : TorusSite (m * 𝒟.L)} (h : 𝒟.rowMat m i x ≠ 0) :
    ∃ z ∈ GasData.rowCell i, torusSiteDist (m * 𝒟.L) z x ≤ kernelRange 𝒟.R := by
  rcases i with f | o
  · obtain ⟨y, rfl⟩ := (vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m * 𝒟.L)) f.1).surjective x
    have h1 := exa_rowMat_inl 𝒟 m f y
    rw [show vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m * 𝒟.L)) f.1 y = fineTurn m 𝒟.L f.1 y from rfl, h1] at h
    refine ⟨fineTurn m 𝒟.L f.1 f.2.2, Finset.mem_singleton_self _, ?_⟩
    rw [show vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m * 𝒟.L)) f.1 y = fineTurn m 𝒟.L f.1 y from rfl,
      exa_Sim.exa_dist_turnF]
    exact exa_kerX_supp (i := f.2.1) (y₀ := f.2.2) (right_ne_zero_of_mul h)
  · have h1 : torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) x ≠ 0 := by
      intro h0; apply h; simp [GasData.rowMat, h0]
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, exa_torusQ_supp hL h1⟩, ?_⟩
    rw [torusSiteDist_self]; exact Nat.zero_le _

/-- The window covariance away from the pattern. -/
lemma see_winCov_far {Pt : Finset (Seed m 𝒟.L)} {x y : TorusSite (m * 𝒟.L)}
    (hx : ∀ z, torusSiteDist (m * 𝒟.L) x z ≤ kernelRange 𝒟.R → z ∉ 𝒟.hole m Pt)
    (hy : ∀ z, torusSiteDist (m * 𝒟.L) y z ≤ kernelRange 𝒟.R → z ∉ 𝒟.hole m Pt) :
    𝒟.winCov m Pt x y = 𝒟.winCov m ∅ x y := by
  have hwin : ∀ y : TorusSite (m * 𝒟.L), (∀ z, torusSiteDist (m * 𝒟.L) y z ≤ kernelRange 𝒟.R → z ∉ 𝒟.hole m Pt) →
      exa_win 𝒟 m (𝒟.hole m Pt) (kernelRange 𝒟.R) y = exa_win 𝒟 m (𝒟.hole m ∅) (kernelRange 𝒟.R) y := by
    intro y hy
    refine Finset.filter_congr fun z _ => and_congr_left fun hz => ?_
    rw [exa_L1, Nat.cast_le] at hz
    exact iff_of_true (hy z hz) (see_not_hole_empty m z)
  have h0 : ∀ y : TorusSite (m * 𝒟.L), torusSiteDist (m * 𝒟.L) y y ≤ kernelRange 𝒟.R := fun y => by
    rw [torusSiteDist_self]; exact Nat.zero_le _
  rw [exa_winCov_eq, exa_winCov_eq, hwin x hx, hwin y hy]
  simp only [hx x (h0 x), hy y (h0 y), see_not_hole_empty m]

/-- **The predicted angle away from the pattern.** -/
theorem see_mean_far (h𝒟 : exa_Scales 𝒟) {Pt : Finset (Seed m 𝒟.L)} {x : TorusSite (m * 𝒟.L)}
    (hx : ¬𝒟.near m Pt 4 {x}) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) :
    𝒟.mean m Pt V u x = 𝒟.mean m ∅ V u x := by
  have hkr := h𝒟.kr'
  have hRg := h𝒟.R_ge
  have hL := h𝒟.L_ge
  -- no frozen site within 10 kernel ranges
  have hno : ∀ z, torusSiteDist (m * 𝒟.L) x z ≤ 10 * kernelRange 𝒟.R → z ∉ 𝒟.hole m Pt := fun z hz =>
    see_not_hole m (r' := 4) (Finset.mem_singleton_self x) hz (by omega) (by exact_mod_cast hx)
  funext a
  unfold GasData.mean
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : torusSiteDist (m * 𝒟.L) x y ≤ kernelRange 𝒟.R
  swap
  · have h1 : ∀ P, 𝒟.winCov m P x y = 0 := fun P => by
      by_contra h2; exact hy (exa_winCov_supp 𝒟 m h2).1
    rw [h1, h1, zero_mul, zero_mul]
  have hcov : 𝒟.winCov m Pt x y = 𝒟.winCov m ∅ x y := see_winCov_far m (fun z hz => hno z (by omega)) fun z hz =>
    hno z (by have := torusSiteDist_triangle (m * 𝒟.L) x y z; omega)
  rw [hcov]
  congr 1
  unfold GasData.gradRow
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : 𝒟.rowMat m i y = 0
  · rw [hi, zero_mul, zero_mul]
  congr 1
  obtain ⟨z, hz, hzy⟩ := see_rowMat_fine m hL hi
  have hxz : torusSiteDist (m * 𝒟.L) x z ≤ 2 * kernelRange 𝒟.R := by
    have h2 := torusSiteDist_triangle (m * 𝒟.L) x y z
    rw [torusSiteDist_symm (m * 𝒟.L) y z] at h2
    omega
  -- all sites of the cell are close
  have hcell : ∀ w ∈ GasData.rowCell i, torusSiteDist (m * 𝒟.L) x w ≤ 4 * kernelRange 𝒟.R := by
    intro w hw
    have hzw : torusSiteDist (m * 𝒟.L) z w ≤ 2 * 𝒟.L := by
      rcases i with f | o
      · rw [Finset.mem_singleton.mp hz, Finset.mem_singleton.mp hw, torusSiteDist_self]; exact Nat.zero_le _
      · refine exa_same_block ?_
        rw [(Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp hw).2]
    have h3 := torusSiteDist_triangle (m * 𝒟.L) x z w
    have h4 := h𝒟.range
    omega
  have hsel : 𝒟.selRow m Pt i := by
    intro s hs hw
    obtain ⟨w, hw, c, hc, hd⟩ := hw
    refine hx ⟨s, hs, x, Finset.mem_singleton_self x, c, hc, ?_⟩
    rw [exa_L1] at hd ⊢
    have h5 := hcell w hw
    have h6 := torusSiteDist_triangle (m * 𝒟.L) x w c
    have h7 : (torusSiteDist (m * 𝒟.L) x c : ℝ) ≤ torusSiteDist (m * 𝒟.L) x w + torusSiteDist (m * 𝒟.L) w c := by
      exact_mod_cast h6
    have h8 : (torusSiteDist (m * 𝒟.L) x w : ℝ) ≤ 4 * kernelRange 𝒟.R := by exact_mod_cast h5
    have h9 : (1000 * kernelRange 𝒟.R : ℝ) ≤ 𝒟.R := by exact_mod_cast hkr
    linarith
  have hsel0 : 𝒟.selRow m ∅ i := fun s hs => absurd hs (Finset.notMem_empty s)
  have hlin : ∀ P, (∀ w, torusSiteDist (m * 𝒟.L) x w ≤ 10 * kernelRange 𝒟.R → w ∉ 𝒟.hole m P) →
      𝒟.linRow m (𝒟.holeAngle m P V u) i a = 0 := by
    intro P hP
    rw [exa_linRow_eq]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hw : 𝒟.rowMat m i w = 0
    · rw [hw, zero_mul]
    obtain ⟨z', hz', hz'w⟩ := see_rowMat_fine m hL hw
    have h10 : w ∉ 𝒟.hole m P := hP w (by
      have := torusSiteDist_triangle (m * 𝒟.L) x z' w
      have := hcell z' hz'
      omega)
    unfold GasData.holeAngle
    rw [ite_eq_right h10, mul_zero]
  show (if 𝒟.selRow m Pt i then _ else (0 : ℝ)) = if 𝒟.selRow m ∅ i then _ else (0 : ℝ)
  rw [ite_eq_left hsel, ite_eq_left hsel0, hlin Pt hno, hlin ∅ fun w _ => see_not_hole_empty m w]

end Far

end PCMMassGap
