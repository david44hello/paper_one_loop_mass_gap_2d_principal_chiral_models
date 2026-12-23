-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeReserveExp30B
public import PCMMassGap.Proofs.SectionThreeReserveMean30B
public import PCMMassGap.Proofs.SectionThreeReserveGram30B
import PCMMassGap.Proofs.SectionThreeStepTests30B
import Mathlib

/-!
# Section 3, the core reserve: the selected rows

`v1.tex` lines 974-990, `[SharpO4, Lemma C.1, Appendix C.3]`. Farther than `5 R / 2` from the seeds the masks
are enabled, the clipping is absent, the block means use the smooth branch, and all angles are small. The
actual row then differs from its affine row by `C_L R t²`.

* `rowF_selected`, `rowB_selected`: the actual row is at least its affine square minus `selErr`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

set_option linter.unusedSectionVars false

/-- Size of `exp ξ - 1` for `|ξ| ≤ κ t`. -/
noncomputable def angC (CE κ : ℝ) : ℝ := κ + CE * κ ^ 2

/-- Distance between a selected row and its affine row. -/
noncomputable def selE₁ (c CE κ CQ R t : ℝ) : ℝ :=
  (c * (angC CE κ * (1 + 2 * angC CE κ + R)) + CQ) * t ^ 2

/-- Size of a selected row. -/
noncomputable def selE₂ (c W t : ℝ) : ℝ := (11 * c ^ 2 + 2 * W) * t

/-- Loss of a selected row against its affine square, of order `t³`. -/
noncomputable def selErr (d : ℕ) (c CE κ CQ W R t : ℝ) : ℝ :=
  d * (2 * selE₂ c W t * selE₁ c CE κ CQ R t + selE₁ c CE κ CQ R t ^ 2) / 2

lemma eq_zero_of_fnormSq_zero {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (h : frobNormSq A = 0) : A = 0 := by
  rw [frobNormSq_eq_sum_normSq] at h
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (A j i)).mp h j (Finset.mem_univ j)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (A i j)).mp h1 i
    (Finset.mem_univ i)
  simpa using Complex.normSq_eq_zero.mp h2

open StepModel

namespace ReserveCtx

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} {𝒮 : StepModel M L σ} {m : ℕ} [NeZero m]
  {W t τ R r : ℝ} {V : TorusConfig M m} {q : TorusConfig M (m * L)} {tag : TorusSite m → Fin L × Fin L}
  {Cp : Finset (Seed m L)} (C : ReserveCtx 𝒮 m W t τ R r V q tag Cp)

/-! ### 1. No clipping and no failed mask -/

include C

/-- Bonds near the component but not at a seed are short. -/
lemma short_of_far {b : TorusBond (m * L)} (hb : NearC Cp (14 * R) b.1) (hfar : ¬NearC Cp 0 b.1) :
    torusBondChord M (m * L) q b ≤ t / 2 := by
  by_contra hc
  exact hfar (nearC_of_mem (C.long_mem hb (not_le.mp hc)) (by simp [seedSites, bondEnd1]) le_rfl)

/-- The turned bonds near a selected row are short. -/
lemma turned_short {g : Fin 8} {x : TorusSite (m * L)} (h5 : NearC Cp (5 * R) (fineTurn m L g x))
    (hfar : ¬NearC Cp (2 * R) (fineTurn m L g x)) {b : TorusBond (m * L)}
    (hd : torusL1Dist (m * L) x b.1 ≤ R / 1000 + 1) :
    torusBondChord M (m * L) (fun y => q (fineTurn m L g y)) b ≤ t / 2 := by
  have hR := C.R_ge
  rw [← fBond_chord]
  have h1 : torusL1Dist (m * L) (fineTurn m L g x) (fBond m L g b).1 ≤ R / 1000 + 2 := by
    have h2 := torusL1Dist_tri (m * L) (fineTurn m L g x) (fineTurn m L g b.1) (fBond m L g b).1
    rw [torusL1Dist_fineTurn] at h2
    linarith [fBond_dist (m := m) (L := L) g b]
  refine C.short_of_far (h5.step h1 (by linarith)) fun hc => hfar ?_
  rw [torusL1Dist_symm] at h1
  exact hc.step h1 (by linarith)

lemma fineMask_of_far {f : FineRow m L} (h5 : NearC Cp (5 * R) (fineTurn m L f.1 f.2.2))
    (hfar : ¬NearC Cp (2 * R) (fineTurn m L f.1 f.2.2)) : 𝒮.fineMask m t q f := by
  have ht := C.t_pos
  by_contra hc
  unfold StepModel.fineMask printedBondMask at hc
  simp only [decide_eq_true_eq, not_forall, not_le] at hc
  obtain ⟨b, hb⟩ := hc
  have h1 := C.mask_witness_near (by linarith : t / 2 ≤ t) _ hb
  have h2 := torusL1Dist_le_symmBondDist (m * L) (f.2.2, decide (f.2.1 = 3)) b
  have h3 := C.turned_short h5 hfar (b := b) (by have := C.R_div_le; simp only at h2; linarith)
  have hlen : 0 < maskLen 𝒮.fam := by unfold maskLen; have := 𝒮.fam.hm_op; positivity
  have h4 : t ≤ t * Real.exp ((symmBondDist (m * L) (f.2.2, decide (f.2.1 = 3)) b : ℝ) / maskLen 𝒮.fam) :=
    le_mul_of_one_le_right ht.le (Real.one_le_exp (by positivity))
  linarith

/-- On a selected row the energy is a full square. -/
lemma rowF_eq_sq (d0 : ℝ) {f : FineRow m L} (h5 : NearC Cp (5 * R) (fineTurn m L f.1 f.2.2))
    (hfar : ¬NearC Cp (2 * R) (fineTurn m L f.1 f.2.2)) :
    𝒮.rowF m d0 t τ V q f = frobNormSq (𝒮.fineStack m q f - 𝒮.nuOf m (𝒮.zeta m τ V) f) / 2 ∧
      fnorm (𝒮.fineStack m q f) ≤ 2 * opC 𝒮.fam * t := by
  have ht := C.t_pos
  have hR := C.R_ge
  have hC1 := one_le_opC 𝒮.fam
  have hmask := C.fineMask_of_far h5 hfar
  obtain ⟨g, i, x⟩ := f
  have hrow : 𝒮.rowEnergy d0 t (((i : Fin 4) : ℕ) < 2) (𝒮.fineMask m t q (g, i, x)) (𝒮.fineStack m q (g, i, x)) =
      frobNormSq (𝒮.fineStack m q (g, i, x)) / 2 ∧ fnorm (𝒮.fineStack m q (g, i, x)) ≤ 2 * opC 𝒮.fam * t := by
    unfold StepModel.rowEnergy
    by_cases hi : (i : ℕ) < 2
    · have hi2 : i = dirIdx (decide (i = 1)) := by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> decide
      have h1 := C.rowChord_fine g (decide (i = 1)) x
      rw [← hi2, fBond_chord] at h1
      have h2 := C.turned_short h5 hfar (b := (x, decide (i = 1)))
        (by rw [torusL1Dist_self]; linarith)
      rw [← h1] at h2
      refine ⟨by simp only [hi, ite_true]; rw [ite_eq_left (by linarith)], ?_⟩
      rw [𝒮.fnorm_eq_rowChord]
      have h3 := mul_le_of_le_one_left (𝒮.rowChord_nonneg (𝒮.fineStack m q (g, i, x))) 𝒮.sqrt_c0_le_one
      nlinarith
    · refine ⟨by simp only [hi, ite_false, hmask, ite_true], ?_⟩
      obtain ⟨j, rfl⟩ := StepModel.exists_aux hi
      have h1 := 𝒮.fineStack_tail m C.cut C.r_nonneg q (g, ⟨j.1 + 2, by omega⟩, x)
      have h2 : fnorm (𝒮.full.fineStack m q (g, ⟨j.1 + 2, by omega⟩, x)) ≤
          2 * Real.exp 𝒮.fam.m_op * 𝒮.fam.C_M * t := by
        unfold StepModel.fineStack
        refine (StepModel.fnorm_rowWeight_smul_le _).trans ?_
        simp_rw [StepModel.kerX_full_eq]
        refine auxRow_masked_le 𝒮.fam (m * L) 𝒮.h j x (fun y => q (fineTurn m L g y)) ht.le ?_
        unfold StepModel.fineMask at hmask
        rwa [StepModel.aux_index_decide] at hmask
      have h3 : 2 * Real.exp 𝒮.fam.m_op * 𝒮.fam.C_M ≤ opC 𝒮.fam := by
        unfold opC
        have h1 := Real.exp_pos 𝒮.fam.m_op
        have h2 := 𝒮.fam.hC_M
        nlinarith [mul_nonneg h1.le h2]
      have h4 := mul_le_mul_of_nonneg_right h3 ht.le
      have h5 := fnorm_add_le (𝒮.fineStack m q (g, ⟨j.1 + 2, by omega⟩, x) -
        𝒮.full.fineStack m q (g, ⟨j.1 + 2, by omega⟩, x)) (𝒮.full.fineStack m q (g, ⟨j.1 + 2, by omega⟩, x))
      rw [sub_add_cancel] at h5
      have h6 := mul_le_mul_of_nonneg_left C.tail_le (opC_pos 𝒮.fam).le
      linarith
  refine ⟨?_, hrow.2⟩
  unfold StepModel.rowF
  simp only
  rw [hrow.1, frobNormSq_sub_t]
  ring

/-- `ν` of a selected row reads the unclipped stack only. -/
lemma nuOf_selected {f : FineRow m L} (h5 : NearC Cp (5 * R) (fineTurn m L f.1 f.2.2))
    (hfar : ¬NearC Cp (2 * R) (fineTurn m L f.1 f.2.2)) :
    𝒮.nuOf m (𝒮.zeta m τ V) f = 𝒮.nuOf m (𝒮.coarseStack m V) f := by
  have hR := C.R_ge
  have hLR := C.L_le
  have hrR := C.r_le
  unfold StepModel.nuOf
  refine Finset.sum_congr rfl fun E _ => ?_
  by_cases hk : 𝒮.kerMf m f.2 E = 0
  · rw [hk]; simp
  · congr 1
    have h1 := 𝒮.kerMf_supp m C.cut hk
    have h2 : torusL1Dist (m * L) (fineTurn m L f.1 f.2.2) (blockCorner m L (coarseTurn m f.1 E.2)) ≤
        r + 3 * L := by
      have h3 := torusL1Dist_tri (m * L) (fineTurn m L f.1 f.2.2) (fineTurn m L f.1 (blockCorner m L E.2))
        (blockCorner m L (coarseTurn m f.1 E.2))
      rw [torusL1Dist_fineTurn] at h3
      linarith [torusL1Dist_turn_corner (m := m) (L := L) f.1 E.2]
    refine (C.zeta_eq_of_far (E := (f.1, E)) ?_ ?_).1
    · exact (h5.step h2 (by linarith)).nearB'
    · intro hc
      rw [torusL1Dist_symm] at h2
      exact hfar ((hc.corner (ρ' := R + 2 * L) le_rfl).step h2 (by linarith))

lemma wOf_selected {o : ObsRow m} (h5 : NearB Cp (5 * R) (coarseTurn m o.1 o.2))
    (hfar : ¬NearB Cp (2 * R) (coarseTurn m o.1 o.2)) :
    𝒮.wOf m (𝒮.zeta m τ V) o = 𝒮.wOf m (𝒮.coarseStack m V) o := by
  have hR := C.R_ge
  have hLR := C.L_le
  have hrR := C.r_le
  unfold StepModel.wOf
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [StepModel.kerMc_eq]
  by_cases hk : 𝒮.kerX' m E o.2 = 0
  · rw [hk]; simp
  · congr 1
    have h1 := 𝒮.kerX'_supp m C.cut hk
    have h2 : torusL1Dist (m * L) (blockCorner m L (coarseTurn m o.1 E.2))
        (blockCorner m L (coarseTurn m o.1 o.2)) ≤ r := by
      refine (torusL1Dist_corner_corner _ _).trans ?_
      rw [torusL1Dist_coarseTurn]; exact h1
    refine (C.zeta_eq_of_far (E := (o.1, E)) ?_ ?_).1
    · rw [torusL1Dist_symm] at h2
      exact ((h5.corner (ρ' := 5 * R + 2 * L) le_rfl).step h2 (by linarith)).nearB'
    · intro hc
      exact hfar ((hc.corner (ρ' := R + 2 * L) le_rfl).step h2 (by linarith)).nearB'

omit C

/-! ### 2. The angles -/

section Angles

variable (hT : IsLieFrame M 𝒮.T) {CE κ : ℝ} (hCE0 : 0 ≤ CE)
  (hCE : ∀ y : Fin M.dim → ℝ, fnorm (M.ρ (expG M 𝒮.T y) - (1 + ∑ a, (y a : ℂ) • 𝒮.T a)) ≤ CE * ∑ a, y a ^ 2)
  (hκ : 0 ≤ κ) {ξ : TorusSite (m * L) → Fin M.dim → ℝ}

include hT hCE0 hCE hκ

lemma fnorm_exp_sub_one {y : Fin M.dim → ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy : ∑ a, y a ^ 2 ≤ (κ * t) ^ 2) :
    fnorm (M.ρ (expG M 𝒮.T y) - (1 + ∑ a, (y a : ℂ) • 𝒮.T a)) ≤ CE * κ ^ 2 * t ^ 2 ∧
    fnorm (M.ρ (expG M 𝒮.T y) - 1) ≤ angC CE κ * t := by
  have h1 : fnorm (M.ρ (expG M 𝒮.T y) - (1 + ∑ a, (y a : ℂ) • 𝒮.T a)) ≤ CE * κ ^ 2 * t ^ 2 := by
    refine (hCE y).trans ((mul_le_mul_of_nonneg_left hy hCE0).trans (le_of_eq (by ring)))
  refine ⟨h1, ?_⟩
  have h2 : fnorm (∑ a, (y a : ℂ) • 𝒮.T a) ≤ κ * t := by
    refine fnorm_le_of_sq_le (by positivity) ?_
    rwa [show frobNormSq (∑ a, (y a : ℂ) • 𝒮.T a) = ∑ a, y a ^ 2 from by
      have h3 : ∀ a, frobInner (𝒮.T a) (∑ b, (y b : ℂ) • 𝒮.T b) = y a := coord_lin hT y
      change frobInner _ _ = _
      rw [frobInner_sum_left_t]
      exact Finset.sum_congr rfl fun a _ => by rw [frobInner_smul_left_t, h3]; ring]
  have h3 := fnorm_add_le (M.ρ (expG M 𝒮.T y) - (1 + ∑ a, (y a : ℂ) • 𝒮.T a)) (∑ a, (y a : ℂ) • 𝒮.T a)
  have h4 : M.ρ (expG M 𝒮.T y) - (1 + ∑ a, (y a : ℂ) • 𝒮.T a) + ∑ a, (y a : ℂ) • 𝒮.T a =
      M.ρ (expG M 𝒮.T y) - 1 := by abel
  rw [h4] at h3
  have h5 : CE * κ ^ 2 * t ^ 2 ≤ CE * κ ^ 2 * t := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith
  unfold angC
  linarith

/-- The tangent coordinate of a spin relative to a reference spin is its angle, up to second order. -/
lemma coord_spin_err {y : Fin M.dim → ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy : ∑ a, y a ^ 2 ≤ (κ * t) ^ 2)
    (v v' : M.G) (a : Fin M.dim) :
    |frobInner (𝒮.T a) ((M.ρ (expG M 𝒮.T y * v) - M.ρ v) * (M.ρ v')ᴴ) - y a| ≤
      CE * κ ^ 2 * t ^ 2 + angC CE κ * t * M.chordDist v v' := by
  obtain ⟨h1, h2⟩ := fnorm_exp_sub_one hT hCE0 hCE hκ ht0 ht1 hy
  set X := ∑ b, (y b : ℂ) • 𝒮.T b with hX
  set E := M.ρ (expG M 𝒮.T y) with hE
  have hv' := rho_mul_conjTranspose M v'
  have hsplit : (M.ρ (expG M 𝒮.T y * v) - M.ρ v) * (M.ρ v')ᴴ =
      X + ((E - (1 + X)) + (E - 1) * ((M.ρ v - M.ρ v') * (M.ρ v')ᴴ)) := by
    rw [map_mul, Matrix.sub_mul (M.ρ v), hv']
    noncomm_ring
  rw [hsplit, frobInner_add_right_t, coord_lin hT, add_sub_cancel_left]
  refine (abs_coord_le hT a _).trans ((fnorm_add_le _ _).trans (add_le_add h1 ?_))
  refine (fnorm_mul_le _ _).trans (mul_le_mul h2 (le_of_eq ?_) (fnorm_nonneg _) ((fnorm_nonneg _).trans h2))
  unfold fnorm
  rw [frobNormSq_mul_rho_conjTranspose]
  rfl

lemma chord_exp_le {y : Fin M.dim → ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy : ∑ a, y a ^ 2 ≤ (κ * t) ^ 2)
    (v : M.G) : M.chordDist (expG M 𝒮.T y * v) v ≤ angC CE κ * t := by
  have h1 := (fnorm_exp_sub_one hT hCE0 hCE hκ ht0 ht1 hy).2
  have h2 := chordDist_mul_right M (expG M 𝒮.T y) 1 v
  rw [one_mul] at h2
  rw [h2, ← fnorm_rho_sub, map_one]
  exact h1

end Angles

/-! ### 3. The rows -/

section Rows

variable (hT : IsLieFrame M 𝒮.T) {CE κ CQ : ℝ} (hCE0 : 0 ≤ CE)
  (hCE : ∀ y : Fin M.dim → ℝ, fnorm (M.ρ (expG M 𝒮.T y) - (1 + ∑ a, (y a : ℂ) • 𝒮.T a)) ≤ CE * ∑ a, y a ^ 2)
  (hκ : 0 ≤ κ) (hCQ : 0 ≤ CQ) (hQ : 𝒮.QuadMean CQ) (hW0 : 0 ≤ W) {ξ : TorusSite (m * L) → Fin M.dim → ℝ}
  (hξ : ∀ x, NearC Cp (6 * R) x → ¬NearC Cp (2 * R) x →
    q x = expG M 𝒮.T (ξ x) * V (blockOfFine m L x) ∧ ∑ a, ξ x a ^ 2 ≤ (κ * t) ^ 2)

include C hT hCE0 hCE hκ hCQ hW0 hξ

/-- A selected fine row is at least its affine square, up to `C_L R t³`. -/
theorem rowF_selected (d0 : ℝ) {f : FineRow m L} (h5 : NearC Cp (5 * R) (fineTurn m L f.1 f.2.2))
    (hfar : ¬NearC Cp (5 / 2 * R) (fineTurn m L f.1 f.2.2)) :
    (∑ a, (𝒮.linF m ξ f a + 𝒮.affF m V f a) ^ 2) / 2 - selErr M.dim (opC 𝒮.fam) CE κ CQ W R t ≤
      𝒮.rowF m d0 t τ V q f := by
  have ht := C.t_pos
  have ht1 := C.t_le_one
  have hR := C.R_ge
  have hrR := C.r_le
  have hCpos := opC_pos 𝒮.fam
  have hC1 := one_le_opC 𝒮.fam
  have hL1 := C.one_le_L
  have hfar2 : ¬NearC Cp (2 * R) (fineTurn m L f.1 f.2.2) := fun h => hfar (h.mono (by linarith))
  have hang : 0 ≤ angC CE κ := by unfold angC; positivity
  obtain ⟨hsq, hXle⟩ := C.rowF_eq_sq d0 h5 hfar2
  set vr := V (refF m f) with hvr
  have hres : frobNormSq (𝒮.resF m V q f) =
      frobNormSq (𝒮.fineStack m q f - 𝒮.nuOf m (𝒮.zeta m τ V) f) := by
    unfold StepModel.resF
    rw [frobNormSq_mul_rho_conjTranspose, C.nuOf_selected h5 hfar2]
  rw [hsq, ← hres]
  refine sq_compare hT (𝒮.resF m V q f) (fun a => 𝒮.linF m ξ f a + 𝒮.affF m V f a) (fun a => ?_) ?_
  · -- the affine approximation
    have hdiff : 𝒮.resF m V q f = 𝒮.resF m V (baseCfg m V) f +
        ((rowWeight : ℝ) : ℂ) • ∑ y, (𝒮.kerX m f.2 y : ℂ) •
          ((M.ρ (q (fineTurn m L f.1 y)) - M.ρ (V (blockOfFine m L (fineTurn m L f.1 y)))) * (M.ρ vr)ᴴ) := by
      unfold StepModel.resF StepModel.fineStack StepModel.baseCfg
      rw [← hvr]
      simp only [smul_sub, Matrix.sub_mul, Finset.sum_sub_distrib, Matrix.smul_mul, Matrix.sum_mul]
      abel
    have hval : frobInner (𝒮.T a) (𝒮.resF m V q f) - (𝒮.linF m ξ f a + 𝒮.affF m V f a) =
        rowWeight * ∑ y, 𝒮.kerX m f.2 y *
          (frobInner (𝒮.T a) ((M.ρ (q (fineTurn m L f.1 y)) -
            M.ρ (V (blockOfFine m L (fineTurn m L f.1 y)))) * (M.ρ vr)ᴴ) - ξ (fineTurn m L f.1 y) a) := by
      rw [hdiff, frobInner_add_right_t, frobInner_smul_right_t, frobInner_sum_right_t]
      simp_rw [frobInner_smul_right_t, mul_sub, Finset.sum_sub_distrib]
      unfold StepModel.linF StepModel.affF
      ring
    set z₀ := fineTurn m L f.1 f.2.2 with hz0
    -- one entry of the row
    have hentry : ∀ y, 𝒮.kerX m f.2 y ≠ 0 →
        |frobInner (𝒮.T a) ((M.ρ (q (fineTurn m L f.1 y)) -
            M.ρ (V (blockOfFine m L (fineTurn m L f.1 y)))) * (M.ρ vr)ᴴ) - ξ (fineTurn m L f.1 y) a| ≤
          angC CE κ * (1 + 2 * angC CE κ + R) * t ^ 2 := by
      intro y hy
      set z := fineTurn m L f.1 y with hz
      have hdist : torusL1Dist (m * L) z₀ z ≤ r := by
        rw [hz0, hz, torusL1Dist_fineTurn]; exact 𝒮.kerX_supp m C.cut hy
      have hdist' : torusL1Dist (m * L) z z₀ ≤ r := by rwa [torusL1Dist_symm]
      have hz6 : NearC Cp (6 * R) z := h5.step hdist (by linarith)
      have hz2 : ¬NearC Cp (2 * R) z := fun h => hfar (h.step hdist' (by linarith))
      obtain ⟨hqz, hξz⟩ := hξ z hz6 hz2
      obtain ⟨hq0, hξ0⟩ := hξ z₀ (h5.mono (by linarith)) hfar2
      have h1 := coord_spin_err hT hCE0 hCE hκ ht.le ht1 hξz (V (blockOfFine m L z)) vr a
      rw [← hqz] at h1
      refine h1.trans ?_
      have h2 := chord_exp_le hT hCE0 hCE hκ ht.le ht1 hξz (V (blockOfFine m L z))
      have h3 := chord_exp_le hT hCE0 hCE hκ ht.le ht1 hξ0 (V (blockOfFine m L z₀))
      rw [← hqz] at h2
      rw [← hq0] at h3
      have h4 : M.chordDist (q z) (q z₀) ≤ R * t := by
        have h5' := chord_path q ht.le z₀ (torusSiteDist (m * L) z z₀) (fun z' d hz' => by
          have h6 : torusL1Dist (m * L) z₀ z' ≤ r := by
            rw [torusL1Dist_symm]
            refine le_trans ?_ hdist'
            rw [torusL1Dist_eq_cast, torusL1Dist_eq_cast]; exact_mod_cast hz'
          have h7 := C.short_of_far (b := (z', d)) (h5.step h6 (by linarith)) fun hc => hfar2 (by
            rw [torusL1Dist_symm] at h6
            exact hc.step h6 (by linarith))
          linarith) _ le_rfl z le_rfl
        refine h5'.trans (mul_le_mul_of_nonneg_right ?_ ht.le)
        rw [← torusL1Dist_eq_cast]; linarith [C.r_nonneg]
      have h5' : M.chordDist (V (blockOfFine m L z)) vr ≤ (2 * angC CE κ + R) * t := by
        have t1 := chordDist_triangle M (V (blockOfFine m L z)) (q z) vr
        have t2 := chordDist_triangle M (q z) (q z₀) vr
        rw [chordDist_symm_def] at h2
        have h3' : M.chordDist (q z₀) vr ≤ angC CE κ * t := h3
        linarith
      have h6 := mul_le_mul_of_nonneg_left h5' (mul_nonneg hang ht.le)
      have h7 : CE * κ ^ 2 * t ^ 2 ≤ angC CE κ * t ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
        unfold angC; linarith
      calc _ ≤ angC CE κ * t ^ 2 + angC CE κ * t * ((2 * angC CE κ + R) * t) := add_le_add h7 h6
        _ = _ := by ring
    rw [hval, abs_mul, abs_of_pos StepModel.rowWeight_pos]
    refine (mul_le_of_le_one_left (abs_nonneg _) StepModel.rowWeight_le_one).trans ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum : ∑ y, |𝒮.kerX m f.2 y * (frobInner (𝒮.T a) ((M.ρ (q (fineTurn m L f.1 y)) -
          M.ρ (V (blockOfFine m L (fineTurn m L f.1 y)))) * (M.ρ vr)ᴴ) - ξ (fineTurn m L f.1 y) a)| ≤
        ∑ y, |𝒮.kerX m f.2 y| * (angC CE κ * (1 + 2 * angC CE κ + R) * t ^ 2) := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [abs_mul]
      by_cases hy : 𝒮.kerX m f.2 y = 0
      · rw [hy]; simp
      · exact mul_le_mul_of_nonneg_left (hentry y hy) (abs_nonneg _)
    refine hsum.trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (𝒮.kerX_row m f.2) (by positivity)).trans ?_
    unfold selE₁
    nlinarith [mul_nonneg hCQ (sq_nonneg t)]
  · -- the size of the row
    have h1 : fnorm (𝒮.resF m V q f) = fnorm (𝒮.fineStack m q f - 𝒮.nuOf m (𝒮.zeta m τ V) f) := by
      unfold fnorm; rw [hres]
    rw [h1]
    refine (fnorm_sub_le _ _).trans ((add_le_add hXle (C.nu_le f)).trans ?_)
    unfold selE₂
    have h2 : 9 * opC 𝒮.fam ^ 2 / L ≤ 9 * opC 𝒮.fam ^ 2 := div_le_self (by positivity) hL1
    have h3 : opC 𝒮.fam ≤ opC 𝒮.fam ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h2 ht.le
    have h5 := mul_le_mul_of_nonneg_right h3 ht.le
    have h6 := mul_nonneg hW0 ht.le
    linarith

include hQ in
/-- A selected observation row is at least its affine square, up to `C_L R t³`. -/
theorem rowB_selected (hδ : angC CE κ * t < 𝒮.spec.δ) {o : ObsRow m}
    (h5 : NearB Cp (5 * R) (coarseTurn m o.1 o.2)) (hfar : ¬NearB Cp (5 / 2 * R) (coarseTurn m o.1 o.2)) :
    (∑ a, (linO (M := M) (L := L) m ξ o a + 𝒮.affO m V o a) ^ 2) / 2 -
        selErr M.dim (opC 𝒮.fam) CE κ CQ W R t ≤ 𝒮.rowB m τ V q tag o := by
  have ht := C.t_pos
  have ht1 := C.t_le_one
  have hR := C.R_ge
  have hLR := C.L_le
  have hCpos := opC_pos 𝒮.fam
  have hang : 0 ≤ angC CE κ := by unfold angC; positivity
  have hfar2 : ¬NearB Cp (2 * R) (coarseTurn m o.1 o.2) := fun h => hfar (h.mono (by linarith))
  set Y := coarseTurn m o.1 o.2 with hY
  -- the sites of the block
  have hsite : ∀ p, q (blockPt m L Y p) = expG M 𝒮.T (ξ (blockPt m L Y p)) * V Y ∧
      ∑ a, ξ (blockPt m L Y p) a ^ 2 ≤ (κ * t) ^ 2 := by
    intro p
    have h1 := hξ (blockPt m L Y p) (h5.nearC (by linarith) (blockPt_mem_blockSites Y p)) (fun h => hfar2 (by
      have := h.nearB; rwa [blockOf_blockPt] at this))
    rwa [blockOf_blockPt] at h1
  have hshort : ∀ (p : Fin L × Fin L) (d : Bool), torusBondChord M (m * L) q (blockPt m L Y p, d) ≤ t := by
    intro p d
    have h1 := C.short_of_far (b := (blockPt m L Y p, d))
      (h5.nearC (by linarith) (blockPt_mem_blockSites Y p)) (fun h => hfar2 (by
        have := h.nearB
        simp only [blockOf_blockPt] at this
        exact this.mono (by linarith)))
    linarith
  -- the mean
  set mq := 𝒮.blockMean m q Y with hmq
  have hw1 : ∑ p, |𝒮.spec.b_wt p| = 1 := by
    rw [← 𝒮.spec.hb_sum]; exact Finset.sum_congr rfl fun p _ => abs_of_nonneg (𝒮.spec.hb_nonneg p)
  have hmean : ∀ u : M.G, mq - M.ρ u = ∑ p, (𝒮.spec.b_wt p : ℂ) • (M.ρ (q (blockPt m L Y p)) - M.ρ u) := by
    intro u
    have h1 : M.ρ u = ∑ p, (𝒮.spec.b_wt p : ℂ) • M.ρ u := by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, 𝒮.spec.hb_sum]; simp
    conv_lhs => rw [h1]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rfl
  have hmV : fnorm (mq - M.ρ (V Y)) ≤ angC CE κ * t := by
    rw [hmean]
    refine (fnorm_sum_smul_le _ _ _).trans ?_
    calc _ ≤ ∑ p, |𝒮.spec.b_wt p| * (angC CE κ * t) := by
          refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [fnorm_rho_sub, (hsite p).1]
          exact chord_exp_le hT hCE0 hCE hκ ht.le ht1 (hsite p).2 _
      _ = angC CE κ * t := by rw [← Finset.sum_mul, hw1, one_mul]
  have htube : inObsTube M 𝒮.spec (readTorusBlock m L Y q) := by
    refine ⟨V Y, ?_⟩
    change frobNormSq (mq - M.ρ (V Y)) < _
    rw [← fnorm_sq]
    exact pow_lt_pow_left₀ (hmV.trans_lt hδ) (fnorm_nonneg _) two_ne_zero
  have hcenter : 𝒮.obsCenter m q tag Y = 𝒮.spec.proj mq := by
    unfold StepModel.obsCenter; rw [ite_eq_left htube]
  have hquad : fnorm (mq - M.ρ (𝒮.spec.proj mq)) ≤ CQ * t ^ 2 := by
    refine (hQ (readTorusBlock m L Y q) t ht.le (fun k j => ?_) (fun i k => ?_)).1 htube
    · rw [readTorusBlock_apply, readTorusBlock_apply, blockPt_stepX, ← torusBondChord_eq M (m * L) q
        (blockPt m L Y (⟨k.1, by omega⟩, j), false)]
      exact hshort _ _
    · rw [readTorusBlock_apply, readTorusBlock_apply, blockPt_stepY, ← torusBondChord_eq M (m * L) q
        (blockPt m L Y (i, ⟨k.1, by omega⟩), true)]
      exact hshort _ _
  -- the base configuration
  have hbase : 𝒮.blockMean m (baseCfg m V) Y = M.ρ (V Y) := by
    unfold StepModel.blockMean blockMatrixMean
    have h1 : ∀ p, readTorusBlock m L Y (baseCfg m V) p = V Y := by
      intro p; rw [readTorusBlock_apply]; unfold StepModel.baseCfg; rw [blockOf_blockPt]
    simp_rw [h1]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, 𝒮.spec.hb_sum]; simp
  have hprojV : M.ρ (𝒮.spec.proj (M.ρ (V Y))) = M.ρ (V Y) := by
    have h0 : frobNormSq (M.ρ (V Y) - M.ρ (V Y)) = 0 := by rw [sub_self]; simp [frobNormSq, frobInner]
    have h1 := 𝒮.spec.proj_nearest (M.ρ (V Y)) ⟨V Y, by rw [h0]; exact pow_pos 𝒮.spec.hδ_pos 2⟩ (V Y)
    rw [h0] at h1
    have h2 : M.chordDist (V Y) (𝒮.spec.proj (M.ρ (V Y))) = 0 := by
      have h3 := chordDist_sq_def M (V Y) (𝒮.spec.proj (M.ρ (V Y)))
      have h4 := frobNormSq_nonneg_def (M.ρ (V Y) - M.ρ (𝒮.spec.proj (M.ρ (V Y))))
      have h5 : M.chordDist (V Y) (𝒮.spec.proj (M.ρ (V Y))) ^ 2 = 0 := by rw [h3]; linarith
      exact pow_eq_zero_iff two_ne_zero |>.mp h5
    have h3 : frobNormSq (M.ρ (V Y) - M.ρ (𝒮.spec.proj (M.ρ (V Y)))) = 0 := by
      rw [← chordDist_sq_def, h2]; ring
    exact (sub_eq_zero.mp (eq_zero_of_fnormSq_zero h3)).symm
  -- the row
  have hres : frobNormSq (𝒮.resO m V q o) =
      frobNormSq (𝒮.obsStack m V q tag o - 𝒮.wOf m (𝒮.zeta m τ V) o) := by
    unfold StepModel.resO
    rw [frobNormSq_mul_rho_conjTranspose, C.wOf_selected h5 hfar2]
    unfold StepModel.obsStack
    rw [← hY, hcenter]
  unfold StepModel.rowB
  rw [← hres]
  refine sq_compare hT (𝒮.resO m V q o) (fun a => linO (M := M) (L := L) m ξ o a + 𝒮.affO m V o a)
    (fun a => ?_) ?_
  · have hdiff : 𝒮.resO m V q o = 𝒮.resO m V (baseCfg m V) o + (((rowWeight : ℝ) : ℂ) •
        ((mq - M.ρ (𝒮.spec.proj mq)) * (M.ρ (V Y))ᴴ) - ((rowWeight : ℝ) : ℂ) •
          ∑ p, (𝒮.spec.b_wt p : ℂ) • ((M.ρ (q (blockPt m L Y p)) - M.ρ (V Y)) * (M.ρ (V Y))ᴴ)) := by
      have h1 : ∑ p, (𝒮.spec.b_wt p : ℂ) • ((M.ρ (q (blockPt m L Y p)) - M.ρ (V Y)) * (M.ρ (V Y))ᴴ) =
          (mq - M.ρ (V Y)) * (M.ρ (V Y))ᴴ := by
        rw [hmean, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun p _ => by rw [Matrix.smul_mul]
      rw [h1]
      unfold StepModel.resO
      rw [← hY, ← hmq, hbase, hprojV]
      simp only [smul_sub, Matrix.sub_mul, Matrix.smul_mul]
      abel
    have hlin : linO (M := M) (L := L) m ξ o a = -(rowWeight * ∑ p, 𝒮.spec.b_wt p * ξ (blockPt m L Y p) a) := by
      unfold StepModel.linO
      rw [← hY, torusQ_apply_eq C.hL m Y fun x => ξ x a]
      congr 2
      exact Finset.sum_congr rfl fun p _ => by rw [C.weights]; rfl
    have hval : frobInner (𝒮.T a) (𝒮.resO m V q o) - (linO (M := M) (L := L) m ξ o a + 𝒮.affO m V o a) =
        rowWeight * (frobInner (𝒮.T a) ((mq - M.ρ (𝒮.spec.proj mq)) * (M.ρ (V Y))ᴴ) -
          ∑ p, 𝒮.spec.b_wt p * (frobInner (𝒮.T a)
            ((M.ρ (q (blockPt m L Y p)) - M.ρ (V Y)) * (M.ρ (V Y))ᴴ) - ξ (blockPt m L Y p) a)) := by
      rw [hdiff, frobInner_add_right_t, frobInner_sub_right_t, frobInner_smul_right_t, frobInner_smul_right_t,
        frobInner_sum_right_t, hlin]
      simp_rw [frobInner_smul_right_t, mul_sub, Finset.sum_sub_distrib]
      unfold StepModel.affO
      ring
    rw [hval, abs_mul, abs_of_pos StepModel.rowWeight_pos]
    refine (mul_le_of_le_one_left (abs_nonneg _) StepModel.rowWeight_le_one).trans ?_
    have h1 : |frobInner (𝒮.T a) ((mq - M.ρ (𝒮.spec.proj mq)) * (M.ρ (V Y))ᴴ)| ≤ CQ * t ^ 2 := by
      refine (abs_coord_le hT a _).trans (le_trans (le_of_eq ?_) hquad)
      unfold fnorm; rw [frobNormSq_mul_rho_conjTranspose]
    have h2 : |∑ p, 𝒮.spec.b_wt p * (frobInner (𝒮.T a)
        ((M.ρ (q (blockPt m L Y p)) - M.ρ (V Y)) * (M.ρ (V Y))ᴴ) - ξ (blockPt m L Y p) a)| ≤
        CE * κ ^ 2 * t ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ p, |𝒮.spec.b_wt p| * (CE * κ ^ 2 * t ^ 2) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have h3 := coord_spin_err hT hCE0 hCE hκ ht.le ht1 (hsite p).2 (V Y) (V Y) a
            rwa [← (hsite p).1, chordDist_self', mul_zero, add_zero] at h3
        _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
    unfold selE₁
    have h3 : CE * κ ^ 2 ≤ opC 𝒮.fam * (angC CE κ * (1 + 2 * angC CE κ + R)) := by
      have h4 : CE * κ ^ 2 ≤ angC CE κ := by unfold angC; linarith
      have h5 : angC CE κ ≤ angC CE κ * (1 + 2 * angC CE κ + R) :=
        le_mul_of_one_le_right hang (by linarith)
      have h6 : 0 ≤ angC CE κ * (1 + 2 * angC CE κ + R) := hang.trans h5
      exact h4.trans (h5.trans (le_mul_of_one_le_left h6 (one_le_opC 𝒮.fam)))
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg t)
    linarith
  · have h1 : fnorm (𝒮.resO m V q o) = fnorm (𝒮.obsStack m V q tag o - 𝒮.wOf m (𝒮.zeta m τ V) o) := by
      unfold fnorm; rw [hres]
    rw [h1]
    have hnot : (.inr (.inl Y) : Seed m L) ∉ Cp := fun hc =>
      hfar2 ((nearC_of_mem hc (z := blockCorner m L Y) (corner_mem_blockSites Y)
        (by linarith : (0 : ℝ) ≤ 2 * R)).nearB')
    have h2 := C.obs_le (h5.mono (by linarith)) hnot
    have h3 : fnorm (𝒮.obsStack m V q tag o) ≤ 2 * W * t := by
      unfold StepModel.obsStack
      refine (StepModel.fnorm_rowWeight_smul_le _).trans ?_
      rw [fnorm_rho_sub]; exact h2
    refine (fnorm_sub_le _ _).trans ((add_le_add h3 (C.w_le o)).trans ?_)
    unfold selE₂
    have : 0 ≤ opC 𝒮.fam ^ 2 * t := by positivity
    linarith

end Rows

end ReserveCtx

end PCMMassGap
