-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasVac30B
public import PCMMassGap.Proofs.SectionThreeReserveStack30B
public import PCMMassGap.Proofs.SectionThreeReserveGeom30B
import Mathlib

/-!
# Section 3, the gas of one step: bounds of the window covariance

The cut precision differs from the complete one by an exponentially small matrix, so it keeps half of the lower
bound. Every principal window inverse then has bounded entries, for every pattern of seeds.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-- The quadratic form of `A` is at least `c ∑ u²`. No symmetry is needed. -/
def Coercive {V : Type*} [Fintype V] (A : V → V → ℝ) (c : ℝ) : Prop :=
  ∀ u : V → ℝ, c * ∑ x, u x ^ 2 ≤ ∑ x, ∑ y, u x * A x y * u y

namespace Coercive

variable {V W : Type*} [Fintype V] [Fintype W] {A B : V → V → ℝ} {c : ℝ}

/-- A principal submatrix has the same lower bound. -/
lemma submatrix (h : Coercive A c) {e : W → V} (he : Function.Injective e) :
    Coercive (fun a b => A (e a) (e b)) c := by
  intro u
  have hext : ∀ w, Function.extend e u 0 (e w) = u w := fun w => he.extend_apply _ _ _
  have hout : ∀ v, v ∉ Set.range e → Function.extend e u 0 v = 0 := fun v hv => by
    rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => hv ⟨a, ha⟩)]; rfl
  have h1 := h (Function.extend e u 0)
  rw [← Fintype.sum_of_injective e he (fun w => u w ^ 2) _ (fun v hv => by rw [hout v hv]; ring)
    (fun w => by rw [hext])] at h1
  refine h1.trans (le_of_eq ?_)
  rw [← Fintype.sum_of_injective e he (fun w => ∑ w', u w * A (e w) (e w') * u w') _
    (fun v hv => by simp [hout v hv]) (fun w => ?_)]
  exact Fintype.sum_of_injective e he _ _ (fun v hv => by rw [hout v hv]; ring) (fun w' => by rw [hext, hext])

/-- A matrix with small rows and columns changes the bound only a little. -/
lemma perturb (h : Coercive A c) {ε : ℝ} (hr : ∀ x, ∑ y, |B x y - A x y| ≤ ε)
    (hcol : ∀ y, ∑ x, |B x y - A x y| ≤ ε) : Coercive B (c - ε) := by
  intro u
  have h1 : |∑ x, ∑ y, u x * (B x y - A x y) * u y| ≤ ε * ∑ x, u x ^ 2 := by
    calc |∑ x, ∑ y, u x * (B x y - A x y) * u y|
        ≤ ∑ x, ∑ y, |B x y - A x y| * ((u x ^ 2 + u y ^ 2) / 2) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          have h2 : |u x| * |u y| ≤ (u x ^ 2 + u y ^ 2) / 2 := by
            nlinarith [sq_nonneg (|u x| - |u y|), sq_abs (u x), sq_abs (u y)]
          rw [abs_mul, abs_mul]
          nlinarith [abs_nonneg (B x y - A x y), mul_le_mul_of_nonneg_left h2 (abs_nonneg (B x y - A x y))]
      _ = (∑ x, (∑ y, |B x y - A x y|) * u x ^ 2) / 2 + (∑ y, (∑ x, |B x y - A x y|) * u y ^ 2) / 2 := by
          have h3 : ∀ x y, |B x y - A x y| * ((u x ^ 2 + u y ^ 2) / 2) =
              |B x y - A x y| * u x ^ 2 / 2 + |B x y - A x y| * u y ^ 2 / 2 := fun x y => by ring
          simp_rw [h3, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_div]
          congr 1
          exact Finset.sum_comm
      _ ≤ (∑ x, ε * u x ^ 2) / 2 + (∑ y, ε * u y ^ 2) / 2 := by
          gcongr with x _ y _
          · exact hr x
          · exact hcol y
      _ = _ := by rw [Finset.mul_sum]; ring
  have h2 : ∑ x, ∑ y, u x * B x y * u y =
      ∑ x, ∑ y, u x * A x y * u y + ∑ x, ∑ y, u x * (B x y - A x y) * u y := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have h3 := h u
  have h4 := (abs_le.mp h1).1
  rw [h2]; linarith

lemma eq_zero [DecidableEq V] (h : Coercive A c) (hc : 0 < c) {u : V → ℝ} (hu : Matrix.of A *ᵥ u = 0) : u = 0 := by
  have h1 := h u
  have h2 : ∑ x, ∑ y, u x * A x y * u y = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have h3 := congrFun hu x
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h3
    calc ∑ y, u x * A x y * u y = u x * ∑ y, A x y * u y := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      _ = 0 := by rw [h3, mul_zero]
  have h4 : ∑ x, u x ^ 2 = 0 := le_antisymm (by nlinarith) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  funext x
  exact pow_eq_zero_iff two_ne_zero |>.mp ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _).mp h4 x
    (Finset.mem_univ x))

lemma isUnit_det [DecidableEq V] (h : Coercive A c) (hc : 0 < c) : IsUnit (Matrix.of A).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hu0 (h.eq_zero hc hu)

/-- The entries of the inverse are at most `c⁻¹`. -/
lemma abs_inv_le [DecidableEq V] (h : Coercive A c) (hc : 0 < c) (i j : V) : |(Matrix.of A)⁻¹ i j| ≤ c⁻¹ := by
  set w : V → ℝ := fun x => (Matrix.of A)⁻¹ x j with hw
  have hAw : ∀ x, ∑ y, A x y * w y = if x = j then 1 else 0 := fun x => by
    have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv (Matrix.of A) (h.isUnit_det hc)) x) j
    rwa [Matrix.mul_apply, Matrix.one_apply] at h1
  have h1 := h w
  have h2 : ∑ x, ∑ y, w x * A x y * w y = w j := by
    have h3 : ∀ x, ∑ y, w x * A x y * w y = w x * if x = j then 1 else 0 := fun x => by
      rw [← hAw x, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    simp [h3]
  have h4 : ∀ x, w x ^ 2 ≤ ∑ x, w x ^ 2 := fun x =>
    Finset.single_le_sum (f := fun x => w x ^ 2) (fun x _ => sq_nonneg _) (Finset.mem_univ x)
  rw [h2] at h1
  have h5 : |w j| ≤ c⁻¹ := by
    rw [← one_div, le_div_iff₀ hc]
    by_contra hcon
    push Not at hcon
    have h6 : 0 < |w j| := by
      rcases (abs_nonneg (w j)).lt_or_eq with h | h
      · exact h
      · rw [← h] at hcon; linarith
    nlinarith [h4 j, sq_abs (w j), le_abs_self (w j), mul_pos hc h6]
  have h6 : c * |w i| ^ 2 ≤ c⁻¹ := by
    rw [sq_abs]
    exact (mul_le_mul_of_nonneg_left (h4 i) hc.le).trans (h1.trans ((le_abs_self _).trans h5))
  have h7 : |w i| ^ 2 ≤ c⁻¹ ^ 2 := by
    calc |w i| ^ 2 = c⁻¹ * (c * |w i| ^ 2) := by field_simp
      _ ≤ c⁻¹ * c⁻¹ := mul_le_mul_of_nonneg_left h6 (inv_pos.mpr hc).le
      _ = _ := by ring
  exact (sq_le_sq₀ (abs_nonneg _) (inv_pos.mpr hc).le).mp h7

end Coercive

/-! ### 2. The cut precision -/

section CutPrec

variable {L : ℕ} [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m R : ℕ) [NeZero m]

/-- The part of `K_h` beyond the range `4 r_*`. -/
noncomputable def cutPrecErr : ℝ := famKExpConst fam * Real.exp (-(fam.m_op * (4 * (kernelRange R : ℝ))))

lemma cutPrec_sub_row (x : TorusSite (m * L)) :
    ∑ y, |cutPrec fam h m R x y - torusCondPrec fam h m x y| ≤ cutPrecErr fam R := by
  obtain ⟨hs, hb⟩ := fam_K_exp_rate_sfs fam h (liftSite x) le_rfl
  have hw : ∀ S : Finset LatticeSite,
      ∑ z ∈ S, |fam.K h (liftSite x) z| * Real.exp (fam.m_op * latDist (liftSite x) z) ≤ famKExpConst fam :=
    fun S => (hs.sum_le_tsum S fun z _ => by positivity).trans hb
  have hK : AbsLe (fam.K h (liftSite x)) (famKExpConst fam) :=
    AbsLe.of_exp fam.hm_op.le (fun z => latDist_nonneg' _ _) hw
  have htail := AbsLe.tail (d := fun z => latDist (liftSite x) z) (ρ := 4 * (kernelRange R : ℝ))
    (cut := fun z => latDist (liftSite x) z ≤ 4 * (kernelRange R : ℝ)) fam.hm_op.le hw
    (fun z hz => (not_le.mp hz).le)
  have heq : ∀ y, cutPrec fam h m R x y - torusCondPrec fam h m x y =
      foldT (m * L) (fun z => (if latDist (liftSite x) z ≤ 4 * (kernelRange R : ℝ) then
        fam.K h (liftSite x) z else 0) - fam.K h (liftSite x) z) y := fun y => by
    rw [← foldT_sub hK.of_cut hK y]
    unfold cutPrec torusCondPrec torusK foldT
    ring
  rw [Finset.sum_congr rfl fun y _ => by rw [heq y]]
  exact foldT_abs_sum_le htail

lemma cutPrec_symm (hL : 6 ≤ L) (x y : TorusSite (m * L)) : cutPrec fam h m R x y = cutPrec fam h m R y x := by
  have hQ : torusQstarQ L m x y = torusQstarQ L m y x := Finset.sum_congr rfl fun Y _ => mul_comm _ _
  have hK : foldT (m * L) (fun z => if latDist (liftSite x) z ≤ 4 * (kernelRange R : ℝ) then
        fam.K h (liftSite x) z else 0) y =
      foldT (m * L) (fun z => if latDist (liftSite y) z ≤ 4 * (kernelRange R : ℝ) then
        fam.K h (liftSite y) z else 0) x := by
    have hB : ShiftInv (m * L) (m * L) fun a z => if latDist a z ≤ 4 * (kernelRange R : ℝ) then fam.K h a z else 0 := by
      intro a z k
      simp only [latDist_shift]
      rw [(fam_trans_inv hL fam h).1]
    rw [foldT_transpose hB]
    refine foldT_congr (fun z => ?_) x
    rw [latDist_comm', fam.K_symm]
  unfold cutPrec
  rw [hQ]
  exact congrArg (· + _) hK

/-- The cut precision keeps half of the lower bound of the complete one. -/
lemma cutPrec_coercive (hL : 6 ≤ L) (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (hR : cutPrecErr fam R ≤ holePrecLowerConst L / 2) :
    Coercive (cutPrec fam h m R) (holePrecLowerConst L / 2) := by
  have h1 : Coercive (torusCondPrec fam h m) (holePrecLowerConst L) := by
    intro u
    have h2 := torus_cond_prec_posDef hL fam hhist h m u
    have h3 := torusCondPrec_quad_eq fam h m u
    have h4 : ∑ x, ∑ y, u x * torusCondPrec fam h m x y * u y = dotProduct u (torusCondPrec fam h m *ᵥ u) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [h4, h3]
    have hpos : 0 < 1215000 * (L : ℝ) ^ 2 := by
      have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      positivity
    unfold holePrecLowerConst
    rw [inv_mul_eq_div, div_le_iff₀' hpos]; exact h2
  have hsymm : ∀ x y, torusCondPrec fam h m x y = torusCondPrec fam h m y x := fun x y => by
    unfold torusCondPrec
    rw [torusK_symm hL]
    exact congrArg _ (Finset.sum_congr rfl fun Y _ => mul_comm _ _)
  have h2 := h1.perturb (cutPrec_sub_row fam h m R) fun y => by
    rw [Finset.sum_congr rfl fun x _ => by rw [cutPrec_symm fam h m R hL x y, hsymm x y]]
    exact cutPrec_sub_row fam h m R y
  intro u
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun x _ => sq_nonneg _)) (h2 u)
  linarith

end CutPrec

/-! ### 3. The window covariance of a pattern -/

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- Finite range of the window covariance. -/
lemma winCov_supp {Pt : Finset (Seed m 𝒟.L)} {x y : TorusSite (m * 𝒟.L)} (h : 𝒟.winCov m Pt x y ≠ 0) :
    torusL1Dist (m * 𝒟.L) x y ≤ kernelRange 𝒟.R := by
  by_contra hcon
  refine h ?_
  unfold winCov extend
  simp only [Matrix.of_apply]
  split_ifs with hx hy
  · have hx' : (⟨x, hx⟩ : {z // z ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)}) ∉
        holeExtWindow m 𝒟.L (𝒟.hole m Pt) (kernelRange 𝒟.R : ℝ) ⟨y, hy⟩ := by
      simp only [holeExtWindow, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [torusL1Dist_eq_cast, torusSiteDist_symm, ← torusL1Dist_eq_cast]
    have hy' : (⟨y, hy⟩ : {z // z ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)}) ∉
        holeExtWindow m 𝒟.L (𝒟.hole m Pt) (kernelRange 𝒟.R : ℝ) ⟨x, hx⟩ := by
      simp only [holeExtWindow, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcon
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, principalWindowInvMat]
    rw [dite_eq_right hx', dite_eq_right hy']
    simp
  all_goals rfl

/-- Entries of the window covariance, for every pattern. -/
lemma abs_winCov_le (hL : 6 ≤ 𝒟.L) (hhist : 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350)
    (hR : cutPrecErr 𝒟.fam 𝒟.R ≤ holePrecLowerConst 𝒟.L / 2) (Pt : Finset (Seed m 𝒟.L))
    (x y : TorusSite (m * 𝒟.L)) : |𝒟.winCov m Pt x y| ≤ (holePrecLowerConst 𝒟.L / 2)⁻¹ := by
  have hc : 0 < holePrecLowerConst 𝒟.L / 2 := half_pos (holePrecLowerConst_pos hL)
  have hA := cutPrec_coercive 𝒟.fam 𝒟.h m 𝒟.R hL hhist hR
  have key : ∀ a b, |principalWindowInvMat
      (fun x y : {z // z ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)} => 𝒟.prec m x.1 y.1)
      (holeExtWindow m 𝒟.L (𝒟.hole m Pt) (kernelRange 𝒟.R : ℝ)) a b| ≤ (holePrecLowerConst 𝒟.L / 2)⁻¹ := by
    intro a b
    unfold principalWindowInvMat
    split_ifs with h1 h2
    · exact Coercive.abs_inv_le ((hA.submatrix Subtype.val_injective).submatrix Subtype.val_injective) hc _ _
    all_goals rw [abs_zero]; exact (inv_pos.mpr hc).le
  unfold winCov extend
  simp only [Matrix.of_apply]
  split_ifs with hx hy
  · simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    have h1 := abs_le.mp (key ⟨x, hx⟩ ⟨y, hy⟩)
    have h2 := abs_le.mp (key ⟨y, hy⟩ ⟨x, hx⟩)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  all_goals rw [abs_zero]; exact (inv_pos.mpr hc).le

end GasData

end PCMMassGap
