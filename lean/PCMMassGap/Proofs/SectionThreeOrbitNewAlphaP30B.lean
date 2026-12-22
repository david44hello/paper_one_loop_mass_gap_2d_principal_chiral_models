-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitNewDef30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlpha30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α` of the orbit, proof

* `nal_shift_four`: the part of degree four does not change under constant shifts, so the anchored values of the new quartic list are the
  values of `alp_quart`.
* `nal_qval_tendsto`: a quadratic list at an affine field is the limit of its values at cut fields.
* `nal_affine`: the quadratic list of the second order at affine fields. Two unit slopes give the affine trace.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open Filter

/-! ### 1. Quadratic lists at fields of exponential growth -/

section Quad

variable {M : PCMGroupRep} {σ : ℝ}

/-- One term of a quadratic list at a field below the weight. -/
lemma nal_term_le (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) {Z : CLeg M.dim → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hZ : ∀ y, |Z y| ≤ S * cwt σ y) (rs : LatticeSite × LatticeSite) :
    ‖c.coeff rs * ∑ a, Z (rs.1, a) * Z (rs.2, a)‖ ≤ (M.dim * S ^ 2) * (|c.coeff rs| * quadPacketWeight σ rs) := by
  have h1 : |∑ a, Z (rs.1, a) * Z (rs.2, a)| ≤ (M.dim * S ^ 2) * quadPacketWeight σ rs := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∀ a ∈ (Finset.univ : Finset (Fin M.dim)), |Z (rs.1, a) * Z (rs.2, a)| ≤ S ^ 2 * quadPacketWeight σ rs := fun a _ => by
      rw [abs_mul]
      calc _ ≤ (S * cwt σ ((rs.1, a) : CLeg M.dim)) * (S * cwt σ ((rs.2, a) : CLeg M.dim)) :=
            mul_le_mul (hZ _) (hZ _) (abs_nonneg _) (mul_nonneg hS (cwt_pos _ _).le)
        _ = S ^ 2 * (Real.exp (σ * latDist 0 rs.1) * Real.exp (σ * latDist 0 rs.2)) := by unfold cwt; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (lst_exp_le_qw hσ rs) (sq_nonneg S)
    refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [Real.norm_eq_abs, abs_mul]
  calc _ ≤ |c.coeff rs| * ((M.dim * S ^ 2) * quadPacketWeight σ rs) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = _ := by ring

lemma nal_qval_summable (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) {Z : CLeg M.dim → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hZ : ∀ y, |Z y| ≤ S * cwt σ y) :
    Summable fun rs : LatticeSite × LatticeSite => c.coeff rs * ∑ a, Z (rs.1, a) * Z (rs.2, a) :=
  Summable.of_norm_bounded (c.summable.mul_left _) (nal_term_le hσ c hS hZ)

/-- The value at a field below the weight is the limit of the values at the cut fields. -/
lemma nal_qval_tendsto (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) {Z : CLeg M.dim → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hZ : ∀ y, |Z y| ≤ S * cwt σ y) : Tendsto (fun N : ℕ => lst_qval c (alpCut N Z)) atTop (𝓝 (lst_qval c Z)) := by
  have hcut : ∀ y, Tendsto (fun N : ℕ => alpCut N Z y) atTop (𝓝 (Z y)) := fun y =>
    tendsto_const_nhds.congr' ((alpCut_tendsto Z y).mono fun N hN => hN.symm)
  unfold lst_qval
  exact tendsto_tsum_of_dominated_convergence (c.summable.mul_left (M.dim * S ^ 2))
    (fun rs => (tendsto_finsetSum _ fun a _ => (hcut _).mul (hcut _)).const_mul _)
    (Eventually.of_forall fun N rs => nal_term_le hσ c hS (fun y => (alpCut_le N Z y).trans (hZ y)) rs)

lemma nal_cut_fld (N : ℕ) (hσ : 0 ≤ σ) {Z : CLeg M.dim → ℝ} {S : ℝ} (hS : 0 ≤ S) (hZ : ∀ y, |Z y| ≤ S * cwt σ y)
    (h0 : ∀ a, Z (0, a) = 0) : LstFld (alpCut N Z) :=
  ⟨alpCut_bdd N hσ hS hZ, fun a => by unfold alpCut; rw [h0, ite_self]⟩

/-- The affine trace by the values at two unit slopes. -/
lemma nal_trace (hσ : 0 < σ) (c : FullQuadCoeffSpace σ) (a : Fin M.dim) :
    ∑' rs, c.coeff rs * lst_dot rs = lst_qval (M := M) c (alpAff (Pi.single a 1) 0) + lst_qval (M := M) c (alpAff 0 (Pi.single a 1)) := by
  obtain ⟨S, hS, hZ⟩ := alpAff_le hσ (Pi.single a (1 : ℝ)) (0 : Fin M.dim → ℝ)
  obtain ⟨S', hS', hZ'⟩ := alpAff_le hσ (0 : Fin M.dim → ℝ) (Pi.single a (1 : ℝ))
  unfold lst_qval
  rw [← (nal_qval_summable hσ.le c (zero_le_one.trans hS) hZ).tsum_add (nal_qval_summable hσ.le c (zero_le_one.trans hS') hZ')]
  refine tsum_congr fun rs => ?_
  rw [← mul_add]
  congr 1
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [alpAff, hb]) (fun h => absurd (Finset.mem_univ a) h),
    Finset.sum_eq_single a (fun b _ hb => by simp [alpAff, hb]) (fun h => absurd (Finset.mem_univ a) h)]
  unfold lst_dot alpAff
  simp

end Quad

/-! ### 2. The two parts of the second order -/

section Model

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β B r : ℝ}
  {s : DI M L σ β} {V : Fin 4 → Fam (Leg M.dim)}

/-- The part of degree four does not change under constant shifts. -/
lemma nal_shift_four (H : TorCtx M T L fam spec τ) (hσ : 0 < σ) (hB : 0 ≤ B) (hr : 0 < r)
    (hV : VertexOrders M T fam spec s τ B r V) (hl : s.l.IsInvariant T) {Y : CLeg M.dim → ℝ} {R : ℝ} (hY : ∀ y, |Y y| ≤ R)
    (w : Fin M.dim → ℝ) : ((alpPart 4 (kFam L (planeCov fam s.h) V 2)).ev fun y => Y y + w y.2).1 =
      ((alpPart 4 (kFam L (planeCov fam s.h) V 2)).ev Y).1 := by
  have hτ : 0 ≤ τ / 200 := by have := H.τ_pos; positivity
  have hR : 0 ≤ R := (abs_nonneg _).trans (hY (0, ⟨0, M.dim_pos⟩))
  set W : ℝ := ∑ a, |w a| with hW
  have hw : ∀ a, |w a| ≤ W := fun a => Finset.single_le_sum (f := fun a => |w a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb1 : ∀ y, |Y y| ≤ R * cwt (τ / 200) y := fun y => (hY y).trans (le_mul_of_one_le_right hR (one_le_cwt hτ y))
  have hb2 : ∀ y : CLeg M.dim, |Y y + w y.2| ≤ (R + W) * cwt (τ / 200) y := fun y =>
    ((abs_add_le _ _).trans (add_le_add (hY y) (hw _))).trans (le_mul_of_one_le_right (by positivity) (one_le_cwt hτ y))
  have key : ∀ t : ℝ, ((kFam L (planeCov fam s.h) V 2).ev fun y => t * (Y y + w y.2)).1 =
      ((kFam L (planeCov fam s.h) V 2).ev fun y => t * Y y).1 := fun t => by
    have h1 := alp_shift H hσ hB hr hV hl (Y := fun y => t * Y y)
      ⟨|t| * R, fun y => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hY y) (abs_nonneg t)⟩ fun a => t * w a
    rw [← h1]
    congr 2; funext y; ring
  have h0 := key 0
  have h1 := key 1
  have h2 := key 2
  rw [alp_kFam_split H hV hb2, alp_kFam_split H hV hb1] at h0 h1 h2
  linarith

/-- The homogeneous parts of the second order as polynomial functionals of rate `τ / 200`. -/
lemma nal_rep (H : TorCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ) (l : CanonLists M σ) (n : ℕ) :
    ∃ (B' : ℝ) (P' : (CLeg M.dim → ℝ) → ℝ), LstRep {n} 0 (τ / 200) B' (Pkd T fam spec τ h l 2 n) P' := by
  obtain ⟨B, r, -, -, -, hV⟩ := chV_spec H.toStepCtx hσ h l
  obtain ⟨⟨B', hB'⟩, -⟩ := alp_kFam_facts H hV
  exact ⟨B', fun Y => ((alpPart n (kFam L (planeCov fam h) (chV T fam spec τ h l) 2)).ev Y).2,
    alpPart n (kFam L (planeCov fam h) (chV T fam spec τ h l) 2), alpPart_normLe n hB',
    fun i _ => Finset.mem_singleton.mpr (alpPart_homog n _ i), fun Y _ => rfl⟩

lemma nal_inv (H : TorCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ) {l : CanonLists M σ} (hl : l.IsInvariant T) :
    LstInv T (Pkd T fam spec τ h l 2 2) :=
  ⟨fun u _ hY => pkd_ad H hσ h hl u 2 (by norm_num) hY.1, fun g _ hY => pkd_turn H hσ h hl g 2 (by norm_num) hY.1⟩

/-- **The new quartic list** continues the recursion of Section 4. -/
theorem nal_quart (H : TorCtx M T L fam spec τ) (hrates : SectionFourRates fam) (hσ0 : 0 < σ) (hστ : 200000 * σ ≤ τ)
    (hσ : 7 * τ ≤ σ * L) (h : ℕ) {l : CanonLists M σ} (hl : l.IsInvariant T) (hP : AlpSame T H.six fam h l.P4) :
    AlpSame T H.six fam (h + 1) (nxtP4 T fam spec τ h l) := by
  intro n _ X
  obtain ⟨B, r, hB, hr, -, hV⟩ := chV_spec H.toStepCtx hσ h l
  obtain ⟨B', P', hrep⟩ := nal_rep H hσ h l 4
  refine Eq.trans (Finset.sum_congr rfl fun O _ => ?_) (alp_quart H hrates hσ0 hB hr hV hP n X)
  set Z := alpSee X O with hZ
  have hbd : ∃ R : ℝ, ∀ y, |Z y| ≤ R := by
    refine ⟨∑ x, ∑ a, |X x a|, fun y => ?_⟩
    refine (Finset.single_le_sum (f := fun a => |X (O + projTorus n y.1) a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y.2)).trans ?_
    exact Finset.single_le_sum (f := fun x => ∑ a, |X x a|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  obtain ⟨R, hR⟩ := hbd
  have hfld : LstFld fun y : CLeg M.dim => Z y + -Z (0, y.2) :=
    ⟨⟨R + R, fun y => (abs_add_le _ _).trans (add_le_add (hR _) (by rw [abs_neg]; exact hR _))⟩, fun a => add_neg_cancel _⟩
  have h1 : alpQuart (nxtP4 T fam spec τ h l) Z = lst_val (nxtP4 T fam spec τ h l) fun y => Z y + -Z (0, y.2) := by
    unfold alpQuart lst_val
    simp only [sub_eq_add_neg]
  rw [h1]
  unfold nxtP4
  rw [lst_val_self hσ0.le (by linarith : σ < τ / 200) le_rfl (by norm_num) hrep hfld]
  exact nal_shift_four H hσ0 hB hr hV hl hR fun a => -Z (0, a)

/-- **The quadratic list of the second order at affine fields.** -/
theorem nal_affine (H : TorCtx M T L fam spec τ) (hrates : SectionFourRates fam) (hσ0 : 0 < σ) (hστ : 200000 * σ ≤ τ)
    (hσ : 7 * τ ≤ σ * L) (h : ℕ) {l : CanonLists M σ} (hl : l.IsInvariant T) (hP : AlpSame T H.six fam h l.P4)
    (A₁ A₂ : Fin M.dim → ℝ) :
    lst_qval (lst_quad M σ (Pkd T fam spec τ h l 2 2)) (alpAff A₁ A₂) =
      sectionFourAlpha M T H.six fam h / 2 * ∑ a, (A₁ a ^ 2 + A₂ a ^ 2) := by
  have hρ : 0 < τ / 200 := by have := H.τ_pos; positivity
  have hσρ : σ < τ / 200 := by linarith
  obtain ⟨B, r, hB, hr, -, hV⟩ := chV_spec H.toStepCtx hσ h l
  obtain ⟨⟨B₂, hB₂⟩, -⟩ := alp_kFam_facts H hV
  obtain ⟨B', P', hrep⟩ := nal_rep H hσ h l 2
  obtain ⟨S, hS, hZ⟩ := alpAff_le hσ0 A₁ A₂
  obtain ⟨S', hS', hZ'⟩ := alpAff_le hρ A₁ A₂
  have h0 : ∀ a, alpAff A₁ A₂ (0, a) = 0 := fun a => by simp [alpAff]
  -- cut fields
  have h1 : ∀ N : ℕ, lst_qval (lst_quad M σ (Pkd T fam spec τ h l 2 2)) (alpCut N (alpAff A₁ A₂)) =
      ((alpPart 2 (kFam L (planeCov fam h) (chV T fam spec τ h l) 2)).ev (alpCut N (alpAff A₁ A₂))).1 := fun N => by
    have hfld := nal_cut_fld N hσ0.le (zero_le_one.trans hS) hZ h0
    rw [← lst_val_two H.frame hσ0.le hσρ (fun n hn => by rw [Finset.mem_singleton.mp hn]; norm_num) le_rfl hrep
      (nal_inv H hσ h hl) hfld, lst_val_self hσ0.le hσρ le_rfl (by norm_num) hrep hfld]
    rfl
  have h2 := nal_qval_tendsto hσ0.le (lst_quad M σ (Pkd T fam spec τ h l 2 2)) (zero_le_one.trans hS) hZ
  have h3 := alp_ev_tendsto (l := atTop) (DI.diag L h l).hA (fun y : CLeg M.dim => (cwt_pos (τ / 200) y).le) (alpPart_normLe 2 hB₂)
    (fun i _ => (alpPart_homog 2 _ i).le) (f := fun N : ℕ => alpCut N (alpAff A₁ A₂)) (ζ := alpAff A₁ A₂) hS'
    (Eventually.of_forall fun N y => (alpCut_le N _ y).trans (hZ' y)) fun y =>
      tendsto_const_nhds.congr' ((alpCut_tendsto (alpAff A₁ A₂) y).mono fun N hN => hN.symm)
  have h4 := (continuous_fst.tendsto _).comp h3
  exact (tendsto_nhds_unique h2 (h4.congr fun N => (h1 N).symm)).trans (alp_affine H hrates hσ0 hB hr hV hl hP A₁ A₂)

/-- **The affine trace** of the second order. -/
theorem nal_alpha (H : TorCtx M T L fam spec τ) (hrates : SectionFourRates fam) (hσ0 : 0 < σ) (hστ : 200000 * σ ≤ τ)
    (hσ : 7 * τ ≤ σ * L) (h : ℕ) {l : CanonLists M σ} (hl : l.IsInvariant T) (hP : AlpSame T H.six fam h l.P4) :
    nxtA T fam spec τ h l = sectionFourAlpha M T H.six fam h := by
  have hσρ : σ < τ / 200 := by linarith [H.τ_pos]
  obtain ⟨B', P', hrep⟩ := nal_rep H hσ h l 2
  have hc := lst_quad_coeff_of ((lst_br_of_rep hσ0.le hσρ (fun n hn => by rw [Finset.mem_singleton.mp hn]; norm_num) le_rfl hrep).summable
    le_rfl).1
  have h1 := nal_trace hσ0 (lst_quad M σ (Pkd T fam spec τ h l 2 2)) (⟨0, M.dim_pos⟩ : Fin M.dim)
  rw [nal_affine H hrates hσ0 hστ hσ h hl hP, nal_affine H hrates hσ0 hστ hσ h hl hP, hc] at h1
  unfold nxtA lst_aff
  rw [h1]
  simp [Pi.single_apply]

/-- **The coefficient `α` and the quartic list of the next depth.** -/
theorem nxt_alpha_proof (H : TorCtx M T L fam spec τ) (hrates : SectionFourRates fam) (hσ0 : 0 < σ) (hστ : 200000 * σ ≤ τ)
    (hσ : 7 * τ ≤ σ * L) (h : ℕ) {l : CanonLists M σ} (hl : l.IsInvariant T) (hP : AlpSame T H.six fam h l.P4) :
    nxtA T fam spec τ h l = sectionFourAlpha M T H.six fam h ∧
      AlpSame T H.six fam (h + 1) (nxt T fam spec τ h l).P4 :=
  ⟨nal_alpha H hrates hσ0 hστ hσ h hl hP, nal_quart H hrates hσ0 hστ hσ h hl hP⟩

end Model

end PCMMassGap
