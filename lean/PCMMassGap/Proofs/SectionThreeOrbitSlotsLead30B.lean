-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitSlotsDef30B
import Mathlib

/-!
# Section 3, the canonical orbit: leading parts of the old lists

`v1.tex` lines 1175-1203. The old lists are evaluated at the fine spins. To lowest order the relative coordinates of the fine spins are
the differences of `P_h Y + Z`, where `Y` is the coarse field and `Z` the fluctuation.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Relative coordinates of the fine spins -/

section Tangent

variable {Λ Y : Type} {d N : ℕ} {T : Fin d → Matrix (Fin N) (Fin N) ℂ} {D : (Λ → ℝ) → Prop}

lemma slt_lieElt_conj (hT : ∀ a, (T a)ᴴ = -T a) (v : Fin d → ℝ) : (lieElt T v)ᴴ = lieElt T fun a => -v a := by
  unfold lieElt
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.conjTranspose_smul, hT, Complex.star_def, Complex.conj_ofReal]
  push_cast; rw [smul_neg, neg_smul]

/-- The adjoint of a matrix near the identity. -/
lemma slt_tan_conj (hT : ∀ a, (T a)ᴴ = -T a) {R : Y → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ} {v : Y → (Λ → ℝ) → Fin d → ℝ}
    (h : Tan T D (fun y ζ => R y ζ - 1) v) : Tan T D (fun y ζ => (R y ζ)ᴴ - 1) fun y ζ a => -v y ζ a :=
  ⟨fun a => (h.1 a).neg, h.2.conjTranspose.congr fun y ζ _ _ => by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, slt_lieElt_conj hT]⟩

end Tangent

section Lead

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ} (h : ℕ)
  {D : (Leg M.dim → ℝ) → Prop}

/-- The compensated quadratic form of a packet, for given differences `δ` of a field. -/
noncomputable def slt_pkt {d : ℕ} (δ : LatticeSite → Fin d → ℝ) (rs : LatticeSite × LatticeSite) : ℝ :=
  (1 / 8 : ℝ) * ∑ g : Fin 8, ∑ a, δ (squareSym g rs.1) a * δ (squareSym g rs.2) a -
    dotP rs * ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, ∑ a, δ e a ^ 2)

/-- The field `P_h Y + Z`. -/
noncomputable def slt_w {d : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (ζ : Leg d → ℝ) (x : LatticeSite)
    (a : Fin d) : ℝ := slt_fld fam h (fun y => ζ (.inl y)) x a + ζ (.inr (x, a))

/-- Its differences. -/
noncomputable def slt_dw {d : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (ζ : Leg d → ℝ) (x r : LatticeSite)
    (a : Fin d) : ℝ := slt_w fam h ζ (latAdd x r) a - slt_w fam h ζ x a

lemma slt_w_order (H : StepCtx M T L fam spec τ) (a : Fin M.dim) :
    UO D w1 1 (fun (x : LatticeSite) ζ => slt_w fam h ζ x a) ∧
    UO D w1 2 fun (x : LatticeSite) ζ => pAng M T fam spec h ζ x a + uf ζ a (blk L x) - slt_w fam h ζ x a := by
  constructor
  · refine (((ordPhi (D := D) h H a).add (UO.leg1 fun x : LatticeSite => (Sum.inl (blk L x, a) : Leg M.dim))).add
      (UO.leg1 fun x : LatticeSite => (Sum.inr (x, a) : Leg M.dim))).congr fun x ζ _ _ => ?_
    unfold slt_w slt_fld lPhi uf; ring
  · refine (loMu (D := D) h H a).congr fun x ζ _ _ => ?_
    unfold slt_w slt_fld lPhi uf pAng; ring

/-- **Relative coordinates of the fine spins** to first order, uniformly in both sites. -/
lemma slt_rel_first (H : StepCtx M T L fam spec τ) (a : Fin M.dim) :
    UO D w1 2 fun (x : LatticeSite × LatticeSite) ζ =>
      relCoord M T (pCfg M T fam spec h ζ x.1) x.2 a - slt_dw fam h ζ x.1 x.2 a := by
  have h1 := tanQ (T := T) (fam := fam) (spec := spec) (D := D) h H
  have h2 := h1.move fun x : LatticeSite × LatticeSite => latAdd x.1 x.2
  have h3 := (slt_tan_conj H.frame.skew h1).move fun x : LatticeSite × LatticeSite => latAdd x.1 (0, 0)
  have h4 := (h2.mul_one_add h3).inner H.frame.orth a
  have h5 := (slt_w_order (D := D) h H a).2
  refine ((h4.add (h5.move1 fun x : LatticeSite × LatticeSite => latAdd x.1 x.2)).sub
    (h5.move1 fun x : LatticeSite × LatticeSite => latAdd x.1 (0, 0))).congr fun x ζ _ _ => ?_
  have e0 : latAdd x.1 (0, 0) = x.1 := latAdd_zero_oc x.1
  unfold relCoord pCfg slt_dw
  rw [pG_rho h H.frame, pG_rho h H.frame, e0]
  ring

lemma slt_ord_dw (H : StepCtx M T L fam spec τ) (a : Fin M.dim) :
    UO D w1 1 fun (x : LatticeSite × LatticeSite) ζ => slt_dw fam h ζ x.1 x.2 a :=
  ((slt_w_order (D := D) h H a).1.move1 fun x : LatticeSite × LatticeSite => latAdd x.1 x.2).sub
    ((slt_w_order (D := D) h H a).1.move1 fun x : LatticeSite × LatticeSite => x.1)

/-! ### 2. Lists -/

/-- **Lowest order of a color list** at the fine spins. -/
theorem slt_color_lead (H : StepCtx M T L fam spec τ) (hσ : 0 ≤ σ) {n : ℕ} (c : ColorList M n σ) :
    UO D w1 (n + 1) fun (x : LatticeSite) ζ => evalColor T c (fun _ => True) (pCfg M T fam spec h ζ x) -
      ∑' p : (Fin n → Fin M.dim) × (Fin n → LatticeSite), c.coeff p * ∏ i, slt_dw fam h ζ x (p.2 i) (p.1 i) := by
  have hf : ∀ i : Fin n, UO D w1 1 fun (x : LatticeSite × ((Fin n → Fin M.dim) × (Fin n → LatticeSite))) ζ =>
      relCoord M T (pCfg M T fam spec h ζ x.1) (x.2.2 i) (x.2.1 i) := fun i =>
    UO.choose (fun a => (ordRel (spec := spec) (fam := fam) (D := D) h H a).move1
      fun x : LatticeSite × ((Fin n → Fin M.dim) × (Fin n → LatticeSite)) => (x.1, x.2.2 i)) fun x => x.2.1 i
  have hg : ∀ i : Fin n, UO D w1 1 fun (x : LatticeSite × ((Fin n → Fin M.dim) × (Fin n → LatticeSite))) ζ =>
      slt_dw fam h ζ x.1 (x.2.2 i) (x.2.1 i) := fun i =>
    UO.choose (fun a => (slt_ord_dw (spec := spec) (fam := fam) (D := D) h H a).move1
      fun x : LatticeSite × ((Fin n → Fin M.dim) × (Fin n → LatticeSite)) => (x.1, x.2.2 i)) fun x => x.2.1 i
  have hfg : ∀ i : Fin n, UO D w1 2 fun (x : LatticeSite × ((Fin n → Fin M.dim) × (Fin n → LatticeSite))) ζ =>
      relCoord M T (pCfg M T fam spec h ζ x.1) (x.2.2 i) (x.2.1 i) - slt_dw fam h ζ x.1 (x.2.2 i) (x.2.1 i) := fun i =>
    UO.choose (fun a => (slt_rel_first (spec := spec) (fam := fam) (D := D) h H a).move1
      fun x : LatticeSite × ((Fin n → Fin M.dim) × (Fin n → LatticeSite)) => (x.1, x.2.2 i)) fun x => x.2.1 i
  have h1 := UO.fprod_sub (D := D) Finset.univ (fun i _ => hf i) (fun i _ => hg i) fun i _ => hfg i
  have h2 := (UO.fprod (D := D) Finset.univ fun i _ => hf i).mono (Nat.zero_le _)
  have h3 := (UO.fprod (D := D) Finset.univ fun i _ => hg i).mono (Nat.zero_le _)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h4 := h1.ksum_sub h2 h3 (Y := LatticeSite) (κ := (Fin n → Fin M.dim) × (Fin n → LatticeSite))
    (fun x p => (x, p)) (fun _ p => c.coeff p) (fun _ S => colorList_sum_le hσ c S)
  refine h4.congr fun x ζ _ _ => ?_
  unfold evalColor
  simp only [ite_true]

/-- **Lowest order of a list of packets** at the fine spins. -/
theorem slt_quad_lead (H : StepCtx M T L fam spec τ) (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) :
    UO D w1 3 fun (x : LatticeSite) ζ => evalQuad T c (fun _ => True) (pCfg M T fam spec h ζ x) -
      ∑' p : LatticeSite × LatticeSite, c.coeff p * slt_pkt (slt_dw fam h ζ x) p := by
  have hrel := fun a => slt_rel_first (spec := spec) (fam := fam) (D := D) h H a
  have hR := fun a => ordRel (spec := spec) (fam := fam) (D := D) h H a
  have hL := fun a => slt_ord_dw (spec := spec) (fam := fam) (D := D) h H a
  have hprod : ∀ (z z' : LatticeSite × LatticeSite → LatticeSite) a, UO D w1 3
      fun (x : LatticeSite × (LatticeSite × LatticeSite)) ζ =>
        relCoord M T (pCfg M T fam spec h ζ x.1) (z x.2) a * relCoord M T (pCfg M T fam spec h ζ x.1) (z' x.2) a -
        slt_dw fam h ζ x.1 (z x.2) a * slt_dw fam h ζ x.1 (z' x.2) a := fun z z' a =>
    UO.mul_sub ((hR a).move1 fun x : LatticeSite × (LatticeSite × LatticeSite) => (x.1, z x.2))
      ((hL a).move1 fun x : LatticeSite × (LatticeSite × LatticeSite) => (x.1, z' x.2))
      ((hrel a).move1 fun x : LatticeSite × (LatticeSite × LatticeSite) => (x.1, z x.2))
      ((hrel a).move1 fun x : LatticeSite × (LatticeSite × LatticeSite) => (x.1, z' x.2))
  have h1 : UO D w1 3 fun (x : LatticeSite × (LatticeSite × LatticeSite)) ζ =>
      (1 / 8 : ℝ) * ∑ g : Fin 8, ∑ a, (relCoord M T (pCfg M T fam spec h ζ x.1) (squareSym g x.2.1) a *
        relCoord M T (pCfg M T fam spec h ζ x.1) (squareSym g x.2.2) a -
          slt_dw fam h ζ x.1 (squareSym g x.2.1) a * slt_dw fam h ζ x.1 (squareSym g x.2.2) a) :=
    (UO.fsum Finset.univ fun g _ => UO.fsum Finset.univ fun a _ =>
      hprod (fun p => squareSym g p.1) (fun p => squareSym g p.2) a).smul _
  have h2 : UO D w1 3 fun (x : LatticeSite × (LatticeSite × LatticeSite)) ζ =>
      (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, ∑ a, (relCoord M T (pCfg M T fam spec h ζ x.1) e a *
        relCoord M T (pCfg M T fam spec h ζ x.1) e a - slt_dw fam h ζ x.1 e a * slt_dw fam h ζ x.1 e a) :=
    (UO.fsum unitSteps2D fun e _ => UO.fsum Finset.univ fun a _ => hprod (fun _ => e) (fun _ => e) a).smul _
  have hK1 : ∀ S : Finset (LatticeSite × LatticeSite), ∑ p ∈ S, |c.coeff p| ≤ weightedL1Norm c := fun S =>
    (Finset.sum_le_sum fun p _ => le_mul_of_one_le_right (abs_nonneg _) (by
      have := abs_nonneg ((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ); linarith)).trans (quadList_sum_le hσ c S)
  have hK2 : ∀ S : Finset (LatticeSite × LatticeSite), ∑ p ∈ S, |c.coeff p * dotP p| ≤ weightedL1Norm c := fun S =>
    (Finset.sum_le_sum fun p _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by unfold dotP; linarith) (abs_nonneg _)).trans
        (quadList_sum_le hσ c S)
  have h3 := h1.ksum1 (Y := LatticeSite) (fun x p => (x, p)) (fun _ p => c.coeff p) fun _ S => hK1 S
  have h4 := h2.ksum1 (Y := LatticeSite) (fun x p => (x, p)) (fun _ p => c.coeff p * dotP p) fun _ S => hK2 S
  obtain ⟨C, r, hC, hr, _, hb⟩ := h1.bound
  obtain ⟨C', r', hC', hr', _, hb'⟩ := h2.bound
  obtain ⟨Bp, hBp⟩ := quadPacket_bdd (M := M) (T := T) H.frame
  have hs0 : Summable fun p : LatticeSite × LatticeSite => |c.coeff p| * (1 + |dotP p|) :=
    summable_of_sum_le (fun p => mul_nonneg (abs_nonneg _) (by have := abs_nonneg (dotP p); linarith))
      (quadList_sum_le hσ c)
  have hs1 : Summable fun p => |c.coeff p| := summable_of_sum_le (fun _ => abs_nonneg _) hK1
  have hs2 : Summable fun p => |c.coeff p * dotP p| := summable_of_sum_le (fun _ => abs_nonneg _) hK2
  refine (h3.sub h4).congr_ev (lt_min hr hr') fun x ζ hD hζ => ?_
  have e1 : Summable fun p => c.coeff p * ((1 / 8 : ℝ) * ∑ g : Fin 8, ∑ a,
      (relCoord M T (pCfg M T fam spec h ζ x) (squareSym g p.1) a * relCoord M T (pCfg M T fam spec h ζ x) (squareSym g p.2) a -
        slt_dw fam h ζ x (squareSym g p.1) a * slt_dw fam h ζ x (squareSym g p.2) a)) :=
    Summable.of_norm_bounded (hs1.mul_right C) fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb (x, p) ζ hD fun l => (hζ l).trans (min_le_left _ _)) (abs_nonneg _)
  have e2 : Summable fun p => c.coeff p * dotP p * ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, ∑ a,
      (relCoord M T (pCfg M T fam spec h ζ x) e a * relCoord M T (pCfg M T fam spec h ζ x) e a -
        slt_dw fam h ζ x e a * slt_dw fam h ζ x e a)) := hs2.of_abs.mul_right _
  have e3 : Summable fun p => c.coeff p * quadPacket M T (pCfg M T fam spec h ζ x) p :=
    Summable.of_norm_bounded (hs0.mul_right Bp) fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ |c.coeff p| * (Bp * (1 + |dotP p|)) := mul_le_mul_of_nonneg_left (hBp _ p) (abs_nonneg _)
        _ = _ := by ring
  have e4 : ∀ p, c.coeff p * slt_pkt (slt_dw fam h ζ x) p = c.coeff p * quadPacket M T (pCfg M T fam spec h ζ x) p -
      (c.coeff p * ((1 / 8 : ℝ) * ∑ g : Fin 8, ∑ a, (relCoord M T (pCfg M T fam spec h ζ x) (squareSym g p.1) a *
        relCoord M T (pCfg M T fam spec h ζ x) (squareSym g p.2) a -
          slt_dw fam h ζ x (squareSym g p.1) a * slt_dw fam h ζ x (squareSym g p.2) a)) -
      c.coeff p * dotP p * ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, ∑ a,
        (relCoord M T (pCfg M T fam spec h ζ x) e a * relCoord M T (pCfg M T fam spec h ζ x) e a -
          slt_dw fam h ζ x e a * slt_dw fam h ζ x e a))) := fun p => by
    unfold slt_pkt quadPacket compS
    simp only [Finset.sum_sub_distrib, sq, dotP]; ring
  unfold evalQuad
  simp only [ite_true, e4]
  rw [e3.tsum_sub (e1.sub e2), e1.tsum_sub e2]
  ring

/-! ### 3. The sums over one block -/

/-- Leading part of a color list, summed over the anchors of one block. -/
noncomputable def slt_lc (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) {n : ℕ} (c : ColorList M n σ)
    (ζ : Leg M.dim → ℝ) : ℝ := ∑ p : Fin L × Fin L, ∑' q : (Fin n → Fin M.dim) × (Fin n → LatticeSite),
      c.coeff q * ∏ i, slt_dw fam h ζ (bSite L 0 p) (q.2 i) (q.1 i)

/-- Leading part of a list of packets, summed over the anchors of one block. -/
noncomputable def slt_lq (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (c : FullQuadCoeffSpace σ)
    (ζ : Leg M.dim → ℝ) : ℝ := ∑ p : Fin L × Fin L, ∑' rs : LatticeSite × LatticeSite,
      c.coeff rs * slt_pkt (slt_dw fam h ζ (bSite L 0 p)) rs

omit [NeZero L] in
lemma slt_dw_smul {d : ℕ} (t : ℝ) (ζ : Leg d → ℝ) (x r : LatticeSite) (a : Fin d) :
    slt_dw fam h (fun y => t * ζ y) x r a = t * slt_dw fam h ζ x r a := by
  have h1 : ∀ x, slt_w fam h (fun y => t * ζ y) x a = t * slt_w fam h ζ x a := fun x => by
    unfold slt_w slt_fld
    rw [mul_add, ← tsum_mul_left]
    congr 1
    exact tsum_congr fun y => by ring
  unfold slt_dw
  rw [h1, h1]; ring

omit [NeZero L] in
lemma slt_lc_smul {n : ℕ} (c : ColorList M n σ) (t : ℝ) (ζ : Leg M.dim → ℝ) :
    slt_lc fam h c (fun y => t * ζ y) = t ^ n * slt_lc fam h c ζ := by
  unfold slt_lc
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun q => ?_
  simp only [slt_dw_smul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

omit [NeZero L] in
lemma slt_lq_smul (c : FullQuadCoeffSpace σ) (t : ℝ) (ζ : Leg M.dim → ℝ) :
    slt_lq (M := M) fam h c (fun y => t * ζ y) = t ^ 2 * slt_lq fam h c ζ := by
  unfold slt_lq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun q => ?_
  have h2 : slt_pkt (slt_dw fam h (fun y => t * ζ y) (bSite L 0 p)) q = t ^ 2 * slt_pkt (slt_dw fam h ζ (bSite L 0 p)) q := by
    unfold slt_pkt
    simp only [slt_dw_smul, mul_pow, ← Finset.mul_sum]
    have h3 : ∀ x y : ℝ, t * x * (t * y) = t ^ 2 * (x * y) := fun x y => by ring
    simp only [h3, ← Finset.mul_sum]; ring
  rw [h2]; ring

/-- A coarse field without fluctuation. -/
def slt_ext {d : ℕ} (Y : CLeg d → ℝ) : Leg d → ℝ := Sum.elim Y fun _ => 0

omit [NeZero L] in
lemma slt_dw_ext {d : ℕ} (Y : CLeg d → ℝ) (x r : LatticeSite) (a : Fin d) :
    slt_dw fam h (slt_ext Y) x r a = slt_dif fam h Y x r a := by
  unfold slt_dw slt_w slt_dif slt_ext; simp

omit [NeZero L] in
/-- **Without fluctuation the leading part is the substituted list.** -/
lemma slt_lc_ext {n : ℕ} (c : ColorList M n σ) (Y : CLeg M.dim → ℝ) : slt_lc fam h c (slt_ext Y) = slt_col fam h c Y := by
  unfold slt_lc slt_col; simp only [slt_dw_ext]

omit [NeZero L] in
lemma slt_lq_ext (c : FullQuadCoeffSpace σ) (Y : CLeg M.dim → ℝ) : slt_lq (M := M) fam h c (slt_ext Y) = slt_qua fam h c Y := by
  unfold slt_lq slt_qua slt_pkt slt_form; simp only [slt_dw_ext]

lemma slt_lc_order (H : StepCtx M T L fam spec τ) (hσ : 0 ≤ σ) {n : ℕ} (c : ColorList M n σ) :
    UO D w1 (n + 1) fun (_ : Unit) ζ => (∑ p : Fin L × Fin L, evalColor T c (fun _ => True)
      (pCfg M T fam spec h ζ (bSite L 0 p))) - slt_lc fam h c ζ :=
  (UO.fsum (D := D) Finset.univ fun (p : Fin L × Fin L) _ =>
    (slt_color_lead (T := T) (spec := spec) (fam := fam) (D := D) h H hσ c).move1 fun _ : Unit => bSite L 0 p).congr
    fun _ ζ _ _ => by unfold slt_lc; rw [Finset.sum_sub_distrib]

lemma slt_lq_order (H : StepCtx M T L fam spec τ) (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) :
    UO D w1 3 fun (_ : Unit) ζ => (∑ p : Fin L × Fin L, evalQuad T c (fun _ => True)
      (pCfg M T fam spec h ζ (bSite L 0 p))) - slt_lq (M := M) fam h c ζ :=
  (UO.fsum (D := D) Finset.univ fun (p : Fin L × Fin L) _ =>
    (slt_quad_lead (T := T) (spec := spec) (fam := fam) (D := D) h H hσ c).move1 fun _ : Unit => bSite L 0 p).congr
    fun _ ζ _ _ => by unfold slt_lq; rw [Finset.sum_sub_distrib]

end Lead

end PCMMassGap
