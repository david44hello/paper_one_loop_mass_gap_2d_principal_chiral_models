-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitCoarseQ30B
public import PCMMassGap.Proofs.KineticCompensationAndBulkDrift30B
import Mathlib

/-!
# Section 3, the canonical orbit: the output kinetic energy

`orbKin fam h T Y` is the output kinetic energy at the anchor for the configuration `exp Y` on `ℤ²`. On a torus it is `kinAnchor`. Its
expansion starts with a quadratic form with the kernel `X_{h+1}`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

section Kin

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ : ℝ}

/-- One row of `X_{h+1} V` at the anchor. -/
noncomputable def rowC (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (Y : CLeg M.dim → ℝ) (g : Fin 8) (e : Fin 4) : MatM M :=
  ((StepModel.rowWeight : ℝ) : ℂ) • ksM (fun Z => fam.X_ker (h + 1) (e, 0) Z) fun Z => expMat T fun a => Y (tC g Z, a)

/-- **The output kinetic energy at the anchor.** -/
noncomputable def orbKin (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (Y : CLeg M.dim → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ g : Fin 8, ∑ e : Fin 4, frobNormSq (rowC fam h T Y g e)

omit [NeZero L] in
lemma rowC_eq (h : ℕ) (ζ : Leg M.dim → ℝ) (g : Fin 8) (e : Fin 4) :
    pCoarse M T fam h ζ g e 0 = rowC fam h T (fun y => ζ (.inl y)) g e := rfl

/-- The kinetic energy on a torus. -/
lemma kinAnchor_eq {σ : ℝ} (hT : IsLieFrame M T) (h : ℕ) (l : CanonLists M σ) (m : ℕ) [NeZero m]
    (Y : TorusSite m → Fin M.dim → ℝ) (g : ℝ) :
    (fullModel T fam spec h l).kinAnchor m (fun x => expG M T fun a => g * Y x a) =
      orbKin fam h T fun y => g * yFld Y y := by
  unfold StepModel.kinAnchor orbKin
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g' _ => ?_
  have hsum : ∀ F : Fin 4 × TorusSite m → ℝ, ∑ p, F p = ∑ e, ∑ x, F (e, x) := fun F => Fintype.sum_prod_type F
  rw [hsum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : ∀ x : TorusSite m, (coarseTurn m g' x = 0) ↔ x = projTorus m 0 := fun x => by
    have h2 := cturn_eq_iff (m := m) g' 0 x
    have h0 : projTorus m (0 : LatticeSite) = 0 := by unfold projTorus; simp
    rw [tC_zero, h0] at h2
    rw [h0]; exact h2
  simp only [h1]
  rw [Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ite_true]
  have h2 := coarseStack_eq (L := L) (fam := fam) (spec := spec) h l m hT (fun x a => g * Y x a)
    (fun (_ : TorusSite (m * L)) (_ : Fin M.dim) => (0 : ℝ)) g' e 0
  unfold cfgOf at h2
  rw [h2, rowC_eq]
  rfl

/-- Parameters of a pair of depths. -/
structure KI (L : ℕ) where
  h : ℕ
  A : ℝ
  hA : 0 ≤ A
  hist : A * (L : ℝ) ^ (-((h : ℤ) + 1)) ≤ 1

/-- Frame of a row, seen from the site `p`. -/
noncomputable def kfr (L d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) {X : Type} (p : X → LatticeSite) : Frame (KI L × X) (CLeg d) where
  A x := x.1.A
  w x y := Real.exp (ρ * latDist (p x.2) y.1)
  hA x := x.1.hA
  hw x y := Real.one_le_exp (mul_nonneg hρ (latDist_nonneg_oc _ _))

lemma uRowC (H : StepCtx M T L fam spec τ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρτ : ρ ≤ τ) (g : Fin 8) (e : Fin 4) :
    UM (cfr M.dim (fun x : KI L => x.A) (fun x => x.hA) hρ) 6 fun x Y =>
      (rowC fam x.h T Y g e, rowC fam (x.h + 1) T Y g e) := by
  have h1 : UM (kfr L M.dim hρ fun Z : LatticeSite => Z) 6 fun x Y =>
      (expMat T fun a => Y (x.2, a), expMat T fun a => Y (x.2, a)) := fun k =>
    UT.comp (hasPoly_expMat T 6 k) (fun a => UT.leg (K := 1) (by norm_num)
      (l := fun x : KI L × LatticeSite => ((x.2, a) : CLeg M.dim)) fun x => by
        change Real.exp (ρ * latDist x.2 x.2) ≤ 1
        rw [latDist_self_oc]; simp) fun a x => rfl
  have h2 := UM.ksM (Φ := cfr M.dim (fun x : KI L => x.A) (fun x => x.hA) hρ) h1
    (fun x (Z : LatticeSite) => (x, tC g Z)) (fun x Z => fam.X_ker (x.h + 1) (e, 0) Z)
    (fun x Z => fam.X_ker (x.h + 1 + 1) (e, 0) Z) (fun x Z => Real.exp (τ * latDist 0 Z))
    (fun x Z => rfl) (fun x Z => Real.one_le_exp (mul_nonneg H.τ_pos.le (latDist_nonneg_oc _ _)))
    (fun x Z l => by
      change Real.exp (ρ * latDist 0 l.1) ≤ Real.exp (τ * latDist 0 Z) * Real.exp (ρ * latDist (tC g Z) l.1)
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h3 := latDist_triangle_oc 0 (tC g Z) l.1
      have h4 : latDist 0 (tC g Z) = latDist 0 Z := by
        have := latDist_tC g 0 Z; rwa [tC_zero] at this
      rw [h4] at h3
      have h5 := mul_le_mul_of_nonneg_left h3 hρ
      have h6 := mul_le_mul_of_nonneg_right hρτ (latDist_nonneg_oc 0 Z)
      linarith)
    (fun x S => X_pair_sum H (x.h + 1) x.hA (by
      have := x.hist
      push_cast; exact this) e 0 S)
  exact h2.smul StepModel.rowWeight

/-- **Expansion of the kinetic energy.** -/
theorem uKinC (H : StepCtx M T L fam spec τ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρτ : ρ ≤ τ) :
    UT (cfr M.dim (fun x : KI L => x.A) (fun x => x.hA) hρ) 6 fun x Y =>
      (orbKin fam x.h T Y, orbKin fam (x.h + 1) T Y) := by
  have h1 := (UT.fsum fun g : Fin 8 => UT.fsum fun e : Fin 4 =>
    UM.frobInner (uRowC H hρ hρτ g e) (uRowC H hρ hρτ g e)).rmul (1 / 2)
  refine h1.congr fun x Y => ?_
  unfold orbKin frobNormSq
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

/-! ### Leading part -/

/-- Linear part of a row. -/
noncomputable def lRow (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (Y : CLeg M.dim → ℝ) (g : Fin 8)
    (e : Fin 4) (a : Fin M.dim) : ℝ := ∑' Z, fam.X_ker (h + 1) (e, 0) Z * Y (tC g Z, a)

/-- Leading part of the kinetic energy. -/
noncomputable def leadK (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (Y : CLeg M.dim → ℝ) : ℝ :=
  (1 / 16 : ℝ) * ∑ g : Fin 8, ∑ e : Fin 4, ∑ a, lRow fam h Y g e a ^ 2

omit [NeZero L] in
lemma leadK_smul (h : ℕ) (t : ℝ) (Y : CLeg M.dim → ℝ) :
    leadK fam h (fun y => t * Y y) = t ^ 2 * leadK fam h Y := by
  have h1 : ∀ g e a, lRow fam h (fun y => t * Y y) g e a = t * lRow fam h Y g e a := fun g e a => by
    unfold lRow; rw [← tsum_mul_left]; exact tsum_congr fun Z => by ring
  unfold leadK
  simp only [h1, mul_pow, ← Finset.mul_sum]; ring

theorem kinC_lead (hT : IsLieFrame M T) (h : ℕ) {D : (CLeg M.dim → ℝ) → Prop} :
    UO D w1 3 fun (_ : Unit) Y => orbKin fam h T Y - leadK fam h Y := by
  have h1 : Tan T D (fun (z : LatticeSite) Y => expMat T (fun a => Y (z, a)) - 1) fun z Y a => Y (z, a) :=
    Tan.expMat fun a => UO.leg1 fun z : LatticeSite => ((z, a) : CLeg M.dim)
  have h2 : ∀ (g : Fin 8) (e : Fin 4), Tan T D (fun (_ : Unit) Y => rowC fam h T Y g e)
      fun _ Y a => StepModel.rowWeight * lRow fam h Y g e a := fun g e =>
    (h1.ksM_one (Y := Unit) (fun _ Z => tC g Z) (fun _ Z => fam.X_ker (h + 1) (e, 0) Z)
      (fun _ S => X_rowB fam (h + 1) e 0 S) fun _ => X_row_sum_zero fam (h + 1) e 0).smul StepModel.rowWeight
  have hge : ∀ (g : Fin 8) (e : Fin 4), UO D w1 3 fun (_ : Unit) Y => frobNormSq (rowC fam h T Y g e) -
      ∑ a, (StepModel.rowWeight * lRow fam h Y g e a) ^ 2 := fun g e => by
    have h4 := (h2 g e).sq hT.orth (k := 1) (by norm_num) (h2 g e).1
    exact h4
  have h3 := (UO.fsum (D := D) (w := w1) (k := 3) Finset.univ fun (g : Fin 8) _ =>
    UO.fsum (D := D) (w := w1) (k := 3) Finset.univ fun (e : Fin 4) _ => hge g e).smul (1 / 2)
  have key : ∀ Y : CLeg M.dim → ℝ, (1 / 2 : ℝ) * ∑ g : Fin 8, ∑ e : Fin 4, (frobNormSq (rowC fam h T Y g e) -
      ∑ a, (StepModel.rowWeight * lRow fam h Y g e a) ^ 2) = orbKin fam h T Y - leadK fam h Y := fun Y => by
    have e1 : ∀ g e a, (StepModel.rowWeight * lRow fam h Y g e a) ^ 2 = 1 / 8 * lRow fam h Y g e a ^ 2 := fun g e a => by
      rw [mul_pow, sq StepModel.rowWeight, rowWeight_sq]
    have e2 : ∑ g : Fin 8, ∑ e : Fin 4, (frobNormSq (rowC fam h T Y g e) -
        ∑ a, (StepModel.rowWeight * lRow fam h Y g e a) ^ 2) =
        (∑ g : Fin 8, ∑ e : Fin 4, frobNormSq (rowC fam h T Y g e)) -
          1 / 8 * ∑ g : Fin 8, ∑ e : Fin 4, ∑ a, lRow fam h Y g e a ^ 2 := by
      simp only [e1, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [e2]
    unfold orbKin leadK
    ring
  have h5 : (fun (_ : Unit) (Y : CLeg M.dim → ℝ) => (1 / 2 : ℝ) * ∑ g : Fin 8, ∑ e : Fin 4,
      (frobNormSq (rowC fam h T Y g e) - ∑ a, (StepModel.rowWeight * lRow fam h Y g e a) ^ 2)) =
      fun (_ : Unit) Y => orbKin fam h T Y - leadK fam h Y := funext fun _ => funext key
  rw [← h5]
  exact h3

/-! ### Symmetries -/

omit [NeZero L] in
/-- Fixed factors on both sides. -/
lemma kinC_two_sided (hT : IsLieFrame M T) (h : ℕ) {u w : M.G} {Y Y' : CLeg M.dim → ℝ}
    (hY : ∀ z, expMat T (fun a => Y' (z, a)) = M.ρ u * expMat T (fun a => Y (z, a)) * M.ρ w) :
    orbKin fam h T Y' = orbKin fam h T Y := by
  have hb : ∀ (z : LatticeSite) k, |matCoord (expMat T fun a => Y (z, a)) k| ≤ M.repDim := fun z k =>
    matCoord_unitary (by rw [← hT.rho_expG_eq]; exact M.ρ_unitary _) k
  have key : ∀ (g : Fin 8) (e : Fin 4), rowC fam h T Y' g e = M.ρ u * rowC fam h T Y g e * M.ρ w := fun g e => by
    unfold rowC
    simp only [hY]
    have hs : Summable fun Z => |fam.X_ker (h + 1) (e, 0) Z| :=
      summable_of_sum_le (fun _ => abs_nonneg _) fun S =>
        (Finset.sum_le_sum fun y _ => le_mul_of_one_le_right (abs_nonneg _)
          (Real.one_le_exp (mul_nonneg fam.hm_op.le (latDist_nonneg_oc _ _)))).trans (X_row_le fam (h + 1) e 0 S)
    rw [ksM_two_sided hs (fun Z k => hb (tC g Z) k), Matrix.mul_smul, Matrix.smul_mul]
  have key2 : ∀ (g : Fin 8) (e : Fin 4), frobNormSq (rowC fam h T Y' g e) = frobNormSq (rowC fam h T Y g e) :=
    fun g e => by
      rw [key]
      exact frobInner_two_sided _ _ _ _ (M.ρ_unitary u) (orb_rho_mul_star w)
  unfold orbKin
  simp only [key2]

omit [NeZero L] in
lemma kinC_turn (h : ℕ) (g₀ : Fin 8) (Y : CLeg M.dim → ℝ) : orbKin fam h T (cSq g₀ Y) = orbKin fam h T Y := by
  have key : ∀ (g : Fin 8) (e : Fin 4), rowC fam h T (cSq g₀ Y) g e = rowC fam h T Y (sqMul g₀ g) e := fun g e => by
    unfold rowC cSq
    simp only [tC_mul]
  have h1 := (sqPerm g₀).sum_comp fun g => ∑ e : Fin 4, frobNormSq (rowC fam h T Y g e)
  change (∑ g : Fin 8, ∑ e : Fin 4, frobNormSq (rowC fam h T Y (sqMul g₀ g) e)) = _ at h1
  unfold orbKin
  simp only [key]
  rw [h1]

end Kin

end PCMMassGap
