-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitChain30B
import Mathlib

/-!
# Section 3, the canonical orbit: values at the zero field, angles and fine spins

At the zero field all spins are the identity, the rows and the predicted angles vanish. The predicted angles, the
angles and the fine spins have uniform expansions (`uMu`, `uAng`, `uQ`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

section Zero

variable {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {L : ℕ}
  (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L) (h : ℕ)

/-- Summability of the kernel of `ℓ_h`. -/
lemma ell_summable (h : ℕ) (j k : Fin 2) : Summable fun a => fam.ell h j k a := by
  refine Summable.of_abs (summable_of_sum_le (c := fam.C_M) (fun a => abs_nonneg _) fun S => ?_)
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) (fam.ell_moment h j k S)
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg fam.hm_op.le
    (by exact_mod_cast add_nonneg (abs_nonneg _) (abs_nonneg _))))

/-- The rows of `X_h` annihilate constants. -/
lemma X_row_sum_zero (h : ℕ) (e : Fin 4) (x : LatticeSite) : ∑' y, fam.X_ker h (e, x) y = 0 := by
  by_cases he : (e : ℕ) < 2
  · have e0 : (⟨((⟨e, he⟩ : Fin 2) : ℕ), Nat.lt_add_right 2 (⟨e, he⟩ : Fin 2).2⟩ : Fin 4) = e := rfl
    have h1 := fun v => fam.X_direct h ⟨e, he⟩ x v
    simp only [e0] at h1
    simp only [h1]
    rw [tsum_mul_left]
    set x' : LatticeSite := (x.1 + (unitAxisStep ⟨e, he⟩).1, x.2 + (unitAxisStep ⟨e, he⟩).2)
    have s1 : HasSum (fun v => if v = x' then (1 : ℝ) else 0) 1 := hasSum_ite_eq x' 1
    have s2 : HasSum (fun v => if v = x then (1 : ℝ) else 0) 1 := hasSum_ite_eq x 1
    rw [(s1.sub s2).tsum_eq, sub_self, mul_zero]
  · have he2 : (e : ℕ) - 2 < 2 := by omega
    have e0 : (⟨((⟨(e : ℕ) - 2, he2⟩ : Fin 2) : ℕ) + 2,
        Nat.add_lt_add_right (⟨(e : ℕ) - 2, he2⟩ : Fin 2).2 2⟩ : Fin 4) = e :=
      Fin.ext (by simp only; omega)
    have h1 := fun v => fam.X_aux h ⟨(e : ℕ) - 2, he2⟩ x v
    simp only [e0] at h1
    simp only [h1]
    have key : ∀ (k : Fin 2) (u : LatticeSite), HasSum
        (fun v : LatticeSite => fam.ell h ⟨(e : ℕ) - 2, he2⟩ k (v.1 - x.1 - u.1, v.2 - x.2 - u.2))
        (∑' a, fam.ell h ⟨(e : ℕ) - 2, he2⟩ k a) := fun k u => by
      let E : LatticeSite ≃ LatticeSite :=
        { toFun := fun v => (v.1 - x.1 - u.1, v.2 - x.2 - u.2)
          invFun := fun v => (v.1 + x.1 + u.1, v.2 + x.2 + u.2)
          left_inv := fun v => by ext <;> simp only <;> ring
          right_inv := fun v => by ext <;> simp only <;> ring }
      exact E.hasSum_iff.mpr (ell_summable fam h ⟨(e : ℕ) - 2, he2⟩ k).hasSum
    have h2 : HasSum (fun v : LatticeSite => ∑ k : Fin 2,
        (fam.ell h ⟨(e : ℕ) - 2, he2⟩ k (v.1 - x.1 - (unitAxisStep k).1, v.2 - x.2 - (unitAxisStep k).2) -
          fam.ell h ⟨(e : ℕ) - 2, he2⟩ k (v.1 - x.1, v.2 - x.2))) (∑ _k : Fin 2, (0 : ℝ)) := by
      refine hasSum_sum fun k _ => ?_
      have h3 := (key k (unitAxisStep k)).sub (key k (0, 0))
      simp only [sub_zero, sub_self] at h3
      exact h3
    rw [h2.tsum_eq]; simp

lemma ksM_const {κ : Type} {N : ℕ} (a : κ → ℝ) (C : Matrix (Fin N) (Fin N) ℂ) :
    ksM a (fun _ => C) = ((∑' j, a j : ℝ) : ℂ) • C := by
  rw [← matOf_matCoord (((∑' j, a j : ℝ) : ℂ) • C)]
  unfold ksM
  congr 1
  funext k
  rw [UM.matCoord_smul, tsum_mul_right]

lemma pV_zero (Y : LatticeSite) : pV M T (fun _ => 0) Y = 1 := expMat_zero T

lemma pCoarse_zero (g : Fin 8) (e : Fin 4) (Y : LatticeSite) :
    pCoarse M T fam h (fun _ => 0) g e Y = 0 := by
  unfold pCoarse
  simp only [pV_zero]
  rw [ksM_const, X_row_sum_zero]; simp

lemma pFine_one (g : Fin 8) (e : Fin 4) (x : LatticeSite) : pFine M fam h (fun _ => 1) g e x = 0 := by
  unfold pFine
  rw [ksM_const, X_row_sum_zero]; simp

lemma pNu_zero (g : Fin 8) (e : Fin 4) (x : LatticeSite) : pNu M T fam h (fun _ => 0) g e x = 0 := by
  unfold pNu
  simp only [pCoarse_zero, ksM_const, smul_zero, Finset.sum_const_zero]

lemma pW_zero (g : Fin 8) (Y : LatticeSite) : pW M T fam h (fun _ => 0) g Y = 0 := by
  unfold pW
  simp only [pCoarse_zero, ksM_const, smul_zero, Finset.sum_const_zero]

lemma pProj_one (Y : LatticeSite) : pProj M spec (fun _ => (1 : MatM M)) Y = 1 := by
  unfold pProj
  rw [pMean_one fun _ => rfl]
  have hone : M.ρ (1 : M.G) = 1 := map_one M.ρ
  have hz : frobNormSq ((1 : MatM M) - M.ρ 1) = 0 := by
    rw [hone, sub_self]; unfold frobNormSq frobInner; simp
  have h1 := spec.proj_nearest 1 ⟨1, by rw [hz]; have := spec.hδ_pos; positivity⟩ 1
  rw [hz] at h1
  have h2 := le_antisymm h1 (frobNormSq_nonneg_oc _)
  rw [frobNormSq_eq_sum_oc] at h2
  have h3 : ∀ i j, ((1 : MatM M) - M.ρ (spec.proj 1)) j i = 0 := fun i j => by
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => by positivity).mp h2 i (Finset.mem_univ i)
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).mp h4 j (Finset.mem_univ j)
    refine Complex.ext ?_ ?_
    · have := sq_nonneg (((1 : MatM M) - M.ρ (spec.proj 1)) j i).im
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (by nlinarith [sq_nonneg (((1 : MatM M) - M.ρ (spec.proj 1)) j i).re])
    · have := sq_nonneg (((1 : MatM M) - M.ρ (spec.proj 1)) j i).re
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (by nlinarith [sq_nonneg (((1 : MatM M) - M.ρ (spec.proj 1)) j i).im])
  ext i j
  have := h3 j i
  rw [Matrix.sub_apply, sub_eq_zero] at this
  exact this.symm

lemma pResF_zero (g : Fin 8) (e : Fin 4) (x : LatticeSite) :
    pResF M T fam h (fun _ => 0) (fun _ => 1) g e x = 0 := by
  unfold pResF; rw [pFine_one, pNu_zero]; simp

lemma pResO_zero (g : Fin 8) (Y : LatticeSite) :
    pResO M T fam spec h (fun _ => 0) (fun _ => 1) g Y = 0 := by
  unfold pResO; rw [pProj_one, pW_zero, pV_zero]; simp

lemma pBase_zero : pBase M T L (fun _ => 0) = fun _ => 1 := funext fun x => pV_zero T _

lemma pAffF_zero (g : Fin 8) (e : Fin 4) (x : LatticeSite) (a : Fin M.dim) :
    pAffF M T fam h (fun _ => 0) g e x a = 0 := by
  unfold pAffF; rw [pBase_zero, pResF_zero]; unfold frobInner; simp

lemma pAffO_zero (g : Fin 8) (Y : LatticeSite) (a : Fin M.dim) :
    pAffO M T fam spec h (fun _ => 0) g Y a = 0 := by
  unfold pAffO; rw [pBase_zero, pResO_zero]; unfold frobInner; simp

lemma pGrad_zero (x : LatticeSite) (a : Fin M.dim) : pGrad M T fam spec h (fun _ => 0) x a = 0 := by
  unfold pGrad; simp [pAffF_zero, pAffO_zero]

lemma pMu_zero (x : LatticeSite) (a : Fin M.dim) : pMu M T fam spec h (fun _ => 0) x a = 0 := by
  unfold pMu; simp [pGrad_zero]

lemma pAng_zero (x : LatticeSite) (a : Fin M.dim) : pAng M T fam spec h (fun _ => 0) x a = 0 := by
  unfold pAng; simp [pMu_zero]

lemma pQ_zero (x : LatticeSite) : pQ M T fam spec h (fun _ => 0) x = 1 := by
  unfold pQ
  rw [pV_zero, mul_one, show pAng M T fam spec h (fun _ => 0) x = 0 from funext (pAng_zero T fam spec h x)]
  exact expMat_zero T

end Zero

/-! ### Expansions of the angles -/

section Angles

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ : ℝ} {σ β : ℝ}

/-- The configuration with all angles zero as a family. -/
noncomputable def qB (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (L : ℕ) :
    QFam M L σ β := fun _ ζ y => (pBase M T L ζ y, pBase M T L ζ y)

/-- Tangent coordinates of the fine rows at angle zero. -/
lemma uAffF (H : StepCtx M T L fam spec τ) (g : Fin 8) (e : Fin 4) (a : Fin M.dim) :
    UT (frm M L σ β H.τ_pos.le fun x : LatticeSite => tF L g x) 6 fun x ζ =>
      (pAffF M T fam x.1.h ζ g e x.2 a, pAffF M T fam (x.1.h + 1) ζ g e x.2 a) := by
  have h1 := uResF H (q := qB (σ := σ) (β := β) T L) (uBase H) g e
  have h2 := UM.frobInner (UM.const (T a)) h1
  exact h2

/-- Tangent coordinates of the observation rows at angle zero. -/
lemma uAffO (H : StepCtx M T L fam spec τ) (g : Fin 8) (a : Fin M.dim) :
    UT (frm M L σ β H.τ_pos.le fun Y : LatticeSite => latScale L (tC g Y)) 6 fun x ζ =>
      (pAffO M T fam spec x.1.h ζ g x.2 a, pAffO M T fam spec (x.1.h + 1) ζ g x.2 a) := by
  have h1 := uResO H (q := qB (σ := σ) (β := β) T L) (uBase H)
    (fun _ y => by unfold qB; rw [pBase_zero]) g
  have h2 := UM.frobInner (UM.const (T a)) h1
  exact h2

lemma blockAvgKernel_le_one (hL : 6 ≤ L) (x : LatticeSite) :
    |blockAvgKernel smoothL5Profile1D L (blk L x) x| ≤ 1 := by
  have h0 := blockAvgKernel_nonneg_sff (L := L) (blk L x) x
  rw [abs_of_nonneg h0]
  -- move the block to the origin
  set a : LatticeSite := (-(blk L x).1, -(blk L x).2)
  have h1 := blockAvgKernel_shift_oc (L := L) (blk L x) x a
  have h2 : latAdd (blk L x) a = (0, 0) := by simp [latAdd, a]
  rw [h2] at h1
  rw [← h1]
  by_cases hm : latAdd x (latScale L a) ∈ blockAnchorSites L (0, 0)
  · rw [← blockAvgKernel_sum_one_sff hL]
    exact Finset.single_le_sum (f := fun o => blockAvgKernel smoothL5Profile1D L (0, 0) o)
      (fun o _ => blockAvgKernel_nonneg_sff _ _) hm
  · rw [blockAvgKernel_zero_outside_sff hm]; exact zero_le_one

/-- The gradient. -/
lemma uGrad (H : StepCtx M T L fam spec τ) (a : Fin M.dim) :
    UT (frm M L σ β H.τ_pos.le fun x : LatticeSite => x) 6 fun x ζ =>
      (pGrad M T fam spec x.1.h ζ x.2 a, pGrad M T fam spec (x.1.h + 1) ζ x.2 a) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have h1 : ∀ (g : Fin 8) (e : Fin 4), UT (frm M L σ β H.τ_pos.le fun x : LatticeSite => x) 6 fun x ζ =>
      (∑' y, fam.X_ker x.1.h (e, y) (tF L (gInv g) x.2) * pAffF M T fam x.1.h ζ g e y a,
        ∑' y, fam.X_ker (x.1.h + 1) (e, y) (tF L (gInv g) x.2) *
          pAffF M T fam (x.1.h + 1) ζ g e y a) := fun g e =>
    UT.ksum' (Φ := frm M L σ β H.τ_pos.le fun x : LatticeSite => x) (uAffF H g e a)
      (fun x (y : LatticeSite) => (x.1, y)) (fun x y => fam.X_ker x.1.h (e, y) (tF L (gInv g) x.2))
      (fun x y => fam.X_ker (x.1.h + 1) (e, y) (tF L (gInv g) x.2))
      (fun x y => Real.exp (τ * (latDist (tF L (gInv g) x.2) y / L))) (fun x y => rfl)
      (fun x y => Real.one_le_exp (mul_nonneg H.τ_pos.le (div_nonneg (latDist_nonneg_oc _ _) hL.le)))
      (fun x y l => lwt_move H.τ_pos.le (le_of_eq (by
        rw [← latDist_tF L g (tF L (gInv g) x.2) y, tF_inv'])) l)
      (fun x S => X_pair_col_fine H x.1.h x.1.hA x.1.hist1 e (tF L (gInv g) x.2) S)
  have h2 : ∀ g : Fin 8, UT (frm M L σ β H.τ_pos.le fun x : LatticeSite => x) 6 fun x ζ =>
      (pAffO M T fam spec x.1.h ζ g (tC (gInv g) (blk L x.2)) a,
        pAffO M T fam spec (x.1.h + 1) ζ g (tC (gInv g) (blk L x.2)) a) := fun g => by
    refine UT.move (uAffO (σ := σ) (β := β) H g a)
      (fun x : DI M L σ β × LatticeSite => (x.1, tC (gInv g) (blk L x.2))) (fun x => rfl)
      (c := Real.exp (τ * 2)) (Real.one_le_exp (by have := H.τ_pos; positivity))
      fun x l => lwt_move H.τ_pos.le ?_ l
    simp only [tC_inv']
    rw [div_le_iff₀ hL]; exact latDist_blk_le _
  have h3 := (UT.fsum fun g : Fin 8 => UT.fsum fun e : Fin 4 => h1 g e).rmul StepModel.rowWeight
  have h4 := (UT.fsum fun g : Fin 8 => (h2 g).cmul
    (c := fun x => (blockAvgKernel smoothL5Profile1D L (blk L x.2) x.2,
      blockAvgKernel smoothL5Profile1D L (blk L x.2) x.2)) (K := 1) fun x =>
        (pairNorm_diag _).trans_le (blockAvgKernel_le_one H.six x.2)).rmul StepModel.rowWeight
  refine (h3.sub h4).congr fun x ζ => ?_
  ext <;> simp [pGrad, Prod.fst_sum, Prod.snd_sum]

/-- The predicted angles. -/
lemma uMu (H : StepCtx M T L fam spec τ) (a : Fin M.dim) :
    UT (frm M L σ β H.τ_pos.le fun x : LatticeSite => x) 6 fun x ζ =>
      (pMu M T fam spec x.1.h ζ x.2 a, pMu M T fam spec (x.1.h + 1) ζ x.2 a) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  obtain ⟨K, hK⟩ := C_pair_sum H
  have h1 := UT.ksum' (Φ := frm M L σ β H.τ_pos.le fun x : LatticeSite => x) (uGrad H a)
    (fun x (y : LatticeSite) => (x.1, y)) (fun x y => fam.C_ker x.1.h x.2 y)
    (fun x y => fam.C_ker (x.1.h + 1) x.2 y) (fun x y => Real.exp (τ * (latDist x.2 y / L)))
    (fun x y => rfl)
    (fun x y => Real.one_le_exp (mul_nonneg H.τ_pos.le (div_nonneg (latDist_nonneg_oc _ _) hL.le)))
    (fun x y l => lwt_move H.τ_pos.le le_rfl l) (fun x S => hK x.1.h x.1.A x.1.hA x.1.hist x.2 S)
  exact h1.neg

/-- The angles. -/
lemma uAng (H : StepCtx M T L fam spec τ) (a : Fin M.dim) :
    UT (frm M L σ β H.τ_pos.le fun x : LatticeSite => x) 6 fun x ζ =>
      (pAng M T fam spec x.1.h ζ x.2 a, pAng M T fam spec (x.1.h + 1) ζ x.2 a) := by
  refine (uMu H a).add (UT.leg (K := 1) (by norm_num)
    (l := fun x : DI M L σ β × LatticeSite => (Sum.inr (x.2, a) : Leg M.dim)) fun x => ?_)
  change Real.exp (τ * (latDist x.2 x.2 / L)) ≤ 1
  rw [latDist_self_oc]; simp

/-- The fine spins as a family. -/
noncomputable def qF (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L) :
    QFam M L σ β := fun s ζ y => (pQ M T fam spec s.h ζ y, pQ M T fam spec (s.h + 1) ζ y)

/-- The fine spins. -/
lemma uQ (H : StepCtx M T L fam spec τ) :
    UM (frm M L σ β H.τ_pos.le fun x : LatticeSite => x) 6
      fun x ζ => qF (σ := σ) (β := β) T fam spec x.1 ζ x.2 := by
  have h1 : UM (frm M L σ β H.τ_pos.le fun x : LatticeSite => x) 6 fun x ζ =>
      (expMat T (pAng M T fam spec x.1.h ζ x.2), expMat T (pAng M T fam spec (x.1.h + 1) ζ x.2)) :=
    fun k => UT.comp (hasPoly_expMat T 6 k) (fun a => uAng H a) fun a x => by
      rw [pAng_zero, pAng_zero]; rfl
  exact h1.mul (uVblk H fun x => x)

omit [NeZero L] in
lemma qF_zero (s : DI M L σ β) (y : LatticeSite) :
    qF (σ := σ) (β := β) T fam spec s (fun _ => 0) y = (1, 1) := by
  unfold qF; rw [pQ_zero, pQ_zero]

end Angles

end PCMMassGap
