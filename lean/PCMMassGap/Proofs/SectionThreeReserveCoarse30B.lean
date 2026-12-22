-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeReserveFine30B
import PCMMassGap.Proofs.SectionThreeStepTests30B
import Mathlib

/-!
# Section 3, the core reserve: the observation rows and the clipped output rows

`v1.tex` lines 957-960, `[SharpO4, Appendix C.3]`.

* `obs_rows_ge`: the assigned observation rows pay `t²` for each noise seed.
* `rowC_nonneg`, `coarse_rows_ge`: the masked second part of `C` cancels, and an output seed pays at least
  `(c₀ / 2 - d₀) t' r' / 8`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

set_option linter.unusedSectionVars false

namespace ReserveCtx

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} {𝒮 : StepModel M L σ} {m : ℕ} [NeZero m]
  {W t τ R r : ℝ} {V : TorusConfig M m} {q : TorusConfig M (m * L)} {tag : TorusSite m → Fin L × Fin L}
  {Cp : Finset (Seed m L)} (C : ReserveCtx 𝒮 m W t τ R r V q tag Cp)

lemma rowWeight_ge : (1 : ℝ) / 3 ≤ StepModel.rowWeight := by
  have h1 := StepModel.rowWeight_sq
  have h2 := StepModel.rowWeight_pos
  nlinarith

include C

/-- A noise seed pays `t²` if `W` is large. -/
lemma rowB_noise_ge (hW : 27 * opC 𝒮.fam ^ 2 + 6 ≤ W) (o : ObsRow m)
    (ho : (.inr (.inl (coarseTurn m o.1 o.2)) : Seed m L) ∈ Cp) : t ^ 2 ≤ 𝒮.rowB m τ V q tag o := by
  have ht := C.t_pos
  have h1 := C.tests.2.1 _ ho
  have h2 := C.w_le o
  set w := 𝒮.wOf m (𝒮.zeta m τ V) o with hw
  have h3 : fnorm (𝒮.obsStack m V q tag o) = StepModel.rowWeight *
      M.chordDist (V (coarseTurn m o.1 o.2)) (𝒮.obsCenter m q tag (coarseTurn m o.1 o.2)) := by
    unfold StepModel.obsStack
    rw [fnorm_smul, abs_of_pos StepModel.rowWeight_pos, fnorm_rho_sub]
  have h4 : 1 / 3 * (W * t) ≤ fnorm (𝒮.obsStack m V q tag o) := by
    rw [h3]
    have hW0 : 0 ≤ W := le_trans (by positivity) hW
    exact mul_le_mul rowWeight_ge h1 (by positivity) StepModel.rowWeight_pos.le
  have h5 := fnorm_add_le (𝒮.obsStack m V q tag o - w) w
  rw [sub_add_cancel] at h5
  have h6 : 2 * t ≤ fnorm (𝒮.obsStack m V q tag o - w) := by nlinarith
  unfold StepModel.rowB
  rw [← hw, ← fnorm_sq]
  nlinarith

lemma rowB_nonneg (o : ObsRow m) : 0 ≤ 𝒮.rowB m τ V q tag o := by
  unfold StepModel.rowB; rw [← fnorm_sq]; positivity

/-- The assigned observation rows. The rows of `sel` are compared with the squares `Sq` up to an error. -/
theorem obs_rows_ge (hW : 27 * opC 𝒮.fam ^ 2 + 6 ≤ W) (sel : ObsRow m → Prop) (Sq : ObsRow m → ℝ) {e : ℝ}
    (he : 0 ≤ e)
    (hsel : ∀ o, sel o → NearB Cp (5 * R) (coarseTurn m o.1 o.2) ∧
      ¬NearB Cp 0 (coarseTurn m o.1 o.2) ∧ Sq o - e ≤ 𝒮.rowB m τ V q tag o) :
    t ^ 2 * ((Finset.univ.filter fun Y : TorusSite m => (.inr (.inl Y) : Seed m L) ∈ Cp).card : ℝ) -
      8 * (Cp.card * (2 * (5 * R) + 6 * L + 1) ^ 2) * e ≤
    (∑ o : ObsRow m, if NearB Cp (5 * R) (coarseTurn m o.1 o.2) then 𝒮.rowB m τ V q tag o else 0) -
      ∑ o : ObsRow m, if sel o then Sq o else 0 := by
  have ht := C.t_pos
  have hR := C.R_ge
  set P : ObsRow m → ℝ := fun o => if o.1 = 0 ∧ (.inr (.inl o.2) : Seed m L) ∈ Cp then t ^ 2 else 0 with hP
  have hturn : ∀ Y : TorusSite m, coarseTurn m 0 Y = Y := fun Y => rfl
  have hP_near : ∀ o, P o ≠ 0 → (.inr (.inl (coarseTurn m o.1 o.2)) : Seed m L) ∈ Cp := by
    intro o ho
    simp only [hP, ne_eq, ite_eq_right_iff, not_forall] at ho
    obtain ⟨⟨h1, h2⟩, -⟩ := ho
    rw [h1, hturn]; exact h2
  have hnear : ∀ Y : TorusSite m, (.inr (.inl Y) : Seed m L) ∈ Cp → NearB Cp 0 Y := by
    intro Y hY
    refine (nearC_of_mem hY (z := blockCorner m L Y) ?_ le_rfl).nearB'
    exact corner_mem_blockSites Y
  have hrow : ∀ o, P o - (if NearB Cp (5 * R) (coarseTurn m o.1 o.2) then e else 0) ≤
      (if NearB Cp (5 * R) (coarseTurn m o.1 o.2) then 𝒮.rowB m τ V q tag o else 0) -
        if sel o then Sq o else 0 := by
    intro o
    by_cases hs : sel o
    · obtain ⟨h1, h2, h3⟩ := hsel o hs
      have hP0 : P o = 0 := by
        by_contra hc
        exact h2 (hnear _ (hP_near o hc))
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left hs, hP0]
      linarith
    · rw [ite_eq_right hs, sub_zero]
      by_cases hn : NearB Cp (5 * R) (coarseTurn m o.1 o.2)
      · rw [ite_eq_left hn, ite_eq_left hn]
        by_cases hp : P o = 0
        · rw [hp]; linarith [C.rowB_nonneg o]
        · have h1 := C.rowB_noise_ge hW o (hP_near o hp)
          have h2 : P o ≤ t ^ 2 := by simp only [hP]; split_ifs; exacts [le_rfl, sq_nonneg t]
          linarith
      · have hP0 : P o = 0 := by
          by_contra hc
          exact hn ((hnear _ (hP_near o hc)).mono (by linarith))
        rw [ite_eq_right hn, ite_eq_right hn, hP0]
        linarith
  have hsum := Finset.sum_le_sum fun o (_ : o ∈ (Finset.univ : Finset (ObsRow m))) => hrow o
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  have hpay : t ^ 2 * ((Finset.univ.filter fun Y : TorusSite m => (.inr (.inl Y) : Seed m L) ∈ Cp).card : ℝ) ≤
      ∑ o, P o := by
    have h1 : (∑ Y : TorusSite m, if (.inr (.inl Y) : Seed m L) ∈ Cp then t ^ 2 else 0) =
        t ^ 2 * ((Finset.univ.filter fun Y : TorusSite m => (.inr (.inl Y) : Seed m L) ∈ Cp).card : ℝ) :=
      sum_ite_const_any _ _
    rw [← h1]
    refine (le_of_eq (Finset.sum_congr rfl fun Y _ => ?_)).trans
      (sum_comp_injective_le (φ := fun Y : TorusSite m => ((0, Y) : ObsRow m))
        (fun Y Y' h => (Prod.ext_iff.mp h).2) (F := P) fun o => ?_)
    · simp [hP]
    · simp only [hP]; split_ifs; exacts [sq_nonneg t, le_rfl]
  have hcount : ∑ o : ObsRow m, (if NearB Cp (5 * R) (coarseTurn m o.1 o.2) then e else 0) ≤
      8 * (Cp.card * (2 * (5 * R) + 6 * L + 1) ^ 2) * e := by
    refine (sum_ite_const_any (fun o : ObsRow m => NearB Cp (5 * R) (coarseTurn m o.1 o.2))
      (i₁ := fun _ => Classical.propDecidable _) e).trans_le ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (card_obsRow_near_le (by linarith)) he
  linarith

/-! ### Row `C` -/

/-- The chord read by `rowChord` on a direct output row. -/
lemma rowChord_coarse (g : Fin 8) (b : Bool) (x : TorusSite m) :
    𝒮.rowChord (𝒮.coarseStack m V (g, dirIdx b, x)) = torusBondChord M m V (cBond m g (x, b)) := by
  have h : 𝒮.rowChord (𝒮.coarseStack m V (g, ⟨(dirFin b).1, by omega⟩, x)) =
      torusBondChord M m (fun y => V (coarseTurn m g y)) (x, b) := by
    rw [𝒮.coarseStack_direct m C.cut_L V g (dirFin b) x, 𝒮.rowChord_direct, torusBondChord_eq,
      axisStep_eq, chordDist_symm_def]
    cases b <;> rfl
  rw [cBond_chord, ← h]
  cases b <;> rfl

omit C in
lemma rowC_direct_eq {d0 : ℝ} (E : CoarseRow m) (hE : (E.2.1 : ℕ) < 2) (hτ : 0 < τ) :
    𝒮.rowC m d0 τ V E = if 𝒮.rowChord (𝒮.coarseStack m V E) ≤ τ then 0 else
      (𝒮.fam.c0 - d0) * τ * 𝒮.rowChord (𝒮.coarseStack m V E) / 8 - 𝒮.fam.c0 * τ ^ 2 / 16 := by
  unfold StepModel.rowC StepModel.zeta StepModel.rowEnergy
  simp only [hE, ite_true]
  set X := 𝒮.coarseStack m V E
  set ρ := 𝒮.rowChord X with hρ
  have hc0 := 𝒮.fam.hc0
  have hX : frobNormSq X = 𝒮.fam.c0 / 8 * ρ ^ 2 := by
    rw [← fnorm_sq, 𝒮.fnorm_eq_rowChord, mul_pow, Real.sq_sqrt (by positivity)]
  split_ifs with h
  · rw [frobInner_self_eq, ← fnorm_sq]; ring
  · have hρ0 : 0 < ρ := hτ.trans (not_le.mp h)
    rw [frobInner_smul_left_t, frobInner_self_eq, ← fnorm_sq (((τ / ρ : ℝ) : ℂ) • X), fnorm_smul, mul_pow,
      sq_abs, fnorm_sq, hX]
    field_simp
    ring

omit C in
lemma rowC_aux_eq {d0 : ℝ} (E : CoarseRow m) (hE : ¬(E.2.1 : ℕ) < 2) : 𝒮.rowC m d0 τ V E = 0 := by
  unfold StepModel.rowC StepModel.zeta StepModel.rowEnergy
  simp only [hE, ite_false]
  split_ifs with h
  · rw [frobInner_self_eq, ← fnorm_sq]; ring
  · simp [frobNormSq, frobInner]

/-- Row `C` pays above the threshold. -/
lemma rowC_ge {d0 : ℝ} (hd0 : 0 < d0) (hd0c : d0 < 𝒮.fam.c0 / 16) (E : CoarseRow m) :
    0 ≤ 𝒮.rowC m d0 τ V E ∧ ((E.2.1 : ℕ) < 2 → τ < 𝒮.rowChord (𝒮.coarseStack m V E) →
      d0 / 64 * t ^ 2 ≤ 𝒮.rowC m d0 τ V E) := by
  have hτ := C.tau_pos
  have ht := C.t_pos
  have hc0 := 𝒮.fam.hc0
  by_cases hE : (E.2.1 : ℕ) < 2
  · rw [rowC_direct_eq E hE hτ]
    set ρ := 𝒮.rowChord (𝒮.coarseStack m V E)
    split_ifs with h
    · exact ⟨le_rfl, fun _ h' => absurd h (not_le.mpr h')⟩
    · have h1 : τ < ρ := not_le.mp h
      have h2 : 7 * 𝒮.fam.c0 / 128 * τ ^ 2 ≤
          (𝒮.fam.c0 - d0) * τ * ρ / 8 - 𝒮.fam.c0 * τ ^ 2 / 16 := by
        have h3 : (15 / 16 * 𝒮.fam.c0) * (τ * τ) ≤ (𝒮.fam.c0 - d0) * (τ * ρ) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left h1.le hτ.le) (by positivity) (by linarith)
        nlinarith
      have h4 : t ^ 2 / 4 ≤ τ ^ 2 := by have := C.tau_ge; nlinarith
      refine ⟨le_trans (by positivity) h2, fun _ _ => le_trans ?_ h2⟩
      nlinarith [mul_pos hc0 (mul_pos ht ht), mul_pos hd0 (mul_pos ht ht), sq_nonneg τ]
  · rw [rowC_aux_eq E hE]
    exact ⟨le_rfl, fun h => absurd h hE⟩

/-- The assigned rows `C` pay for the output seeds. -/
theorem coarse_rows_ge {d0 : ℝ} (hd0 : 0 < d0) (hd0c : d0 < 𝒮.fam.c0 / 16) :
    d0 / 64 * t ^ 2 * ((Finset.univ.filter fun b : TorusBond m =>
        (.inr (.inr b) : Seed m L) ∈ Cp).card : ℝ) ≤
      ∑ E : CoarseRow m, if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then 𝒮.rowC m d0 τ V E else 0 := by
  have ht := C.t_pos
  have hR := C.R_ge
  have h1 : (∑ b : TorusBond m, if (.inr (.inr b) : Seed m L) ∈ Cp then d0 / 64 * t ^ 2 else 0) =
      d0 / 64 * t ^ 2 * ((Finset.univ.filter fun b : TorusBond m =>
        (.inr (.inr b) : Seed m L) ∈ Cp).card : ℝ) := sum_ite_const_any _ _
  rw [← h1]
  let φ : TorusBond m → CoarseRow m := fun b => (0, dirIdx b.2, b.1)
  have hφ : Function.Injective φ := by
    rintro ⟨x, b⟩ ⟨x', b'⟩ h
    simp only [φ, Prod.mk.injEq, true_and] at h
    obtain ⟨h1, rfl⟩ := h
    cases b <;> cases b' <;> simp_all [dirIdx]
  refine le_trans (Finset.sum_le_sum fun b _ => ?_) (sum_comp_injective_le hφ
    (F := fun E : CoarseRow m => if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then 𝒮.rowC m d0 τ V E else 0)
    fun E => ?_)
  · by_cases hb : (.inr (.inr b) : Seed m L) ∈ Cp
    · have hn : NearB Cp (5 * R) (coarseTurn m (φ b).1 (φ b).2.2) := by
        change NearB Cp (5 * R) b.1
        refine NearB.mono (by linarith : (0 : ℝ) ≤ 5 * R)
          (nearC_of_mem hb (z := blockCorner m L b.1) ?_ le_rfl).nearB'
        simp only [seedSites, Finset.mem_union]
        exact Or.inl (corner_mem_blockSites b.1)
      rw [ite_eq_left hb, ite_eq_left hn]
      refine (C.rowC_ge hd0 hd0c (φ b)).2 ?_ ?_
      · change ((dirIdx b.2 : Fin 4) : ℕ) < 2
        cases b.2 <;> decide
      · change τ < 𝒮.rowChord (𝒮.coarseStack m V (0, dirIdx b.2, b.1))
        rw [C.rowChord_coarse 0 b.2 b.1, cBond_zero]
        exact C.tests.2.2.1 b hb
    · rw [ite_eq_right hb]
      split_ifs
      exacts [(C.rowC_ge hd0 hd0c _).1, le_rfl]
  · split_ifs
    exacts [(C.rowC_ge hd0 hd0c _).1, le_rfl]

end ReserveCtx

end PCMMassGap
