-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeReserveFine30B
import PCMMassGap.Proofs.SectionThreeStepTests30B
import Mathlib

/-!
# Section 3, the core reserve: the projection error

`v1.tex` lines 941-956 and 966-972, `[SharpO4, (5.16), Appendix C.3]`.

* `meanErr`: the distance between a block mean and the center of its observation.
* `meanErr_le`: at most `C T²` if all chords of the block are at most `T`, and at most `C / (δ L)` times the
  long chords of the block otherwise.
* `sum_meanErr_le`: the sum over the blocks near a component.
* `coarse_U_ge`: the assigned rows `U`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

set_option linter.unusedSectionVars false

lemma blockPt_stepX {m L : ℕ} (Y : TorusSite m) (k : Fin (L - 1)) (j : Fin L) :
    blockPt m L Y (⟨k.1 + 1, by omega⟩, j) = blockPt m L Y (⟨k.1, by omega⟩, j) + bondStep (m * L) false := by
  unfold blockPt bondStep stepX
  refine Prod.ext ?_ ?_
  · simp only [Bool.false_eq_true, ite_false, Prod.fst_add]
    push_cast; ring
  · simp

lemma blockPt_stepY {m L : ℕ} (Y : TorusSite m) (i : Fin L) (k : Fin (L - 1)) :
    blockPt m L Y (i, ⟨k.1 + 1, by omega⟩) = blockPt m L Y (i, ⟨k.1, by omega⟩) + bondStep (m * L) true := by
  unfold blockPt bondStep stepY
  refine Prod.ext ?_ ?_
  · simp
  · simp only [ite_true, Prod.snd_add]
    push_cast; ring

lemma readTorusBlock_apply {M : PCMGroupRep} (m L : ℕ) [NeZero m] [NeZero L] (Y : TorusSite m)
    (q : TorusConfig M (m * L)) (p : Fin L × Fin L) : readTorusBlock m L Y q p = q (blockPt m L Y p) := rfl

/-- Chord above `t`, zero otherwise. -/
noncomputable def longPart (t ρ : ℝ) : ℝ := if t < ρ then ρ else 0

lemma longPart_nonneg {t ρ : ℝ} (ht : 0 ≤ t) : 0 ≤ longPart t ρ := by
  unfold longPart; split_ifs with h; exacts [ht.trans h.le, le_rfl]

lemma le_longPart_add {t ρ : ℝ} (ht : 0 ≤ t) : ρ ≤ longPart t ρ + t := by
  unfold longPart; split_ifs with h; exacts [by linarith, by linarith [not_lt.mp h]]

/-- Sum of the long chords inside a block. -/
noncomputable def blockLong {M : PCMGroupRep} (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ)
    (q : TorusConfig M (m * L)) (Y : TorusSite m) : ℝ :=
  (∑ k : Fin (L - 1), ∑ j : Fin L,
      longPart t (torusBondChord M (m * L) q (blockPt m L Y (⟨k.1, by omega⟩, j), false))) +
    ∑ i : Fin L, ∑ k : Fin (L - 1),
      longPart t (torusBondChord M (m * L) q (blockPt m L Y (i, ⟨k.1, by omega⟩), true))

lemma blockLong_nonneg {M : PCMGroupRep} (m L : ℕ) [NeZero m] [NeZero L] {t : ℝ} (ht : 0 ≤ t)
    (q : TorusConfig M (m * L)) (Y : TorusSite m) : 0 ≤ blockLong m L t q Y :=
  add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => longPart_nonneg ht)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => longPart_nonneg ht)

/-- The chords inside a block, with the short ones counted by `t`. -/
lemma blockEdgeChordSum_le {M : PCMGroupRep} (m L : ℕ) [NeZero m] [NeZero L] {t : ℝ} (ht : 0 ≤ t)
    (q : TorusConfig M (m * L)) (Y : TorusSite m) :
    blockEdgeChordSum M (readTorusBlock m L Y q) ≤ blockLong m L t q Y + 2 * L ^ 2 * t := by
  have hh : ∀ (k : Fin (L - 1)) (j : Fin L),
      M.chordDist (readTorusBlock m L Y q (⟨k.1, by omega⟩, j)) (readTorusBlock m L Y q (⟨k.1 + 1, by omega⟩, j)) =
        torusBondChord M (m * L) q (blockPt m L Y (⟨k.1, by omega⟩, j), false) := by
    intro k j
    rw [readTorusBlock_apply, readTorusBlock_apply, blockPt_stepX, torusBondChord_eq]
  have hv : ∀ (i : Fin L) (k : Fin (L - 1)),
      M.chordDist (readTorusBlock m L Y q (i, ⟨k.1, by omega⟩)) (readTorusBlock m L Y q (i, ⟨k.1 + 1, by omega⟩)) =
        torusBondChord M (m * L) q (blockPt m L Y (i, ⟨k.1, by omega⟩), true) := by
    intro i k
    rw [readTorusBlock_apply, readTorusBlock_apply, blockPt_stepY, torusBondChord_eq]
  have hL : ((L - 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  unfold blockEdgeChordSum blockLong
  simp_rw [hh, hv]
  have h1 : ∑ k : Fin (L - 1), ∑ j : Fin L,
      torusBondChord M (m * L) q (blockPt m L Y (⟨k.1, by omega⟩, j), false) ≤
      (∑ k : Fin (L - 1), ∑ j : Fin L,
        longPart t (torusBondChord M (m * L) q (blockPt m L Y (⟨k.1, by omega⟩, j), false))) + L ^ 2 * t := by
    calc _ ≤ ∑ k : Fin (L - 1), ∑ j : Fin L,
          (longPart t (torusBondChord M (m * L) q (blockPt m L Y (⟨k.1, by omega⟩, j), false)) + t) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => le_longPart_add ht
      _ = (∑ k : Fin (L - 1), ∑ j : Fin L,
          longPart t (torusBondChord M (m * L) q (blockPt m L Y (⟨k.1, by omega⟩, j), false))) +
            ((L - 1 : ℕ) : ℝ) * (L * t) := by
          simp_rw [Finset.sum_add_distrib]; simp
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          rw [sq, mul_assoc]
          exact mul_le_mul_of_nonneg_right hL (by positivity)
  have h2 : ∑ i : Fin L, ∑ k : Fin (L - 1),
      torusBondChord M (m * L) q (blockPt m L Y (i, ⟨k.1, by omega⟩), true) ≤
      (∑ i : Fin L, ∑ k : Fin (L - 1),
        longPart t (torusBondChord M (m * L) q (blockPt m L Y (i, ⟨k.1, by omega⟩), true))) + L ^ 2 * t := by
    calc _ ≤ ∑ i : Fin L, ∑ k : Fin (L - 1),
          (longPart t (torusBondChord M (m * L) q (blockPt m L Y (i, ⟨k.1, by omega⟩), true)) + t) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => le_longPart_add ht
      _ = (∑ i : Fin L, ∑ k : Fin (L - 1),
          longPart t (torusBondChord M (m * L) q (blockPt m L Y (i, ⟨k.1, by omega⟩), true))) +
            L * (((L - 1 : ℕ) : ℝ) * t) := by
          simp_rw [Finset.sum_add_distrib]; simp
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          rw [sq, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL ht) hL0
  linarith

namespace StepModel

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- Distance between the mean of a block and the center of its observation. -/
noncomputable def meanErr (q : TorusConfig M (m * L)) (tag : TorusSite m → Fin L × Fin L)
    (Y : TorusSite m) : ℝ := fnorm (𝒮.blockMean m q Y - M.ρ (𝒮.obsCenter m q tag Y))

/-- Constant of the linear bound of the projection error. -/
noncomputable def meanC : ℝ := max 1 (2 * Real.sqrt (M.repDim : ℝ) / 𝒮.spec.δ) * 𝒮.spec.C_wt ^ 2

/-- The quadratic bound of the projection error with the constant `CQ`. -/
def QuadMean (CQ : ℝ) : Prop := ∀ (cfg : (Fin L × Fin L) → M.G) (T : ℝ), 0 ≤ T →
  (∀ (k : Fin (L - 1)) (j : Fin L),
    M.chordDist (cfg (⟨k.1, by omega⟩, j)) (cfg (⟨k.1 + 1, by omega⟩, j)) ≤ T) →
  (∀ (i : Fin L) (k : Fin (L - 1)),
    M.chordDist (cfg (i, ⟨k.1, by omega⟩)) (cfg (i, ⟨k.1 + 1, by omega⟩)) ≤ T) →
  (inObsTube M 𝒮.spec cfg →
    Real.sqrt (frobNormSq (blockMatrixMean M 𝒮.spec cfg -
      M.ρ (𝒮.spec.proj (blockMatrixMean M 𝒮.spec cfg)))) ≤ CQ * T ^ 2) ∧
  (¬inObsTube M 𝒮.spec cfg → ∀ u : M.G,
    Real.sqrt (frobNormSq (blockMatrixMean M 𝒮.spec cfg - M.ρ u)) ≤ CQ * T ^ 2)

/-- The projection error of one block, `v1.tex` (eq:block-mean-cost). -/
lemma meanErr_le {CQ : ℝ} (hCQ : 0 ≤ CQ) (hQ : 𝒮.QuadMean CQ) {t T : ℝ} (ht : 0 < t) (htT : t ≤ T)
    (q : TorusConfig M (m * L)) (tag : TorusSite m → Fin L × Fin L) (Y : TorusSite m) :
    𝒮.meanErr m q tag Y ≤ CQ * T ^ 2 + 𝒮.meanC / L * (1 + 2 * L ^ 2 * (t / T)) * blockLong m L t q Y := by
  have hT : 0 < T := ht.trans_le htT
  have hL1 : 1 ≤ L := NeZero.one_le
  have hL0 : (0 : ℝ) < L := L_pos
  have hC0 : 0 ≤ 𝒮.meanC := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (sq_nonneg _)
  have hB := blockLong_nonneg m L ht.le q Y
  set cfg := readTorusBlock m L Y q with hcfg
  have hh : ∀ (k : Fin (L - 1)) (j : Fin L),
      M.chordDist (cfg (⟨k.1, by omega⟩, j)) (cfg (⟨k.1 + 1, by omega⟩, j)) =
        torusBondChord M (m * L) q (blockPt m L Y (⟨k.1, by omega⟩, j), false) := by
    intro k j
    rw [hcfg, readTorusBlock_apply, readTorusBlock_apply, blockPt_stepX, torusBondChord_eq]
  have hv : ∀ (i : Fin L) (k : Fin (L - 1)),
      M.chordDist (cfg (i, ⟨k.1, by omega⟩)) (cfg (i, ⟨k.1 + 1, by omega⟩)) =
        torusBondChord M (m * L) q (blockPt m L Y (i, ⟨k.1, by omega⟩), true) := by
    intro i k
    rw [hcfg, readTorusBlock_apply, readTorusBlock_apply, blockPt_stepY, torusBondChord_eq]
  by_cases hall : (∀ (k : Fin (L - 1)) (j : Fin L),
      torusBondChord M (m * L) q (blockPt m L Y (⟨k.1, by omega⟩, j), false) ≤ T) ∧
      ∀ (i : Fin L) (k : Fin (L - 1)),
        torusBondChord M (m * L) q (blockPt m L Y (i, ⟨k.1, by omega⟩), true) ≤ T
  · have h1 := hQ cfg T hT.le (fun k j => (hh k j).trans_le (hall.1 k j))
      (fun i k => (hv i k).trans_le (hall.2 i k))
    have h2 : 𝒮.meanErr m q tag Y ≤ CQ * T ^ 2 := by
      unfold meanErr obsCenter
      split_ifs with htube
      · exact h1.1 htube
      · exact h1.2 htube _
    refine h2.trans (le_add_of_nonneg_right ?_)
    positivity
  · -- some chord exceeds `T`
    have hbig : T ≤ blockLong m L t q Y := by
      have hbound : ∀ ρ : ℝ, T < ρ → T ≤ longPart t ρ := by
        intro ρ hρ
        unfold longPart; rw [ite_eq_left (htT.trans_lt hρ)]; exact hρ.le
      rw [not_and_or] at hall
      push Not at hall
      unfold blockLong
      rcases hall with ⟨k, j, hkj⟩ | ⟨i, k, hik⟩
      · refine (hbound _ hkj).trans (le_trans ?_ (le_add_of_nonneg_right
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => longPart_nonneg ht.le)))
        exact (Finset.single_le_sum (f := fun j : Fin L => longPart t (torusBondChord M (m * L) q
            (blockPt m L Y (⟨k.1, by omega⟩, j), false))) (fun _ _ => longPart_nonneg ht.le)
            (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun k : Fin (L - 1) => ∑ j : Fin L, longPart t (torusBondChord M (m * L) q
            (blockPt m L Y (⟨k.1, by omega⟩, j), false)))
            (fun _ _ => Finset.sum_nonneg fun _ _ => longPart_nonneg ht.le) (Finset.mem_univ k))
      · refine (hbound _ hik).trans (le_trans ?_ (le_add_of_nonneg_left
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => longPart_nonneg ht.le)))
        exact (Finset.single_le_sum (f := fun k : Fin (L - 1) => longPart t (torusBondChord M (m * L) q
            (blockPt m L Y (i, ⟨k.1, by omega⟩), true))) (fun _ _ => longPart_nonneg ht.le)
            (Finset.mem_univ k)).trans
          (Finset.single_le_sum (f := fun i : Fin L => ∑ k : Fin (L - 1), longPart t (torusBondChord M (m * L) q
            (blockPt m L Y (i, ⟨k.1, by omega⟩), true)))
            (fun _ _ => Finset.sum_nonneg fun _ _ => longPart_nonneg ht.le) (Finset.mem_univ i))
    have h1 := block_mean_linear_chord_bound M hL1 𝒮.spec cfg
    have h2 : 𝒮.meanErr m q tag Y ≤ 𝒮.meanC / L * blockEdgeChordSum M cfg := by
      unfold meanErr obsCenter
      split_ifs with htube
      · exact h1.2.2.1 htube
      · exact h1.2.2.2 htube _
    have h3 := blockEdgeChordSum_le m L ht.le q Y
    have h4 : t ≤ t / T * blockLong m L t q Y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hT]
      exact mul_le_mul_of_nonneg_left hbig ht.le
    have h5 : blockEdgeChordSum M cfg ≤ (1 + 2 * L ^ 2 * (t / T)) * blockLong m L t q Y := by
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * L ^ 2)
      calc _ ≤ _ := h3
        _ ≤ _ := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (div_nonneg hC0 hL0.le)
    have h7 : 0 ≤ CQ * T ^ 2 := by positivity
    rw [mul_assoc]
    linarith

end StepModel

namespace ReserveCtx

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} {𝒮 : StepModel M L σ} {m : ℕ} [NeZero m]
  {W t τ R r : ℝ} {V : TorusConfig M m} {q : TorusConfig M (m * L)} {tag : TorusSite m → Fin L × Fin L}
  {Cp : Finset (Seed m L)} (C : ReserveCtx 𝒮 m W t τ R r V q tag Cp)

include C

/-- The long chords inside blocks near the component are seeds of the component. -/
lemma sum_blockLong_le :
    ∑ Y : TorusSite m, (if NearB Cp (6 * R) Y then blockLong m L t q Y else 0) ≤ longSum t q Cp := by
  have ht := C.t_pos
  have hR := C.R_ge
  have hLR := C.L_le
  set F : TorusBond (m * L) → ℝ := fun b => if (.inl b : Seed m L) ∈ Cp ∧
    t < torusBondChord M (m * L) q b then torusBondChord M (m * L) q b else 0 with hF
  have hF0 : ∀ b, 0 ≤ F b := fun b => by
    simp only [hF]; split_ifs; exacts [torusBondChord_nonneg _ _ _ _, le_rfl]
  have hone : ∀ (Y : TorusSite m) (p : Fin L × Fin L) (b : Bool), NearB Cp (6 * R) Y →
      longPart t (torusBondChord M (m * L) q (blockPt m L Y p, b)) = F (blockPt m L Y p, b) := by
    intro Y p b hY
    simp only [longPart, hF]
    by_cases h : t < torusBondChord M (m * L) q (blockPt m L Y p, b)
    · have hn : NearC Cp (14 * R) (blockPt m L Y p) := hY.nearC (by linarith) (blockPt_mem_blockSites Y p)
      have hmem := C.long_mem (b := (blockPt m L Y p, b)) hn (by linarith)
      rw [ite_eq_left h, ite_eq_left ⟨hmem, h⟩]
    · rw [ite_eq_right h, ite_eq_right fun hc => h hc.2]
  have hinj : Function.Injective fun p : TorusSite m × (Fin L × Fin L) => blockPt m L p.1 p.2 := by
    rintro ⟨Y, p⟩ ⟨Y', p'⟩ h
    have h1 := congrArg (blockOfFine m L) h
    simp only [blockOf_blockPt] at h1
    subst h1
    exact Prod.ext rfl (blockPt_injective Y h)
  have hdir : ∀ b : Bool, ∑ Y : TorusSite m, ∑ p : Fin L × Fin L, F (blockPt m L Y p, b) ≤ ∑ x, F (x, b) := by
    intro b
    rw [← Fintype.sum_prod_type (f := fun p : TorusSite m × (Fin L × Fin L) => F (blockPt m L p.1 p.2, b))]
    exact sum_comp_injective_le (φ := fun p : TorusSite m × (Fin L × Fin L) => blockPt m L p.1 p.2)
      hinj (F := fun x => F (x, b)) fun x => hF0 _
  have hterm : ∀ Y : TorusSite m, (if NearB Cp (6 * R) Y then blockLong m L t q Y else 0) ≤
      (∑ p : Fin L × Fin L, F (blockPt m L Y p, false)) + ∑ p : Fin L × Fin L, F (blockPt m L Y p, true) := by
    intro Y
    split_ifs with hY
    · unfold blockLong
      refine add_le_add ?_ ?_
      · simp_rw [hone Y _ _ hY]
        rw [← Fintype.sum_prod_type (f := fun p : Fin (L - 1) × Fin L =>
          F (blockPt m L Y (⟨p.1.1, by omega⟩, p.2), false))]
        refine sum_comp_injective_le (φ := fun p : Fin (L - 1) × Fin L =>
          ((⟨p.1.1, by omega⟩, p.2) : Fin L × Fin L)) ?_ (F := fun p => F (blockPt m L Y p, false))
          fun _ => hF0 _
        rintro ⟨a, b⟩ ⟨c, d⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        exact Prod.ext (Fin.ext h.1) h.2
      · simp_rw [hone Y _ _ hY]
        rw [← Fintype.sum_prod_type (f := fun p : Fin L × Fin (L - 1) =>
          F (blockPt m L Y (p.1, ⟨p.2.1, by omega⟩), true))]
        refine sum_comp_injective_le (φ := fun p : Fin L × Fin (L - 1) =>
          ((p.1, ⟨p.2.1, by omega⟩) : Fin L × Fin L)) ?_ (F := fun p => F (blockPt m L Y p, true))
          fun _ => hF0 _
        rintro ⟨a, b⟩ ⟨c, d⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        exact Prod.ext h.1 (Fin.ext h.2)
    · exact add_nonneg (Finset.sum_nonneg fun _ _ => hF0 _) (Finset.sum_nonneg fun _ _ => hF0 _)
  refine (Finset.sum_le_sum fun Y _ => hterm Y).trans ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add (hdir false) (hdir true)).trans (le_of_eq ?_)
  rw [← sum_bond]
  rfl

/-- The projection errors of the blocks near the component. -/
lemma sum_meanErr_le {CQ T : ℝ} (hCQ : 0 ≤ CQ) (hQ : 𝒮.QuadMean CQ) (htT : t ≤ T) :
    ∑ Y : TorusSite m, (if NearB Cp (6 * R) Y then 𝒮.meanErr m q tag Y else 0) ≤
      Cp.card * (2 * (6 * R) + 6 * L + 1) ^ 2 * (CQ * T ^ 2) +
        𝒮.meanC / L * (1 + 2 * L ^ 2 * (t / T)) * longSum t q Cp := by
  have ht := C.t_pos
  have hT := ht.trans_le htT
  have hR := C.R_ge
  have hL0 : (0 : ℝ) < L := StepModel.L_pos
  have hC0 : 0 ≤ 𝒮.meanC := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (sq_nonneg _)
  calc _ ≤ ∑ Y : TorusSite m, ((if NearB Cp (6 * R) Y then CQ * T ^ 2 else 0) +
        𝒮.meanC / L * (1 + 2 * L ^ 2 * (t / T)) *
          (if NearB Cp (6 * R) Y then blockLong m L t q Y else 0)) := by
        refine Finset.sum_le_sum fun Y _ => ?_
        split_ifs with hY
        · exact 𝒮.meanErr_le m hCQ hQ ht htT q tag Y
        · simp
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left C.sum_blockLong_le (by positivity))
        refine (sum_ite_const_any (fun Y : TorusSite m => NearB Cp (6 * R) Y)
          (i₁ := fun _ => Classical.propDecidable _) _).trans_le ?_
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        convert card_nearB_le (Cp := Cp) (by linarith : (0 : ℝ) ≤ 6 * R)

lemma fnorm_blockMean_le (Y : TorusSite m) : fnorm (𝒮.blockMean m q Y) ≤ Real.sqrt M.repDim := by
  unfold StepModel.blockMean blockMatrixMean
  refine (fnorm_sum_smul_le _ _ _).trans ?_
  simp_rw [fnorm_rho]
  rw [← Finset.sum_mul]
  have h1 : ∑ p, |𝒮.spec.b_wt p| = 1 := by
    rw [← 𝒮.spec.hb_sum]; exact Finset.sum_congr rfl fun p _ => abs_of_nonneg (𝒮.spec.hb_nonneg p)
  rw [h1, one_mul]

/-- The defect of the adjoint identity: numerical truncation and projection errors, `[SharpO4, (5.16)]`. -/
lemma adjoint_defect_le (E : CoarseRow m) :
    fnorm (𝒮.adjOf m (𝒮.fineStack m q) (𝒮.obsStack m V q tag) E - 𝒮.coarseStack m V E) ≤
      5 * opC 𝒮.fam ^ 2 * L * 𝒮.tailB r +
        ∑ Y, |𝒮.kerX' m E.2 Y| * 𝒮.meanErr m q tag (coarseTurn m E.1 Y) := by
  obtain ⟨g, e⟩ := E
  have hCpos := opC_pos 𝒮.fam
  have hC1 := one_le_opC 𝒮.fam
  have hL1 := C.one_le_L
  have hT0 := 𝒮.tailB_nonneg r
  set sN := Real.sqrt (M.repDim : ℝ) with hsN
  have hsN0 : 0 ≤ sN := Real.sqrt_nonneg _
  have hfull := 𝒮.full_adjoint m C.hL C.weights V q g e
  set A : TorusSite m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun w =>
    ((StepModel.rowWeight : ℝ) : ℂ) • (M.ρ (V (coarseTurn m g w)) - 𝒮.blockMean m q (coarseTurn m g w)) with hA
  set P : TorusSite m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun w =>
    ((StepModel.rowWeight : ℝ) : ℂ) • (𝒮.blockMean m q (coarseTurn m g w) -
      M.ρ (𝒮.obsCenter m q tag (coarseTurn m g w))) with hP
  have hobs : ∀ w, 𝒮.obsStack m V q tag (g, w) = A w + P w := by
    intro w
    simp only [hA, hP, ← smul_add]
    unfold StepModel.obsStack
    congr 1; abel
  have hsplit : 𝒮.adjOf m (𝒮.fineStack m q) (𝒮.obsStack m V q tag) (g, e) - 𝒮.coarseStack m V (g, e) =
      (∑ f, ((𝒮.kerMf m f e - 𝒮.full.kerMf m f e : ℝ) : ℂ) • 𝒮.fineStack m q (g, f)) +
      (∑ f, (𝒮.full.kerMf m f e : ℂ) • (𝒮.fineStack m q (g, f) - 𝒮.full.fineStack m q (g, f))) +
      (∑ w, ((𝒮.kerX' m e w - 𝒮.full.kerX' m e w : ℝ) : ℂ) • A w) +
      (∑ w, (𝒮.kerX' m e w : ℂ) • P w) -
      (𝒮.coarseStack m V (g, e) - 𝒮.full.coarseStack m V (g, e)) := by
    unfold StepModel.adjOf
    simp only [StepModel.kerMc_eq, hobs, smul_add, Finset.sum_add_distrib, Complex.ofReal_sub, sub_smul,
      smul_sub, Finset.sum_sub_distrib]
    rw [← hfull]
    abel
  rw [hsplit]
  have b1 : fnorm (∑ f, ((𝒮.kerMf m f e - 𝒮.full.kerMf m f e : ℝ) : ℂ) • 𝒮.fineStack m q (g, f)) ≤
      opC 𝒮.fam ^ 2 * L * 𝒮.tailB r := by
    refine (fnorm_sum_smul_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (𝒮.fnorm_fineStack_le m q (g, f))
      (abs_nonneg _)).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (𝒮.kerMf_col_tail m C.cut e) (by positivity)).trans (le_of_eq ?_)
    unfold StepModel.tailB; ring
  have b2 : fnorm (∑ f, (𝒮.full.kerMf m f e : ℂ) •
      (𝒮.fineStack m q (g, f) - 𝒮.full.fineStack m q (g, f))) ≤ opC 𝒮.fam ^ 2 * L * 𝒮.tailB r := by
    refine (fnorm_sum_smul_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
      (𝒮.fineStack_tail m C.cut C.r_nonneg q (g, f)) (abs_nonneg _)).trans ?_
    rw [← Finset.sum_mul]
    have h1 : ∑ f, |𝒮.full.kerMf m f e| ≤ opC 𝒮.fam * L := 𝒮.full.kerMf_col m e
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq (by ring))
  have b3 : fnorm (∑ w, ((𝒮.kerX' m e w - 𝒮.full.kerX' m e w : ℝ) : ℂ) • A w) ≤
      2 * opC 𝒮.fam * 𝒮.tailB r := by
    have hAw : ∀ w, fnorm (A w) ≤ 2 * sN := by
      intro w
      refine (StepModel.fnorm_rowWeight_smul_le _).trans ((fnorm_sub_le _ _).trans ?_)
      rw [fnorm_rho]
      have := C.fnorm_blockMean_le (coarseTurn m g w)
      linarith
    refine (fnorm_sum_smul_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hAw w) (abs_nonneg _)).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (𝒮.kerX'_tail m C.cut e) (by positivity)).trans (le_of_eq ?_)
    unfold StepModel.tailB; ring
  have b4 : fnorm (∑ w, (𝒮.kerX' m e w : ℂ) • P w) ≤
      ∑ Y, |𝒮.kerX' m e Y| * 𝒮.meanErr m q tag (coarseTurn m g Y) := by
    refine (fnorm_sum_smul_le _ _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    exact mul_le_mul_of_nonneg_left (StepModel.fnorm_rowWeight_smul_le _) (abs_nonneg _)
  have b5 := 𝒮.coarseStack_tail m C.cut V (g, e)
  have t1 := fnorm_sub_le ((∑ f, ((𝒮.kerMf m f e - 𝒮.full.kerMf m f e : ℝ) : ℂ) • 𝒮.fineStack m q (g, f)) +
      (∑ f, (𝒮.full.kerMf m f e : ℂ) • (𝒮.fineStack m q (g, f) - 𝒮.full.fineStack m q (g, f))) +
      (∑ w, ((𝒮.kerX' m e w - 𝒮.full.kerX' m e w : ℝ) : ℂ) • A w) +
      (∑ w, (𝒮.kerX' m e w : ℂ) • P w)) (𝒮.coarseStack m V (g, e) - 𝒮.full.coarseStack m V (g, e))
  have t2 := fnorm_add_le ((∑ f, ((𝒮.kerMf m f e - 𝒮.full.kerMf m f e : ℝ) : ℂ) • 𝒮.fineStack m q (g, f)) +
      (∑ f, (𝒮.full.kerMf m f e : ℂ) • (𝒮.fineStack m q (g, f) - 𝒮.full.fineStack m q (g, f))) +
      (∑ w, ((𝒮.kerX' m e w - 𝒮.full.kerX' m e w : ℝ) : ℂ) • A w)) (∑ w, (𝒮.kerX' m e w : ℂ) • P w)
  have t3 := fnorm_add_le ((∑ f, ((𝒮.kerMf m f e - 𝒮.full.kerMf m f e : ℝ) : ℂ) • 𝒮.fineStack m q (g, f)) +
      (∑ f, (𝒮.full.kerMf m f e : ℂ) • (𝒮.fineStack m q (g, f) - 𝒮.full.fineStack m q (g, f))))
      (∑ w, ((𝒮.kerX' m e w - 𝒮.full.kerX' m e w : ℝ) : ℂ) • A w)
  have t4 := fnorm_add_le (∑ f, ((𝒮.kerMf m f e - 𝒮.full.kerMf m f e : ℝ) : ℂ) • 𝒮.fineStack m q (g, f))
      (∑ f, (𝒮.full.kerMf m f e : ℂ) • (𝒮.fineStack m q (g, f) - 𝒮.full.fineStack m q (g, f)))
  have h3 : 3 * opC 𝒮.fam * 𝒮.tailB r ≤ 3 * opC 𝒮.fam ^ 2 * L * 𝒮.tailB r := by
    refine mul_le_mul_of_nonneg_right ?_ hT0
    have : opC 𝒮.fam ≤ opC 𝒮.fam ^ 2 * L := by
      calc opC 𝒮.fam = opC 𝒮.fam * 1 * 1 := by ring
        _ ≤ opC 𝒮.fam * opC 𝒮.fam * L := by gcongr
        _ = _ := by ring
    linarith
  linarith

/-- The assigned rows `U`. -/
theorem coarse_U_ge {CQ T : ℝ} (hCQ : 0 ≤ CQ) (hQ : 𝒮.QuadMean CQ) (htT : t ≤ T) :
    -(9 * opC 𝒮.fam * t * (32 * (Cp.card * (2 * (5 * R) + 6 * L + 1) ^ 2) *
        (5 * opC 𝒮.fam ^ 2 * L * 𝒮.tailB r) +
      8 * opC 𝒮.fam * (Cp.card * (2 * (6 * R) + 6 * L + 1) ^ 2 * (CQ * T ^ 2) +
        𝒮.meanC / L * (1 + 2 * L ^ 2 * (t / T)) * longSum t q Cp))) ≤
      ∑ E : CoarseRow m, if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then 𝒮.rowU m τ V q tag E else 0 := by
  have ht := C.t_pos
  have hR := C.R_ge
  have hLR := C.L_le
  have hrR := C.r_le
  have hCpos := opC_pos 𝒮.fam
  have hT0 := 𝒮.tailB_nonneg r
  have hpe0 : ∀ Y, 0 ≤ 𝒮.meanErr m q tag Y := fun Y => fnorm_nonneg _
  have hrow : ∀ E : CoarseRow m, NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) →
      -(9 * opC 𝒮.fam * t * (5 * opC 𝒮.fam ^ 2 * L * 𝒮.tailB r + ∑ Y, |𝒮.kerX' m E.2 Y| *
        (if NearB Cp (6 * R) (coarseTurn m E.1 Y) then 𝒮.meanErr m q tag (coarseTurn m E.1 Y) else 0))) ≤
      𝒮.rowU m τ V q tag E := by
    intro E hE
    have h1 := C.adjoint_defect_le E
    have h2 := C.zeta_le E
    have h3 := (abs_le.mp (abs_frobInner_le (𝒮.zeta m τ V E)
      (𝒮.adjOf m (𝒮.fineStack m q) (𝒮.obsStack m V q tag) E - 𝒮.coarseStack m V E))).1
    have h4 := mul_le_mul h2 h1 (fnorm_nonneg _) (by positivity)
    have h5 : ∑ Y, |𝒮.kerX' m E.2 Y| * 𝒮.meanErr m q tag (coarseTurn m E.1 Y) =
        ∑ Y, |𝒮.kerX' m E.2 Y| *
        (if NearB Cp (6 * R) (coarseTurn m E.1 Y) then 𝒮.meanErr m q tag (coarseTurn m E.1 Y) else 0) := by
      refine Finset.sum_congr rfl fun Y _ => ?_
      by_cases hk : 𝒮.kerX' m E.2 Y = 0
      · rw [hk, abs_zero, zero_mul, zero_mul]
      · have hs := 𝒮.kerX'_supp m C.cut hk
        have hn : NearB Cp (6 * R) (coarseTurn m E.1 Y) := by
          refine (NearC.step (hE.corner (ρ' := 5 * R + 2 * L) le_rfl) (a := r) ?_ (by linarith)).nearB'
          refine (torusL1Dist_corner_corner _ _).trans ?_
          rw [torusL1Dist_coarseTurn]; exact hs
        rw [ite_eq_left hn]
    rw [h5] at h4
    unfold StepModel.rowU
    linarith
  have hsum : -(∑ E : CoarseRow m, ((if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then
        9 * opC 𝒮.fam * t * (5 * opC 𝒮.fam ^ 2 * L * 𝒮.tailB r) else 0) +
      9 * opC 𝒮.fam * t * ∑ Y, |𝒮.kerX' m E.2 Y| *
        (if NearB Cp (6 * R) (coarseTurn m E.1 Y) then 𝒮.meanErr m q tag (coarseTurn m E.1 Y) else 0))) ≤
      ∑ E : CoarseRow m, if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then 𝒮.rowU m τ V q tag E else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun E _ => ?_
    have hnn : 0 ≤ 9 * opC 𝒮.fam * t * ∑ Y, |𝒮.kerX' m E.2 Y| *
        (if NearB Cp (6 * R) (coarseTurn m E.1 Y) then 𝒮.meanErr m q tag (coarseTurn m E.1 Y) else 0) := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun Y _ => mul_nonneg (abs_nonneg _) ?_)
      split_ifs; exacts [hpe0 _, le_rfl]
    by_cases hE : NearB Cp (5 * R) (coarseTurn m E.1 E.2.2)
    · rw [ite_eq_left hE, ite_eq_left hE, ← mul_add]
      exact hrow E hE
    · rw [ite_eq_right hE, ite_eq_right hE, zero_add]
      linarith
  refine le_trans (neg_le_neg ?_) hsum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add (9 * opC 𝒮.fam * t)]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · refine (sum_ite_const_any (fun E : CoarseRow m => NearB Cp (5 * R) (coarseTurn m E.1 E.2.2))
      (i₁ := fun _ => Classical.propDecidable _) _).trans_le ?_
    have h1 := card_coarseRow_near_le (Cp := Cp) (by linarith : (0 : ℝ) ≤ 5 * R)
    calc _ ≤ 9 * opC 𝒮.fam * t * (5 * opC 𝒮.fam ^ 2 * L * 𝒮.tailB r) *
          (32 * (Cp.card * (2 * (5 * R) + 6 * L + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left (by convert h1) (by positivity)
      _ = _ := by ring
  · rw [Fintype.sum_prod_type]
    calc _ ≤ ∑ g : Fin 8, opC 𝒮.fam * ∑ Y : TorusSite m,
          (if NearB Cp (6 * R) Y then 𝒮.meanErr m q tag Y else 0) := by
          refine Finset.sum_le_sum fun g _ => ?_
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_mul]
          rw [← Equiv.sum_comp (Equiv.ofBijective _ (coarseTurn_bijective m g)) fun Y =>
            if NearB Cp (6 * R) Y then 𝒮.meanErr m q tag Y else 0, Finset.mul_sum]
          refine Finset.sum_le_sum fun Y _ => ?_
          refine mul_le_mul_of_nonneg_right (𝒮.kerX'_col m Y) ?_
          split_ifs; exacts [hpe0 _, le_rfl]
      _ = 8 * opC 𝒮.fam * ∑ Y : TorusSite m, (if NearB Cp (6 * R) Y then 𝒮.meanErr m q tag Y else 0) := by
          simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (C.sum_meanErr_le hCQ hQ htT) (by positivity)

end ReserveCtx

end PCMMassGap
