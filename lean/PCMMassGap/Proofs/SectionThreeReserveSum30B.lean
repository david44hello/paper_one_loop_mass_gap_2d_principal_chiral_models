-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeReserveCoarse30B
public import PCMMassGap.Proofs.SectionThreeReserveSel30B
import Mathlib

/-!
# Section 3, the core reserve: the sum over a component

`v1.tex` lines 991-1008, `[SharpO4, Appendix C.3]`. The payments of the seeds, the two losses of relative size
`1 / L`, and the errors that vanish for large `H` are added up.

* `reserveErr`: all errors per seed that are small for large `H`.
* `reserve_ge`: the reserve of a component.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

set_option linter.unusedSectionVars false

open StepModel

lemma card_seed {m L : ℕ} [NeZero m] [NeZero L] (Cp : Finset (Seed m L)) :
    (Cp.card : ℝ) = ((Finset.univ.filter fun b : TorusBond (m * L) => (.inl b : Seed m L) ∈ Cp).card : ℝ) +
      ((Finset.univ.filter fun Y : TorusSite m => (.inr (.inl Y) : Seed m L) ∈ Cp).card : ℝ) +
      ((Finset.univ.filter fun b : TorusBond m => (.inr (.inr b) : Seed m L) ∈ Cp).card : ℝ) := by
  have h1 : (Cp.card : ℝ) = ∑ s : Seed m L, if s ∈ Cp then (1 : ℝ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]; simp
  have a1 : (∑ b : TorusBond (m * L), if (.inl b : Seed m L) ∈ Cp then (1 : ℝ) else 0) =
      1 * ((Finset.univ.filter fun b : TorusBond (m * L) => (.inl b : Seed m L) ∈ Cp).card : ℝ) :=
    sum_ite_const_any _ _
  have a2 : (∑ Y : TorusSite m, if (.inr (.inl Y) : Seed m L) ∈ Cp then (1 : ℝ) else 0) =
      1 * ((Finset.univ.filter fun Y : TorusSite m => (.inr (.inl Y) : Seed m L) ∈ Cp).card : ℝ) :=
    sum_ite_const_any _ _
  have a3 : (∑ b : TorusBond m, if (.inr (.inr b) : Seed m L) ∈ Cp then (1 : ℝ) else 0) =
      1 * ((Finset.univ.filter fun b : TorusBond m => (.inr (.inr b) : Seed m L) ∈ Cp).card : ℝ) :=
    sum_ite_const_any _ _
  rw [h1, Fintype.sum_sum_type, Fintype.sum_sum_type, a1, a2, a3]
  ring

lemma reserve_arith {xI xO xO' xE lo ll e₁ e₂ e₃ e₄ E sF sB sC sU sN : ℝ} (gF : xI + lo - e₁ ≤ sF)
    (gB : xO' - e₂ ≤ sB) (gC : xE ≤ sC) (gU : -(e₃ + ll) ≤ sU) (gN : -e₄ ≤ sN) (pO : xO ≤ xO')
    (pL : 0 ≤ lo - ll) (pE : e₁ + e₂ + e₃ + e₄ ≤ E) :
    xI + xO + xE - E ≤ sF + sB + (sC + sU + sN) := by
  linarith

/-- Errors per seed that vanish faster than `t²` for large `H`. -/
noncomputable def reserveErr (d : ℕ) (N : ℕ) (c CE κ CQ W R L t T tb ε : ℝ) : ℝ :=
  40 * (2 * (5 * R) + 6 * L + 1) ^ 2 * selErr d c CE κ CQ W R t +
    9 * c * t * (32 * (2 * (5 * R) + 6 * L + 1) ^ 2 * (5 * c ^ 2 * L * tb) +
      8 * c * ((2 * (6 * R) + 6 * L + 1) ^ 2 * (CQ * T ^ 2))) +
    32 * (2 * (5 * R) + 6 * L + 1) ^ 2 * (5 * crudeB c N ^ 2 * c ^ 2 * ε)

namespace ReserveCtx

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} {𝒮 : StepModel M L σ} {m : ℕ} [NeZero m]
  {W t τ R r : ℝ} {V : TorusConfig M m} {q : TorusConfig M (m * L)} {tag : TorusSite m → Fin L × Fin L}
  {Cp : Finset (Seed m L)} (C : ReserveCtx 𝒮 m W t τ R r V q tag Cp)

include C

/-- The reserve of a component. -/
theorem reserve_ge (hT : IsLieFrame M 𝒮.T) {CE κ CQ d0 T : ℝ} (hCE0 : 0 ≤ CE)
    (hCE : ∀ y : Fin M.dim → ℝ,
      fnorm (M.ρ (expG M 𝒮.T y) - (1 + ∑ a, (y a : ℂ) • 𝒮.T a)) ≤ CE * ∑ a, y a ^ 2)
    (hκ : 0 ≤ κ) (hCQ : 0 ≤ CQ) (hQ : 𝒮.QuadMean CQ) (hW : 27 * opC 𝒮.fam ^ 2 + 6 ≤ W)
    {ξ : TorusSite (m * L) → Fin M.dim → ℝ}
    (hξ : ∀ x, NearC Cp (6 * R) x → ¬NearC Cp (2 * R) x →
      q x = expG M 𝒮.T (ξ x) * V (blockOfFine m L x) ∧ ∑ a, ξ x a ^ 2 ≤ (κ * t) ^ 2)
    (hd0 : 0 < d0) (hd0c : d0 < 𝒮.fam.c0 / 16) (hL1 : 9 * opC 𝒮.fam ^ 2 / L ≤ d0 / 16)
    (hL2 : (maskC 𝒮.fam.m_op (opC 𝒮.fam) + 144 * opC 𝒮.fam ^ 2 * 𝒮.meanC) / L ≤ d0 / 32)
    (htT : t ≤ T) (hTL : 2 * (L : ℝ) ^ 2 * (t / T) ≤ 1) (hδ : angC CE κ * t < 𝒮.spec.δ)
    (herr : reserveErr M.dim M.repDim (opC 𝒮.fam) CE κ CQ W R L t T (𝒮.tailB r)
      (cutTail 𝒮.fam.m_op r L) ≤ d0 / 128 * t ^ 2)
    {Pat : Finset (Seed m L)} (hsub : Cp ⊆ Pat) :
    d0 / 128 * t ^ 2 * (Cp.card : ℝ) ≤
      𝒮.assignedRows m d0 t τ R V q tag Cp - 𝒮.selectedSquares m R V ξ Pat Cp := by
  have ht := C.t_pos
  have hR := C.R_ge
  have hLpos : (0 : ℝ) < L := StepModel.L_pos
  have hCpos := opC_pos 𝒮.fam
  have hW0 : 0 ≤ W := le_trans (by positivity) hW
  have hang : 0 ≤ angC CE κ := by unfold angC; positivity
  have hsel0 : 0 ≤ selErr M.dim (opC 𝒮.fam) CE κ CQ W R t := by
    unfold selErr selE₁ selE₂
    have : 0 ≤ R := by linarith
    positivity
  -- the four groups of rows
  obtain ⟨selF, hselF⟩ : ∃ sel : FineRow m L → Prop, ∀ f, sel f ↔
      ((∃ s ∈ Cp, SeedWithin m L (5 * R) {fineTurn m L f.1 f.2.2} s) ∧
        ∀ s ∈ Pat, ¬SeedWithin m L (5 / 2 * R) {fineTurn m L f.1 f.2.2} s) := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨selO, hselO⟩ : ∃ sel : ObsRow m → Prop, ∀ o, sel o ↔
      ((∃ s ∈ Cp, SeedWithin m L (5 * R) (blockSites m L (coarseTurn m o.1 o.2)) s) ∧
        ∀ s ∈ Pat, ¬SeedWithin m L (5 / 2 * R) (blockSites m L (coarseTurn m o.1 o.2)) s) :=
    ⟨_, fun _ => Iff.rfl⟩
  have gF := C.fine_rows_ge hd0 hd0c hL1 selF
    (fun f => (∑ a, (𝒮.linF m ξ f a + 𝒮.affF m V f a) ^ 2) / 2) hsel0 (fun f hf => by
      rw [hselF] at hf
      have hfar : ¬NearC Cp (5 / 2 * R) (fineTurn m L f.1 f.2.2) := fun ⟨s, hs, hd⟩ => hf.2 s (hsub hs) hd
      exact ⟨hf.1, fun h => hfar (h.mono (by linarith)),
        C.rowF_selected hT hCE0 hCE hκ hCQ hW0 hξ d0 hf.1 hfar⟩)
  have gB := C.obs_rows_ge hW selO
    (fun o => (∑ a, (linO (M := M) (L := L) m ξ o a + 𝒮.affO m V o a) ^ 2) / 2) hsel0 (fun o ho => by
      rw [hselO] at ho
      have hfar : ¬NearB Cp (5 / 2 * R) (coarseTurn m o.1 o.2) := fun ⟨s, hs, hd⟩ => ho.2 s (hsub hs) hd
      exact ⟨ho.1, fun h => hfar (h.mono (by linarith)),
        C.rowB_selected hT hCE0 hCE hκ hCQ hQ hW0 hξ hδ ho.1 hfar⟩)
  have gC := C.coarse_rows_ge hd0 hd0c
  have gU := C.coarse_U_ge hCQ hQ htT
  have gN := C.coarse_N_ge
  -- the sum of all rows
  have hsplit : 𝒮.assignedRows m d0 t τ R V q tag Cp - 𝒮.selectedSquares m R V ξ Pat Cp =
      ((∑ f : FineRow m L, if NearC Cp (5 * R) (fineTurn m L f.1 f.2.2) then 𝒮.rowF m d0 t τ V q f else 0) -
        ∑ f : FineRow m L, if selF f then (∑ a, (𝒮.linF m ξ f a + 𝒮.affF m V f a) ^ 2) / 2 else 0) +
      ((∑ o : ObsRow m, if NearB Cp (5 * R) (coarseTurn m o.1 o.2) then 𝒮.rowB m τ V q tag o else 0) -
        ∑ o : ObsRow m, if selO o then
          (∑ a, (linO (M := M) (L := L) m ξ o a + 𝒮.affO m V o a) ^ 2) / 2 else 0) +
      ((∑ E : CoarseRow m, if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then 𝒮.rowC m d0 τ V E else 0) +
        (∑ E : CoarseRow m, if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then 𝒮.rowU m τ V q tag E else 0) +
        ∑ E : CoarseRow m, if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then 𝒮.rowN m τ V E else 0) := by
    have hE : (∑ E : CoarseRow m, if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then
        𝒮.rowC m d0 τ V E + 𝒮.rowU m τ V q tag E + 𝒮.rowN m τ V E else 0) =
        (∑ E : CoarseRow m, if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then 𝒮.rowC m d0 τ V E else 0) +
        (∑ E : CoarseRow m, if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then 𝒮.rowU m τ V q tag E else 0) +
        ∑ E : CoarseRow m, if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then 𝒮.rowN m τ V E else 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun E _ => by split_ifs <;> simp
    have h1 : 𝒮.assignedRows m d0 t τ R V q tag Cp =
        (∑ f : FineRow m L, if NearC Cp (5 * R) (fineTurn m L f.1 f.2.2) then 𝒮.rowF m d0 t τ V q f else 0) +
        (∑ o : ObsRow m, if NearB Cp (5 * R) (coarseTurn m o.1 o.2) then 𝒮.rowB m τ V q tag o else 0) +
        ∑ E : CoarseRow m, if NearB Cp (5 * R) (coarseTurn m E.1 E.2.2) then
          𝒮.rowC m d0 τ V E + 𝒮.rowU m τ V q tag E + 𝒮.rowN m τ V E else 0 := by
      unfold StepModel.assignedRows
      dsimp only
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
        exact Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl
    have h2 : 𝒮.selectedSquares m R V ξ Pat Cp =
        (∑ f : FineRow m L, if selF f then (∑ a, (𝒮.linF m ξ f a + 𝒮.affF m V f a) ^ 2) / 2 else 0) +
        ∑ o : ObsRow m, if selO o then
          (∑ a, (linO (M := M) (L := L) m ξ o a + 𝒮.affO m V o a) ^ 2) / 2 else 0 := by
      unfold StepModel.selectedSquares
      dsimp only
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun f _ => if_congr (hselF f).symm rfl rfl)
        (Finset.sum_congr rfl fun o _ => if_congr (hselO o).symm rfl rfl)
    rw [h1, h2, hE]; ring
  rw [hsplit]
  -- the arithmetic
  have hcard := card_seed Cp
  set nI := ((Finset.univ.filter fun b : TorusBond (m * L) => (.inl b : Seed m L) ∈ Cp).card : ℝ) with hnI
  set nO := ((Finset.univ.filter fun Y : TorusSite m => (.inr (.inl Y) : Seed m L) ∈ Cp).card : ℝ) with hnO
  set nE := ((Finset.univ.filter fun b : TorusBond m => (.inr (.inr b) : Seed m L) ∈ Cp).card : ℝ) with hnE
  have hnO0 : 0 ≤ nO := Nat.cast_nonneg _
  have hcard0 : (0 : ℝ) ≤ Cp.card := Nat.cast_nonneg _
  have hls := longSum_nonneg t q Cp
  have hmC : 0 ≤ 𝒮.meanC := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (sq_nonneg _)
  have hc1 := 𝒮.fam.hc0_le_one
  have ht2 : 0 < t ^ 2 := pow_pos ht 2
  -- noise seeds
  have pO : d0 / 64 * t ^ 2 * nO ≤ t ^ 2 * nO := by
    refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ht2.le ?_) hnO0
    linarith only [hd0c, hc1]
  -- the two losses of relative size `1 / L`
  have pL : 0 ≤ (d0 / 32 - maskC 𝒮.fam.m_op (opC 𝒮.fam) / L) * (t * longSum t q Cp) -
      9 * opC 𝒮.fam * t * (8 * opC 𝒮.fam *
        (𝒮.meanC / L * (1 + 2 * (L : ℝ) ^ 2 * (t / T)) * longSum t q Cp)) := by
    have h1 : 𝒮.meanC / L * (1 + 2 * (L : ℝ) ^ 2 * (t / T)) ≤ 𝒮.meanC / L * 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [hTL]) (by positivity)
    have h2 : 9 * opC 𝒮.fam * t * (8 * opC 𝒮.fam *
        (𝒮.meanC / L * (1 + 2 * (L : ℝ) ^ 2 * (t / T)) * longSum t q Cp)) ≤
        9 * opC 𝒮.fam * t * (8 * opC 𝒮.fam * (𝒮.meanC / L * 2 * longSum t q Cp)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h1 hls) (by positivity)) (by positivity)
    have h3 : (maskC 𝒮.fam.m_op (opC 𝒮.fam) + 144 * opC 𝒮.fam ^ 2 * 𝒮.meanC) / L * (t * longSum t q Cp) ≤
        d0 / 32 * (t * longSum t q Cp) := mul_le_mul_of_nonneg_right hL2 (by positivity)
    have h4 : (maskC 𝒮.fam.m_op (opC 𝒮.fam) + 144 * opC 𝒮.fam ^ 2 * 𝒮.meanC) / L * (t * longSum t q Cp) =
        maskC 𝒮.fam.m_op (opC 𝒮.fam) / L * (t * longSum t q Cp) +
          9 * opC 𝒮.fam * t * (8 * opC 𝒮.fam * (𝒮.meanC / L * 2 * longSum t q Cp)) := by ring
    rw [h4] at h3
    rw [sub_mul]
    linarith only [h2, h3]
  -- the errors
  have pE := mul_le_mul_of_nonneg_left herr hcard0
  unfold reserveErr at pE
  set S := selErr M.dim (opC 𝒮.fam) CE κ CQ W R t
  set N5 := (2 * (5 * R) + 6 * (L : ℝ) + 1) ^ 2
  set N6 := (2 * (6 * R) + 6 * (L : ℝ) + 1) ^ 2
  have e1 : 9 * opC 𝒮.fam * t * (32 * (Cp.card * N5) * (5 * opC 𝒮.fam ^ 2 * L * 𝒮.tailB r) +
      8 * opC 𝒮.fam * (Cp.card * N6 * (CQ * T ^ 2) +
        𝒮.meanC / L * (1 + 2 * (L : ℝ) ^ 2 * (t / T)) * longSum t q Cp)) =
      Cp.card * (9 * opC 𝒮.fam * t * (32 * N5 * (5 * opC 𝒮.fam ^ 2 * L * 𝒮.tailB r) +
        8 * opC 𝒮.fam * (N6 * (CQ * T ^ 2)))) +
      9 * opC 𝒮.fam * t * (8 * opC 𝒮.fam *
        (𝒮.meanC / L * (1 + 2 * (L : ℝ) ^ 2 * (t / T)) * longSum t q Cp)) := by ring
  rw [e1] at gU
  have e2 : Cp.card * (40 * N5 * S + 9 * opC 𝒮.fam * t * (32 * N5 * (5 * opC 𝒮.fam ^ 2 * L * 𝒮.tailB r) +
      8 * opC 𝒮.fam * (N6 * (CQ * T ^ 2))) +
      32 * N5 * (5 * crudeB (opC 𝒮.fam) M.repDim ^ 2 * opC 𝒮.fam ^ 2 * cutTail 𝒮.fam.m_op r L)) =
      32 * (Cp.card * N5) * S + 8 * (Cp.card * N5) * S +
      Cp.card * (9 * opC 𝒮.fam * t * (32 * N5 * (5 * opC 𝒮.fam ^ 2 * L * 𝒮.tailB r) +
        8 * opC 𝒮.fam * (N6 * (CQ * T ^ 2)))) +
      32 * (Cp.card * N5) *
        (5 * crudeB (opC 𝒮.fam) M.repDim ^ 2 * opC 𝒮.fam ^ 2 * cutTail 𝒮.fam.m_op r L) := by ring
  rw [e2] at pE
  have e3 : d0 / 128 * t ^ 2 * (Cp.card : ℝ) =
      (d0 / 64 * t ^ 2 * nI + d0 / 64 * t ^ 2 * nO + d0 / 64 * t ^ 2 * nE) - Cp.card * (d0 / 128 * t ^ 2) := by
    rw [hcard]; ring
  rw [e3]
  exact reserve_arith gF gB gC gU gN pO pL pE

end ReserveCtx

/-- The errors per seed are small against `t²` once four products of the scales are small. -/
lemma reserveErr_le {d N : ℕ} {c CE κ CQ W R L t T tb ε η d0 sN B₁ : ℝ} (hR : 1 ≤ R) (hL0 : 0 ≤ L)
    (hLR : 6 * L + 1 ≤ R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc : 0 ≤ c) (hCE : 0 ≤ CE) (hκ : 0 ≤ κ) (hCQ : 0 ≤ CQ)
    (hW : 0 ≤ W) (hη : 0 ≤ η) (hsN : 0 ≤ sN) (htb0 : 0 ≤ tb) (htb : tb ≤ sN * η) (hε0 : 0 ≤ ε) (hε : ε ≤ η)
    (hB₁ : B₁ = c * (angC CE κ * (2 + 2 * angC CE κ)) + CQ)
    (h1 : 40 * 121 * (d * (2 * (11 * c ^ 2 + 2 * W) * B₁ + B₁ ^ 2) / 2) * (R ^ 4 * t) ≤ d0 / 512)
    (h2 : 9 * c * (32 * 121 * (5 * c ^ 2 * L * sN)) * (R ^ 2 * η) ≤ d0 / 512 * t ^ 2)
    (h3 : 9 * c * (8 * c * (169 * CQ)) * (R ^ 2 * T ^ 2) ≤ d0 / 512 * t)
    (h4 : 32 * 121 * (5 * crudeB c N ^ 2 * c ^ 2) * (R ^ 2 * η) ≤ d0 / 512 * t ^ 2) :
    reserveErr d N c CE κ CQ W R L t T tb ε ≤ d0 / 128 * t ^ 2 := by
  have hR0 : 0 ≤ R := by linarith
  have hang : 0 ≤ angC CE κ := by unfold angC; positivity
  have hB0 : 0 ≤ B₁ := by rw [hB₁]; positivity
  have hN5 : (2 * (5 * R) + 6 * L + 1) ^ 2 ≤ 121 * R ^ 2 := by
    calc _ ≤ (11 * R) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = _ := by ring
  have hN6 : (2 * (6 * R) + 6 * L + 1) ^ 2 ≤ 169 * R ^ 2 := by
    calc _ ≤ (13 * R) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = _ := by ring
  have hE1 : selE₁ c CE κ CQ R t ≤ B₁ * R * t ^ 2 := by
    unfold selE₁
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
    rw [hB₁, add_mul]
    refine add_le_add ?_ (le_mul_of_one_le_right hCQ hR)
    have h5 : 1 + 2 * angC CE κ + R ≤ (2 + 2 * angC CE κ) * R := by nlinarith
    calc c * (angC CE κ * (1 + 2 * angC CE κ + R)) ≤ c * (angC CE κ * ((2 + 2 * angC CE κ) * R)) := by gcongr
      _ = _ := by ring
  have hE10 : 0 ≤ selE₁ c CE κ CQ R t := by unfold selE₁; positivity
  have hS : selErr d c CE κ CQ W R t ≤
      d * (2 * (11 * c ^ 2 + 2 * W) * B₁ + B₁ ^ 2) / 2 * (R ^ 2 * t ^ 3) := by
    have h5 : 2 * selE₂ c W t * selE₁ c CE κ CQ R t ≤ 2 * (11 * c ^ 2 + 2 * W) * B₁ * (R ^ 2 * t ^ 3) := by
      unfold selE₂
      calc _ ≤ 2 * ((11 * c ^ 2 + 2 * W) * t) * (B₁ * R * t ^ 2) := by gcongr
        _ = 2 * (11 * c ^ 2 + 2 * W) * B₁ * (R * t ^ 3) := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have h6 : selE₁ c CE κ CQ R t ^ 2 ≤ B₁ ^ 2 * (R ^ 2 * t ^ 3) := by
      calc _ ≤ (B₁ * R * t ^ 2) ^ 2 := pow_le_pow_left₀ hE10 hE1 2
        _ = B₁ ^ 2 * (R ^ 2 * (t ^ 3 * t)) := by ring
        _ ≤ B₁ ^ 2 * (R ^ 2 * (t ^ 3 * 1)) := by gcongr
        _ = _ := by ring
    unfold selErr
    have h7 : 2 * selE₂ c W t * selE₁ c CE κ CQ R t + selE₁ c CE κ CQ R t ^ 2 ≤
        (2 * (11 * c ^ 2 + 2 * W) * B₁ + B₁ ^ 2) * (R ^ 2 * t ^ 3) := by rw [add_mul]; exact add_le_add h5 h6
    calc _ ≤ d * ((2 * (11 * c ^ 2 + 2 * W) * B₁ + B₁ ^ 2) * (R ^ 2 * t ^ 3)) / 2 := by gcongr
      _ = _ := by ring
  have hS0 : 0 ≤ selErr d c CE κ CQ W R t := by unfold selErr selE₂; positivity
  have p1 : 40 * (2 * (5 * R) + 6 * L + 1) ^ 2 * selErr d c CE κ CQ W R t ≤ d0 / 512 * t ^ 2 := by
    calc _ ≤ 40 * (121 * R ^ 2) *
          (d * (2 * (11 * c ^ 2 + 2 * W) * B₁ + B₁ ^ 2) / 2 * (R ^ 2 * t ^ 3)) := by gcongr
      _ = 40 * 121 * (d * (2 * (11 * c ^ 2 + 2 * W) * B₁ + B₁ ^ 2) / 2) * (R ^ 4 * t) * t ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
  have p2 : 9 * c * t * (32 * (2 * (5 * R) + 6 * L + 1) ^ 2 * (5 * c ^ 2 * L * tb)) ≤ d0 / 512 * t ^ 2 := by
    calc _ ≤ 9 * c * 1 * (32 * (121 * R ^ 2) * (5 * c ^ 2 * L * (sN * η))) := by gcongr
      _ = 9 * c * (32 * 121 * (5 * c ^ 2 * L * sN)) * (R ^ 2 * η) := by ring
      _ ≤ _ := h2
  have p3 : 9 * c * t * (8 * c * ((2 * (6 * R) + 6 * L + 1) ^ 2 * (CQ * T ^ 2))) ≤ d0 / 512 * t ^ 2 := by
    calc _ ≤ 9 * c * t * (8 * c * (169 * R ^ 2 * (CQ * T ^ 2))) := by gcongr
      _ = 9 * c * (8 * c * (169 * CQ)) * (R ^ 2 * T ^ 2) * t := by ring
      _ ≤ d0 / 512 * t * t := mul_le_mul_of_nonneg_right h3 ht0
      _ = _ := by ring
  have p4 : 32 * (2 * (5 * R) + 6 * L + 1) ^ 2 * (5 * crudeB c N ^ 2 * c ^ 2 * ε) ≤ d0 / 512 * t ^ 2 := by
    calc _ ≤ 32 * (121 * R ^ 2) * (5 * crudeB c N ^ 2 * c ^ 2 * η) := by gcongr
      _ = 32 * 121 * (5 * crudeB c N ^ 2 * c ^ 2) * (R ^ 2 * η) := by ring
      _ ≤ _ := h4
  unfold reserveErr
  rw [mul_add (9 * c * t)]
  linarith only [p1, p2, p3, p4]

end PCMMassGap
