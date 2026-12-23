-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededFar30B
public import PCMMassGap.Proofs.SectionThreeGasSeededCoreJetTame30B
import Mathlib

/-!
# Section 3, families with seeds: what the rows near the pattern read

A row within `5 R` of the pattern reads the output spins and the fine spins within `24 R` only. Each reading step costs at most
`2 R`. Where the output bonds are small the coarse stack is neither clipped nor masked.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- The fine site `x` lies within `k R` of the pattern. -/
def SeejNear (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)) (k : ℕ) (x : TorusSite (m * 𝒟.L)) : Prop :=
  𝒟.near m Pt (k : ℝ) {x}

section Zone

variable {Pt : Finset (Seed m 𝒟.L)}

lemma seej_step1 {k l : ℕ} {x y : TorusSite (m * 𝒟.L)} (h : SeejNear 𝒟 m Pt k x)
    (hd : torusSiteDist (m * 𝒟.L) x y ≤ l * 𝒟.R) : SeejNear 𝒟 m Pt (k + l) y :=
  see_near_step m (Finset.mem_singleton_self y) (s := l * 𝒟.R) (by rw [torusSiteDist_symm]; exact hd)
    (le_of_eq (Nat.add_mul k l 𝒟.R).symm) h

lemma seej_mono {k l : ℕ} (hkl : k ≤ l) {x : TorusSite (m * 𝒟.L)} (h : SeejNear 𝒟 m Pt k x) : SeejNear 𝒟 m Pt l x := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hkl
  exact seej_step1 h (by rw [torusSiteDist_self]; exact Nat.zero_le _)

/-- A set near the pattern contains a site near the pattern. -/
lemma seej_exists {k : ℕ} {B : Finset (TorusSite (m * 𝒟.L))} (h : 𝒟.near m Pt (k : ℝ) B) : ∃ x ∈ B, SeejNear 𝒟 m Pt k x := by
  obtain ⟨s, hs, x, hx, z, hz, hd⟩ := h
  exact ⟨x, hx, s, hs, x, Finset.mem_singleton_self x, z, hz, hd⟩

variable (sc : exa_Scales 𝒟)
include sc

lemma seej_LR : 4 * 𝒟.L ≤ 𝒟.R := by have h1 := sc.kr'; have h2 := sc.range; omega

/-- Two sites of one block. -/
lemma seej_same {k : ℕ} {x y : TorusSite (m * 𝒟.L)} (h : SeejNear 𝒟 m Pt k x)
    (hb : blockOfFine m 𝒟.L x = blockOfFine m 𝒟.L y) : SeejNear 𝒟 m Pt (k + 1) y :=
  seej_step1 h (by have h1 := exa_same_block hb; have h2 := seej_LR sc; omega)

lemma seej_block {k : ℕ} {Y : TorusSite m} (h : 𝒟.near m Pt (k : ℝ) (blockSites m 𝒟.L Y)) :
    SeejNear 𝒟 m Pt (k + 1) (blockCorner m 𝒟.L Y) := by
  obtain ⟨x, hx, h1⟩ := seej_exists h
  exact seej_same sc h1 (by rw [blockOf_corner]; exact (Finset.mem_filter.mp hx).2)

lemma seej_inBlock {k : ℕ} {Y : TorusSite m} (h : SeejNear 𝒟 m Pt k (blockCorner m 𝒟.L Y)) {x : TorusSite (m * 𝒟.L)}
    (hx : blockOfFine m 𝒟.L x = Y) : SeejNear 𝒟 m Pt (k + 1) x :=
  seej_same sc h (by rw [blockOf_corner, hx])

lemma seej_kerX {k : ℕ} {g : Fin 8} {i : Fin 4} {x y : TorusSite (m * 𝒟.L)} (h : SeejNear 𝒟 m Pt k (fineTurn m 𝒟.L g x))
    (hk : 𝒟.model.kerX m (i, x) y ≠ 0) : SeejNear 𝒟 m Pt (k + 1) (fineTurn m 𝒟.L g y) :=
  seej_step1 h (by
    rw [exa_Sim.exa_dist_turnF]
    have h1 := exa_kerX_supp (i := i) (y₀ := x) hk
    have h2 := sc.kr'
    omega)

lemma seej_kerX' {k : ℕ} {g : Fin 8} {i : Fin 4} {Z Y : TorusSite m}
    (h : SeejNear 𝒟 m Pt k (blockCorner m 𝒟.L (coarseTurn m g Z))) (hk : 𝒟.model.kerX' m (i, Z) Y ≠ 0) :
    SeejNear 𝒟 m Pt (k + 1) (blockCorner m 𝒟.L (coarseTurn m g Y)) := by
  have h1 := 𝒟.model.kerX'_supp m (r := (kernelRange 𝒟.R : ℝ)) (fun d => Iff.rfl) hk
  have h2 := torusL1Dist_corner_corner (L := 𝒟.L) (coarseTurn m g Z) (coarseTurn m g Y)
  rw [exa_L1, exa_L1, exa_Sim.exa_dist_turnC] at h2
  rw [exa_L1] at h1
  have h3 : torusSiteDist (m * 𝒟.L) (blockCorner m 𝒟.L (coarseTurn m g Z)) (blockCorner m 𝒟.L (coarseTurn m g Y)) ≤
      kernelRange 𝒟.R := by exact_mod_cast h2.trans h1
  have h4 := sc.kr'
  exact seej_step1 h (by omega)

lemma seej_kerMc {k : ℕ} {g : Fin 8} {i : Fin 4} {Z Y : TorusSite m}
    (h : SeejNear 𝒟 m Pt k (blockCorner m 𝒟.L (coarseTurn m g Z))) (hk : 𝒟.model.kerMc m Y (i, Z) ≠ 0) :
    SeejNear 𝒟 m Pt (k + 1) (blockCorner m 𝒟.L (coarseTurn m g Y)) := by
  rw [StepModel.kerMc_eq] at hk
  exact seej_kerX' sc h hk

lemma seej_kerMc' {k : ℕ} {g : Fin 8} {i : Fin 4} {Z Y : TorusSite m}
    (h : SeejNear 𝒟 m Pt k (blockCorner m 𝒟.L (coarseTurn m g Y))) (hk : 𝒟.model.kerMc m Y (i, Z) ≠ 0) :
    SeejNear 𝒟 m Pt (k + 1) (blockCorner m 𝒟.L (coarseTurn m g Z)) := by
  rw [StepModel.kerMc_eq] at hk
  have h1 := 𝒟.model.kerX'_supp m (r := (kernelRange 𝒟.R : ℝ)) (fun d => Iff.rfl) hk
  have h2 := torusL1Dist_corner_corner (L := 𝒟.L) (coarseTurn m g Y) (coarseTurn m g Z)
  rw [exa_L1, exa_L1, exa_Sim.exa_dist_turnC, torusSiteDist_symm m Y Z] at h2
  rw [exa_L1] at h1
  have h3 : torusSiteDist (m * 𝒟.L) (blockCorner m 𝒟.L (coarseTurn m g Y)) (blockCorner m 𝒟.L (coarseTurn m g Z)) ≤
      kernelRange 𝒟.R := by exact_mod_cast h2.trans h1
  have h4 := sc.kr'
  exact seej_step1 h (by omega)

lemma seej_kerMf_dist {g : Fin 8} {i j : Fin 4} {y : TorusSite (m * 𝒟.L)} {Y : TorusSite m}
    (hk : 𝒟.model.kerMf m (i, y) (j, Y) ≠ 0) :
    torusSiteDist (m * 𝒟.L) (fineTurn m 𝒟.L g y) (blockCorner m 𝒟.L (coarseTurn m g Y)) ≤ 2 * 𝒟.R := by
  have h1 := exa_kerMf_supp sc hk
  rw [← exa_Sim.exa_dist_turnF m 𝒟.L g] at h1
  have h2 : torusSiteDist (m * 𝒟.L) (fineTurn m 𝒟.L g (blockCorner m 𝒟.L Y)) (blockCorner m 𝒟.L (coarseTurn m g Y)) ≤
      2 * 𝒟.L := exa_same_block (by rw [blockOf_corner, blockOf_turn, blockOf_corner])
  have h3 := torusSiteDist_triangle (m * 𝒟.L) (fineTurn m 𝒟.L g y) (fineTurn m 𝒟.L g (blockCorner m 𝒟.L Y))
    (blockCorner m 𝒟.L (coarseTurn m g Y))
  have h4 := seej_LR sc
  omega

lemma seej_kerMf {k : ℕ} {g : Fin 8} {i j : Fin 4} {y : TorusSite (m * 𝒟.L)} {Y : TorusSite m}
    (h : SeejNear 𝒟 m Pt k (fineTurn m 𝒟.L g y)) (hk : 𝒟.model.kerMf m (i, y) (j, Y) ≠ 0) :
    SeejNear 𝒟 m Pt (k + 2) (blockCorner m 𝒟.L (coarseTurn m g Y)) := seej_step1 h (seej_kerMf_dist sc hk)

lemma seej_kerMf' {k : ℕ} {g : Fin 8} {i j : Fin 4} {y : TorusSite (m * 𝒟.L)} {Y : TorusSite m}
    (h : SeejNear 𝒟 m Pt k (blockCorner m 𝒟.L (coarseTurn m g Y))) (hk : 𝒟.model.kerMf m (i, y) (j, Y) ≠ 0) :
    SeejNear 𝒟 m Pt (k + 2) (fineTurn m 𝒟.L g y) :=
  seej_step1 h (by rw [torusSiteDist_symm]; exact seej_kerMf_dist sc hk)

/-! ### The coarse stack -/

variable {X : Finset (TorusSite m)} (sub : ∀ x, 𝒟.near m Pt 24 {x} → ∀ Y,
  torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 2 → Y ∈ X)
include sub

omit sc in
lemma seej_mem {k : ℕ} (hk : k ≤ 24) {Y Y' : TorusSite m} (h : SeejNear 𝒟 m Pt k (blockCorner m 𝒟.L Y))
    (hd : torusSiteDist m Y Y' ≤ 𝒟.R' / 2) : Y' ∈ X := by
  refine sub (blockCorner m 𝒟.L Y) ?_ Y' (by rw [blockOf_corner]; exact hd)
  have h1 := seej_mono hk h
  unfold SeejNear at h1
  exact_mod_cast h1

omit sc in
lemma seej_mem0 {k : ℕ} (hk : k ≤ 24) {Y : TorusSite m} (h : SeejNear 𝒟 m Pt k (blockCorner m 𝒟.L Y)) : Y ∈ X :=
  seej_mem sub hk h (by rw [torusSiteDist_self]; exact Nat.zero_le _)

/-- Small output bonds: a turned bond close to the pattern is at most `4 t'`. -/
lemma seej_bond {k : ℕ} (hk : k ≤ 24) {V : TorusConfig M m} (hV : SmallOnTorus M m (4 * 𝒟.t') X V) {g : Fin 8} {Z : TorusSite m}
    (h : SeejNear 𝒟 m Pt k (blockCorner m 𝒟.L (coarseTurn m g Z))) (f : TorusBond m)
    (hf : torusSiteDist m Z f.1 ≤ exa_e 𝒟) : torusBondChord M m (fun y => V (coarseTurn m g y)) f ≤ 4 * 𝒟.t' := by
  rw [← cBond_chord]
  have he := sc.e_pos
  have hR : exa_e 𝒟 + 2 ≤ 𝒟.R' / 2 := by unfold exa_e at he ⊢; omega
  have h1 : torusSiteDist m (coarseTurn m g f.1) (cBond m g f).1 ≤ 1 := by
    have := cBond_dist g f
    rw [exa_L1] at this
    exact_mod_cast this
  have h2 := torusSiteDist_triangle m (coarseTurn m g Z) (coarseTurn m g f.1) (cBond m g f).1
  rw [exa_Sim.exa_dist_turnC] at h2
  have h3 : torusSiteDist m (cBond m g f).1 (bondEnd2 (cBond m g f)) ≤ 1 := torusSiteDist_bondEnds_le_one m _
  have h4 := torusSiteDist_triangle m (coarseTurn m g Z) (cBond m g f).1 (bondEnd2 (cBond m g f))
  exact (hV _ (seej_mem sub hk h (by change torusSiteDist m _ (cBond m g f).1 ≤ _; omega))
    (seej_mem sub hk h (by omega))).le

/-- **Near the pattern the coarse stack is neither clipped nor masked.** -/
lemma seej_zeta_eq {k : ℕ} (hk : k ≤ 24) {V : TorusConfig M m} (hV : SmallOnTorus M m (4 * 𝒟.t') X V) {E : CoarseRow m}
    (h : SeejNear 𝒟 m Pt k (blockCorner m 𝒟.L (coarseTurn m E.1 E.2.2))) (d0 : ℝ) :
    𝒟.model.zeta m (4 * 𝒟.t') V E = 𝒟.model.coarseStack m V E ∧
      𝒟.model.rowEnergy d0 (4 * 𝒟.t') ((E.2.1 : ℕ) < 2) (𝒟.model.coarseMask m (4 * 𝒟.t') V E) (𝒟.model.coarseStack m V E) =
        frobNormSq (𝒟.model.coarseStack m V E) / 2 := by
  have ht := sc.t'_pos
  have he := sc.e_pos
  obtain ⟨g, i, Z⟩ := E
  by_cases hi : (i : ℕ) < 2
  · obtain ⟨j, rfl⟩ := StepModel.exists_direct hi
    have h1 : 𝒟.model.rowChord (𝒟.model.coarseStack m V (g, ⟨j.1, Nat.lt_add_right 2 j.2⟩, Z)) ≤ 4 * 𝒟.t' := by
      have hcut : ∀ d : ℝ, d ≤ 𝒟.L → 𝒟.model.cut d := fun d hd => by
        change d ≤ (kernelRange 𝒟.R : ℝ)
        have h2 : (𝒟.L : ℝ) ≤ kernelRange 𝒟.R := by have := sc.range; exact_mod_cast (by omega : 𝒟.L ≤ kernelRange 𝒟.R)
        linarith
      rw [𝒟.model.coarseStack_direct m hcut V g j Z, 𝒟.model.rowChord_direct]
      have h2 := seej_bond sc sub hk hV h (Z, decide (j = 1)) (by
        change torusSiteDist m Z Z ≤ _
        rw [torusSiteDist_self]; exact Nat.zero_le _)
      rw [torusBondChord_eq, chordDist_symm_def] at h2
      rw [axisStep_eq]
      exact h2
    unfold StepModel.zeta StepModel.rowEnergy
    simp only [hi, ite_true, h1, and_self]
  · have h1 : 𝒟.model.coarseMask m (4 * 𝒟.t') V (g, i, Z) := by
      unfold StepModel.coarseMask printedBondMask
      refine decide_eq_true ?_
      intro f
      have hℓ : 0 < maskLen 𝒟.model.fam := by unfold maskLen; have := 𝒟.model.fam.hm_op; positivity
      have hsy : (0 : ℝ) ≤ (symmBondDist m (Z, decide (i = 3)) f : ℝ) / maskLen 𝒟.model.fam := by positivity
      rcases Nat.lt_or_ge (symmBondDist m (Z, decide (i = 3)) f + 1) (exa_e 𝒟) with hd | hd
      · have h2 := torusL1Dist_le_symmBondDist m (Z, decide (i = 3)) f
        rw [exa_L1] at h2
        have h3 : torusSiteDist m Z f.1 ≤ symmBondDist m (Z, decide (i = 3)) f + 1 := by exact_mod_cast h2
        exact (seej_bond sc sub hk hV (Z := Z) h f (by omega)).trans (le_mul_of_one_le_right (by linarith) (Real.one_le_exp hsy))
      · refine (torusBondChord_le_diam M m _ f).trans ((sc.maskC _ hd).trans ?_)
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    unfold StepModel.zeta StepModel.rowEnergy
    simp only [hi, ite_false, h1, ite_true, and_self]

end Zone

end PCMMassGap
