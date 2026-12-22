-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactRow30B
import Mathlib

/-!
# Section 3, the gas of one step: transport of the rows of a step

Stacks, residuals, affine rows and linear parts, read along a local similarity.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

namespace exa_Sim

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m m' : ℕ} [NeZero m] [NeZero m'] (S : exa_Sim 𝒟 m m')

/-! ### 1. Agreement of data -/

/-- Two functions of the fine sites agree along the similarity at depth `j`. -/
def AgF {α : Type*} (j : ℕ) (f : TorusSite (m * 𝒟.L) → α) (f' : TorusSite (m' * 𝒟.L) → α) : Prop :=
  ∀ x, S.D j x → f' (S.F x) = f x

/-- Two functions of the coarse sites agree along the similarity at depth `j`. -/
def AgC {α : Type*} (j : ℕ) (f : TorusSite m → α) (f' : TorusSite m' → α) : Prop :=
  ∀ Y, S.In j Y → f' (S.C Y) = f Y

/-- Image of a fine row. -/
noncomputable def fr (f : FineRow m 𝒟.L) : FineRow m' 𝒟.L := (vac_mul S.s f.1, f.2.1, S.rF f.1 f.2.2)

/-- Image of a coarse row. -/
noncomputable def cr (E : CoarseRow m) : CoarseRow m' := (vac_mul S.s E.1, E.2.1, S.rC E.1 E.2.2)

/-- Image of an observation row. -/
noncomputable def ob (o : ObsRow m) : ObsRow m' := (vac_mul S.s o.1, S.rC o.1 o.2)

def AgFr {α : Type*} (j : ℕ) (A : FineRow m 𝒟.L → α) (A' : FineRow m' 𝒟.L → α) : Prop :=
  ∀ f : FineRow m 𝒟.L, S.D j (fineTurn m 𝒟.L f.1 f.2.2) → A' (S.fr f) = A f

def AgCr {α : Type*} (j : ℕ) (A : CoarseRow m → α) (A' : CoarseRow m' → α) : Prop :=
  ∀ E : CoarseRow m, S.In j (coarseTurn m E.1 E.2.2) → A' (S.cr E) = A E

def AgOb {α : Type*} (j : ℕ) (A : ObsRow m → α) (A' : ObsRow m' → α) : Prop :=
  ∀ o : ObsRow m, S.In j (coarseTurn m o.1 o.2) → A' (S.ob o) = A o

variable {S}

lemma AgF.mono {α : Type*} {j k : ℕ} (hjk : j ≤ k) {f : TorusSite (m * 𝒟.L) → α} {f'} (h : S.AgF j f f') :
    S.AgF k f f' := fun x hx => h x (S.exa_Dmono hjk hx)

lemma AgC.mono {α : Type*} {j k : ℕ} (hjk : j ≤ k) {f : TorusSite m → α} {f'} (h : S.AgC j f f') :
    S.AgC k f f' := fun x hx => h x (S.exa_mono hjk hx)

variable (S)

/-! ### 2. Sums against the kernels -/

variable {β : Type*} [AddCommMonoid β]

lemma exa_sum_kerX {g : Fin 8} {i : Fin 4} {y₀ : TorusSite (m * 𝒟.L)} {j : ℕ}
    (h : S.D (j + 1) (fineTurn m 𝒟.L g y₀)) (G : ℝ → TorusSite (m * 𝒟.L) → β) (G' : ℝ → TorusSite (m' * 𝒟.L) → β)
    (hG0 : ∀ y, G 0 y = 0) (hG0' : ∀ y, G' 0 y = 0)
    (hG : ∀ c y, S.D j (fineTurn m 𝒟.L g y) → G' c (S.rF g y) = G c y) :
    ∑ y', G' (𝒟.model.kerX m' (i, S.rF g y₀) y') y' = ∑ y, G (𝒟.model.kerX m (i, y₀) y) y := by
  have hk := S.sc.kr
  refine (exa_sum_tr (fun y => S.D j (fineTurn m 𝒟.L g y)) (S.rF g) _ _
    (fun a b ha hb hab => S.exa_rF_inj ha hb hab) (fun y hy => ?_) (fun y' hy' => ?_) (fun y hy => ?_)).symm
  · have h1 : 𝒟.model.kerX m (i, y₀) y ≠ 0 := fun h0 => hy (by rw [h0, hG0])
    exact S.exa_stepR h ((exa_kerX_supp h1).trans (by omega))
  · have h1 : 𝒟.model.kerX m' (i, S.rF g y₀) y' ≠ 0 := fun h0 => hy' (by rw [h0, hG0'])
    exact S.exa_rF_surj h ((exa_kerX_supp h1).trans (by omega))
  · rw [hG _ y hy]
    exact congrArg (fun c => G c y)
      (S.kX g i (S.exa_mono (Nat.zero_le _) h) (S.exa_mono (Nat.zero_le _) hy))

lemma exa_sum_kerX' {g : Fin 8} {i : Fin 4} {Y₀ : TorusSite m} {j : ℕ} (h : S.In (j + 1) (coarseTurn m g Y₀))
    (G : ℝ → TorusSite m → β) (G' : ℝ → TorusSite m' → β) (hG0 : ∀ y, G 0 y = 0) (hG0' : ∀ y, G' 0 y = 0)
    (hG : ∀ c y, S.In j (coarseTurn m g y) → G' c (S.rC g y) = G c y) :
    ∑ y', G' (𝒟.model.kerX' m' (i, S.rC g Y₀) y') y' = ∑ y, G (𝒟.model.kerX' m (i, Y₀) y) y := by
  refine (exa_sum_tr (fun y => S.In j (coarseTurn m g y)) (S.rC g) _ _
    (fun a b ha hb hab => S.exa_rC_inj ha hb hab) (fun y hy => ?_) (fun y' hy' => ?_) (fun y hy => ?_)).symm
  · have h1 : 𝒟.model.kerX' m (i, Y₀) y ≠ 0 := fun h0 => hy (by rw [h0, hG0])
    exact S.exa_stepRC h (exa_kerX'_supp S.sc h1)
  · have h1 : 𝒟.model.kerX' m' (i, S.rC g Y₀) y' ≠ 0 := fun h0 => hy' (by rw [h0, hG0'])
    exact S.exa_rC_surj h (exa_kerX'_supp S.sc h1)
  · rw [hG _ y hy]
    exact congrArg (fun c => G c y)
      (S.kX' g i (S.exa_mono (Nat.zero_le _) h) (S.exa_mono (Nat.zero_le _) hy))

/-- Sum over the coarse rows against the fine part of `M_h`. -/
lemma exa_sum_kerMf {g : Fin 8} {i : Fin 4} {y₀ : TorusSite (m * 𝒟.L)} {j : ℕ}
    (h : S.D (j + 1) (fineTurn m 𝒟.L g y₀)) (G : ℝ → Fin 4 × TorusSite m → β) (G' : ℝ → Fin 4 × TorusSite m' → β)
    (hG0 : ∀ y, G 0 y = 0) (hG0' : ∀ y, G' 0 y = 0)
    (hG : ∀ c l y, S.In j (coarseTurn m g y) → G' c (l, S.rC g y) = G c (l, y)) :
    ∑ e', G' (𝒟.model.kerMf m' (i, S.rF g y₀) e') e' = ∑ e, G (𝒟.model.kerMf m (i, y₀) e) e := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hB : ∀ (n : ℕ) [NeZero n] (g : Fin 8) {y : TorusSite (n * 𝒟.L)} {Y : TorusSite n},
      𝒟.model.kerMf n (i, y) (l, Y) ≠ 0 →
      torusSiteDist n (blockOfFine n 𝒟.L (fineTurn n 𝒟.L g y)) (coarseTurn n g Y) ≤ exa_e 𝒟 := by
    intro n _ g y Y h0
    rw [vac_blockOf_turn, exa_dist_turnC]
    exact exa_kerMf_blk S.sc h0
  refine (exa_sum_tr (fun y => S.In j (coarseTurn m g y)) (S.rC g) _ _
    (fun a b ha hb hab => S.exa_rC_inj ha hb hab) (fun y hy => ?_) (fun y' hy' => ?_) (fun y hy => ?_)).symm
  · have h1 : 𝒟.model.kerMf m (i, y₀) (l, y) ≠ 0 := fun h0 => hy (by rw [h0, hG0])
    exact S.step h (hB m g h1)
  · have h1 : 𝒟.model.kerMf m' (i, S.rF g y₀) (l, y') ≠ 0 := fun h0 => hy' (by rw [h0, hG0'])
    have h2 := hB m' (vac_mul S.s g) h1
    rw [exa_turn_rF, S.exa_blk h] at h2
    obtain ⟨Z, hZ, hZ', -⟩ := S.exa_surjIn h h2
    obtain ⟨y, rfl⟩ := (vac_turn (0 : ZMod m) g).surjective Z
    exact ⟨y, hZ, (vac_turn (0 : ZMod m') (vac_mul S.s g)).injective ((S.exa_turn_rC g y).trans hZ')⟩
  · rw [hG _ l y hy]
    exact congrArg (fun c => G c (l, y))
      (S.kMf g i l (S.exa_mono (Nat.zero_le _) h) (S.exa_mono (Nat.zero_le _) hy))

/-- Sum over the fine rows against the fine part of `M_h`. -/
lemma exa_sum_kerMf_col {g : Fin 8} {l : Fin 4} {Y₀ : TorusSite m} {j : ℕ}
    (h : S.In (j + 1) (coarseTurn m g Y₀)) (G : ℝ → Fin 4 × TorusSite (m * 𝒟.L) → β)
    (G' : ℝ → Fin 4 × TorusSite (m' * 𝒟.L) → β)
    (hG0 : ∀ y, G 0 y = 0) (hG0' : ∀ y, G' 0 y = 0)
    (hG : ∀ c i y, S.D j (fineTurn m 𝒟.L g y) → G' c (i, S.rF g y) = G c (i, y)) :
    ∑ e', G' (𝒟.model.kerMf m' e' (l, S.rC g Y₀)) e' = ∑ e, G (𝒟.model.kerMf m e (l, Y₀)) e := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hB : ∀ (n : ℕ) [NeZero n] (g : Fin 8) {y : TorusSite (n * 𝒟.L)} {Y : TorusSite n},
      𝒟.model.kerMf n (i, y) (l, Y) ≠ 0 →
      torusSiteDist n (coarseTurn n g Y) (blockOfFine n 𝒟.L (fineTurn n 𝒟.L g y)) ≤ exa_e 𝒟 := by
    intro n _ g y Y h0
    rw [vac_blockOf_turn, exa_dist_turnC, torusSiteDist_symm]
    exact exa_kerMf_blk S.sc h0
  refine (exa_sum_tr (fun y => S.D j (fineTurn m 𝒟.L g y)) (S.rF g) _ _
    (fun a b ha hb hab => S.exa_rF_inj ha hb hab) (fun y hy => ?_) (fun y' hy' => ?_) (fun y hy => ?_)).symm
  · have h1 : 𝒟.model.kerMf m (i, y) (l, Y₀) ≠ 0 := fun h0 => hy (by rw [h0, hG0])
    exact S.step h (hB m g h1)
  · have h1 : 𝒟.model.kerMf m' (i, y') (l, S.rC g Y₀) ≠ 0 := fun h0 => hy' (by rw [h0, hG0'])
    have h2 := hB m' (vac_mul S.s g) h1
    rw [exa_turn_rC] at h2
    obtain ⟨Z, hZ, hZ', -⟩ := S.exa_surjIn h h2
    obtain ⟨z, hz, hz'⟩ := S.exa_surjB (S.exa_mono (Nat.zero_le _) hZ) hZ'.symm
    obtain ⟨y, rfl⟩ := (vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m * 𝒟.L)) g).surjective z
    refine ⟨y, by change S.In j _; rw [show blockOfFine m 𝒟.L (fineTurn m 𝒟.L g y) = Z from hz]; exact hZ, ?_⟩
    exact (vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m' * 𝒟.L)) (vac_mul S.s g)).injective
      ((S.exa_turn_rF g y).trans hz')
  · rw [hG _ i y hy]
    exact congrArg (fun c => G c (i, y))
      (S.kMf g i l (S.exa_mono (Nat.zero_le _) hy) (S.exa_mono (Nat.zero_le _) h))

/-- Sum over the coarse rows against the coarse part of `M_h`. -/
lemma exa_sum_kerMc {g : Fin 8} {W : TorusSite m} {j : ℕ}
    (h : S.In (j + 1) (coarseTurn m g W)) (G : ℝ → Fin 4 × TorusSite m → β) (G' : ℝ → Fin 4 × TorusSite m' → β)
    (hG0 : ∀ y, G 0 y = 0) (hG0' : ∀ y, G' 0 y = 0)
    (hG : ∀ c l y, S.In j (coarseTurn m g y) → G' c (l, S.rC g y) = G c (l, y)) :
    ∑ e', G' (𝒟.model.kerMc m' (S.rC g W) e') e' = ∑ e, G (𝒟.model.kerMc m W e) e := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine (exa_sum_tr (fun y => S.In j (coarseTurn m g y)) (S.rC g) _ _
    (fun a b ha hb hab => S.exa_rC_inj ha hb hab) (fun y hy => ?_) (fun y' hy' => ?_) (fun y hy => ?_)).symm
  · have h1 : 𝒟.model.kerMc m W (l, y) ≠ 0 := fun h0 => hy (by rw [h0, hG0])
    exact S.exa_stepRC h (exa_kerMc_supp S.sc h1)
  · have h1 : 𝒟.model.kerMc m' (S.rC g W) (l, y') ≠ 0 := fun h0 => hy' (by rw [h0, hG0'])
    exact S.exa_rC_surj h (exa_kerMc_supp S.sc h1)
  · rw [hG _ l y hy]
    exact congrArg (fun c => G c (l, y))
      (S.kMc g l (S.exa_mono (Nat.zero_le _) h) (S.exa_mono (Nat.zero_le _) hy))

/-- Sum over the observation rows against the coarse part of `M_h`. -/
lemma exa_sum_kerMc_col {g : Fin 8} {l : Fin 4} {Y₀ : TorusSite m} {j : ℕ}
    (h : S.In (j + 1) (coarseTurn m g Y₀)) (G : ℝ → TorusSite m → β) (G' : ℝ → TorusSite m' → β)
    (hG0 : ∀ y, G 0 y = 0) (hG0' : ∀ y, G' 0 y = 0)
    (hG : ∀ c y, S.In j (coarseTurn m g y) → G' c (S.rC g y) = G c y) :
    ∑ e', G' (𝒟.model.kerMc m' e' (l, S.rC g Y₀)) e' = ∑ e, G (𝒟.model.kerMc m e (l, Y₀)) e := by
  refine (exa_sum_tr (fun y => S.In j (coarseTurn m g y)) (S.rC g) _ _
    (fun a b ha hb hab => S.exa_rC_inj ha hb hab) (fun y hy => ?_) (fun y' hy' => ?_) (fun y hy => ?_)).symm
  · have h1 : 𝒟.model.kerMc m y (l, Y₀) ≠ 0 := fun h0 => hy (by rw [h0, hG0])
    exact S.exa_stepRC h (by rw [torusSiteDist_symm]; exact exa_kerMc_supp S.sc h1)
  · have h1 : 𝒟.model.kerMc m' y' (l, S.rC g Y₀) ≠ 0 := fun h0 => hy' (by rw [h0, hG0'])
    exact S.exa_rC_surj h (by rw [torusSiteDist_symm]; exact exa_kerMc_supp S.sc h1)
  · rw [hG _ y hy]
    exact congrArg (fun c => G c y)
      (S.kMc g l (S.exa_mono (Nat.zero_le _) hy) (S.exa_mono (Nat.zero_le _) h))

/-! ### 3. Stacks and residuals -/

variable {V : TorusConfig M m} {V' : TorusConfig M m'} {q : TorusConfig M (m * 𝒟.L)}
  {q' : TorusConfig M (m' * 𝒟.L)} {j : ℕ}

lemma exa_fineStack (hq : S.AgF j q q') : S.AgFr (j + 1) (𝒟.model.fineStack m q) (𝒟.model.fineStack m' q') := by
  intro f hf
  unfold StepModel.fineStack
  congr 1
  refine S.exa_sum_kerX (g := f.1) hf (fun c y => (c : ℂ) • M.ρ (q (fineTurn m 𝒟.L f.1 y)))
    (fun c y => (c : ℂ) • M.ρ (q' (fineTurn m' 𝒟.L (vac_mul S.s f.1) y))) (by simp) (by simp) fun c y hy => ?_
  rw [exa_turn_rF, hq _ hy]

lemma exa_coarseStack (hV : S.AgC j V V') :
    S.AgCr (j + 1) (𝒟.model.coarseStack m V) (𝒟.model.coarseStack m' V') := by
  intro E hE
  unfold StepModel.coarseStack
  congr 1
  refine S.exa_sum_kerX' (g := E.1) hE (fun c y => (c : ℂ) • M.ρ (V (coarseTurn m E.1 y)))
    (fun c y => (c : ℂ) • M.ρ (V' (coarseTurn m' (vac_mul S.s E.1) y))) (by simp) (by simp) fun c y hy => ?_
  rw [exa_turn_rC, hV _ hy]

lemma exa_nuOf {ζ : CoarseRow m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {ζ'} (hζ : S.AgCr j ζ ζ') :
    S.AgFr (j + 1) (𝒟.model.nuOf m ζ) (𝒟.model.nuOf m' ζ') := by
  intro f hf
  unfold StepModel.nuOf
  exact S.exa_sum_kerMf (g := f.1) hf (fun c E => (c : ℂ) • ζ (f.1, E))
    (fun c E => (c : ℂ) • ζ' (vac_mul S.s f.1, E)) (by simp) (by simp)
    fun c l y hy => congrArg ((c : ℂ) • ·) (hζ (f.1, l, y) hy)

lemma exa_wOf {ζ : CoarseRow m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {ζ'} (hζ : S.AgCr j ζ ζ') :
    S.AgOb (j + 1) (𝒟.model.wOf m ζ) (𝒟.model.wOf m' ζ') := by
  intro o ho
  unfold StepModel.wOf
  exact S.exa_sum_kerMc (g := o.1) ho (fun c E => (c : ℂ) • ζ (o.1, E))
    (fun c E => (c : ℂ) • ζ' (vac_mul S.s o.1, E)) (by simp) (by simp)
    fun c l y hy => congrArg ((c : ℂ) • ·) (hζ (o.1, l, y) hy)

lemma exa_adjOf {A : FineRow m 𝒟.L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {A'}
    {B : ObsRow m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {B'} (hA : S.AgFr j A A') (hB : S.AgOb j B B') :
    S.AgCr (j + 1) (𝒟.model.adjOf m A B) (𝒟.model.adjOf m' A' B') := by
  intro E hE
  unfold StepModel.adjOf
  congr 1
  · exact S.exa_sum_kerMf_col (g := E.1) hE (fun c e => (c : ℂ) • A (E.1, e))
      (fun c e => (c : ℂ) • A' (vac_mul S.s E.1, e)) (by simp) (by simp)
      fun c l y hy => congrArg ((c : ℂ) • ·) (hA (E.1, l, y) hy)
  · exact S.exa_sum_kerMc_col (g := E.1) hE (fun c e => (c : ℂ) • B (E.1, e))
      (fun c e => (c : ℂ) • B' (vac_mul S.s E.1, e)) (by simp) (by simp)
      fun c y hy => congrArg ((c : ℂ) • ·) (hB (E.1, y) hy)

lemma exa_read (hq : S.AgF j q q') {Y : TorusSite m} (hY : S.In j Y) (p : Fin 𝒟.L × Fin 𝒟.L) :
    readTorusBlock m' 𝒟.L (S.C Y) q' (vac_blk S.s p) = readTorusBlock m 𝒟.L Y q p := by
  change q' (vac_pt m' 𝒟.L (S.C Y) (vac_blk S.s p)) = q (vac_pt m 𝒟.L Y p)
  rw [← S.pt (S.exa_mono (Nat.zero_le _) hY)]
  exact hq _ (by unfold D; rwa [vac_blockOf_pt])

variable (hwt : ∀ (g : Fin 8) (p : Fin 𝒟.L × Fin 𝒟.L), 𝒟.spec.b_wt (vac_blk g p) = 𝒟.spec.b_wt p)
include hwt

lemma exa_blockMean (hq : S.AgF j q q') : S.AgC j (𝒟.model.blockMean m q) (𝒟.model.blockMean m' q') := by
  intro Y hY
  unfold StepModel.blockMean blockMatrixMean
  rw [← (vac_blk (L := 𝒟.L) S.s).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [S.exa_read hq hY]
  exact congrArg (fun c : ℝ => (c : ℂ) • M.ρ (readTorusBlock m 𝒟.L Y q p)) (hwt S.s p)

lemma exa_projError (hq : S.AgF j q q') : S.AgC j (𝒟.model.projError m q) (𝒟.model.projError m' q') := by
  intro Y hY
  unfold StepModel.projError
  rw [S.exa_blockMean hwt hq Y hY]

lemma exa_inObsTube (hq : S.AgF j q q') {Y : TorusSite m} (hY : S.In j Y) :
    inObsTube M 𝒟.spec (readTorusBlock m' 𝒟.L (S.C Y) q') ↔ inObsTube M 𝒟.spec (readTorusBlock m 𝒟.L Y q) := by
  have h : blockMatrixMean M 𝒟.spec (readTorusBlock m' 𝒟.L (S.C Y) q') =
    blockMatrixMean M 𝒟.spec (readTorusBlock m 𝒟.L Y q) := S.exa_blockMean hwt hq Y hY
  unfold inObsTube
  rw [h]

lemma exa_resO (hV : S.AgC j V V') (hq : S.AgF j q q') :
    S.AgOb (j + 2) (𝒟.model.resO m V q) (𝒟.model.resO m' V' q') := by
  intro o ho
  have h1 : S.In j (coarseTurn m o.1 o.2) := S.exa_mono (by omega) ho
  have h2 := S.exa_wOf (S.exa_coarseStack hV) o ho
  have h3 : coarseTurn m' (S.ob o).1 (S.ob o).2 = S.C (coarseTurn m o.1 o.2) := S.exa_turn_rC _ _
  unfold StepModel.resO
  rw [h2, h3, hV _ h1, S.exa_blockMean hwt hq _ h1]

omit hwt in
lemma exa_resF (hV : S.AgC j V V') (hq : S.AgF j q q') :
    S.AgFr (j + 2) (𝒟.model.resF m V q) (𝒟.model.resF m' V' q') := by
  intro f hf
  have h1 := S.exa_fineStack hq f (S.exa_mono (by omega) hf)
  have h2 := S.exa_nuOf (S.exa_coarseStack hV) f hf
  have h3 : StepModel.refF m' (S.fr f) = S.C (StepModel.refF m f) := by
    unfold StepModel.refF
    exact (congrArg (blockOfFine m' 𝒟.L) (S.exa_turn_rF _ _)).trans (S.exa_blk hf)
  unfold StepModel.resF
  have h4 : V' (S.C (StepModel.refF m f)) = V (StepModel.refF m f) := hV _ (S.exa_mono (by omega) hf)
  rw [h1, h2, h3, h4]

omit hwt in
lemma exa_baseCfg (hV : S.AgC j V V') :
    S.AgF j (StepModel.baseCfg (L := 𝒟.L) m V) (StepModel.baseCfg (L := 𝒟.L) m' V') := by
  intro x hx
  unfold StepModel.baseCfg
  rw [S.exa_blk hx, hV _ hx]

omit hwt in
lemma exa_affF (hV : S.AgC j V V') : S.AgFr (j + 2) (𝒟.model.affF m V) (𝒟.model.affF m' V') := by
  intro f hf
  funext a
  unfold StepModel.affF
  rw [S.exa_resF hV (S.exa_baseCfg hV) f hf]

lemma exa_affO (hV : S.AgC j V V') : S.AgOb (j + 2) (𝒟.model.affO m V) (𝒟.model.affO m' V') := by
  intro o ho
  funext a
  unfold StepModel.affO
  rw [S.exa_resO hwt hV (S.exa_baseCfg hV) o ho]

end exa_Sim

end PCMMassGap
