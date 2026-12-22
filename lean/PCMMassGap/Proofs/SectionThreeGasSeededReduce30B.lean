-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededFar30B
import Mathlib

/-!
# Section 3, families with seeds: letters that see the pattern through their angles only

A free vertex, defect, input default or observation default reads no frozen spin. So its value for a pattern is its value for
the empty pattern at a field that gives the same angles on the sites that it reads (`see_reduce`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- Letters that are treated through the empty pattern. -/
def SeeIsEnv : Atom m 𝒟.L → Prop
  | .vac _ => True
  | .defect _ => True
  | .outTail _ _ _ => True
  | .edge _ => True
  | .noise _ => True
  | _ => False

/-- Sites whose angles such a letter reads. -/
noncomputable def seeAng : Atom m 𝒟.L → Finset (TorusSite (m * 𝒟.L))
  | .vac i => 𝒟.blockBall m (StepModel.vacAnchor m i) (2 * 𝒟.R)
  | .defect E => 𝒟.blockBall m (coarseTurn m E.1 E.2.2) (2 * 𝒟.R)
  | .edge e => seedSites m 𝒟.L (.inl e)
  | .noise Y => blockSites m 𝒟.L Y
  | _ => ∅

end GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (m : ℕ) [NeZero m] {q q' : TorusConfig M (m * 𝒟.L)}

/-! ### 1. Reading ranges -/

lemma see_kerMc_fine {j : Fin 4} {W Y : TorusSite m} (h : 𝒟.model.kerMc m W (j, Y) ≠ 0) :
    𝒟.L * torusSiteDist m W Y ≤ kernelRange 𝒟.R := by
  obtain ⟨k, hk⟩ := exa_tsum_ne h
  simp only [ne_eq, ite_eq_right_iff, not_forall] at hk
  obtain ⟨hc, -⟩ := hk
  have h1 : (𝒟.L : ℝ) * latDist (liftSite W) (latAdd (liftSite Y) (latScale (m : ℤ) k)) ≤ kernelRange 𝒟.R := hc
  have h2 := exa_dist_fold W Y k
  rw [exa_latDist_nat] at h1
  have h3 : 𝒟.L * latDistNat (liftSite W) (latAdd (liftSite Y) (latScale (m : ℤ) k)) ≤ kernelRange 𝒟.R := by
    exact_mod_cast h1
  exact (Nat.mul_le_mul_left _ h2).trans h3

/-- Sites of two blocks. -/
lemma see_block_far {x y : TorusSite (m * 𝒟.L)} :
    torusSiteDist (m * 𝒟.L) x y ≤ 𝒟.L * torusSiteDist m (blockOfFine m 𝒟.L x) (blockOfFine m 𝒟.L y) + 4 * 𝒟.L := by
  have h1 : torusSiteDist (m * 𝒟.L) x (blockCorner m 𝒟.L (blockOfFine m 𝒟.L x)) ≤ 2 * 𝒟.L :=
    exa_same_block (blockOf_corner _).symm
  have h2 : torusSiteDist (m * 𝒟.L) (blockCorner m 𝒟.L (blockOfFine m 𝒟.L y)) y ≤ 2 * 𝒟.L :=
    exa_same_block (blockOf_corner _)
  have h3 := torusL1Dist_corner_corner (L := 𝒟.L) (blockOfFine m 𝒟.L x) (blockOfFine m 𝒟.L y)
  rw [exa_L1, exa_L1] at h3
  have h4 : torusSiteDist (m * 𝒟.L) (blockCorner m 𝒟.L (blockOfFine m 𝒟.L x))
      (blockCorner m 𝒟.L (blockOfFine m 𝒟.L y)) ≤
      𝒟.L * torusSiteDist m (blockOfFine m 𝒟.L x) (blockOfFine m 𝒟.L y) := by exact_mod_cast h3
  have h5 := torusSiteDist_triangle (m * 𝒟.L) x (blockCorner m 𝒟.L (blockOfFine m 𝒟.L x)) y
  have h6 := torusSiteDist_triangle (m * 𝒟.L) (blockCorner m 𝒟.L (blockOfFine m 𝒟.L x))
    (blockCorner m 𝒟.L (blockOfFine m 𝒟.L y)) y
  omega

lemma see_fineStack_congr {f : FineRow m 𝒟.L}
    (h : ∀ x, torusSiteDist (m * 𝒟.L) (fineTurn m 𝒟.L f.1 f.2.2) x ≤ kernelRange 𝒟.R → q x = q' x) :
    𝒟.model.fineStack m q f = 𝒟.model.fineStack m q' f := by
  unfold StepModel.fineStack
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : 𝒟.model.kerX m f.2 y = 0
  · rw [hy]; simp
  · rw [h _ (by rw [exa_Sim.exa_dist_turnF]; exact exa_kerX_supp (i := f.2.1) (y₀ := f.2.2) hy)]

lemma see_linRow_congr (hL : 6 ≤ 𝒟.L) {ξ ξ' : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ} {i : GasData.Row m 𝒟.L}
    (h : ∀ z ∈ GasData.rowCell i, ∀ x, torusSiteDist (m * 𝒟.L) z x ≤ kernelRange 𝒟.R → ξ x = ξ' x) (a : Fin M.dim) :
    𝒟.linRow m ξ i a = 𝒟.linRow m ξ' i a := by
  rw [exa_linRow_eq, exa_linRow_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : 𝒟.rowMat m i x = 0
  · rw [hx, zero_mul, zero_mul]
  · obtain ⟨z, hz, hd⟩ := see_rowMat_fine m hL hx
    rw [h z hz x hd]

section Block

variable {Y : TorusSite m} (h : ∀ x, blockOfFine m 𝒟.L x = Y → q x = q' x)
include h

lemma see_readBlock_congr : readTorusBlock m 𝒟.L Y q = readTorusBlock m 𝒟.L Y q' := by
  funext p
  rw [readTorusBlock_apply, readTorusBlock_apply, h _ (blockOf_blockPt Y p)]

lemma see_blockMean_congr : 𝒟.model.blockMean m q Y = 𝒟.model.blockMean m q' Y := by
  unfold StepModel.blockMean
  rw [see_readBlock_congr m h]

lemma see_projError_congr : 𝒟.model.projError m q Y = 𝒟.model.projError m q' Y := by
  unfold StepModel.projError
  rw [see_blockMean_congr m h]

lemma see_obsCenter_congr (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) :
    𝒟.model.obsCenter m q tag Y = 𝒟.model.obsCenter m q' tag Y := by
  unfold StepModel.obsCenter
  rw [see_blockMean_congr m h, see_readBlock_congr m h]

lemma see_freeNoise_congr (V : TorusConfig M m) : 𝒟.freeNoise m V q Y = 𝒟.freeNoise m V q' Y := by
  unfold GasData.freeNoise
  rw [see_projError_congr m h, see_blockMean_congr m h, see_readBlock_congr m h]

end Block

/-! ### 2. The letters -/

section Reduce

variable {Pt : Finset (Seed m 𝒟.L)} {V : TorusConfig M m} {u : TorusConfig M (m * 𝒟.L)} {Z Zh : GasData.Field M m 𝒟.L}

/-- Equal angles on the exterior give equal spins. -/
lemma see_spins_of_ang {x : TorusSite (m * 𝒟.L)} (hx : x ∉ 𝒟.hole m Pt)
    (h : 𝒟.ang m ∅ V u Zh x = 𝒟.ang m Pt V u Z x) : 𝒟.spins m Pt V u Z x = 𝒟.spins m ∅ V u Zh x := by
  unfold GasData.spins
  rw [ite_eq_right hx, ite_eq_right (see_not_hole_empty m x), h]

/-- The sum over the observations in the vertex and in the defect of `U`. -/
lemma see_projSum_congr {E : CoarseRow m}
    (h : ∀ Y, 𝒟.L * torusSiteDist m Y E.2.2 ≤ kernelRange 𝒟.R → ∀ x, blockOfFine m 𝒟.L x = coarseTurn m E.1 Y →
      q x = q' x) :
    ∑ Y : TorusSite m, (𝒟.model.kerMc m Y E.2 : ℂ) • (((StepModel.rowWeight : ℝ) : ℂ) •
        𝒟.model.projError m q (coarseTurn m E.1 Y)) =
      ∑ Y : TorusSite m, (𝒟.model.kerMc m Y E.2 : ℂ) • (((StepModel.rowWeight : ℝ) : ℂ) •
        𝒟.model.projError m q' (coarseTurn m E.1 Y)) := by
  refine Finset.sum_congr rfl fun Y _ => ?_
  by_cases hY : 𝒟.model.kerMc m Y E.2 = 0
  · rw [hY]; simp
  · rw [see_projError_congr m (h Y (see_kerMc_fine (j := E.2.1) m hY))]

/-- The sites that a coarse row reads lie within `2 R` of its block. -/
lemma see_coarse_read (h𝒟 : exa_Scales 𝒟) {E : CoarseRow m} {Y : TorusSite m}
    (hY : 𝒟.L * torusSiteDist m Y E.2.2 ≤ kernelRange 𝒟.R) {x : TorusSite (m * 𝒟.L)}
    (hx : blockOfFine m 𝒟.L x = coarseTurn m E.1 Y) {z : TorusSite (m * 𝒟.L)}
    (hz : blockOfFine m 𝒟.L z = coarseTurn m E.1 E.2.2) : torusSiteDist (m * 𝒟.L) z x ≤ 𝒟.R := by
  have h1 := see_block_far (𝒟 := 𝒟) m (x := z) (y := x)
  rw [hx, hz, exa_Sim.exa_dist_turnC, torusSiteDist_symm m E.2.2 Y] at h1
  have h2 := h𝒟.range
  have h3 := h𝒟.kr'
  omega

lemma see_corner_mem (Y : TorusSite m) : blockCorner m 𝒟.L Y ∈ blockSites m 𝒟.L Y :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, blockOf_corner Y⟩

/-- Membership in the region of a block. -/
lemma see_mem_ball {Y : TorusSite m} {z x : TorusSite (m * 𝒟.L)} {r : ℕ} (hz : blockOfFine m 𝒟.L z = Y)
    (hd : torusSiteDist (m * 𝒟.L) z x ≤ r) : x ∈ 𝒟.blockBall m Y r :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, hd⟩

set_option maxHeartbeats 800000 in
/-- The vertices. -/
lemma see_vertex_reduce (h𝒟 : exa_Scales 𝒟) (i : StepModel.VacIdx m 𝒟.L) (hfree : 𝒟.Free m Pt (.vac i))
    (h : ∀ x ∈ 𝒟.blockBall m (StepModel.vacAnchor m i) (2 * 𝒟.R), 𝒟.ang m ∅ V u Zh x = 𝒟.ang m Pt V u Z x) :
    𝒟.vertexAt m V (𝒟.mean m Pt V u) (𝒟.ang m Pt V u Z) (𝒟.spins m Pt V u Z) i =
      𝒟.vertexAt m V (𝒟.mean m ∅ V u) (𝒟.ang m ∅ V u Zh) (𝒟.spins m ∅ V u Zh) i := by
  have hkr := h𝒟.kr'
  have hrg := h𝒟.range
  have hL := h𝒟.L_ge
  have hball := fun {Y : TorusSite m} (z : TorusSite (m * 𝒟.L)) {x : TorusSite (m * 𝒟.L)} (hz : blockOfFine m 𝒟.L z = Y)
    (hd : torusSiteDist (m * 𝒟.L) z x ≤ 2 * 𝒟.R) => see_mem_ball m hz hd
  rcases i with (f | o) | E | i | x | x
  · -- fine rows
    have hread : ∀ x, torusSiteDist (m * 𝒟.L) (fineTurn m 𝒟.L f.1 f.2.2) x ≤ kernelRange 𝒟.R →
        𝒟.ang m ∅ V u Zh x = 𝒟.ang m Pt V u Z x := fun x hx => h x (hball (fineTurn m 𝒟.L f.1 f.2.2) rfl (by omega))
    have hsp : ∀ x, torusSiteDist (m * 𝒟.L) (fineTurn m 𝒟.L f.1 f.2.2) x ≤ kernelRange 𝒟.R →
        𝒟.spins m Pt V u Z x = 𝒟.spins m ∅ V u Zh x := fun x hx =>
      see_spins_of_ang m (see_not_hole m (r' := 5) (Finset.mem_singleton_self _) hx (by omega)
        (by exact_mod_cast hfree)) (hread x hx)
    have hlin := see_linRow_congr m hL (ξ := 𝒟.ang m Pt V u Z) (ξ' := 𝒟.ang m ∅ V u Zh) (i := .inl f)
      fun z hz x hx => by rw [Finset.mem_singleton.mp hz] at hx; exact (hread x hx).symm
    have hlin' : ∀ a, 𝒟.model.linF m (𝒟.ang m Pt V u Z) f a = 𝒟.model.linF m (𝒟.ang m ∅ V u Zh) f a := hlin
    simp only [GasData.vertexAt, StepModel.resF]
    rw [see_fineStack_congr m hsp]
    simp only [hlin']
  · -- observation rows
    have hread : ∀ x, blockOfFine m 𝒟.L x = coarseTurn m o.1 o.2 →
        𝒟.ang m ∅ V u Zh x = 𝒟.ang m Pt V u Z x := fun x hx => by
      refine h x (hball x ?_ (by rw [torusSiteDist_self]; exact Nat.zero_le _))
      rw [hx]; exact (blockOf_corner _).symm
    have hsp : ∀ x, blockOfFine m 𝒟.L x = coarseTurn m o.1 o.2 →
        𝒟.spins m Pt V u Z x = 𝒟.spins m ∅ V u Zh x := fun x hx =>
      see_spins_of_ang m (see_not_hole m (r' := 5) (s := 0) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
        (by rw [torusSiteDist_self]) (by omega) (by exact_mod_cast hfree)) (hread x hx)
    have hlin' : ∀ a, StepModel.linO (M := M) (L := 𝒟.L) m (𝒟.ang m Pt V u Z) o a =
        StepModel.linO (M := M) (L := 𝒟.L) m (𝒟.ang m ∅ V u Zh) o a := fun a => by
      unfold StepModel.linO
      congr 2
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) x = 0
      · rw [hx, zero_mul, zero_mul]
      · rw [hread x (exa_torusQ_supp hL hx)]
    simp only [GasData.vertexAt, StepModel.resO]
    rw [see_blockMean_congr m hsp]
    simp only [hlin']
  · -- coarse rows
    have hsp : ∀ Y, 𝒟.L * torusSiteDist m Y E.2.2 ≤ kernelRange 𝒟.R → ∀ x,
        blockOfFine m 𝒟.L x = coarseTurn m E.1 Y → 𝒟.spins m Pt V u Z x = 𝒟.spins m ∅ V u Zh x := by
      intro Y hY x hx
      have hd := see_coarse_read m h𝒟 hY hx (z := blockCorner m 𝒟.L (coarseTurn m E.1 E.2.2)) (blockOf_corner _)
      refine see_spins_of_ang m (see_not_hole m (r' := 5) (see_corner_mem m _) hd (by omega)
        (by exact_mod_cast hfree)) (h x (hball (blockCorner m 𝒟.L (coarseTurn m E.1 E.2.2)) ?_ (by omega)))
      rfl
    simp only [GasData.vertexAt]
    rw [see_projSum_congr m hsp]
  · -- stationary squares
    have hmean : ∀ z ∈ GasData.rowCell i, ∀ x, torusSiteDist (m * 𝒟.L) z x ≤ kernelRange 𝒟.R →
        𝒟.mean m Pt V u x = 𝒟.mean m ∅ V u x := fun z hz x hx =>
      see_mean_far m h𝒟 (fun hn => hfree (by
        have := see_near_step m (r := 4) (r' := 8) hz hx (by omega) (by exact_mod_cast hn)
        exact_mod_cast this)) V u
    have hlin := see_linRow_congr m hL (ξ := 𝒟.mean m Pt V u) (ξ' := 𝒟.mean m ∅ V u) (i := i) hmean
    rcases i with f | o
    · have hlin' : ∀ a, 𝒟.model.linF m (𝒟.mean m Pt V u) f a = 𝒟.model.linF m (𝒟.mean m ∅ V u) f a := hlin
      simp only [GasData.vertexAt, hlin']
    · have hlin' : ∀ a, StepModel.linO (M := M) (L := 𝒟.L) m (𝒟.mean m Pt V u) o a =
          StepModel.linO (M := M) (L := 𝒟.L) m (𝒟.mean m ∅ V u) o a := hlin
      simp only [GasData.vertexAt, hlin']
  · -- lists
    have hsp : ∀ z, latDistNat z (0, 0) ≤ 𝒟.R → anchoredCfg (𝒟.spins m Pt V u Z) x z =
        anchoredCfg (𝒟.spins m ∅ V u Zh) x z := fun z hz => by
      have hd := (exa_Sim.exa_near_shift x z).trans hz
      exact see_spins_of_ang m (see_not_hole m (r' := 14) (Finset.mem_singleton_self x) hd (by omega)
        (by exact_mod_cast hfree)) (h _ (hball x rfl (by omega)))
    simp only [GasData.vertexAt]
    exact exa_listsAt_congr 𝒟.T (by omega) hsp 𝒟.lists 𝒟.b fun w hw => hw
  · -- Haar density
    have h1 := h x (hball x rfl (by rw [torusSiteDist_self]; exact Nat.zero_le _))
    simp only [GasData.vertexAt, h1]

set_option maxHeartbeats 800000 in
/-- The defects. -/
lemma see_defect_reduce (h𝒟 : exa_Scales 𝒟) (τ : ℝ) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (E : CoarseRow m)
    (hfree : 𝒟.Free m Pt (.defect E))
    (h : ∀ x ∈ 𝒟.blockBall m (coarseTurn m E.1 E.2.2) (2 * 𝒟.R), 𝒟.ang m ∅ V u Zh x = 𝒟.ang m Pt V u Z x) :
    𝒟.defectAt m τ V (𝒟.spins m Pt V u Z) tag E = 𝒟.defectAt m τ V (𝒟.spins m ∅ V u Zh) tag E := by
  have hkr := h𝒟.kr'
  have hrg := h𝒟.range
  have hsite : ∀ x, torusSiteDist (m * 𝒟.L) (blockCorner m 𝒟.L (coarseTurn m E.1 E.2.2)) x ≤ 2 * 𝒟.R →
      𝒟.spins m Pt V u Z x = 𝒟.spins m ∅ V u Zh x := fun x hx =>
    see_spins_of_ang m (see_not_hole m (r' := 5) (see_corner_mem m _) hx (by omega) (by exact_mod_cast hfree))
      (h x (see_mem_ball m (blockOf_corner _) hx))
  have hsp : ∀ Y, 𝒟.L * torusSiteDist m Y E.2.2 ≤ kernelRange 𝒟.R → ∀ x,
      blockOfFine m 𝒟.L x = coarseTurn m E.1 Y → 𝒟.spins m Pt V u Z x = 𝒟.spins m ∅ V u Zh x := fun Y hY x hx =>
    hsite x ((see_coarse_read m h𝒟 hY hx (blockOf_corner _)).trans (by omega))
  have hadj : 𝒟.model.adjOf m (𝒟.model.fineStack m (𝒟.spins m Pt V u Z))
      (𝒟.model.obsStack m V (𝒟.spins m Pt V u Z) tag) E =
      𝒟.model.adjOf m (𝒟.model.fineStack m (𝒟.spins m ∅ V u Zh))
      (𝒟.model.obsStack m V (𝒟.spins m ∅ V u Zh) tag) E := by
    unfold StepModel.adjOf
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : 𝒟.model.kerMf m e E.2 = 0
      · rw [he]; simp
      · rw [see_fineStack_congr m fun x hx => hsite x ?_]
        have h1 := exa_kerMf_supp h𝒟 (i := e.1) (j := E.2.1) (y := e.2) (Y := E.2.2) he
        rw [← exa_Sim.exa_dist_turnF m 𝒟.L E.1] at h1
        have h2 : torusSiteDist (m * 𝒟.L) (blockCorner m 𝒟.L (coarseTurn m E.1 E.2.2))
            (fineTurn m 𝒟.L E.1 (blockCorner m 𝒟.L E.2.2)) ≤ 2 * 𝒟.L := by
          refine exa_same_block ?_
          rw [blockOf_corner, blockOf_turn, blockOf_corner]
        have h3 := torusSiteDist_triangle (m * 𝒟.L) (blockCorner m 𝒟.L (coarseTurn m E.1 E.2.2))
          (fineTurn m 𝒟.L E.1 (blockCorner m 𝒟.L E.2.2)) (fineTurn m 𝒟.L E.1 e.2)
        rw [torusSiteDist_symm (m * 𝒟.L) (fineTurn m 𝒟.L E.1 (blockCorner m 𝒟.L E.2.2))] at h3
        have h4 := torusSiteDist_triangle (m * 𝒟.L) (blockCorner m 𝒟.L (coarseTurn m E.1 E.2.2))
          (fineTurn m 𝒟.L E.1 e.2) x
        change torusSiteDist (m * 𝒟.L) (fineTurn m 𝒟.L E.1 e.2) x ≤ _ at hx
        omega
    · refine Finset.sum_congr rfl fun Y _ => ?_
      by_cases hY : 𝒟.model.kerMc m Y E.2 = 0
      · rw [hY]; simp
      · unfold StepModel.obsStack
        rw [see_obsCenter_congr m (hsp Y (see_kerMc_fine (j := E.2.1) m hY))]
  unfold GasData.defectAt StepModel.rowU
  rw [see_projSum_congr m hsp, hadj]

/-- **Reduction to the empty pattern.** -/
theorem see_reduce (h𝒟 : exa_Scales 𝒟) (τ : ℝ) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) {α : Atom m 𝒟.L}
    (henv : 𝒟.SeeIsEnv m α) (hfree : 𝒟.Free m Pt α)
    (h : ∀ x ∈ 𝒟.seeAng m α, 𝒟.ang m ∅ V u Zh x = 𝒟.ang m Pt V u Z x) :
    𝒟.atomVal m τ Pt V u tag Z α = 𝒟.atomVal m τ ∅ V u tag Zh α := by
  have hcut : ∀ B : Finset (TorusSite (m * 𝒟.L)), (∀ x ∈ B, 𝒟.ang m ∅ V u Zh x = 𝒟.ang m Pt V u Z x) →
      𝒟.cutOn m B (𝒟.ang m Pt V u Z) = 𝒟.cutOn m B (𝒟.ang m ∅ V u Zh) := fun B hB =>
    Finset.prod_congr rfl fun x hx => by rw [hB x hx]
  cases α with
  | vac i =>
    simp only [GasData.atomVal]
    rw [see_vertex_reduce m h𝒟 i hfree h, hcut (𝒟.blockBall m (StepModel.vacAnchor m i) (2 * 𝒟.R)) h]
  | defect E =>
    simp only [GasData.atomVal]
    rw [see_defect_reduce m h𝒟 τ tag E hfree h, hcut (𝒟.blockBall m (coarseTurn m E.1 E.2.2) (2 * 𝒟.R)) h]
  | outTail E J far => rfl
  | edge e =>
    have hsp : ∀ x ∈ seedSites m 𝒟.L (.inl e : Seed m 𝒟.L), 𝒟.spins m Pt V u Z x = 𝒟.spins m ∅ V u Zh x :=
      fun x hx => see_spins_of_ang m (see_not_hole m (r' := 14) (s := 0) hx (by rw [torusSiteDist_self]) (by omega)
        (by exact_mod_cast hfree)) (h x hx)
    have h1 : torusBondChord M (m * 𝒟.L) (𝒟.spins m Pt V u Z) e = torusBondChord M (m * 𝒟.L) (𝒟.spins m ∅ V u Zh) e := by
      show M.chordDist (𝒟.spins m Pt V u Z (bondEnd1 e)) (𝒟.spins m Pt V u Z (bondEnd2 e)) =
        M.chordDist (𝒟.spins m ∅ V u Zh (bondEnd1 e)) (𝒟.spins m ∅ V u Zh (bondEnd2 e))
      rw [hsp _ (Finset.mem_insert_self _ _), hsp _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
    simp only [GasData.atomVal]
    rw [h1]
  | noise Y =>
    have hsp : ∀ x, blockOfFine m 𝒟.L x = Y → 𝒟.spins m Pt V u Z x = 𝒟.spins m ∅ V u Zh x := fun x hx => by
      have hxY : x ∈ blockSites m 𝒟.L Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      exact see_spins_of_ang m (see_not_hole m (r' := 14) (s := 0) hxY (by rw [torusSiteDist_self]) (by omega)
        (by exact_mod_cast hfree)) (h x hxY)
    simp only [GasData.atomVal]
    rw [see_freeNoise_congr m hsp V]
  | _ => exact absurd henv not_false

end Reduce

end PCMMassGap
