-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeReserveStack30B
import Mathlib

/-!
# Section 3, the core reserve: the neighborhood of a component

* `NearC`: the sites within a given distance of a component, with a count.
* `ReserveCtx`: the sector tests around a component together with the relations between the scales
  `t, t', R, L` that hold for large `H`.
* `long_mem`, `long_out_mem`: a long bond near the component is a seed of the component.
* `mask_witness_near`: a failed mask has a witness at a distance far below `R` (`v1.tex` lines 960-966).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

set_option linter.unusedSectionVars false

section Near

variable {m L : ℕ} [NeZero m] [NeZero L] {Cp : Finset (Seed m L)}

/-- The site `x` is within distance `ρ` of a seed of `Cp`. -/
def NearC (Cp : Finset (Seed m L)) (ρ : ℝ) (x : TorusSite (m * L)) : Prop :=
  ∃ s ∈ Cp, SeedWithin m L ρ {x} s

/-- The block over `Y` has a site within distance `ρ` of a seed of `Cp`. -/
def NearB (Cp : Finset (Seed m L)) (ρ : ℝ) (Y : TorusSite m) : Prop :=
  ∃ s ∈ Cp, SeedWithin m L ρ (blockSites m L Y) s

lemma nearC_iff {ρ : ℝ} {x : TorusSite (m * L)} :
    NearC Cp ρ x ↔ ∃ s ∈ Cp, ∃ z ∈ seedSites m L s, torusL1Dist (m * L) x z ≤ ρ := by
  unfold NearC SeedWithin
  simp only [Finset.mem_singleton, exists_eq_left]

lemma mem_blockSites {Y : TorusSite m} {x : TorusSite (m * L)} :
    x ∈ blockSites m L Y ↔ blockOfFine m L x = Y := by
  unfold blockSites; simp

lemma corner_mem_blockSites (Y : TorusSite m) : blockCorner m L Y ∈ blockSites m L Y :=
  mem_blockSites.mpr (blockOf_corner Y)

lemma blockPt_mem_blockSites (Y : TorusSite m) (p : Fin L × Fin L) : blockPt m L Y p ∈ blockSites m L Y :=
  mem_blockSites.mpr (blockOf_blockPt Y p)

lemma NearC.mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') {x : TorusSite (m * L)} (hx : NearC Cp ρ x) : NearC Cp ρ' x := by
  rw [nearC_iff] at hx ⊢
  obtain ⟨s, hs, z, hz, hd⟩ := hx
  exact ⟨s, hs, z, hz, hd.trans h⟩

lemma NearC.step {ρ a ρ' : ℝ} {x y : TorusSite (m * L)} (hx : NearC Cp ρ x)
    (h : torusL1Dist (m * L) x y ≤ a) (hρ : ρ + a ≤ ρ') : NearC Cp ρ' y := by
  rw [nearC_iff] at hx ⊢
  obtain ⟨s, hs, z, hz, hd⟩ := hx
  refine ⟨s, hs, z, hz, ?_⟩
  have := torusL1Dist_tri (m * L) y x z
  rw [torusL1Dist_symm (m * L) y x] at this
  linarith

lemma nearC_of_mem {s : Seed m L} (hs : s ∈ Cp) {z : TorusSite (m * L)} (hz : z ∈ seedSites m L s) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : NearC Cp ρ z :=
  nearC_iff.mpr ⟨s, hs, z, hz, by rw [torusL1Dist_self]; exact hρ⟩

lemma NearB.exists {ρ : ℝ} {Y : TorusSite m} (h : NearB Cp ρ Y) : ∃ x ∈ blockSites m L Y, NearC Cp ρ x := by
  obtain ⟨s, hs, x, hx, z, hz, hd⟩ := h
  exact ⟨x, hx, nearC_iff.mpr ⟨s, hs, z, hz, hd⟩⟩

lemma NearC.nearB {ρ : ℝ} {x : TorusSite (m * L)} (h : NearC Cp ρ x) : NearB Cp ρ (blockOfFine m L x) := by
  obtain ⟨s, hs, z, hz, hd⟩ := nearC_iff.mp h
  exact ⟨s, hs, x, mem_blockSites.mpr rfl, z, hz, hd⟩

lemma NearC.nearB' {ρ : ℝ} {Y : TorusSite m} (h : NearC Cp ρ (blockCorner m L Y)) : NearB Cp ρ Y := by
  have := h.nearB
  rwa [blockOf_corner] at this

lemma NearB.mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') {Y : TorusSite m} (hY : NearB Cp ρ Y) : NearB Cp ρ' Y := by
  obtain ⟨s, hs, x, hx, z, hz, hd⟩ := hY
  exact ⟨s, hs, x, hx, z, hz, hd.trans h⟩

/-- All sites of a block near the component are near the component. -/
lemma NearB.nearC {ρ ρ' : ℝ} {Y : TorusSite m} (h : NearB Cp ρ Y) (hρ : ρ + 2 * L ≤ ρ')
    {y : TorusSite (m * L)} (hy : y ∈ blockSites m L Y) : NearC Cp ρ' y := by
  obtain ⟨x, hx, hn⟩ := h.exists
  refine hn.step ?_ hρ
  obtain ⟨p, hp⟩ := exists_blockPt x
  obtain ⟨p', hp'⟩ := exists_blockPt y
  rw [hp, hp', mem_blockSites.mp hx, mem_blockSites.mp hy]
  exact torusL1Dist_blockPt _ _ _

lemma NearB.corner {ρ ρ' : ℝ} {Y : TorusSite m} (h : NearB Cp ρ Y) (hρ : ρ + 2 * L ≤ ρ') :
    NearC Cp ρ' (blockCorner m L Y) := h.nearC hρ (corner_mem_blockSites Y)

/-- One fine site of a seed. -/
def seedPt (m L : ℕ) : Seed m L → TorusSite (m * L)
  | .inl e => e.1
  | .inr (.inl Y) => blockCorner m L Y
  | .inr (.inr e) => blockCorner m L e.1

/-- The sites of a seed are close to one of them. -/
lemma seedSites_dist (s : Seed m L) {z : TorusSite (m * L)} (hz : z ∈ seedSites m L s) :
    torusL1Dist (m * L) (seedPt m L s) z ≤ 3 * L := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hblock : ∀ Y : TorusSite m, z ∈ blockSites m L Y →
      torusL1Dist (m * L) (blockCorner m L Y) z ≤ 2 * L := by
    intro Y hY
    have := torusL1Dist_corner (m := m) (L := L) z
    rwa [mem_blockSites.mp hY, torusL1Dist_symm] at this
  match s, hz with
  | .inl e, hz =>
    simp only [seedSites, Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [seedPt]
    rcases hz with rfl | rfl
    · change torusL1Dist (m * L) e.1 e.1 ≤ _
      rw [torusL1Dist_self]; linarith
    · exact (torusL1Dist_step (m * L) e.1 e.2).trans (by linarith)
  | .inr (.inl Y), hz => exact (hblock Y hz).trans (by linarith)
  | .inr (.inr e), hz =>
    simp only [seedSites, Finset.mem_union] at hz
    simp only [seedPt]
    rcases hz with hz | hz
    · exact (hblock _ hz).trans (by linarith)
    · have h1 := torusL1Dist_tri (m * L) (blockCorner m L e.1) (blockCorner m L (bondEnd2 e)) z
      have h2 := torusL1Dist_corner_corner (L := L) e.1 (bondEnd2 e)
      have h3 := mul_le_mul_of_nonneg_left (torusL1Dist_step m e.1 e.2) (Nat.cast_nonneg (α := ℝ) L)
      have h4 := hblock _ hz
      rw [bondEnd2_eq] at h1 h2 h4
      linarith

/-- Number of sites near a component. -/
lemma card_nearC_le {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((Finset.univ.filter (NearC Cp ρ)).card : ℝ) ≤ Cp.card * (2 * ρ + 6 * L + 1) ^ 2 := by
  have hρ' : 0 ≤ ρ + 3 * L := by positivity
  have hsub : Finset.univ.filter (NearC Cp ρ) ⊆ Cp.biUnion fun s =>
      Finset.univ.filter fun x => torusSiteDist (m * L) (seedPt m L s) x ≤ ⌊ρ + 3 * L⌋₊ := by
    intro x hx
    obtain ⟨s, hs, z, hz, hd⟩ := nearC_iff.mp (Finset.mem_filter.mp hx).2
    refine Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    refine Nat.le_floor ?_
    rw [← torusL1Dist_eq_cast]
    have h1 := torusL1Dist_tri (m * L) (seedPt m L s) z x
    have h2 := seedSites_dist s hz
    rw [torusL1Dist_symm (m * L) z x] at h1
    linarith
  have h1 : (Finset.univ.filter (NearC Cp ρ)).card ≤ Cp.card * (2 * ⌊ρ + 3 * L⌋₊ + 1) ^ 2 :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun s _ =>
      torusSiteDist_ball_card_le (m * L) _ _)
  have h2 : (⌊ρ + 3 * L⌋₊ : ℝ) ≤ ρ + 3 * L := Nat.floor_le hρ'
  calc ((Finset.univ.filter (NearC Cp ρ)).card : ℝ) ≤ ((Cp.card * (2 * ⌊ρ + 3 * L⌋₊ + 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = Cp.card * (2 * (⌊ρ + 3 * L⌋₊ : ℝ) + 1) ^ 2 := by push_cast; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (Nat.cast_nonneg _)

/-- Number of fine rows near a component. -/
lemma card_fineRow_near_le {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((Finset.univ.filter fun f : FineRow m L => NearC Cp ρ (fineTurn m L f.1 f.2.2)).card : ℝ) ≤
      32 * (Cp.card * (2 * ρ + 6 * L + 1) ^ 2) := by
  have h : (Finset.univ.filter fun f : FineRow m L => NearC Cp ρ (fineTurn m L f.1 f.2.2)).card ≤
      ((Finset.univ : Finset (Fin 8 × Fin 4)) ×ˢ Finset.univ.filter (NearC Cp ρ)).card := by
    refine Finset.card_le_card_of_injOn (fun f => ((f.1, f.2.1), fineTurn m L f.1 f.2.2)) ?_ ?_
    · intro f hf
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩⟩)
    · rintro ⟨g, i, x⟩ _ ⟨g', i', x'⟩ _ hff
      simp only [Prod.mk.injEq] at hff
      obtain ⟨⟨rfl, rfl⟩, h3⟩ := hff
      rw [(fineTurn_bijective m L g).1 h3]
  rw [Finset.card_product] at h
  have h2 : (Finset.univ : Finset (Fin 8 × Fin 4)).card = 32 := by simp
  rw [h2] at h
  have h3 := card_nearC_le (Cp := Cp) hρ
  calc _ ≤ ((32 * (Finset.univ.filter (NearC Cp ρ)).card : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ _ := by push_cast; linarith

/-- Number of blocks near a component. -/
lemma card_nearB_le {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((Finset.univ.filter (NearB Cp ρ)).card : ℝ) ≤ Cp.card * (2 * ρ + 6 * L + 1) ^ 2 := by
  have h : (Finset.univ.filter (NearB Cp ρ)).card ≤ (Finset.univ.filter (NearC Cp ρ)).card := by
    have hs : Finset.univ.filter (NearB Cp ρ) ⊆ (Finset.univ.filter (NearC Cp ρ)).image (blockOfFine m L) := by
      intro Y hY
      obtain ⟨x, hx, hn⟩ := (Finset.mem_filter.mp hY).2.exists
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, mem_blockSites.mp hx⟩
    exact (Finset.card_le_card hs).trans Finset.card_image_le
  exact (by exact_mod_cast h : _ ≤ ((Finset.univ.filter (NearC Cp ρ)).card : ℝ)).trans (card_nearC_le hρ)

/-- Number of coarse rows near a component. -/
lemma card_coarseRow_near_le {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((Finset.univ.filter fun E : CoarseRow m => NearB Cp ρ (coarseTurn m E.1 E.2.2)).card : ℝ) ≤
      32 * (Cp.card * (2 * ρ + 6 * L + 1) ^ 2) := by
  have h : (Finset.univ.filter fun E : CoarseRow m => NearB Cp ρ (coarseTurn m E.1 E.2.2)).card ≤
      ((Finset.univ : Finset (Fin 8 × Fin 4)) ×ˢ Finset.univ.filter (NearB Cp ρ)).card := by
    refine Finset.card_le_card_of_injOn (fun f => ((f.1, f.2.1), coarseTurn m f.1 f.2.2)) ?_ ?_
    · intro f hf
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩⟩)
    · rintro ⟨g, i, x⟩ _ ⟨g', i', x'⟩ _ hff
      simp only [Prod.mk.injEq] at hff
      obtain ⟨⟨rfl, rfl⟩, h3⟩ := hff
      rw [(coarseTurn_bijective m g).1 h3]
  rw [Finset.card_product] at h
  have h2 : (Finset.univ : Finset (Fin 8 × Fin 4)).card = 32 := by simp
  rw [h2] at h
  have h3 := card_nearB_le (Cp := Cp) hρ
  calc _ ≤ ((32 * (Finset.univ.filter (NearB Cp ρ)).card : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ _ := by push_cast; linarith

/-- Number of observation rows near a component. -/
lemma card_obsRow_near_le {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((Finset.univ.filter fun o : ObsRow m => NearB Cp ρ (coarseTurn m o.1 o.2)).card : ℝ) ≤
      8 * (Cp.card * (2 * ρ + 6 * L + 1) ^ 2) := by
  have h : (Finset.univ.filter fun o : ObsRow m => NearB Cp ρ (coarseTurn m o.1 o.2)).card ≤
      ((Finset.univ : Finset (Fin 8)) ×ˢ Finset.univ.filter (NearB Cp ρ)).card := by
    refine Finset.card_le_card_of_injOn (fun f => (f.1, coarseTurn m f.1 f.2)) ?_ ?_
    · intro f hf
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩⟩)
    · rintro ⟨g, x⟩ _ ⟨g', x'⟩ _ hff
      simp only [Prod.mk.injEq] at hff
      obtain ⟨rfl, h3⟩ := hff
      rw [(coarseTurn_bijective m g).1 h3]
  rw [Finset.card_product] at h
  have h2 : (Finset.univ : Finset (Fin 8)).card = 8 := by simp
  rw [h2] at h
  have h3 := card_nearB_le (Cp := Cp) hρ
  calc _ ≤ ((8 * (Finset.univ.filter (NearB Cp ρ)).card : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ _ := by push_cast; linarith

end Near

/-- The sector tests around `Cp`, and the relations between the scales that hold for large `H`. The range `r`
of the numerical kernels is a small fraction of `R`. -/
structure ReserveCtx {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]
    (W t τ R r : ℝ) (V : TorusConfig M m) (q : TorusConfig M (m * L)) (tag : TorusSite m → Fin L × Fin L)
    (Cp : Finset (Seed m L)) : Prop where
  hL : 6 ≤ L
  weights : ∀ p, 𝒮.spec.b_wt p = smoothL5BumpWeight L p
  cut : ∀ d : ℝ, 𝒮.cut d ↔ d ≤ r
  r_nonneg : 0 ≤ r
  r_le : 1000 * r ≤ R
  L_le : 1000 * (L : ℝ) ≤ R
  L_le_r : (L : ℝ) ≤ r
  t_pos : 0 < t
  t_le_one : t ≤ 1
  tau_ge : t ≤ 2 * τ
  tau_le : τ ≤ 8 * t
  tail_le : 𝒮.tailB r ≤ t
  diam_le : 2 * Real.sqrt M.repDim ≤ t / 2 * Real.exp (R / (1000 * L) / maskLen 𝒮.fam)
  tests : 𝒮.SectorTests m W t τ R V q tag Cp

namespace ReserveCtx

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} {𝒮 : StepModel M L σ} {m : ℕ} [NeZero m]
  {W t τ R r : ℝ} {V : TorusConfig M m} {q : TorusConfig M (m * L)} {tag : TorusSite m → Fin L × Fin L}
  {Cp : Finset (Seed m L)} (C : ReserveCtx 𝒮 m W t τ R r V q tag Cp)

include C

lemma one_le_L : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le

lemma R_ge : 6000 ≤ R := by
  have h1 : (6 : ℝ) ≤ L := by exact_mod_cast C.hL
  linarith [C.L_le]

lemma tau_pos : 0 < τ := by linarith [C.t_pos, C.tau_ge]

lemma cut_one : ∀ d : ℝ, d ≤ 1 → 𝒮.cut d := fun d hd =>
  (C.cut d).mpr (hd.trans (C.one_le_L.trans C.L_le_r))

lemma cut_L : ∀ d : ℝ, d ≤ L → 𝒮.cut d := fun d hd => (C.cut d).mpr (hd.trans C.L_le_r)

/-- A bond of the input near the component is a seed if its chord exceeds `t / 2`. -/
lemma long_mem {b : TorusBond (m * L)} (hb : NearC Cp (14 * R) b.1)
    (h : t / 2 < torusBondChord M (m * L) q b) : (.inl b : Seed m L) ∈ Cp := by
  by_contra hc
  obtain ⟨s, hs, z, hz, hd⟩ := nearC_iff.mp hb
  exact absurd (C.tests.2.2.2 (.inl b) hc ⟨s, hs, b.1, by simp [seedSites, bondEnd1], z, hz, hd⟩)
    (not_le.mpr h)

/-- A bond of the output near the component is a seed if its chord exceeds the threshold. -/
lemma long_out_mem {b : TorusBond m} (hb : NearB Cp (14 * R) b.1)
    (h : τ < torusBondChord M m V b) : (.inr (.inr b) : Seed m L) ∈ Cp := by
  by_contra hc
  obtain ⟨s, hs, x, hx, z, hz, hd⟩ := hb
  exact absurd (C.tests.2.2.2 (.inr (.inr b)) hc
    ⟨s, hs, x, by simp only [seedSites, Finset.mem_union]; exact Or.inl hx, z, hz, hd⟩) (not_le.mpr h)

lemma obs_le {Y : TorusSite m} (hb : NearB Cp (14 * R) Y)
    (hY : (.inr (.inl Y) : Seed m L) ∉ Cp) : M.chordDist (V Y) (𝒮.obsCenter m q tag Y) ≤ 2 * W * t :=
  C.tests.2.2.2 (.inr (.inl Y)) hY hb

lemma diam_le' {d : ℝ} (hd : R / (1000 * L) ≤ d) :
    2 * Real.sqrt M.repDim ≤ t / 2 * Real.exp (d / maskLen 𝒮.fam) := by
  refine C.diam_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith [C.t_pos]))
  exact div_le_div_of_nonneg_right hd (by unfold maskLen; have := 𝒮.fam.hm_op; positivity)

/-- The witness of a failed mask is close: chords are at most the diameter of the group. -/
lemma mask_witness_near {n : ℕ} [NeZero n] {s : ℝ} (hs : t / 2 ≤ s) (q' : TorusConfig M n) {e f : TorusBond n}
    (h : s * Real.exp ((symmBondDist n e f : ℝ) / maskLen 𝒮.fam) < torusBondChord M n q' f) :
    (symmBondDist n e f : ℝ) < R / (1000 * L) := by
  by_contra hc
  have h1 := C.diam_le' (not_lt.mp hc)
  have h2 : torusBondChord M n q' f ≤ 2 * Real.sqrt M.repDim := chordDist_le_two_sqrt_repDim M _ _
  have h3 := mul_le_mul_of_nonneg_right hs
    (Real.exp_pos ((symmBondDist n e f : ℝ) / maskLen 𝒮.fam)).le
  linarith

lemma R_div_le : R / (1000 * L) ≤ R / 1000 := by
  have h1 := C.one_le_L
  have h2 := C.R_ge
  exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)

/-- The common bound of the clipped stack. -/
lemma zeta_le (E : CoarseRow m) : fnorm (𝒮.zeta m τ V E) ≤ 9 * opC 𝒮.fam * t := by
  have h1 := 𝒮.fnorm_zeta_le m C.cut C.tau_pos.le V E
  have h2 := opC_pos 𝒮.fam
  have h3 : opC 𝒮.fam * (τ + 𝒮.tailB r) ≤ opC 𝒮.fam * (9 * t) :=
    mul_le_mul_of_nonneg_left (by linarith [C.tau_le, C.tail_le]) h2.le
  linarith

lemma nu_le (f : FineRow m L) : fnorm (𝒮.nuOf m (𝒮.zeta m τ V) f) ≤ 9 * opC 𝒮.fam ^ 2 / L * t := by
  have h2 := opC_pos 𝒮.fam
  have h1 := 𝒮.fnorm_nuOf_le m (𝒮.zeta m τ V) (B := 9 * opC 𝒮.fam * t) C.zeta_le
    (by have := C.t_pos; positivity) f
  refine h1.trans (le_of_eq ?_)
  ring

lemma w_le (o : ObsRow m) : fnorm (𝒮.wOf m (𝒮.zeta m τ V) o) ≤ 9 * opC 𝒮.fam ^ 2 * t := by
  have h2 := opC_pos 𝒮.fam
  have h1 := 𝒮.fnorm_wOf_le m (𝒮.zeta m τ V) (B := 9 * opC 𝒮.fam * t) C.zeta_le
    (by have := C.t_pos; positivity) o
  refine h1.trans (le_of_eq ?_)
  ring

end ReserveCtx

/-- Two sites are close if they are ends of bonds that are close in the mask distance. -/
lemma torusL1Dist_le_symmBondDist (n : ℕ) [NeZero n] (e f : TorusBond n) :
    torusL1Dist n e.1 f.1 ≤ symmBondDist n e f + 1 := by
  rw [torusL1Dist_eq_cast]
  have h : torusSiteDist n e.1 f.1 ≤ symmBondDist n e f + 1 := by
    unfold symmBondDist
    split_ifs with hef
    · subst hef; rw [torusSiteDist_self]; exact Nat.zero_le _
    · have h1 := torusSiteDist_bondEnds_le_one n e
      have h2 := torusSiteDist_bondEnds_le_one n f
      have h2' : torusSiteDist n (bondEnd2 f) (bondEnd1 f) ≤ 1 := by rwa [torusSiteDist_symm]
      have t1 := torusSiteDist_triangle n (bondEnd1 e) (bondEnd2 f) (bondEnd1 f)
      have t2 := torusSiteDist_triangle n (bondEnd1 e) (bondEnd2 e) (bondEnd1 f)
      have t3 := torusSiteDist_triangle n (bondEnd1 e) (bondEnd2 e) (bondEnd2 f)
      change torusSiteDist n (bondEnd1 e) (bondEnd1 f) ≤ _
      unfold endpointMinDist
      omega
  exact_mod_cast h

lemma endpointMinDist_le_symm (n : ℕ) (e f : TorusBond n) : endpointMinDist n f e ≤ symmBondDist n e f := by
  unfold symmBondDist
  split_ifs with hef
  · subst hef; rw [endpointMinDist_self]
  · rw [endpointMinDist_symm]; exact Nat.le_succ _

/-! ### Turned bonds, and sums over an injection -/

/-- Image of a fine bond under a turn about the center of a block. -/
def fBond (m L : ℕ) (g : Fin 8) (e : TorusBond (m * L)) : TorusBond (m * L) :=
  bondTurn (((L - 1 : ℕ) : ZMod (m * L))) g e

/-- Image of a coarse bond under a turn. -/
def cBond (m : ℕ) (g : Fin 8) (e : TorusBond m) : TorusBond m := bondTurn 0 g e

section Bond

variable {m L : ℕ} [NeZero m] [NeZero L]

lemma fBond_chord (M : PCMGroupRep) (g : Fin 8) (q : TorusConfig M (m * L)) (e : TorusBond (m * L)) :
    torusBondChord M (m * L) q (fBond m L g e) =
      torusBondChord M (m * L) (fun y => q (fineTurn m L g y)) e := bondTurn_chord M (m * L) _ g q e

lemma cBond_chord (M : PCMGroupRep) (g : Fin 8) (V : TorusConfig M m) (e : TorusBond m) :
    torusBondChord M m V (cBond m g e) =
      torusBondChord M m (fun y => V (coarseTurn m g y)) e := bondTurn_chord M m _ g V e

lemma fBond_dist (g : Fin 8) (e : TorusBond (m * L)) :
    torusL1Dist (m * L) (fineTurn m L g e.1) (fBond m L g e).1 ≤ 1 := bondTurn_dist (m * L) _ g e

lemma cBond_dist (g : Fin 8) (e : TorusBond m) :
    torusL1Dist m (coarseTurn m g e.1) (cBond m g e).1 ≤ 1 := bondTurn_dist m _ g e

lemma fBond_injective (g : Fin 8) : Function.Injective (fBond m L g) := bondTurn_injective _ g

lemma cBond_injective (g : Fin 8) : Function.Injective (cBond m g) := bondTurn_injective _ g

lemma fBond_zero (e : TorusBond (m * L)) : fBond m L 0 e = e := bondTurn_zero _ e

lemma cBond_zero (e : TorusBond m) : cBond m 0 e = e := bondTurn_zero _ e

end Bond

lemma sum_comp_injective_le {ι κ : Type*} [Fintype ι] [Fintype κ] {φ : ι → κ} (hφ : Function.Injective φ)
    {F : κ → ℝ} (hF : ∀ k, 0 ≤ F k) : ∑ i, F (φ i) ≤ ∑ k, F k := by
  rw [← Finset.sum_image (s := Finset.univ) (g := φ) (f := F) fun a _ b _ h => hφ h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hF k

end PCMMassGap
