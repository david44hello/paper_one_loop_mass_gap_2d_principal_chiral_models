-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactLink30B
import Mathlib

/-!
# Section 3, the gas of one step: shape of the supports

The complete support of an atom with a nonzero value is connected and has a record of its load
(`exa_atom_shape`). In a connected family the supports meet, so their records and their chains join
(`exa_fam_shape`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- A set of coarse sites with steps of length at most `2 R'` that is covered by `s` linked balls. -/
def exa_RawOk (𝒟 : GasData M σ) (A : Finset (TorusSite m)) (s : ℕ) : Prop :=
  A.Nonempty ∧ exa_Link (2 * 𝒟.R') A ∧ ∃ N : Finset (TorusSite m), N.card ≤ s ∧
    (∀ a ∈ A, ∃ w ∈ N, torusSiteDist m w a ≤ 7 * 𝒟.R') ∧ exa_Link (16 * 𝒟.R') N

section Scales

variable (hsc : exa_Scales 𝒟)
include hsc

lemma exa_R'_big : 180 ≤ 𝒟.R' := by
  have h1 := hsc.budget; have h2 := hsc.e_pos; omega

lemma exa_L_big (hRR : 𝒟.R' ≤ 𝒟.R) : 32 ≤ 𝒟.L := by
  have h1 := hsc.budget
  have h2 := hsc.e_pos
  have h3 := hsc.step
  by_contra h4
  push Not at h4
  have h5 : exa_e 𝒟 * 𝒟.L ≤ exa_e 𝒟 * 32 := Nat.mul_le_mul_left _ h4.le
  omega

lemma exa_e_R' : exa_e 𝒟 ≤ 𝒟.R' := by have h1 := hsc.budget; omega

/-- Sites near one of them. -/
lemma exa_rawOk_ball {A : Finset (TorusSite m)} {c : TorusSite m} (hc : c ∈ A) (h : ∀ y ∈ A, torusSiteDist m c y ≤ 2)
    {s : ℕ} (hs : 1 ≤ s) : exa_RawOk 𝒟 A s := by
  have hR := exa_R'_big hsc
  refine ⟨⟨c, hc⟩, exa_link_ball hc fun y hy => (h y hy).trans (by omega), {c}, by simpa using hs,
    fun a ha => ⟨c, Finset.mem_singleton_self _, (h a ha).trans (by omega)⟩, ?_⟩
  exact exa_link_ball (Finset.mem_singleton_self c) fun y hy => by
    rw [Finset.mem_singleton.1 hy, torusSiteDist_self]; exact Nat.zero_le _

/-- Stars of coordinate paths. -/
lemma exa_rawOk_star (x₀ : TorusSite m) (J : Finset (TorusSite m)) {s : ℕ} (hs : 𝒟.starLoad m x₀ J ≤ s) :
    exa_RawOk 𝒟 (insert x₀ (J.biUnion (boxPath m x₀))) s := by
  have hR := exa_R'_big hsc
  set A := insert x₀ (J.biUnion (boxPath m x₀)) with hA
  have hl : exa_Link 1 A := by
    refine exa_link_of x₀ fun c hc => ?_
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact Relation.ReflTransGen.refl
    · obtain ⟨y, hy, hcy⟩ := Finset.mem_biUnion.1 hc
      have hsub : ∀ z ∈ boxPath m x₀ y, z ∈ A := fun z hz =>
        Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨y, hy, hz⟩)
      exact Relation.ReflTransGen.mono (fun u v huv => ⟨hsub u huv.1, hsub v huv.2.1, huv.2.2.le⟩) _ _
        (exa_box_link x₀ y c hcy)
  obtain ⟨N, hNA, hcov, hsep⟩ := exa_max_net A (4 * 𝒟.R')
  refine ⟨Finset.insert_nonempty _ _, hl.mono (by omega), N, le_trans ?_ hs, fun a ha => ?_,
    exa_link_net hNA hl hcov (by omega)⟩
  · have h1 : N ⊆ {x₀} ∪ J.biUnion fun y => N.filter fun c => c ∈ boxPath m x₀ y := by
      intro c hc
      rcases Finset.mem_insert.1 (hNA hc) with rfl | h2
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · obtain ⟨y, hy, hcy⟩ := Finset.mem_biUnion.1 h2
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_filter.2 ⟨hc, hcy⟩⟩)
    refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_singleton]
    unfold GasData.starLoad
    refine Nat.add_le_add_left (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun y _ => ?_)) 1
    refine (exa_box_sep (q := 2 * 𝒟.R') (by omega) fun u hu v hv huv => ?_).trans ?_
    · have := hsep u hu v hv huv; omega
    · have : torusSiteDist m x₀ y / (2 * 𝒟.R') ≤ torusSiteDist m x₀ y / 𝒟.R' :=
        Nat.div_le_div_left (by omega) (by omega)
      omega
  · obtain ⟨w, hw, hd⟩ := hcov a ha
    exact ⟨w, hw, by omega⟩

omit hsc in
lemma exa_link_image {n : ℕ} [NeZero n] {r r' : ℕ} {U : Finset (TorusSite n)} (hU : exa_Link r U)
    (f : TorusSite n → TorusSite m) (hf : ∀ a b, torusSiteDist n a b ≤ r → torusSiteDist m (f a) (f b) ≤ r') :
    exa_Link r' (U.image f) := by
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
  exact Relation.ReflTransGen.lift f (fun u v huv => ⟨Finset.mem_image_of_mem _ huv.1,
    Finset.mem_image_of_mem _ huv.2.1, hf _ _ huv.2.2⟩) _ _ (hU a ha b hb)

/-- Blocks of a chain of fine sites. -/
lemma exa_rawOk_chain {J : Finset (TorusSite (m * 𝒟.L))} (hJ : 𝒟.hopConn m J) {s : ℕ} (hs : J.card ≤ s) :
    exa_RawOk 𝒟 (J.image (blockOfFine m 𝒟.L)) s := by
  have hR := exa_R'_big hsc
  have he := exa_e_R' hsc
  have hl : exa_Link (exa_e 𝒟) (J.image (blockOfFine m 𝒟.L)) :=
    exa_link_image (r := 2 * 𝒟.R) hJ.2 _ fun a b hab => hsc.fine (by omega)
  refine ⟨hJ.1.image _, hl.mono (by omega), _, Finset.card_image_le.trans hs, fun a ha => ⟨a, ha, ?_⟩, hl.mono (by omega)⟩
  rw [torusSiteDist_self]; exact Nat.zero_le _

/-- Blocks of the sites of a label. -/
lemma exa_rawOk_label (hRR : 𝒟.R' ≤ 𝒟.R) (hR2 : 𝒟.R ≤ 2 * 𝒟.R') {U : Finset (TorusSite (m * 𝒟.L))} {k s : ℕ}
    (hne : U.Nonempty) (hl : exa_Link (16 * 𝒟.R) U) (hU : TorusRecord (m * 𝒟.L) 𝒟.R U k) (hs : 𝒟.projLoad k ≤ s) :
    exa_RawOk 𝒟 (U.image (blockOfFine m 𝒟.L)) s := by
  have hR := exa_R'_big hsc
  have he := exa_e_R' hsc
  have hL := exa_L_big hsc hRR
  have hLpos : 0 < 𝒟.L := by omega
  obtain ⟨Z, h1, h2, h3⟩ := hU
  obtain ⟨N, hNZ, hcov, hcard⟩ := hit_net (ρ := 𝒟.R * 𝒟.L) h1 h3
  have hlN : exa_Link (4 * (𝒟.R * 𝒟.L) + 16 * 𝒟.R) N := exa_link_net hNZ h3 hcov (by omega)
  refine ⟨hne.image _, (exa_link_image hl _ fun a b hab => hsc.fine (by omega)).mono (by omega),
    N.image (blockOfFine m 𝒟.L), Finset.card_image_le.trans (le_trans ?_ hs), fun a ha => ?_,
    exa_link_image hlN _ fun a b hab => ?_⟩
  · unfold GasData.projLoad
    rcases hcard with h | h
    · omega
    · have h4 : N.card * 𝒟.L ≤ 16 * k := by
        have h5 : 𝒟.R * (N.card * 𝒟.L) ≤ 𝒟.R * (16 * k) := by nlinarith
        exact Nat.le_of_mul_le_mul_left h5 (by omega)
      have h6 := Nat.lt_mul_div_succ k hLpos
      have h7 : N.card * 𝒟.L < (16 * (k / 𝒟.L) + 16) * 𝒟.L := by nlinarith
      have h8 := Nat.lt_of_mul_lt_mul_right h7
      omega
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨z, hz, hxz⟩ := h2 x hx
    obtain ⟨w, hw, hwz⟩ := hcov z hz
    refine ⟨_, Finset.mem_image_of_mem _ hw, ?_⟩
    have t1 := torusSiteDist_triangle (m * 𝒟.L) w z x
    rw [torusSiteDist_symm (m * 𝒟.L) z x] at t1
    have t4 := hit_block_dist w x
    have t7 : torusSiteDist (m * 𝒟.L) w x / 𝒟.L ≤ 2 * 𝒟.R + 𝒟.R / 4 + 1 := by
      refine Nat.div_le_of_le_mul ((show _ ≤ 2 * (𝒟.R * 𝒟.L) + 8 * 𝒟.R by omega).trans ?_)
      have h6 : 32 * (𝒟.R / 4 + 1) ≤ 𝒟.L * (𝒟.R / 4 + 1) := Nat.mul_le_mul_right _ hL
      have h7 : 𝒟.L * (2 * 𝒟.R + 𝒟.R / 4 + 1) = 2 * (𝒟.R * 𝒟.L) + 𝒟.L * (𝒟.R / 4 + 1) := by ring
      rw [h7]; omega
    omega
  · have t4 := hit_block_dist a b
    have t7 : torusSiteDist (m * 𝒟.L) a b / 𝒟.L ≤ 4 * 𝒟.R + 𝒟.R := by
      refine Nat.div_le_of_le_mul (hab.trans ?_)
      have h6 : 32 * 𝒟.R ≤ 𝒟.L * 𝒟.R := Nat.mul_le_mul_right _ hL
      have h7 : 𝒟.L * (4 * 𝒟.R + 𝒟.R) = 4 * (𝒟.R * 𝒟.L) + 𝒟.L * 𝒟.R := by ring
      rw [h7]; omega
    omega

end Scales

/-! ### 1. Chains in the supports of the labels -/

lemma exa_place_near {n : ℕ} [NeZero n] (x : TorusSite n) (a b : LatticeSite) :
    torusSiteDist n (x + projTorus n a) (x + projTorus n b) ≤ latDistNat a b := torusSiteDist_proj_le x a b

/-- The placement of a connected lattice set. -/
lemma exa_link_lat {n : ℕ} [NeZero n] (x : TorusSite n) {A : Finset LatticeSite} (hA : LatConnected A) :
    exa_Link 1 (A.image fun z => x + projTorus n z) := by
  refine exa_link_of (x + projTorus n (0, 0)) fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
  refine Relation.ReflTransGen.lift (fun z => x + projTorus n z) (fun u v huv => ⟨Finset.mem_image_of_mem _ huv.1,
    Finset.mem_image_of_mem _ huv.2.1, ?_⟩) _ _ (hA z hz)
  refine (exa_place_near x u v).trans ((latDistNat_le_iff u v 1).1 ?_)
  exact_mod_cast huv.2.2.le

/-- The placement of the sites that a covering label reads. -/
lemma exa_link_covRead {n : ℕ} [NeZero n] (x : TorusSite n) {X : Finset LatticeSite} {k : ℕ}
    (hX : LatRecord 𝒟.R X k) (g : Fin 8) :
    exa_Link (16 * 𝒟.R) ((exa_covRead 𝒟 X k g).image fun z => x + projTorus n z) := by
  have h := hX.image_squareSym g
  have hspec := h.choose_spec
  set Z := h.choose with hZ
  have hJ : joinLat 𝒟.R (X.image (squareSym g)) k =
      Z.biUnion fun z => (latticeBall (8 * 𝒟.R)).image fun w => z + w := by
    unfold joinLat; rw [dite_eq_left h]
  set B := X.image (squareSym g) ∪ joinLat 𝒟.R (X.image (squareSym g)) k with hB
  have hZB : ∀ z ∈ Z, z ∈ B := fun z hz => by
    refine Finset.mem_union_right _ ?_
    rw [hJ]
    refine Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_image.2 ⟨0, ?_, add_zero z⟩⟩
    rw [mem_latticeBall_iff]; simp
  have hBZ : ∀ b ∈ B, ∃ z ∈ Z, latDistNat b z ≤ 8 * 𝒟.R := fun b hb => by
    rcases Finset.mem_union.1 hb with hb | hb
    · obtain ⟨z, hz, hd⟩ := hspec.2.1 b hb
      exact ⟨z, hz, (latDistNat_le_iff b z _).1 hd⟩
    · rw [hJ] at hb
      obtain ⟨z, hz, hb⟩ := Finset.mem_biUnion.1 hb
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hb
      refine ⟨z, hz, (latDistNat_le_iff _ z _).1 ?_⟩
      have := (mem_latticeBall_iff _ _).1 hw
      simpa using this
  have hcov : exa_covRead 𝒟 X k g = B.image (squareSym (squareSymInv g)) := by
    rw [hB, Finset.image_union, Finset.image_image]
    have h3 : X.image (squareSym (squareSymInv g) ∘ squareSym g) = X := by
      rw [show squareSym (squareSymInv g) ∘ squareSym g = id from funext (squareSym_inv_left g), Finset.image_id]
    rw [h3]; rfl
  rw [hcov, Finset.image_image]
  set f : LatticeSite → TorusSite n := (fun z => x + projTorus n z) ∘ squareSym (squareSymInv g) with hf
  have hfd : ∀ a b, torusSiteDist n (f a) (f b) ≤ latDistNat a b := fun a b => by
    refine (exa_place_near x _ _).trans (le_of_eq ?_)
    have h1 := squareSym_dist (squareSymInv g) a b
    rw [← latDistNat_cast, ← latDistNat_cast] at h1
    exact_mod_cast h1
  have hstep : ∀ a ∈ B, ∀ b ∈ B, latDistNat a b ≤ 16 * 𝒟.R → Relation.ReflTransGen
      (fun u v => u ∈ B.image f ∧ v ∈ B.image f ∧ torusSiteDist n u v ≤ 16 * 𝒟.R) (f a) (f b) :=
    fun a ha b hb hab => Relation.ReflTransGen.single ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb,
      (hfd a b).trans hab⟩
  intro u hu v hv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨y, hy, hay⟩ := hBZ a ha
  obtain ⟨z, hz, hbz⟩ := hBZ b hb
  refine ((hstep a ha y (hZB y hy) (by omega)).trans ?_).trans (hstep z (hZB z hz) b hb (by rw [latDistNat_symm]; omega))
  exact Relation.ReflTransGen.lift f (fun c d hcd => ⟨Finset.mem_image_of_mem _ (hZB c hcd.1),
    Finset.mem_image_of_mem _ (hZB d hcd.2.1), (hfd c d).trans ((latDistNat_le_iff c d _).1 hcd.2.2)⟩) _ _
    (hspec.2.2 y hy z hz)

/-- The sites that a winding covering label reads. -/
lemma exa_link_joinTor {n R : ℕ} [NeZero n] {X : Finset (TorusSite n)} {k : ℕ} (hX : TorusRecord n R X k) :
    exa_Link (16 * R) (X ∪ joinTor n R X k) ∧ TorusRecord n R (X ∪ joinTor n R X k) k := by
  have hspec := hX.choose_spec
  set Z := hX.choose with hZ
  have hJ : joinTor n R X k = Z.biUnion fun z => Finset.univ.filter fun w => torusSiteDist n z w ≤ 8 * R := by
    unfold joinTor; rw [dite_eq_left hX]
  set B := X ∪ joinTor n R X k with hB
  have hZB : ∀ z ∈ Z, z ∈ B := fun z hz => by
    refine Finset.mem_union_right _ ?_
    rw [hJ]
    exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [torusSiteDist_self]; exact Nat.zero_le _⟩⟩
  have hBZ : ∀ b ∈ B, ∃ z ∈ Z, torusSiteDist n b z ≤ 8 * R := fun b hb => by
    rcases Finset.mem_union.1 hb with hb | hb
    · exact hspec.2.1 b hb
    · rw [hJ] at hb
      obtain ⟨z, hz, hb⟩ := Finset.mem_biUnion.1 hb
      exact ⟨z, hz, by rw [torusSiteDist_symm]; exact (Finset.mem_filter.1 hb).2⟩
  refine ⟨?_, Z, hspec.1, hBZ, hspec.2.2⟩
  intro a ha b hb
  obtain ⟨y, hy, hay⟩ := hBZ a ha
  obtain ⟨z, hz, hbz⟩ := hBZ b hb
  refine Relation.ReflTransGen.head ⟨ha, hZB y hy, by omega⟩ (Relation.ReflTransGen.tail ?_
    ⟨hZB z hz, hb, by rw [torusSiteDist_symm]; omega⟩)
  exact Relation.ReflTransGen.mono (fun c d hcd => ⟨hZB c hcd.1, hZB d hcd.2.1, hcd.2.2⟩) _ _ (hspec.2.2 y hy z hz)

/-! ### 2. Atoms -/

/-- Quadratic and determinant letters of sets that are not joined by steps of length `2 R` vanish. -/
def exa_Hop (𝒟 : GasData M σ) (m : ℕ) [NeZero m] : Prop :=
  ∀ J, ¬𝒟.hopConn m J → (∀ Pt Z, 𝒟.quadAt m Pt Z J = 0) ∧ ∀ Pt, 𝒟.detAt m Pt J = 0

lemma exa_bond_block (hsc : exa_Scales 𝒟) (e : TorusBond (m * 𝒟.L)) :
    torusSiteDist m (blockOfFine m 𝒟.L (bondEnd1 e)) (blockOfFine m 𝒟.L (bondEnd2 e)) ≤ 2 := by
  have h1 := hit_block_dist (bondEnd1 e) (bondEnd2 e)
  have h2 := torusSiteDist_bondEnds_le_one (m * 𝒟.L) e
  have h3 : torusSiteDist (m * 𝒟.L) (bondEnd1 e) (bondEnd2 e) / 𝒟.L = 0 :=
    Nat.div_eq_of_lt (by have := hsc.L_ge; omega)
  omega

lemma exa_rawOk_seed (hsc : exa_Scales 𝒟) (s₀ : Seed m 𝒟.L) :
    exa_RawOk 𝒟 ((seedSites m 𝒟.L s₀).image (blockOfFine m 𝒟.L)) 1 := by
  rcases s₀ with e | Y | e
  · refine exa_rawOk_ball hsc (c := blockOfFine m 𝒟.L (bondEnd1 e))
      (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)) (fun y hy => ?_) le_rfl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [torusSiteDist_self]; exact Nat.zero_le _
    · rw [Finset.mem_singleton.1 hx]; exact exa_bond_block hsc e
  · refine exa_rawOk_ball hsc (c := Y) (Finset.mem_image.2 ⟨blockCorner m 𝒟.L Y,
      exa_Sim.exa_mem_block.2 (vac_blockOf_corner Y), vac_blockOf_corner Y⟩) (fun y hy => ?_) le_rfl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [exa_Sim.exa_mem_block.1 hx, torusSiteDist_self]; exact Nat.zero_le _
  · refine exa_rawOk_ball hsc (c := bondEnd1 e) (Finset.mem_image.2 ⟨blockCorner m 𝒟.L (bondEnd1 e),
      exa_Sim.exa_mem_outSeed.2 (by rw [vac_blockOf_corner]; exact Finset.mem_insert_self _ _),
      vac_blockOf_corner _⟩) (fun y hy => ?_) le_rfl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rcases Finset.mem_insert.1 (exa_Sim.exa_mem_outSeed.1 hx) with h1 | h1
    · rw [h1, torusSiteDist_self]; exact Nat.zero_le _
    · rw [Finset.mem_singleton.1 h1]
      exact (torusSiteDist_bondEnds_le_one m e).trans (by norm_num)

variable (hD : exa_Reg 𝒟) (hm : 𝒟.Period m) (hop : exa_Hop 𝒟 m)
include hD hm hop

/-- **Shape of an atom with a nonzero value.** -/
theorem exa_atom_shape {α : Atom m 𝒟.L} {τ : ℝ} {P : Finset (Seed m 𝒟.L)} {V : TorusConfig M m}
    {u : TorusConfig M (m * 𝒟.L)} {tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L} {Z : GasData.Field M m 𝒟.L}
    (hv : 𝒟.atomVal m τ P V u tag Z α ≠ 0) : exa_RawOk 𝒟 (𝒟.raw m α) (𝒟.baseLoad m α) := by
  have hsc := hD.sc
  have hper := hD.period m hm
  have one : ∀ Y : TorusSite m, exa_RawOk 𝒟 {Y} 1 := fun Y =>
    exa_rawOk_ball hsc (Finset.mem_singleton_self Y) (fun y hy => by
      rw [Finset.mem_singleton.1 hy, torusSiteDist_self]; exact Nat.zero_le _) le_rfl
  cases α with
  | seed s₀ => exact exa_rawOk_seed hsc s₀
  | vac i => exact one _
  | defect E => exact one _
  | inTail f J far =>
    have h1 := exa_rawOk_star hsc (blockOfFine m 𝒟.L (fineTurn m 𝒟.L f.1 f.2.2)) (J.image (blockOfFine m 𝒟.L))
      (s := 𝒟.baseLoad m (.inTail f J far)) (Nat.le_add_right _ _)
    rw [Finset.image_biUnion] at h1
    exact h1
  | outTail E J far =>
    exact exa_rawOk_star hsc (coarseTurn m E.1 E.2.2) J (s := 𝒟.baseLoad m (.outTail E J far)) (Nat.le_add_right _ _)
  | theta x => exact one _
  | oldB x X k =>
    have h2 : 𝒟.S.err.bulk X.1 k ≠ 0 := fun h2 => hv (by
      simp only [GasData.atomVal, h2, Pi.zero_apply, mul_zero, ite_self, neg_zero, Real.exp_zero, sub_self])
    obtain ⟨-, h3, h4, h5⟩ := hD.cls.err_reg.bulk_shape _ _ h2
    have h6 := exa_rawOk_label hsc hD.R'_le hD.R_le (U := X.1.image fun z => x + projTorus (m * 𝒟.L) z)
      (Finset.Nonempty.image ⟨_, h3⟩ _) ((exa_link_lat x h4).mono (by have := exa_R'_big hsc; have := hD.R'_le; omega))
      (h5.image_torus x) (s := 𝒟.projLoad k) le_rfl
    rw [Finset.image_image] at h6
    exact h6
  | oldW x X =>
    have h1 : ∃ k, 𝒟.S.err.wind (m * 𝒟.L) x X k ≠ 0 := by
      by_contra h2; push Not at h2
      exact hv (by simp only [GasData.atomVal, h2, Pi.zero_apply, tsum_zero, mul_zero, neg_zero, Real.exp_zero,
        sub_self])
    have h2 : 𝒟.S.err.wind (m * 𝒟.L) x X (sInf {s : ℕ | 𝒟.S.err.wind (m * 𝒟.L) x X s ≠ 0}) ≠ 0 :=
      Nat.sInf_mem (s := {s : ℕ | 𝒟.S.err.wind (m * 𝒟.L) x X s ≠ 0}) h1
    obtain ⟨-, -, h3, h4, h5⟩ := hD.cls.err_reg.wind_shape _ hper _ _ _ h2
    refine exa_rawOk_label hsc hD.R'_le hD.R_le (U := X) ⟨x, h3⟩ ?_ h5 le_rfl
    refine exa_link_of x fun y hy => Relation.ReflTransGen.mono (fun a b hab => ⟨hab.1, hab.2.1, ?_⟩) _ _ (h4 y hy)
    have := exa_R'_big hsc; have := hD.R'_le; have := hab.2.2; omega
  | lin x => exact one _
  | quad J =>
    have h1 : 𝒟.hopConn m J := by
      by_contra h1
      exact hv (by simp only [GasData.atomVal, (hop J h1).1, Real.exp_zero, sub_self])
    exact exa_rawOk_chain hsc h1 (le_max_right _ _)
  | det J =>
    have h1 : 𝒟.hopConn m J := by
      by_contra h1
      exact hv (by simp only [GasData.atomVal, (hop J h1).2, Real.exp_zero, sub_self])
    exact exa_rawOk_chain hsc h1 (le_max_right _ _)
  | edge e => exact exa_rawOk_seed hsc (.inl e)
  | noise Y => exact one _
  | chart x => exact one _
  | covB x X D k g =>
    have h2 : 𝒟.S.cov.bulk X.1 D.1 k ≠ 0 := fun h2 => hv (by
      simp only [GasData.atomVal, h2, Pi.zero_apply, zero_div, ite_self, mul_zero])
    obtain ⟨-, h3, -, -, h5⟩ := hD.cls.cov_reg.bulk_shape _ _ _ h2
    have h6 := exa_rawOk_label hsc hD.R'_le hD.R_le
      (U := (exa_covRead 𝒟 X.1 k g).image fun z => x + projTorus (m * 𝒟.L) z)
      (Finset.Nonempty.image ⟨_, Finset.mem_union_left _ h3⟩ _) (exa_link_covRead x h5 g)
      ((exa_covRead_record h5 g).image_torus x) (s := 𝒟.projLoad k) le_rfl
    rw [Finset.image_image] at h6
    exact h6
  | covW X D =>
    have h1 : ∃ k, 𝒟.S.cov.wind (m * 𝒟.L) X D k ≠ 0 := by
      by_contra h2; push Not at h2
      exact hv (by simp only [GasData.atomVal, h2, Pi.zero_apply, tsum_zero, mul_zero])
    have h2 : 𝒟.S.cov.wind (m * 𝒟.L) X D (sInf {s : ℕ | 𝒟.S.cov.wind (m * 𝒟.L) X D s ≠ 0}) ≠ 0 :=
      Nat.sInf_mem (s := {s : ℕ | 𝒟.S.cov.wind (m * 𝒟.L) X D s ≠ 0}) h1
    obtain ⟨-, -, h3, -, -, h5⟩ := hD.cls.cov_reg.wind_shape _ hper _ _ _ h2
    have h6 := exa_link_joinTor h5
    exact exa_rawOk_label hsc hD.R'_le hD.R_le (h3.mono Finset.subset_union_left) h6.1 h6.2 le_rfl

omit hD hm hop in
/-- Induction over a connected family. -/
lemma exa_conn_induct {ι κ : Type*} [DecidableEq κ] {supp : ι → Finset κ} {Γ : Finset ι}
    (hc : IsSuppConnected supp Γ) (hne : Γ.Nonempty) (p : Finset ι → Prop) (h1 : ∀ α ∈ Γ, p {α})
    (h2 : ∀ C ⊆ Γ, p C → ∀ β ∈ Γ, β ∉ C → (∃ α ∈ C, ¬Disjoint (supp α) (supp β)) → p (insert β C)) : p Γ := by
  obtain ⟨α₀, hα₀⟩ := hne
  let good : Finset (Finset ι) := Γ.powerset.filter fun C => α₀ ∈ C ∧ p C
  have hg : good.Nonempty := ⟨{α₀}, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 hα₀),
    Finset.mem_singleton_self _, h1 α₀ hα₀⟩⟩
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image good Finset.card hg
  obtain ⟨hCΓ, h0C, hpC⟩ := Finset.mem_filter.1 hC
  rw [Finset.mem_powerset] at hCΓ
  have hall : ∀ β ∈ Γ, β ∈ C := by
    intro β hβ
    have h3 := hc α₀ hα₀ β hβ
    unfold InSetReach at h3
    induction h3 with
    | refl => exact h0C
    | @tail a b _ hab ih =>
      by_contra hb
      have ha := ih hab.1
      have h4 := h2 C hCΓ hpC b hab.2.1 hb ⟨a, ha, hab.2.2⟩
      have h5 := hmax (insert b C) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hab.2.1 hCΓ),
        Finset.mem_insert_of_mem h0C, h4⟩)
      rw [Finset.card_insert_of_notMem hb] at h5
      omega
  rwa [Finset.Subset.antisymm hCΓ hall] at hpC

/-- **Shape of a connected family with a nonzero weight.** -/
theorem exa_fam_shape {Γ : Finset (Atom m 𝒟.L)} {τ : ℝ} {V : TorusConfig M m} (hne : 𝒟.phi m τ Γ V ≠ 0)
    (hc : IsSuppConnected (𝒟.supp m) Γ) (hΓ : Γ.Nonempty) :
    TorusRecord m 𝒟.R' (𝒟.hull m Γ) (𝒟.loadOf m Γ) ∧ (∀ O ∈ 𝒟.hull m Γ, TorusConnected m O (𝒟.hull m Γ)) ∧
      (𝒟.hull m Γ).Nonempty ∧ 1 ≤ 𝒟.loadOf m Γ := by
  have hone : ∀ α ∈ Γ, TorusRecord m 𝒟.R' (𝒟.supp m α) (𝒟.load m α) ∧
      (∀ O ∈ 𝒟.supp m α, TorusConnected m O (𝒟.supp m α)) ∧ (𝒟.supp m α).Nonempty ∧ 1 ≤ 𝒟.load m α := by
    intro α hα
    obtain ⟨u, tag, Z, hv⟩ := exa_phi_val hD hne hα
    obtain ⟨⟨a, ha⟩, h1, N, h2, h3, h4⟩ := exa_atom_shape hD hm hop hv
    have h5 : 𝒟.supp m α = exa_thick 𝒟.R' (𝒟.raw m α) := rfl
    have h6 : 1 ≤ N.card := by
      obtain ⟨w, hw, -⟩ := h3 a ha
      exact Finset.card_pos.2 ⟨w, hw⟩
    have h7 := exa_base_le_load α
    rw [h5]
    refine ⟨(exa_thick_rec h2 h3 h4).mono subset_rfl h7, exa_thick_conn h1, ⟨a, exa_mem_thick.2 ⟨a, ha, ?_⟩⟩, by omega⟩
    rw [torusSiteDist_self]; exact Nat.zero_le _
  refine exa_conn_induct hc hΓ (fun C => TorusRecord m 𝒟.R' (𝒟.hull m C) (𝒟.loadOf m C) ∧
    (∀ O ∈ 𝒟.hull m C, TorusConnected m O (𝒟.hull m C)) ∧ (𝒟.hull m C).Nonempty ∧ 1 ≤ 𝒟.loadOf m C)
    (fun α hα => ?_) fun C hCΓ hC β hβ hβC hmeet => ?_
  · have h1 : 𝒟.hull m {α} = 𝒟.supp m α := Finset.singleton_biUnion
    have h2 : 𝒟.loadOf m {α} = 𝒟.load m α := Finset.sum_singleton _ _
    rw [h1, h2]
    exact hone α hα
  · obtain ⟨α, hα, hdis⟩ := hmeet
    obtain ⟨Y, hY1, hY2⟩ := Finset.not_disjoint_iff.1 hdis
    have hYC : Y ∈ 𝒟.hull m C := Finset.mem_biUnion.2 ⟨α, hα, hY1⟩
    obtain ⟨c1, c2, c3, c4⟩ := hC
    obtain ⟨b1, b2, b3, b4⟩ := hone β hβ
    have h1 : 𝒟.hull m (insert β C) = 𝒟.supp m β ∪ 𝒟.hull m C := Finset.biUnion_insert
    have h2 : 𝒟.loadOf m (insert β C) = 𝒟.load m β + 𝒟.loadOf m C := Finset.sum_insert hβC
    rw [h1, h2]
    refine ⟨b1.union c1 hY2 hYC, ?_, b3.mono Finset.subset_union_left, by omega⟩
    have hto : ∀ Z ∈ 𝒟.supp m β ∪ 𝒟.hull m C, Relation.ReflTransGen
        (fun u v => u ∈ 𝒟.supp m β ∪ 𝒟.hull m C ∧ v ∈ 𝒟.supp m β ∪ 𝒟.hull m C ∧ torusSiteDist m u v = 1) Y Z := by
      intro Z hZ
      rcases Finset.mem_union.1 hZ with hZ | hZ
      · exact Relation.ReflTransGen.mono (fun u v huv => ⟨Finset.mem_union_left _ huv.1,
          Finset.mem_union_left _ huv.2.1, huv.2.2⟩) _ _ (b2 Y hY2 Z hZ)
      · exact Relation.ReflTransGen.mono (fun u v huv => ⟨Finset.mem_union_right _ huv.1,
          Finset.mem_union_right _ huv.2.1, huv.2.2⟩) _ _ (c2 Y hYC Z hZ)
    intro O hO Z hZ
    exact (exa_conn_symm (hto O hO)).trans (hto Z hZ)

end PCMMassGap
