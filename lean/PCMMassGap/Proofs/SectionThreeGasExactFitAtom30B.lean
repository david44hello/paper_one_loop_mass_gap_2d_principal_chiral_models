-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactFit30B
import Mathlib

/-!
# Section 3, the gas of one step: supports and loads of the transported atoms

An atom is called normal if it reads no far kernel images and carries a bulk label of short load. A normal atom
with complete support in the first region is carried to an atom with complete support in the second region. Its raw
support, its load, its inventory and its label are carried along, and the inverse similarity carries it back.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m m' : ℕ} [NeZero m] [NeZero m']

/-- Lattice sites that an old covering label reads. -/
noncomputable def exa_covRead (𝒟 : GasData M σ) (X : Finset LatticeSite) (k : ℕ) (g : Fin 8) : Finset LatticeSite :=
  X ∪ (joinLat 𝒟.R (X.image (squareSym g)) k).image (squareSym (squareSymInv g))

/-- Atoms without far kernel images, whose labels are bulk labels of short load. -/
def exa_Normal (𝒟 : GasData M σ) (m : ℕ) [NeZero m] : Atom m 𝒟.L → Prop
  | .inTail _ _ far => far = false
  | .outTail _ _ far => far = false
  | .oldB _ X k => ((0, 0) : LatticeSite) ∈ X.1 ∧ (∀ z ∈ X.1, latDistNat z (0, 0) ≤ 16 * 𝒟.R * k) ∧
      IsShort (m * 𝒟.L) 𝒟.R k
  | .oldW _ _ => False
  | .covB _ X D k g => ((0, 0) : LatticeSite) ∈ X.1 ∧
      (∀ z ∈ exa_covRead 𝒟 X.1 k g, latDistNat z (0, 0) ≤ 16 * 𝒟.R * k) ∧ IsShort (m * 𝒟.L) 𝒟.R k ∧
      ∀ e ∈ D.1, e.1 ∈ X.1 ∧ latBondTip e ∈ X.1
  | .covW _ _ => False
  | _ => True

/-- A label with short projected load is short. -/
lemma exa_label_short (hD : exa_Reg 𝒟) {n k : ℕ} (hk : IsShort n 𝒟.R' (𝒟.projLoad k)) : IsShort (n * 𝒟.L) 𝒟.R k := by
  unfold IsShort GasData.projLoad at *
  have h1 := hD.R_le
  have hL : 0 < 𝒟.L := NeZero.pos _
  have h2 := Nat.div_add_mod k 𝒟.L
  have h3 := Nat.mod_lt k hL
  set q := k / 𝒟.L
  have h4 : k ≤ 𝒟.L * (q + 1) := by rw [Nat.mul_add]; omega
  calc 64 * k * 𝒟.R ≤ 64 * (𝒟.L * (q + 1)) * (2 * 𝒟.R') := Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) h1
    _ = (128 * (q + 1) * 𝒟.R') * 𝒟.L := by ring
    _ ≤ (64 * (32 * q + 32) * 𝒟.R') * 𝒟.L :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ < n * 𝒟.L := Nat.mul_lt_mul_of_pos_right hk hL

namespace exa_Fit

variable {S : exa_Sim 𝒟 m m'} {S' : exa_Sim 𝒟 m' m} {X : Finset (TorusSite m)} {X' : Finset (TorusSite m')}
  (h : exa_Fit S S' X X')

lemma raw_core {α : Atom m 𝒟.L} (hα : 𝒟.supp m α ⊆ X) {Y : TorusSite m} (hY : Y ∈ 𝒟.raw m α) : exa_Core 𝒟 X Y :=
  fun Z hZ => hα (Finset.mem_filter.2 ⟨Finset.mem_univ _, Y, hY, hZ⟩)

/-! ### 1. Old labels -/

section Label

variable {x : TorusSite (m * 𝒟.L)} {A : Finset LatticeSite} {k : ℕ}
  (h0 : ((0, 0) : LatticeSite) ∈ A) (hA : ∀ z ∈ A, latDistNat z (0, 0) ≤ 16 * 𝒟.R * k)
  (hs : IsShort (m * 𝒟.L) 𝒟.R k) (hs' : IsShort (m' * 𝒟.L) 𝒟.R k)
  (hc : ∀ z ∈ A, exa_Core 𝒟 X (blockOfFine m 𝒟.L (x + projTorus (m * 𝒟.L) z)))

include h h0 hA hs hs' hc in
lemma fits : S.Fits x A := by
  intro z hz
  have h1 := hA z hz
  have h2 := hc _ h0
  rw [exa_proj_zero, add_zero] at h2
  unfold IsShort at hs hs'
  have h3 : 4 * (16 * 𝒟.R * k) = 64 * k * 𝒟.R := by ring
  exact S.exa_addF0 z (h.In (Nat.zero_le _) h2) (h.In (Nat.zero_le _) (hc z hz)) (by omega) (by omega)

include h h0 hA hs hs' hc in
lemma labelOk : S.LabelOk x A k where
  fits := h.fits h0 hA hs hs' hc
  ball := by
    intro z' hz'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
    have h1 := hA z hz
    rw [mem_latticeBall_iff, vac_sym_norm]
    have h2 := latDistNat_cast z (0, 0)
    simp only [sub_zero] at h2
    rw [← h2]
    unfold IsShort at hs'
    have h3 : 4 * (16 * 𝒟.R * k) = 64 * k * 𝒟.R := by ring
    exact_mod_cast (by omega : latDistNat z (0, 0) ≤ m' * 𝒟.L)
  lt := by
    unfold IsShort at hs'
    have hR := S.exa_Rpos
    nlinarith
  short := ⟨fun _ => hs, fun _ => hs'⟩

include h h0 hA hs hs' hc in
/-- Raw support of a placed label. -/
lemma place_raw {B : Finset LatticeSite} (hB : B ⊆ A) :
    ((B.image (squareSym S.s)).image fun z => blockOfFine m' 𝒟.L (S.F x + projTorus (m' * 𝒟.L) z)) =
      (B.image fun z => blockOfFine m 𝒟.L (x + projTorus (m * 𝒟.L) z)).image S.C := by
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun z hz => ?_
  have h1 := h.fits h0 hA hs hs' hc z (hB hz)
  simp only [Function.comp]
  rw [← h1, h.blk (hc z (hB hz))]

include h h0 hA hs hs' hc in
lemma place_sites {B : Finset LatticeSite} (hB : B ⊆ A) :
    ((B.image (squareSym S.s)).image fun z => S.F x + projTorus (m' * 𝒟.L) z) =
      (B.image fun z => x + projTorus (m * 𝒟.L) z).image S.F := by
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun z hz => ?_
  simp only [Function.comp]
  exact (h.fits h0 hA hs hs' hc z (hB hz)).symm

end Label

lemma sq_group (s g : Fin 8) (z : LatticeSite) :
    squareSym (vac_mul g (vac_inv s)) (squareSym s z) = squareSym g z ∧
      squareSym (squareSymInv (vac_mul g (vac_inv s))) z = squareSym s (squareSym (squareSymInv g) z) := by
  rcases z with ⟨a, b⟩
  revert a b
  fin_cases s <;> fin_cases g <;> intro a b <;> simp [squareSym, vac_inv, vac_mul, squareSymInv]

lemma covRead_turn (s g : Fin 8) (A : Finset LatticeSite) (k : ℕ) :
    exa_covRead 𝒟 (A.image (squareSym s)) k (vac_mul g (vac_inv s)) = (exa_covRead 𝒟 A k g).image (squareSym s) := by
  unfold exa_covRead
  have h1 : (A.image (squareSym s)).image (squareSym (vac_mul g (vac_inv s))) = A.image (squareSym g) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun z _ => (sq_group s g z).1
  rw [h1, Finset.image_union, Finset.image_image]
  congr 1
  exact Finset.image_congr fun z _ => (sq_group s g z).2

/-! ### 2. Normal atoms are carried along -/

variable {α : Atom m 𝒟.L} (hα : 𝒟.supp m α ⊆ X) (hN : exa_Normal 𝒟 m α)
  (hD : exa_Reg 𝒟) (hs' : IsShort m' 𝒟.R' (𝒟.baseLoad m α))

include h hα hN hD hs' in
lemma at_ok : S.Ok α := by
  have hr := fun {Y} hY => raw_core hα (Y := Y) hY
  cases α with
  | inTail f J far =>
    obtain rfl : far = false := hN
    intro y hy
    have h1 := hr (Finset.mem_insert_self _ _)
    have h2 := hr (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨_, hy, exa_box_end _ _⟩))
    exact ⟨h.tailF f.1 f.2.1 h1 h2, (S.kX f.1 f.2.1 (h.In (Nat.zero_le _) h1) (h.In (Nat.zero_le _) h2)).symm⟩
  | outTail E J far =>
    obtain rfl : far = false := hN
    intro y hy
    have h1 := hr (Finset.mem_insert_self _ _)
    have h2 := hr (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨_, hy, exa_box_end _ _⟩))
    exact ⟨h.tailC E.1 E.2.1 h1 h2, (S.kX' E.1 E.2.1 (h.In (Nat.zero_le _) h1) (h.In (Nat.zero_le _) h2)).symm⟩
  | oldB x A k =>
    exact h.labelOk hN.1 hN.2.1 hN.2.2 (exa_label_short hD hs') fun z hz => hr (Finset.mem_image_of_mem _ hz)
  | oldW x A => exact hN.elim
  | covB x A D k g =>
    obtain ⟨h0, h1, h2, h3⟩ := hN
    have hsub : A.1 ⊆ exa_covRead 𝒟 A.1 k g := Finset.subset_union_left
    have h4 : S.LabelOk x (exa_covRead 𝒟 A.1 k g) k := h.labelOk (hsub h0) h1 h2 (exa_label_short hD hs')
      fun z hz => hr (Finset.mem_image_of_mem _ hz)
    refine ⟨⟨fun z hz => h4.fits z (hsub hz), (Finset.image_subset_image hsub).trans h4.ball, h4.lt, h4.short⟩, ?_⟩
    intro e' he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
    refine Finset.mem_product.2 ⟨h4.ball ?_, Finset.mem_univ _⟩
    exact Finset.image_subset_image hsub ((exa_inside_square S.s A.1 e).2 (h3 e he)).1
  | covW A D => exact hN.elim
  | _ => exact trivial

include h hα hN hD hs' in
/-- **Raw supports are carried along.** -/
lemma at_raw : 𝒟.raw m' (S.at α) = (𝒟.raw m α).image S.C := by
  have hr := fun {Y} hY => raw_core hα (Y := Y) hY
  have hok := h.at_ok hα hN hD hs'
  have h1 : ∀ Y : TorusSite m, blockOfFine m 𝒟.L (blockCorner m 𝒟.L Y) = Y := fun Y => vac_blockOf_corner Y
  have h1' : ∀ Y : TorusSite m', blockOfFine m' 𝒟.L (blockCorner m' 𝒟.L Y) = Y := fun Y => vac_blockOf_corner Y
  have one : ∀ {x}, exa_Core 𝒟 X (blockOfFine m 𝒟.L x) →
      ({blockOfFine m' 𝒟.L (S.F x)} : Finset (TorusSite m')) = ({blockOfFine m 𝒟.L x} : Finset (TorusSite m)).image S.C :=
    fun hx => by rw [h.blk hx, Finset.image_singleton]
  have box : ∀ {Y Z}, boxPath m Y Z ⊆ X → boxPath m' (S.C Y) (S.C Z) = (boxPath m Y Z).image S.C := fun hb =>
    h.box (hb (exa_box_start _ _)) (hb (exa_box_end _ _)) hb
  cases α with
  | seed s₀ =>
    change (seedSites m' 𝒟.L (S.sd s₀)).image _ = _
    have h2 : ∀ z ∈ seedSites m 𝒟.L s₀, exa_Core 𝒟 X (blockOfFine m 𝒟.L z) := fun z hz => hr (Finset.mem_image_of_mem _ hz)
    rw [exa_Sim.exa_sd_image fun z hz => h.In (by norm_num) (h2 z hz)]
    exact h.image_blk h2
  | vac i =>
    change {StepModel.vacAnchor m' (S.idx i)} = Finset.image S.C {StepModel.vacAnchor m i}
    rw [Finset.image_singleton]
    have h2 := hr (Finset.mem_singleton_self _)
    congr 1
    rcases i with ((f | o) | E | (f | o) | x | x)
    · exact (congrArg _ (S.exa_turn_rF f.1 f.2.2)).trans (h.blk h2)
    · exact (h1' _).trans ((S.exa_turn_rC o.1 o.2).trans (congrArg S.C (h1 _)).symm)
    · exact (h1' _).trans ((S.exa_turn_rC E.1 E.2.2).trans (congrArg S.C (h1 _)).symm)
    · exact (congrArg _ (S.exa_turn_rF f.1 f.2.2)).trans (h.blk h2)
    · exact (h1' _).trans ((S.exa_turn_rC o.1 o.2).trans (congrArg S.C (h1 _)).symm)
    · exact h.blk h2
    · exact h.blk h2
  | defect E =>
    change {coarseTurn m' (S.cr E).1 (S.cr E).2.2} = Finset.image S.C {coarseTurn m E.1 E.2.2}
    rw [Finset.image_singleton]
    exact congrArg _ (S.exa_turn_rC E.1 E.2.2)
  | inTail f J far =>
    change insert (blockOfFine m' 𝒟.L (fineTurn m' 𝒟.L (S.fr f).1 (S.fr f).2.2)) ((J.image S.F).biUnion fun y =>
      boxPath m' (blockOfFine m' 𝒟.L (fineTurn m' 𝒟.L (S.fr f).1 (S.fr f).2.2)) (blockOfFine m' 𝒟.L y)) = _
    have h2 := hr (Finset.mem_insert_self _ _)
    have h3 : blockOfFine m' 𝒟.L (fineTurn m' 𝒟.L (S.fr f).1 (S.fr f).2.2) =
        S.C (blockOfFine m 𝒟.L (fineTurn m 𝒟.L f.1 f.2.2)) := (congrArg _ (S.exa_turn_rF f.1 f.2.2)).trans (h.blk h2)
    rw [h3, Finset.image_biUnion]
    change _ = Finset.image S.C (insert _ _)
    rw [Finset.image_insert, Finset.biUnion_image]
    congr 1
    refine Finset.biUnion_congr rfl fun y hy => ?_
    have h4 : ∀ c ∈ boxPath m (blockOfFine m 𝒟.L (fineTurn m 𝒟.L f.1 f.2.2)) (blockOfFine m 𝒟.L y), exa_Core 𝒟 X c :=
      fun c hc => hr (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨y, hy, hc⟩))
    rw [h.blk (h4 _ (exa_box_end _ _)), box fun c hc => (h4 c hc).mem]
  | outTail E J far =>
    change insert (coarseTurn m' (S.cr E).1 (S.cr E).2.2) ((J.image S.C).biUnion
      (boxPath m' (coarseTurn m' (S.cr E).1 (S.cr E).2.2))) = _
    have h3 : coarseTurn m' (S.cr E).1 (S.cr E).2.2 = S.C (coarseTurn m E.1 E.2.2) := S.exa_turn_rC E.1 E.2.2
    rw [h3, Finset.image_biUnion]
    change _ = Finset.image S.C (insert _ _)
    rw [Finset.image_insert, Finset.biUnion_image]
    congr 1
    refine Finset.biUnion_congr rfl fun y hy => ?_
    have h4 : ∀ c ∈ boxPath m (coarseTurn m E.1 E.2.2) y, exa_Core 𝒟 X c :=
      fun c hc => hr (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨y, hy, hc⟩))
    exact box fun c hc => (h4 c hc).mem
  | theta x => exact one (hr (Finset.mem_singleton_self _))
  | oldB x A k =>
    change (exa_latSub S.s (m' * 𝒟.L) A).1.image _ = _
    rw [exa_Sim.exa_latSub_val hok]
    exact h.place_raw hN.1 hN.2.1 hN.2.2 (exa_label_short hD hs') (fun z hz => hr (Finset.mem_image_of_mem _ hz))
      subset_rfl
  | oldW x A => exact hN.elim
  | lin x => exact one (hr (Finset.mem_singleton_self _))
  | quad J => exact h.image_blk fun x hx => hr (Finset.mem_image_of_mem _ hx)
  | det J => exact h.image_blk fun x hx => hr (Finset.mem_image_of_mem _ hx)
  | edge e =>
    change (seedSites m' 𝒟.L (S.sd (.inl e))).image _ = _
    have h2 : ∀ z ∈ seedSites m 𝒟.L (.inl e), exa_Core 𝒟 X (blockOfFine m 𝒟.L z) :=
      fun z hz => hr (Finset.mem_image_of_mem _ hz)
    rw [exa_Sim.exa_sd_image fun z hz => h.In (by norm_num) (h2 z hz)]
    exact h.image_blk h2
  | noise Y => exact (Finset.image_singleton _ _).symm
  | chart x => exact one (hr (Finset.mem_singleton_self _))
  | covB x A D k g =>
    obtain ⟨h0, h2, h3, h4⟩ := hN
    have hsub : A.1 ⊆ exa_covRead 𝒟 A.1 k g := Finset.subset_union_left
    have h5 := covRead_turn (𝒟 := 𝒟) S.s g A.1 k
    change ((exa_latSub S.s (m' * 𝒟.L) A).1 ∪ (joinLat 𝒟.R ((exa_latSub S.s (m' * 𝒟.L) A).1.image
      (squareSym (vac_mul g (vac_inv S.s)))) (exa_fin (m' * 𝒟.L) k)).image
      (squareSym (squareSymInv (vac_mul g (vac_inv S.s))))).image _ = _
    rw [exa_Sim.exa_latSub_val hok.1, exa_Sim.exa_fin_val hok.1]
    unfold exa_covRead at h5
    rw [h5]
    exact h.place_raw (hsub h0) h2 h3 (exa_label_short hD hs') (fun z hz => hr (Finset.mem_image_of_mem _ hz)) subset_rfl
  | covW A D => exact hN.elim

end exa_Fit

end PCMMassGap
