-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactMask30B
public import PCMMassGap.Proofs.SectionThreeCoverMask30B
import Mathlib

/-!
# Section 3, the gas of one step: lists, masks and cutoffs on `ℤ²` at an anchor

These functionals read a configuration near its anchor, and they are invariant under the square group.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-! ### 1. Locality of the lists -/

section Lists

variable {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {Q Q₂ : LatticeSite → M.G}
  {R : ℕ} (hR : 1 ≤ R) (h : ∀ z, latDistNat z (0, 0) ≤ R → Q z = Q₂ z)
include h

lemma exa_relCoord_congr {z : LatticeSite} (hz : latDistNat z (0, 0) ≤ R) (a : Fin M.dim) :
    relCoord M T Q z a = relCoord M T Q₂ z a := by
  unfold relCoord
  rw [h z hz, h (0, 0) (by simp [latDistNat])]

include hR in
lemma exa_compS_congr : compS M T Q = compS M T Q₂ := by
  unfold compS
  congr 1
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun a _ => ?_
  have h1 : latDistNat e (0, 0) ≤ 1 := by
    have h2 : ∀ e ∈ unitSteps2D, latDistNat e (0, 0) ≤ 1 := by decide
    exact h2 e he
  rw [exa_relCoord_congr T h (h1.trans hR)]

lemma exa_evalColor_congr {n : ℕ} {σ : ℝ} (c : ColorList M n σ) {mask : ℝ → Prop} (hm : ∀ u, mask u → u ≤ R) :
    evalColor T c mask Q = evalColor T c mask Q₂ := by
  unfold evalColor
  refine tsum_congr fun p => ?_
  by_cases hp : mask (pathParam p.2)
  · rw [ite_eq_left hp, ite_eq_left hp]
    congr 1
    refine Finset.prod_congr rfl fun i _ => exa_relCoord_congr T h ?_ _
    have h1 := hm _ hp
    unfold pathParam at h1
    have h2 : ((|(p.2 i).1| + |(p.2 i).2| : ℤ) : ℝ) ≤ ∑ i, ((|(p.2 i).1| + |(p.2 i).2| : ℤ) : ℝ) :=
      Finset.single_le_sum (f := fun i => ((|(p.2 i).1| + |(p.2 i).2| : ℤ) : ℝ))
        (fun i _ => by positivity) (Finset.mem_univ i)
    have h3 : ((latDistNat (p.2 i) (0, 0) : ℕ) : ℝ) ≤ R := by
      have h4 : ((latDistNat (p.2 i) (0, 0) : ℕ) : ℤ) = |(p.2 i).1| + |(p.2 i).2| := by
        rw [latDistNat_cast]; simp
      have h5 : ((latDistNat (p.2 i) (0, 0) : ℕ) : ℝ) = ((|(p.2 i).1| + |(p.2 i).2| : ℤ) : ℝ) := by
        rw [← h4]; simp
      rw [h5]; linarith
    exact_mod_cast h3
  · rw [ite_eq_right hp, ite_eq_right hp]

include hR in
lemma exa_evalQuad_congr {σ : ℝ} (c : FullQuadCoeffSpace σ) {mask : ℝ → Prop} (hm : ∀ u, mask u → u ≤ R) :
    evalQuad T c mask Q = evalQuad T c mask Q₂ := by
  unfold evalQuad
  refine tsum_congr fun rs => ?_
  by_cases hp : mask (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ))
  · rw [ite_eq_left hp, ite_eq_left hp]
    have h1 := hm _ hp
    have h2 : |rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| ≤ (R : ℤ) := by
      have : ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) ≤ ((R : ℤ) : ℝ) := by
        push_cast at h1 ⊢; linarith
      exact_mod_cast this
    have hsym : ∀ (g : Fin 8) (z : LatticeSite), |z.1| + |z.2| ≤ (R : ℤ) → latDistNat (squareSym g z) (0, 0) ≤ R := by
      intro g z hz
      rw [← latDistNat_le_iff]
      simp only [sub_zero, vac_sym_norm]
      exact hz
    have n1 := abs_nonneg rs.1.1
    have n2 := abs_nonneg rs.1.2
    have n3 := abs_nonneg rs.2.1
    have n4 := abs_nonneg rs.2.2
    congr 1
    unfold quadPacket
    rw [exa_compS_congr T hR h]
    congr 2
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => ?_
    rw [exa_relCoord_congr T h (hsym g rs.1 (by omega)), exa_relCoord_congr T h (hsym g rs.2 (by omega))]
  · rw [ite_eq_right hp, ite_eq_right hp]

include hR in
lemma exa_listsAt_congr {σ : ℝ} (P : CanonLists M σ) (b : ℝ) {mask : ℝ → Prop} (hm : ∀ u, mask u → u ≤ R) :
    listsAt T P b mask Q = listsAt T P b mask Q₂ := by
  unfold listsAt
  rw [exa_evalColor_congr T h _ hm, exa_evalColor_congr T h _ hm, exa_evalColor_congr T h _ hm,
    exa_evalColor_congr T h _ hm, exa_evalColor_congr T h _ hm, exa_evalQuad_congr T hR h _ hm,
    exa_evalQuad_congr T hR h _ hm]

end Lists

/-! ### 2. Masks and cutoffs of lattice graphs -/

section Graph

variable {M : PCMGroupRep}

lemma exa_goodOn_congr {t : ℝ} {X : Finset LatticeSite} {Q Q₂ : LatticeSite → M.G} (h : ∀ z ∈ X, Q z = Q₂ z) :
    GoodOn M t X Q ↔ GoodOn M t X Q₂ := by
  unfold GoodOn latBondChord
  refine forall_congr' fun e => forall_congr' fun h1 => forall_congr' fun h2 => ?_
  rw [h _ h1, h _ h2]

lemma exa_latCut_congr {t : ℝ} {X : Finset LatticeSite} {Q Q₂ : LatticeSite → M.G} (h : ∀ z ∈ X, Q z = Q₂ z) :
    latCut M t X Q = latCut M t X Q₂ := by
  unfold latCut latBondChord
  refine Finset.prod_congr rfl fun e he => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
  rw [h _ (Finset.mem_product.1 h1).1, h _ h2]

lemma exa_inside_square (g : Fin 8) (X : Finset LatticeSite) (e : LatticeBond) :
    ((squareBond g e).1 ∈ X.image (squareSym g) ∧ latBondTip (squareBond g e) ∈ X.image (squareSym g)) ↔
      (e.1 ∈ X ∧ latBondTip e ∈ X) := by
  have hmem : ∀ x, squareSym g x ∈ X.image (squareSym g) ↔ x ∈ X := fun x =>
    (squareSym_injective g).mem_finset_image
  rcases squareBond_ends g e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, hmem, hmem]
  · rw [h1, h2, hmem, hmem, and_comm]

lemma exa_squareBond_surj (g : Fin 8) (e : LatticeBond) : ∃ f, squareBond g f = e := by
  obtain ⟨b, hb⟩ := exa_bond_dir_surj g e.2
  have hs := (vac_symEquiv g).surjective ((e.1.1 - (squareBond g ((0, 0), b)).1.1,
    e.1.2 - (squareBond g ((0, 0), b)).1.2))
  obtain ⟨x, hx⟩ := hs
  refine ⟨(x, b), ?_⟩
  rw [exa_squareBond]
  refine Prod.ext ?_ hb
  change latAdd (squareSym g x) _ = _
  rw [show squareSym g x = _ from hx]
  unfold latAdd
  refine Prod.ext ?_ ?_ <;> simp

lemma exa_latCut_square (t : ℝ) (X : Finset LatticeSite) (g : Fin 8) (Q : LatticeSite → M.G) :
    latCut M t (X.image (squareSym g)) Q = latCut M t X (fun z => Q (squareSym g z)) := by
  unfold latCut
  symm
  refine Finset.prod_bij (fun e _ => squareBond g e) (fun e he => ?_) (fun e _ f _ h => squareBond_injective g h)
    (fun e he => ?_) (fun e _ => by rw [latBondChord_square])
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
    have h3 := (exa_inside_square g X e).2 ⟨(Finset.mem_product.1 h1).1, h2⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h3.1, Finset.mem_univ _⟩, h3.2⟩
  · obtain ⟨f, rfl⟩ := exa_squareBond_surj g e
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
    have h3 := (exa_inside_square g X f).1 ⟨(Finset.mem_product.1 h1).1, h2⟩
    exact ⟨f, Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h3.1, Finset.mem_univ _⟩, h3.2⟩, rfl⟩

lemma exa_ball_square (r : ℕ) (g : Fin 8) : (latticeBall r).image (squareSym g) = latticeBall r := by
  ext z
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_latticeBall_iff, vac_sym_norm]
    exact (mem_latticeBall_iff _ _).1 hw
  · intro hz
    refine ⟨squareSym (squareSymInv g) z, ?_, squareSym_inv_right g z⟩
    rw [mem_latticeBall_iff, vac_sym_norm]
    exact (mem_latticeBall_iff _ _).1 hz

lemma exa_mem_ball {r : ℕ} {z : LatticeSite} : z ∈ latticeBall r ↔ latDistNat z (0, 0) ≤ r := by
  rw [mem_latticeBall_iff, ← latDistNat_le_iff]
  simp

end Graph

/-! ### 3. Anchored configurations along a similarity -/

namespace exa_Sim

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m m' : ℕ} [NeZero m] [NeZero m'] {S : exa_Sim 𝒟 m m'}
  {q : TorusConfig M (m * 𝒟.L)} {q' : TorusConfig M (m' * 𝒟.L)} {j : ℕ}

lemma exa_near_shift {n : ℕ} [NeZero n] (x : TorusSite n) (z : LatticeSite) :
    torusSiteDist n x (x + projTorus n z) ≤ latDistNat z (0, 0) := by
  have h := torusSiteDist_proj_le (n := n) x z (0, 0)
  have h0 : projTorus n (0, 0) = 0 := by simp [projTorus]
  rwa [h0, add_zero, torusSiteDist_symm] at h

/-- The configurations seen from an anchor and from its image differ by the turn. -/
lemma exa_anch (hq : S.AgF j q q') {x : TorusSite (m * 𝒟.L)} (hx : S.D (j + 1) x) {z : LatticeSite}
    (hz : latDistNat z (0, 0) ≤ 16 * 𝒟.R) :
    anchoredCfg q' (S.F x) (squareSym S.s z) = anchoredCfg q x z := by
  have hz' : S.D j (x + projTorus (m * 𝒟.L) z) := S.exa_stepD hx ((exa_near_shift x z).trans (by omega))
  unfold anchoredCfg
  rw [← S.exa_addF0 z (S.exa_mono (Nat.zero_le _) hx) (S.exa_mono (Nat.zero_le _) hz')
    (exa_small S.per S.sc hz).1 (exa_small S.per' S.sc hz).1]
  exact hq _ hz'

lemma exa_lists (hl : 𝒟.lists.IsInvariant 𝒟.T) (hq : S.AgF j q q') {x : TorusSite (m * 𝒟.L)} (hx : S.D (j + 1) x)
    {mask : ℝ → Prop} (hm : ∀ u, mask u → u ≤ 𝒟.R) :
    listsAt 𝒟.T 𝒟.lists 𝒟.b mask (anchoredCfg q' (S.F x)) =
      listsAt 𝒟.T 𝒟.lists 𝒟.b mask (anchoredCfg q x) := by
  rw [← vac_listsAt_sym 𝒟.T hl 𝒟.b mask (anchoredCfg q' (S.F x)) S.s]
  exact exa_listsAt_congr 𝒟.T S.exa_Rpos (fun z hz => exa_anch hq hx (by omega)) _ _ hm

lemma exa_ballMask (hq : S.AgF j q q') {x : TorusSite (m * 𝒟.L)} (hx : S.D (j + 1) x) (u : ℝ) :
    ballMask M 𝒟.t 𝒟.R (anchoredCfg q' (S.F x)) u ↔ ballMask M 𝒟.t 𝒟.R (anchoredCfg q x) u := by
  unfold ballMask
  refine and_congr_right fun hu => ?_
  rw [← exa_ball_square _ S.s, goodOn_square, exa_ball_square]
  refine exa_goodOn_congr fun z hz => exa_anch hq hx ?_
  have h1 := exa_mem_ball.1 hz
  have h2 : ⌈u⌉₊ ≤ 𝒟.R := Nat.ceil_le.2 hu
  unfold listMaskRad at h1
  omega

lemma exa_masked_lists (hl : 𝒟.lists.IsInvariant 𝒟.T) (hq : S.AgF j q q') {x : TorusSite (m * 𝒟.L)}
    (hx : S.D (j + 1) x) :
    listsAt 𝒟.T 𝒟.lists 𝒟.b (ballMask M 𝒟.t 𝒟.R (anchoredCfg q' (S.F x))) (anchoredCfg q' (S.F x)) =
      listsAt 𝒟.T 𝒟.lists 𝒟.b (ballMask M 𝒟.t 𝒟.R (anchoredCfg q x)) (anchoredCfg q x) := by
  rw [show ballMask M 𝒟.t 𝒟.R (anchoredCfg q' (S.F x)) = ballMask M 𝒟.t 𝒟.R (anchoredCfg q x) from
    funext fun u => propext (exa_ballMask hq hx u)]
  exact exa_lists hl hq hx fun u hu => hu.1

lemma exa_compS (hq : S.AgF j q q') {x : TorusSite (m * 𝒟.L)} (hx : S.D (j + 1) x) :
    compS M 𝒟.T (anchoredCfg q' (S.F x)) = compS M 𝒟.T (anchoredCfg q x) := by
  rw [← vac_compS_sym 𝒟.T (anchoredCfg q' (S.F x)) S.s]
  exact exa_compS_congr 𝒟.T le_rfl fun z hz => exa_anch hq hx (hz.trans (by have := S.exa_Rpos; omega))

/-- Placement of a graph on `ℤ²` moves with the similarity: the condition under which a label at the anchor `x`
is carried to a label at the image. -/
def Fits (S : exa_Sim 𝒟 m m') (x : TorusSite (m * 𝒟.L)) (X : Finset LatticeSite) : Prop :=
  ∀ z ∈ X, S.F (x + projTorus (m * 𝒟.L) z) = S.F x + projTorus (m' * 𝒟.L) (squareSym S.s z)

lemma exa_anch_fits (hq : S.AgF j q q') {x : TorusSite (m * 𝒟.L)} {X : Finset LatticeSite} (hF : S.Fits x X)
    (hX : ∀ z ∈ X, S.D j (x + projTorus (m * 𝒟.L) z)) :
    ∀ z ∈ X, anchoredCfg q' (S.F x) (squareSym S.s z) = anchoredCfg q x z := by
  intro z hz
  unfold anchoredCfg
  rw [← hF z hz]
  exact hq _ (hX z hz)

lemma exa_place_image {x : TorusSite (m * 𝒟.L)} {X : Finset LatticeSite} (hF : S.Fits x X) :
    (X.image (squareSym S.s)).image (fun z => S.F x + projTorus (m' * 𝒟.L) z) =
      (X.image fun z => x + projTorus (m * 𝒟.L) z).image S.F := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun z hz => (hF z hz).symm

lemma exa_fits_ball {x : TorusSite (m * 𝒟.L)} (hx : S.D 1 x) {r : ℕ} (hr : r ≤ 16 * 𝒟.R) :
    S.Fits x (latticeBall r) := by
  intro z hz
  have h1 := (exa_mem_ball.1 hz).trans hr
  exact S.exa_addF0 z (S.exa_mono (Nat.zero_le _) hx) (S.exa_stepD hx ((exa_near_shift x z).trans (by omega)))
    (exa_small S.per S.sc h1).1 (exa_small S.per' S.sc h1).1

end exa_Sim

end PCMMassGap
