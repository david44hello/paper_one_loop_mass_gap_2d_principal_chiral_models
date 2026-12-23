-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactFitAtom30B
import Mathlib

/-!
# Section 3, the gas of one step: loads, labels and freedom of the transported atoms
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

namespace exa_Fit

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m m' : ℕ} [NeZero m] [NeZero m']
  {S : exa_Sim 𝒟 m m'} {S' : exa_Sim 𝒟 m' m} {X : Finset (TorusSite m)} {X' : Finset (TorusSite m')}
  (h : exa_Fit S S' X X') (h' : exa_Fit S' S X' X)

/-! ### 1. Supports and loads -/

variable {α : Atom m 𝒟.L} (hα : 𝒟.supp m α ⊆ X) (hN : exa_Normal 𝒟 m α)
  (hD : exa_Reg 𝒟) (hs' : IsShort m' 𝒟.R' (𝒟.baseLoad m α))

include h h' hα hN hD hs' in
/-- **Supports are carried along.** -/
lemma at_supp : 𝒟.supp m' (S.at α) = (𝒟.supp m α).image S.C := by
  have hr := h.at_raw hα hN hD hs'
  ext Z'
  rw [Finset.mem_image]
  constructor
  · intro hZ'
    obtain ⟨y', hy', hd⟩ := (Finset.mem_filter.1 hZ').2
    rw [hr] at hy'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    have hc := raw_core hα hy
    have hZX := h.core hc Z' hd
    refine ⟨S'.C Z', Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, ?_⟩, h'.inv hZX⟩
    rw [← h.dist hc.mem (h'.map hZX), h'.inv hZX]
    exact hd
  · rintro ⟨Z, hZ, rfl⟩
    have hZX := hα hZ
    obtain ⟨y, hy, hd⟩ := (Finset.mem_filter.1 hZ).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, S.C y, by rw [hr]; exact Finset.mem_image_of_mem _ hy, ?_⟩
    rwa [h.dist (raw_core hα hy).mem hZX]

include h in
lemma star_at {x : TorusSite m} {J : Finset (TorusSite m)} (hx : x ∈ X) (hJ : J ⊆ X) :
    𝒟.starLoad m' (S.C x) (J.image S.C) = 𝒟.starLoad m x J := by
  unfold GasData.starLoad
  rw [Finset.sum_image fun a ha b hb hab => h.injC (hJ ha) (hJ hb) hab]
  congr 1
  exact Finset.sum_congr rfl fun y hy => by rw [h.dist hx (hJ hy)]

include h hα hN hD hs' in
lemma at_base : 𝒟.baseLoad m' (S.at α) = 𝒟.baseLoad m α := by
  have hr := fun {Y} hY => raw_core hα (Y := Y) hY
  have hok := h.at_ok hα hN hD hs'
  have hcard : ∀ J : Finset (TorusSite (m * 𝒟.L)), (∀ x ∈ J, exa_Core 𝒟 X (blockOfFine m 𝒟.L x)) →
      (J.image S.F).card = J.card := fun J hJ => Finset.card_image_of_injOn fun a ha b hb hab =>
    S.injF (h.In (Nat.zero_le _) (hJ a ha)) (h.In (Nat.zero_le _) (hJ b hb)) hab
  cases α with
  | inTail f J far =>
    obtain rfl : far = false := hN
    have h2 := hr (Finset.mem_insert_self _ _)
    have h3 : blockOfFine m' 𝒟.L (fineTurn m' 𝒟.L (S.fr f).1 (S.fr f).2.2) =
        S.C (blockOfFine m 𝒟.L (fineTurn m 𝒟.L f.1 f.2.2)) := (congrArg _ (S.exa_turn_rF f.1 f.2.2)).trans (h.blk h2)
    have h4 : ∀ y ∈ J, exa_Core 𝒟 X (blockOfFine m 𝒟.L y) := fun y hy =>
      hr (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨y, hy, exa_box_end _ _⟩))
    change 𝒟.starLoad m' (blockOfFine m' 𝒟.L (fineTurn m' 𝒟.L (S.fr f).1 (S.fr f).2.2))
      ((J.image S.F).image (blockOfFine m' 𝒟.L)) + 0 = 𝒟.starLoad m _ _ + 0
    rw [h3, h.image_blk h4, h.star_at h2.mem fun Y hY => ?_]
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hY
    exact (h4 y hy).mem
  | outTail E J far =>
    obtain rfl : far = false := hN
    have h2 := hr (Finset.mem_insert_self _ _)
    have h3 : coarseTurn m' (S.cr E).1 (S.cr E).2.2 = S.C (coarseTurn m E.1 E.2.2) := S.exa_turn_rC E.1 E.2.2
    change 𝒟.starLoad m' (coarseTurn m' (S.cr E).1 (S.cr E).2.2) (J.image S.C) + 0 = 𝒟.starLoad m _ _ + 0
    rw [h3, h.star_at h2.mem fun Y hY => ?_]
    exact (hr (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨Y, hY, exa_box_end _ _⟩))).mem
  | oldB x A k =>
    change 𝒟.projLoad (exa_fin (m' * 𝒟.L) k : Fin _) = 𝒟.projLoad k
    rw [exa_Sim.exa_fin_val hok]
  | oldW x A => exact hN.elim
  | quad J =>
    change max 1 (J.image S.F).card = max 1 J.card
    rw [hcard J fun x hx => hr (Finset.mem_image_of_mem _ hx)]
  | det J =>
    change max 1 (J.image S.F).card = max 1 J.card
    rw [hcard J fun x hx => hr (Finset.mem_image_of_mem _ hx)]
  | covB x A D k g =>
    change 𝒟.projLoad (exa_fin (m' * 𝒟.L) k : Fin _) = 𝒟.projLoad k
    rw [exa_Sim.exa_fin_val hok.1]
  | covW A D => exact hN.elim
  | _ => rfl

include h h' hα hN hD hs' in
/-- **Loads are carried along.** -/
lemma at_load : 𝒟.load m' (S.at α) = 𝒟.load m α := by
  unfold GasData.load
  rw [h.at_base hα hN hD hs', h.at_supp h' hα hN hD hs',
    Finset.card_image_of_injOn fun a ha b hb hab => h.injC (hα ha) (hα hb) hab]

/-! ### 2. The inverse -/

lemma latSub_inv {n n' : ℕ} {s : Fin 8} {A : LatSub n} (hA : A.1.image (squareSym s) ⊆ latticeBall n') :
    exa_latSub (vac_inv s) n (exa_latSub s n' A) = A := by
  refine Subtype.ext ?_
  change (A.1.image (squareSym s) ∩ latticeBall n').image (squareSym (vac_inv s)) ∩ latticeBall n = A.1
  rw [Finset.inter_eq_left.2 hA, Finset.image_image]
  have h1 : A.1.image (squareSym (vac_inv s) ∘ squareSym s) = A.1 :=
    (Finset.image_congr fun z _ => exa_sq_inv s z).trans Finset.image_id
  rw [h1]
  exact Finset.inter_eq_left.2 (Finset.mem_powerset.1 A.2)

lemma latInv_inv {n n' : ℕ} {s : Fin 8} {D : LatInv n}
    (hA : D.1.image (squareBond s) ⊆ latticeBall n' ×ˢ (Finset.univ : Finset Bool)) :
    exa_latInv (vac_inv s) n (exa_latInv s n' D) = D := by
  refine Subtype.ext ?_
  change (D.1.image (squareBond s) ∩ (latticeBall n' ×ˢ (Finset.univ : Finset Bool))).image
    (squareBond (vac_inv s)) ∩ (latticeBall n ×ˢ (Finset.univ : Finset Bool)) = D.1
  rw [Finset.inter_eq_left.2 hA, Finset.image_image]
  have h1 : D.1.image (squareBond (vac_inv s) ∘ squareBond s) = D.1 :=
    (Finset.image_congr fun z _ => exa_sqB_inv s z).trans Finset.image_id
  rw [h1]
  exact Finset.inter_eq_left.2 (Finset.mem_powerset.1 D.2)

lemma fin_inv {n n' : ℕ} [NeZero n] [NeZero n'] {k : Fin n} (hk : k.1 < n') : exa_fin n (exa_fin n' k) = k := by
  refine Fin.ext ?_
  change (k.1 % n') % n = k.1
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt k.2]

include h hα hN hD hs' in
/-- **The inverse similarity carries the atom back.** -/
lemma at_inv : S'.at (S.at α) = α := by
  have hr := fun {Y} hY => raw_core hα (Y := Y) hY
  have hok := h.at_ok hα hN hD hs'
  have h1 : ∀ Y : TorusSite m, blockOfFine m 𝒟.L (blockCorner m 𝒟.L Y) = Y := fun Y => vac_blockOf_corner Y
  cases α with
  | seed s₀ => exact congrArg Atom.seed (h.sd_inv fun z hz => hr (Finset.mem_image_of_mem _ hz))
  | vac i =>
    have h2 := hr (Finset.mem_singleton_self _)
    refine congrArg Atom.vac ?_
    rcases i with ((f | o) | E | (f | o) | x | x)
    · exact congrArg (fun f => Sum.inl (Sum.inl f)) (h.fr_inv h2)
    · exact congrArg (fun f => Sum.inl (Sum.inr f)) (h.ob_inv (by rw [← h1 (coarseTurn m o.1 o.2)]; exact h2))
    · exact congrArg (fun f => Sum.inr (Sum.inl f)) (h.cr_inv (by rw [← h1 (coarseTurn m E.1 E.2.2)]; exact h2))
    · exact congrArg (fun f => Sum.inr (Sum.inr (Sum.inl (Sum.inl f)))) (h.fr_inv h2)
    · exact congrArg (fun f => Sum.inr (Sum.inr (Sum.inl (Sum.inr f))))
        (h.ob_inv (by rw [← h1 (coarseTurn m o.1 o.2)]; exact h2))
    · exact congrArg (fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) (h.invF h2.mem)
    · exact congrArg (fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))) (h.invF h2.mem)
  | defect E => exact congrArg Atom.defect (h.cr_inv (hr (Finset.mem_singleton_self _)))
  | inTail f J far =>
    change Atom.inTail (S'.fr (S.fr f)) ((J.image S.F).image S'.F) far = _
    rw [h.fr_inv (hr (Finset.mem_insert_self _ _)), h.image_invF fun y hy =>
      hr (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨y, hy, exa_box_end _ _⟩))]
  | outTail E J far =>
    change Atom.outTail (S'.cr (S.cr E)) ((J.image S.C).image S'.C) far = _
    rw [h.cr_inv (hr (Finset.mem_insert_self _ _)), h.image_inv fun y hy =>
      (hr (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨y, hy, exa_box_end _ _⟩))).mem]
  | theta x => exact congrArg Atom.theta (h.invF (hr (Finset.mem_singleton_self _)).mem)
  | oldB x A k =>
    change Atom.oldB (S'.F (S.F x)) (exa_latSub S'.s (m * 𝒟.L) (exa_latSub S.s (m' * 𝒟.L) A))
      (exa_fin (m * 𝒟.L) (exa_fin (m' * 𝒟.L) k)) = _
    have h2 := hr (Finset.mem_image_of_mem _ hN.1)
    rw [exa_proj_zero, add_zero] at h2
    rw [h.invF h2.mem, h.turn, latSub_inv hok.ball, fin_inv hok.lt]
  | oldW x A => exact hN.elim
  | lin x => exact congrArg Atom.lin (h.invF (hr (Finset.mem_singleton_self _)).mem)
  | quad J => exact congrArg Atom.quad (h.image_invF fun x hx => hr (Finset.mem_image_of_mem _ hx))
  | det J => exact congrArg Atom.det (h.image_invF fun x hx => hr (Finset.mem_image_of_mem _ hx))
  | edge e =>
    exact congrArg Atom.edge (h.bF_inv (hr (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)))
      (hr (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
  | noise Y => exact congrArg Atom.noise (h.inv (hr (Finset.mem_singleton_self _)).mem)
  | chart x => exact congrArg Atom.chart (h.invF (hr (Finset.mem_singleton_self _)).mem)
  | covB x A D k g =>
    change Atom.covB (S'.F (S.F x)) (exa_latSub S'.s (m * 𝒟.L) (exa_latSub S.s (m' * 𝒟.L) A))
      (exa_latInv S'.s (m * 𝒟.L) (exa_latInv S.s (m' * 𝒟.L) D))
      (exa_fin (m * 𝒟.L) (exa_fin (m' * 𝒟.L) k)) (vac_mul (vac_mul g (vac_inv S.s)) (vac_inv S'.s)) = _
    have h2 := hr (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hN.1))
    rw [exa_proj_zero, add_zero] at h2
    have h3 : ∀ s g : Fin 8, vac_mul (vac_mul g (vac_inv s)) (vac_inv (vac_inv s)) = g := by decide
    rw [h.invF h2.mem, h.turn, latSub_inv hok.1.ball, latInv_inv hok.2, fin_inv hok.1.lt, h3]
  | covW A D => exact hN.elim

/-! ### 3. Labels -/

omit [NeZero m] [NeZero m'] in
lemma at_isVac [NeZero m] [NeZero m'] (S : exa_Sim 𝒟 m m') (α : Atom m 𝒟.L) : (S.at α).IsVac ↔ α.IsVac := by cases α <;> rfl

omit [NeZero m] [NeZero m'] in
lemma at_isOld [NeZero m] [NeZero m'] (S : exa_Sim 𝒟 m m') (α : Atom m 𝒟.L) : (S.at α).IsOld ↔ α.IsOld := by cases α <;> rfl

omit [NeZero m] [NeZero m'] in
lemma at_isCov [NeZero m] [NeZero m'] (S : exa_Sim 𝒟 m m') (α : Atom m 𝒟.L) : (S.at α).IsCov ↔ α.IsCov := by cases α <;> rfl

omit [NeZero m] [NeZero m'] in
lemma at_invB [NeZero m] [NeZero m'] (S : exa_Sim 𝒟 m m') (α : Atom m 𝒟.L) : (S.at α).inv = α.inv.image S.bC := by
  cases α with
  | seed s₀ =>
    rcases s₀ with e | Y | e
    · rfl
    · rfl
    · exact (Finset.image_singleton _ _).symm
  | _ => rfl

omit [NeZero m] [NeZero m'] in
lemma at_seed_iff [NeZero m] [NeZero m'] (S : exa_Sim 𝒟 m m') (α : Atom m 𝒟.L) (s' : Seed m' 𝒟.L) :
    S.at α = .seed s' ↔ ∃ s, α = .seed s ∧ S.sd s = s' := by
  cases α with
  | seed s₀ =>
    constructor
    · intro h1; exact ⟨s₀, rfl, Atom.seed.inj h1⟩
    · rintro ⟨s, h1, rfl⟩; rw [Atom.seed.inj h1]; rfl
  | _ =>
    constructor
    · intro h1; exact absurd h1 (by simp [exa_Sim.at])
    · rintro ⟨s, h1, -⟩; exact absurd h1 (by simp)

include h hα hN hD hs' in
lemma at_covSites : (S.at α).covSites = α.covSites.image S.F := by
  have hr := fun {Y} hY => raw_core hα (Y := Y) hY
  have hok := h.at_ok hα hN hD hs'
  cases α with
  | covB x A D k g =>
    obtain ⟨h0, h2, h3, h4⟩ := hN
    have hsub : A.1 ⊆ exa_covRead 𝒟 A.1 k g := Finset.subset_union_left
    change (exa_latSub S.s (m' * 𝒟.L) A).1.image _ = _
    rw [exa_Sim.exa_latSub_val hok.1]
    exact h.place_sites (hsub h0) h2 h3 (exa_label_short hD hs') (fun z hz => hr (Finset.mem_image_of_mem _ hz)) hsub
  | covW A D => exact hN.elim
  | _ => rfl

include h hα hN hD hs' in
lemma at_covInv : (S.at α).covInv = α.covInv.image S.bF := by
  have hok := h.at_ok hα hN hD hs'
  cases α with
  | covB x A D k g =>
    obtain ⟨h0, h2, h3, h4⟩ := hN
    change (exa_latInv S.s (m' * 𝒟.L) D).1.image _ = (D.1.image _).image _
    have h5 : (exa_latInv S.s (m' * 𝒟.L) D).1 = D.1.image (squareBond S.s) := Finset.inter_eq_left.2 hok.2
    rw [h5, Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun e he => ?_
    exact (exa_Sim.exa_bF_fits hok.1.fits (h4 e he).1).symm
  | covW A D => exact hN.elim
  | _ => rfl

include h hα hN hD hs' in
lemma at_oldAnchor (hO : α.IsOld) : 𝒟.oldAnchor m' (S.at α) = S.C (𝒟.oldAnchor m α) ∧ 𝒟.oldAnchor m α ∈ 𝒟.supp m α := by
  cases α with
  | oldB x A k =>
    have h1 : blockOfFine m 𝒟.L x ∈ 𝒟.raw m (.oldB x A k) := by
      refine Finset.mem_image.2 ⟨(0, 0), hN.1, ?_⟩
      rw [exa_proj_zero, add_zero]
    refine ⟨h.blk (raw_core hα h1), Finset.mem_filter.2 ⟨Finset.mem_univ _, _, h1, ?_⟩⟩
    exact (torusSiteDist_self m _).le.trans (Nat.zero_le _)
  | oldW x A => exact hN.elim
  | _ => exact hO.elim

/-! ### 4. Freedom -/

include h hα in
/-- **A free atom is carried to a free atom.** -/
lemma at_free {P : Finset (Seed m 𝒟.L)} {P' : Finset (Seed m' 𝒟.L)} (hP : S.AgP P P') (hf : 𝒟.Free m P α) :
    𝒟.Free m' P' (S.at α) := by
  have hr := fun {Y} hY => h.In (k := 3) (by norm_num) (raw_core hα (Y := Y) hY)
  have h1 : ∀ Y : TorusSite m, blockOfFine m 𝒟.L (blockCorner m 𝒟.L Y) = Y := fun Y => vac_blockOf_corner Y
  have hblock : ∀ {r : ℝ}, r ≤ 40 → ∀ {Y}, S.In 3 Y → ¬𝒟.near m P r (blockSites m 𝒟.L Y) →
      ¬𝒟.near m' P' r (blockSites m' 𝒟.L (S.C Y)) := fun hr40 Y hY hn hn' => hn (by
    rw [exa_Sim.exa_blockSites_image (S.exa_mono (by omega) hY)] at hn'
    exact (exa_Sim.exa_near_iff hP hr40 le_rfl fun x hx => by
      unfold exa_Sim.D; rw [exa_Sim.exa_mem_block.1 hx]; exact hY).1 hn')
  have hcr : ∀ {E : CoarseRow m}, S.In 3 (coarseTurn m E.1 E.2.2) →
      ¬𝒟.near m P 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2)) →
      ¬𝒟.near m' P' 5 (blockSites m' 𝒟.L (coarseTurn m' (S.cr E).1 (S.cr E).2.2)) := fun {E} hE hn => by
    have h2 := hblock (r := 5) (by norm_num) hE hn
    have h3 : coarseTurn m' (S.cr E).1 (S.cr E).2.2 = S.C (coarseTurn m E.1 E.2.2) := S.exa_turn_rC E.1 E.2.2
    rwa [h3]
  cases α with
  | vac i =>
    have h2 := hr (Finset.mem_singleton_self _)
    rcases i with (i | E | i | x | x)
    · refine fun hn => hf ((exa_Sim.exa_near_row hP (by norm_num) (i := i) ?_).1 hn)
      rcases i with f | o
      · exact h2
      · rw [show exa_site 𝒟 m (.inr o) = coarseTurn m o.1 o.2 from rfl, ← h1 (coarseTurn m o.1 o.2)]; exact h2
    · refine hcr ?_ hf
      rw [← h1 (coarseTurn m E.1 E.2.2)]; exact h2
    · refine fun hn => hf ((exa_Sim.exa_near_row hP (by norm_num) (i := i) ?_).1 hn)
      rcases i with f | o
      · exact h2
      · rw [show exa_site 𝒟 m (.inr o) = coarseTurn m o.1 o.2 from rfl, ← h1 (coarseTurn m o.1 o.2)]; exact h2
    · exact fun hn => hf ((exa_Sim.exa_near_one hP (by norm_num) h2).1 hn)
    · exact fun hn => hf ((exa_Sim.exa_hole_iff hP h2).1 hn)
  | defect E => exact hcr (hr (Finset.mem_singleton_self _)) hf
  | edge e =>
    have h2 : ∀ z ∈ seedSites m 𝒟.L (.inl e), S.D 3 z := fun z hz => hr (Finset.mem_image_of_mem _ hz)
    refine fun hn => hf ((exa_Sim.exa_near_iff hP (by norm_num) le_rfl h2).1 ?_)
    rw [← exa_Sim.exa_sd_image fun z hz => S.exa_Dmono (by omega) (h2 z hz)]
    exact hn
  | noise Y => exact hblock (by norm_num) (hr (Finset.mem_singleton_self _)) hf
  | chart x => exact fun hn => hf ((exa_Sim.exa_hole_iff hP (hr (Finset.mem_singleton_self _))).1 hn)
  | _ => exact trivial

end exa_Fit

end PCMMassGap
