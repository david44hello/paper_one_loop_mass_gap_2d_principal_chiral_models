-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactAtom30B
import Mathlib

/-!
# Section 3, the gas of one step: the value of a letter along a local similarity
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

lemma exa_box_start {n : ℕ} [NeZero n] (a b : TorusSite n) : a ∈ boxPath n a b :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ⟨by simp [btw, zmodDist_self], Or.inl rfl⟩⟩

lemma exa_box_end {n : ℕ} [NeZero n] (a b : TorusSite n) : b ∈ boxPath n a b :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ⟨by simp [btw, zmodDist_self], Or.inr rfl⟩⟩

namespace exa_Sim

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m m' : ℕ} [NeZero m] [NeZero m'] {S : exa_Sim 𝒟 m m'}
  {P : Finset (Seed m 𝒟.L)} {P' : Finset (Seed m' 𝒟.L)} {V : TorusConfig M m} {V' : TorusConfig M m'}
  {u : TorusConfig M (m * 𝒟.L)} {u' : TorusConfig M (m' * 𝒟.L)} {Z : GasData.Field M m 𝒟.L}
  {Z' : GasData.Field M m' 𝒟.L} {tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L} {tag' : TorusSite m' → Fin 𝒟.L × Fin 𝒟.L}

/-- An input seed near a site. -/
lemma exa_edge_near (hP : S.AgP P P') {x : TorusSite (m * 𝒟.L)} (hx : S.D 3 x) :
    (∃ e, 𝒟.inSeed m' P' e ∧ SeedWithin m' 𝒟.L 𝒟.R {S.F x} (.inl e)) ↔
      ∃ e, 𝒟.inSeed m P e ∧ SeedWithin m 𝒟.L 𝒟.R {x} (.inl e) := by
  have key : ∀ {n : ℕ} [NeZero n] (P : Finset (Seed n 𝒟.L)) (x : TorusSite (n * 𝒟.L)),
      (∃ e, 𝒟.inSeed n P e ∧ SeedWithin n 𝒟.L 𝒟.R {x} (.inl e)) ↔
        𝒟.near n (P.filter fun s => s.isLeft) 1 {x} := by
    intro n _ P x
    unfold GasData.near
    rw [one_mul]
    constructor
    · rintro ⟨e, h1, h2⟩
      exact ⟨.inl e, Finset.mem_filter.2 ⟨h1, rfl⟩, h2⟩
    · rintro ⟨s, h1, h2⟩
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
      rcases s with e | s
      · exact ⟨e, h3, h2⟩
      · simp at h4
  have hP' : S.AgP (P.filter fun s => s.isLeft) (P'.filter fun s => s.isLeft) := by
    intro s z hz hzD
    rw [Finset.mem_filter, Finset.mem_filter, hP s z hz hzD]
    refine and_congr_right fun _ => ?_
    rcases s with e | s <;> simp [sd]
  rw [key, key]
  exact exa_near_one hP' (by norm_num) hx

omit [NeZero m] [NeZero m'] in
/-- A pair part is transported, if its kernels and its matrices are. -/
lemma exa_pairPart_tr {n n' l l' : ℕ} [NeZero n] [NeZero n'] {k₁ k₂ : TorusSite n → ℝ} {k₁' k₂' : TorusSite n' → ℝ}
    {site : TorusSite n → TorusSite l} {site' : TorusSite n' → TorusSite l'}
    {A : TorusSite n → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {A' : TorusSite n' → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (F : TorusSite l → TorusSite l') (r : TorusSite n → TorusSite n') (J : Finset (TorusSite l))
    (hF : ∀ a ∈ J, ∀ b ∈ J, F a = F b → a = b) (hr : ∀ y, site y ∈ J → site' (r y) = F (site y))
    (hinj : ∀ y z, site y ∈ J → site z ∈ J → r y = r z → y = z)
    (hsurj : ∀ y', site' y' ∈ J.image F → ∃ y, site y ∈ J ∧ r y = y')
    (hk : ∀ y, site y ∈ J → k₁' (r y) = k₁ y ∧ k₂' (r y) = k₂ y) (hA : ∀ y, site y ∈ J → A' (r y) = A y) :
    GasData.pairPart k₁' k₂' site' A' (J.image F) = GasData.pairPart k₁ k₂ site A J := by
  unfold GasData.pairPart
  exact exa_pairPart F r site site' J hF hr hinj hsurj
    (fun y z => StepModel.rowWeight ^ 2 / 2 * (k₁ y * k₁ z - k₂ y * k₂ z) * frobInner (A y) (A z))
    (fun y z => StepModel.rowWeight ^ 2 / 2 * (k₁' y * k₁' z - k₂' y * k₂' z) * frobInner (A' y) (A' z))
    fun y z hy hz => by rw [(hk y hy).1, (hk y hy).2, (hk z hz).1, (hk z hz).2, hA y hy, hA z hz]

section Tails

variable {q : TorusConfig M (m * 𝒟.L)} {q' : TorusConfig M (m' * 𝒟.L)}

lemma exa_inTailAt (hP : S.AgP P P') (hq : S.AgF 6 q q') {f : FineRow m 𝒟.L} {J : Finset (TorusSite (m * 𝒟.L))}
    {far : Bool} (hok : S.Ok (.inTail f J far)) (hf : S.D 9 (fineTurn m 𝒟.L f.1 f.2.2)) (hJ : ∀ x ∈ J, S.D 9 x) :
    𝒟.inTailAt m' P' q' (S.fr f) (J.image S.F) far = 𝒟.inTailAt m P q f J far := by
  have h1 : fineTurn m' 𝒟.L (S.fr f).1 (S.fr f).2.2 = S.F (fineTurn m 𝒟.L f.1 f.2.2) := S.exa_turn_rF _ _
  unfold GasData.inTailAt
  rw [h1]
  refine if_congr (and_congr Iff.rfl (imp_congr (exa_edge_near hP (S.exa_Dmono (by omega) hf))
    (exa_fineMask hq (S.exa_Dmono (by omega) hf)))) ?_ rfl
  congr 1
  refine exa_pairPart_tr S.F (S.rF f.1) J (exa_injOn hJ) (fun y _ => S.exa_turn_rF _ _)
    (fun y z hy hz h => S.exa_rF_inj (hJ _ hy) (hJ _ hz) h) (fun y' hy' => ?_) hok (fun y hy => ?_)
  · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hy'
    obtain ⟨y, rfl⟩ := (vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m * 𝒟.L)) f.1).surjective x
    refine ⟨y, hx, (vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m' * 𝒟.L)) (vac_mul S.s f.1)).injective ?_⟩
    exact (S.exa_turn_rF f.1 y).trans hxy
  · exact congrArg M.ρ ((congrArg q' (S.exa_turn_rF f.1 y)).trans (hq _ (S.exa_Dmono (by omega) (hJ _ hy))))

lemma exa_outTailAt (hV : S.AgC 0 V V') {τ τ' : ℝ} (hT : S.TauAg τ τ' V V') {E : CoarseRow m} {J : Finset (TorusSite m)}
    {far : Bool} (hok : S.Ok (.outTail E J far)) (hE : S.In 1 (coarseTurn m E.1 E.2.2)) (hJ : ∀ x ∈ J, S.In 0 x) :
    𝒟.outTailAt m' τ' V' (S.cr E) (J.image S.C) far = 𝒟.outTailAt m τ V E J far := by
  unfold GasData.outTailAt
  refine if_congr (and_congr_right fun h2 => hT.mask E h2 hE) ?_ rfl
  congr 1
  refine exa_pairPart_tr S.C (S.rC E.1) J (fun a ha b hb => S.injC (hJ a ha) (hJ b hb))
    (fun y _ => S.exa_turn_rC _ _)
    (fun y z hy hz h => S.exa_rC_inj (hJ _ hy) (hJ _ hz) h) (fun y' hy' => ?_) hok (fun y hy => ?_)
  · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hy'
    obtain ⟨y, rfl⟩ := (vac_turn (0 : ZMod m) E.1).surjective x
    refine ⟨y, hx, (vac_turn (0 : ZMod m') (vac_mul S.s E.1)).injective ?_⟩
    exact (S.exa_turn_rC E.1 y).trans hxy
  · exact congrArg M.ρ ((congrArg V' (S.exa_turn_rC E.1 y)).trans (hV _ (hJ _ hy)))

lemma exa_freeNoise (hwt : ∀ (g : Fin 8) (p : Fin 𝒟.L × Fin 𝒟.L), 𝒟.spec.b_wt (vac_blk g p) = 𝒟.spec.b_wt p)
    (hV : S.AgC 0 V V') (hq : S.AgF 6 q q') {Y : TorusSite m} (hY : S.In 6 Y) :
    𝒟.freeNoise m' V' q' (S.C Y) = 𝒟.freeNoise m V q Y := by
  unfold GasData.freeNoise
  refine if_congr (S.exa_inObsTube hwt hq hY) ?_ rfl
  rw [S.exa_projError hwt hq Y hY, S.exa_blockMean hwt hq Y hY, hV Y (S.exa_mono (Nat.zero_le _) hY)]

end Tails

/-- **Values of the letters.** If the data agree near the sites that a letter reads, then the letter and its image
have the same value. -/
theorem exa_atomVal (h : S.Ag P P' V V' u u' Z Z') (ht : S.AgT tag tag') (hinv : exa_Inv 𝒟) {τ τ' : ℝ}
    (hT : S.TauAg τ τ' V V') (α : Atom m 𝒟.L) (hok : S.Ok α) (hr : ∀ Y ∈ 𝒟.raw m α, S.In 9 Y) :
    𝒟.atomVal m' τ' P' V' u' tag' Z' (S.at α) = 𝒟.atomVal m τ P V u tag Z α := by
  have hq := exa_spins h
  have hξ := exa_ang h
  have hR := S.exa_Rpos
  have hblk : ∀ Y : TorusSite m, blockOfFine m 𝒟.L (blockCorner m 𝒟.L Y) = Y := fun Y => vac_blockOf_corner Y
  cases α with
  | seed s₀ => rfl
  | vac i =>
    have h0 : S.In 9 (StepModel.vacAnchor m i) := hr _ (Finset.mem_singleton_self _)
    have h1 : StepModel.vacAnchor m' (S.idx i) = S.C (StepModel.vacAnchor m i) := by
      unfold StepModel.vacAnchor
      rcases i with ((f | o) | E | (f | o) | x | x)
      · exact exa_site_row (i := .inl f) (S.exa_mono (Nat.zero_le _) h0)
      · change blockOfFine m' 𝒟.L (blockCorner m' 𝒟.L (coarseTurn m' (S.ob o).1 (S.ob o).2)) = S.C _
        rw [vac_blockOf_corner]
        exact (S.exa_turn_rC _ _).trans (congrArg S.C (hblk _).symm)
      · change blockOfFine m' 𝒟.L (blockCorner m' 𝒟.L (coarseTurn m' (S.cr E).1 (S.cr E).2.2)) = S.C _
        rw [vac_blockOf_corner]
        exact (S.exa_turn_rC _ _).trans (congrArg S.C (hblk _).symm)
      · exact exa_site_row (i := .inl f) (S.exa_mono (Nat.zero_le _) h0)
      · change blockOfFine m' 𝒟.L (blockCorner m' 𝒟.L (coarseTurn m' (S.ob o).1 (S.ob o).2)) = S.C _
        rw [vac_blockOf_corner]
        exact (S.exa_turn_rC _ _).trans (congrArg S.C (hblk _).symm)
      · exact S.exa_blk h0
      · exact S.exa_blk h0
    simp only [«at», GasData.atomVal]
    rw [exa_vertexAt hinv h.wt h.V hq hξ (exa_mean h) i (S.exa_mono (by omega) h0), h1,
      exa_blockBall h0 (by omega), exa_cutOn hξ fun x hx => S.exa_Dmono (by omega) (exa_blockBall_D h0 (by omega) x hx)]
  | defect E =>
    have h0 : S.In 9 (coarseTurn m E.1 E.2.2) := hr _ (Finset.mem_singleton_self _)
    have h1 : coarseTurn m' (S.cr E).1 (S.cr E).2.2 = S.C (coarseTurn m E.1 E.2.2) := S.exa_turn_rC _ _
    simp only [«at», GasData.atomVal]
    rw [exa_defectAt h.wt h.V hq hT ht (S.exa_mono (by omega) h0), h1,
      exa_blockBall h0 (by omega), exa_cutOn hξ fun x hx => S.exa_Dmono (by omega) (exa_blockBall_D h0 (by omega) x hx)]
  | inTail f J far =>
    have h0 : S.D 9 (fineTurn m 𝒟.L f.1 f.2.2) := hr _ (Finset.mem_insert_self _ _)
    have hJ : ∀ x ∈ J, S.D 9 x := fun x hx => hr _ (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨x, hx, exa_box_end _ _⟩))
    have h1 : fineTurn m' 𝒟.L (S.fr f).1 (S.fr f).2.2 = S.F (fineTurn m 𝒟.L f.1 f.2.2) := S.exa_turn_rF _ _
    simp only [«at», GasData.atomVal]
    rw [exa_inTailAt h.P hq hok h0 hJ, h1, exa_fball h0 (by omega), ← Finset.image_union,
      exa_attach h (j := 6) (by omega) hξ]
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact S.exa_Dmono (by omega) (hJ x hx)
    · exact S.exa_Dmono (by omega) (S.exa_stepD h0 (((Finset.mem_filter.1 hx).2).trans (by omega)))
  | outTail E J far =>
    have h0 : S.In 9 (coarseTurn m E.1 E.2.2) := hr _ (Finset.mem_insert_self _ _)
    have hJ : ∀ x ∈ J, S.In 9 x := fun x hx => hr _ (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨x, hx, exa_box_end _ _⟩))
    simp only [«at», GasData.atomVal]
    rw [exa_outTailAt h.V hT hok (S.exa_mono (by omega) h0) fun x hx => S.exa_mono (by omega) (hJ x hx)]
  | theta x =>
    have h0 : S.D 9 x := hr _ (Finset.mem_singleton_self _)
    have hF : S.Fits x (latticeBall 1) := exa_fits_ball (S.exa_Dmono (by omega) h0) (by omega)
    have hX : ∀ z ∈ latticeBall 1, S.D 6 (x + projTorus (m * 𝒟.L) z) := fun z hz =>
      S.exa_Dmono (by omega) (S.exa_stepD h0 ((exa_near_shift x z).trans ((exa_mem_ball.1 hz).trans (by omega))))
    have h1 : 𝒟.latGate m' P' (𝒟.spins m' P' V' u' Z') (S.F x) (latticeBall 1) =
        𝒟.latGate m P (𝒟.spins m P V u Z) x (latticeBall 1) := by
      rw [← exa_latGate h.P (by omega) hq hF hX, exa_ball_square]
    simp only [«at», GasData.atomVal]
    rw [h1, exa_compS hq (S.exa_Dmono (by omega) h0), exa_fball h0 (by omega), exa_attach h (j := 6) (by omega) hξ]
    exact fun y hy => S.exa_Dmono (by omega) (S.exa_stepD h0 (((Finset.mem_filter.1 hy).2).trans (by omega)))
  | oldB x X k =>
    have hok' : S.LabelOk x X.1 k := hok
    have hX : ∀ z ∈ X.1, S.D 6 (x + projTorus (m * 𝒟.L) z) := fun z hz =>
      S.exa_Dmono (by omega) (hr _ (Finset.mem_image_of_mem _ hz))
    simp only [«at», GasData.atomVal]
    rw [exa_latSub_val hok', exa_fin_val hok', exa_place_image hok'.fits, exa_latGate h.P (by omega) hq hok'.fits hX,
      hinv.err_sq, hinv.err_loc X.1 k _ _ (exa_anch_fits hq hok'.fits hX), propext hok'.short,
      exa_attach h (j := 6) (by omega) hξ]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    exact hX z hz
  | oldW x X =>
    have hX : ∀ y ∈ X, S.D 6 y := fun y hy => S.exa_Dmono (by omega) (hr _ (Finset.mem_image_of_mem _ hy))
    have h1 : ∀ k, 𝒟.S.err.wind (m' * 𝒟.L) (S.F x) (X.image S.F) k (𝒟.spins m' P' V' u' Z') =
        𝒟.S.err.wind (m * 𝒟.L) x X k (𝒟.spins m P V u Z) := fun k => hok k _ _ fun y hy => hq y (hX y hy)
    simp only [«at», GasData.atomVal, h1]
    rw [exa_torGate h.P (by omega) hq hX, exa_attach h (j := 6) (by omega) hξ hX]
  | lin x =>
    have h0 : S.D 9 x := hr _ (Finset.mem_singleton_self _)
    simp only [«at», GasData.atomVal]
    rw [exa_gradRow (exa_statRow h) x (S.exa_Dmono (by omega) h0)]
    simp only [h.Z x (S.exa_Dmono (by omega) h0), exa_hole_iff h.P (S.exa_Dmono (by omega) h0)]
  | quad J =>
    have hJ : ∀ x ∈ J, S.D 5 x := fun x hx => S.exa_Dmono (by omega) (hr _ (Finset.mem_image_of_mem _ hx))
    simp only [«at», GasData.atomVal]
    rw [exa_quadAt h.P h.Z hJ]
  | det J =>
    have hJ : ∀ x ∈ J, S.D 5 x := fun x hx => S.exa_Dmono (by omega) (hr _ (Finset.mem_image_of_mem _ hx))
    simp only [«at», GasData.atomVal]
    rw [exa_detAt h.P hJ]
  | edge e =>
    have h1 : S.D 9 (bondEnd1 e) := hr _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
    have h2 : S.D 9 (bondEnd2 e) := hr _ (Finset.mem_image_of_mem _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    simp only [«at», GasData.atomVal]
    rw [exa_chord_bF hq (S.exa_Dmono (by omega) h1) (S.exa_Dmono (by omega) h2)]
  | noise Y =>
    have h0 : S.In 9 Y := hr _ (Finset.mem_singleton_self _)
    simp only [«at», GasData.atomVal]
    rw [exa_freeNoise h.wt h.V hq (S.exa_mono (by omega) h0)]
  | chart x =>
    have h0 : S.D 9 x := hr _ (Finset.mem_singleton_self _)
    simp only [«at», GasData.atomVal]
    rw [hξ x (S.exa_Dmono (by omega) h0)]
  | covB x X D k g =>
    have hok' : S.LabelOk x X.1 k := hok.1
    have hD : (exa_latInv S.s (m' * 𝒟.L) D).1 = D.1.image (squareBond S.s) := Finset.inter_eq_left.2 hok.2
    have hX : ∀ z ∈ X.1, S.D 6 (x + projTorus (m * 𝒟.L) z) := fun z hz =>
      S.exa_Dmono (by omega) (hr _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hz)))
    simp only [«at», GasData.atomVal]
    rw [exa_latSub_val hok', exa_fin_val hok', hD, exa_place_image hok'.fits,
      hinv.cov_sq, hinv.cov_loc X.1 D.1 k _ _ (exa_anch_fits hq hok'.fits hX), propext hok'.short,
      exa_attach h (j := 6) (by omega) hξ]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    exact hX z hz
  | covW X D =>
    have hX : ∀ y ∈ X, S.D 6 y := fun y hy => S.exa_Dmono (by omega)
      (hr _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hy)))
    have h1 : ∀ k, 𝒟.S.cov.wind (m' * 𝒟.L) (X.image S.F) (D.image S.bF) k (𝒟.spins m' P' V' u' Z') =
        𝒟.S.cov.wind (m * 𝒟.L) X D k (𝒟.spins m P V u Z) := fun k => hok k _ _ fun y hy => hq y (hX y hy)
    simp only [«at», GasData.atomVal, h1]
    rw [exa_attach h (j := 6) (by omega) hξ hX]

end exa_Sim

end PCMMassGap
