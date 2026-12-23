-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactFamTr30B
public import PCMMassGap.Proofs.SectionThreeCoverMask30B
import Mathlib

/-!
# Section 3, the gas of one step: transport of the atoms between two regions

`exa_Fit` describes two local similarities that are inverse to each other between a region `X` and a region `X'`.
An atom with complete support in `X` that neither winds nor reads far kernel images is carried to an atom with
complete support in `X'`, with the same load.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-! ### 1. Inverse turns -/

lemma exa_sq_inv (s : Fin 8) (z : LatticeSite) : squareSym (vac_inv s) (squareSym s z) = z := by
  rcases z with ⟨a, b⟩
  fin_cases s <;> simp [squareSym, vac_inv]

lemma exa_sq_inv' (s : Fin 8) (z : LatticeSite) : squareSym s (squareSym (vac_inv s) z) = z := by
  rcases z with ⟨a, b⟩
  fin_cases s <;> simp [squareSym, vac_inv]

lemma exa_bond_inv (s : Fin 8) (b : Bool) :
    latAdd (squareSym (vac_inv s) (squareBond s ((0, 0), b)).1)
        (squareBond (vac_inv s) ((0, 0), (squareBond s ((0, 0), b)).2)).1 = (0, 0) ∧
      (squareBond (vac_inv s) ((0, 0), (squareBond s ((0, 0), b)).2)).2 = b ∧
      (squareSym (vac_inv s) (squareBond s ((0, 0), b)).1 = (0, 0) ∨
        squareSym (vac_inv s) (squareBond s ((0, 0), b)).1 = exa_unit b) := by
  revert s b; decide

lemma exa_latAdd_assoc (a b c : LatticeSite) : latAdd (latAdd a b) c = latAdd a (latAdd b c) := by
  refine Prod.ext ?_ ?_ <;> simp only [latAdd] <;> ring

lemma exa_latAdd_zero (a : LatticeSite) : latAdd a (0, 0) = a := by
  refine Prod.ext ?_ ?_ <;> simp [latAdd]

lemma exa_sqB_inv (s : Fin 8) (e : LatticeBond) : squareBond (vac_inv s) (squareBond s e) = e := by
  obtain ⟨h1, h2, -⟩ := exa_bond_inv s e.2
  rw [exa_squareBond s e, exa_squareBond (vac_inv s)]
  simp only
  rw [exa_sq_add, exa_sq_inv, exa_latAdd_assoc, h1, exa_latAdd_zero, h2]

lemma exa_proj_add (n : ℕ) (u v : LatticeSite) : projTorus n (latAdd u v) = projTorus n u + projTorus n v := by
  refine Prod.ext ?_ ?_ <;> simp [projTorus, latAdd]

lemma exa_proj_zero (n : ℕ) : projTorus n (0, 0) = 0 := by simp [projTorus]

/-! ### 2. Two regions -/

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m m' : ℕ} [NeZero m] [NeZero m']

/-- The sites whose ball of radius `R'` lies in `X`. -/
def exa_Core (𝒟 : GasData M σ) {n : ℕ} (X : Finset (TorusSite n)) (Y : TorusSite n) : Prop :=
  ∀ Z, torusSiteDist n Y Z ≤ 𝒟.R' → Z ∈ X

lemma exa_Core.mem {n : ℕ} {X : Finset (TorusSite n)} {Y : TorusSite n} (h : exa_Core 𝒟 X Y) : Y ∈ X :=
  h Y (by rw [torusSiteDist_self]; exact Nat.zero_le _)

/-- A local similarity `S` that carries the region `X` to the region `X'`, with the inverse `S'`. -/
structure exa_Fit (S : exa_Sim 𝒟 m m') (S' : exa_Sim 𝒟 m' m) (X : Finset (TorusSite m)) (X' : Finset (TorusSite m')) :
    Prop where
  turn : S'.s = vac_inv S.s
  mem : ∀ {Y}, S.In 0 Y → Y ∈ X
  deep : ∀ {Y}, exa_Core 𝒟 X Y → S.In 60 Y
  map : ∀ {Y}, Y ∈ X → S.C Y ∈ X'
  inv : ∀ {Y}, Y ∈ X → S'.C (S.C Y) = Y
  invF : ∀ {x}, blockOfFine m 𝒟.L x ∈ X → S'.F (S.F x) = x
  dist : ∀ {Y Z}, Y ∈ X → Z ∈ X → torusSiteDist m' (S.C Y) (S.C Z) = torusSiteDist m Y Z
  core : ∀ {Y}, exa_Core 𝒟 X Y → exa_Core 𝒟 X' (S.C Y)
  box : ∀ {Y Z}, Y ∈ X → Z ∈ X → boxPath m Y Z ⊆ X → boxPath m' (S.C Y) (S.C Z) = (boxPath m Y Z).image S.C
  addX : ∀ {Y} (z : LatticeSite), latDistNat z (0, 0) ≤ 1 → Y ∈ X → Y + projTorus m z ∈ X →
    S.C (Y + projTorus m z) = S.C Y + projTorus m' (squareSym S.s z)
  tailF : ∀ (g : Fin 8) (i : Fin 4) {y₀ y}, exa_Core 𝒟 X (blockOfFine m 𝒟.L (fineTurn m 𝒟.L g y₀)) →
    exa_Core 𝒟 X (blockOfFine m 𝒟.L (fineTurn m 𝒟.L g y)) →
    (𝒟.cutModel fun r => 4 * r ≤ (m' : ℝ) * 𝒟.L).kerX m' (i, S.rF g y₀) (S.rF g y) =
      (𝒟.cutModel fun r => 4 * r ≤ (m : ℝ) * 𝒟.L).kerX m (i, y₀) y
  tailC : ∀ (g : Fin 8) (i : Fin 4) {y₀ y}, exa_Core 𝒟 X (coarseTurn m g y₀) → exa_Core 𝒟 X (coarseTurn m g y) →
    (𝒟.cutModel fun r => 4 * r ≤ (m' : ℝ) * 𝒟.L).kerX' m' (i, S.rC g y₀) (S.rC g y) =
      (𝒟.cutModel fun r => 4 * r ≤ (m : ℝ) * 𝒟.L).kerX' m (i, y₀) y

namespace exa_Fit

variable {S : exa_Sim 𝒟 m m'} {S' : exa_Sim 𝒟 m' m} {X : Finset (TorusSite m)} {X' : Finset (TorusSite m')}
  (h : exa_Fit S S' X X') (h' : exa_Fit S' S X' X)

include h in
lemma In {k : ℕ} (hk : k ≤ 60) {Y : TorusSite m} (hY : exa_Core 𝒟 X Y) : S.In k Y := S.exa_mono hk (h.deep hY)

include h in
lemma injC {Y Z : TorusSite m} (hY : Y ∈ X) (hZ : Z ∈ X) (hYZ : S.C Y = S.C Z) : Y = Z := by
  rw [← h.inv hY, ← h.inv hZ, hYZ]

include h h' in
lemma image_eq : X' = X.image S.C := by
  ext Y'
  constructor
  · exact fun hY => Finset.mem_image.2 ⟨S'.C Y', h'.map hY, h'.inv hY⟩
  · intro hY'
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hY'
    exact h.map hY

include h in
lemma image_inv {A : Finset (TorusSite m)} (hA : A ⊆ X) : (A.image S.C).image S'.C = A := by
  rw [Finset.image_image]
  refine (Finset.image_congr fun Y hY => ?_).trans Finset.image_id
  exact h.inv (hA hY)

include h in
lemma image_invF {A : Finset (TorusSite (m * 𝒟.L))} (hA : ∀ x ∈ A, exa_Core 𝒟 X (blockOfFine m 𝒟.L x)) :
    (A.image S.F).image S'.F = A := by
  rw [Finset.image_image]
  refine (Finset.image_congr fun x hx => ?_).trans Finset.image_id
  exact h.invF (hA x hx).mem

include h in
lemma blk {x : TorusSite (m * 𝒟.L)} (hx : exa_Core 𝒟 X (blockOfFine m 𝒟.L x)) :
    blockOfFine m' 𝒟.L (S.F x) = S.C (blockOfFine m 𝒟.L x) := S.exa_blk (k := 0) (h.In (Nat.zero_le _) hx)

include h in
lemma image_blk {A : Finset (TorusSite (m * 𝒟.L))} (hA : ∀ x ∈ A, exa_Core 𝒟 X (blockOfFine m 𝒟.L x)) :
    (A.image S.F).image (blockOfFine m' 𝒟.L) = (A.image (blockOfFine m 𝒟.L)).image S.C := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun x hx => h.blk (hA x hx)

include h in
lemma coreF {x : TorusSite (m * 𝒟.L)} (hx : exa_Core 𝒟 X (blockOfFine m 𝒟.L x)) :
    exa_Core 𝒟 X' (blockOfFine m' 𝒟.L (S.F x)) := by rw [h.blk hx]; exact h.core hx

/-! ### 3. Rows, bonds and seeds -/

include h in
lemma mul_inv (g : Fin 8) : vac_mul S'.s (vac_mul S.s g) = g := by
  rw [h.turn]; exact (vac_mulEquiv S.s).left_inv g

include h in
lemma fr_inv {f : FineRow m 𝒟.L} (hf : exa_Core 𝒟 X (blockOfFine m 𝒟.L (fineTurn m 𝒟.L f.1 f.2.2))) :
    S'.fr (S.fr f) = f := by
  have h1 := h.mul_inv f.1
  refine Prod.ext h1 (Prod.ext rfl ?_)
  change S'.rF (vac_mul S.s f.1) (S.rF f.1 f.2.2) = f.2.2
  have h2 := S'.exa_turn_rF (vac_mul S.s f.1) (S.rF f.1 f.2.2)
  rw [S.exa_turn_rF, h.invF hf.mem, h1] at h2
  exact (vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m * 𝒟.L)) f.1).injective h2

include h in
lemma cr_inv {E : CoarseRow m} (hE : exa_Core 𝒟 X (coarseTurn m E.1 E.2.2)) : S'.cr (S.cr E) = E := by
  have h1 := h.mul_inv E.1
  refine Prod.ext h1 (Prod.ext rfl ?_)
  change S'.rC (vac_mul S.s E.1) (S.rC E.1 E.2.2) = E.2.2
  have h2 := S'.exa_turn_rC (vac_mul S.s E.1) (S.rC E.1 E.2.2)
  rw [S.exa_turn_rC, h.inv hE.mem, h1] at h2
  exact (vac_turn (0 : ZMod m) E.1).injective h2

include h in
lemma ob_inv {o : ObsRow m} (ho : exa_Core 𝒟 X (coarseTurn m o.1 o.2)) : S'.ob (S.ob o) = o := by
  have h1 := h.mul_inv o.1
  refine Prod.ext h1 ?_
  change S'.rC (vac_mul S.s o.1) (S.rC o.1 o.2) = o.2
  have h2 := S'.exa_turn_rC (vac_mul S.s o.1) (S.rC o.1 o.2)
  rw [S.exa_turn_rC, h.inv ho.mem, h1] at h2
  exact (vac_turn (0 : ZMod m) o.1).injective h2

lemma exa_unit_small (S : exa_Sim 𝒟 m m') {z : LatticeSite} (hz : latDistNat z (0, 0) ≤ 1) :
    4 * latDistNat z (0, 0) ≤ m * 𝒟.L ∧ 4 * latDistNat z (0, 0) ≤ m' * 𝒟.L ∧ 4 * latDistNat z (0, 0) ≤ m ∧
      4 * latDistNat z (0, 0) ≤ m' := by
  have hR := S.exa_Rpos
  have h1 := exa_Sim.exa_small S.per S.sc (z := z) (by omega)
  have h2 := exa_Sim.exa_small S.per' S.sc (z := z) (by omega)
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

include h in
lemma bF_inv {e : TorusBond (m * 𝒟.L)} (h1 : exa_Core 𝒟 X (blockOfFine m 𝒟.L (bondEnd1 e)))
    (h2 : exa_Core 𝒟 X (blockOfFine m 𝒟.L (bondEnd2 e))) : S'.bF (S.bF e) = e := by
  obtain ⟨k1, k2, k3⟩ := exa_bond_inv S.s e.2
  set c := (squareBond S.s ((0, 0), e.2)).1 with hc
  set z := squareSym (vac_inv S.s) c with hz
  have hcz : squareSym S.s z = c := exa_sq_inv' S.s c
  have hzs : latDistNat z (0, 0) ≤ 1 := by
    rcases k3 with k | k
    · rw [k]; decide
    · rw [k, exa_Sim.exa_unit_dist]
  have hzD : exa_Core 𝒟 X (blockOfFine m 𝒟.L (e.1 + projTorus (m * 𝒟.L) z)) := by
    rcases k3 with k | k
    · rw [k, exa_proj_zero, add_zero]; exact h1
    · rw [k, ← exa_step_eq]; exact h2
  have hs := exa_unit_small S hzs
  have h3 : S.F e.1 + projTorus (m' * 𝒟.L) c = S.F (e.1 + projTorus (m * 𝒟.L) z) := by
    rw [S.exa_addF0 (x := e.1) z (h.In (Nat.zero_le _) h1) (h.In (Nat.zero_le _) hzD) hs.1 hs.2.1, hcz]
  have h4 : S.bF e = (S.F (e.1 + projTorus (m * 𝒟.L) z), (squareBond S.s ((0, 0), e.2)).2) := Prod.ext h3 rfl
  rw [h4]
  unfold exa_Sim.bF exa_bond
  simp only
  rw [h.invF hzD.mem, h.turn]
  refine Prod.ext ?_ k2
  simp only
  rw [add_assoc, ← exa_proj_add, k1, exa_proj_zero, add_zero]

include h in
lemma bC_inv {e : TorusBond m} (h1 : bondEnd1 e ∈ X) (h2 : bondEnd2 e ∈ X) : S'.bC (S.bC e) = e := by
  obtain ⟨k1, k2, k3⟩ := exa_bond_inv S.s e.2
  set c := (squareBond S.s ((0, 0), e.2)).1 with hc
  set z := squareSym (vac_inv S.s) c with hz
  have hcz : squareSym S.s z = c := exa_sq_inv' S.s c
  have hzs : latDistNat z (0, 0) ≤ 1 := by
    rcases k3 with k | k
    · rw [k]; decide
    · rw [k, exa_Sim.exa_unit_dist]
  have hzD : e.1 + projTorus m z ∈ X := by
    rcases k3 with k | k
    · rw [k, exa_proj_zero, add_zero]; exact h1
    · rw [k, ← exa_step_eq]; exact h2
  have h3 : S.C e.1 + projTorus m' c = S.C (e.1 + projTorus m z) := by
    rw [h.addX (Y := e.1) z hzs h1 hzD, hcz]
  have h4 : S.bC e = (S.C (e.1 + projTorus m z), (squareBond S.s ((0, 0), e.2)).2) := Prod.ext h3 rfl
  rw [h4]
  unfold exa_Sim.bC exa_bond
  simp only
  rw [h.inv hzD, h.turn]
  refine Prod.ext ?_ k2
  simp only
  rw [add_assoc, ← exa_proj_add, k1, exa_proj_zero, add_zero]

include h in
/-- The ends of a bond of the region are carried along. -/
lemma bC_ends {e : TorusBond m} (h1 : bondEnd1 e ∈ X) (h2 : bondEnd2 e ∈ X) :
    ({bondEnd1 (S.bC e), bondEnd2 (S.bC e)} : Finset (TorusSite m')) = {S.C (bondEnd1 e), S.C (bondEnd2 e)} := by
  rw [exa_step_eq] at h2
  rw [show bondEnd2 e = e.1 + projTorus _ (exa_unit e.2) from exa_step_eq e, show bondEnd1 e = e.1 from rfl,
    h.addX (Y := e.1) _ (exa_Sim.exa_unit_dist _).le h1 h2]
  exact exa_bond_ends _ _ _

include h in
lemma bC_injX {e f : TorusBond m} (he : e.1 ∈ X) (hf : f.1 ∈ X) (hef : S.bC e = S.bC f) : e = f := by
  have h2 := exa_bond_inj S.s e.2 f.2 (show (S.bC e).2 = (S.bC f).2 by rw [hef])
  have h3 : S.C e.1 = S.C f.1 := by
    have h4 := congrArg Prod.fst hef
    simp only [exa_Sim.bC, exa_bond, h2] at h4
    exact add_right_cancel h4
  exact Prod.ext (h.injC he hf h3) h2

/-- All sites of a seed are deep. -/
def SeedCore (X : Finset (TorusSite m)) (s₀ : Seed m 𝒟.L) : Prop :=
  ∀ z ∈ seedSites m 𝒟.L s₀, exa_Core 𝒟 X (blockOfFine m 𝒟.L z)

include h in
lemma sd_inv {s₀ : Seed m 𝒟.L} (hs : SeedCore X s₀) : S'.sd (S.sd s₀) = s₀ := by
  rcases s₀ with e | Y | e
  · exact congrArg Sum.inl (h.bF_inv (hs _ (Finset.mem_insert_self _ _))
      (hs _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  · have h1 := hs (blockCorner m 𝒟.L Y) (exa_Sim.exa_mem_block.2 (vac_blockOf_corner Y))
    rw [vac_blockOf_corner] at h1
    exact congrArg (fun Y => Sum.inr (Sum.inl Y)) (h.inv h1.mem)
  · have h1 := hs (blockCorner m 𝒟.L (bondEnd1 e)) (exa_Sim.exa_mem_outSeed.2 (by
      rw [vac_blockOf_corner]; exact Finset.mem_insert_self _ _))
    have h2 := hs (blockCorner m 𝒟.L (bondEnd2 e)) (exa_Sim.exa_mem_outSeed.2 (by
      rw [vac_blockOf_corner]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    rw [vac_blockOf_corner] at h1 h2
    exact congrArg (fun e => Sum.inr (Sum.inr e)) (h.bC_inv h1.mem h2.mem)

end exa_Fit

end PCMMassGap
