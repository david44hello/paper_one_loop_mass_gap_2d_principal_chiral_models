-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactCoreTr30B
import Mathlib

/-!
# Section 3, the gas of one step: locality of the letters and of the core

The identity is a local similarity. So a letter does not change, if the pattern, the output spins, the frozen
spins, the tags and the Gaussian field change only far from its raw support.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

section Id

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (h𝒟 : exa_Scales 𝒟) {m : ℕ} [NeZero m] (hm : 64 * 𝒟.R ≤ m)
  (B : Finset (TorusSite m)) (Rad : ℕ)

lemma exa_rowF_id {n L : ℕ} (g : Fin 8) (y : TorusSite (n * L)) :
    exa_rowF (m := n) (m' := n) 0 id g y = y := by
  unfold exa_rowF
  rw [vac_zero_mul]
  exact (vac_turn _ g).symm_apply_apply y

lemma exa_rowC_id {n : ℕ} (g : Fin 8) (y : TorusSite n) : exa_rowC (m := n) (m' := n) 0 id g y = y := by
  unfold exa_rowC
  rw [vac_zero_mul]
  exact (vac_turn _ g).symm_apply_apply y

/-- The identity as a local similarity, with the distance to the set `B` as depth. -/
noncomputable def exa_idSim : exa_Sim 𝒟 m m where
  s := 0
  F := id
  C := id
  In k Y := ∃ b ∈ B, torusSiteDist m b Y + k * exa_e 𝒟 ≤ Rad
  sc := h𝒟
  per := hm
  per' := hm
  mono := by
    rintro k Y ⟨b, hb, h⟩
    exact ⟨b, hb, by rw [Nat.add_mul] at h; omega⟩
  step := by
    rintro k Y Z ⟨b, hb, h⟩ hd
    have := torusSiteDist_triangle m b Y Z
    exact ⟨b, hb, by rw [Nat.add_mul, one_mul] at h; omega⟩
  pt := fun _ p => rfl
  injC := fun _ _ h => h
  surjC := fun {_ Y'} _ _ => ⟨Y', rfl, rfl⟩
  distF := fun _ _ => rfl
  distC := fun _ _ => rfl
  addF := fun g _ z _ _ _ _ => by rw [vac_zero_mul, exa_rowF_id]; rfl
  addC := fun g _ z _ _ _ _ => by rw [vac_zero_mul, exa_rowC_id]; rfl
  kX := fun g i {_ _} _ _ => by rw [exa_rowF_id, exa_rowF_id]
  kX' := fun g i {_ _} _ _ => by rw [exa_rowC_id, exa_rowC_id]
  kMf := fun g i j {_ _} _ _ => by rw [exa_rowF_id, exa_rowC_id]
  kMc := fun g j {_ _} _ _ => by rw [exa_rowC_id, exa_rowC_id]
  prec := fun _ _ => rfl

lemma exa_bond_zero {n : ℕ} (x : TorusSite n) (b : Bool) : exa_bond 0 x b = (x, b) := by
  have h : squareBond 0 ((0, 0), b) = ((0, 0), b) := by revert b; decide
  unfold exa_bond
  rw [h]
  simp [projTorus]

lemma exa_sq_zero (z : LatticeSite) : squareSym 0 z = z := rfl

lemma exa_sqB_zero (e : LatticeBond) : squareBond 0 e = e := by
  rw [exa_squareBond]
  have h : squareBond 0 ((0, 0), e.2) = ((0, 0), e.2) := by generalize e.2 = b; revert b; decide
  rw [h, exa_sq_zero]
  simp [latAdd]

variable {h𝒟 hm B Rad}

lemma exa_id_bF (e : TorusBond (m * 𝒟.L)) : (exa_idSim h𝒟 hm B Rad).bF e = e := exa_bond_zero e.1 e.2

lemma exa_id_sd (s : Seed m 𝒟.L) : (exa_idSim h𝒟 hm B Rad).sd s = s := by
  rcases s with e | Y | e
  · exact congrArg Sum.inl (exa_bond_zero e.1 e.2)
  · rfl
  · exact congrArg (fun e => Sum.inr (Sum.inr e)) (exa_bond_zero e.1 e.2)

lemma exa_id_fr (f : FineRow m 𝒟.L) : (exa_idSim h𝒟 hm B Rad).fr f = f := by
  refine Prod.ext (vac_zero_mul f.1) (Prod.ext rfl (exa_rowF_id f.1 f.2.2))

lemma exa_id_cr (f : CoarseRow m) : (exa_idSim h𝒟 hm B Rad).cr f = f :=
  Prod.ext (vac_zero_mul f.1) (Prod.ext rfl (exa_rowC_id f.1 f.2.2))

lemma exa_id_ob (f : ObsRow m) : (exa_idSim h𝒟 hm B Rad).ob f = f :=
  Prod.ext (vac_zero_mul f.1) (exa_rowC_id f.1 f.2)

lemma exa_id_latSub (X : LatSub (m * 𝒟.L)) : exa_latSub 0 (m * 𝒟.L) X = X := by
  refine Subtype.ext ?_
  change X.1.image (squareSym 0) ∩ latticeBall (m * 𝒟.L) = X.1
  rw [show squareSym 0 = id from funext exa_sq_zero, Finset.image_id]
  exact Finset.inter_eq_left.2 (Finset.mem_powerset.1 X.2)

lemma exa_id_latInv (D : LatInv (m * 𝒟.L)) : exa_latInv 0 (m * 𝒟.L) D = D := by
  refine Subtype.ext ?_
  change D.1.image (squareBond 0) ∩ _ = D.1
  rw [show squareBond 0 = id from funext exa_sqB_zero, Finset.image_id]
  exact Finset.inter_eq_left.2 (Finset.mem_powerset.1 D.2)

lemma exa_id_fin (k : Fin (m * 𝒟.L)) : exa_fin (m * 𝒟.L) k = k := Fin.ext (Nat.mod_eq_of_lt k.2)

/-- The identity carries every atom to itself. -/
lemma exa_id_at (α : Atom m 𝒟.L) : (exa_idSim h𝒟 hm B Rad).at α = α := by
  cases α with
  | seed s => exact congrArg Atom.seed (exa_id_sd s)
  | vac i =>
    refine congrArg Atom.vac ?_
    rcases i with ((f | o) | E | (f | o) | x | x)
    · exact congrArg (fun f => Sum.inl (Sum.inl f)) (exa_id_fr f)
    · exact congrArg (fun f => Sum.inl (Sum.inr f)) (exa_id_ob o)
    · exact congrArg (fun f => Sum.inr (Sum.inl f)) (exa_id_cr E)
    · exact congrArg (fun f => Sum.inr (Sum.inr (Sum.inl (Sum.inl f)))) (exa_id_fr f)
    · exact congrArg (fun f => Sum.inr (Sum.inr (Sum.inl (Sum.inr f)))) (exa_id_ob o)
    · rfl
    · rfl
  | defect E => exact congrArg Atom.defect (exa_id_cr E)
  | inTail f J far =>
    change Atom.inTail _ (J.image id) far = _
    rw [exa_id_fr, Finset.image_id]
  | outTail E J far =>
    change Atom.outTail _ (J.image id) far = _
    rw [exa_id_cr, Finset.image_id]
  | theta x => rfl
  | oldB x X k =>
    change Atom.oldB x (exa_latSub 0 _ X) (exa_fin _ k) = _
    rw [exa_id_latSub, exa_id_fin]
  | oldW x X =>
    change Atom.oldW x (X.image id) = _
    rw [Finset.image_id]
  | lin x => rfl
  | quad J =>
    change Atom.quad (J.image id) = _
    rw [Finset.image_id]
  | det J =>
    change Atom.det (J.image id) = _
    rw [Finset.image_id]
  | edge e => exact congrArg Atom.edge (exa_bond_zero e.1 e.2)
  | noise Y => rfl
  | chart x => rfl
  | covB x X D k g =>
    change Atom.covB x (exa_latSub 0 _ X) (exa_latInv 0 _ D) (exa_fin _ k) (vac_mul g (vac_inv 0)) = _
    rw [exa_id_latSub, exa_id_fin, exa_id_latInv]
    congr 1
    revert g; decide
  | covW X D =>
    change Atom.covW (X.image id) (D.image (exa_idSim h𝒟 hm B Rad).bF) = _
    rw [Finset.image_id, show (exa_idSim h𝒟 hm B Rad).bF = id from funext exa_id_bF, Finset.image_id]

/-- Old winding labels depend on the spins of their support only. -/
structure exa_WindLoc (𝒟 : GasData M σ) (m : ℕ) [NeZero m] : Prop where
  err : ∀ x X k, DependsOnSites X (𝒟.S.err.wind (m * 𝒟.L) x X k)
  cov : ∀ X D k, DependsOnSites X (𝒟.S.cov.wind (m * 𝒟.L) X D k)

lemma exa_id_ok (hw : exa_WindLoc 𝒟 m) (α : Atom m 𝒟.L) : (exa_idSim h𝒟 hm B Rad).Ok α := by
  have hlab : ∀ (x : TorusSite (m * 𝒟.L)) (X : LatSub (m * 𝒟.L)) (k : Fin (m * 𝒟.L)),
      (exa_idSim h𝒟 hm B Rad).LabelOk x X.1 k := fun x X k =>
    { fits := fun z _ => rfl
      ball := by
        change X.1.image (squareSym 0) ⊆ _
        rw [show squareSym 0 = id from funext exa_sq_zero, Finset.image_id]
        exact Finset.mem_powerset.1 X.2
      lt := k.2
      short := Iff.rfl }
  cases α with
  | inTail f J far =>
    intro y _
    change _ = (𝒟.tailModels m far).1.kerX m f.2 y ∧ _
    rw [exa_id_fr, show (exa_idSim h𝒟 hm B Rad).rF f.1 y = y from exa_rowF_id f.1 y]
    exact ⟨rfl, rfl⟩
  | outTail E J far =>
    intro y _
    change _ = (𝒟.tailModels m far).1.kerX' m E.2 y ∧ _
    rw [exa_id_cr, show (exa_idSim h𝒟 hm B Rad).rC E.1 y = y from exa_rowC_id E.1 y]
    exact ⟨rfl, rfl⟩
  | oldB x X k => exact hlab x X k
  | oldW x X =>
    intro k q q' hq
    change 𝒟.S.err.wind (m * 𝒟.L) x (X.image id) k q' = _
    rw [Finset.image_id]
    exact hw.err x X k q' q hq
  | covB x X D k g =>
    refine ⟨hlab x X k, ?_⟩
    change D.1.image (squareBond 0) ⊆ _
    rw [show squareBond 0 = id from funext exa_sqB_zero, Finset.image_id]
    exact Finset.mem_powerset.1 D.2
  | covW X D =>
    intro k q q' hq
    change 𝒟.S.cov.wind (m * 𝒟.L) (X.image id) (D.image (exa_idSim h𝒟 hm B Rad).bF) k q' = _
    rw [Finset.image_id, show (exa_idSim h𝒟 hm B Rad).bF = id from funext exa_id_bF, Finset.image_id]
    exact hw.cov X D k q' q hq
  | _ => exact trivial

/-- Coarse sites within `Rad` of `B`. -/
def exa_reg (B : Finset (TorusSite m)) (Rad : ℕ) (Y : TorusSite m) : Prop := ∃ b ∈ B, torusSiteDist m b Y ≤ Rad

variable {P P' : Finset (Seed m 𝒟.L)} {V V' : TorusConfig M m} {u u' : TorusConfig M (m * 𝒟.L)}
  {Z Z' : GasData.Field M m 𝒟.L} {tag tag' : TorusSite m → Fin 𝒟.L × Fin 𝒟.L}

/-- Two sets of data agree in a region. -/
structure exa_Same (B : Finset (TorusSite m)) (Rad : ℕ) (P P' : Finset (Seed m 𝒟.L)) (V V' : TorusConfig M m)
    (u u' : TorusConfig M (m * 𝒟.L)) (tag tag' : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (Z Z' : GasData.Field M m 𝒟.L) : Prop where
  P : ∀ s z, z ∈ seedSites m 𝒟.L s → exa_reg B Rad (blockOfFine m 𝒟.L z) → (s ∈ P' ↔ s ∈ P)
  V : ∀ Y, exa_reg B Rad Y → V' Y = V Y
  u : ∀ x, exa_reg B Rad (blockOfFine m 𝒟.L x) → u' x = u x
  tag : ∀ Y, exa_reg B Rad Y → tag' Y = tag Y
  Z : ∀ x, exa_reg B Rad (blockOfFine m 𝒟.L x) → ∀ a, Z' (x, a) = Z (x, a)

lemma exa_id_zero {Y : TorusSite m} : (exa_idSim h𝒟 hm B Rad).In 0 Y ↔ exa_reg B Rad Y := by
  change (∃ b ∈ B, torusSiteDist m b Y + 0 * exa_e 𝒟 ≤ Rad) ↔ ∃ b ∈ B, torusSiteDist m b Y ≤ Rad
  rw [zero_mul]; rfl

variable (h𝒟 hm) (hwt : ∀ (g : Fin 8) (p : Fin 𝒟.L × Fin 𝒟.L), 𝒟.spec.b_wt (vac_blk g p) = 𝒟.spec.b_wt p)

include hwt in
lemma exa_same_ag (h : exa_Same B Rad P P' V V' u u' tag tag' Z Z') :
    (exa_idSim h𝒟 hm B Rad).Ag P P' V V' u u' Z Z' where
  wt := hwt
  P := fun s z hz hzD => by
    rw [exa_id_sd]
    exact h.P s z hz (exa_id_zero.1 ((exa_idSim h𝒟 hm B Rad).exa_mono (Nat.zero_le _) hzD))
  V := fun Y hY => h.V Y (exa_id_zero.1 hY)
  u := fun x hx => h.u x (exa_id_zero.1 hx)
  Z := fun x hx => h.Z x (exa_id_zero.1 hx)

lemma exa_same_tag (h : exa_Same B Rad P P' V V' u u' tag tag' Z Z') :
    (exa_idSim h𝒟 hm B Rad).AgT tag tag' := fun Y hY => h.tag Y (exa_id_zero.1 hY)

include h𝒟 hm hwt in
/-- **Locality of a letter.** -/
theorem exa_atom_local (hinv : exa_Inv 𝒟) (hw : exa_WindLoc 𝒟 m) {τ τ' : ℝ} (α : Atom m 𝒟.L)
    (hRad : 9 * exa_e 𝒟 ≤ Rad) (hB : 𝒟.raw m α ⊆ B) (h : exa_Same B Rad P P' V V' u u' tag tag' Z Z')
    (hT : (exa_idSim h𝒟 hm B Rad).TauAg τ τ' V V') :
    𝒟.atomVal m τ' P' V' u' tag' Z' α = 𝒟.atomVal m τ P V u tag Z α := by
  have h1 := exa_Sim.exa_atomVal (exa_same_ag h𝒟 hm hwt h) (exa_same_tag h𝒟 hm h) hinv hT α (exa_id_ok hw α)
    fun Y hY => ⟨Y, hB hY, by rw [torusSiteDist_self]; omega⟩
  rwa [exa_id_at] at h1

include h𝒟 hm hwt in
/-- **Locality of the core factor** of a part of the pattern. -/
theorem exa_core_local (hinv : exa_Inv 𝒟) {τ τ' : ℝ} {Cp : Finset (Seed m 𝒟.L)}
    (hRad : 12 * exa_e 𝒟 ≤ Rad) (hCp : ∀ s ∈ Cp, ∀ z ∈ seedSites m 𝒟.L s, blockOfFine m 𝒟.L z ∈ B)
    (h : exa_Same B Rad P P' V V' u u' tag tag' Z Z') (hT : (exa_idSim h𝒟 hm B Rad).TauAg τ τ' V V')
    {cb : Finset (TorusBond (m * 𝒟.L))} (hcb : ∀ e ∈ cb, 𝒟.inSeed m Cp e) :
    exa_core 𝒟 m τ' P' Cp cb V' u' tag' Z' = exa_core 𝒟 m τ P Cp cb V u tag Z := by
  have h1 := exa_Sim.exa_core_tr (S := exa_idSim h𝒟 hm B Rad) (Cp := Cp)
    (fun s hs z hz => ⟨_, hCp s hs z hz, by rw [torusSiteDist_self]; omega⟩)
    (exa_same_ag h𝒟 hm hwt h) (exa_same_tag h𝒟 hm h) hinv hT hcb
  rwa [show (exa_idSim h𝒟 hm B Rad).sd = id from funext exa_id_sd,
    show (exa_idSim h𝒟 hm B Rad).bF = id from funext exa_id_bF, Finset.image_id, Finset.image_id] at h1

end Id

end PCMMassGap
