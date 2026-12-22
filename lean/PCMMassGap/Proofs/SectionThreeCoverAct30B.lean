-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCoverTorus30B
public import PCMMassGap.Proofs.SectionThreeCoverJoinBound30B
import Mathlib

/-!
# Section 3, the cover: activity pairs

The families of the density class are anchored: a label is read from one of its sites. Sums over
connected sets are simpler for labels without an anchor. `ActPair` contains the activity of every label of
`ℤ²` and of every label of each torus, summed over the anchors. `ActPair.Reg` collects shape, locality,
symmetry, the site-hit norm, and the compatibility between `ℤ²` and the torus for short labels.

* `anchoredAct`: the pair of an anchored family; `anchoredAct_reg`: its properties.
* `ActPair.toCov`: a cover from a pair, every label anchored at each of its sites with equal weight.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Classical MeasureTheory

/-! ### 1. Symmetries of the square and translations -/

lemma squareSym_tr (g : Fin 8) (a x : LatticeSite) :
    squareSym g (latTr a x) = latTr (squareSym g a) (squareSym g x) := by
  fin_cases g <;> simp only [squareSym, latTr] <;> ext <;> simp <;> ring

lemma squareSym_injective (g : Fin 8) : Function.Injective (squareSym g) := by
  intro x y h
  have h1 := squareSym_dist g x y
  rw [h, sub_self, sub_self, abs_zero, add_zero] at h1
  have h2 := abs_nonneg (x.1 - y.1)
  have h3 := abs_nonneg (x.2 - y.2)
  exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp (by linarith)))
    (sub_eq_zero.mp (abs_eq_zero.mp (by linarith)))

lemma squareBond_tr (g : Fin 8) (a : LatticeSite) (e : LatticeBond) :
    squareBond g (bondTr a e) = bondTr (squareSym g a) (squareBond g e) := by
  obtain ⟨⟨x, y⟩, d⟩ := e
  obtain ⟨a, b⟩ := a
  cases d <;> fin_cases g <;>
    simp [squareBond, bondTr, latTr, squareSym, latBondTip] <;> ring_nf <;> trivial

lemma squareSym_zero (g : Fin 8) : squareSym g (0, 0) = (0, 0) := by
  fin_cases g <;> simp [squareSym]

lemma squareBond_ends (g : Fin 8) (e : LatticeBond) :
    ((squareBond g e).1 = squareSym g e.1 ∧ latBondTip (squareBond g e) = squareSym g (latBondTip e)) ∨
      ((squareBond g e).1 = squareSym g (latBondTip e) ∧
        latBondTip (squareBond g e) = squareSym g e.1) := by
  obtain ⟨⟨x, y⟩, d⟩ := e
  cases d <;> fin_cases g <;> simp [squareBond, squareSym, latBondTip]

lemma squareBond_injective (g : Fin 8) : Function.Injective (squareBond g) := by
  intro e f h
  have hs := squareSym_injective g
  have h0 : ∀ e f : LatticeBond, e.1 = f.1 → latBondTip e = latBondTip f → e = f := by
    intro e f h1 h2
    refine Prod.ext h1 ?_
    unfold latBondTip at h2
    rw [h1] at h2
    cases he : e.2 <;> cases hf : f.2 <;> simp [he, hf] at h2 ⊢
  have h3 : ∀ e : LatticeBond, latBondTip e ≠ e.1 ∧ e.1.1 ≤ (latBondTip e).1 ∧
      e.1.2 ≤ (latBondTip e).2 := by
    intro e
    unfold latBondTip
    split_ifs
    · exact ⟨fun h => by simpa using congrArg Prod.snd h, le_rfl, by simp⟩
    · exact ⟨fun h => by simpa using congrArg Prod.fst h, by simp, le_rfl⟩
  rcases squareBond_ends g e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    rcases squareBond_ends g f with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;> rw [h] at e1 e2
  · exact h0 e f (hs (e1.symm.trans f1)) (hs (e2.symm.trans f2))
  · have h4 := hs (e1.symm.trans f1)
    have h5 := hs (e2.symm.trans f2)
    exfalso
    have h6 := (h3 e).2
    rw [h4, h5] at h6
    exact (h3 f).1 (Prod.ext (le_antisymm h6.1 (h3 f).2.1) (le_antisymm h6.2 (h3 f).2.2))
  · have h4 := hs (e1.symm.trans f1)
    have h5 := hs (e2.symm.trans f2)
    exfalso
    have h6 := (h3 e).2
    rw [h4, h5] at h6
    exact (h3 f).1 (Prod.ext (le_antisymm h6.1 (h3 f).2.1) (le_antisymm h6.2 (h3 f).2.2))
  · exact h0 e f (hs (e2.symm.trans f2)) (hs (e1.symm.trans f1))

/-! ### 2. Activity pairs -/

/-- Labels on `ℤ²`. -/
abbrev LLab := CLabel LatticeSite LatticeBond

/-- Labels on the torus. -/
abbrev TLab (m : ℕ) := CLabel (TorusSite m) (TorusBond m)

/-- Activities of all labels on `ℤ²` and on each torus. -/
structure ActPair (M : PCMGroupRep) where
  lat : LLab → (LatticeSite → M.G) → ℝ
  tor : ∀ m : ℕ, TLab m → TorusConfig M m → ℝ

/-- Shape of a label on `ℤ²`. -/
def LLab.Ok (R : ℕ) (l : LLab) : Prop :=
  1 ≤ l.2 ∧ l.1.1.Nonempty ∧ BondsIn l.1.2 l.1.1 ∧ LatRecord R l.1.1 l.2

/-- Shape of a label on the torus. -/
def TLab.Ok {m : ℕ} (R : ℕ) (l : TLab m) : Prop :=
  1 ≤ l.2 ∧ l.1.1.Nonempty ∧ TorBondsIn l.1.2 l.1.1 ∧ TorusRecord m R l.1.1 l.2

/-- The site-hit norm of a majorant with exponent `A` is at most `w`. -/
def HitLe {Site Bond : Type*} [DecidableEq Site] (A w : ℝ) (N : CLabel Site Bond → ℝ) : Prop :=
  ∀ (x : Site) (Λ : Finset (CLabel Site Bond)),
    ∑ l ∈ Λ.filter (fun l => x ∈ l.1.1), Real.exp (A * l.2) * N l ≤ w

/-- Placement of a label on the torus. -/
def torLabel {m : ℕ} (o : TorusSite m) (l : LLab) : TLab m := mapLabel (torMap o) (torBond o) l

/-- A regular activity pair on the periods `Per`, with radius `R`, exponent `A` and norm at most `w`. -/
structure ActPair.Reg {M : PCMGroupRep} (R : ℕ) (Per : ℕ → Prop) (A w : ℝ) (P : ActPair M) : Prop where
  lat_shape : ∀ l q, P.lat l q ≠ 0 → LLab.Ok R l
  lat_local : ∀ l, DependsOnSites l.1.1 (P.lat l)
  lat_meas : ∀ l, Measurable (P.lat l)
  lat_spin : ∀ l (u v : M.G) q, P.lat l (fun x => u * q x * v) = P.lat l q
  lat_square : ∀ l (g : Fin 8) q, P.lat (mapLabel (squareSym g) (squareBond g) l) q =
    P.lat l (fun x => q (squareSym g x))
  lat_bound : ∃ N : LLab → ℝ, (∀ l, 0 ≤ N l) ∧ (∀ l, N l ≠ 0 → LLab.Ok R l) ∧
    (∀ l q, |P.lat l q| ≤ N l) ∧ HitLe A w N
  tor_shape : ∀ m [NeZero m], Per m → ∀ l V, P.tor m l V ≠ 0 → TLab.Ok R l
  tor_local : ∀ m [NeZero m], Per m → ∀ l, DependsOnSites l.1.1 (P.tor m l)
  tor_meas : ∀ m [NeZero m], Per m → ∀ l, Measurable (P.tor m l)
  tor_bound : ∀ m [NeZero m], Per m → ∃ N : TLab m → ℝ, (∀ l, 0 ≤ N l) ∧ (∀ l, N l ≠ 0 → TLab.Ok R l) ∧
    (∀ l V, |P.tor m l V| ≤ N l) ∧ HitLe A w N
  compat : ∀ m [NeZero m], Per m → ∀ (o : TorusSite m) (l : LLab) (V : TorusConfig M m),
    IsShort m R l.2 → LatSmall m l.1.1 → BondsIn l.1.2 l.1.1 →
      P.tor m (torLabel o l) V = P.lat l (anchoredCfg V o)

/-! ### 3. Norms of anchored families -/

/-- Changing the point of view from anchored labels to labels with a prescribed site: a label is met by
as many anchors as it has sites. -/
lemma anchored_hit_le {ω α β : Type*} [DecidableEq ω] (O : Finset ω) (L : Finset α) (lift : ω → α → β)
    (good : ω → α → Prop) (g : β → ℝ) (c : β → ℕ) (hg : ∀ b, 0 ≤ g b)
    (hinj : ∀ o, ∀ l ∈ L, ∀ l' ∈ L, good o l → good o l' → lift o l = lift o l' → l = l')
    (hcount : ∀ b, ∀ O' ⊆ O, (∀ o ∈ O', ∃ l ∈ L, good o l ∧ lift o l = b) → O'.card ≤ c b) {B : ℝ}
    (hB : ∀ Λ : Finset β, ∑ b ∈ Λ, (c b : ℝ) * g b ≤ B) :
    ∑ l ∈ L, ∑ o ∈ O.filter (fun o => good o l), g (lift o l) ≤ B := by
  let Λ : Finset β := O.biUnion fun o => (L.filter (good o)).image (lift o)
  have h1 : ∀ o ∈ O, ∑ l ∈ L.filter (good o), g (lift o l) =
      ∑ b ∈ Λ, if ∃ l ∈ L, good o l ∧ lift o l = b then g b else 0 := by
    intro o ho
    rw [← Finset.sum_image (f := g) (g := lift o) fun l hl l' hl' h =>
      hinj o l (Finset.mem_filter.mp hl).1 l' (Finset.mem_filter.mp hl').1 (Finset.mem_filter.mp hl).2
        (Finset.mem_filter.mp hl').2 h, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext b
    simp only [Λ, Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨l, ⟨hl, hgl⟩, rfl⟩; exact ⟨⟨o, ho, l, ⟨hl, hgl⟩, rfl⟩, l, hl, hgl, rfl⟩
    · rintro ⟨-, l, hl, hgl, rfl⟩; exact ⟨l, ⟨hl, hgl⟩, rfl⟩
  calc ∑ l ∈ L, ∑ o ∈ O.filter (fun o => good o l), g (lift o l)
      = ∑ o ∈ O, ∑ l ∈ L.filter (good o), g (lift o l) := by
        simp only [Finset.sum_filter]; exact Finset.sum_comm
    _ = ∑ o ∈ O, ∑ b ∈ Λ, if ∃ l ∈ L, good o l ∧ lift o l = b then g b else 0 :=
        Finset.sum_congr rfl h1
    _ = ∑ b ∈ Λ, ((O.filter fun o => ∃ l ∈ L, good o l ∧ lift o l = b).card : ℝ) * g b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ Λ, (c b : ℝ) * g b := Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcount b _ (Finset.filter_subset _ _)
          (fun o ho => (Finset.mem_filter.mp ho).2))) (hg b)
    _ ≤ B := hB Λ

/-- The anchored label seen from a site `a` of its support. -/
def unTr (a : LatticeSite) (l : LLab) : LLab := mapLabel (latTr (latNeg a)) (bondTr (latNeg a)) l

/-- Majorant of an anchored family, summed over the anchors, on `ℤ²`. -/
noncomputable def latMaj (N : LLab → ℝ) (l : LLab) : ℝ := ∑ a ∈ l.1.1, N (unTr a l)

/-- The lift of a label of the torus, seen from `o`. -/
noncomputable def liftLabel {m : ℕ} (o : TorusSite m) (l : TLab m) : LLab :=
  ((liftSet o l.1.1, liftBonds o l.1.1 l.1.2), l.2)

/-- The label is the placement of its lift. -/
def GoodLift {m : ℕ} (o : TorusSite m) (l : TLab m) : Prop := torLabel o (liftLabel o l) = l

/-- Majorant of an anchored family, summed over the anchors, on the torus. -/
noncomputable def torMaj {m : ℕ} (N : LLab → ℝ) (l : TLab m) : ℝ :=
  ∑ o ∈ l.1.1.filter (fun o => GoodLift o l), N (liftLabel o l)

lemma mapLabel_injective {S B S' B' : Type*} [DecidableEq S'] [DecidableEq B'] {φ : S → S'} {ψ : B → B'}
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ) : Function.Injective (mapLabel φ ψ) := by
  intro l l' h
  simp only [mapLabel, Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext (Finset.image_injective hφ h.1.1) (Finset.image_injective hψ h.1.2)) h.2

lemma unTr_injective (a : LatticeSite) : Function.Injective (unTr a) :=
  mapLabel_injective (latTr_injective _) (bondTr_injective _)

/-- The norm of an anchored family counts each label once per site. -/
def AnchorLe (A w : ℝ) (N : LLab → ℝ) : Prop :=
  ∀ Λ : Finset LLab, ∑ l ∈ Λ, (l.1.1.card : ℝ) * (Real.exp (A * l.2) * N l) ≤ w

lemma latMaj_hit {A w : ℝ} {N : LLab → ℝ} (hN : ∀ l, 0 ≤ N l) (h : AnchorLe A w N) :
    HitLe A w (latMaj N) := by
  intro x Λ
  have h1 := anchored_hit_le (Λ.biUnion fun l => l.1.1) (Λ.filter fun l => x ∈ l.1.1) unTr
    (fun a l => a ∈ l.1.1) (fun l => Real.exp (A * l.2) * N l) (fun l => l.1.1.card)
    (fun l => mul_nonneg (Real.exp_pos _).le (hN l))
    (fun a l _ l' _ _ _ hll => unTr_injective a hll) (fun b O' _ hO' => ?_) h
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun l hl => ?_)) h1
    unfold latMaj
    rw [Finset.mul_sum]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ha => ⟨⟨l, (Finset.mem_filter.mp hl).1, ha⟩, ha⟩, fun ha => ha.2⟩
  · refine (Finset.card_le_card (t := b.1.1.image fun y => latTr x (latNeg y)) fun a ha => ?_).trans
      Finset.card_image_le
    obtain ⟨l, hl, -, rfl⟩ := hO' a ha
    refine Finset.mem_image.mpr ⟨latTr (latNeg a) x,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mp hl).2, ?_⟩
    ext <;> simp [latTr, latNeg]

lemma torMaj_hit {m : ℕ} {A w : ℝ} {N : LLab → ℝ} (hN : ∀ l, 0 ≤ N l) (h : AnchorLe A w N) :
    HitLe A w (torMaj (m := m) N) := by
  intro x Λ
  have h1 := anchored_hit_le (Λ.biUnion fun l => l.1.1) (Λ.filter fun l => x ∈ l.1.1) liftLabel
    (fun o l => o ∈ l.1.1 ∧ GoodLift o l) (fun l => Real.exp (A * l.2) * N l) (fun l => l.1.1.card)
    (fun l => mul_nonneg (Real.exp_pos _).le (hN l))
    (fun o l _ l' _ hg hg' hll => by
      have h2 := hg.2; have h3 := hg'.2
      unfold GoodLift at h2 h3
      rw [← h2, ← h3, hll]) (fun b O' _ hO' => ?_) h
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun l hl => ?_)) h1
    unfold torMaj
    rw [Finset.mul_sum]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext o
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ho => ⟨⟨l, (Finset.mem_filter.mp hl).1, ho.1⟩, ho⟩, fun ho => ho.2⟩
  · refine (Finset.card_le_card (t := b.1.1.image fun y => x - projTorus m y) fun o ho => ?_).trans
      Finset.card_image_le
    obtain ⟨l, hl, ⟨-, hg⟩, rfl⟩ := hO' o ho
    have hx := (Finset.mem_filter.mp hl).2
    have h2 : (torLabel o (liftLabel o l)).1.1 = l.1.1 := by rw [hg]
    rw [← h2] at hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨y, hy, ?_⟩
    rw [← hxy]; unfold torMap; ring

/-! ### 4. The pair of an anchored family -/

/-- The activity pair of an anchored family with bulk part `b` and winding part `W`. -/
noncomputable def anchoredAct {M : PCMGroupRep} (R : ℕ)
    (b : LLab → (LatticeSite → M.G) → ℝ) (W : ∀ m : ℕ, TLab m → TorusConfig M m → ℝ) : ActPair M where
  lat l q := ∑ a ∈ l.1.1, b (unTr a l) (fun x => q (latTr a x))
  tor m l V := if IsShort m R l.2 then
      ∑ o ∈ l.1.1.filter (fun o => GoodLift o l), b (liftLabel o l) (anchoredCfg V o)
    else W m l V

/-- Properties of the bulk part of an anchored family. -/
structure AnchoredBulk {M : PCMGroupRep} (R : ℕ) (A w : ℝ) (b : LLab → (LatticeSite → M.G) → ℝ)
    (N : LLab → ℝ) : Prop where
  shape : ∀ l q, b l q ≠ 0 → LLab.Ok R l ∧ ((0, 0) : LatticeSite) ∈ l.1.1
  loc : ∀ l, DependsOnSites l.1.1 (b l)
  meas : ∀ l, Measurable (b l)
  spin : ∀ l (u v : M.G) q, b l (fun x => u * q x * v) = b l q
  square : ∀ l (g : Fin 8) q, b (mapLabel (squareSym g) (squareBond g) l) q =
    b l (fun x => q (squareSym g x))
  nonneg : ∀ l, 0 ≤ N l
  maj_shape : ∀ l, N l ≠ 0 → LLab.Ok R l ∧ ((0, 0) : LatticeSite) ∈ l.1.1
  bound : ∀ l q, |b l q| ≤ N l
  norm : AnchorLe A w N

/-- Properties of the winding part at one period. -/
structure WindPart {M : PCMGroupRep} (R : ℕ) (A w : ℝ) (m : ℕ) (W : TLab m → TorusConfig M m → ℝ)
    (N : TLab m → ℝ) : Prop where
  shape : ∀ l V, W l V ≠ 0 → TLab.Ok R l ∧ ¬IsShort m R l.2
  loc : ∀ l, DependsOnSites l.1.1 (W l)
  meas : ∀ l, Measurable (W l)
  nonneg : ∀ l, 0 ≤ N l
  maj_shape : ∀ l, N l ≠ 0 → TLab.Ok R l ∧ ¬IsShort m R l.2
  bound : ∀ l V, |W l V| ≤ N l
  norm : HitLe A w N

lemma latOk_of_unTr {R : ℕ} {a : LatticeSite} {l : LLab} (h : LLab.Ok R (unTr a l)) : LLab.Ok R l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hS : (unTr a l).1.1.image (latTr a) = l.1.1 := by
    ext x
    simp only [unTr, mapLabel, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [latTr_neg]
    · exact fun hx => ⟨_, ⟨x, hx, rfl⟩, latTr_neg a x⟩
  refine ⟨h1, Finset.image_nonempty.mp h2, fun e he => ?_, ?_⟩
  · obtain ⟨h5, h6⟩ := h3 (bondTr (latNeg a) e) (Finset.mem_image_of_mem _ he)
    rw [latBondTip_tr] at h6
    rw [← hS]
    exact ⟨Finset.mem_image.mpr ⟨_, h5, latTr_neg a e.1⟩, Finset.mem_image.mpr ⟨_, h6, latTr_neg a _⟩⟩
  · rw [← hS]
    exact h4.image _ fun x y => by simp [latTr]

lemma torOk_of_lift {m R : ℕ} [NeZero m] {o : TorusSite m} {l : TLab m} (hg : GoodLift o l)
    (h : LLab.Ok R (liftLabel o l)) : TLab.Ok R l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hS : (liftLabel o l).1.1.image (torMap o) = l.1.1 := congrArg (fun l => l.1.1) hg
  have hD : (liftLabel o l).1.2.image (torBond o) = l.1.2 := congrArg (fun l => l.1.2) hg
  refine ⟨h1, ?_, fun e he => ?_, ?_⟩
  · rw [← hS]; exact Finset.image_nonempty.mpr h2
  · rw [← hD] at he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h5, h6⟩ := h3 f hf
    rw [← hS]
    exact ⟨Finset.mem_image_of_mem _ h5, by rw [← torMap_tip]; exact Finset.mem_image_of_mem _ h6⟩
  · rw [← hS]; exact h4.image_torus o

/-- Reading the placement of a small label from one of its sites. -/
lemma liftLabel_torLabel {m : ℕ} [NeZero m] (o : TorusSite m) {l : LLab} (hS : LatSmall m l.1.1)
    (hD : BondsIn l.1.2 l.1.1) {a : LatticeSite} (ha : a ∈ l.1.1) :
    liftLabel (torMap o a) (torLabel o l) = unTr a l ∧ GoodLift (torMap o a) (torLabel o l) := by
  have hS' : LatSmall m (unTr a l).1.1 := by
    intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    rw [latDistNat_tr]; exact hS x' hx' y' hy'
  have h0 : ((0, 0) : LatticeSite) ∈ (unTr a l).1.1 :=
    Finset.mem_image.mpr ⟨a, ha, latTr_self_neg a⟩
  have hD' : BondsIn (unTr a l).1.2 (unTr a l).1.1 := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    rw [latBondTip_tr]
    exact ⟨Finset.mem_image_of_mem _ (hD f hf).1, Finset.mem_image_of_mem _ (hD f hf).2⟩
  have hSim : (torLabel o l).1.1 = (unTr a l).1.1.image (torMap (torMap o a)) := by
    simp only [torLabel, unTr, mapLabel, Finset.image_image]
    exact Finset.image_congr fun x _ => by
      simp only [Function.comp]; rw [torMap_tr, latTr_neg]
  have hDim : (torLabel o l).1.2 = (unTr a l).1.2.image (torBond (torMap o a)) := by
    simp only [torLabel, unTr, mapLabel, Finset.image_image]
    exact Finset.image_congr fun x _ => by
      simp only [Function.comp]; rw [torBond_tr, bondTr_neg]
  have h1 : liftLabel (torMap o a) (torLabel o l) = unTr a l := by
    unfold liftLabel
    rw [hSim, hDim, liftSet_image _ hS' h0, liftBonds_image _ hS' h0 hD']
    rfl
  refine ⟨h1, ?_⟩
  unfold GoodLift
  rw [h1]
  exact Prod.ext (Prod.ext hSim.symm hDim.symm) rfl

theorem anchoredAct_reg {M : PCMGroupRep} {R : ℕ} {Per : ℕ → Prop} {A w w' : ℝ} (hw : 0 ≤ w')
    {b : LLab → (LatticeSite → M.G) → ℝ} {W : ∀ m : ℕ, TLab m → TorusConfig M m → ℝ} {N : LLab → ℝ}
    (hb : AnchoredBulk R A w b N)
    (hW : ∀ m [NeZero m], Per m → ∃ NW : TLab m → ℝ, WindPart R A w' m (W m) NW) :
    (anchoredAct R b W).Reg R Per A (w + w') := by
  have hcfg : ∀ a : LatticeSite, Measurable fun (q : LatticeSite → M.G) (x : LatticeSite) =>
      q (latTr a x) := fun a => measurable_pi_iff.mpr fun x => measurable_pi_apply _
  constructor
  · intro l q h
    obtain ⟨a, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact latOk_of_unTr (hb.shape _ _ h1).1
  · intro l q q' h
    refine Finset.sum_congr rfl fun a _ => hb.loc _ _ _ fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    beta_reduce
    rw [latTr_neg]; exact h y hy
  · exact fun l => Finset.measurable_fun_sum _ fun a _ => (hb.meas _).comp (hcfg a)
  · exact fun l u v q => Finset.sum_congr rfl fun a _ => hb.spin _ u v _
  · intro l g q
    change ∑ a ∈ l.1.1.image (squareSym g), _ = _
    rw [Finset.sum_image fun x _ y _ h => squareSym_injective g h]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : unTr (squareSym g a) (mapLabel (squareSym g) (squareBond g) l) =
        mapLabel (squareSym g) (squareBond g) (unTr a l) := by
      have h2 : latNeg (squareSym g a) = squareSym g (latNeg a) := by
        fin_cases g <;> simp [squareSym, latNeg]
      simp only [unTr, mapLabel, Finset.image_image, h2]
      refine Prod.ext (Prod.ext (Finset.image_congr fun x _ => ?_) (Finset.image_congr fun e _ => ?_)) rfl
      · exact (squareSym_tr g _ x).symm
      · exact (squareBond_tr g _ e).symm
    rw [h1, hb.square]
    simp only [squareSym_tr]
  · refine ⟨latMaj N, fun l => Finset.sum_nonneg fun a _ => hb.nonneg _, fun l h => ?_, fun l q => ?_,
      fun x Λ => (latMaj_hit hb.nonneg hb.norm x Λ).trans (by linarith)⟩
    · obtain ⟨a, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact latOk_of_unTr (hb.maj_shape _ h1).1
    · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => hb.bound _ _)
  · intro m _ hm l V h
    simp only [anchoredAct] at h
    split_ifs at h with hs
    · obtain ⟨o, ho, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact torOk_of_lift (Finset.mem_filter.mp ho).2 (hb.shape _ _ h1).1
    · obtain ⟨NW, hNW⟩ := hW m hm
      exact (hNW.shape l V h).1
  · intro m _ hm l V V' h
    simp only [anchoredAct]
    split_ifs with hs
    · refine Finset.sum_congr rfl fun o _ => hb.loc _ _ _ fun x hx => ?_
      exact h _ (mem_liftSet.mp hx).2
    · obtain ⟨NW, hNW⟩ := hW m hm
      exact hNW.loc l V V' h
  · intro m _ hm l
    simp only [anchoredAct]
    split_ifs with hs
    · exact Finset.measurable_fun_sum _ fun o _ => (hb.meas _).comp
        (measurable_pi_iff.mpr fun x => measurable_pi_apply _)
    · obtain ⟨NW, hNW⟩ := hW m hm
      exact hNW.meas l
  · intro m _ hm
    obtain ⟨NW, hNW⟩ := hW m hm
    refine ⟨fun l => torMaj N l + NW l, fun l => add_nonneg (Finset.sum_nonneg fun a _ => hb.nonneg _)
      (hNW.nonneg l), fun l h => ?_, fun l V => ?_, fun x Λ => ?_⟩
    · by_cases h1 : NW l = 0
      · beta_reduce at h
        rw [h1, add_zero] at h
        obtain ⟨o, ho, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        exact torOk_of_lift (Finset.mem_filter.mp ho).2 (hb.maj_shape _ h2).1
      · exact (hNW.maj_shape l h1).1
    · have h1 : 0 ≤ torMaj N l := Finset.sum_nonneg fun a _ => hb.nonneg _
      simp only [anchoredAct]
      split_ifs with hs
      · have h2 := (Finset.abs_sum_le_sum_abs (fun o => b (liftLabel o l) (anchoredCfg V o))
          (l.1.1.filter fun o => GoodLift o l)).trans (Finset.sum_le_sum fun a _ => hb.bound _ _)
        have h3 := hNW.nonneg l
        unfold torMaj at h1 ⊢
        linarith
      · linarith [hNW.bound l V]
    · have h1 : ∑ l ∈ Λ.filter (fun l => x ∈ l.1.1), Real.exp (A * l.2) * (torMaj N l + NW l) =
          ∑ l ∈ Λ.filter (fun l => x ∈ l.1.1), Real.exp (A * l.2) * torMaj N l +
          ∑ l ∈ Λ.filter (fun l => x ∈ l.1.1), Real.exp (A * l.2) * NW l := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => mul_add _ _ _
      rw [h1]
      exact add_le_add (torMaj_hit hb.nonneg hb.norm x Λ) (hNW.norm x Λ)
  · intro m _ hm o l V hs hS hD
    have hs' : IsShort m R (torLabel o l).2 := hs
    simp only [anchoredAct]
    rw [ite_eq_left hs']
    have hSim : (torLabel o l).1.1.filter (fun o' => GoodLift o' (torLabel o l)) =
        l.1.1.image (torMap o) := by
      refine Finset.filter_true_of_mem fun o' ho' => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ho'
      exact (liftLabel_torLabel o hS hD ha).2
    rw [hSim, Finset.sum_image fun x hx y hy h => hS.injOn o hx hy h]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(liftLabel_torLabel o hS hD ha).1, anchoredCfg_torMap]

end PCMMassGap
