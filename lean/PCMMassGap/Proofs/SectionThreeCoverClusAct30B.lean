-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCoverClusterSum30B
public import PCMMassGap.Proofs.SectionThreeCoverFam30B
import Mathlib

/-!
# Section 3, the cover: connected sums as activity pairs

* `ActPair.Str`: the structure of an activity pair without bounds.
* `clusAct`: the connected sums of the letters of a pair, on `ℤ²` and on each torus.
* `clusAct_reg`: they are regular, with the same norm and one unit less of exponent.
* `clus_diff_C8`: eight derivatives of the connected sums with at least two polymers and at least one
  polymer of the second kind.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Classical MeasureTheory

/-! ### 1. Structure without bounds -/

/-- Shape, locality, symmetry and torus compatibility of an activity pair. -/
structure ActPair.Str {M : PCMGroupRep} (R : ℕ) (Per : ℕ → Prop) (P : ActPair M) : Prop where
  lat_shape : ∀ l q, P.lat l q ≠ 0 → LLab.Ok R l
  lat_local : ∀ l, DependsOnSites l.1.1 (P.lat l)
  lat_meas : ∀ l, Measurable (P.lat l)
  lat_spin : ∀ l (u v : M.G) q, P.lat l (fun x => u * q x * v) = P.lat l q
  lat_square : ∀ l (g : Fin 8) q, P.lat (mapLabel (squareSym g) (squareBond g) l) q =
    P.lat l (fun x => q (squareSym g x))
  tor_shape : ∀ m [NeZero m], Per m → ∀ l V, P.tor m l V ≠ 0 → TLab.Ok R l
  tor_local : ∀ m [NeZero m], Per m → ∀ l, DependsOnSites l.1.1 (P.tor m l)
  tor_meas : ∀ m [NeZero m], Per m → ∀ l, Measurable (P.tor m l)
  compat : ∀ m [NeZero m], Per m → ∀ (o : TorusSite m) (l : LLab) (V : TorusConfig M m),
    IsShort m R l.2 → LatSmall m l.1.1 → BondsIn l.1.2 l.1.1 →
      P.tor m (torLabel o l) V = P.lat l (anchoredCfg V o)

variable {M : PCMGroupRep} {R : ℕ} {Per : ℕ → Prop} {A w : ℝ} {P Q : ActPair M}

lemma ActPair.Reg.str (h : P.Reg R Per A w) : P.Str R Per :=
  ⟨h.lat_shape, h.lat_local, h.lat_meas, h.lat_spin, h.lat_square, h.tor_shape, h.tor_local, h.tor_meas,
    h.compat⟩

/-- Bounds for a pair on `ℤ²` and on the tori. -/
def ActPair.LatBd (R : ℕ) (A w : ℝ) (P : ActPair M) : Prop :=
  ∃ N : LLab → ℝ, (∀ l, 0 ≤ N l) ∧ (∀ l, N l ≠ 0 → LLab.Ok R l) ∧ (∀ l q, |P.lat l q| ≤ N l) ∧ HitLe A w N

/-- Bounds for a pair on the torus of side `m`. -/
def ActPair.TorBd (R : ℕ) (A w : ℝ) (P : ActPair M) (m : ℕ) : Prop :=
  ∃ N : TLab m → ℝ, (∀ l, 0 ≤ N l) ∧ (∀ l, N l ≠ 0 → TLab.Ok R l) ∧ (∀ l V, |P.tor m l V| ≤ N l) ∧
    HitLe A w N

lemma ActPair.Str.reg (h : P.Str R Per) (h1 : P.LatBd R A w) (h2 : ∀ m [NeZero m], Per m → P.TorBd R A w m) :
    P.Reg R Per A w :=
  ⟨h.lat_shape, h.lat_local, h.lat_meas, h.lat_spin, h.lat_square, h1, h.tor_shape, h.tor_local, h.tor_meas,
    h2, h.compat⟩

/-- Sum of two pairs. -/
def addAct (P Q : ActPair M) : ActPair M where
  lat l q := P.lat l q + Q.lat l q
  tor m l V := P.tor m l V + Q.tor m l V

/-- Negative of a pair. -/
def negAct (P : ActPair M) : ActPair M where
  lat l q := -P.lat l q
  tor m l V := -P.tor m l V

lemma ne_zero_or_of_add {a b : ℝ} (h : a + b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra h1; push Not at h1; exact h (by rw [h1.1, h1.2, add_zero])

lemma ActPair.Str.add (h : P.Str R Per) (k : Q.Str R Per) : (addAct P Q).Str R Per where
  lat_shape l q h1 := (ne_zero_or_of_add h1).elim (h.lat_shape l q) (k.lat_shape l q)
  lat_local l q q' h1 := congrArg₂ (· + ·) (h.lat_local l q q' h1) (k.lat_local l q q' h1)
  lat_meas l := (h.lat_meas l).add (k.lat_meas l)
  lat_spin l u v q := congrArg₂ (· + ·) (h.lat_spin l u v q) (k.lat_spin l u v q)
  lat_square l g q := congrArg₂ (· + ·) (h.lat_square l g q) (k.lat_square l g q)
  tor_shape m _ hm l V h1 := (ne_zero_or_of_add h1).elim (h.tor_shape m hm l V) (k.tor_shape m hm l V)
  tor_local m _ hm l q q' h1 := congrArg₂ (· + ·) (h.tor_local m hm l q q' h1) (k.tor_local m hm l q q' h1)
  tor_meas m _ hm l := (h.tor_meas m hm l).add (k.tor_meas m hm l)
  compat m _ hm o l V h1 h2 h3 := congrArg₂ (· + ·) (h.compat m hm o l V h1 h2 h3)
    (k.compat m hm o l V h1 h2 h3)

lemma ActPair.Str.neg (h : P.Str R Per) : (negAct P).Str R Per where
  lat_shape l q h1 := h.lat_shape l q (neg_ne_zero.mp h1)
  lat_local l q q' h1 := congrArg Neg.neg (h.lat_local l q q' h1)
  lat_meas l := (h.lat_meas l).neg
  lat_spin l u v q := congrArg Neg.neg (h.lat_spin l u v q)
  lat_square l g q := congrArg Neg.neg (h.lat_square l g q)
  tor_shape m _ hm l V h1 := h.tor_shape m hm l V (neg_ne_zero.mp h1)
  tor_local m _ hm l q q' h1 := congrArg Neg.neg (h.tor_local m hm l q q' h1)
  tor_meas m _ hm l := (h.tor_meas m hm l).neg
  compat m _ hm o l V h1 h2 h3 := congrArg Neg.neg (h.compat m hm o l V h1 h2 h3)

lemma HitLe.add {Site Bond : Type*} [DecidableEq Site] {A w w' : ℝ} {N N' : CLabel Site Bond → ℝ}
    (h : HitLe A w N) (k : HitLe A w' N') : HitLe A (w + w') fun l => N l + N' l := fun x Λ => by
  have h1 : ∑ l ∈ Λ.filter (fun l => x ∈ l.1.1), Real.exp (A * l.2) * (N l + N' l) =
      ∑ l ∈ Λ.filter (fun l => x ∈ l.1.1), Real.exp (A * l.2) * N l +
      ∑ l ∈ Λ.filter (fun l => x ∈ l.1.1), Real.exp (A * l.2) * N' l := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => mul_add _ _ _
  rw [h1]; exact add_le_add (h x Λ) (k x Λ)

lemma ActPair.Reg.add {w' : ℝ} (h : P.Reg R Per A w) (k : Q.Reg R Per A w') :
    (addAct P Q).Reg R Per A (w + w') := by
  refine (h.str.add k.str).reg ?_ fun m _ hm => ?_
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.lat_bound
    obtain ⟨N', k1, k2, k3, k4⟩ := k.lat_bound
    exact ⟨fun l => N l + N' l, fun l => add_nonneg (h1 l) (k1 l),
      fun l h0 => (ne_zero_or_of_add h0).elim (h2 l) (k2 l),
      fun l q => (abs_add_le _ _).trans (add_le_add (h3 l q) (k3 l q)), h4.add k4⟩
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.tor_bound m hm
    obtain ⟨N', k1, k2, k3, k4⟩ := k.tor_bound m hm
    exact ⟨fun l => N l + N' l, fun l => add_nonneg (h1 l) (k1 l),
      fun l h0 => (ne_zero_or_of_add h0).elim (h2 l) (k2 l),
      fun l q => (abs_add_le _ _).trans (add_le_add (h3 l q) (k3 l q)), h4.add k4⟩

lemma ActPair.Reg.neg (h : P.Reg R Per A w) : (negAct P).Reg R Per A w := by
  refine h.str.neg.reg ?_ fun m _ hm => ?_
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.lat_bound
    exact ⟨N, h1, h2, fun l q => by simpa [negAct] using h3 l q, h4⟩
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.tor_bound m hm
    exact ⟨N, h1, h2, fun l q => by simpa [negAct] using h3 l q, h4⟩

lemma HitLe.mono {Site Bond : Type*} [DecidableEq Site] {A A' w w' : ℝ} {N : CLabel Site Bond → ℝ}
    (h : HitLe A' w N) (hN : ∀ l, 0 ≤ N l) (hA : A ≤ A') (hw : w ≤ w') : HitLe A w' N := fun x Λ =>
  (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))) (hN l)).trans ((h x Λ).trans hw)

lemma ActPair.Reg.mono {A' w' : ℝ} (h : P.Reg R Per A' w) (hA : A ≤ A') (hw : w ≤ w') :
    P.Reg R Per A w' := by
  refine h.str.reg ?_ fun m _ hm => ?_
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.lat_bound
    exact ⟨N, h1, h2, h3, h4.mono h1 hA hw⟩
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.tor_bound m hm
    exact ⟨N, h1, h2, h3, h4.mono h1 hA hw⟩

/-! ### 2. Shapes of connected tuples -/

/-- A record function that is additive on meeting supports is additive on connected tuples. -/
lemma record_of_tuple {Site : Type*} [DecidableEq Site] {n : ℕ} {γ : Fin n → Finset Site × ℕ}
    (Rec : Finset Site → ℕ → Prop)
    (hu : ∀ X Y s s', Rec X s → Rec Y s' → ∀ p, p ∈ X → p ∈ Y → Rec (X ∪ Y) (s + s')) (hn : 0 < n)
    (hc : ursOf (meetRel fun i => (γ i).1) ≠ 0) (h : ∀ i, Rec (γ i).1 (γ i).2) :
    Rec (Finset.univ.biUnion fun i => (γ i).1) (∑ i, (γ i).2) := by
  have hconn : IsSuppConnected (fun i : Fin n => (γ i).1) Finset.univ := by
    intro u _ v _
    refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ (connected_of_ursOf_ne_zero hc u v)
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
    rcases hab with hab | hab
    · exact hab
    · exact fun hd => hab hd.symm
  refine connected_induction hconn (fun C => Rec (C.biUnion fun i => (γ i).1) (∑ i ∈ C, (γ i).2))
    (Finset.mem_univ ⟨0, hn⟩) ?_ ?_
  · simpa using h ⟨0, hn⟩
  · intro C' _ h1 i _ hi h2
    obtain ⟨j, hj, hij⟩ := h2
    obtain ⟨p, hp, hp'⟩ := Finset.not_disjoint_iff.mp hij
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact hu _ _ _ _ (h i) h1 p hp' (Finset.mem_biUnion.mpr ⟨j, hj, hp⟩)

lemma ursOf_ne_zero_of_logCoef {n : ℕ} {r : Fin n → Fin n → Prop} (h : logCoef n r ≠ 0) : ursOf r ≠ 0 :=
  right_ne_zero_of_mul h

lemma ursOf_ne_zero_of_absCoef {n : ℕ} {r : Fin n → Fin n → Prop} (h : absCoef n r ≠ 0) : ursOf r ≠ 0 :=
  ursOf_ne_zero_of_logCoef (abs_ne_zero.mp h)

/-- A property of supports and loads that adds on meeting supports holds for connected sums. -/
lemma record_of_clusG {Site : Type*} [DecidableEq Site] {j : ℕ} (hj : 1 ≤ j)
    {c : ∀ n : ℕ, (Fin n → Fin n → Prop) → ℝ} (hcoef : ∀ n r, c n r ≠ 0 → ursOf r ≠ 0)
    {k : Finset Site → ℕ → ℝ} (Rec : Finset Site → ℕ → Prop)
    (hu : ∀ X Y s s', Rec X s → Rec Y s' → ∀ p, p ∈ X → p ∈ Y → Rec (X ∪ Y) (s + s'))
    (hk : ∀ X s, k X s ≠ 0 → Rec X s) {Y : Finset Site} {s : ℕ} (h : clusG j c k Y s ≠ 0) : Rec Y s := by
  obtain ⟨n, hn, γ, hγ, h1, h2⟩ := exists_tuple_of_clusG_ne_zero h
  have h3 := record_of_tuple Rec hu (by omega) (hcoef n _ h1) fun i => hk _ _ (h2 i)
  rwa [(mem_clusIdx.mp hγ).1, (mem_clusIdx.mp hγ).2] at h3

lemma latOk_clusG {j : ℕ} (hj : 1 ≤ j) {c : ∀ n : ℕ, (Fin n → Fin n → Prop) → ℝ}
    (hcoef : ∀ n r, c n r ≠ 0 → ursOf r ≠ 0) {k : Finset LatticeSite → ℕ → ℝ}
    (hk : ∀ X s, k X s ≠ 0 → LLab.Ok R ((X, ∅), s)) {Y : Finset LatticeSite} {s : ℕ}
    (h : clusG j c k Y s ≠ 0) : LLab.Ok R ((Y, ∅), s) :=
  record_of_clusG hj hcoef (fun X s => LLab.Ok R ((X, ∅), s)) (fun X Y s s' hX hY p h1 h2 =>
    ⟨by have := hX.1; dsimp only at this ⊢; omega, ⟨p, Finset.mem_union_left _ h1⟩,
      fun e he => absurd he (Finset.notMem_empty e), hX.2.2.2.union hY.2.2.2 h1 h2⟩) hk h

lemma torOk_clusG {m : ℕ} [NeZero m] {j : ℕ} (hj : 1 ≤ j) {c : ∀ n : ℕ, (Fin n → Fin n → Prop) → ℝ}
    (hcoef : ∀ n r, c n r ≠ 0 → ursOf r ≠ 0) {k : Finset (TorusSite m) → ℕ → ℝ}
    (hk : ∀ X s, k X s ≠ 0 → TLab.Ok R (((X, ∅), s) : TLab m)) {Y : Finset (TorusSite m)} {s : ℕ}
    (h : clusG j c k Y s ≠ 0) : TLab.Ok R (((Y, ∅), s) : TLab m) :=
  record_of_clusG hj hcoef (fun X s => TLab.Ok R (((X, ∅), s) : TLab m)) (fun X Y s s' hX hY p h1 h2 =>
    ⟨by have := hX.1; dsimp only at this ⊢; omega, ⟨p, Finset.mem_union_left _ h1⟩,
      fun e he => absurd he (Finset.notMem_empty e), hX.2.2.2.union hY.2.2.2 h1 h2⟩) hk h

/-! ### 3. Connected sums of a pair -/

/-- The connected sums with at least `j` polymers of the letters of a pair. -/
noncomputable def clusAct (j : ℕ) (P : ActPair M) : ActPair M where
  lat l q := if l.1.2 = ∅ then clusG j logCoef (fun X s => P.lat ((X, ∅), s) q) l.1.1 l.2 else 0
  tor m l V := if l.1.2 = ∅ then clusG j logCoef (fun X s => P.tor m ((X, ∅), s) V) l.1.1 l.2 else 0

lemma measurable_clusG {Site Ω : Type*} [DecidableEq Site] [MeasurableSpace Ω] {j : ℕ}
    {c : ∀ n : ℕ, (Fin n → Fin n → Prop) → ℝ} {k : Ω → Finset Site → ℕ → ℝ}
    (h : ∀ X s, Measurable fun ω => k ω X s) (Y : Finset Site) (s : ℕ) :
    Measurable fun ω => clusG j c (k ω) Y s :=
  Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun _ _ =>
    (Finset.measurable_fun_prod _ fun _ _ => h _ _).const_mul _

theorem clusAct_str {j : ℕ} (hj : 1 ≤ j) (h : P.Str R Per) : (clusAct j P).Str R Per := by
  have hcoef : ∀ n (r : Fin n → Fin n → Prop), logCoef n r ≠ 0 → ursOf r ≠ 0 :=
    fun n r => ursOf_ne_zero_of_logCoef
  constructor
  · rintro ⟨⟨S, D⟩, s⟩ q h1
    simp only [clusAct] at h1
    split_ifs at h1 with hD
    · subst hD; exact latOk_clusG hj hcoef (fun X s h2 => h.lat_shape _ q h2) h1
    · exact absurd rfl h1
  · intro l q q' h1
    simp only [clusAct]
    split_ifs
    · exact clusG_congr fun X hX s _ => h.lat_local ((X, ∅), s) q q' fun x hx => h1 x (hX hx)
    · rfl
  · intro l
    simp only [clusAct]
    split_ifs
    · exact measurable_clusG (fun X s => h.lat_meas _) _ _
    · exact measurable_const
  · intro l u v q
    simp only [clusAct, h.lat_spin]
  · intro l g q
    simp only [clusAct, mapLabel, Finset.image_eq_empty]
    split_ifs
    · refine clusG_image (squareSym_injective g).injOn j logCoef fun X _ s _ => ?_
      have h2 := h.lat_square ((X, ∅), s) g q
      simp only [mapLabel, Finset.image_empty] at h2
      exact h2
    · rfl
  · rintro m _ hm ⟨⟨S, D⟩, s⟩ V h1
    simp only [clusAct] at h1
    split_ifs at h1 with hD
    · subst hD; exact torOk_clusG hj hcoef (fun X s h2 => h.tor_shape m hm _ V h2) h1
    · exact absurd rfl h1
  · intro m _ hm l q q' h1
    simp only [clusAct]
    split_ifs
    · exact clusG_congr fun X hX s _ => h.tor_local m hm ((X, ∅), s) q q' fun x hx => h1 x (hX hx)
    · rfl
  · intro m _ hm l
    simp only [clusAct]
    split_ifs
    · exact measurable_clusG (fun X s => h.tor_meas m hm _) _ _
    · exact measurable_const
  · intro m _ hm o l V hs hS _
    simp only [clusAct, torLabel, mapLabel, Finset.image_eq_empty]
    split_ifs
    · refine clusG_image (hS.injOn o) j logCoef fun X hX s hs' => ?_
      have h2 := h.compat m hm o ((X, ∅), s) V (hs.mono hs') (hS.mono hX)
        (fun e he => absurd he (Finset.notMem_empty e))
      simp only [torLabel, mapLabel, Finset.image_empty] at h2
      exact h2
    · rfl

/-- The majorant of the letters of a pair as a function of supports and loads. -/
lemma polyHit_of_hitLe {Site : Type} {Bond : Type*} [DecidableEq Site] {A w : ℝ} {N : CLabel Site Bond → ℝ}
    (h : HitLe A w N) : PolyHit A w fun X s => N ((X, ∅), s) := by
  intro x Λ
  refine le_trans (le_of_eq ?_) (h x (Λ.image fun p => ((p.1, ∅), p.2)))
  have hinj : ∀ p ∈ Λ.filter (fun p => x ∈ p.1), ∀ p' ∈ Λ.filter (fun p => x ∈ p.1),
      (((p.1, (∅ : Finset Bond)), p.2) : CLabel Site Bond) = ((p'.1, ∅), p'.2) → p = p' :=
    fun p _ p' _ h => by
      simp only [Prod.mk.injEq, and_true] at h; exact Prod.ext h.1 h.2
  rw [← Finset.sum_image (f := fun l : CLabel Site Bond => Real.exp (A * l.2) * N l) hinj]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext l
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨p, ⟨hp, hx⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hx⟩
  · rintro ⟨⟨p, hp, rfl⟩, hx⟩; exact ⟨p, ⟨hp, hx⟩, rfl⟩

lemma hitLe_of_polyHit {Site : Type} {Bond : Type*} [DecidableEq Site] [DecidableEq Bond] {A w : ℝ} {N : Finset Site → ℕ → ℝ}
    (h : PolyHit A w N) :
    HitLe A w fun l : CLabel Site Bond => if l.1.2 = ∅ then N l.1.1 l.2 else 0 := by
  intro x Λ
  have h1 : ∑ l ∈ Λ.filter (fun l => x ∈ l.1.1), Real.exp (A * l.2) *
      (if l.1.2 = ∅ then N l.1.1 l.2 else 0) =
      ∑ l ∈ (Λ.filter (fun l => x ∈ l.1.1)).filter (fun l => l.1.2 = ∅),
        Real.exp (A * l.2) * N l.1.1 l.2 := by
    rw [Finset.sum_filter fun l : CLabel Site Bond => l.1.2 = ∅]
    exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
  rw [h1]
  have hinj : ∀ l ∈ (Λ.filter (fun l => x ∈ l.1.1)).filter (fun l => l.1.2 = ∅),
      ∀ l' ∈ (Λ.filter (fun l => x ∈ l.1.1)).filter (fun l => l.1.2 = ∅),
      ((l.1.1, l.2) : Finset Site × ℕ) = (l'.1.1, l'.2) → l = l' := by
    intro l hl l' hl' h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1 ((Finset.mem_filter.mp hl).2.trans (Finset.mem_filter.mp hl').2.symm)) h.2
  rw [← Finset.sum_image (f := fun p : Finset Site × ℕ => Real.exp (A * p.2) * N p.1 p.2) hinj]
  refine le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl))
    (h x ((Λ.filter fun l => l.1.2 = ∅).image fun l => (l.1.1, l.2)))
  ext p
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨l, ⟨⟨hl, hx⟩, hD⟩, rfl⟩; exact ⟨⟨l, ⟨hl, hD⟩, rfl⟩, hx⟩
  · rintro ⟨⟨l, ⟨hl, hD⟩, rfl⟩, hx⟩; exact ⟨l, ⟨⟨hl, hx⟩, hD⟩, rfl⟩

lemma clusG_le_one {Site : Type*} [DecidableEq Site] {N : Finset Site → ℕ → ℝ} (h : ∀ X s, 0 ≤ N X s)
    {j : ℕ} (hj : 1 ≤ j) (Y : Finset Site) (s : ℕ) : clusG j absCoef N Y s ≤ clusG 1 absCoef N Y s :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hj) fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (absCoef_nonneg _ _) (Finset.prod_nonneg fun _ _ => h _ _)

/-- **Connected sums are regular.** -/
theorem clusAct_reg (G_kp : KoteckyPreissFacts) {j : ℕ} (hj : 1 ≤ j) (hw : 0 ≤ w)
    (hKw : siteConst R * w ≤ 1) (h : P.Reg R Per (A + 1) w) : (clusAct j P).Reg R Per A w := by
  have hK : 0 < siteConst R := by linarith [one_le_siteConst R]
  have hcoef : ∀ n (r : Fin n → Fin n → Prop), absCoef n r ≠ 0 → ursOf r ≠ 0 :=
    fun n r => ursOf_ne_zero_of_absCoef
  refine (clusAct_str hj h.str).reg ?_ fun m _ hm => ?_
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.lat_bound
    refine ⟨fun l => if l.1.2 = ∅ then clusG 1 absCoef (fun X s => N ((X, ∅), s)) l.1.1 l.2 else 0,
      fun l => ?_, ?_, fun l q => ?_, hitLe_of_polyHit (clus_hit G_kp hK hw hKw (fun X s => h1 _)
        (fun X s h0 => ⟨(h2 _ h0).2.1, (h2 _ h0).1, (h2 _ h0).card_le⟩) (polyHit_of_hitLe h4))⟩
    · dsimp only; split_ifs
      · exact clusG_nonneg (fun X s => h1 _) _ _
      · exact le_rfl
    · rintro ⟨⟨S, D⟩, s⟩ h0
      dsimp only at h0
      split_ifs at h0 with hD
      · subst hD; exact latOk_clusG le_rfl hcoef (fun X s h5 => h2 _ h5) h0
      · exact absurd rfl h0
    · simp only [clusAct]
      split_ifs
      · exact (abs_clusG_le (fun X s => h3 _ q) _ _).trans (clusG_le_one (fun X s => h1 _) hj _ _)
      · rw [abs_zero]
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.tor_bound m hm
    refine ⟨fun l => if l.1.2 = ∅ then clusG 1 absCoef (fun X s => N ((X, ∅), s)) l.1.1 l.2 else 0,
      fun l => ?_, ?_, fun l q => ?_, hitLe_of_polyHit (clus_hit G_kp hK hw hKw (fun X s => h1 _)
        (fun X s h0 => ⟨(h2 _ h0).2.1, (h2 _ h0).1, (h2 _ h0).card_le⟩) (polyHit_of_hitLe h4))⟩
    · dsimp only; split_ifs
      · exact clusG_nonneg (fun X s => h1 _) _ _
      · exact le_rfl
    · rintro ⟨⟨S, D⟩, s⟩ h0
      dsimp only at h0
      split_ifs at h0 with hD
      · subst hD; exact torOk_clusG le_rfl hcoef (fun X s h5 => h2 _ h5) h0
      · exact absurd rfl h0
    · simp only [clusAct]
      split_ifs
      · exact (abs_clusG_le (fun X s => h3 _ q) _ _).trans (clusG_le_one (fun X s => h1 _) hj _ _)
      · rw [abs_zero]

/-- The connected sums with at least two polymers and at least one polymer of the second kind. -/
noncomputable def diffAct (P Q : ActPair M) : ActPair M :=
  addAct (clusAct 2 (addAct P Q)) (negAct (clusAct 2 P))

lemma diffAct_str (h : P.Str R Per) (k : Q.Str R Per) : (diffAct P Q).Str R Per :=
  (clusAct_str (by norm_num) (h.add k)).add (clusAct_str (by norm_num) h).neg

/-! ### 4. Eight derivatives of connected sums -/

lemma prod_add_sub_prod {n : ℕ} (x y : Fin n → ℝ) : ∏ i, (x i + y i) - ∏ i, x i =
    ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅, ∏ i, if i ∈ t then y i else x i := by
  have h1 : ∏ i, (x i + y i) =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, ∏ i, if i ∈ t then y i else x i := by
    rw [Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) => add_comm (x i) (y i), Finset.prod_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_ite]
    congr 1
    · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
    · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  rw [h1, ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset (Finset.univ : Finset (Fin n)))]
  simp

lemma succ_pow_eight_le {n : ℕ} (hn : 1 ≤ n) : ((n : ℝ) + 1) ^ 8 ≤ 256 ^ n := by
  have h1 : (n : ℝ) + 1 ≤ 2 ^ n := by
    have h2 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    exact_mod_cast h2
  calc ((n : ℝ) + 1) ^ 8 ≤ (2 ^ n) ^ 8 := pow_le_pow_left₀ (by positivity) h1 8
    _ = 256 ^ n := by rw [← pow_mul, mul_comm n 8, pow_mul]; norm_num

/-- **Eight derivatives of connected sums.** -/
theorem clus_diff_C8 {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {S : Type*}
    [DecidableEq S] {dist : S → ℝ} {t : ℝ} {dom : Set (S → M.G)}
    {kv kf : Finset S → ℕ → (S → M.G) → ℝ} {Nv Nf : Finset S → ℕ → ℝ} (hNv : ∀ X s, 0 ≤ Nv X s)
    (hNf : ∀ X s, 0 ≤ Nf X s) {Y : Finset S} {s : ℕ}
    (hv : ∀ X ⊆ Y, ∀ s' ≤ s, C8Bound M T dist t dom (kv X s') (Nv X s'))
    (hf : ∀ X ⊆ Y, ∀ s' ≤ s, C8Bound M T dist t dom (kf X s') (Nf X s')) :
    C8Bound M T dist t dom (fun q => clusG 2 logCoef (fun X s => kv X s q + kf X s q) Y s -
      clusG 2 logCoef (fun X s => kv X s q) Y s) (8 ^ 8 * diffMaj Nv Nf Y s) := by
  have hterm : ∀ n ∈ Finset.Icc 2 s, ∀ γ ∈ clusIdx Y s n, C8Bound M T dist t dom
      (fun q => logCoef n (meetRel fun i => (γ i).1) *
        ∑ u ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
          ∏ i, if i ∈ u then kf (γ i).1 (γ i).2 q else kv (γ i).1 (γ i).2 q)
      (8 ^ 8 * (absCoef n (meetRel fun i => (γ i).1) *
        (∏ i, (256 * Nv (γ i).1 (γ i).2 + 256 * Nf (γ i).1 (γ i).2) -
          ∏ i, 256 * Nv (γ i).1 (γ i).2))) := by
    intro n hn γ hγ
    have h1 : ∀ u ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅, C8Bound M T dist t dom
        (fun q => ∏ i, if i ∈ u then kf (γ i).1 (γ i).2 q else kv (γ i).1 (γ i).2 q)
        (8 ^ 8 * (((Finset.univ : Finset (Fin n)).card : ℝ) + 1) ^ 8 *
          ∏ i, if i ∈ u then Nf (γ i).1 (γ i).2 else Nv (γ i).1 (γ i).2) := by
      intro u _
      refine C8Bound.prod Finset.univ fun i _ => ?_
      by_cases hi : i ∈ u
      · simp only [hi, ite_true]; exact hf _ (clusIdx_sub hγ i).1 _ (clusIdx_sub hγ i).2
      · simp only [hi, ite_false]; exact hv _ (clusIdx_sub hγ i).1 _ (clusIdx_sub hγ i).2
    refine ((C8Bound.sum _ h1).const_mul _).weaken subset_rfl ?_
    rw [← Finset.mul_sum, ← prod_add_sub_prod, Finset.card_univ, Fintype.card_fin]
    have h2 : ∏ i, (256 * Nv (γ i).1 (γ i).2 + 256 * Nf (γ i).1 (γ i).2) - ∏ i, 256 * Nv (γ i).1 (γ i).2 =
        256 ^ n * (∏ i, (Nv (γ i).1 (γ i).2 + Nf (γ i).1 (γ i).2) - ∏ i, Nv (γ i).1 (γ i).2) := by
      simp only [← mul_add, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      ring
    rw [h2]
    have h3 := diffMaj_term_nonneg (fun i => hNv (γ i).1 (γ i).2) fun i => hNf (γ i).1 (γ i).2
    have h4 := succ_pow_eight_le (show 1 ≤ n by have := (Finset.mem_Icc.mp hn).1; omega)
    calc |logCoef n (meetRel fun i => (γ i).1)| * (8 ^ 8 * ((n : ℝ) + 1) ^ 8 *
          (∏ i, (Nv (γ i).1 (γ i).2 + Nf (γ i).1 (γ i).2) - ∏ i, Nv (γ i).1 (γ i).2))
        ≤ |logCoef n (meetRel fun i => (γ i).1)| * (8 ^ 8 * 256 ^ n *
          (∏ i, (Nv (γ i).1 (γ i).2 + Nf (γ i).1 (γ i).2) - ∏ i, Nv (γ i).1 (γ i).2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ h3) (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by unfold absCoef; ring
  have hall := C8Bound.sum (Finset.Icc 2 s) fun n hn => C8Bound.sum (clusIdx Y s n) (hterm n hn)
  refine (hall.congr ?_).weaken subset_rfl (le_of_eq ?_)
  · funext q
    unfold clusG
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← mul_sub, prod_add_sub_prod]
  · unfold diffMaj
    simp only [Finset.mul_sum]

end PCMMassGap
