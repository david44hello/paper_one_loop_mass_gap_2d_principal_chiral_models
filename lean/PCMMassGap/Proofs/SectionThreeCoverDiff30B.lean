-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCoverOrbit30B
import Mathlib

/-!
# Section 3, the cover: the regular errors made of connected sums

* `errAct_lat_C8`, `errAct_tor_C8`: normalized derivatives of the pair of an error family, seen from any
  site at bounded distance.
* `ActPair.toErr`: an error family from a pair, every support anchored at each of its sites with equal
  weight, and `toErr_sum`, its torus sum.
* `diffErr_reg`: the connected sums with at least two polymers and at least one of the second kind form a
  regular error family, with norm of the order of the product of the two norms.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Classical MeasureTheory

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {R : ℕ}
  {Per : ℕ → Prop} {F : ErrFamily M}

/-! ### 1. Connected supports -/

/-- Any two points of `X` are linked inside `X`. -/
def ConnIn {S : Type*} (adj : S → S → Prop) (X : Finset S) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, Relation.ReflTransGen (fun u v => u ∈ X ∧ v ∈ X ∧ adj u v) x y

/-- Nearest neighbors on `ℤ²`. -/
def latAdj (u v : LatticeSite) : Prop := |u.1 - v.1| + |u.2 - v.2| = 1

/-- Nearest neighbors on the torus. -/
def torAdj (m : ℕ) (u v : TorusSite m) : Prop := torusSiteDist m u v = 1

lemma connIn_of_root {S : Type*} {adj : S → S → Prop} (hs : ∀ u v, adj u v → adj v u) {X : Finset S} {o : S}
    (h : ∀ x ∈ X, Relation.ReflTransGen (fun u v => u ∈ X ∧ v ∈ X ∧ adj u v) o x) : ConnIn adj X := by
  intro x hx y hy
  have hsymm : ∀ {a b : S}, Relation.ReflTransGen (fun u v => u ∈ X ∧ v ∈ X ∧ adj u v) a b →
      Relation.ReflTransGen (fun u v => u ∈ X ∧ v ∈ X ∧ adj u v) b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hs _ _ hstep.2.2⟩ ih
  exact (hsymm (h x hx)).trans (h y hy)

lemma ConnIn.union {S : Type*} [DecidableEq S] {adj : S → S → Prop} {X Y : Finset S} (hX : ConnIn adj X)
    (hY : ConnIn adj Y) {p : S} (h1 : p ∈ X) (h2 : p ∈ Y) : ConnIn adj (X ∪ Y) := by
  have hX' : ∀ x ∈ X, ∀ y ∈ X, Relation.ReflTransGen (fun u v => u ∈ X ∪ Y ∧ v ∈ X ∪ Y ∧ adj u v) x y :=
    fun x hx y hy => Relation.ReflTransGen.mono (fun a b h => ⟨Finset.mem_union_left _ h.1,
      Finset.mem_union_left _ h.2.1, h.2.2⟩) _ _ (hX x hx y hy)
  have hY' : ∀ x ∈ Y, ∀ y ∈ Y, Relation.ReflTransGen (fun u v => u ∈ X ∪ Y ∧ v ∈ X ∪ Y ∧ adj u v) x y :=
    fun x hx y hy => Relation.ReflTransGen.mono (fun a b h => ⟨Finset.mem_union_right _ h.1,
      Finset.mem_union_right _ h.2.1, h.2.2⟩) _ _ (hY x hx y hy)
  intro x hx y hy
  rcases Finset.mem_union.mp hx with h | h <;> rcases Finset.mem_union.mp hy with h' | h'
  · exact hX' x h y h'
  · exact (hX' x h p h1).trans (hY' p h2 y h')
  · exact (hY' x h p h2).trans (hX' p h1 y h')
  · exact hY' x h y h'

lemma ConnIn.image {S S' : Type*} [DecidableEq S'] {adj : S → S → Prop} {adj' : S' → S' → Prop} {X : Finset S}
    (hX : ConnIn adj X) (f : S → S') (hf : ∀ u v, adj u v → adj' (f u) (f v)) : ConnIn adj' (X.image f) := by
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  exact (hX a ha b hb).lift f fun u v h => ⟨Finset.mem_image_of_mem f h.1, Finset.mem_image_of_mem f h.2.1,
    hf u v h.2.2⟩

lemma latAdj_symm (u v : LatticeSite) (h : latAdj u v) : latAdj v u := by
  unfold latAdj at h ⊢; rwa [abs_sub_comm v.1, abs_sub_comm v.2]

lemma torAdj_symm (m : ℕ) (u v : TorusSite m) (h : torAdj m u v) : torAdj m v u := by
  unfold torAdj at h ⊢; rwa [torusSiteDist_symm]

lemma torAdj_of_latAdj {m : ℕ} [NeZero m] (hm : 4 ≤ m) (o : TorusSite m) (u v : LatticeSite)
    (h : latAdj u v) : torAdj m (torMap o u) (torMap o v) := by
  have h1 : latDistNat u v = 1 := by
    have h2 := latDistNat_cast u v
    unfold latAdj at h
    rw [h] at h2; exact_mod_cast h2
  unfold torAdj
  rw [torusSiteDist_torMap o u v (by omega), h1]

lemma errAct_lat_conn (hF : F.Str R Per) {X : Finset LatticeSite} {s : ℕ} {q : LatticeSite → M.G}
    (h : (errAct R F).lat ((X, ∅), s) q ≠ 0) : ConnIn latAdj X := by
  obtain ⟨a, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hD : (unTr a ((X, ∅), s)).1.2 = ∅ := by by_contra hD; exact h1 (ite_eq_right hD)
  beta_reduce at h1
  rw [ite_eq_left hD] at h1
  have h2 := (hF.bulk_shape _ _ fun h0 => h1 (by rw [h0]; rfl)).2.2.1
  have h3 := (connIn_of_root latAdj_symm h2).image (adj' := latAdj) (latTr a) fun u v h => by
    unfold latAdj latTr at *; simpa using h
  have h4 : (unTr a ((X, ∅), s)).1.1.image (latTr a) = X := by
    simp only [unTr, mapLabel, Finset.image_image]
    exact (Finset.image_congr fun x _ => latTr_neg a x).trans Finset.image_id
  rwa [h4] at h3

lemma errAct_tor_conn (hF : F.Str R Per) {m : ℕ} [NeZero m] (hm : Per m) (hm4 : 4 ≤ m)
    {X : Finset (TorusSite m)} {s : ℕ} {V : TorusConfig M m} (h : (errAct R F).tor m ((X, ∅), s) V ≠ 0) :
    ConnIn (torAdj m) X := by
  simp only [errAct, anchoredAct] at h
  split_ifs at h with hs
  · obtain ⟨o, ho, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hg := (Finset.mem_filter.mp ho).2
    split_ifs at h1 with hD
    · have h2 := (hF.bulk_shape _ _ fun h0 => h1 (by rw [h0]; rfl)).2.2.1
      have h3 := (connIn_of_root latAdj_symm h2).image (torMap o) (torAdj_of_latAdj hm4 o)
      have h4 : (liftLabel o ((X, (∅ : Finset (TorusBond m))), s)).1.1.image (torMap o) = X :=
        congrArg (fun l => l.1.1) hg
      rwa [h4] at h3
    · exact absurd rfl h1
  · rw [errWind_eq, ite_eq_left rfl] at h
    obtain ⟨o, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact connIn_of_root (torAdj_symm m) (hF.wind_shape m hm o X s fun h0 => h1 (by rw [h0]; rfl)).2.2.2.1

lemma clusG_conn {S : Type*} [DecidableEq S] {adj : S → S → Prop} {k : Finset S → ℕ → ℝ}
    (hk : ∀ X s, k X s ≠ 0 → ConnIn adj X) {Y : Finset S} {s : ℕ} (h : clusG 2 logCoef k Y s ≠ 0) :
    ConnIn adj Y :=
  record_of_clusG (by norm_num) (fun _ _ => ursOf_ne_zero_of_logCoef) (fun X _ => ConnIn adj X)
    (fun _ _ _ _ hX hY _ h1 h2 => hX.union hY h1 h2) hk h

/-! ### 2. Normalized derivatives seen from another site -/

lemma C8Bound.recenter {S : Type*} {dist₁ dist₂ : S → ℝ} {t D K : ℝ} {dom : Set (S → M.G)}
    {f : (S → M.G) → ℝ} (hf : C8Bound M T dist₁ t dom f K) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (h₂ : ∀ y, 0 ≤ dist₂ y) (h : ∀ y, 1 + dist₂ y ≤ (1 + D) * (1 + dist₁ y)) :
    C8Bound M T dist₂ (t / (1 + D) ^ 8) dom f K := by
  refine hf.mono subset_rfl le_rfl fun y => ⟨?_, ?_⟩
  · have := h₂ y; positivity
  · have h1 : (1 + dist₂ y) ^ 8 ≤ (1 + D) ^ 8 * (1 + dist₁ y) ^ 8 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [h₂ y]) (h y) 8
    have h2 : (0 : ℝ) < (1 + D) ^ 8 := by positivity
    calc t / (1 + D) ^ 8 * (1 + dist₂ y) ^ 8
        ≤ t / (1 + D) ^ 8 * ((1 + D) ^ 8 * (1 + dist₁ y) ^ 8) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = t * (1 + dist₁ y) ^ 8 := by field_simp

lemma smallOn_tr {t : ℝ} {X : Finset LatticeSite} {a : LatticeSite} {q : LatticeSite → M.G}
    (h : SmallOn M t X q) : SmallOn M t (X.image (latTr (latNeg a))) fun x => q (latTr a x) := by
  have h0 : ∀ y, y ∈ X.image (latTr (latNeg a)) → latTr a y ∈ X := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; rwa [latTr_neg]
  intro e h1 h2
  have h3 := h (bondTr a e) (h0 _ h1) (by rw [latBondTip_tr]; exact h0 _ h2)
  unfold latBondChord at h3 ⊢
  rwa [latBondTip_tr] at h3

lemma latNorm_nonneg (x : LatticeSite) : 0 ≤ latNorm x := by rw [latNorm_eq]; exact Nat.cast_nonneg _

/-- Normalized derivatives of the activities on `ℤ²`, seen from the origin. -/
lemma errAct_lat_C8 (hF : F.Str R Per) {t : ℝ} (ht : 0 ≤ t) {N : Finset LatticeSite × ℕ → ℝ}
    (hN : ∀ l, 0 ≤ N l) (hC : ∀ X s, C8Bound M T latNorm t {q | SmallOn M (4 * t) X q} (F.bulk X s) (N (X, s)))
    (X : Finset LatticeSite) (s : ℕ) {D : ℝ} (hD : 0 ≤ D) (hXD : ∀ a ∈ X, latNorm a ≤ D) :
    C8Bound M T latNorm (t / (1 + D) ^ 8) {q | SmallOn M (4 * t) X q}
      (fun q => (errAct R F).lat ((X, ∅), s) q) (latMaj (errMaj R N) ((X, ∅), s)) := by
  refine C8Bound.sum X fun a ha => ?_
  have hE : (unTr a ((X, ∅), s)).1.2 = ∅ := Finset.image_empty _
  simp only [hE, ite_true]
  by_cases h0 : F.bulk (unTr a ((X, ∅), s)).1.1 (unTr a ((X, ∅), s)).2 = 0
  · simp only [h0, Pi.zero_apply]
    exact C8Bound.zero (errMaj_nonneg hN _)
  · obtain ⟨h1, h2, -, h4⟩ := hF.bulk_shape _ _ h0
    have hok : ErrOk R (unTr a ((X, ∅), s)) := ⟨⟨⟨h1, ⟨_, h2⟩, fun e he => by
      rw [hE] at he; exact absurd he (Finset.notMem_empty e), h4⟩, h2⟩, hE⟩
    have hmaj : errMaj R N (unTr a ((X, ∅), s)) =
        N ((unTr a ((X, ∅), s)).1.1, (unTr a ((X, ∅), s)).2) := ite_eq_left hok
    rw [hmaj]
    have h5 := (hC (unTr a ((X, ∅), s)).1.1 (unTr a ((X, ∅), s)).2).pullback
      (dist := fun y => latNorm (latTr (latNeg a) y)) (dom := {q | SmallOn M (4 * t) X q}) (latTr a)
      (fun x => by
        rw [latTr_neg']
        exact ⟨mul_nonneg ht (pow_nonneg (by linarith [latNorm_nonneg x]) 8), le_rfl⟩)
      fun q hq => smallOn_tr hq
    refine h5.recenter hD ht latNorm_nonneg fun y => ?_
    have h6 : latNorm y ≤ latNorm a + latNorm (latTr (latNeg a) y) := by
      rw [latNorm_eq, latNorm_eq, latNorm_eq]
      have h7 := latDistNat_triangle y a (0, 0)
      have h8 : latDistNat (latTr (latNeg a) y) (0, 0) = latDistNat y a := by
        rw [← latTr_self_neg a, latDistNat_tr]
      rw [h8]
      have h9 : latDistNat y (0, 0) ≤ latDistNat a (0, 0) + latDistNat y a := by omega
      exact_mod_cast h9
    nlinarith [hXD a ha, latNorm_nonneg (latTr (latNeg a) y)]

/-- Normalized derivatives of the activities on the torus, seen from the site `o`. -/
lemma errAct_tor_C8 (hF : F.Str R Per) {m : ℕ} [NeZero m] (hm : Per m) {t : ℝ} (ht : 0 ≤ t)
    {N : Finset LatticeSite × ℕ → ℝ} (hN : ∀ l, 0 ≤ N l)
    (hC : ∀ X s, C8Bound M T latNorm t {q | SmallOn M (4 * t) X q} (F.bulk X s) (N (X, s)))
    {N' : TorusSite m → Finset (TorusSite m) × ℕ → ℝ} (hN' : ∀ o l, 0 ≤ N' o l)
    (hC' : ∀ o X s, C8Bound M T (fun x => (torusSiteDist m o x : ℝ)) t {V | SmallOnTorus M m (4 * t) X V}
      (F.wind m o X s) (N' o (X, s)))
    (X : Finset (TorusSite m)) (s : ℕ) (o : TorusSite m) {D : ℝ} (hD : 0 ≤ D)
    (hXD : ∀ a ∈ X, (torusSiteDist m o a : ℝ) ≤ D) :
    C8Bound M T (fun x => (torusSiteDist m o x : ℝ)) (t / (1 + D) ^ 8) {V | SmallOnTorus M m (4 * t) X V}
      (fun V => (errAct R F).tor m ((X, ∅), s) V)
      (torMaj (errMaj R N) ((X, ∅), s) + windMaj R N' ((X, ∅), s)) := by
  have hrec : ∀ o' ∈ X, ∀ y : TorusSite m,
      1 + (torusSiteDist m o y : ℝ) ≤ (1 + D) * (1 + (torusSiteDist m o' y : ℝ)) := by
    intro o' ho' y
    have h1 : (torusSiteDist m o y : ℝ) ≤ torusSiteDist m o o' + torusSiteDist m o' y := by
      exact_mod_cast torusSiteDist_triangle m o o' y
    have h2 : (0 : ℝ) ≤ torusSiteDist m o' y := Nat.cast_nonneg _
    nlinarith [hXD o' ho']
  have hmaj1 : 0 ≤ torMaj (errMaj R N) (((X, ∅), s) : TLab m) :=
    Finset.sum_nonneg fun _ _ => errMaj_nonneg hN _
  have hmaj2 := windMaj_nonneg (R := R) hN' (((X, ∅), s) : TLab m)
  by_cases hs : IsShort m R s
  · have h1 : (fun V => (errAct R F).tor m ((X, ∅), s) V) = fun V =>
        ∑ o' ∈ X.filter (fun o' => GoodLift o' (((X, ∅), s) : TLab m)),
          (if (liftLabel o' (((X, ∅), s) : TLab m)).1.2 = ∅ then
            F.bulk (liftLabel o' (((X, ∅), s) : TLab m)).1.1 s (anchoredCfg V o') else 0) := by
      funext V; simp only [errAct, anchoredAct]; rw [ite_eq_left hs]; rfl
    rw [h1]
    refine (C8Bound.sum _ (k := fun o' => errMaj R N (liftLabel o' (((X, ∅), s) : TLab m)))
      fun o' ho' => ?_).weaken subset_rfl (le_add_of_nonneg_right hmaj2)
    obtain ⟨ho', hg⟩ := Finset.mem_filter.mp ho'
    by_cases h0 : (liftLabel o' (((X, ∅), s) : TLab m)).1.2 = ∅ ∧
        F.bulk (liftLabel o' (((X, ∅), s) : TLab m)).1.1 s ≠ 0
    · simp only [h0.1, ite_true]
      obtain ⟨k1, k2, -, k4⟩ := hF.bulk_shape _ _ h0.2
      have hok : ErrOk R (liftLabel o' (((X, ∅), s) : TLab m)) := ⟨⟨⟨k1, ⟨_, k2⟩, fun e he => by
        rw [h0.1] at he; exact absurd he (Finset.notMem_empty e), k4⟩, k2⟩, h0.1⟩
      have hmaj : errMaj R N (liftLabel o' (((X, ∅), s) : TLab m)) =
          N ((liftLabel o' (((X, ∅), s) : TLab m)).1.1, s) := ite_eq_left hok
      rw [hmaj]
      have hS : (liftLabel o' (((X, ∅), s) : TLab m)).1.1.image (torMap o') = X :=
        congrArg (fun l => l.1.1) hg
      exact ((hC _ s).place ht o' hS.le).recenter hD ht (fun _ => Nat.cast_nonneg _) (hrec o' ho')
    · have h2 : (fun V : TorusConfig M m => if (liftLabel o' (((X, ∅), s) : TLab m)).1.2 = ∅ then
          F.bulk (liftLabel o' (((X, ∅), s) : TLab m)).1.1 s (anchoredCfg V o') else 0) = fun _ => 0 := by
        funext V
        split_ifs with h3
        · by_contra h4
          exact h0 ⟨h3, fun h5 => h4 (by rw [h5]; rfl)⟩
        · rfl
      rw [h2]
      exact C8Bound.zero (errMaj_nonneg hN _)
  · have h1 : (fun V => (errAct R F).tor m ((X, ∅), s) V) = fun V => ∑ o', F.wind m o' X s V := by
      funext V; simp only [errAct, anchoredAct]; rw [ite_eq_right hs, errWind_eq, ite_eq_left rfl]
    rw [h1]
    by_cases h0 : ∃ o', F.wind m o' X s ≠ 0
    · obtain ⟨o₁, ho₁⟩ := h0
      obtain ⟨k1, k2, k3, -, k5⟩ := hF.wind_shape m hm o₁ X s ho₁
      have hok : WindOk R (((X, ∅), s) : TLab m) :=
        ⟨⟨⟨k1, ⟨_, k3⟩, fun e he => absurd he (Finset.notMem_empty e), k5⟩, k2⟩, rfl⟩
      have hmaj : windMaj R N' (((X, ∅), s) : TLab m) = ∑ o', N' o' (X, s) := ite_eq_left hok
      rw [hmaj]
      refine (C8Bound.sum Finset.univ (k := fun o' => N' o' (X, s)) fun o' _ => ?_).weaken subset_rfl
        (le_add_of_nonneg_left hmaj1)
      by_cases h2 : F.wind m o' X s = 0
      · have h3 : (fun V => F.wind m o' X s V) = fun _ => 0 := by funext V; rw [h2]; rfl
        exact (C8Bound.zero (hN' _ _)).congr h3
      · exact (hC' o' X s).recenter hD ht (fun _ => Nat.cast_nonneg _)
          (hrec o' (hF.wind_shape m hm o' X s h2).2.2.1)
    · push Not at h0
      have h2 : (fun V => ∑ o', F.wind m o' X s V) = fun _ => 0 := by
        funext V; exact Finset.sum_eq_zero fun o' _ => by rw [h0 o']; rfl
      rw [h2]
      exact C8Bound.zero (add_nonneg hmaj1 hmaj2)

/-! ### 3. An error family from a pair -/

/-- An error family from the letters of a pair. Every support is anchored at each of its sites with weight
`1 / |X|`. -/
noncomputable def ActPair.toErr (R : ℕ) (P : ActPair M) : ErrFamily M where
  bulk X s q := if ((0, 0) : LatticeSite) ∈ X then ((X.card : ℝ))⁻¹ * P.lat ((X, ∅), s) q else 0
  wind m o X s V := if o ∈ X ∧ ¬IsShort m R s then ((X.card : ℝ))⁻¹ * P.tor m ((X, ∅), s) V else 0

lemma ActPair.Str.lat_lift {P : ActPair M} (hP : P.Str R Per) {m : ℕ} [NeZero m] (hm : Per m)
    {o : TorusSite m} {l : TLab m} (hg : GoodLift o l) (hs : IsShort m R l.2) (V : TorusConfig M m) :
    P.lat (liftLabel o l) (anchoredCfg V o) = P.tor m l V := by
  have hB : BondsIn (liftLabel o l).1.2 (liftLabel o l).1.1 := liftBonds_in o _ _
  have key : LatSmall m (liftLabel o l).1.1 → P.lat (liftLabel o l) (anchoredCfg V o) = P.tor m l V := by
    intro h
    have h1 := hP.compat m hm o (liftLabel o l) V hs h hB
    rw [hg] at h1; exact h1.symm
  by_cases h1 : P.lat (liftLabel o l) (anchoredCfg V o) = 0
  · by_cases h2 : P.tor m l V = 0
    · rw [h1, h2]
    · exact key (latSmall_liftSet (torSmall_of_record hs (hP.tor_shape m hm l V h2).2.2.2) o)
  · exact key (latSmall_of_record hs (hP.lat_shape _ _ h1).2.2.2)

/-- The error family of a pair has the torus activities of the letters of the pair. -/
lemma errAct_toErr {P : ActPair M} (hP : P.Str R Per) {m : ℕ} [NeZero m] (hm : Per m) (hm4 : 4 ≤ m)
    (X : Finset (TorusSite m)) (s : ℕ) (V : TorusConfig M m) :
    (errAct R (P.toErr R)).tor m ((X, ∅), s) V = P.tor m ((X, ∅), s) V := by
  have hcard : P.tor m ((X, ∅), s) V ≠ 0 → (X.card : ℝ) ≠ 0 := fun h =>
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hP.tor_shape m hm _ V h).2.1).ne'
  simp only [errAct, anchoredAct]
  split_ifs with hs
  · have h1 : ∀ o ∈ X.filter (fun o => GoodLift o (((X, ∅), s) : TLab m)),
        (if (liftLabel o (((X, ∅), s) : TLab m)).1.2 = ∅ then (P.toErr R).bulk
          (liftLabel o (((X, ∅), s) : TLab m)).1.1 (liftLabel o (((X, ∅), s) : TLab m)).2
          (anchoredCfg V o) else 0) = ((X.card : ℝ))⁻¹ * P.tor m ((X, ∅), s) V := by
      intro o ho
      obtain ⟨ho, hg⟩ := Finset.mem_filter.mp ho
      have hE : (liftLabel o (((X, ∅), s) : TLab m)).1.2 = ∅ := by
        have h2 : (torLabel o (liftLabel o (((X, ∅), s) : TLab m))).1.2 = ∅ := by rw [hg]
        exact Finset.image_eq_empty.mp h2
      have h0 : ((0, 0) : LatticeSite) ∈ (liftLabel o (((X, ∅), s) : TLab m)).1.1 := zero_mem_liftSet ho
      have hl : (((liftLabel o (((X, ∅), s) : TLab m)).1.1, (∅ : Finset LatticeBond)),
          (liftLabel o (((X, ∅), s) : TLab m)).2) = liftLabel o (((X, ∅), s) : TLab m) :=
        Prod.ext (Prod.ext rfl hE.symm) rfl
      simp only [ActPair.toErr]
      rw [ite_eq_left hE, ite_eq_left h0, hl, hP.lat_lift hm hg hs V]
      by_cases h2 : P.tor m ((X, ∅), s) V = 0
      · rw [h2, mul_zero, mul_zero]
      · have h3 := latSmall_liftSet (torSmall_of_record hs (hP.tor_shape m hm _ V h2).2.2.2) o
        have h4 : (torLabel o (liftLabel o (((X, ∅), s) : TLab m))).1.1 = X := by rw [hg]
        have h5 : X.card = (liftLabel o (((X, ∅), s) : TLab m)).1.1.card := by
          conv_lhs => rw [← h4]
          exact Finset.card_image_of_injOn (h3.injOn o)
        rw [h5]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    by_cases h2 : P.tor m ((X, ∅), s) V = 0
    · rw [h2, mul_zero, mul_zero]
    · rw [Finset.filter_true_of_mem fun o ho => goodLift_of_ok hm4 (hP.tor_shape m hm _ V h2) hs ho]
      have h5 := hcard h2
      field_simp
  · rw [errWind_eq, ite_eq_left rfl]
    simp only [ActPair.toErr, hs, not_false_eq_true, and_true]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h1 : Finset.univ.filter (fun o => o ∈ X) = X := by ext o; simp
    rw [h1]
    by_cases h2 : P.tor m ((X, ∅), s) V = 0
    · rw [h2, mul_zero, mul_zero]
    · have h5 := hcard h2
      field_simp

/-- Torus sum of a regular error family as a sum over supports and loads. -/
lemma torusSum_eq {L : ℕ} {Cadm P H A cap : ℝ} {F : ErrFamily M} (hF : F.Reg T L Cadm P H A cap)
    (hA : 0 ≤ A) (ht : 0 < terminalCutoff P H) (hR : 1 ≤ levelRad H) (m : ℕ) [NeZero m]
    (hm : LevelPeriod M L Cadm H m) (V : TorusConfig M m) :
    F.torusSum (levelRad H) m (terminalCutoff P H) V = ∑ X : Finset (TorusSite m), ∑' s : ℕ,
      if GoodOnTorus M m (terminalCutoff P H) X V then (errAct (levelRad H) F).tor m ((X, ∅), s) V
        else 0 := by
  rw [torusSum_eq_bareSum, bareSum_eq (masked_bdd hF ht) hA hR m hm V]
  refine Finset.sum_congr rfl fun X _ => tsum_congr fun s => ?_
  exact errAct_masked_tor hF.str _ m (levelPeriod_four_le hm) ((X, ∅), s) V

end PCMMassGap
