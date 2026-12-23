-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCoverMask30B
public import PCMMassGap.Proofs.SectionThreeCoverAbsorb30B
import Mathlib

/-!
# Section 3, the cover: supports that are invariant under the square group

`[SharpO4, p. 41]`. The labels whose supports have the same hull under the square group are added, and the
hull is the new support, with eight times the load. The new mask is stronger. The difference of the masks
vanishes unless a bond inside the hull is bad, so it is a correction.

* `orbitFam`, `orbitCorr`: the new family and the corrections.
* `orbitFam_reg`, `orbitFam_square`, `orbitCorr_isCorrection`: their properties.
* `orbit_sum`: the torus sum of the old family is the torus sum of the new one plus the corrections.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Classical MeasureTheory

variable {M : PCMGroupRep}

/-! ### 1. The hull -/

/-- The union of the eight images of a set. -/
def hull (X : Finset LatticeSite) : Finset LatticeSite :=
  Finset.univ.biUnion fun g : Fin 8 => X.image (squareSym g)

lemma squareSym_comp (g g' : Fin 8) : ∃ k : Fin 8, ∀ x, squareSym g (squareSym g' x) = squareSym k x := by
  fin_cases g <;> fin_cases g' <;>
    first
    | (refine ⟨0, ?_⟩; rintro ⟨x, y⟩; simp [squareSym]; done)
    | (refine ⟨1, ?_⟩; rintro ⟨x, y⟩; simp [squareSym]; done)
    | (refine ⟨2, ?_⟩; rintro ⟨x, y⟩; simp [squareSym]; done)
    | (refine ⟨3, ?_⟩; rintro ⟨x, y⟩; simp [squareSym]; done)
    | (refine ⟨4, ?_⟩; rintro ⟨x, y⟩; simp [squareSym]; done)
    | (refine ⟨5, ?_⟩; rintro ⟨x, y⟩; simp [squareSym]; done)
    | (refine ⟨6, ?_⟩; rintro ⟨x, y⟩; simp [squareSym]; done)
    | (refine ⟨7, ?_⟩; rintro ⟨x, y⟩; simp [squareSym]; done)

lemma mem_hull {X : Finset LatticeSite} {y : LatticeSite} : y ∈ hull X ↔ ∃ g, ∃ x ∈ X, squareSym g x = y := by
  unfold hull; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]

lemma subset_hull (X : Finset LatticeSite) : X ⊆ hull X := fun x hx =>
  mem_hull.mpr ⟨0, x, hx, by simp [squareSym]⟩

lemma image_hull (g : Fin 8) (X : Finset LatticeSite) : (hull X).image (squareSym g) = hull X := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨g', x, hx, rfl⟩ := mem_hull.mp hz
    obtain ⟨k, hk⟩ := squareSym_comp g g'
    exact mem_hull.mpr ⟨k, x, hx, (hk x).symm⟩
  · intro hy
    obtain ⟨g', x, hx, rfl⟩ := mem_hull.mp hy
    obtain ⟨k, hk⟩ := squareSym_comp (squareSymInv g) g'
    exact Finset.mem_image.mpr ⟨_, mem_hull.mpr ⟨k, x, hx, (hk x).symm⟩, squareSym_inv_right g _⟩

lemma hull_image (g : Fin 8) (X : Finset LatticeSite) : hull (X.image (squareSym g)) = hull X := by
  ext y
  constructor
  · intro hy
    obtain ⟨g', z, hz, rfl⟩ := mem_hull.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨k, hk⟩ := squareSym_comp g' g
    exact mem_hull.mpr ⟨k, x, hx, (hk x).symm⟩
  · intro hy
    obtain ⟨g', x, hx, rfl⟩ := mem_hull.mp hy
    obtain ⟨k, hk⟩ := squareSym_comp g' (squareSymInv g)
    exact mem_hull.mpr ⟨k, squareSym g x, Finset.mem_image_of_mem _ hx, by
      rw [← hk, squareSym_inv_left]⟩

lemma latDistNat_square (g : Fin 8) (x : LatticeSite) :
    latDistNat (squareSym g x) (0, 0) = latDistNat x (0, 0) := by
  have h := squareSym_dist g x (0, 0)
  rw [squareSym_zero, ← latDistNat_cast, ← latDistNat_cast] at h
  exact_mod_cast h

lemma hull_shape {R : ℕ} {X : Finset LatticeSite} {s : ℕ} (h : BulkShape R X s) :
    BulkShape R (hull X) (8 * s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by omega, subset_hull X h2, ?_, ?_⟩
  · intro y hy
    obtain ⟨g, x, hx, rfl⟩ := mem_hull.mp hy
    have h5 := (h3 x hx).lift (p := fun u v => u ∈ hull X ∧ v ∈ hull X ∧
      |u.1 - v.1| + |u.2 - v.2| = 1) (squareSym g) fun a b hab =>
        ⟨mem_hull.mpr ⟨g, a, hab.1, rfl⟩, mem_hull.mpr ⟨g, b, hab.2.1, rfl⟩, by
          rw [squareSym_dist]; exact hab.2.2⟩
    have h6 : Relation.ReflTransGen (fun u v => u ∈ hull X ∧ v ∈ hull X ∧
      |u.1 - v.1| + |u.2 - v.2| = 1) (squareSym g (0, 0)) (squareSym g x) := h5
    rwa [squareSym_zero] at h6
  · have key : ∀ G : Finset (Fin 8), G.Nonempty →
        LatRecord R (G.biUnion fun g => X.image (squareSym g)) (G.card * s) := by
      intro G
      induction G using Finset.induction_on with
      | empty => exact fun h => absurd h Finset.not_nonempty_empty
      | insert g G hg ih =>
        intro _
        rcases Finset.eq_empty_or_nonempty G with rfl | hG
        · simpa using h4.image_squareSym g
        · have h0 : ∀ g : Fin 8, ((0, 0) : LatticeSite) ∈ X.image (squareSym g) := fun g =>
            Finset.mem_image.mpr ⟨_, h2, squareSym_zero g⟩
          obtain ⟨g', hg'⟩ := hG
          rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hg, add_mul, one_mul, add_comm]
          exact (h4.image_squareSym g).union (ih ⟨g', hg'⟩) (h0 g)
            (Finset.mem_biUnion.mpr ⟨g', hg', h0 g'⟩)
    have h5 := key Finset.univ Finset.univ_nonempty
    rwa [Finset.card_univ, Fintype.card_fin] at h5

/-! ### 2. The new families -/

/-- The sets with hull `Z`. -/
def hullFiber (Z : Finset LatticeSite) : Finset (Finset LatticeSite) := Z.powerset.filter fun X => hull X = Z

lemma mem_hullFiber {X Z : Finset LatticeSite} : X ∈ hullFiber Z ↔ hull X = Z := by
  unfold hullFiber
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ subset_hull X, h⟩⟩

/-- A label `(Z, s')` of the torus comes from a short label of load `s' / 8` that is long after the load has
been multiplied by eight. -/
def FromShort (n R : ℕ) (o : TorusSite n) (Z : Finset (TorusSite n)) (s' : ℕ) : Prop :=
  8 ∣ s' ∧ ¬IsShort n R s' ∧ IsShort n R (s' / 8) ∧ (liftSet o Z).image (torMap o) = Z

/-- Labels with the same hull are added. A label that becomes long is moved to the winding part. -/
noncomputable def orbitFam (R : ℕ) (e : ErrFamily M) : ErrFamily M where
  bulk Z s' q := if 8 ∣ s' then ∑ X ∈ hullFiber Z, e.bulk X (s' / 8) q else 0
  wind n o Z s' V := e.wind n o Z s' V +
    if FromShort n R o Z s' then e.bulk (liftSet o Z) (s' / 8) (anchoredCfg V o) else 0

/-- The change of the masks. -/
noncomputable def orbitCorr (t : ℝ) (e : ErrFamily M) : ErrFamily M where
  bulk Z s' q := if 8 ∣ s' then ∑ X ∈ hullFiber Z,
    (if GoodOn M t X q ∧ ¬GoodOn M t Z q then e.bulk X (s' / 8) q else 0) else 0
  wind _ _ _ _ _ := 0

/-- Sums over the sets with a given hull are covariant under the square group. -/
lemma sum_hullFiber_image (Z : Finset LatticeSite) (g : Fin 8) (f f' : Finset LatticeSite → ℝ)
    (h : ∀ X, f (X.image (squareSym g)) = f' X) :
    ∑ X ∈ hullFiber (Z.image (squareSym g)), f X = ∑ X ∈ hullFiber Z, f' X := by
  symm
  refine Finset.sum_bij (fun X _ => X.image (squareSym g)) ?_ ?_ ?_ ?_
  · intro X hX
    rw [mem_hullFiber] at hX ⊢
    rw [hull_image, ← hX, image_hull]
  · exact fun X _ Y _ h => Finset.image_injective (squareSym_injective g) h
  · intro Y hY
    rw [mem_hullFiber] at hY
    refine ⟨Y.image (squareSym (squareSymInv g)), mem_hullFiber.mpr ?_, ?_⟩
    · rw [hull_image]
      have h1 : (Z.image (squareSym g)).image (squareSym (squareSymInv g)) = Z := by
        rw [Finset.image_image]
        refine (Finset.image_congr fun x _ => squareSym_inv_left g x).trans Finset.image_id
      rw [← image_hull (squareSymInv g) Y, hY, h1]
    · rw [Finset.image_image]
      exact (Finset.image_congr fun x _ => squareSym_inv_right g x).trans Finset.image_id
  · exact fun X _ => (h X).symm

lemma sum_hullFiber_le {S : Finset (Finset LatticeSite × ℕ)} {N : Finset LatticeSite × ℕ → ℝ} {A B cap : ℝ}
    (hN : ∀ l, 0 ≤ N l) (hAB : 8 * A ≤ B)
    (h : ∀ S : Finset (Finset LatticeSite × ℕ), ∑ l ∈ S, Real.exp (B * l.2) * N l ≤ cap) :
    ∑ l ∈ S, Real.exp (A * l.2) * (if 8 ∣ l.2 then ∑ X ∈ hullFiber l.1, N (X, l.2 / 8) else 0) ≤ cap := by
  have h1 : ∀ l ∈ S, Real.exp (A * l.2) * (if 8 ∣ l.2 then ∑ X ∈ hullFiber l.1, N (X, l.2 / 8) else 0) ≤
      ∑ p ∈ (S.biUnion fun l => (hullFiber l.1).image fun X => (X, l.2 / 8)).filter
        (fun p => (hull p.1, 8 * p.2) = l), Real.exp (B * p.2) * N p := by
    intro l hl
    split_ifs with h8
    · obtain ⟨k, hk⟩ := h8
      have hk8 : l.2 / 8 = k := by omega
      rw [Finset.mul_sum, hk8]
      rw [← Finset.sum_image (s := hullFiber l.1) (g := fun X => (X, k))
        (f := fun p : Finset LatticeSite × ℕ => Real.exp (A * l.2) * N p)
        fun X _ Y _ h => (Prod.mk.inj h).1]
      refine (Finset.sum_le_sum fun p hp => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => ?_) fun p _ _ => mul_nonneg (Real.exp_pos _).le (hN p))
      · obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hp
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hN _)
        have h2 : (l.2 : ℝ) = 8 * k := by rw [hk]; push_cast; ring
        rw [h2]
        have h3 := mul_le_mul_of_nonneg_right hAB (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
        dsimp only
        linarith
      · obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_image.mpr
          ⟨X, hX, by rw [hk8]⟩⟩, ?_⟩
        exact Prod.ext (mem_hullFiber.mp hX) hk.symm
    · rw [mul_zero]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (Real.exp_pos _).le (hN p)
  refine (Finset.sum_le_sum h1).trans (le_trans ?_
    (h (S.biUnion fun l => (hullFiber l.1).image fun X => (X, l.2 / 8))))
  exact Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg fun l _ =>
    Finset.sum_nonneg fun p _ => mul_nonneg (Real.exp_pos _).le (hN p)

variable {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} {Cadm P H A B cap : ℝ}
  {e : ErrFamily M}

lemma orbit_bulk_shape (he : e.Reg T L Cadm P H B cap) {Z : Finset LatticeSite} {s' : ℕ}
    {f : Finset LatticeSite → (LatticeSite → M.G) → ℝ} {q : LatticeSite → M.G}
    (hf : ∀ X, f X q ≠ 0 → e.bulk X (s' / 8) q ≠ 0)
    (h : (if 8 ∣ s' then ∑ X ∈ hullFiber Z, f X q else 0) ≠ 0) : BulkShape (levelRad H) Z s' := by
  split_ifs at h with h8
  · obtain ⟨X, hX, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h2 := hull_shape (he.bulk_shape X (s' / 8) fun h0 => hf X h1 (by rw [h0]; rfl))
    rwa [mem_hullFiber.mp hX, Nat.mul_div_cancel' h8] at h2
  · exact absurd rfl h

lemma latNorm_eq (x : LatticeSite) : latNorm x = (latDistNat x (0, 0) : ℝ) := by
  have h := latDistNat_cast x (0, 0)
  simp only [sub_zero] at h
  unfold latNorm
  rw [← h]; push_cast; rfl

/-- The distance on the torus from `o` is at most the distance on `ℤ²` from the origin. -/
lemma torusDist_le_latNorm {m : ℕ} [NeZero m] (o : TorusSite m) (x : LatticeSite) :
    (torusSiteDist m o (torMap o x) : ℝ) ≤ latNorm x := by
  have h := torusSiteDist_proj_le o (0, 0) x
  have h0 : o + projTorus m (0, 0) = o := torMap_zero o
  rw [h0, latDistNat_symm] at h
  rw [latNorm_eq]
  exact_mod_cast h

/-- Placing a bulk label on the torus keeps its normalized derivatives. -/
lemma C8Bound.place {m : ℕ} [NeZero m] {t t' K : ℝ} (ht : 0 ≤ t) (o : TorusSite m)
    {X : Finset LatticeSite} {Z : Finset (TorusSite m)} (hZ : X.image (torMap o) ⊆ Z)
    {f : (LatticeSite → M.G) → ℝ} (hf : C8Bound M T latNorm t {q | SmallOn M t' X q} f K) :
    C8Bound M T (fun x => (torusSiteDist m o x : ℝ)) t {V | SmallOnTorus M m t' Z V}
      (fun V => f (anchoredCfg V o)) K := by
  refine hf.pullback (torMap o) (fun x => ⟨by positivity, ?_⟩) fun V hV => ?_
  · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 8) ht
    linarith [torusDist_le_latNorm o x]
  · exact smallOn_of_torus t' V o fun e h1 h2 => hV e (hZ h1) (hZ h2)

/-- **The new family is regular.** -/
theorem orbitFam_reg (he : e.Reg T L Cadm P H B cap) (hcap : 0 ≤ cap) (hA : 0 ≤ A) (hAB : 8 * A ≤ B)
    (ht : 0 < terminalCutoff P H) :
    (orbitFam (levelRad H) e).Reg T L Cadm P H A (cap + cap) := by
  obtain ⟨N, hN1, hN2, hN3⟩ := he.bulk_bound
  have hNA : ∀ S : Finset (Finset LatticeSite × ℕ), ∑ l ∈ S, Real.exp (A * l.2) *
      (if 8 ∣ l.2 then ∑ X ∈ hullFiber l.1, N (X, l.2 / 8) else 0) ≤ cap := fun S =>
    sum_hullFiber_le hN1 hAB hN3
  constructor
  · intro Z s' h
    obtain ⟨q, hq⟩ := Function.ne_iff.mp h
    exact orbit_bulk_shape he (f := fun X => e.bulk X (s' / 8)) (fun X h => h) hq
  · intro Z s' q q' h
    simp only [orbitFam]
    split_ifs
    · refine Finset.sum_congr rfl fun X hX => he.bulk_local X _ q q' fun x hx => h x ?_
      rw [← mem_hullFiber.mp hX]; exact subset_hull X hx
    · rfl
  · intro Z s'
    simp only [orbitFam]
    split_ifs
    · exact Finset.measurable_fun_sum _ fun X _ => he.bulk_meas X _
    · exact measurable_const
  · intro Z s' u v q
    simp only [orbitFam, he.bulk_spin]
  · intro Z s' g q
    simp only [orbitFam]
    split_ifs
    · exact sum_hullFiber_image Z g _ _ fun X => he.bulk_square X _ g q
    · rfl
  · refine ⟨fun l => if 8 ∣ l.2 then ∑ X ∈ hullFiber l.1, N (X, l.2 / 8) else 0, fun l => ?_,
      fun Z s' => ?_, fun S => (hNA S).trans (by linarith)⟩
    · dsimp only; split_ifs
      · exact Finset.sum_nonneg fun X _ => hN1 _
      · exact le_rfl
    · by_cases h8 : 8 ∣ s'
      · have h1 : (orbitFam (levelRad H) e).bulk Z s' = fun q => ∑ X ∈ hullFiber Z, e.bulk X (s' / 8) q := by
          funext q; simp only [orbitFam]; rw [ite_eq_left h8]
        beta_reduce
        rw [h1, ite_eq_left h8]
        refine C8Bound.sum _ fun X hX => (hN2 X (s' / 8)).weaken (fun q hq => ?_) le_rfl
        have h2 : X ⊆ Z := by rw [← mem_hullFiber.mp hX]; exact subset_hull X
        exact fun e h3 h4 => hq e (h2 h3) (h2 h4)
      · have h1 : (orbitFam (levelRad H) e).bulk Z s' = fun _ => 0 := by
          funext q; simp only [orbitFam]; rw [ite_eq_right h8]
        beta_reduce
        rw [h1, ite_eq_right h8]
        exact C8Bound.zero le_rfl
  · intro n _ hn o Z s' h
    obtain ⟨V, hV⟩ := Function.ne_iff.mp h
    simp only [orbitFam, Pi.zero_apply] at hV
    rcases ne_zero_or_of_add hV with h1 | h1
    · exact he.wind_shape n hn o Z s' fun h0 => h1 (by rw [h0]; rfl)
    · split_ifs at h1 with hc
      · obtain ⟨h2, h3, h4, h5⟩ := he.bulk_shape _ _ fun h0 => h1 (by rw [h0]; rfl)
        have hn4 := levelPeriod_four_le hn
        refine ⟨?_, hc.2.1, ?_, ?_, ?_⟩
        · have := Nat.div_le_self s' 8; omega
        · have h6 := (mem_liftSet.mp h3).2; rwa [torMap_zero] at h6
        · have h6 := torusConnected_image hn4 o h4; rwa [hc.2.2.2] at h6
        · have h6 := h5.image_torus o
          have h7 : (liftSet o Z).image (fun x => o + projTorus n x) = Z := hc.2.2.2
          rw [h7] at h6
          exact h6.mono subset_rfl (Nat.div_le_self s' 8)
      · exact absurd rfl h1
  · intro n _ hn o Z s' V V' h
    simp only [orbitFam]
    rw [he.wind_local n hn o Z s' V V' h]
    congr 1
    split_ifs
    · exact he.bulk_local _ _ _ _ fun x hx => h _ (mem_liftSet.mp hx).2
    · rfl
  · intro n _ hn o Z s'
    simp only [orbitFam]
    refine (he.wind_meas n hn o Z s').add ?_
    split_ifs
    · exact (he.bulk_meas _ _).comp (measurable_pi_iff.mpr fun x => measurable_pi_apply _)
    · exact measurable_const
  · intro n _ hn o
    obtain ⟨N', k1, k2, k3⟩ := he.wind_bound n hn o
    let N₂ : Finset (TorusSite n) × ℕ → ℝ := fun l =>
      if FromShort n (levelRad H) o l.1 l.2 then N (liftSet o l.1, l.2 / 8) else 0
    have hN₂ : ∀ l, 0 ≤ N₂ l := fun l => by
      simp only [N₂]; split_ifs; exacts [hN1 _, le_rfl]
    refine ⟨fun l => N' l + N₂ l, fun l => add_nonneg (k1 l) (hN₂ l), fun Z s' => ?_, fun S => ?_⟩
    · refine (k2 Z s').add ?_
      by_cases hc : FromShort n (levelRad H) o Z s'
      · simp only [N₂, hc, ite_true]
        exact (hN2 (liftSet o Z) (s' / 8)).place ht.le o hc.2.2.2.le
      · simp only [N₂, hc, ite_false]
        exact C8Bound.zero le_rfl
    · have h1 : ∑ l ∈ S, Real.exp (A * l.2) * (N' l + N₂ l) =
          ∑ l ∈ S, Real.exp (A * l.2) * N' l + ∑ l ∈ S, Real.exp (A * l.2) * N₂ l := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => mul_add _ _ _
      rw [h1]
      refine add_le_add ?_ ?_
      · exact (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))) (k1 l)).trans (k3 S)
      · have h2 : ∑ l ∈ S, Real.exp (A * l.2) * N₂ l = ∑ l ∈ S.filter
            (fun l => FromShort n (levelRad H) o l.1 l.2), Real.exp (A * l.2) *
              N (liftSet o l.1, l.2 / 8) := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun l _ => by simp only [N₂]; split_ifs <;> simp
        rw [h2]
        have hinj : ∀ l ∈ S.filter (fun l => FromShort n (levelRad H) o l.1 l.2), ∀ l' ∈ S.filter
            (fun l => FromShort n (levelRad H) o l.1 l.2),
            ((liftSet o l.1, l.2 / 8) : Finset LatticeSite × ℕ) = (liftSet o l'.1, l'.2 / 8) → l = l' := by
          intro l hl l' hl' h
          have h3 := (Finset.mem_filter.mp hl).2
          have h4 := (Finset.mem_filter.mp hl').2
          rw [Prod.mk.injEq] at h
          refine Prod.ext (by rw [← h3.2.2.2, ← h4.2.2.2, h.1]) ?_
          rw [← Nat.mul_div_cancel' h3.1, ← Nat.mul_div_cancel' h4.1, h.2]
        refine le_trans (Finset.sum_le_sum fun l hl => ?_) (le_trans (le_of_eq (Finset.sum_image
          (f := fun p : Finset LatticeSite × ℕ => Real.exp (B * p.2) * N p) hinj).symm) (hN3 _))
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hN1 _)
        have h3 := Nat.mul_div_cancel' (Finset.mem_filter.mp hl).2.1
        have h4 : (l.2 : ℝ) = 8 * ((l.2 / 8 : ℕ) : ℝ) := by exact_mod_cast h3.symm
        have h5 := mul_le_mul_of_nonneg_right hAB (Nat.cast_nonneg (l.2 / 8) : (0 : ℝ) ≤ _)
        rw [h4]; dsimp only; linarith

theorem orbitFam_square (R : ℕ) (e : ErrFamily M) : (orbitFam R e).SquareShape := by
  intro Z s' h g
  obtain ⟨q, hq⟩ := Function.ne_iff.mp h
  simp only [orbitFam, Pi.zero_apply] at hq
  split_ifs at hq
  · obtain ⟨X, hX, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    rw [← mem_hullFiber.mp hX, image_hull]
  · exact absurd rfl hq

/-- **The change of the masks is a correction.** -/
theorem orbitCorr_isCorrection (he : e.Reg T L Cadm P H B cap) (hcap : 0 ≤ cap) (hAB : 8 * A ≤ B)
    (ht : 0 < terminalCutoff P H) :
    (orbitCorr (terminalCutoff P H) e).IsCorrection L Cadm P H A cap := by
  obtain ⟨N, hN1, hN2, hN3⟩ := he.bulk_bound
  constructor
  · intro Z s' h
    obtain ⟨q, hq⟩ := Function.ne_iff.mp h
    refine orbit_bulk_shape he (q := q) (f := fun X q => if GoodOn M (terminalCutoff P H) X q ∧
      ¬GoodOn M (terminalCutoff P H) Z q then e.bulk X (s' / 8) q else 0) (fun X h => ?_) hq
    split_ifs at h
    · exact h
    · exact absurd rfl h
  · intro Z s' q q' h
    simp only [orbitCorr]
    split_ifs
    · refine Finset.sum_congr rfl fun X hX => ?_
      have h1 : X ⊆ Z := by rw [← mem_hullFiber.mp hX]; exact subset_hull X
      simp only [goodOn_local (terminalCutoff P H) Z h, goodOn_local (terminalCutoff P H) X fun x hx =>
        h x (h1 hx), he.bulk_local X _ q q' fun x hx => h x (h1 hx)]
    · rfl
  · intro Z s'
    simp only [orbitCorr]
    split_ifs
    · exact Finset.measurable_fun_sum _ fun X _ => Measurable.ite
        ((measurableSet_goodOn _ X).inter (measurableSet_goodOn _ Z).compl) (he.bulk_meas X _)
        measurable_const
    · exact measurable_const
  · intro Z s' u v q
    simp only [orbitCorr, he.bulk_spin, goodOn_mul]
  · intro Z s' g q
    simp only [orbitCorr]
    split_ifs
    · refine sum_hullFiber_image Z g _ _ fun X => ?_
      simp only [goodOn_square, he.bulk_square]
    · rfl
  · intro Z s' q h
    simp only [orbitCorr]
    split_ifs
    · exact Finset.sum_eq_zero fun X _ => ite_eq_right fun h1 => h1.2 h
    · rfl
  · refine ⟨fun l => if 8 ∣ l.2 then ∑ X ∈ hullFiber l.1, N (X, l.2 / 8) else 0, fun l => ?_,
      fun Z s' q => ?_, fun S => sum_hullFiber_le hN1 hAB hN3⟩
    · dsimp only; split_ifs
      · exact Finset.sum_nonneg fun X _ => hN1 _
      · exact le_rfl
    · simp only [orbitCorr]
      split_ifs
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
        split_ifs with hg
        · exact (hN2 X (s' / 8)).abs_le (smallOn_of_goodOn ht hg.1)
        · rw [abs_zero]; exact hN1 _
      · rw [abs_zero]
  · exact fun n _ _ o Z s' h => absurd rfl h
  · exact fun n _ _ o Z s' V V' _ => rfl
  · exact fun n _ _ o Z s' => measurable_const
  · exact fun n _ _ o Z s' V _ => rfl
  · exact fun n _ _ o => ⟨fun _ => 0, fun _ => le_rfl, fun Z s' V => by simp [orbitCorr], fun S => by
      simpa using hcap⟩

/-! ### 3. The sum over the torus -/

lemma torusBdd_summable (he : e.Reg T L Cadm P H B cap) (hB : 0 ≤ B) (ht : 0 < terminalCutoff P H)
    {m : ℕ} [NeZero m] (hm : LevelPeriod M L Cadm H m) (o : TorusSite m) (V : TorusConfig M m) :
    Summable fun l : Finset (TorusSite m) × ℕ =>
      if GoodOnTorus M m (terminalCutoff P H) l.1 V then e.wind m o l.1 l.2 V else 0 :=
  ((masked_bdd he ht).summable_wind hB hm o V).congr fun l =>
    masked_wind (terminalCutoff P H) e m o l.1 l.2 V

/-- The short bulk labels of a family at the anchor `o`, with their masks. -/
noncomputable def oldTerm (R : ℕ) (t : ℝ) (e : ErrFamily M) {m : ℕ} (V : TorusConfig M m) (o : TorusSite m)
    (l : Finset LatticeSite × ℕ) : ℝ :=
  if IsShort m R l.2 ∧ GoodOn M t l.1 (anchoredCfg V o) then e.bulk l.1 l.2 (anchoredCfg V o) else 0

/-- A finite set that contains all short bulk labels. -/
noncomputable def shortBox (m : ℕ) : Finset (Finset LatticeSite × ℕ) :=
  (latticeBall (m / 4)).powerset ×ˢ Finset.range m

lemma mem_shortBox {R m : ℕ} (hR : 1 ≤ R) {X : Finset LatticeSite} {s : ℕ} (h : BulkShape R X s)
    (hs : IsShort m R s) : (X, s) ∈ shortBox m := by
  refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr fun x hx => ?_, Finset.mem_range.mpr (hs.lt hR)⟩
  rw [mem_latticeBall_div]
  exact latSmall_of_record hs h.2.2.2 x hx _ h.2.1

lemma oldTerm_ne {R m : ℕ} {t : ℝ} (hsh : ∀ X s, e.bulk X s ≠ 0 → BulkShape R X s) {V : TorusConfig M m}
    {o : TorusSite m} {l : Finset LatticeSite × ℕ} (h : oldTerm R t e V o l ≠ 0) :
    IsShort m R l.2 ∧ GoodOn M t l.1 (anchoredCfg V o) ∧ BulkShape R l.1 l.2 := by
  unfold oldTerm at h
  split_ifs at h with hc
  · exact ⟨hc.1, hc.2, hsh _ _ fun h0 => h (by rw [h0]; rfl)⟩
  · exact absurd rfl h

lemma oldTerm_eq {R m : ℕ} {t : ℝ} {V : TorusConfig M m} {o : TorusSite m} {X : Finset LatticeSite} {s : ℕ}
    (h1 : IsShort m R s) (h2 : GoodOn M t X (anchoredCfg V o)) :
    oldTerm R t e V o (X, s) = e.bulk X s (anchoredCfg V o) := ite_eq_left ⟨h1, h2⟩

lemma new_bulk_shape {R : ℕ} (hsh : ∀ X s, e.bulk X s ≠ 0 → BulkShape R X s) {Z : Finset LatticeSite}
    {s' : ℕ} {f : Finset LatticeSite → ℝ} {q : LatticeSite → M.G}
    (hf : ∀ X, f X ≠ 0 → e.bulk X (s' / 8) q ≠ 0) (h8 : 8 ∣ s') (h : ∑ X ∈ hullFiber Z, f X ≠ 0) :
    BulkShape R Z s' := by
  obtain ⟨X, hX, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h2 := hull_shape (hsh X (s' / 8) fun h0 => hf X h1 (by rw [h0]; rfl))
  rwa [mem_hullFiber.mp hX, Nat.mul_div_cancel' h8] at h2

/-- The new label and the correction together, at one anchor. -/
noncomputable def stayTerm (R : ℕ) (t : ℝ) (e : ErrFamily M) {m : ℕ} (V : TorusConfig M m) (o : TorusSite m)
    (p : Finset LatticeSite × ℕ) : ℝ :=
  if IsShort m R p.2 ∧ 8 ∣ p.2 then ∑ X ∈ hullFiber p.1,
    (if GoodOn M t X (anchoredCfg V o) then e.bulk X (p.2 / 8) (anchoredCfg V o) else 0) else 0

lemma stayTerm_split (R : ℕ) (t : ℝ) (e : ErrFamily M) {m : ℕ} (V : TorusConfig M m) (o : TorusSite m)
    (p : Finset LatticeSite × ℕ) :
    (if IsShort m R p.2 ∧ GoodOn M t p.1 (anchoredCfg V o) then
      (orbitFam R e).bulk p.1 p.2 (anchoredCfg V o) else 0) +
    (if IsShort m R p.2 then (orbitCorr t e).bulk p.1 p.2 (anchoredCfg V o) else 0) =
      stayTerm R t e V o p := by
  simp only [stayTerm, orbitFam, orbitCorr]
  by_cases hs : IsShort m R p.2
  · by_cases h8 : 8 ∣ p.2
    · simp only [hs, h8, true_and, ite_true, and_self]
      by_cases hg : GoodOn M t p.1 (anchoredCfg V o)
      · simp only [hg, ite_true, not_true, and_false, ite_false, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr rfl fun X hX => (ite_eq_left ?_).symm
        exact hg.mono (by rw [← mem_hullFiber.mp hX]; exact subset_hull X)
      · simp only [hg, ite_false, not_false_eq_true, and_true, zero_add]
    · simp [h8]
  · simp [hs]

/-- Sorting the old labels by their hull. -/
lemma sum_stayTerm {R m : ℕ} (hR : 1 ≤ R) (t : ℝ) (hsh : ∀ X s, e.bulk X s ≠ 0 → BulkShape R X s)
    (V : TorusConfig M m) (o : TorusSite m) :
    ∑ p ∈ shortBox m, stayTerm R t e V o p =
      ∑ l ∈ (shortBox m).filter (fun l => IsShort m R (8 * l.2)), oldTerm R t e V o l := by
  let hl8 : Finset LatticeSite × ℕ → Finset LatticeSite × ℕ := fun l => (hull l.1, 8 * l.2)
  have hmaps : ∀ l ∈ ((shortBox m).filter (fun l => IsShort m R (8 * l.2))).filter
      (fun l => oldTerm R t e V o l ≠ 0), hl8 l ∈ shortBox m := by
    intro l hl
    obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hl
    have h4 : IsShort m R (8 * l.2) := (Finset.mem_filter.mp h2).2
    have h5 : BulkShape R (hull l.1) (8 * l.2) := hull_shape (oldTerm_ne hsh h3).2.2
    exact mem_shortBox hR h5 h4
  refine Eq.trans ?_ ((Finset.sum_fiberwise_of_maps_to hmaps (oldTerm R t e V o)).trans
    (Finset.sum_filter_ne_zero _))
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hc : IsShort m R p.2 ∧ 8 ∣ p.2
  · unfold stayTerm
    rw [ite_eq_left hc]
    obtain ⟨k, hk⟩ := hc.2
    have hk8 : p.2 / 8 = k := by omega
    have hs8 : IsShort m R (8 * k) := by rw [← hk]; exact hc.1
    have hsk : IsShort m R k := hs8.mono (by omega)
    rw [hk8]
    refine Finset.sum_bij_ne_zero (fun X _ _ => (X, k)) ?_ (fun _ _ _ _ _ _ h => (Prod.mk.inj h).1) ?_ ?_
    · intro X hX h2
      have hg : GoodOn M t X (anchoredCfg V o) := by by_contra hg; exact h2 (ite_eq_right hg)
      rw [ite_eq_left hg] at h2
      have h3 : oldTerm R t e V o (X, k) ≠ 0 := by rw [oldTerm_eq hsk hg]; exact h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_shortBox hR (oldTerm_ne hsh h3).2.2 hsk, hs8⟩, h3⟩, Prod.ext (mem_hullFiber.mp hX) hk.symm⟩
    · rintro ⟨X, s⟩ hl h2
      obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hl
      have h5 := oldTerm_ne hsh h2
      have h6 : hull X = p.1 := congrArg Prod.fst h4
      have h7 : 8 * s = p.2 := congrArg Prod.snd h4
      have hsk' : s = k := by omega
      subst hsk'
      refine ⟨X, mem_hullFiber.mpr h6, ?_, rfl⟩
      rw [ite_eq_left h5.2.1, ← oldTerm_eq h5.1 h5.2.1]; exact h2
    · intro X hX h2
      have hg : GoodOn M t X (anchoredCfg V o) := by by_contra hg; exact h2 (ite_eq_right hg)
      rw [ite_eq_left hg, oldTerm_eq hsk hg]
  · unfold stayTerm
    rw [ite_eq_right hc]
    symm
    refine Finset.sum_eq_zero fun l hl => ?_
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hl
    refine absurd ?_ hc
    rw [← h4]
    exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h3).1).2, dvd_mul_right 8 _⟩

/-- The labels that stay short. -/
lemma orbit_stay {R m : ℕ} (hR : 1 ≤ R) (t : ℝ) (hsh : ∀ X s, e.bulk X s ≠ 0 → BulkShape R X s)
    (V : TorusConfig M m) (o : TorusSite m) :
    (∑' p : Finset LatticeSite × ℕ, if IsShort m R p.2 ∧ GoodOn M t p.1 (anchoredCfg V o) then
      (orbitFam R e).bulk p.1 p.2 (anchoredCfg V o) else 0) +
    (∑' p : Finset LatticeSite × ℕ, if IsShort m R p.2 then
      (orbitCorr t e).bulk p.1 p.2 (anchoredCfg V o) else 0) =
      ∑ l ∈ (shortBox m).filter (fun l => IsShort m R (8 * l.2)), oldTerm R t e V o l := by
  have h1 : ∀ p ∉ shortBox m, (if IsShort m R p.2 ∧ GoodOn M t p.1 (anchoredCfg V o) then
      (orbitFam R e).bulk p.1 p.2 (anchoredCfg V o) else 0) = 0 := fun p hp => by
    by_contra h
    split_ifs at h with hc
    · simp only [orbitFam] at h
      split_ifs at h with h8
      · exact hp (mem_shortBox hR (new_bulk_shape hsh (fun X h => h) h8 h) hc.1)
      · exact h rfl
    · exact h rfl
  have h2 : ∀ p ∉ shortBox m, (if IsShort m R p.2 then
      (orbitCorr t e).bulk p.1 p.2 (anchoredCfg V o) else 0) = 0 := fun p hp => by
    by_contra h
    split_ifs at h with hc
    · simp only [orbitCorr] at h
      split_ifs at h with h8
      · refine hp (mem_shortBox hR (new_bulk_shape (q := anchoredCfg V o) hsh (fun X h3 => ?_) h8 h) hc)
        split_ifs at h3
        · exact h3
        · exact absurd rfl h3
      · exact h rfl
    · exact h rfl
  rw [tsum_eq_sum h1, tsum_eq_sum h2, ← Finset.sum_add_distrib, ← sum_stayTerm hR t hsh V o]
  exact Finset.sum_congr rfl fun p _ => stayTerm_split R t e V o p

/-- A label that becomes long, on the torus and with its mask. -/
noncomputable def longTerm (R : ℕ) (t : ℝ) (e : ErrFamily M) {m : ℕ} [NeZero m] (V : TorusConfig M m)
    (o : TorusSite m) (p : Finset (TorusSite m) × ℕ) : ℝ :=
  if GoodOnTorus M m t p.1 V then
    (if FromShort m R o p.1 p.2 then e.bulk (liftSet o p.1) (p.2 / 8) (anchoredCfg V o) else 0) else 0

/-- The labels that become long. -/
lemma orbit_long {R m : ℕ} [NeZero m] (hR : 1 ≤ R) (hm4 : 4 ≤ m) (t : ℝ)
    (hsh : ∀ X s, e.bulk X s ≠ 0 → BulkShape R X s) (V : TorusConfig M m) (o : TorusSite m) :
    HasSum (longTerm R t e V o)
      (∑ l ∈ (shortBox m).filter (fun l => ¬IsShort m R (8 * l.2)), oldTerm R t e V o l) := by
  let S₁ : Finset (Finset LatticeSite × ℕ) :=
    ((shortBox m).filter (fun l => ¬IsShort m R (8 * l.2))).filter fun l => oldTerm R t e V o l ≠ 0
  let κ : Finset LatticeSite × ℕ → Finset (TorusSite m) × ℕ := fun l => (l.1.image (torMap o), 8 * l.2)
  have hlift : ∀ l, oldTerm R t e V o l ≠ 0 → liftSet o (l.1.image (torMap o)) = l.1 := fun l hl =>
    liftSet_image o (latSmall_of_record (oldTerm_ne hsh hl).1 (oldTerm_ne hsh hl).2.2.2.2.2)
      (oldTerm_ne hsh hl).2.2.2.1
  have hκ : ∀ l ∈ S₁, ∀ l' ∈ S₁, κ l = κ l' → l = l' := by
    intro l hl l' hl' h
    have h1 := hlift l (Finset.mem_filter.mp hl).2
    have h2 := hlift l' (Finset.mem_filter.mp hl').2
    have h3 : l.1.image (torMap o) = l'.1.image (torMap o) := congrArg Prod.fst h
    have h4 : 8 * l.2 = 8 * l'.2 := congrArg Prod.snd h
    refine Prod.ext ?_ (by omega)
    rw [← h1, ← h2, h3]
  have hcκ : ∀ l ∈ S₁, longTerm R t e V o (κ l) = oldTerm R t e V o l := by
    rintro ⟨X, s⟩ hl
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hl
    have h3 := oldTerm_ne hsh h2
    have h4 : ¬IsShort m R (8 * s) := (Finset.mem_filter.mp h1).2
    have h5 := goodOn_iff_torus hm4 t V o (latSmall_of_record h3.1 h3.2.2.2.2.2)
    have h6 : 8 * s / 8 = s := by omega
    have h8 : liftSet o (X.image (torMap o)) = X := hlift _ h2
    have h7 : FromShort m R o (X.image (torMap o)) (8 * s) :=
      ⟨dvd_mul_right 8 _, h4, by rw [h6]; exact h3.1, by rw [h8]⟩
    have h9 : longTerm R t e V o (X.image (torMap o), 8 * s) = e.bulk X s (anchoredCfg V o) := by
      unfold longTerm
      rw [ite_eq_left (h5.mpr h3.2.1), ite_eq_left h7]
      dsimp only
      rw [h6, h8]
    exact h9.trans (oldTerm_eq h3.1 h3.2.1).symm
  have hc0 : ∀ p ∉ S₁.image κ, longTerm R t e V o p = 0 := by
    rintro ⟨Z, s'⟩ hp
    by_contra h
    unfold longTerm at h
    split_ifs at h with hg hf
    · have h1 := hsh _ _ fun h0 => h (by rw [h0]; rfl)
      have h2 := goodOn_iff_torus hm4 t V o (latSmall_of_record hf.2.2.1 h1.2.2.2)
      rw [hf.2.2.2] at h2
      have h3 : oldTerm R t e V o (liftSet o Z, s' / 8) ≠ 0 := by
        rw [oldTerm_eq hf.2.2.1 (h2.mp hg)]; exact h
      have h4 : 8 * (s' / 8) = s' := Nat.mul_div_cancel' hf.1
      refine hp (Finset.mem_image.mpr ⟨(liftSet o Z, s' / 8), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_shortBox hR h1 hf.2.2.1, ?_⟩, h3⟩, Prod.ext hf.2.2.2 h4⟩)
      dsimp only; rw [h4]; exact hf.2.1
    · exact h rfl
    · exact h rfl
  have h1 : HasSum (longTerm R t e V o) (∑ p ∈ S₁.image κ, longTerm R t e V o p) :=
    hasSum_sum_of_ne_finset_zero hc0
  rwa [Finset.sum_image hκ, Finset.sum_congr rfl hcκ, Finset.sum_filter_ne_zero] at h1

/-- **The torus sum of the old family is the torus sum of the new family plus the corrections.** -/
theorem orbit_sum (he : e.Reg T L Cadm P H B cap) (hB : 0 ≤ B) (ht : 0 < terminalCutoff P H)
    (hR : 1 ≤ levelRad H) (m : ℕ) [NeZero m] (hm : LevelPeriod M L Cadm H m) (V : TorusConfig M m) :
    e.torusSum (levelRad H) m (terminalCutoff P H) V =
      (orbitFam (levelRad H) e).torusSum (levelRad H) m (terminalCutoff P H) V +
        (orbitCorr (terminalCutoff P H) e).bareSum (levelRad H) m V := by
  have hm4 := levelPeriod_four_le hm
  unfold ErrFamily.torusSum ErrFamily.anchorSum ErrFamily.bareSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  have hstay := orbit_stay hR (terminalCutoff P H) he.bulk_shape V o
  have hlong := orbit_long hR hm4 (terminalCutoff P H) he.bulk_shape V o
  have hold : (∑' l : Finset LatticeSite × ℕ, if IsShort m (levelRad H) l.2 ∧
      GoodOn M (terminalCutoff P H) l.1 (anchoredCfg V o) then e.bulk l.1 l.2 (anchoredCfg V o) else 0) =
      ∑ l ∈ (shortBox m).filter (fun l => IsShort m (levelRad H) (8 * l.2)),
        oldTerm (levelRad H) (terminalCutoff P H) e V o l +
      ∑ l ∈ (shortBox m).filter (fun l => ¬IsShort m (levelRad H) (8 * l.2)),
        oldTerm (levelRad H) (terminalCutoff P H) e V o l := by
    rw [Finset.sum_filter_add_sum_filter_not]
    refine tsum_eq_sum fun l hl => ?_
    by_contra h
    have h1 := oldTerm_ne he.bulk_shape (l := l) (t := terminalCutoff P H) h
    exact hl (mem_shortBox hR h1.2.2 h1.1)
  have hwind : (∑' p : Finset (TorusSite m) × ℕ, if GoodOnTorus M m (terminalCutoff P H) p.1 V then
      (orbitFam (levelRad H) e).wind m o p.1 p.2 V else 0) =
      (∑' p : Finset (TorusSite m) × ℕ, if GoodOnTorus M m (terminalCutoff P H) p.1 V then
        e.wind m o p.1 p.2 V else 0) + ∑' p, longTerm (levelRad H) (terminalCutoff P H) e V o p := by
    rw [← (torusBdd_summable he hB ht hm o V).tsum_add hlong.summable]
    refine tsum_congr fun p => ?_
    simp only [orbitFam, longTerm]
    split_ifs <;> simp
  have hcorr : ∑' l : Finset (TorusSite m) × ℕ,
      (orbitCorr (terminalCutoff P H) e).wind m o l.1 l.2 V = 0 := by
    simp only [orbitCorr]; exact tsum_zero
  rw [hold, hwind, hcorr, ← hstay, hlong.tsum_eq]
  ring

end PCMMassGap
