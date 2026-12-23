-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCoverCluster30B
import Mathlib

/-!
# Section 3, the cover: the logarithm of a gas and the norm of its parts

* `clus_hit`: the norm of connected sums on any set of sites.
* `gasZ_disjoint_eq_exp`: the gas of the polymers that avoid a set `U` is the exponential of the connected
  sums that avoid `U`.
* `diffMaj_hit`: connected sums with at least two polymers, of which at least one is of the second kind,
  are bounded by the product of the two norms.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Topology
open Classical Filter

/-! ### 1. The norm on any set of sites -/

theorem clus_hit (G_kp : KoteckyPreissFacts) {Site : Type} [DecidableEq Site]
    {N : Finset Site → ℕ → ℝ} {K B ν : ℝ} (hK : 0 < K) (hν : 0 ≤ ν) (hKν : K * ν ≤ 1)
    (hN : ∀ X s, 0 ≤ N X s) (hok : PolyOk K N) (hhit : PolyHit (B + 1) ν N) :
    PolyHit B ν (clusG 1 absCoef N) := by
  intro x Λ
  by_cases hx : ∃ p ∈ Λ, x ∈ p.1
  swap
  · rw [Finset.filter_eq_empty_iff.mpr fun p hp hxp => hx ⟨p, hp, hxp⟩, Finset.sum_empty]
    exact hν
  obtain ⟨p₀, hp₀, hxp₀⟩ := hx
  let Z : Finset Site := Λ.biUnion Prod.fst
  have hxZ : x ∈ Z := Finset.mem_biUnion.mpr ⟨p₀, hp₀, hxp₀⟩
  have hinj : Function.Injective (Subtype.val : Z → Site) := Subtype.val_injective
  let N' : Finset Z → ℕ → ℝ := fun X s => N (X.image Subtype.val) s
  let down : Finset Site × ℕ → Finset Z × ℕ := fun p =>
    ((Finset.univ : Finset Z).filter fun z => z.1 ∈ p.1, p.2)
  have hdown : ∀ p ∈ Λ, (down p).1.image Subtype.val = p.1 := by
    intro p hp
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hz).2
    · intro hy
      exact Finset.mem_image.mpr ⟨⟨y, Finset.mem_biUnion.mpr ⟨p, hp, hy⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
  have h := clus_hit_fintype G_kp (N := N') (K := K) (B := B) (ν := ν) hK hν hKν
    (fun X s => hN _ _) (fun X s h => by
      obtain ⟨h1, h2, h3⟩ := hok _ _ h
      rw [Finset.card_image_of_injective _ hinj] at h3
      exact ⟨Finset.image_nonempty.mp h1, h2, h3⟩)
    (fun y Λ' => by
      refine le_trans (le_of_eq ?_) (hhit y.1 (Λ'.image fun p => (p.1.image Subtype.val, p.2)))
      have hinj' : ∀ p ∈ Λ'.filter (fun p => y ∈ p.1), ∀ p' ∈ Λ'.filter (fun p => y ∈ p.1),
          ((p.1.image Subtype.val, p.2) : Finset Site × ℕ) = (p'.1.image Subtype.val, p'.2) → p = p' :=
        fun p _ p' _ h => by
          rw [Prod.mk.injEq] at h
          exact Prod.ext (Finset.image_injective hinj h.1) h.2
      rw [← Finset.sum_image (f := fun p : Finset Site × ℕ => Real.exp ((B + 1) * p.2) * N p.1 p.2)
        hinj']
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨q, ⟨hq, hy⟩, rfl⟩; exact ⟨⟨q, hq, rfl⟩, Finset.mem_image_of_mem _ hy⟩
      · rintro ⟨⟨q, hq, rfl⟩, hy⟩
        obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hy
        exact ⟨q, ⟨hq, hinj hzy ▸ hz⟩, rfl⟩) ⟨x, hxZ⟩ (Λ.image down)
  refine le_trans (le_of_eq ?_) h
  have hinj2 : ∀ p ∈ Λ.filter (fun p => x ∈ p.1), ∀ p' ∈ Λ.filter (fun p => x ∈ p.1),
      down p = down p' → p = p' := by
    intro p hp p' hp' h
    have h1 := hdown p (Finset.mem_filter.mp hp).1
    have h2 := hdown p' (Finset.mem_filter.mp hp').1
    have h3 : (down p).2 = (down p').2 := by rw [h]
    exact Prod.ext (by rw [← h1, ← h2, h]) h3
  have himg : (Λ.image down).filter (fun p => (⟨x, hxZ⟩ : Z) ∈ p.1) =
      (Λ.filter fun p => x ∈ p.1).image down := by
    ext q
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hy⟩; exact ⟨p, ⟨hp, (Finset.mem_filter.mp hy).2⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hxp⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp⟩⟩
  rw [himg, Finset.sum_image hinj2]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h1 := clusG_image (φ := (Subtype.val : Z → Site)) (Y := (down p).1) (s := p.2) hinj.injOn 1
    absCoef (k := N') (k' := N) fun _ _ _ _ => rfl
  rw [hdown p (Finset.mem_filter.mp hp).1] at h1
  rw [h1]

/-! ### 2. The gas as an exponential -/

section Log

variable {Site : Type} [DecidableEq Site] [Fintype Site]

/-- Sorting the tuples by their union and their total load. -/
lemma sum_clusIdx_all {n S : ℕ} (c : (Fin n → Fin n → Prop) → ℝ) {f : Finset Site → ℕ → ℝ}
    (hf : ∀ X s, S ≤ s → f X s = 0) :
    ∑ p ∈ (Finset.univ : Finset (Finset Site)) ×ˢ Finset.range (n * S + 1), ∑ γ ∈ clusIdx p.1 p.2 n,
      c (meetRel fun i => (γ i).1) * ∏ i, f (γ i).1 (γ i).2 =
      ∑ X : Fin n → Finset Site, c (meetRel X) * ∏ i, ∑ s ∈ Finset.range S, f (X i) s := by
  rw [← sum_tuples_loads S (fun X => c (meetRel X)) f, ← Finset.sum_fiberwise_of_maps_to
    (t := (Finset.univ : Finset (Finset Site)) ×ˢ Finset.range (n * S + 1))
    (g := fun γ : Fin n → Finset Site × ℕ => ((Finset.univ.biUnion fun i => (γ i).1), ∑ i, (γ i).2))]
  · refine Finset.sum_congr rfl fun p _ => ?_
    symm
    refine Finset.sum_subset (fun γ hγ => ?_) fun γ hγ hγ' => ?_
    · have h := (Finset.mem_filter.mp hγ).2
      exact mem_clusIdx.mpr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · have h1 : ∃ i, S ≤ (γ i).2 := by
        by_contra h
        push Not at h
        obtain ⟨h2, h3⟩ := mem_clusIdx.mp hγ
        exact hγ' (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_range.mpr (h i)⟩, Prod.ext h2 h3⟩)
      obtain ⟨i, hi⟩ := h1
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (hf _ _ hi), mul_zero]
  · intro γ hγ
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
    have h1 : ∑ i, (γ i).2 ≤ ∑ _ : Fin n, S := Finset.sum_le_sum fun i _ =>
      (Finset.mem_range.mp (Finset.mem_product.mp (Fintype.mem_piFinset.mp hγ i)).2).le
    simpa using h1

/-- The part of the connected sum with exactly `n` polymers. -/
noncomputable def clusN (c : ∀ n : ℕ, (Fin n → Fin n → Prop) → ℝ) (k : Finset Site → ℕ → ℝ) (n : ℕ)
    (p : Finset Site × ℕ) : ℝ :=
  if n = 0 then 0 else
    ∑ γ ∈ clusIdx p.1 p.2 n, c n (meetRel fun i => (γ i).1) * ∏ i, k (γ i).1 (γ i).2

omit [Fintype Site] in
lemma clusN_eq_zero {c : ∀ n : ℕ, (Fin n → Fin n → Prop) → ℝ} {k : Finset Site → ℕ → ℝ}
    (hk : ∀ X, k X 0 = 0) {n : ℕ} {p : Finset Site × ℕ} (h : n ∉ Finset.Icc 1 p.2) :
    clusN c k n p = 0 := by
  unfold clusN
  split_ifs with hn
  · rfl
  · refine Finset.sum_eq_zero fun γ hγ => ?_
    have h1 : ∃ i, (γ i).2 = 0 := by
      by_contra h2
      push Not at h2
      have h3 : ∑ _ : Fin n, 1 ≤ ∑ i, (γ i).2 := Finset.sum_le_sum fun i _ => Nat.pos_of_ne_zero (h2 i)
      rw [(mem_clusIdx.mp hγ).2] at h3
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h3
      exact h (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn, h3⟩)
    obtain ⟨i, hi⟩ := h1
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact hk _), mul_zero]

omit [Fintype Site] in
lemma tsum_clusN {c : ∀ n : ℕ, (Fin n → Fin n → Prop) → ℝ} {k : Finset Site → ℕ → ℝ}
    (hk : ∀ X, k X 0 = 0) (p : Finset Site × ℕ) : ∑' n, clusN c k n p = clusG 1 c k p.1 p.2 := by
  rw [tsum_eq_sum fun n hn => clusN_eq_zero hk hn]
  unfold clusG
  refine Finset.sum_congr rfl fun n hn => ?_
  have h1 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  unfold clusN; rw [ite_eq_right h1]

/-- The identity for finitely many loads. -/
lemma log_gasZ_truncated (G_kp : KoteckyPreissFacts) {k N : Finset Site → ℕ → ℝ} {K ν : ℝ} (hK : 0 < K)
    (hν : 0 ≤ ν) (hKν : K * ν ≤ 1) (hk : ∀ X s, |k X s| ≤ N X s) (hok : PolyOk K N)
    (hhit : PolyHit 1 ν N) {S : ℕ} (hS : ∀ X s, S ≤ s → k X s = 0) :
    0 < gasZ (fun X => ∑ s ∈ Finset.range S, k X s) ∧
      Real.log (gasZ fun X => ∑ s ∈ Finset.range S, k X s) =
        ∑' p : Finset Site × ℕ, clusG 1 logCoef k p.1 p.2 := by
  have hN : ∀ X s, 0 ≤ N X s := fun X s => (abs_nonneg _).trans (hk X s)
  have hk0 : ∀ X, k X 0 = 0 := fun X => by
    by_contra h
    have h1 : N X 0 ≠ 0 := fun h2 => h (abs_nonpos_iff.mp ((hk X 0).trans h2.le))
    exact absurd (hok X 0 h1).2.1 (by norm_num)
  have hke : ∀ s, k ∅ s = 0 := fun s => by
    by_contra h
    have h1 : N ∅ s ≠ 0 := fun h2 => h (abs_nonpos_iff.mp ((hk ∅ s).trans h2.le))
    exact Finset.not_nonempty_empty (hok ∅ s h1).1
  let kk : Finset Site → ℕ → ℝ := fun X s => |k X s|
  let v : Finset Site → ℝ := fun X => ∑ s ∈ Finset.range S, kk X s
  have hvnn : ∀ X, 0 ≤ v X := fun X => Finset.sum_nonneg fun s _ => abs_nonneg _
  have hhit0 : PolyHit (0 + 1) ν N := by rw [zero_add]; exact hhit
  -- the cluster expansion for the activities and for their absolute values
  have h1 := gasZ_log G_kp (v := fun X => ∑ s ∈ Finset.range S, k X s)
    (Finset.sum_eq_zero fun s _ => hke s) hK hν hKν (hit_of_polyHit (S := S) hK hN hok hhit0 fun X =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => by
        rw [zero_mul, Real.exp_zero, one_mul]; exact hk X s)) ∅
  have h2 := (gasZ_log G_kp (v := v) (Finset.sum_eq_zero fun s _ => by simp [kk, hke]) hK hν hKν
    (hit_of_polyHit (S := S) hK hN hok hhit0 fun X => by
      rw [abs_of_nonneg (hvnn X)]
      exact Finset.sum_le_sum fun s _ => by
        rw [zero_mul, Real.exp_zero, one_mul]; exact hk X s) Finset.univ).2.2
  refine ⟨h1.1, ?_⟩
  -- absolute summability over the number of polymers, the union and the load
  have habs : ∀ n p, |clusN logCoef k n p| ≤ clusN absCoef kk n p := by
    intro n p
    unfold clusN
    split_ifs
    · rw [abs_zero]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
      rw [abs_mul, Finset.abs_prod]; rfl
  have hnn : ∀ n p, 0 ≤ clusN absCoef kk n p := fun n p => (abs_nonneg _).trans (habs n p)
  have hkk : ∀ X s, S ≤ s → kk X s = 0 := fun X s hs => by simp only [kk, hS X s hs, abs_zero]
  have hterm : ∀ n, n ≠ 0 → ∑ p ∈ (Finset.univ : Finset (Finset Site)) ×ˢ Finset.range (n * S + 1),
      clusN absCoef kk n p = ∑ X : Fin n → Finset Site, absCoef n (meetRel X) * ∏ i, v (X i) := by
    intro n hn
    have h3 := sum_clusIdx_all (absCoef n) hkk
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h3
    unfold clusN; rw [ite_eq_right hn]
  have hzero : ∀ (c : ∀ n : ℕ, (Fin n → Fin n → Prop) → ℝ) (f : Finset Site → ℕ → ℝ),
      (∀ X s, S ≤ s → f X s = 0) → ∀ n p,
      p ∉ (Finset.univ : Finset (Finset Site)) ×ˢ Finset.range (n * S + 1) → clusN c f n p = 0 := by
    intro c f hf n p hp
    unfold clusN
    split_ifs
    · rfl
    · refine Finset.sum_eq_zero fun γ hγ => ?_
      have h3 : ∃ i, S ≤ (γ i).2 := by
        by_contra h4
        push Not at h4
        have h5 : ∑ i, (γ i).2 ≤ ∑ _ : Fin n, S := Finset.sum_le_sum fun i _ => (h4 i).le
        rw [(mem_clusIdx.mp hγ).2] at h5
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h5
        exact hp (Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_range.mpr (Nat.lt_succ_of_le h5)⟩)
      obtain ⟨i, hi⟩ := h3
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (hf _ _ hi), mul_zero]
  have hsumm : Summable (Function.uncurry fun n p => clusN absCoef kk n p) := by
    refine summable_of_sum_le (c := ((Finset.univ : Finset Site).card : ℝ) * ν)
      (fun q => hnn q.1 q.2) fun u => ?_
    let M : ℕ := u.sup Prod.fst
    let P : Finset (Finset Site × ℕ) := u.image Prod.snd
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc 0 M ×ˢ P) (fun q hq => ?_)
      fun q _ _ => hnn q.1 q.2).trans ?_
    · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,
        Finset.le_sup (f := Prod.fst) hq⟩, Finset.mem_image_of_mem _ hq⟩
    rw [Finset.sum_product]
    refine le_trans ?_ (h2 M)
    change ∑ n ∈ Finset.Icc 0 M, ∑ p ∈ P, clusN absCoef kk n p ≤ _
    have h3 : ∀ n ∈ Finset.Icc 0 M, n ∉ Finset.Icc 1 M → ∑ p ∈ P, clusN absCoef kk n p = 0 := by
      intro n hn hn'
      have hn0 : n = 0 := by
        rw [Finset.mem_Icc] at hn hn'; omega
      subst hn0
      exact Finset.sum_eq_zero fun p _ => by simp [clusN]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) h3]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    have h4 : ∑ p ∈ P, clusN absCoef kk n p ≤
        ∑ p ∈ (Finset.univ : Finset (Finset Site)) ×ˢ Finset.range (n * S + 1), clusN absCoef kk n p := by
      rw [← Finset.sum_filter_add_sum_filter_not P
        (· ∈ (Finset.univ : Finset (Finset Site)) ×ˢ Finset.range (n * S + 1)),
        Finset.sum_eq_zero (s := P.filter fun p =>
          ¬p ∈ (Finset.univ : Finset (Finset Site)) ×ˢ Finset.range (n * S + 1)) fun p hp =>
          hzero absCoef kk hkk n p (Finset.mem_filter.mp hp).2, add_zero]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).2)
        fun p _ _ => hnn n p
    refine h4.trans ?_
    rw [hterm n hn0]
    refine Finset.sum_le_sum fun X _ => ?_
    split_ifs with hX
    · rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => hvnn (X i))]
    · push Not at hX
      have hi : X ⟨0, Nat.pos_of_ne_zero hn0⟩ = ∅ := by
        have h5 := hX ⟨0, Nat.pos_of_ne_zero hn0⟩
        rwa [← Finset.top_eq_univ, top_disjoint, Finset.bot_eq_empty] at h5
      rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hn0⟩), mul_zero]
      rw [hi]; exact Finset.sum_eq_zero fun s _ => by simp [kk, hke]
  have hsumm' : Summable (Function.uncurry fun n p => clusN logCoef k n p) :=
    Summable.of_norm_bounded hsumm fun q => habs q.1 q.2
  -- exchange of the sums
  have h5 : ∀ n, (if n = 0 then 0 else ∑ X : Fin n → Finset Site,
      logCoef n (meetRel X) * ∏ i, ∑ s ∈ Finset.range S, k (X i) s) = ∑' p, clusN logCoef k n p := by
    intro n
    rw [tsum_eq_sum fun p hp => hzero logCoef k hS n p hp]
    split_ifs with hn
    · subst hn
      exact (Finset.sum_eq_zero fun p _ => by simp [clusN]).symm
    · rw [← sum_clusIdx_all (logCoef n) hS]
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold clusN; rw [ite_eq_right hn]
  rw [← h1.2.1.tsum_eq, tsum_congr h5]
  exact (hsumm'.tsum_comm).symm.trans (tsum_congr fun p => tsum_clusN hk0 p)

/-- A function of finite hit norm that vanishes on the empty set is summable. -/
lemma PolyHit.summable {N : Finset Site → ℕ → ℝ} {A ν : ℝ} (hA : 0 ≤ A) (h : PolyHit A ν N)
    (hN : ∀ X s, 0 ≤ N X s) (h0 : ∀ s, N ∅ s = 0) :
    Summable fun p : Finset Site × ℕ => N p.1 p.2 := by
  refine summable_of_sum_le (c := ∑ _ : Site, ν) (fun p => hN _ _) fun u => ?_
  have h1 : ∑ p ∈ u, N p.1 p.2 ≤ ∑ x : Site, ∑ p ∈ u.filter (fun p => x ∈ p.1),
      Real.exp (A * p.2) * N p.1 p.2 := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p _ => ?_
    rcases Finset.eq_empty_or_nonempty p.1 with hp | ⟨x, hx⟩
    · rw [hp, h0]; exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp
    · have h2 : N p.1 p.2 ≤ Real.exp (A * p.2) * N p.1 p.2 :=
        le_mul_of_one_le_left (hN _ _) (Real.one_le_exp (by positivity))
      refine h2.trans (le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun x : Site =>
        if x ∈ p.1 then Real.exp (A * p.2) * N p.1 p.2 else 0) (fun y _ => ?_) (Finset.mem_univ x)))
      · beta_reduce; rw [ite_eq_left hx]
      · split_ifs
        · exact mul_nonneg (Real.exp_pos _).le (hN _ _)
        · exact le_rfl
  exact h1.trans (Finset.sum_le_sum fun x _ => h x u)

omit [Fintype Site] in
lemma clusG_empty {k : Finset Site → ℕ → ℝ} (h0 : ∀ s, k ∅ s = 0)
    (c : ∀ n : ℕ, (Fin n → Fin n → Prop) → ℝ) {j : ℕ} (hj : 1 ≤ j) (s : ℕ) : clusG j c k ∅ s = 0 := by
  by_contra h
  obtain ⟨n, hn, γ, hγ, -, h1⟩ := exists_tuple_of_clusG_ne_zero h
  have h2 := (clusIdx_sub hγ ⟨0, by omega⟩).1
  refine h1 ⟨0, by omega⟩ ?_
  rw [Finset.subset_empty.mp h2]; exact h0 _

/-- Connected sums are absolutely summable over unions and loads. -/
lemma summable_clus (G_kp : KoteckyPreissFacts) {N : Finset Site → ℕ → ℝ} {K ν : ℝ} (hK : 0 < K)
    (hν : 0 ≤ ν) (hKν : K * ν ≤ 1) (hN : ∀ X s, 0 ≤ N X s) (hok : PolyOk K N) (hhit : PolyHit 1 ν N) :
    Summable fun p : Finset Site × ℕ => clusG 1 absCoef N p.1 p.2 := by
  have h1 : PolyHit (0 + 1) ν N := by rw [zero_add]; exact hhit
  refine (clus_hit G_kp hK hν hKν hN hok h1).summable le_rfl (clusG_nonneg hN) fun s => ?_
  refine clusG_empty (fun s => ?_) _ le_rfl s
  by_contra h; exact Finset.not_nonempty_empty (hok ∅ s h).1

/-- **The gas is the exponential of the connected sums.** -/
theorem gasZ_eq_exp (G_kp : KoteckyPreissFacts) {k N : Finset Site → ℕ → ℝ} {K ν : ℝ} (hK : 0 < K)
    (hν : 0 ≤ ν) (hKν : K * ν ≤ 1) (hk : ∀ X s, |k X s| ≤ N X s) (hok : PolyOk K N)
    (hhit : PolyHit 1 ν N) : gasZ (fun X => ∑' s : ℕ, k X s) =
      Real.exp (∑ Y : Finset Site, ∑' s : ℕ, clusG 1 logCoef k Y s) := by
  have hN : ∀ X s, 0 ≤ N X s := fun X s => (abs_nonneg _).trans (hk X s)
  have hN0 : ∀ s, N ∅ s = 0 := fun s => by
    by_contra h; exact Finset.not_nonempty_empty (hok ∅ s h).1
  have hNs := hhit.summable zero_le_one hN hN0
  have hks : ∀ X, Summable fun s : ℕ => k X s := fun X =>
    Summable.of_norm_bounded (hNs.comp_injective (i := fun s : ℕ => (X, s))
      fun s s' h => (Prod.mk.inj h).2) fun s => hk X s
  have hcs := summable_clus G_kp hK hν hKν hN hok hhit
  let kS : ℕ → Finset Site → ℕ → ℝ := fun n X s => if s < n then k X s else 0
  have hkS : ∀ n X s, |kS n X s| ≤ N X s := fun n X s => by
    simp only [kS]; split_ifs
    · exact hk X s
    · rw [abs_zero]; exact hN X s
  have h1 : ∀ n, gasZ (fun X => ∑ s ∈ Finset.range n, k X s) =
      Real.exp (∑' p : Finset Site × ℕ, clusG 1 logCoef (kS n) p.1 p.2) := by
    intro n
    have h2 := log_gasZ_truncated G_kp hK hν hKν (hkS n) hok hhit (S := n) fun X s hs => by
      simp only [kS]; rw [ite_eq_right (not_lt.mpr hs)]
    have h3 : (fun X => ∑ s ∈ Finset.range n, kS n X s) = fun X => ∑ s ∈ Finset.range n, k X s := by
      funext X
      exact Finset.sum_congr rfl fun s hs => by
        simp only [kS]; rw [ite_eq_left (Finset.mem_range.mp hs)]
    rw [h3] at h2
    rw [← h2.2, Real.exp_log h2.1]
  have hL : Tendsto (fun n => gasZ fun X => ∑ s ∈ Finset.range n, k X s) atTop
      (𝓝 (gasZ fun X => ∑' s : ℕ, k X s)) := by
    unfold gasZ
    exact tendsto_finsetSum _ fun Γ _ => tendsto_finsetProd _ fun X _ =>
      (hks X).hasSum.tendsto_sum_nat
  have hR : Tendsto (fun n => ∑' p : Finset Site × ℕ, clusG 1 logCoef (kS n) p.1 p.2) atTop
      (𝓝 (∑' p : Finset Site × ℕ, clusG 1 logCoef k p.1 p.2)) := by
    refine tendsto_tsum_of_dominated_convergence hcs (fun p => ?_)
      (Eventually.of_forall fun n p => abs_clusG_le (hkS n) p.1 p.2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop p.2] with n hn
    refine clusG_congr fun X _ s hs => ?_
    simp only [kS]; rw [ite_eq_left (by omega)]
  have h2 := tendsto_nhds_unique hL
    (((Real.continuous_exp.tendsto _).comp hR).congr fun n => (h1 n).symm)
  rw [h2]
  congr 1
  have h3 : Summable fun p : Finset Site × ℕ => clusG 1 logCoef k p.1 p.2 :=
    Summable.of_norm_bounded hcs fun p => abs_clusG_le hk p.1 p.2
  rw [h3.tsum_prod, tsum_fintype]

/-- **The gas of the polymers that avoid `U`.** -/
theorem gasZ_disjoint_eq_exp (G_kp : KoteckyPreissFacts) {k N : Finset Site → ℕ → ℝ} {K ν : ℝ}
    (hK : 0 < K) (hν : 0 ≤ ν) (hKν : K * ν ≤ 1) (hk : ∀ X s, |k X s| ≤ N X s) (hok : PolyOk K N)
    (hhit : PolyHit 1 ν N) (U : Finset Site) :
    gasZ (fun X => if Disjoint X U then ∑' s : ℕ, k X s else 0) =
      Real.exp (∑ Y ∈ (Finset.univ : Finset (Finset Site)).filter (fun Y => Disjoint Y U),
        ∑' s : ℕ, clusG 1 logCoef k Y s) := by
  let kU : Finset Site → ℕ → ℝ := fun X s => if Disjoint X U then k X s else 0
  have hkU : ∀ X s, |kU X s| ≤ N X s := fun X s => by
    simp only [kU]; split_ifs
    · exact hk X s
    · rw [abs_zero]; exact (abs_nonneg _).trans (hk X s)
  have h1 := gasZ_eq_exp G_kp hK hν hKν hkU hok hhit
  have h2 : (fun X => ∑' s : ℕ, kU X s) = fun X => if Disjoint X U then ∑' s : ℕ, k X s else 0 := by
    funext X
    by_cases hX : Disjoint X U
    · simp only [kU, hX, ite_true]
    · simp only [kU, hX, ite_false, tsum_zero]
  rw [h2] at h1
  rw [h1, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun Y _ => ?_
  split_ifs with hY
  · refine tsum_congr fun s => clusG_congr fun X hX _ _ => ?_
    simp only [kU]; rw [ite_eq_left (Finset.disjoint_of_subset_left hX hY)]
  · have h3 : ∀ s, clusG 1 logCoef kU Y s = 0 := by
      intro s
      by_contra h
      obtain ⟨n, -, γ, hγ, -, h4⟩ := exists_tuple_of_clusG_ne_zero h
      refine hY ?_
      rw [← (mem_clusIdx.mp hγ).1, Finset.disjoint_biUnion_left]
      intro i _
      by_contra h5
      exact h4 i (ite_eq_right h5)
    simp only [h3, tsum_zero]

end Log

/-! ### 3. Two small factors -/

/-- A product with at least two factors, of which at least one is of the second kind, gains both scales. -/
lemma two_factor {n : ℕ} (hn : 2 ≤ n) {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a * b * (∏ i, (x i + y i) - ∏ i, x i) ≤ ∏ i, (a * x i + b * y i) := by
  have h1 : ∀ f g : Fin n → ℝ, ∏ i, (f i + g i) =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, (∏ i ∈ t, g i) * ∏ i ∈ Finset.univ \ t, f i := by
    intro f g
    rw [← Finset.prod_add]; exact Finset.prod_congr rfl fun i _ => add_comm _ _
  rw [h1, h1, ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset (Finset.univ : Finset (Fin n))),
    Finset.prod_empty, one_mul, Finset.sdiff_empty, add_sub_cancel_right, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun t ht => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset ∅ _) fun t _ _ => mul_nonneg
      (Finset.prod_nonneg fun i _ => mul_nonneg (by linarith) (hy i))
      (Finset.prod_nonneg fun i _ => mul_nonneg (by linarith) (hx i)))
  have ht1 : 1 ≤ t.card := Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase ht))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
  have hcard : (Finset.univ \ t).card + t.card = n := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ t), Finset.card_univ, Fintype.card_fin]
  have h2 : a * b ≤ b ^ t.card * a ^ (Finset.univ \ t).card := by
    have hb : 1 ≤ b := ha.trans hab
    rcases Nat.eq_zero_or_pos (Finset.univ \ t).card with h0 | h0
    · have h3 : 2 ≤ t.card := by omega
      rw [h0, pow_zero, mul_one]
      calc a * b ≤ b * b := mul_le_mul_of_nonneg_right hab (by linarith)
        _ = b ^ 2 := (sq b).symm
        _ ≤ b ^ t.card := pow_le_pow_right₀ hb h3
    · calc a * b = b ^ 1 * a ^ 1 := by ring
        _ ≤ b ^ t.card * a ^ (Finset.univ \ t).card :=
          mul_le_mul (pow_le_pow_right₀ hb ht1) (pow_le_pow_right₀ ha h0) (by positivity)
            (by positivity)
  calc a * b * ((∏ i ∈ t, y i) * ∏ i ∈ Finset.univ \ t, x i)
      ≤ (b ^ t.card * a ^ (Finset.univ \ t).card) * ((∏ i ∈ t, y i) * ∏ i ∈ Finset.univ \ t, x i) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg (Finset.prod_nonneg fun i _ => hy i)
          (Finset.prod_nonneg fun i _ => hx i))
    _ = _ := by ring

/-- Majorant of the connected sums with at least two polymers and at least one polymer of the second kind.
The factor `256` for each polymer pays for eight derivatives. -/
noncomputable def diffMaj {Site : Type*} [DecidableEq Site] (Nv Nf : Finset Site → ℕ → ℝ)
    (Y : Finset Site) (s : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 s, ∑ γ ∈ clusIdx Y s n, absCoef n (meetRel fun i => (γ i).1) *
    (∏ i, (256 * Nv (γ i).1 (γ i).2 + 256 * Nf (γ i).1 (γ i).2) - ∏ i, 256 * Nv (γ i).1 (γ i).2)

lemma diffMaj_term_nonneg {n : ℕ} {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    0 ≤ ∏ i, (x i + y i) - ∏ i, x i :=
  sub_nonneg.mpr (prod_le_prod_nonneg _ (fun i _ => hx i) fun i _ => by linarith [hy i])

lemma diffMaj_nonneg {Site : Type*} [DecidableEq Site] {Nv Nf : Finset Site → ℕ → ℝ}
    (hv : ∀ X s, 0 ≤ Nv X s) (hf : ∀ X s, 0 ≤ Nf X s) (Y : Finset Site) (s : ℕ) :
    0 ≤ diffMaj Nv Nf Y s :=
  Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun γ _ => mul_nonneg (absCoef_nonneg _ _)
    (diffMaj_term_nonneg (fun i => by linarith [hv (γ i).1 (γ i).2])
      fun i => by linarith [hf (γ i).1 (γ i).2])

/-- **Two small factors.** -/
theorem diffMaj_hit (G_kp : KoteckyPreissFacts) {Site : Type} [DecidableEq Site]
    {Nv Nf : Finset Site → ℕ → ℝ} {K B a b : ℝ} (hK : 0 < K) (hb : 0 < b) (hba : b ≤ a)
    (hKa : 512 * K * a ≤ 1) (hv : ∀ X s, 0 ≤ Nv X s) (hf : ∀ X s, 0 ≤ Nf X s) (hvok : PolyOk K Nv)
    (hfok : PolyOk K Nf) (hvhit : PolyHit (B + 1) a Nv) (hfhit : PolyHit (B + 1) b Nf) :
    PolyHit B (2 ^ 18 * K * a * b) (diffMaj Nv Nf) := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  let p : ℝ := 1 / (512 * K * a)
  let q : ℝ := 1 / (512 * K * b)
  have hp : 1 ≤ p := (one_le_div (by positivity)).mpr hKa
  have hpq : p ≤ q := one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left hba (by positivity))
  have hp0 : 0 < p := by positivity
  have hq0 : 0 < q := by positivity
  let N : Finset Site → ℕ → ℝ := fun X s => p * (256 * Nv X s) + q * (256 * Nf X s)
  have hN : ∀ X s, 0 ≤ N X s := fun X s => add_nonneg
    (mul_nonneg hp0.le (by linarith [hv X s])) (mul_nonneg hq0.le (by linarith [hf X s]))
  have hNok : PolyOk K N := fun X s h => by
    by_cases h1 : Nv X s = 0
    · by_cases h2 : Nf X s = 0
      · exact absurd (by simp only [N, h1, h2]; ring) h
      · exact hfok X s h2
    · exact hvok X s h1
  have hNhit : PolyHit (B + 1) (1 / K) N := by
    intro x Λ
    have h1 : ∑ r ∈ Λ.filter (fun r => x ∈ r.1), Real.exp ((B + 1) * r.2) * N r.1 r.2 =
        256 * p * ∑ r ∈ Λ.filter (fun r => x ∈ r.1), Real.exp ((B + 1) * r.2) * Nv r.1 r.2 +
        256 * q * ∑ r ∈ Λ.filter (fun r => x ∈ r.1), Real.exp ((B + 1) * r.2) * Nf r.1 r.2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by simp only [N]; ring
    rw [h1]
    have h2 : 256 * p * a = 1 / (2 * K) := by simp only [p]; field_simp; norm_num
    have h3 : 256 * q * b = 1 / (2 * K) := by simp only [q]; field_simp; norm_num
    have h4 := mul_le_mul_of_nonneg_left (hvhit x Λ) (by positivity : 0 ≤ 256 * p)
    have h5 := mul_le_mul_of_nonneg_left (hfhit x Λ) (by positivity : 0 ≤ 256 * q)
    have h6 : 1 / (2 * K) + 1 / (2 * K) = 1 / K := by field_simp; norm_num
    linarith
  have hmain := clus_hit G_kp hK (by positivity) (le_of_eq (by field_simp)) hN hNok hNhit
  intro x Λ
  have hle : ∀ Y s, p * q * diffMaj Nv Nf Y s ≤ clusG 1 absCoef N Y s := by
    intro Y s
    unfold diffMaj clusG
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun n hn => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_left (by norm_num : 1 ≤ 2)) fun n _ _ => Finset.sum_nonneg fun γ _ =>
        mul_nonneg (absCoef_nonneg _ _) (Finset.prod_nonneg fun i _ => hN _ _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun γ _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (absCoef_nonneg _ _)
    exact two_factor (Finset.mem_Icc.mp hn).1 (fun i => by linarith [hv (γ i).1 (γ i).2])
      (fun i => by linarith [hf (γ i).1 (γ i).2]) hp hpq
  have h1 : p * q * ∑ r ∈ Λ.filter (fun r => x ∈ r.1), Real.exp (B * r.2) * diffMaj Nv Nf r.1 r.2 ≤
      1 / K := by
    refine le_trans ?_ (hmain x Λ)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hle _ _) (Real.exp_pos _).le
  have h2 : 1 / K = p * q * (2 ^ 18 * K * a * b) := by simp only [p, q]; field_simp; norm_num
  rw [h2] at h1
  exact le_of_mul_le_mul_left h1 (by positivity)

end PCMMassGap
