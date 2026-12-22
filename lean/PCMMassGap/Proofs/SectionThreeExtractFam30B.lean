-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeExtractGeom30B
public import PCMMassGap.Proofs.SectionThreeStep30B
import Mathlib

/-!
# Section 3, extraction: families of labels from indexed terms

`Terms` collects countably many local terms with square-invariant supports. The term `i` has an actual value
`g i` and a smooth value `f i`. They agree as long as all bonds of the support are good. The sum of the
smooth values gives a regular family of errors, the sum of the differences a family of corrections. Terms
that are long at a period become winding labels.
-/

@[expose] public section

namespace PCMMassGap

namespace Extract

open scoped BigOperators Matrix
open Classical

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- Affine tangent field with slopes `A₁`, `A₂`, moved by `θ`. -/
noncomputable def affCfg (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (A₁ A₂ : Fin M.dim → ℝ) (θ : ℝ) : LatticeSite → M.G :=
  fun x => expG M T (fun a => θ * ((x.1 : ℝ) * A₁ a + (x.2 : ℝ) * A₂ a))

/-- Local terms. The first index of `f` and `g` is `none` in the bulk and `some n` at period `n`. -/
structure Terms (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (t : ℝ) (R : ℕ) (A cap A' cap' : ℝ) (I : Type) where
  supp : I → Finset LatticeSite
  load : I → ℕ
  f : Option ℕ → I → (LatticeSite → M.G) → ℝ
  g : Option ℕ → I → (LatticeSite → M.G) → ℝ
  N : I → ℝ
  K : I → ℝ
  shape : ∀ i, BulkShape R (supp i) (load i)
  fin : ∀ X s, {i | supp i = X ∧ load i = s}.Finite
  sq : ∀ i s, (supp i).image (squareSym s) = supp i
  short : ∀ n i, IsShort n R (load i) → f (some n) i = f none i ∧ g (some n) i = g none i
  f_local : ∀ k i, DependsOnSites (supp i) (f k i)
  g_local : ∀ k i, DependsOnSites (supp i) (g k i)
  f_meas : ∀ k i, Measurable (f k i)
  g_meas : ∀ k i, Measurable (g k i)
  f_spin : ∀ k i (u v : M.G) q, f k i (fun x => u * q x * v) = f k i q
  g_spin : ∀ k i (u v : M.G) q, g k i (fun x => u * q x * v) = g k i q
  f_sym : ∀ k i s q, f k i (fun x => q (squareSym s x)) = f k i q
  g_sym : ∀ k i s q, g k i (fun x => q (squareSym s x)) = g k i q
  N_nonneg : ∀ i, 0 ≤ N i
  f_bound : ∀ k i, C8Bound M T latNorm t {q | SmallOn M (4 * t) (supp i) q} (f k i) (N i)
  N_sum : ∀ S : Finset I, ∑ i ∈ S, Real.exp (A * load i) * N i ≤ cap
  g_le : ∀ k i q, |g k i q| ≤ K i
  K_sum : ∀ S : Finset I, ∑ i ∈ S, Real.exp (A' * load i) * (K i + N i) ≤ cap'
  g_eq : ∀ k i q, GoodOn M t (supp i) q → g k i q = f k i q
  f_one : ∀ i, f none i (fun _ => 1) = 0
  f_aff : ∀ i A₁ A₂, ContDiffAt ℝ 2 (fun θ => f none i (affCfg M T A₁ A₂ θ)) 0 ∧
    iteratedDeriv 2 (fun θ => f none i (affCfg M T A₁ A₂ θ)) 0 = 0

/-! ### 1. Masks on `ℤ²` and on the torus -/

/-- Placement of the sites of `ℤ²` on the torus. -/
def place {n : ℕ} (o : TorusSite n) (x : LatticeSite) : TorusSite n := o + projTorus n x

lemma place_zero {n : ℕ} (o : TorusSite n) : place o (0, 0) = o := by
  unfold place projTorus; ext <;> simp

lemma place_tip {n : ℕ} (o : TorusSite n) (e : LatticeBond) :
    bondEnd2 ((place o e.1, e.2) : TorusBond n) = place o (latBondTip e) := by
  rcases e with ⟨x, b⟩
  cases b <;> ext <;> simp [bondEnd2, latBondTip, place, projTorus, stepX, stepY, add_assoc]

lemma bondChord_place {n : ℕ} [NeZero n] (V : TorusConfig M n) (o : TorusSite n) (e : LatticeBond) :
    torusBondChord M n V (place o e.1, e.2) = latBondChord M (anchoredCfg V o) e := by
  have h1 : torusBondChord M n V (place o e.1, e.2) =
      M.chordDist (V (place o e.1)) (V (bondEnd2 ((place o e.1, e.2) : TorusBond n))) := rfl
  rw [h1, place_tip]
  rfl

lemma goodOn_of_torus {n : ℕ} [NeZero n] {t : ℝ} {X : Finset LatticeSite} {V : TorusConfig M n}
    {o : TorusSite n} (h : GoodOnTorus M n t (X.image (place o)) V) :
    GoodOn M t X (anchoredCfg V o) := fun e h1 h2 => by
  rw [← bondChord_place]
  refine h _ (Finset.mem_image_of_mem _ h1) ?_
  rw [place_tip]
  exact Finset.mem_image_of_mem _ h2

lemma smallOn_of_torus {n : ℕ} [NeZero n] {r : ℝ} {X : Finset LatticeSite} {V : TorusConfig M n}
    {o : TorusSite n} (h : SmallOnTorus M n r (X.image (place o)) V) :
    SmallOn M r X (anchoredCfg V o) := fun e h1 h2 => by
  rw [← bondChord_place]
  refine h _ (Finset.mem_image_of_mem _ h1) ?_
  rw [place_tip]
  exact Finset.mem_image_of_mem _ h2

lemma dist_place_le {n : ℕ} [NeZero n] (o : TorusSite n) (x : LatticeSite) :
    (torusSiteDist n o (place o x) : ℝ) ≤ latNorm x := by
  have h := torusSiteDist_proj_le o (0, 0) x
  have h0 : o + projTorus n ((0, 0) : LatticeSite) = o := place_zero o
  rw [h0, latDistNat_symm] at h
  rw [latNorm_eq_len]
  have h1 : latDistNat x (0, 0) = len x := by simp [latDistNat, len]
  rw [h1] at h
  exact_mod_cast h

lemma torusConnected_image {n : ℕ} [NeZero n] (hn : 2 ≤ n) {X : Finset LatticeSite}
    (hX : LatConnected X) (o : TorusSite n) : TorusConnected n o (X.image (place o)) := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have h := (hX x hx).lift (p := fun u v => u ∈ X.image (place o) ∧ v ∈ X.image (place o) ∧
    torusSiteDist n u v = 1) (place o) fun a b hab =>
      ⟨Finset.mem_image_of_mem _ hab.1, Finset.mem_image_of_mem _ hab.2.1, by
        have h1 := torusSiteDist_proj_le o a b
        have h2 : latDistNat a b = 1 := by
          have := hab.2.2; rw [← latDistNat_cast] at this; exact_mod_cast this
        have h3 : torusSiteDist n (place o a) (place o b) ≠ 0 := by
          intro h0
          have hz : ∀ u v : ZMod n, zmodDist n u v = 0 → u = v := fun u v huv => by
            unfold zmodDist at huv
            rcases Nat.min_eq_zero_iff.mp huv with h | h
            · exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h)
            · exact (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h)).symm
          unfold torusSiteDist at h0
          have e1 := hz _ _ (Nat.eq_zero_of_add_eq_zero_right h0)
          have e2 := hz _ _ (Nat.eq_zero_of_add_eq_zero_left h0)
          simp only [place, projTorus, Prod.fst_add, Prod.snd_add, add_right_inj] at e1 e2
          rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e1 e2
          unfold latDistNat at h2
          have hdvd : ∀ k : ℤ, (n : ℤ) ∣ k → k.natAbs ≤ 1 → k = 0 := fun k hk hk1 => by
            by_contra hne
            have := Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp hk)
            omega
          have e3 := hdvd _ e1 (by omega)
          have e4 := hdvd _ e2 (by omega)
          omega
        have h4 : torusSiteDist n (place o a) (place o b) ≤ 1 := h2 ▸ h1
        omega⟩
  change Relation.ReflTransGen _ (place o (0, 0)) (place o x) at h
  rwa [place_zero] at h

/-! ### 2. The two families -/

namespace Terms

variable {t : ℝ} {R : ℕ} {A cap A' cap' : ℝ} {I : Type} (𝒯 : Terms M T t R A cap A' cap' I)

lemma fin_load (s : ℕ) : {i | 𝒯.load i = s}.Finite := by
  have h : {i | 𝒯.load i = s} ⊆
      ⋃ X ∈ ((latticeBall (16 * R * s)).powerset : Finset (Finset LatticeSite)),
        {i | 𝒯.supp i = X ∧ 𝒯.load i = s} := by
    intro i hi
    have hi' : 𝒯.load i = s := hi
    refine Set.mem_biUnion (x := 𝒯.supp i) (Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun x hx => ?_))
      ⟨rfl, hi'⟩
    have h1 := 𝒯.shape i
    have h2 := h1.2.2.2.dist_le hx h1.2.1
    rw [hi'] at h2
    rw [mem_latticeBall_iff]
    simpa using h2
  exact ((Finset.finite_toSet _).biUnion fun X _ => 𝒯.fin X s).subset h

/-- The terms of load `s`. -/
noncomputable def lev (s : ℕ) : Finset I := (𝒯.fin_load s).toFinset

lemma mem_lev {s : ℕ} {i : I} : i ∈ 𝒯.lev s ↔ 𝒯.load i = s := by
  unfold lev; rw [Set.Finite.mem_toFinset]; rfl

/-- The terms with a given support and load. -/
noncomputable def fib (l : Finset LatticeSite × ℕ) : Finset I :=
  (𝒯.lev l.2).filter fun i => 𝒯.supp i = l.1

/-- The terms with a given support on the torus and load. -/
noncomputable def wfib {n : ℕ} (o : TorusSite n) (l : Finset (TorusSite n) × ℕ) : Finset I :=
  (𝒯.lev l.2).filter fun i => (𝒯.supp i).image (place o) = l.1

lemma mem_fib {l : Finset LatticeSite × ℕ} {i : I} : i ∈ 𝒯.fib l ↔ (𝒯.supp i, 𝒯.load i) = l := by
  unfold fib; rw [Finset.mem_filter, mem_lev, Prod.ext_iff]; exact and_comm

lemma mem_wfib {n : ℕ} {o : TorusSite n} {l : Finset (TorusSite n) × ℕ} {i : I} :
    i ∈ 𝒯.wfib o l ↔ ((𝒯.supp i).image (place o), 𝒯.load i) = l := by
  unfold wfib; rw [Finset.mem_filter, mem_lev, Prod.ext_iff]; exact and_comm

lemma supp_of_fib {X : Finset LatticeSite} {s : ℕ} {i : I} (h : i ∈ 𝒯.fib (X, s)) : 𝒯.supp i = X :=
  (Prod.ext_iff.mp (𝒯.mem_fib.mp h)).1

lemma load_of_fib {l : Finset LatticeSite × ℕ} {i : I} (h : i ∈ 𝒯.fib l) : 𝒯.load i = l.2 :=
  (Prod.ext_iff.mp (𝒯.mem_fib.mp h)).2

lemma supp_of_wfib {n : ℕ} {o : TorusSite n} {X : Finset (TorusSite n)} {s : ℕ} {i : I}
    (h : i ∈ 𝒯.wfib o (X, s)) : (𝒯.supp i).image (place o) = X :=
  (Prod.ext_iff.mp (𝒯.mem_wfib.mp h)).1

lemma load_of_wfib {n : ℕ} {o : TorusSite n} {l : Finset (TorusSite n) × ℕ} {i : I}
    (h : i ∈ 𝒯.wfib o l) : 𝒯.load i = l.2 :=
  (Prod.ext_iff.mp (𝒯.mem_wfib.mp h)).2

/-- The regular family. -/
noncomputable def err : ErrFamily M where
  bulk X s q := ∑ i ∈ 𝒯.fib (X, s), 𝒯.f none i q
  wind n o X s V := if IsShort n R s then 0 else ∑ i ∈ 𝒯.wfib o (X, s), 𝒯.f (some n) i (anchoredCfg V o)

/-- Difference of the two values, in the bulk. -/
noncomputable def dif (i : I) (q : LatticeSite → M.G) : ℝ :=
  𝒯.g none i q - if GoodOn M t (𝒯.supp i) q then 𝒯.f none i q else 0

/-- Difference of the two values, on the torus. -/
noncomputable def wdif (n : ℕ) [NeZero n] (o : TorusSite n) (i : I) (V : TorusConfig M n) : ℝ :=
  𝒯.g (some n) i (anchoredCfg V o) -
    if GoodOnTorus M n t ((𝒯.supp i).image (place o)) V then 𝒯.f (some n) i (anchoredCfg V o) else 0

/-- The family of corrections. -/
noncomputable def corr : ErrFamily M where
  bulk X s q := ∑ i ∈ 𝒯.fib (X, s), 𝒯.dif i q
  wind n o X s V := if hn : n = 0 then 0 else
    haveI : NeZero n := ⟨hn⟩
    if IsShort n R s then 0 else ∑ i ∈ 𝒯.wfib o (X, s), 𝒯.wdif n o i V

/-! ### 3. Sums over the labels -/

lemma sum_fiber_le {κ τ : Type*} (π : κ → τ) (fb : τ → Finset κ) (hfb : ∀ l k, k ∈ fb l ↔ π k = l)
    (w : κ → ℝ) {c : ℝ} (hc : ∀ S : Finset κ, ∑ k ∈ S, w k ≤ c) (Λ : Finset τ) :
    ∑ l ∈ Λ, ∑ k ∈ fb l, w k ≤ c := by
  rw [← Finset.sum_biUnion]
  · exact hc _
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro k h1 h2
    exact hab (((hfb a k).mp h1).symm.trans ((hfb b k).mp h2))

lemma tsum_fiber {κ τ : Type*} (π : κ → τ) (fb : τ → Finset κ) (hfb : ∀ l k, k ∈ fb l ↔ π k = l)
    {w : κ → ℝ} (hw : Summable w) : ∑' l, ∑ k ∈ fb l, w k = ∑' k, w k := by
  have h := hw.hasSum.tsum_fiberwise π
  rw [← h.tsum_eq]
  refine tsum_congr fun l => ?_
  have hset : (π ⁻¹' {l} : Set κ) = ↑(fb l) := by
    ext k; rw [Finset.mem_coe, hfb]; rfl
  rw [hset]
  exact (Finset.tsum_subtype' (fb l) w).symm

lemma summable_fiber {κ τ : Type*} (π : κ → τ) (fb : τ → Finset κ) (hfb : ∀ l k, k ∈ fb l ↔ π k = l)
    {w : κ → ℝ} {c : ℝ} (hc : ∀ S : Finset κ, ∑ k ∈ S, |w k| ≤ c) :
    Summable fun l => ∑ k ∈ fb l, w k := by
  refine Summable.of_norm_bounded (g := fun l => ∑ k ∈ fb l, |w k|) ?_ fun l => by
    rw [Real.norm_eq_abs]; exact Finset.abs_sum_le_sum_abs _ _
  exact summable_of_sum_le (fun l => Finset.sum_nonneg fun k _ => abs_nonneg _)
    fun Λ => sum_fiber_le π fb hfb _ hc Λ

end Terms

end Extract

end PCMMassGap
