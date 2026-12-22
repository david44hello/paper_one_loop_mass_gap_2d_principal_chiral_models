-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitRows30B
import Mathlib

/-!
# Section 3, the canonical orbit: uniform expansions of the rows

The index set `DI` contains a depth `h`, the pair parameter `A` and two consecutive sets of lists. All objects of
the block step on `ℤ²` are pairs of their values at the depths `h` and `h + 1`. They have Taylor
expansions through order six whose constants depend on `L` only.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. More rules -/

lemma Tay.congr_on {Λ : Type} {A : ℝ} {w : Λ → ℝ} {J : ℕ} {r B : ℝ} {F G : (Λ → ℝ) → RPair}
    (h : Tay A w J r B F) (hFG : ∀ ζ : Λ → ℝ, (∀ l, |ζ l| ≤ r) → F ζ = G ζ) : Tay A w J r B G := by
  obtain ⟨P, hP⟩ := h
  exact ⟨P, hP.homog, hP.norm, fun ζ s hs hs1 h1 h2 => by
    rw [← hFG ζ h1]; exact hP.rem ζ s hs hs1 h1 h2⟩

namespace UT

variable {X Y Λ : Type} {Φ : Frame X Λ} {Ψ : Frame Y Λ} {J : ℕ} {F G : X → (Λ → ℝ) → RPair}

/-- Equality is needed at small fields only. -/
lemma congr_on (h : UT Φ J F) (hFG : ∀ x ζ, (∀ l, |ζ l| ≤ 1) → F x ζ = G x ζ) : UT Φ J G := by
  obtain ⟨B, r, hB, hr, hr1, h1⟩ := h
  exact ⟨B, r, hB, hr, hr1, fun x => (h1 x).congr_on fun ζ hζ => hFG x ζ fun l => (hζ l).trans hr1⟩

/-- Change of the anchor by a bounded amount. -/
lemma move {F : Y → (Λ → ℝ) → RPair} (hF : UT Ψ J F) (θ : X → Y) (hA : ∀ x, Ψ.A (θ x) = Φ.A x)
    {c : ℝ} (hc1 : 1 ≤ c) (hc : ∀ x l, Φ.w x l ≤ c * Ψ.w (θ x) l) : UT Φ J fun x => F (θ x) := by
  obtain ⟨B, r, hB, hr, hr1, h1⟩ := hF
  refine ⟨(2 * J + 3) * c ^ (J + 1) * B, r, by positivity, hr, hr1, fun x => ?_⟩
  have h2 := h1 (θ x)
  rw [hA x] at h2
  exact h2.reweight (Φ.hA x) (Ψ.hw _) (Φ.hw x) hr1 hc1 (hc x)

/-- Kernel sum, written in components. -/
lemma ksum' {κ : Type} {F : Y → (Λ → ℝ) → RPair} (hF : UT Ψ J F) (t : X → κ → Y) (a a' : X → κ → ℝ)
    (c : X → κ → ℝ) (hA : ∀ x k, Ψ.A (t x k) = Φ.A x) (hc1 : ∀ x k, 1 ≤ c x k)
    (hc : ∀ x k l, Φ.w x l ≤ c x k * Ψ.w (t x k) l) {K : ℝ}
    (hK : ∀ x (S : Finset κ), ∑ k ∈ S, pairNorm (Φ.A x) (a x k, a' x k) * c x k ^ (J + 1) ≤ K) :
    UT Φ J fun x ζ => (∑' k, a x k * (F (t x k) ζ).1, ∑' k, a' x k * (F (t x k) ζ).2) := by
  obtain ⟨B, r, hB, hr, hr1, h1⟩ := hF
  have hmain := ksum (Φ := Φ) (Ψ := Ψ) (F := F) ⟨B, r, hB, hr, hr1, h1⟩ t (fun x k => (a x k, a' x k))
    c hA hc1 hc hK
  obtain ⟨B', r', hB', hr', hr1', h2⟩ := hmain
  refine ⟨B', min r r', hB', lt_min hr hr', (min_le_left _ _).trans hr1, fun x => ?_⟩
  refine ((h2 x).mono le_rfl (min_le_right _ _)).congr_on fun ζ hζ => ?_
  -- the terms are absolutely summable at small fields
  have hbd : ∀ k, ‖F (t x k) ζ‖ ≤ (J + 2) * B := fun k => by
    obtain ⟨P, hP⟩ := h1 (t x k)
    exact hP.norm_le (Ψ.hA _) (fun l => zero_le_one.trans (Ψ.hw _ l)) zero_le_one le_rfl
      (fun l => (hζ l).trans (min_le_left _ _)) fun l => by
        rw [one_mul]
        exact ((hζ l).trans ((min_le_left _ _).trans hr1)).trans (Ψ.hw _ l)
  have hs1 : Summable fun k => pairNorm (Φ.A x) (a x k, a' x k) := by
    refine summable_of_sum_le (c := K) (fun k => pairNorm_nonneg (Φ.hA x) _) fun S =>
      le_trans (Finset.sum_le_sum fun k _ => ?_) (hK x S)
    exact le_mul_of_one_le_right (pairNorm_nonneg (Φ.hA x) _) (one_le_pow₀ (hc1 x k))
  have hs : Summable fun k => ((a x k, a' x k) : RPair) * F (t x k) ζ := by
    refine Summable.of_norm_bounded (hs1.mul_right ((J + 2) * B)) fun k => ?_
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_le_pairNorm (Φ.hA x) _) (hbd k) (norm_nonneg _)
      (pairNorm_nonneg (Φ.hA x) _))
  have e1 := (hs.hasSum.map (AddMonoidHom.fst ℝ ℝ) continuous_fst).tsum_eq
  have e2 := (hs.hasSum.map (AddMonoidHom.snd ℝ ℝ) continuous_snd).tsum_eq
  exact Prod.ext e1.symm e2.symm

end UT

namespace UM

variable {X Y Λ : Type} {Φ : Frame X Λ} {Ψ : Frame Y Λ} {J N : ℕ}

lemma move {F : Y → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ} (hF : UM Ψ J F)
    (θ : X → Y) (hA : ∀ x, Ψ.A (θ x) = Φ.A x) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ x l, Φ.w x l ≤ c * Ψ.w (θ x) l) : UM Φ J fun x => F (θ x) := fun k =>
  (hF k).move θ hA hc1 hc

/-- Kernel sums of matrices. -/
lemma ksM {κ : Type} {F : Y → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ}
    (hF : UM Ψ J F) (t : X → κ → Y) (a a' : X → κ → ℝ) (c : X → κ → ℝ)
    (hA : ∀ x k, Ψ.A (t x k) = Φ.A x) (hc1 : ∀ x k, 1 ≤ c x k)
    (hc : ∀ x k l, Φ.w x l ≤ c x k * Ψ.w (t x k) l) {K : ℝ}
    (hK : ∀ x (S : Finset κ), ∑ k ∈ S, pairNorm (Φ.A x) (a x k, a' x k) * c x k ^ (J + 1) ≤ K) :
    UM Φ J fun x ζ => (PCMMassGap.ksM (a x) fun k => (F (t x k) ζ).1,
      PCMMassGap.ksM (a' x) fun k => (F (t x k) ζ).2) := fun k => by
  refine ((hF k).ksum' t a a' c hA hc1 hc hK).congr fun x ζ => ?_
  simp only [matCoord_ksM]

lemma fsum {κ : Type} [Fintype κ]
    {F : κ → X → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ j, UM Φ J (F j)) : UM Φ J fun x ζ => (∑ j, (F j x ζ).1, ∑ j, (F j x ζ).2) := fun k => by
  have hs : ∀ (S : Finset κ) (W : κ → Matrix (Fin N) (Fin N) ℂ),
      matCoord (∑ j ∈ S, W j) k = ∑ j ∈ S, matCoord (W j) k := fun S W => by
    classical
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; unfold matCoord; split_ifs <;> simp
    | insert j S hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, matCoord_add, ih]
  refine (UT.fsum fun j => h j k).congr fun x ζ => ?_
  ext <;> simp only [Prod.fst_sum, Prod.snd_sum, hs]

end UM

/-! ### 2. The index set -/

/-- All coefficients of two sets of lists are bounded by `β` in the pair norm. -/
structure PairCap {M : PCMGroupRep} {σ : ℝ} (A β : ℝ) (l l' : CanonLists M σ) : Prop where
  P4 : ∀ S, ∑ p ∈ S, pairNorm A (l.P4.coeff p, l'.P4.coeff p) * pathWeight σ (pathParam p.2) ≤ β
  I2 : ∀ S, ∑ p ∈ S, pairNorm A (l.I2.coeff p, l'.I2.coeff p) * quadPacketWeight σ p ≤ β
  P5 : ∀ S, ∑ p ∈ S, pairNorm A (l.P5.coeff p, l'.P5.coeff p) * pathWeight σ (pathParam p.2) ≤ β
  I3 : ∀ S, ∑ p ∈ S, pairNorm A (l.I3.coeff p, l'.I3.coeff p) * pathWeight σ (pathParam p.2) ≤ β
  P6 : ∀ S, ∑ p ∈ S, pairNorm A (l.P6.coeff p, l'.P6.coeff p) * pathWeight σ (pathParam p.2) ≤ β
  I4 : ∀ S, ∑ p ∈ S, pairNorm A (l.I4.coeff p, l'.I4.coeff p) * pathWeight σ (pathParam p.2) ≤ β
  J2 : ∀ S, ∑ p ∈ S, pairNorm A (l.J2.coeff p, l'.J2.coeff p) * quadPacketWeight σ p ≤ β

/-- A depth, a pair parameter and two consecutive sets of lists. -/
structure DI (M : PCMGroupRep) (L : ℕ) (σ β : ℝ) where
  h : ℕ
  A : ℝ
  hA : 0 ≤ A
  hist : A ^ 2 * (L : ℝ) ^ (-(h : ℤ)) ≤ 1
  l : CanonLists M σ
  l' : CanonLists M σ
  cap : PairCap A β l l'

lemma DI.hist1 {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ β : ℝ} (s : DI M L σ β) :
    s.A * (L : ℝ) ^ (-(s.h : ℤ)) ≤ 1 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hz : 0 ≤ (L : ℝ) ^ (-(s.h : ℤ)) := by positivity
  have hz1 : (L : ℝ) ^ (-(s.h : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  rcases le_total s.A 1 with h | h
  · exact mul_le_one₀ h hz hz1
  · exact (mul_le_mul_of_nonneg_right (by nlinarith) hz).trans s.hist

lemma DI.hist2 {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ β : ℝ} (s : DI M L σ β) :
    s.A * (L : ℝ) ^ (-((s.h + 1 : ℕ) : ℤ)) ≤ 1 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  refine le_trans (mul_le_mul_of_nonneg_left ?_ s.hA) s.hist1
  exact zpow_le_zpow_right₀ hL1 (by push_cast; omega)

/-- The frame of functions that are anchored at the fine sites `pos y`. -/
noncomputable def frm (M : PCMGroupRep) (L : ℕ) (σ β : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {Y : Type}
    (pos : Y → LatticeSite) : Frame (DI M L σ β × Y) (Leg M.dim) where
  A x := x.1.A
  w x := lwt L τ (pos x.2)
  hA x := x.1.hA
  hw x l := one_le_lwt L hτ _ l

/-! ### 3. Isometries -/

lemma latDist_squareAct (κ : ℤ) (g : Fin 8) (x y : LatticeSite) :
    latDist (squareAct κ g x) (squareAct κ g y) = latDist x y := by
  unfold latDist
  have e : ∀ a b c : ℤ, |c - a - (c - b)| = |a - b| := fun a b c => by
    rw [show c - a - (c - b) = -(a - b) by ring, abs_neg]
  fin_cases g <;> simp [squareAct, add_comm, abs_sub_comm]

lemma latDist_tC (g : Fin 8) (x y : LatticeSite) : latDist (tC g x) (tC g y) = latDist x y :=
  latDist_squareAct 0 g x y

lemma latDist_tF (L : ℕ) (g : Fin 8) (x y : LatticeSite) : latDist (tF L g x) (tF L g y) = latDist x y :=
  latDist_squareAct _ g x y

lemma latDist_blk_le {L : ℕ} [NeZero L] (x : LatticeSite) : latDist x (latScale L (blk L x)) ≤ 2 * L := by
  have hL : (0 : ℤ) < L := by exact_mod_cast NeZero.pos L
  have key : ∀ a : ℤ, |a - L * (a / L)| ≤ L := fun a => by
    have h1 := Int.emod_nonneg a hL.ne'
    have h2 := Int.emod_lt_of_pos a hL
    have h3 := Int.emod_add_mul_ediv a L
    rw [show a - L * (a / L) = a % L by linarith, abs_of_nonneg h1]; exact h2.le
  have h1 := key x.1
  have h2 := key x.2
  unfold latDist latScale blk coarseOfFine
  simp only
  exact_mod_cast (by omega : |x.1 - ↑L * (x.1 / ↑L)| + |x.2 - ↑L * (x.2 / ↑L)| ≤ 2 * (L : ℤ))

lemma latDist_bSite_le {L : ℕ} (Y : LatticeSite) (p : Fin L × Fin L) :
    latDist (latScale L Y) (bSite L Y p) ≤ 2 * L := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  unfold latDist bSite latAdd latScale
  simp only [sub_add_cancel_left, abs_neg, Nat.abs_cast]
  exact_mod_cast (by omega : p.1.val + p.2.val ≤ 2 * L)

lemma latDist_tF_coarse {L : ℕ} (g : Fin 8) (x Z : LatticeSite) :
    latDist (tF L g x) (latScale L (tC g Z)) ≤ latDist x (latScale L Z) + 2 * L := by
  have h1 : tF L g (latScale L Z) = latAdd (tF L g 0) (latScale L (tC g Z)) := by
    rw [← tF_add]; congr 1; simp [latAdd]
  have h2 := latDist_triangle_oc (tF L g x) (tF L g (latScale L Z)) (latScale L (tC g Z))
  rw [latDist_tF, h1] at h2
  refine h2.trans (add_le_add le_rfl ?_)
  have h3 : latDist (latAdd (tF L g 0) (latScale L (tC g Z))) (latScale L (tC g Z)) =
      latDist (tF L g 0) 0 := by
    have := latDist_add_oc (tF L g 0) 0 (latScale L (tC g Z))
    rwa [show latAdd 0 (latScale L (tC g Z)) = latScale L (tC g Z) by simp [latAdd]] at this
  rw [h3]
  have h4 : ((L - 1 : ℕ) : ℤ) ≤ L := by omega
  have h5 : (0 : ℤ) ≤ ((L - 1 : ℕ) : ℤ) := Int.natCast_nonneg _
  unfold latDist tF
  fin_cases g <;> simp [squareAct] <;> norm_cast <;> omega

/-- Change of the weight between two sites. -/
lemma lwt_move {d L : ℕ} {τ D : ℝ} (hτ : 0 ≤ τ) {p q : LatticeSite} (h : latDist p q / L ≤ D)
    (l : Leg d) : lwt L τ p l ≤ Real.exp (τ * D) * lwt L τ q l :=
  (lwt_le_mul L hτ p q l).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hτ)) (lwt_pos L τ q l).le)

end PCMMassGap
