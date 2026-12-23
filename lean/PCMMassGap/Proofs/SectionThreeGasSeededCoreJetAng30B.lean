-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededCoreJetRows30B
import Mathlib

/-!
# Section 3, families with seeds: the squares and the lists of the core along moved output spins

The affine squares and the stationary squares near the pattern are polynomials of affine rows and of angles. The list terms read
fixed spins only.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology Matrix.Norms.Frobenius
open MeasureTheory Classical

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- The predicted angle vanishes on the frozen sites, and the frozen angle vanishes elsewhere. So their sum is the angle without
field. -/
lemma seej_ang_zero {Pt : Finset (Seed m 𝒟.L)} (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (x : TorusSite (m * 𝒟.L))
    (a : Fin M.dim) : 𝒟.holeAngle m Pt V u x a + 𝒟.mean m Pt V u x a = 𝒟.ang m Pt V u 0 x a := by
  by_cases hx : x ∈ 𝒟.hole m Pt
  · have h1 : 𝒟.mean m Pt V u x a = 0 := by
      unfold GasData.mean
      rw [neg_eq_zero]
      refine Finset.sum_eq_zero fun y _ => ?_
      have h2 : 𝒟.winCov m Pt x y = 0 := by
        by_contra h3
        exact (exa_winCov_supp 𝒟 m h3).2.1 hx
      rw [h2, zero_mul]
    rw [h1, add_zero, GasData.spin_ang_zero_hole 𝒟 m V u hx]
  · have h1 : 𝒟.holeAngle m Pt V u x a = 0 := by
      unfold GasData.holeAngle; rw [ite_eq_right hx]
    rw [h1, zero_add, GasData.spin_ang_zero_ext 𝒟 m V u hx]

lemma seej_stat {Pt : Finset (Seed m 𝒟.L)} (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (i : GasData.Row m 𝒟.L)
    (a : Fin M.dim) : 𝒟.statRow m Pt V u i a =
      if 𝒟.selRow m Pt i then 𝒟.affRow m V i a + 𝒟.linRow m (𝒟.ang m Pt V u 0) i a else 0 := by
  unfold GasData.statRow
  refine seej_if ?_
  rw [exa_linRow_eq, exa_linRow_eq, exa_linRow_eq, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [← mul_add, seej_ang_zero]

/-- Smaller sets have fewer elements. -/
lemma seej_card_filter {ι : Type*} [Fintype ι] {P Q : ι → Prop} (h : ∀ i, P i → Q i) {c : ℝ}
    (hc : ((Finset.univ.filter Q).card : ℝ) ≤ c) : ((Finset.univ.filter P).card : ℝ) ≤ c :=
  le_trans (Nat.cast_le.mpr (Finset.card_le_card fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, h i (Finset.mem_filter.mp hi).2⟩)) hc

/-- The affine squares in terms of rows. -/
lemma seej_selected_eq {Pt : Finset (Seed m 𝒟.L)} (V : TorusConfig M m) (ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) :
    𝒟.model.selectedSquares m 𝒟.R V ξ Pt Pt =
      (∑ f : FineRow m 𝒟.L, if (∃ s ∈ Pt, SeedWithin m 𝒟.L (5 * 𝒟.R) {fineTurn m 𝒟.L f.1 f.2.2} s) ∧
          ∀ s ∈ Pt, ¬SeedWithin m 𝒟.L (5 / 2 * 𝒟.R) {fineTurn m 𝒟.L f.1 f.2.2} s then
        (∑ a, (𝒟.affRow m V (.inl f) a + 𝒟.linRow m ξ (.inl f) a) ^ 2) / 2 else 0) +
      ∑ o : ObsRow m, if (∃ s ∈ Pt, SeedWithin m 𝒟.L (5 * 𝒟.R) (blockSites m 𝒟.L (coarseTurn m o.1 o.2)) s) ∧
          ∀ s ∈ Pt, ¬SeedWithin m 𝒟.L (5 / 2 * 𝒟.R) (blockSites m 𝒟.L (coarseTurn m o.1 o.2)) s then
        (∑ a, (𝒟.affRow m V (.inr o) a + 𝒟.linRow m ξ (.inr o) a) ^ 2) / 2 else 0 := by
  unfold StepModel.selectedSquares
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun f _ => ?_) (Finset.sum_congr rfl fun o _ => ?_)
  · refine seej_if (congrArg (· / 2) (Finset.sum_congr rfl fun a _ => ?_))
    rw [add_comm]; rfl
  · refine seej_if (congrArg (· / 2) (Finset.sum_congr rfl fun a _ => ?_))
    rw [add_comm]; rfl

/-- A row near the pattern has its whole cell near the pattern. -/
lemma seej_cell (sc : exa_Scales 𝒟) {Pt : Finset (Seed m 𝒟.L)} {k : ℕ} {i : GasData.Row m 𝒟.L}
    (h : 𝒟.near m Pt (k : ℝ) (GasData.rowCell i)) : ∀ z ∈ GasData.rowCell i, SeejNear 𝒟 m Pt (k + 1) z := by
  obtain ⟨x, hx, h1⟩ := seej_exists h
  intro z hz
  rcases i with f | o
  · rw [Finset.mem_singleton.mp hz, ← Finset.mem_singleton.mp hx]
    exact seej_mono (Nat.le_succ k) h1
  · refine seej_same sc h1 ?_
    rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hz).2]

namespace SeejCtx

variable {Λ : ℝ} {Pt : Finset (Seed m 𝒟.L)} {X : Finset (TorusSite m)} {V : TorusConfig M m} {r : ℕ}
  {v : Fin r → TorusSite m → Fin M.dim → ℝ} {u : TorusConfig M (m * 𝒟.L)} {q : (Fin r → ℝ) → TorusConfig M (m * 𝒟.L)}
  (C : SeejCtx 𝒟 m Λ Pt X V v u q)
include C

/-- Linear parts of rows. -/
lemma lin {n k : ℕ} (hk : k ≤ 22) {ξ : (Fin r → ℝ) → TorusSite (m * 𝒟.L) → Fin M.dim → ℝ}
    (hξ : ∀ x, SeejNear 𝒟 m Pt 23 x → SeejTame Λ n fun θ => ξ θ x) {i : GasData.Row m 𝒟.L}
    (hi : ∀ z ∈ GasData.rowCell i, SeejNear 𝒟 m Pt k z) (a : Fin M.dim) :
    SeejTame Λ (n + 2) fun θ => 𝒟.linRow m (ξ θ) i a := by
  have h1 := SeejTame.sum_weight (k := 2) C.one Finset.univ (fun x => 𝒟.rowMat m i x) (by
    refine (GasData.spin_rowMat_row (𝒟 := 𝒟) (m := m) C.sc.L_ge i).trans ?_
    have h2 := C.op; have h3 := C.two; have h4 := (opC_pos 𝒟.fam).le
    nlinarith) (f := fun x θ => ξ θ x a) (n := n) fun x _ hx => by
      obtain ⟨z, hz, hd⟩ := see_rowMat_fine m C.sc.L_ge hx
      have h3 : SeejNear 𝒟 m Pt (k + 1) x := seej_step1 (hi z hz) (by have := C.sc.kr'; omega)
      exact (hξ x (seej_mono (by omega) h3)).apply a
  refine h1.congr (Filter.Eventually.of_forall fun θ => ?_)
  simp only [smul_eq_mul]
  rw [exa_linRow_eq]

variable (hdim : (M.dim : ℝ) ≤ Λ) (haff : ∀ i : GasData.Row m 𝒟.L, (∀ z ∈ GasData.rowCell i, SeejNear 𝒟 m Pt 9 z) →
    SeejTame Λ 1 fun θ : Fin r → ℝ => 𝒟.affRow m (moveCfg M 𝒟.T v θ V) i)
  {ξ : (Fin r → ℝ) → TorusSite (m * 𝒟.L) → Fin M.dim → ℝ}
  (hξ : ∀ x, SeejNear 𝒟 m Pt 23 x → SeejTame Λ 1 fun θ => ξ θ x)
include hdim haff hξ

/-- Squares of the affine rows. -/
lemma square {i : GasData.Row m 𝒟.L} (hi : ∀ z ∈ GasData.rowCell i, SeejNear 𝒟 m Pt 9 z) :
    SeejTame Λ 10 fun θ : Fin r → ℝ =>
      ∑ a, (𝒟.affRow m (moveCfg M 𝒟.T v θ V) i a + 𝒟.linRow m (ξ θ) i a) ^ 2 := by
  have h1 := SeejTame.sum_card (k := 1) C.one (Finset.univ : Finset (Fin M.dim)) (by simpa using hdim)
    (f := fun a θ => (𝒟.affRow m (moveCfg M 𝒟.T v θ V) i a + 𝒟.linRow m (ξ θ) i a) ^ 2) fun a _ =>
      SeejTame.sq C.two (SeejTame.add C.two (((haff i hi).apply a).mono C.one (by norm_num : 1 ≤ 1 + 2))
        (C.lin (by norm_num) hξ hi a))
  exact h1.mono C.one (by norm_num)

/-- Sums of affine squares over rows near the pattern. -/
lemma squares {ι : Type*} [Fintype ι] (row : ι → GasData.Row m 𝒟.L) (P : ι → Prop)
    (hP : ∀ j, P j → 𝒟.near m Pt ((5 : ℕ) : ℝ) (GasData.rowCell (row j)))
    (hcard : ((Finset.univ.filter P).card : ℝ) ≤ Λ ^ 1) :
    SeejTame Λ 11 fun θ : Fin r → ℝ => ∑ j, if P j then
      (∑ a, (𝒟.affRow m (moveCfg M 𝒟.T v θ V) (row j) a + 𝒟.linRow m (ξ θ) (row j) a) ^ 2) / 2 else 0 :=
  SeejTame.sum_ite (n := 10) (k := 1) C.one P hcard
    (f := fun j θ => (∑ a, (𝒟.affRow m (moveCfg M 𝒟.T v θ V) (row j) a + 𝒟.linRow m (ξ θ) (row j) a) ^ 2) / 2) fun j hj =>
      C.half (C.square hdim haff hξ fun z hz => seej_mono (by norm_num) (seej_cell C.sc (hP j hj) z hz))

/-- **The affine squares.** -/
theorem selected :
    SeejTame Λ 12 fun θ : Fin r → ℝ => 𝒟.model.selectedSquares m 𝒟.R (moveCfg M 𝒟.T v θ V) (ξ θ) Pt Pt := by
  have hR : (0 : ℝ) ≤ 𝒟.R := Nat.cast_nonneg _
  have hρ0 : 0 ≤ 5 * (𝒟.R : ℝ) := by positivity
  have hρ : 5 * (𝒟.R : ℝ) ≤ 24 * 𝒟.R := by linarith
  have h1 := C.squares hdim haff hξ (fun f : FineRow m 𝒟.L => .inl f)
    (fun f => (∃ s ∈ Pt, SeedWithin m 𝒟.L (5 * 𝒟.R) {fineTurn m 𝒟.L f.1 f.2.2} s) ∧
      ∀ s ∈ Pt, ¬SeedWithin m 𝒟.L (5 / 2 * 𝒟.R) {fineTurn m 𝒟.L f.1 f.2.2} s) (fun f hf => near5 hf.1)
    (seej_card_filter (Q := fun f : FineRow m 𝒟.L => NearC Pt (5 * (𝒟.R : ℝ)) (fineTurn m 𝒟.L f.1 f.2.2)) (fun f hf => hf.1)
      ((card_fineRow_near_le (Cp := Pt) hρ0).trans (C.card_le hρ0 hρ le_rfl)))
  have h2 := C.squares hdim haff hξ (fun o : ObsRow m => .inr o)
    (fun o => (∃ s ∈ Pt, SeedWithin m 𝒟.L (5 * 𝒟.R) (blockSites m 𝒟.L (coarseTurn m o.1 o.2)) s) ∧
      ∀ s ∈ Pt, ¬SeedWithin m 𝒟.L (5 / 2 * 𝒟.R) (blockSites m 𝒟.L (coarseTurn m o.1 o.2)) s) (fun o ho => near5 ho.1)
    (seej_card_filter (Q := fun o : ObsRow m => NearB Pt (5 * (𝒟.R : ℝ)) (coarseTurn m o.1 o.2)) (fun o ho => ho.1)
      ((card_obsRow_near_le (Cp := Pt) hρ0).trans (C.card_le hρ0 hρ (by norm_num))))
  refine (SeejTame.add C.two h1 h2).congr (Filter.Eventually.of_forall fun θ => ?_)
  simp only [seej_selected_eq]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun f _ => seej_if rfl) (Finset.sum_congr rfl fun o _ => seej_if rfl)

omit hξ in
/-- **The stationary squares.** -/
theorem stationary (hang : ∀ x, SeejNear 𝒟 m Pt 23 x → SeejTame Λ 1 fun θ : Fin r → ℝ =>
    𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u 0 x) :
    SeejTame Λ 12 fun θ : Fin r → ℝ => ∑ i : GasData.Row m 𝒟.L, if 𝒟.near m Pt 8 (GasData.rowCell i) then
      ∑ a, 𝒟.statRow m Pt (moveCfg M 𝒟.T v θ V) u i a ^ 2 else 0 := by
  have hR : (0 : ℝ) ≤ 𝒟.R := Nat.cast_nonneg _
  have hρ0 : 0 ≤ 8 * (𝒟.R : ℝ) := by positivity
  have hρ : 8 * (𝒟.R : ℝ) ≤ 24 * 𝒟.R := by linarith
  have hterm : ∀ i : GasData.Row m 𝒟.L, 𝒟.near m Pt 8 (GasData.rowCell i) →
      SeejTame Λ 10 fun θ : Fin r → ℝ => ∑ a, 𝒟.statRow m Pt (moveCfg M 𝒟.T v θ V) u i a ^ 2 := by
    intro i hi
    have hi' := seej_cell C.sc (k := 8) (by rw [Nat.cast_ofNat]; exact hi)
    by_cases hs : 𝒟.selRow m Pt i
    · refine (C.square hdim haff hang hi').congr (Filter.Eventually.of_forall fun θ => ?_)
      exact Finset.sum_congr rfl fun a _ => by rw [seej_stat, ite_eq_left hs]
    · refine (SeejTame.const C.pos (0 : ℝ) (by simpa using pow_nonneg C.pos 10)).congr
        (Filter.Eventually.of_forall fun θ => ?_)
      exact Finset.sum_eq_zero fun a _ => by rw [seej_stat, ite_eq_right hs]; norm_num
  have h1 := SeejTame.sum_ite C.one (fun f : FineRow m 𝒟.L => 𝒟.near m Pt 8 (GasData.rowCell (.inl f)))
    ((card_fineRow_near_le (Cp := Pt) hρ0).trans (C.card_le hρ0 hρ le_rfl))
    (f := fun f θ => ∑ a, 𝒟.statRow m Pt (moveCfg M 𝒟.T v θ V) u (.inl f) a ^ 2) fun f hf => hterm _ hf
  have h2 := SeejTame.sum_ite C.one (fun o : ObsRow m => 𝒟.near m Pt 8 (GasData.rowCell (.inr o)))
    ((card_obsRow_near_le (Cp := Pt) hρ0).trans (C.card_le hρ0 hρ (by norm_num)))
    (f := fun o θ => ∑ a, 𝒟.statRow m Pt (moveCfg M 𝒟.T v θ V) u (.inr o) a ^ 2) fun o ho => hterm _ ho
  refine (SeejTame.add C.two h1 h2).congr (Filter.Eventually.of_forall fun θ => ?_)
  exact (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun f _ => seej_if rfl)
    (Finset.sum_congr rfl fun o _ => seej_if rfl))

omit hdim haff hξ in
/-- **The list terms read fixed spins only.** -/
theorem lists_eq : ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), 𝒟.seeLists m Pt (q θ) = 𝒟.seeLists m Pt u := by
  filter_upwards [C.fix] with θ hθ
  unfold GasData.seeLists
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : 𝒟.near m Pt 14 {x}
  swap
  · rw [ite_eq_right hx, ite_eq_right hx]
  rw [ite_eq_left hx, ite_eq_left hx]
  have hx' : SeejNear 𝒟 m Pt 14 x := by unfold SeejNear; rw [Nat.cast_ofNat]; exact hx
  have h1 : ∀ z, latDistNat z (0, 0) ≤ 8 * 𝒟.R → anchoredCfg (q θ) x z = anchoredCfg u x z := fun z hz =>
    hθ 22 _ (by norm_num) (seej_step1 (l := 8) hx' ((exa_Sim.exa_near_shift x z).trans hz))
  have h2 : ballMask M 𝒟.t 𝒟.R (anchoredCfg (q θ) x) = ballMask M 𝒟.t 𝒟.R (anchoredCfg u x) := by
    funext w
    unfold ballMask
    refine propext (and_congr_right fun hw => exa_goodOn_congr fun z hz => h1 z ?_)
    have h3 := exa_mem_ball.1 hz
    have h4 : ⌈w⌉₊ ≤ 𝒟.R := Nat.ceil_le.2 hw
    unfold listMaskRad at h3
    omega
  rw [h2]
  exact exa_listsAt_congr 𝒟.T (by have := seej_LR C.sc; have := C.sc.L_ge; omega) (fun z hz => h1 z (by omega)) 𝒟.lists 𝒟.b
    fun w hw => hw.1

end SeejCtx

end PCMMassGap
