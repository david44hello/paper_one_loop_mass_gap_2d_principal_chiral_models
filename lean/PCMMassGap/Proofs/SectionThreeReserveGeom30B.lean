-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeReserveDirect30B
public import PCMMassGap.Proofs.BlockMeanReserveAndHistory30B
public import PCMMassGap.Proofs.RawHessianAndPrimaryPattern30B
import PCMMassGap.Proofs.ConcreteCellHigherDerivs29
import Mathlib

/-!
# Section 3, the core reserve: norms, turns and blocks

* `fnorm`: the Frobenius norm, with the triangle inequality and the Cauchy-Schwarz inequality.
* `bondTurn`: the image of a bond of the torus under one of the eight turns.
* `blockOf_turn`: a turn of the fine torus maps blocks to blocks.
* Distances between sites, blocks and turned sites.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

set_option linter.unusedSectionVars false

/-! ### 1. The Frobenius norm -/

section FNorm

variable {N : ℕ}

/-- Frobenius norm of a matrix. -/
noncomputable def fnorm (A : Matrix (Fin N) (Fin N) ℂ) : ℝ := Real.sqrt (frobNormSq A)

lemma fnorm_nonneg (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ fnorm A := Real.sqrt_nonneg _

lemma fnorm_sq (A : Matrix (Fin N) (Fin N) ℂ) : fnorm A ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg_def A)

lemma fnorm_zero : fnorm (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  simp [fnorm, frobNormSq, frobInner]

lemma fnorm_add_le (A B : Matrix (Fin N) (Fin N) ℂ) : fnorm (A + B) ≤ fnorm A + fnorm B :=
  frobNorm_add_le A B

lemma fnorm_smul (c : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) : fnorm ((c : ℂ) • A) = |c| * fnorm A :=
  frobNorm_real_smul c A

lemma fnorm_neg (A : Matrix (Fin N) (Fin N) ℂ) : fnorm (-A) = fnorm A := by
  have := fnorm_smul (-1) A
  simpa using this

lemma fnorm_sub_le (A B : Matrix (Fin N) (Fin N) ℂ) : fnorm (A - B) ≤ fnorm A + fnorm B := by
  rw [sub_eq_add_neg, ← fnorm_neg B]; exact fnorm_add_le _ _

lemma fnorm_sub_comm (A B : Matrix (Fin N) (Fin N) ℂ) : fnorm (A - B) = fnorm (B - A) := by
  rw [← fnorm_neg, neg_sub]

lemma fnorm_sum_le {ι : Type*} (s : Finset ι) (F : ι → Matrix (Fin N) (Fin N) ℂ) :
    fnorm (∑ i ∈ s, F i) ≤ ∑ i ∈ s, fnorm (F i) :=
  frobNorm_sum_le s F

/-- Norm of a combination with real coefficients. -/
lemma fnorm_sum_smul_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) (F : ι → Matrix (Fin N) (Fin N) ℂ) :
    fnorm (∑ i ∈ s, (c i : ℂ) • F i) ≤ ∑ i ∈ s, |c i| * fnorm (F i) :=
  (fnorm_sum_le s _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => fnorm_smul _ _))

lemma abs_frobInner_le (A B : Matrix (Fin N) (Fin N) ℂ) : |frobInner A B| ≤ fnorm A * fnorm B :=
  abs_frobInner_le_sqrt_mul A B

lemma frobInner_self_eq (A : Matrix (Fin N) (Fin N) ℂ) : frobInner A A = fnorm A ^ 2 := (fnorm_sq A).symm

lemma fnorm_le_of_sq_le {A : Matrix (Fin N) (Fin N) ℂ} {c : ℝ} (hc : 0 ≤ c) (h : frobNormSq A ≤ c ^ 2) :
    fnorm A ≤ c := Real.sqrt_le_iff.mpr ⟨hc, h⟩

end FNorm

lemma fnorm_rho (M : PCMGroupRep) (g : M.G) : fnorm (M.ρ g) = Real.sqrt M.repDim := by
  unfold fnorm; rw [frobNormSq_rho_eq_repDim]

lemma fnorm_rho_sub (M : PCMGroupRep) (u v : M.G) : fnorm (M.ρ u - M.ρ v) = M.chordDist u v := rfl

/-! ### 2. Turns -/

/-- A turn about any point is additive up to the turn about the origin. -/
lemma squareAct_add {A : Type*} [AddCommGroup A] (κ : A) (g : Fin 8) (x y : A × A) :
    squareAct κ g (x + y) = squareAct κ g x + squareAct 0 g y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  fin_cases g <;> simp [squareAct] <;> abel_nf <;> simp

lemma zmodDist_reflect {n : ℕ} (κ a b : ZMod n) : zmodDist n (κ - a) (κ - b) = zmodDist n a b := by
  unfold zmodDist
  rw [show κ - a - (κ - b) = b - a by ring, show κ - b - (κ - a) = a - b by ring, min_comm]

lemma torusSiteDist_squareAct {n : ℕ} (κ : ZMod n) (g : Fin 8) (x y : TorusSite n) :
    torusSiteDist n (squareAct κ g x) (squareAct κ g y) = torusSiteDist n x y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  fin_cases g <;> simp only [squareAct, torusSiteDist, zmodDist_reflect] <;>
    exact Nat.add_comm _ _

lemma torusL1Dist_eq_cast (n : ℕ) (x y : TorusSite n) : torusL1Dist n x y = (torusSiteDist n x y : ℝ) := by
  unfold torusL1Dist torusSiteDist; push_cast; rfl

lemma torusL1Dist_squareAct {n : ℕ} (κ : ZMod n) (g : Fin 8) (x y : TorusSite n) :
    torusL1Dist n (squareAct κ g x) (squareAct κ g y) = torusL1Dist n x y := by
  rw [torusL1Dist_eq_cast, torusL1Dist_eq_cast, torusSiteDist_squareAct]

lemma torusL1Dist_tri (n : ℕ) [NeZero n] (x y z : TorusSite n) :
    torusL1Dist n x z ≤ torusL1Dist n x y + torusL1Dist n y z := by
  simp only [torusL1Dist_eq_cast]; exact_mod_cast torusSiteDist_triangle n x y z

/-- Unit step along a bond. -/
def bondStep (n : ℕ) (b : Bool) : TorusSite n := if b then stepY n else stepX n

lemma bondEnd2_eq {n : ℕ} (e : TorusBond n) : bondEnd2 e = e.1 + bondStep n e.2 := rfl

lemma torusBondChord_eq (M : PCMGroupRep) (n : ℕ) [NeZero n] (V : TorusConfig M n) (e : TorusBond n) :
    torusBondChord M n V e = M.chordDist (V e.1) (V (e.1 + bondStep n e.2)) := rfl

lemma torusL1Dist_step (n : ℕ) [NeZero n] (x : TorusSite n) (b : Bool) :
    torusL1Dist n x (x + bondStep n b) ≤ 1 := by
  rw [torusL1Dist_eq_cast]; exact_mod_cast torusSiteDist_bondEnds_le_one n (x, b)

/-- The turns that exchange the two axes. -/
def turnSwap (g : Fin 8) : Bool := (![false, true, false, true, false, true, false, true] : Fin 8 → Bool) g

/-- `true` if the turn reverses the axis `b`. -/
def turnNeg (g : Fin 8) (b : Bool) : Bool :=
  (![fun _ => false, fun b => b, fun _ => true, fun b => !b, fun b => b, fun _ => false, fun b => !b,
    fun _ => true] : Fin 8 → Bool → Bool) g b

/-- Image of a bond under a turn, with its standard orientation. -/
def bondTurn {n : ℕ} (κ : ZMod n) (g : Fin 8) (e : TorusBond n) : TorusBond n :=
  (if turnNeg g e.2 then squareAct κ g (e.1 + bondStep n e.2) else squareAct κ g e.1, xor e.2 (turnSwap g))

lemma squareAct_step {n : ℕ} (g : Fin 8) (b : Bool) :
    squareAct (0 : ZMod n) g (bondStep n b) =
      if turnNeg g b then -bondStep n (xor b (turnSwap g)) else bondStep n (xor b (turnSwap g)) := by
  fin_cases g <;> cases b <;>
    simp [squareAct, bondStep, stepX, stepY, turnNeg, turnSwap]

lemma bondTurn_zero {n : ℕ} (κ : ZMod n) (e : TorusBond n) : bondTurn κ 0 e = e := by
  rcases e with ⟨x, b⟩
  simp [bondTurn, turnNeg, turnSwap, squareAct]

lemma bondTurn_injective {n : ℕ} (κ : ZMod n) (g : Fin 8) :
    Function.Injective (bondTurn (n := n) κ g) := by
  rintro ⟨x, b⟩ ⟨y, c⟩ h
  have h2 : xor b (turnSwap g) = xor c (turnSwap g) := congrArg Prod.snd h
  have hbc : b = c := by
    cases b <;> cases c <;> cases hs : turnSwap g <;> simp_all
  subst hbc
  have h1 := congrArg Prod.fst h
  simp only [bondTurn] at h1
  split_ifs at h1
  · have := squareAct_injective κ g h1
    rw [add_right_cancel this]
  · rw [squareAct_injective κ g h1]

/-- The two ends of a turned bond. -/
lemma bondTurn_chord (M : PCMGroupRep) (n : ℕ) [NeZero n] (κ : ZMod n) (g : Fin 8) (q : TorusConfig M n)
    (e : TorusBond n) :
    torusBondChord M n q (bondTurn κ g e) =
      M.chordDist (q (squareAct κ g e.1)) (q (squareAct κ g (e.1 + bondStep n e.2))) := by
  rw [torusBondChord_eq]
  have h := squareAct_add κ g e.1 (bondStep n e.2)
  rw [squareAct_step] at h
  unfold bondTurn
  split_ifs at h ⊢ with hn
  · rw [chordDist_symm_def]
    congr 2
    rw [h, neg_add_cancel_right]
  · rw [h]

lemma bondTurn_dist (n : ℕ) [NeZero n] (κ : ZMod n) (g : Fin 8) (e : TorusBond n) :
    torusL1Dist n (squareAct κ g e.1) (bondTurn κ g e).1 ≤ 1 := by
  unfold bondTurn
  split_ifs
  · rw [torusL1Dist_squareAct]; exact torusL1Dist_step n _ _
  · rw [torusL1Dist_self]; norm_num

/-! ### 3. Blocks -/

/-- The site with offset `p` in the block over `Y`. -/
def blockPt (m L : ℕ) (Y : TorusSite m) (p : Fin L × Fin L) : TorusSite (m * L) :=
  (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)), ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L)))

/-- Action of a turn on the offsets inside a block. -/
def blockOffFun {L : ℕ} : Fin 8 → Fin L × Fin L → Fin L × Fin L
  | ⟨0, _⟩, p => (p.1, p.2)
  | ⟨1, _⟩, p => (Fin.rev p.2, p.1)
  | ⟨2, _⟩, p => (Fin.rev p.1, Fin.rev p.2)
  | ⟨3, _⟩, p => (p.2, Fin.rev p.1)
  | ⟨4, _⟩, p => (p.1, Fin.rev p.2)
  | ⟨5, _⟩, p => (p.2, p.1)
  | ⟨6, _⟩, p => (Fin.rev p.1, p.2)
  | ⟨7, _⟩, p => (Fin.rev p.2, Fin.rev p.1)

lemma blockOffFun_bijective {L : ℕ} (g : Fin 8) :
    Function.Bijective (blockOffFun g : Fin L × Fin L → Fin L × Fin L) := by
  refine Finite.injective_iff_bijective.mp ?_
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  fin_cases g <;> simp only [blockOffFun, Prod.mk.injEq, Fin.rev_inj] at h ⊢ <;> tauto

lemma smoothL5BumpWeight_turn (L : ℕ) (g : Fin 8) (p : Fin L × Fin L) :
    smoothL5BumpWeight L (blockOffFun g p) = smoothL5BumpWeight L p := by
  have hswap : ∀ q : Fin L × Fin L, smoothL5BumpWeight L (q.2, q.1) = smoothL5BumpWeight L q :=
    fun q => by unfold smoothL5BumpWeight; ring
  have h1 : ∀ q : Fin L × Fin L, smoothL5BumpWeight L (Fin.rev q.1, q.2) = smoothL5BumpWeight L q :=
    fun q => (smoothL5BumpWeight_rev L q).1
  have h2 : ∀ q : Fin L × Fin L, smoothL5BumpWeight L (q.1, Fin.rev q.2) = smoothL5BumpWeight L q :=
    fun q => (smoothL5BumpWeight_rev L q).2
  fin_cases g
  · rfl
  · exact (h1 (p.2, p.1)).trans (hswap p)
  · exact (h1 (p.1, Fin.rev p.2)).trans (h2 p)
  · exact (h2 (p.2, p.1)).trans (hswap p)
  · exact h2 p
  · exact hswap p
  · exact h1 p
  · exact (h1 (p.2, Fin.rev p.1)).trans ((h2 (p.2, p.1)).trans (hswap p))

lemma natCast_val_le (n a : ℕ) : ((a : ℕ) : ZMod n).val ≤ a := by
  rw [ZMod.val_natCast]; exact Nat.mod_le _ _

section Block

variable {m L : ℕ} [NeZero m] [NeZero L]

lemma block_coord_neg (a : ZMod m) (r : Fin L) :
    (((-a).val * L + (Fin.rev r).val : ℕ) : ZMod (m * L)) =
      ((L - 1 : ℕ) : ZMod (m * L)) - ((a.val * L + r.val : ℕ) : ZMod (m * L)) := by
  rw [eq_sub_iff_add_eq, ← Nat.cast_add]
  have hr : (Fin.rev r).val + r.val = L - 1 := by
    simp only [Fin.val_rev]; have := r.isLt; omega
  rw [ZMod.neg_val]
  split_ifs with ha
  · subst ha
    rw [ZMod.val_zero, zero_mul, zero_add, zero_add, hr]
  · have hlt : a.val < m := a.val_lt
    have h1 : (m - a.val) * L + (Fin.rev r).val + (a.val * L + r.val) = m * L + (L - 1) := by
      rw [← hr, Nat.sub_mul]
      have : a.val * L ≤ m * L := Nat.mul_le_mul_right L hlt.le
      omega
    rw [h1, Nat.cast_add, ZMod.natCast_self, zero_add]

/-- A turn maps the block over `Y` to the block over the turned site. -/
lemma fineTurn_blockPt (g : Fin 8) (Y : TorusSite m) (p : Fin L × Fin L) :
    fineTurn m L g (blockPt m L Y p) = blockPt m L (coarseTurn m g Y) (blockOffFun g p) := by
  rcases Y with ⟨Y1, Y2⟩; rcases p with ⟨p1, p2⟩
  have h1 := block_coord_neg Y1 p1
  have h2 := block_coord_neg Y2 p2
  fin_cases g <;> refine Prod.ext ?_ ?_ <;>
    simp only [fineTurn, coarseTurn, squareAct, blockPt, blockOffFun, zero_sub] <;>
    first
      | rfl
      | exact h1.symm
      | exact h2.symm

lemma blockOf_blockPt (Y : TorusSite m) (p : Fin L × Fin L) :
    blockOfFine m L (blockPt m L Y p) = Y := by
  have hLpos : 0 < L := NeZero.pos L
  have h : ∀ (a : ZMod m) (r : Fin L),
      ((((a.val * L + r.val : ℕ) : ZMod (m * L)).val / L : ℕ) : ZMod m) = a := by
    intro a r
    have hlt : a.val * L + r.val < m * L := by have := a.val_lt; have := r.isLt; nlinarith
    rw [ZMod.val_natCast_of_lt hlt, Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt r.isLt,
      add_zero, ZMod.natCast_zmod_val]
  exact Prod.ext (h Y.1 p.1) (h Y.2 p.2)

lemma exists_blockPt (x : TorusSite (m * L)) : ∃ p, x = blockPt m L (blockOfFine m L x) p := by
  have hLpos : 0 < L := NeZero.pos L
  have h : ∀ a : ZMod (m * L), ∃ r : Fin L,
      a = (((((a.val / L : ℕ) : ZMod m)).val * L + r.val : ℕ) : ZMod (m * L)) := by
    intro a
    refine ⟨⟨a.val % L, Nat.mod_lt _ hLpos⟩, ?_⟩
    have hd : a.val / L < m := (Nat.div_lt_iff_lt_mul hLpos).mpr a.val_lt
    rw [ZMod.val_natCast_of_lt hd]
    change a = ((a.val / L * L + a.val % L : ℕ) : ZMod (m * L))
    rw [Nat.mul_comm (a.val / L), Nat.div_add_mod, ZMod.natCast_zmod_val]
  obtain ⟨r1, h1⟩ := h x.1
  obtain ⟨r2, h2⟩ := h x.2
  exact ⟨(r1, r2), Prod.ext h1 h2⟩

/-- A turn commutes with the map to the blocks. -/
lemma blockOf_turn (g : Fin 8) (x : TorusSite (m * L)) :
    blockOfFine m L (fineTurn m L g x) = coarseTurn m g (blockOfFine m L x) := by
  obtain ⟨p, hp⟩ := exists_blockPt x
  conv_lhs => rw [hp]
  rw [fineTurn_blockPt, blockOf_blockPt]

lemma blockPt_injective (Y : TorusSite m) : Function.Injective (blockPt m L Y) := by
  rintro ⟨p1, p2⟩ ⟨r1, r2⟩ h
  have key : ∀ (a : ZMod m) (r s : Fin L),
      ((a.val * L + r.val : ℕ) : ZMod (m * L)) = ((a.val * L + s.val : ℕ) : ZMod (m * L)) → r = s := by
    intro a r s hrs
    have hlt : ∀ r : Fin L, a.val * L + r.val < m * L := by
      intro r; have := a.val_lt; have := r.isLt; nlinarith
    have := congrArg ZMod.val hrs
    rw [ZMod.val_natCast_of_lt (hlt r), ZMod.val_natCast_of_lt (hlt s)] at this
    exact Fin.ext (by omega)
  exact Prod.ext (key Y.1 p1 r1 (congrArg Prod.fst h)) (key Y.2 p2 r2 (congrArg Prod.snd h))

/-- Two sites of the same block are at distance at most `2 L`. -/
lemma torusL1Dist_blockPt (Y : TorusSite m) (p r : Fin L × Fin L) :
    torusL1Dist (m * L) (blockPt m L Y p) (blockPt m L Y r) ≤ 2 * L := by
  have key : ∀ (a r s : ℕ), r < L → s < L →
      zmodDist (m * L) ((a + r : ℕ) : ZMod (m * L)) ((a + s : ℕ) : ZMod (m * L)) ≤ L := by
    intro a r s hr hs
    unfold zmodDist
    rcases le_total r s with h | h
    · refine (min_le_right _ _).trans ?_
      have : (((a + s : ℕ) : ZMod (m * L)) - ((a + r : ℕ) : ZMod (m * L))) = ((s - r : ℕ) : ZMod (m * L)) := by
        rw [Nat.cast_sub h]; push_cast; ring
      rw [this]
      exact (natCast_val_le _ _).trans (by omega)
    · refine (min_le_left _ _).trans ?_
      have : (((a + r : ℕ) : ZMod (m * L)) - ((a + s : ℕ) : ZMod (m * L))) = ((r - s : ℕ) : ZMod (m * L)) := by
        rw [Nat.cast_sub h]; push_cast; ring
      rw [this]
      exact (natCast_val_le _ _).trans (by omega)
  have h1 := key (Y.1.val * L) p.1.val r.1.val p.1.isLt r.1.isLt
  have h2 := key (Y.2.val * L) p.2.val r.2.val p.2.isLt r.2.isLt
  have h : torusSiteDist (m * L) (blockPt m L Y p) (blockPt m L Y r) ≤ 2 * L := by
    unfold torusSiteDist blockPt
    exact (Nat.add_le_add h1 h2).trans (by omega)
  rw [torusL1Dist_eq_cast]; exact_mod_cast h

lemma blockCorner_eq_pt (Y : TorusSite m) :
    blockCorner m L Y = blockPt m L Y (⟨0, NeZero.pos L⟩, ⟨0, NeZero.pos L⟩) := by
  simp [blockCorner, blockPt]

lemma blockOf_corner (Y : TorusSite m) : blockOfFine m L (blockCorner m L Y) = Y := by
  rw [blockCorner_eq_pt, blockOf_blockPt]

/-- A site is at distance at most `2 L` from the corner of its block. -/
lemma torusL1Dist_corner (x : TorusSite (m * L)) :
    torusL1Dist (m * L) x (blockCorner m L (blockOfFine m L x)) ≤ 2 * L := by
  obtain ⟨p, hp⟩ := exists_blockPt x
  conv_lhs => rw [hp]
  rw [blockOf_blockPt, blockCorner_eq_pt]
  exact torusL1Dist_blockPt _ _ _

lemma torusL1Dist_blockPt_corner (Y : TorusSite m) (p : Fin L × Fin L) :
    torusL1Dist (m * L) (blockPt m L Y p) (blockCorner m L Y) ≤ 2 * L := by
  rw [blockCorner_eq_pt]; exact torusL1Dist_blockPt _ _ _

omit [NeZero L] in
lemma zmodDist_mul_le [NeZero (m * L)] (a b : ZMod m) :
    zmodDist (m * L) ((a.val * L : ℕ) : ZMod (m * L)) ((b.val * L : ℕ) : ZMod (m * L)) ≤
      L * zmodDist m a b := by
  have key : ∀ a b : ZMod m, (((a.val * L : ℕ) : ZMod (m * L)) - ((b.val * L : ℕ) : ZMod (m * L))).val ≤
      L * (a - b).val := by
    intro a b
    have h : ((a.val * L : ℕ) : ZMod (m * L)) - ((b.val * L : ℕ) : ZMod (m * L)) =
        (((a - b).val * L : ℕ) : ZMod (m * L)) := by
      rw [sub_eq_iff_eq_add, ← Nat.cast_add, ← add_mul, ZMod.natCast_eq_natCast_iff,
        Nat.ModEq, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
      congr 1
      have h1 := ZMod.val_add (a - b) b
      rw [sub_add_cancel] at h1
      rw [← h1, Nat.mod_eq_of_lt a.val_lt]
    rw [h, mul_comm L]
    exact natCast_val_le _ _
  unfold zmodDist
  rw [← Nat.mul_min_mul_left]
  exact min_le_min (key a b) (key b a)

/-- Distances between corners are at most `L` times the coarse distance. -/
lemma torusL1Dist_corner_corner (Y Z : TorusSite m) :
    torusL1Dist (m * L) (blockCorner m L Y) (blockCorner m L Z) ≤ L * torusL1Dist m Y Z := by
  have h1 := zmodDist_mul_le (L := L) Y.1 Z.1
  have h2 := zmodDist_mul_le (L := L) Y.2 Z.2
  rw [torusL1Dist_eq_cast, torusL1Dist_eq_cast]
  have h : torusSiteDist (m * L) (blockCorner m L Y) (blockCorner m L Z) ≤ L * torusSiteDist m Y Z := by
    unfold torusSiteDist blockCorner; rw [Nat.mul_add]; exact Nat.add_le_add h1 h2
  exact_mod_cast h

lemma torusL1Dist_coarseTurn (g : Fin 8) (Y Z : TorusSite m) :
    torusL1Dist m (coarseTurn m g Y) (coarseTurn m g Z) = torusL1Dist m Y Z := torusL1Dist_squareAct _ _ _ _

lemma torusL1Dist_fineTurn (g : Fin 8) (x y : TorusSite (m * L)) :
    torusL1Dist (m * L) (fineTurn m L g x) (fineTurn m L g y) = torusL1Dist (m * L) x y :=
  torusL1Dist_squareAct _ _ _ _

/-- The turned corner of a block and the corner of the turned block. -/
lemma torusL1Dist_turn_corner (g : Fin 8) (Y : TorusSite m) :
    torusL1Dist (m * L) (fineTurn m L g (blockCorner m L Y)) (blockCorner m L (coarseTurn m g Y)) ≤
      2 * L := by
  have h := torusL1Dist_corner (m := m) (L := L) (fineTurn m L g (blockCorner m L Y))
  rwa [blockOf_turn, blockOf_corner] at h

end Block

lemma torusL1Dist_projTorus_le {n : ℕ} [NeZero n] (x y : LatticeSite) :
    torusL1Dist n (projTorus n x) (projTorus n y) ≤ latDist x y := by
  have h := torusL1Dist_le_latDist_lift n (projTorus n x) (projTorus n y)
    ((y.1 / (n : ℤ), y.2 / (n : ℤ)) - (x.1 / (n : ℤ), x.2 / (n : ℤ)))
  refine h.trans (le_of_eq ?_)
  have e : ∀ u : LatticeSite, u = latAdd (liftSite (projTorus n u))
      (latScale (n : ℤ) (u.1 / (n : ℤ), u.2 / (n : ℤ))) := fun u =>
    ((torusLatticeEquiv n).apply_symm_apply u).symm
  conv_rhs => rw [e x, e y]
  unfold latDist latAdd latScale
  congr 1
  congr 1 <;> congr 1 <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

end PCMMassGap
