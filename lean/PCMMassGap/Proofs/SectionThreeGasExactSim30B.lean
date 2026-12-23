-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasDefs30B
public import PCMMassGap.Proofs.SectionThreeVacuumSquare30B
public import PCMMassGap.Proofs.SectionThreeCoverTorus30B
import Mathlib

/-!
# Section 3, the gas of one step: local similarities

All exact statements on the atoms are of one kind: a formula at period `m` agrees with the same formula at period
`m'`, if the data that it reads agree along a local similarity of the two tori. The identity gives the
locality of the formulas, and a turn followed by a translation gives the symmetries and the independence of
the period.

* `exa_Scales`: the inequalities between the scales that are used.
* `exa_Sim`: a local similarity, with a depth function `In`. One elementary step of a formula costs one
  unit of depth.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-! ### 1. Transport of sums -/

/-- A sum over a finite type is transported by a map that is injective where the terms do not vanish. -/
@[to_additive exa_sum_tr /-- A sum over a finite type is transported by a map that is injective where the terms
do not vanish. -/]
lemma exa_prod_tr {A A' N : Type*} [Fintype A] [Fintype A'] [CommMonoid N] (p : A → Prop) (π : A → A')
    (f : A → N) (f' : A' → N) (hinj : ∀ a b, p a → p b → π a = π b → a = b)
    (h0 : ∀ a, f a ≠ 1 → p a) (h0' : ∀ a', f' a' ≠ 1 → ∃ a, p a ∧ π a = a')
    (h : ∀ a, p a → f a = f' (π a)) : ∏ a, f a = ∏ a', f' a' := by
  refine Finset.prod_bij_ne_one (fun a _ _ => π a) (fun _ _ _ => Finset.mem_univ _)
    (fun a _ ha b _ hb hab => hinj a b (h0 a ha) (h0 b hb) hab) (fun a' _ ha' => ?_)
    (fun a _ ha => h a (h0 a ha))
  obtain ⟨a, ha, rfl⟩ := h0' a' ha'
  exact ⟨a, Finset.mem_univ _, by rwa [h a ha], rfl⟩

/-! ### 2. Scales -/

/-- One elementary step in coarse units. -/
noncomputable def exa_e {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) : ℕ := 𝒟.R' / 60

/-- The inequalities between the scales of one step that enter the exact statements. -/
structure exa_Scales {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) : Prop where
  L_ge : 6 ≤ 𝒟.L
  range : 4 * 𝒟.L ≤ kernelRange 𝒟.R
  e_pos : 3 ≤ exa_e 𝒟
  step : 40 * 𝒟.R + 2 * 𝒟.L ≤ exa_e 𝒟 * 𝒟.L
  maskC : ∀ k : ℕ, exa_e 𝒟 ≤ k + 1 → 2 * Real.sqrt (M.repDim : ℝ) ≤ 𝒟.t' * Real.exp ((k : ℝ) / maskLen 𝒟.fam)
  maskF : ∀ k : ℕ, 𝒟.R ≤ k → 2 * Real.sqrt (M.repDim : ℝ) ≤ 𝒟.t * Real.exp ((k : ℝ) / maskLen 𝒟.fam)
  t_pos : 0 < 𝒟.t
  t'_pos : 0 < 𝒟.t'

section Scales

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (h𝒟 : exa_Scales 𝒟)
include h𝒟

lemma exa_Scales.budget : 60 * exa_e 𝒟 ≤ 𝒟.R' := by
  unfold exa_e; omega

lemma exa_Scales.kr : kernelRange 𝒟.R ≤ 𝒟.R := Nat.div_le_self _ _

lemma exa_Scales.kr' : 1000 * kernelRange 𝒟.R ≤ 𝒟.R := by unfold kernelRange; omega

lemma exa_Scales.R_ge : 1000 * (4 * 𝒟.L) ≤ 𝒟.R := by
  have := h𝒟.kr'; have := h𝒟.range; omega

end Scales

/-- The coordinate of the block of a site. -/
lemma exa_block_dist {m L : ℕ} [NeZero m] [NeZero L] (x y : TorusSite (m * L)) :
    torusSiteDist m (blockOfFine m L x) (blockOfFine m L y) * L ≤ torusSiteDist (m * L) x y + 2 * L := by
  have hL : 0 < L := NeZero.pos L
  have hm : 0 < m := NeZero.pos m
  have key : ∀ a b : ZMod (m * L), zmodDist m ((a.val / L : ℕ) : ZMod m) ((b.val / L : ℕ) : ZMod m) * L ≤
      zmodDist (m * L) a b + L := by
    intro a b
    obtain ⟨d, hd, hd'⟩ := exists_zmod_lift a b
    have h1 : (b.val : ℤ) ≡ (a.val : ℤ) + d [ZMOD ((m * L : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hd]
    obtain ⟨k, hk⟩ := h1.dvd
    have h2 : (b.val : ℤ) = a.val + d - (m * L : ℕ) * k := by linarith
    set u : ℤ := ((a.val : ℤ) + d) / L with hu
    have h3 : ((b.val / L : ℕ) : ℤ) = u - m * k := by
      push_cast
      rw [h2, hu]
      have : (a.val : ℤ) + d - (m * L : ℕ) * k = (a.val : ℤ) + d + L * (-(m * k)) := by push_cast; ring
      rw [this, Int.add_mul_ediv_left _ _ (by exact_mod_cast hL.ne')]
      ring
    have h4 : ((b.val / L : ℕ) : ZMod m) = ((u : ℤ) : ZMod m) := by
      rw [← Int.cast_natCast (b.val / L), h3]
      simp
    have h5 : ((a.val / L : ℕ) : ZMod m) = (((a.val / L : ℕ) : ℤ) : ZMod m) := (Int.cast_natCast _).symm
    rw [h4, h5]
    have h6 := zmodDist_intCast_le (n := m) 0 ((a.val / L : ℕ) : ℤ) u
    rw [zero_add, zero_add] at h6
    have h7 : (((a.val / L : ℕ) : ℤ) - u).natAbs * L ≤ d.natAbs + L := by
      have hLz : (0 : ℤ) < L := by exact_mod_cast hL
      have e1 := Int.emod_add_mul_ediv (a.val : ℤ) L
      have e2 := Int.emod_nonneg (a.val : ℤ) hLz.ne'
      have e3 := Int.emod_lt_of_pos (a.val : ℤ) hLz
      have e4 := Int.emod_add_mul_ediv ((a.val : ℤ) + d) L
      have e5 := Int.emod_nonneg ((a.val : ℤ) + d) hLz.ne'
      have e6 := Int.emod_lt_of_pos ((a.val : ℤ) + d) hLz
      have e7 : ((a.val / L : ℕ) : ℤ) = (a.val : ℤ) / L := by push_cast; rfl
      rw [← hu] at e4
      rw [e7]
      set w : ℤ := (a.val : ℤ) / L
      have e8 : (L : ℤ) * (w - u) = -d + (((a.val : ℤ) + d) % L - (a.val : ℤ) % L) := by linarith
      have e9 : |(L : ℤ) * (w - u)| ≤ |d| + L := by
        rw [e8]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
        have : |((a.val : ℤ) + d) % L - (a.val : ℤ) % L| ≤ L := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      rw [abs_mul, abs_of_pos hLz] at e9
      have e10 : (((w - u).natAbs * L : ℕ) : ℤ) ≤ ((d.natAbs + L : ℕ) : ℤ) := by
        push_cast
        linarith
      exact_mod_cast e10
    calc _ ≤ (((a.val / L : ℕ) : ℤ) - u).natAbs * L := Nat.mul_le_mul_right L h6
      _ ≤ d.natAbs + L := h7
      _ = _ := by rw [hd']
  have h1 := key x.1 y.1
  have h2 := key x.2 y.2
  unfold torusSiteDist blockOfFine
  simp only
  rw [Nat.add_mul]
  omega

lemma exa_Scales.fine {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (h𝒟 : exa_Scales 𝒟) {m : ℕ} [NeZero m]
    {x y : TorusSite (m * 𝒟.L)} (h : torusSiteDist (m * 𝒟.L) x y ≤ 40 * 𝒟.R) :
    torusSiteDist m (blockOfFine m 𝒟.L x) (blockOfFine m 𝒟.L y) ≤ exa_e 𝒟 := by
  have h1 := exa_block_dist x y
  have h2 := h𝒟.step
  have hL : 0 < 𝒟.L := NeZero.pos _
  exact Nat.le_of_mul_le_mul_right (by omega) hL

/-! ### 3. Bonds under a turn -/

/-- The bond that starts in direction `b` at the preimage of `x`, turned by `s`. -/
def exa_bond (s : Fin 8) {n : ℕ} (x : TorusSite n) (b : Bool) : TorusBond n :=
  (x + projTorus n (squareBond s ((0, 0), b)).1, (squareBond s ((0, 0), b)).2)

/-- Unit step of a bond. -/
def exa_unit (b : Bool) : LatticeSite := if b then (0, 1) else (1, 0)

lemma exa_step_eq {n : ℕ} (e : TorusBond n) : bondEnd2 e = e.1 + projTorus n (exa_unit e.2) := by
  rcases e with ⟨x, b⟩
  cases b <;> simp [bondEnd2, exa_unit, projTorus, stepX, stepY]

lemma exa_bond_ends (s : Fin 8) {n : ℕ} (x : TorusSite n) (b : Bool) :
    ({bondEnd1 (exa_bond s x b), bondEnd2 (exa_bond s x b)} : Finset (TorusSite n)) =
      {x, x + projTorus n (squareSym s (exa_unit b))} := by
  have key : ((squareBond s ((0, 0), b)).1 = (0, 0) ∧
      exa_unit (squareBond s ((0, 0), b)).2 = squareSym s (exa_unit b)) ∨
      ((squareBond s ((0, 0), b)).1 = squareSym s (exa_unit b) ∧
        latAdd (squareSym s (exa_unit b)) (exa_unit (squareBond s ((0, 0), b)).2) = (0, 0)) := by
    revert s b; decide
  rw [exa_step_eq]
  simp only [bondEnd1, exa_bond]
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h0 : projTorus n (0, 0) = 0 := by simp [projTorus]
    rw [h1, h2, h0, add_zero]
  · have h3 : projTorus n (squareSym s (exa_unit b)) +
        projTorus n (exa_unit (squareBond s ((0, 0), b)).2) = 0 := by
      have : projTorus n (latAdd (squareSym s (exa_unit b)) (exa_unit (squareBond s ((0, 0), b)).2)) = 0 := by
        rw [h2]; simp [projTorus]
      rw [← this]
      refine Prod.ext ?_ ?_ <;> simp [projTorus, latAdd]
    rw [h1, add_assoc, h3, add_zero, Finset.pair_comm]

lemma exa_bond_dir_surj (s : Fin 8) (b' : Bool) : ∃ b, (squareBond s ((0, 0), b)).2 = b' := by
  revert s b'; decide

lemma exa_bond_inj (s : Fin 8) (b c : Bool) (h : (squareBond s ((0, 0), b)).2 = (squareBond s ((0, 0), c)).2) :
    b = c := by
  revert s b c; decide

lemma exa_bond_base (s : Fin 8) (b : Bool) : |(squareBond s ((0, 0), b)).1.1| + |(squareBond s ((0, 0), b)).1.2| ≤ 1 := by
  revert s b; decide

lemma exa_squareBond (s : Fin 8) (e : LatticeBond) :
    squareBond s e = (latAdd (squareSym s e.1) (squareBond s ((0, 0), e.2)).1, (squareBond s ((0, 0), e.2)).2) := by
  rcases e with ⟨⟨a, b⟩, c⟩
  fin_cases s <;> cases c <;>
    simp [squareBond, squareSym, latBondTip, latAdd] <;> ring

/-! ### 4. Local similarities -/

/-- A map of the fine torus read in the coordinates of the rows with turn index `g`. -/
noncomputable def exa_rowF {m m' L : ℕ} (s : Fin 8) (F : TorusSite (m * L) → TorusSite (m' * L)) (g : Fin 8)
    (y : TorusSite (m * L)) : TorusSite (m' * L) :=
  (vac_turn ((L - 1 : ℕ) : ZMod (m' * L)) (vac_mul s g)).symm (F (fineTurn m L g y))

/-- A map of the coarse torus read in the coordinates of the rows with turn index `g`. -/
noncomputable def exa_rowC {m m' : ℕ} (s : Fin 8) (C : TorusSite m → TorusSite m') (g : Fin 8)
    (Y : TorusSite m) : TorusSite m' :=
  (vac_turn (0 : ZMod m') (vac_mul s g)).symm (C (coarseTurn m g Y))

/-- A local similarity from the torus of side `m` to the torus of side `m'`: a turn `s`, a map of the fine sites
and a map of the coarse sites. The predicate `In k` says that a coarse site has depth at least `k` in the
region where the maps are a similarity. -/
structure exa_Sim {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m m' : ℕ) [NeZero m] [NeZero m'] where
  s : Fin 8
  F : TorusSite (m * 𝒟.L) → TorusSite (m' * 𝒟.L)
  C : TorusSite m → TorusSite m'
  In : ℕ → TorusSite m → Prop
  sc : exa_Scales 𝒟
  per : 64 * 𝒟.R ≤ m
  per' : 64 * 𝒟.R ≤ m'
  mono : ∀ {k Y}, In (k + 1) Y → In k Y
  step : ∀ {k Y Z}, In (k + 1) Y → torusSiteDist m Y Z ≤ exa_e 𝒟 → In k Z
  pt : ∀ {Y}, In 0 Y → ∀ p, F (vac_pt m 𝒟.L Y p) = vac_pt m' 𝒟.L (C Y) (vac_blk s p)
  injC : ∀ {X Y}, In 0 X → In 0 Y → C X = C Y → X = Y
  surjC : ∀ {X Y'}, In 1 X → torusSiteDist m' (C X) Y' ≤ exa_e 𝒟 →
    ∃ Y, C Y = Y' ∧ torusSiteDist m X Y = torusSiteDist m' (C X) Y'
  distF : ∀ {x y}, In 0 (blockOfFine m 𝒟.L x) → In 0 (blockOfFine m 𝒟.L y) →
    torusSiteDist (m' * 𝒟.L) (F x) (F y) = torusSiteDist (m * 𝒟.L) x y
  distC : ∀ {X Y}, In 0 X → In 0 Y → torusSiteDist m' (C X) (C Y) = torusSiteDist m X Y
  addF : ∀ (g : Fin 8) {y : TorusSite (m * 𝒟.L)} (z : LatticeSite), In 0 (blockOfFine m 𝒟.L (fineTurn m 𝒟.L g y)) →
    In 0 (blockOfFine m 𝒟.L (fineTurn m 𝒟.L g (y + projTorus (m * 𝒟.L) z))) →
    4 * latDistNat z (0, 0) ≤ m * 𝒟.L → 4 * latDistNat z (0, 0) ≤ m' * 𝒟.L →
    F (fineTurn m 𝒟.L g (y + projTorus (m * 𝒟.L) z)) =
      fineTurn m' 𝒟.L (vac_mul s g) (exa_rowF s F g y + projTorus (m' * 𝒟.L) z)
  addC : ∀ (g : Fin 8) {Y : TorusSite m} (z : LatticeSite), In 0 (coarseTurn m g Y) →
    In 0 (coarseTurn m g (Y + projTorus m z)) → 4 * latDistNat z (0, 0) ≤ m → 4 * latDistNat z (0, 0) ≤ m' →
    C (coarseTurn m g (Y + projTorus m z)) = coarseTurn m' (vac_mul s g) (exa_rowC s C g Y + projTorus m' z)
  kX : ∀ (g : Fin 8) (i : Fin 4) {y₀ y : TorusSite (m * 𝒟.L)}, In 0 (blockOfFine m 𝒟.L (fineTurn m 𝒟.L g y₀)) →
    In 0 (blockOfFine m 𝒟.L (fineTurn m 𝒟.L g y)) →
    𝒟.model.kerX m (i, y₀) y = 𝒟.model.kerX m' (i, exa_rowF s F g y₀) (exa_rowF s F g y)
  kX' : ∀ (g : Fin 8) (i : Fin 4) {Y₀ Y : TorusSite m}, In 0 (coarseTurn m g Y₀) → In 0 (coarseTurn m g Y) →
    𝒟.model.kerX' m (i, Y₀) Y = 𝒟.model.kerX' m' (i, exa_rowC s C g Y₀) (exa_rowC s C g Y)
  kMf : ∀ (g : Fin 8) (i j : Fin 4) {y : TorusSite (m * 𝒟.L)} {Y : TorusSite m},
    In 0 (blockOfFine m 𝒟.L (fineTurn m 𝒟.L g y)) → In 0 (coarseTurn m g Y) →
    𝒟.model.kerMf m (i, y) (j, Y) = 𝒟.model.kerMf m' (i, exa_rowF s F g y) (j, exa_rowC s C g Y)
  kMc : ∀ (g : Fin 8) (j : Fin 4) {W Y : TorusSite m}, In 0 (coarseTurn m g W) → In 0 (coarseTurn m g Y) →
    𝒟.model.kerMc m W (j, Y) = 𝒟.model.kerMc m' (exa_rowC s C g W) (j, exa_rowC s C g Y)
  prec : ∀ {x y}, In 0 (blockOfFine m 𝒟.L x) → In 0 (blockOfFine m 𝒟.L y) →
    𝒟.prec m x y = 𝒟.prec m' (F x) (F y)

namespace exa_Sim

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m m' : ℕ} [NeZero m] [NeZero m'] (S : exa_Sim 𝒟 m m')

/-- The map of the fine sites in row coordinates. -/
noncomputable def rF (g : Fin 8) : TorusSite (m * 𝒟.L) → TorusSite (m' * 𝒟.L) := exa_rowF S.s S.F g

/-- The map of the coarse sites in row coordinates. -/
noncomputable def rC (g : Fin 8) : TorusSite m → TorusSite m' := exa_rowC S.s S.C g

/-- Depth of a fine site. -/
def D (k : ℕ) (x : TorusSite (m * 𝒟.L)) : Prop := S.In k (blockOfFine m 𝒟.L x)

@[simp] lemma exa_turn_rF (g : Fin 8) (y : TorusSite (m * 𝒟.L)) :
    fineTurn m' 𝒟.L (vac_mul S.s g) (S.rF g y) = S.F (fineTurn m 𝒟.L g y) :=
  (vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m' * 𝒟.L)) (vac_mul S.s g)).apply_symm_apply _

@[simp] lemma exa_turn_rC (g : Fin 8) (Y : TorusSite m) :
    coarseTurn m' (vac_mul S.s g) (S.rC g Y) = S.C (coarseTurn m g Y) :=
  (vac_turn (0 : ZMod m') (vac_mul S.s g)).apply_symm_apply _

lemma exa_mono {j k : ℕ} (h : j ≤ k) {Y : TorusSite m} (hY : S.In k Y) : S.In j Y := by
  induction k with
  | zero => obtain rfl : j = 0 := by omega
            exact hY
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with h1 | h1
    · exact ih (by omega) (S.mono hY)
    · obtain rfl : j = k + 1 := by omega
      exact hY

lemma exa_Dmono {j k : ℕ} (h : j ≤ k) {x : TorusSite (m * 𝒟.L)} (hx : S.D k x) : S.D j x := S.exa_mono h hx

lemma exa_blk {k : ℕ} {x : TorusSite (m * 𝒟.L)} (hx : S.D k x) :
    blockOfFine m' 𝒟.L (S.F x) = S.C (blockOfFine m 𝒟.L x) := by
  obtain ⟨p, hp⟩ := vac_exists_pt x
  conv_lhs => rw [hp]
  rw [S.pt (S.exa_mono (Nat.zero_le k) hx), vac_blockOf_pt]

lemma _root_.PCMMassGap.exa_pt_inj {n L : ℕ} [NeZero n] [NeZero L] {Y : TorusSite n} {p q : Fin L × Fin L}
    (h : vac_pt n L Y p = vac_pt n L Y q) : p = q := by
  have key : ∀ (a : ZMod n) (r r' : Fin L), ((a.val * L + r.val : ℕ) : ZMod (n * L)) =
      ((a.val * L + r'.val : ℕ) : ZMod (n * L)) → r = r' := by
    intro a r r' h
    have hlt : ∀ r : Fin L, a.val * L + r.val < n * L := fun r => by
      have := a.val_lt; have := r.isLt; nlinarith
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (hlt r), ZMod.val_natCast_of_lt (hlt r')] at h1
    exact Fin.ext (by omega)
  exact Prod.ext (key _ _ _ (congrArg Prod.fst h)) (key _ _ _ (congrArg Prod.snd h))

lemma injF {x y : TorusSite (m * 𝒟.L)} (hx : S.In 0 (blockOfFine m 𝒟.L x)) (hy : S.In 0 (blockOfFine m 𝒟.L y))
    (h : S.F x = S.F y) : x = y := by
  have h1 : blockOfFine m 𝒟.L x = blockOfFine m 𝒟.L y :=
    S.injC hx hy (by rw [← S.exa_blk (k := 0) hx, ← S.exa_blk (k := 0) hy, h])
  obtain ⟨p, hp⟩ := vac_exists_pt x
  obtain ⟨q, hq⟩ := vac_exists_pt y
  rw [hp, hq, S.pt hx, S.pt hy, h1] at h
  rw [hp, hq, h1, (vac_blk S.s).injective (exa_pt_inj h)]

/-- Every site over an image is an image. -/
lemma exa_surjB {Y : TorusSite m} (hY : S.In 0 Y) {x' : TorusSite (m' * 𝒟.L)}
    (h : blockOfFine m' 𝒟.L x' = S.C Y) : ∃ x, blockOfFine m 𝒟.L x = Y ∧ S.F x = x' := by
  obtain ⟨p, hp⟩ := vac_exists_pt x'
  obtain ⟨q, rfl⟩ := (vac_blk S.s).surjective p
  exact ⟨vac_pt m 𝒟.L Y q, vac_blockOf_pt _ _, by rw [S.pt hY, hp, h]⟩

/-- A fine step costs one unit of depth. -/
lemma exa_stepD {k : ℕ} {x y : TorusSite (m * 𝒟.L)} (hx : S.D (k + 1) x)
    (h : torusSiteDist (m * 𝒟.L) x y ≤ 40 * 𝒟.R) : S.D k y := S.step hx (S.sc.fine h)

lemma exa_surjD {k : ℕ} {x : TorusSite (m * 𝒟.L)} (hx : S.D (k + 1) x) {y' : TorusSite (m' * 𝒟.L)}
    (h : torusSiteDist (m' * 𝒟.L) (S.F x) y' ≤ 40 * 𝒟.R) :
    ∃ y, S.D k y ∧ S.F y = y' ∧ torusSiteDist (m * 𝒟.L) x y = torusSiteDist (m' * 𝒟.L) (S.F x) y' := by
  have h1 := S.sc.fine h
  rw [S.exa_blk hx] at h1
  obtain ⟨Y, hY, hd⟩ := S.surjC (S.exa_mono (by omega) hx) h1
  have hYk : S.In k Y := S.step hx (hd.trans_le h1)
  obtain ⟨y, hy, rfl⟩ := S.exa_surjB (S.exa_mono (Nat.zero_le k) hYk) hY.symm
  have hyD : S.D k y := by unfold D; rwa [hy]
  exact ⟨y, hyD, rfl, (S.distF (S.exa_mono (by omega) hx) (S.exa_mono (Nat.zero_le k) hyD)).symm⟩

lemma exa_surjIn {k : ℕ} {X : TorusSite m} (hX : S.In (k + 1) X) {Y' : TorusSite m'}
    (h : torusSiteDist m' (S.C X) Y' ≤ exa_e 𝒟) :
    ∃ Y, S.In k Y ∧ S.C Y = Y' ∧ torusSiteDist m X Y = torusSiteDist m' (S.C X) Y' := by
  obtain ⟨Y, hY, hd⟩ := S.surjC (S.exa_mono (by omega) hX) h
  exact ⟨Y, S.step hX (hd.trans_le h), hY, hd⟩

lemma exa_rF_inj {g : Fin 8} {k : ℕ} {x y : TorusSite (m * 𝒟.L)} (hx : S.D k (fineTurn m 𝒟.L g x))
    (hy : S.D k (fineTurn m 𝒟.L g y)) (h : S.rF g x = S.rF g y) : x = y := by
  have h1 := congrArg (fineTurn m' 𝒟.L (vac_mul S.s g)) h
  rw [exa_turn_rF, exa_turn_rF] at h1
  exact (vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m * 𝒟.L)) g).injective
    (S.injF (S.exa_mono (Nat.zero_le k) hx) (S.exa_mono (Nat.zero_le k) hy) h1)

lemma exa_rC_inj {g : Fin 8} {k : ℕ} {x y : TorusSite m} (hx : S.In k (coarseTurn m g x))
    (hy : S.In k (coarseTurn m g y)) (h : S.rC g x = S.rC g y) : x = y := by
  have h1 := congrArg (coarseTurn m' (vac_mul S.s g)) h
  rw [exa_turn_rC, exa_turn_rC] at h1
  exact (vac_turn (0 : ZMod m) g).injective
    (S.injC (S.exa_mono (Nat.zero_le k) hx) (S.exa_mono (Nat.zero_le k) hy) h1)

lemma exa_dist_turnF (n L : ℕ) (g : Fin 8) (x y : TorusSite (n * L)) :
    torusSiteDist (n * L) (fineTurn n L g x) (fineTurn n L g y) = torusSiteDist (n * L) x y :=
  vac_torusSiteDist_turn _ g x y

lemma exa_dist_turnC (n : ℕ) (g : Fin 8) (x y : TorusSite n) :
    torusSiteDist n (coarseTurn n g x) (coarseTurn n g y) = torusSiteDist n x y :=
  vac_torusSiteDist_turn _ g x y

lemma exa_rF_dist {g : Fin 8} {k : ℕ} {x y : TorusSite (m * 𝒟.L)} (hx : S.D k (fineTurn m 𝒟.L g x))
    (hy : S.D k (fineTurn m 𝒟.L g y)) :
    torusSiteDist (m' * 𝒟.L) (S.rF g x) (S.rF g y) = torusSiteDist (m * 𝒟.L) x y := by
  rw [← exa_dist_turnF m' 𝒟.L (vac_mul S.s g), exa_turn_rF, exa_turn_rF,
    S.distF (S.exa_mono (Nat.zero_le k) hx) (S.exa_mono (Nat.zero_le k) hy), exa_dist_turnF]

lemma exa_rC_dist {g : Fin 8} {k : ℕ} {x y : TorusSite m} (hx : S.In k (coarseTurn m g x))
    (hy : S.In k (coarseTurn m g y)) : torusSiteDist m' (S.rC g x) (S.rC g y) = torusSiteDist m x y := by
  rw [← exa_dist_turnC m' (vac_mul S.s g), exa_turn_rC, exa_turn_rC,
    S.distC (S.exa_mono (Nat.zero_le k) hx) (S.exa_mono (Nat.zero_le k) hy), exa_dist_turnC]

/-- Every site near an image in row coordinates is an image. -/
lemma exa_rF_surj {g : Fin 8} {k : ℕ} {y₀ : TorusSite (m * 𝒟.L)} (h : S.D (k + 1) (fineTurn m 𝒟.L g y₀))
    {y' : TorusSite (m' * 𝒟.L)} (hd : torusSiteDist (m' * 𝒟.L) (S.rF g y₀) y' ≤ 40 * 𝒟.R) :
    ∃ y, S.D k (fineTurn m 𝒟.L g y) ∧ S.rF g y = y' := by
  rw [← exa_dist_turnF m' 𝒟.L (vac_mul S.s g), exa_turn_rF] at hd
  obtain ⟨z, hz, hz', -⟩ := S.exa_surjD h hd
  obtain ⟨y, rfl⟩ := (vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m * 𝒟.L)) g).surjective z
  refine ⟨y, hz, ?_⟩
  exact (vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m' * 𝒟.L)) (vac_mul S.s g)).injective
    ((S.exa_turn_rF g y).trans hz')

lemma exa_rC_surj {g : Fin 8} {k : ℕ} {Y₀ : TorusSite m} (h : S.In (k + 1) (coarseTurn m g Y₀))
    {Y' : TorusSite m'} (hd : torusSiteDist m' (S.rC g Y₀) Y' ≤ exa_e 𝒟) :
    ∃ Y, S.In k (coarseTurn m g Y) ∧ S.rC g Y = Y' := by
  rw [← exa_dist_turnC m' (vac_mul S.s g), exa_turn_rC] at hd
  obtain ⟨z, hz, hz', -⟩ := S.exa_surjIn h hd
  obtain ⟨y, rfl⟩ := (vac_turn (0 : ZMod m) g).surjective z
  exact ⟨y, hz, (vac_turn (0 : ZMod m') (vac_mul S.s g)).injective ((S.exa_turn_rC g y).trans hz')⟩

lemma exa_stepR {g : Fin 8} {k : ℕ} {y₀ y : TorusSite (m * 𝒟.L)} (h : S.D (k + 1) (fineTurn m 𝒟.L g y₀))
    (hd : torusSiteDist (m * 𝒟.L) y₀ y ≤ 40 * 𝒟.R) : S.D k (fineTurn m 𝒟.L g y) :=
  S.exa_stepD h (by rwa [exa_dist_turnF])

lemma exa_stepRC {g : Fin 8} {k : ℕ} {Y₀ Y : TorusSite m} (h : S.In (k + 1) (coarseTurn m g Y₀))
    (hd : torusSiteDist m Y₀ Y ≤ exa_e 𝒟) : S.In k (coarseTurn m g Y) :=
  S.step h (by rwa [exa_dist_turnC])

end exa_Sim

end PCMMassGap
