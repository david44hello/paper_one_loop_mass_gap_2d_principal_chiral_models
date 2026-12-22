-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumTurn30B
public import PCMMassGap.Proofs.SectionFourScalarWinding30B
import Mathlib

/-!
# Section 3, the vacuum part: the turns act on blocks, on the covariance and on the Gaussian law

* `vac_fineTurn_pt`, `vac_blockOf_turn`: a turn of the fine torus about the center of the block over `0` maps
  blocks to blocks.
* `vac_torusQ_turn`, `vac_torusK_turn`, `vac_famK_square`, `vac_cutPrec_turn`, `vac_windowCov_turn`: the block
  average, the precision, the cut precision and the window covariance are invariant.
* `vac_gaussian_perm`: a centered Gaussian law does not change under a permutation that leaves its covariance invariant.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

/-! ### 1. Turns and blocks -/

/-- The site with offset `p` in the block over `Y`. -/
def vac_pt (m L : ℕ) (Y : TorusSite m) (p : Fin L × Fin L) : TorusSite (m * L) :=
  (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)), ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L)))

/-- Action of a turn on the offsets inside a block. -/
def vac_blkFun {L : ℕ} : Fin 8 → Fin L × Fin L → Fin L × Fin L
  | ⟨0, _⟩, p => (p.1, p.2)
  | ⟨1, _⟩, p => (Fin.rev p.2, p.1)
  | ⟨2, _⟩, p => (Fin.rev p.1, Fin.rev p.2)
  | ⟨3, _⟩, p => (p.2, Fin.rev p.1)
  | ⟨4, _⟩, p => (p.1, Fin.rev p.2)
  | ⟨5, _⟩, p => (p.2, p.1)
  | ⟨6, _⟩, p => (Fin.rev p.1, p.2)
  | ⟨7, _⟩, p => (Fin.rev p.2, Fin.rev p.1)

/-- Action of a turn on the offsets as a permutation. -/
def vac_blk {L : ℕ} (g : Fin 8) : Fin L × Fin L ≃ Fin L × Fin L where
  toFun := vac_blkFun g
  invFun := vac_blkFun (vac_inv g)
  left_inv p := by rcases p with ⟨a, b⟩; fin_cases g <;> simp [vac_blkFun, vac_inv]
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases g <;> simp [vac_blkFun, vac_inv]

lemma vac_weight_blk (L : ℕ) (g : Fin 8) (p : Fin L × Fin L) :
    smoothL5BumpWeight L (vac_blk g p) = smoothL5BumpWeight L p := by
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

section Block

variable {m L : ℕ} [NeZero m] [NeZero L]

lemma vac_coord_neg (a : ZMod m) (r : Fin L) :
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
lemma vac_fineTurn_pt (g : Fin 8) (Y : TorusSite m) (p : Fin L × Fin L) :
    fineTurn m L g (vac_pt m L Y p) = vac_pt m L (coarseTurn m g Y) (vac_blk g p) := by
  rcases Y with ⟨Y1, Y2⟩; rcases p with ⟨p1, p2⟩
  have h1 := vac_coord_neg Y1 p1
  have h2 := vac_coord_neg Y2 p2
  fin_cases g <;> refine Prod.ext ?_ ?_ <;>
    simp only [fineTurn, coarseTurn, squareAct, vac_pt, vac_blk, vac_blkFun, Equiv.coe_fn_mk, zero_sub] <;>
    first
      | rfl
      | exact h1.symm
      | exact h2.symm

lemma vac_blockOf_pt (Y : TorusSite m) (p : Fin L × Fin L) : blockOfFine m L (vac_pt m L Y p) = Y := by
  have hLpos : 0 < L := NeZero.pos L
  have h : ∀ (a : ZMod m) (r : Fin L),
      ((((a.val * L + r.val : ℕ) : ZMod (m * L)).val / L : ℕ) : ZMod m) = a := by
    intro a r
    have hlt : a.val * L + r.val < m * L := by have := a.val_lt; have := r.isLt; nlinarith
    rw [ZMod.val_natCast_of_lt hlt, Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt r.isLt,
      add_zero, ZMod.natCast_zmod_val]
  exact Prod.ext (h Y.1 p.1) (h Y.2 p.2)

lemma vac_exists_pt (x : TorusSite (m * L)) : ∃ p, x = vac_pt m L (blockOfFine m L x) p := by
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
lemma vac_blockOf_turn (g : Fin 8) (x : TorusSite (m * L)) :
    blockOfFine m L (fineTurn m L g x) = coarseTurn m g (blockOfFine m L x) := by
  obtain ⟨p, hp⟩ := vac_exists_pt x
  conv_lhs => rw [hp]
  rw [vac_fineTurn_pt, vac_blockOf_pt]

lemma vac_blockCorner_eq (Y : TorusSite m) :
    blockCorner m L Y = vac_pt m L Y (⟨0, NeZero.pos L⟩, ⟨0, NeZero.pos L⟩) := by
  simp [blockCorner, vac_pt]

lemma vac_blockOf_corner (Y : TorusSite m) : blockOfFine m L (blockCorner m L Y) = Y := by
  rw [vac_blockCorner_eq, vac_blockOf_pt]

/-- The block average commutes with the turns. -/
lemma vac_torusQ_turn (hL : 6 ≤ L) (g : Fin 8) (Y : TorusSite m) (x : TorusSite (m * L)) :
    torusQ smoothL5Profile1D L m (coarseTurn m g Y) (fineTurn m L g x) =
      torusQ smoothL5Profile1D L m Y x := by
  have h : ∀ (Y : TorusSite m) (x : TorusSite (m * L)), torusQ smoothL5Profile1D L m Y x =
      ∑ p : Fin L × Fin L, smoothL5BumpWeight L p * if vac_pt m L Y p = x then (1 : ℝ) else 0 := by
    intro Y x
    have h1 := torusQ_apply_eq hL m Y fun z => if z = x then (1 : ℝ) else 0
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun p _ => by rw [mul_ite, mul_one, mul_zero]; rfl
  rw [h, h, ← (vac_blk g).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [vac_weight_blk, ← vac_fineTurn_pt]
  congr 1
  exact if_congr (vac_turn _ g).injective.eq_iff rfl rfl

end Block

/-! ### 2. The precision and the window covariance -/

/-- A symmetric kernel whose quadratic form is invariant under a permutation is invariant itself. -/
lemma vac_kernel_of_quad {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ι → ι → ℝ)
    (hB : ∀ i j, B i j = B j i) (π : ι ≃ ι)
    (h : ∀ v : ι → ℝ, ∑ i, ∑ j, v (π i) * B i j * v (π j) = ∑ i, ∑ j, v i * B i j * v j) (i j : ι) :
    B i j = B (π i) (π j) := by
  have hq : ∀ (C : ι → ι → ℝ) (a b : ι),
      ∑ k, ∑ l, (Pi.single a 1 + Pi.single b 1 : ι → ℝ) k * C k l *
        (Pi.single a 1 + Pi.single b 1 : ι → ℝ) l = C a a + C a b + C b a + C b b := by
    intro C a b
    simp only [Pi.add_apply, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite,
      one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have h1 : ∀ a b : ι, ∑ k, ∑ l, (Pi.single (π a) 1 + Pi.single (π b) 1 : ι → ℝ) (π k) * B k l *
      (Pi.single (π a) 1 + Pi.single (π b) 1 : ι → ℝ) (π l) = B a a + B a b + B b a + B b b := by
    intro a b
    rw [← hq B a b]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [Pi.add_apply, Pi.single_apply, π.injective.eq_iff]
  have h2 : ∀ a b : ι, B a a + B a b + B b a + B b b =
      B (π a) (π a) + B (π a) (π b) + B (π b) (π a) + B (π b) (π b) := by
    intro a b
    rw [← h1, ← hq B (π a) (π b)]
    exact h _
  have h3 := h2 i j
  have h4 := h2 i i
  have h5 := h2 j j
  rw [hB j i, hB (π j) (π i)] at h3
  linarith

lemma vac_torusK_turn {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n] (κ : ZMod n) (g : Fin 8)
    (x y : TorusSite n) :
    torusK fam h n (squareAct κ g x) (squareAct κ g y) = torusK fam h n x y := by
  have hsym : ∀ x : TorusSite n, squareAct κ g x = squareSymTorus n g x + squareAct κ g 0 := by
    rintro ⟨a, b⟩
    fin_cases g <;> refine Prod.ext ?_ ?_ <;> simp only [squareAct, squareSymTorus, Prod.fst_add,
      Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;> ring
  refine (vac_kernel_of_quad (torusK fam h n) (fun i j => torusK_symm hL fam h n i j)
    (vac_turn κ g) (fun v => ?_) x y).symm
  have := (torusK_quad_nonneg_and_d4_invariant hL fam h).2 n g (squareAct κ g 0) v
  have he : ∀ Y, v (vac_turn κ g Y) = v (squareSymTorus n g Y + squareAct κ g 0) :=
    fun Y => congrArg v (hsym Y)
  simp only [he]
  exact this

lemma vac_zmodDist_reflect {n : ℕ} (κ a b : ZMod n) : zmodDist n (κ - a) (κ - b) = zmodDist n a b := by
  unfold zmodDist
  rw [show κ - a - (κ - b) = b - a by ring, show κ - b - (κ - a) = a - b by ring, min_comm]

lemma vac_torusSiteDist_turn {n : ℕ} (κ : ZMod n) (g : Fin 8) (x y : TorusSite n) :
    torusSiteDist n (squareAct κ g x) (squareAct κ g y) = torusSiteDist n x y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  fin_cases g <;> simp only [squareAct, torusSiteDist, vac_zmodDist_reflect] <;>
    exact Nat.add_comm _ _

lemma vac_torusL1Dist_turn {n : ℕ} (κ : ZMod n) (g : Fin 8) (x y : TorusSite n) :
    torusL1Dist n (squareAct κ g x) (squareAct κ g y) = torusL1Dist n x y := by
  have h := vac_torusSiteDist_turn κ g x y
  unfold torusSiteDist at h
  unfold torusL1Dist
  exact_mod_cast h

/-- Window inverses commute with a permutation that preserves the matrix and the windows. -/
lemma vac_windowInv_perm {V : Type*} [Fintype V] [DecidableEq V] (B : Matrix V V ℝ) (Win : V → Finset V)
    (π : V ≃ V) (hB : ∀ a b, B (π a) (π b) = B a b) (hW : ∀ a x, π a ∈ Win (π x) ↔ a ∈ Win x) (y x : V) :
    principalWindowInvMat B Win (π y) (π x) = principalWindowInvMat B Win y x := by
  unfold principalWindowInvMat
  by_cases hy : y ∈ Win x
  · by_cases hx : x ∈ Win x
    · rw [dite_eq_left ((hW y x).mpr hy), dite_eq_left ((hW x x).mpr hx), dite_eq_left hy, dite_eq_left hx]
      let e : {z // z ∈ Win x} ≃ {z // z ∈ Win (π x)} := π.subtypeEquiv fun a => (hW a x).symm
      have h1 : (Matrix.of fun a b : {z // z ∈ Win x} => B a.1 b.1) =
          (Matrix.of fun a b : {z // z ∈ Win (π x)} => B a.1 b.1).submatrix e e := by
        ext a b
        exact (hB a.1 b.1).symm
      rw [h1, Matrix.inv_submatrix_equiv]
      rfl
    · rw [dite_eq_left ((hW y x).mpr hy), dite_eq_right (fun h => hx ((hW x x).mp h)), dite_eq_left hy, dite_eq_right hx]
  · rw [dite_eq_right (fun h => hy ((hW y x).mp h)), dite_eq_right hy]

/-- The precision on `ℤ²` is invariant under the symmetries of the square. It is the limit of the periodic one. -/
lemma vac_famK_square {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (g : Fin 8) (a b : LatticeSite) :
    fam.K h (squareSym g a) (squareSym g b) = fam.K h a b := by
  have hlim : ∀ a b : LatticeSite, Filter.Tendsto
      (fun n : ℕ => torusK fam h (n + 1) (projTorus (n + 1) a) (projTorus (n + 1) b)) Filter.atTop
      (nhds (fam.K h a b)) := by
    intro a b
    have h1 : ∀ n : ℕ, torusK fam h (n + 1) (projTorus (n + 1) a) (projTorus (n + 1) b) =
        ∑' z : LatticeSite, fam.K h a z *
          if projTorus (n + 1) z = projTorus (n + 1) b then (1 : ℝ) else 0 := by
      intro n
      have h2 := torusK_sum_lift_sfs hL fam h (n + 1) a (0, 0)
        fun j => if j = projTorus (n + 1) b then (1 : ℝ) else 0
      have hz : ∀ z : LatticeSite, latAdd z (0, 0) = z := fun z => by simp [latAdd]
      simp only [hz, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
      simpa only [mul_ite, mul_one, mul_zero] using h2
    have h2 : fam.K h a b = ∑' z : LatticeSite, fam.K h a z * if z = b then (1 : ℝ) else 0 := by
      rw [tsum_eq_single b fun z hz => by simp [hz]]
      simp
    simp_rw [h1]
    rw [h2]
    refine tendsto_tsum_of_dominated_convergence (fam_K_abs_summable_sfs fam h a) (fun z => ?_)
      (Filter.Eventually.of_forall fun n z => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop ((|z.1 - b.1| + |z.2 - b.2|).toNat)] with n hn
      have hn' : |z.1 - b.1| + |z.2 - b.2| < ((n + 1 : ℕ) : ℤ) := by push_cast; omega
      have hc : ∀ u v : ℤ, |u - v| < ((n + 1 : ℕ) : ℤ) → ((u : ZMod (n + 1)) = v ↔ u = v) := by
        intro u v huv
        refine ⟨fun he => ?_, fun he => by rw [he]⟩
        have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub u v (n + 1)).mp he
        have h0 := Int.eq_zero_of_abs_lt_dvd hd (by rwa [abs_sub_comm])
        omega
      have h1' : |z.1 - b.1| < ((n + 1 : ℕ) : ℤ) := by have := abs_nonneg (z.2 - b.2); omega
      have h2' : |z.2 - b.2| < ((n + 1 : ℕ) : ℤ) := by have := abs_nonneg (z.1 - b.1); omega
      have hiff : projTorus (n + 1) z = projTorus (n + 1) b ↔ z = b := by
        simp only [projTorus, Prod.ext_iff, hc _ _ h1', hc _ _ h2']
      simp only [hiff]
    · rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans_eq (mul_one _)
      split_ifs <;> simp
  refine tendsto_nhds_unique (hlim (squareSym g a) (squareSym g b)) ((hlim a b).congr fun n => ?_)
  rw [vac_proj_sym, vac_proj_sym, vac_torusK_turn hL]

/-- The sum over the images of a translation invariant kernel can be read at any lifts of the two sites. -/
lemma vac_fold_lift {n : ℕ} [NeZero n] (J : LatticeSite → LatticeSite → ℝ)
    (hJ : ∀ c x y, J (latAdd x c) (latAdd y c) = J x y) (a b : LatticeSite) :
    ∑' k : LatticeSite, J (liftSite (projTorus n a)) (latAdd (liftSite (projTorus n b)) (latScale (n : ℤ) k)) =
      ∑' k : LatticeSite, J a (latAdd b (latScale (n : ℤ) k)) := by
  let p : LatticeSite := (a.1 / (n : ℤ), a.2 / (n : ℤ))
  let q : LatticeSite := (b.1 / (n : ℤ), b.2 / (n : ℤ))
  have ha : latAdd (liftSite (projTorus n a)) (latScale (n : ℤ) p) = a := (torusLatticeEquiv n).right_inv a
  have hb : latAdd (liftSite (projTorus n b)) (latScale (n : ℤ) q) = b := (torusLatticeEquiv n).right_inv b
  rw [← (latShift_sfs (q.1 - p.1, q.2 - p.2)).tsum_eq fun k =>
    J (liftSite (projTorus n a)) (latAdd (liftSite (projTorus n b)) (latScale (n : ℤ) k))]
  refine tsum_congr fun k => ?_
  have h1 := hJ (latScale (n : ℤ) p) (liftSite (projTorus n a))
    (latAdd (liftSite (projTorus n b)) (latScale (n : ℤ) (latShift_sfs (q.1 - p.1, q.2 - p.2) k)))
  have h2 : latAdd (latAdd (liftSite (projTorus n b))
      (latScale (n : ℤ) (latShift_sfs (q.1 - p.1, q.2 - p.2) k))) (latScale (n : ℤ) p) =
      latAdd b (latScale (n : ℤ) k) := by
    conv_rhs => rw [← hb]
    change latAdd (latAdd (liftSite (projTorus n b)) (latScale (n : ℤ) (latAdd k (q.1 - p.1, q.2 - p.2))))
      (latScale (n : ℤ) p) = _
    refine Prod.ext ?_ ?_ <;> simp only [latAdd, latScale] <;> ring
  rw [ha, h2] at h1
  exact h1.symm

/-- The sum over the images of a kernel that is invariant under translations and under the symmetries of the
square is invariant under every turn of the torus. -/
lemma vac_fold_turn {n : ℕ} [NeZero n] (J : LatticeSite → LatticeSite → ℝ)
    (hJ : ∀ c x y, J (latAdd x c) (latAdd y c) = J x y)
    (hJg : ∀ g x y, J (squareSym g x) (squareSym g y) = J x y) (κ : ZMod n) (g : Fin 8) (x y : TorusSite n) :
    ∑' k : LatticeSite, J (liftSite (squareAct κ g x)) (latAdd (liftSite (squareAct κ g y)) (latScale (n : ℤ) k)) =
      ∑' k : LatticeSite, J (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k)) := by
  let c : LatticeSite := liftSite (squareAct κ g (0 : TorusSite n))
  have hlift : ∀ z : TorusSite n, projTorus n (liftSite z) = z := fun z => by
    refine Prod.ext ?_ ?_ <;> simp [projTorus, liftSite]
  have hproj : ∀ z : TorusSite n, projTorus n (latAdd (squareSym g (liftSite z)) c) = squareAct κ g z := by
    intro z
    have h1 : projTorus n (latAdd (squareSym g (liftSite z)) c) =
        projTorus n (squareSym g (liftSite z)) + projTorus n c := by
      refine Prod.ext ?_ ?_ <;> simp [projTorus, latAdd]
    have h2 := vac_act_add κ g (0 : TorusSite n) z
    rw [zero_add] at h2
    rw [h1, vac_proj_sym, hlift, hlift, h2, add_comm]
  rw [← hproj x, ← hproj y, vac_fold_lift J hJ, ← (vac_turn (0 : ℤ) g).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [vac_turn_apply, ← vac_squareSym_eq]
  have h3 : latAdd (latAdd (squareSym g (liftSite y)) c) (latScale (n : ℤ) (squareSym g k)) =
      latAdd (squareSym g (latAdd (liftSite y) (latScale (n : ℤ) k))) c := by
    fin_cases g <;> refine Prod.ext ?_ ?_ <;> simp only [latAdd, latScale, squareSym] <;> ring
  rw [h3, hJ, hJg]

lemma vac_latDist_square (g : Fin 8) (a b : LatticeSite) :
    latDist (squareSym g a) (squareSym g b) = latDist a b := by
  have key : ∀ u v : ℤ, |(-u) - (-v)| = |u - v| := fun u v => by
    rw [show -u - -v = -(u - v) by ring, abs_neg]
  unfold latDist
  fin_cases g <;> simp only [squareSym, key] <;> first | rfl | (congr 1; exact add_comm _ _)

lemma vac_torusQstarQ_turn {m L : ℕ} [NeZero m] [NeZero L] (hL : 6 ≤ L) (g : Fin 8) (a b : TorusSite (m * L)) :
    torusQstarQ L m (fineTurn m L g a) (fineTurn m L g b) = torusQstarQ L m a b := by
  unfold torusQstarQ
  rw [← (vac_turn (0 : ZMod m) g).sum_comp]
  exact Finset.sum_congr rfl fun Y _ => by
    rw [vac_turn_apply]
    exact congrArg₂ (· * ·) (vac_torusQ_turn hL g Y a) (vac_torusQ_turn hL g Y b)

/-- The cut precision commutes with the turns of the fine torus. -/
lemma vac_cutPrec_turn {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m R : ℕ) [NeZero m] (g : Fin 8)
    (x y : TorusSite (m * L)) :
    cutPrec fam h m R (fineTurn m L g x) (fineTurn m L g y) = cutPrec fam h m R x y := by
  refine congrArg₂ (· + ·) ?_ (vac_torusQstarQ_turn hL g x y)
  refine vac_fold_turn (fun a b => if latDist a b ≤ 4 * (kernelRange R : ℝ) then fam.K h a b else 0)
    (fun c a b => ?_) (fun g a b => ?_) _ g x y
  · rw [latDist_shift_sfs, (fam_trans_inv hL fam h).1 c a b]
  · rw [vac_latDist_square, vac_famK_square hL]

/-- The window covariance commutes with the turns of the fine torus. -/
lemma vac_windowCov_turn {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m R : ℕ) [NeZero m] (g : Fin 8)
    (x y : TorusSite (m * L)) :
    windowCov fam h m R (fineTurn m L g x) (fineTurn m L g y) = windowCov fam h m R x y := by
  let π : {z // z ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L)))} ≃
      {z // z ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L)))} :=
    (vac_turn ((L - 1 : ℕ) : ZMod (m * L)) g).subtypeEquiv fun a => by simp [holeExteriorSites]
  let B : Matrix {z // z ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L)))}
      {z // z ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L)))} ℝ :=
    fun a b => cutPrec fam h m R a.1 b.1
  have hB : ∀ a b, B (π a) (π b) = B a b := fun a b => vac_cutPrec_turn hL fam h m R g a.1 b.1
  have hW : ∀ a x, π a ∈ holeExtWindow m L ∅ (kernelRange R : ℝ) (π x) ↔
      a ∈ holeExtWindow m L ∅ (kernelRange R : ℝ) x := by
    intro a x
    simp only [holeExtWindow, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_of_eq (congrArg (· ≤ (kernelRange R : ℝ)) (vac_torusL1Dist_turn _ g x.1 a.1))
  have key := vac_windowInv_perm B
    (holeExtWindow m L ∅ (kernelRange R : ℝ)) π hB hW
  unfold windowCov
  exact congrArg (fun r : ℝ => 1 / 2 * r) (congrArg₂ (· + ·) (key ⟨x, _⟩ ⟨y, _⟩) (key ⟨y, _⟩ ⟨x, _⟩))

/-! ### 3. The Gaussian law -/

/-- Permutation of the coordinates. -/
noncomputable def vac_perm {ι : Type*} [Fintype ι] (π : ι ≃ ι) : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π.symm

lemma vac_perm_apply {ι : Type*} [Fintype ι] (π : ι ≃ ι) (Z : EuclideanSpace ℝ ι) (i : ι) :
    vac_perm π Z i = Z (π i) := by
  simp [vac_perm, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- A centered Gaussian law is invariant under a permutation that preserves its covariance. -/
lemma vac_gaussian_perm {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) (π : ι ≃ ι)
    (hS : ∀ i j, S (π i) (π j) = S i j) :
    (multivariateGaussian 0 S).map (vac_perm π) = multivariateGaussian 0 S := by
  by_cases hp : S.PosSemidef
  · refine Measure.ext_of_charFun ?_
    funext t
    have h1 : charFun ((multivariateGaussian 0 S).map (vac_perm π)) t =
        charFun (multivariateGaussian 0 S) ((vac_perm π).symm t) := by
      rw [charFun_apply, charFun_apply,
        integral_map (vac_perm π).continuous.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only
      rw [(vac_perm π).inner_map_eq_flip]
    rw [h1, charFun_multivariateGaussian hp, charFun_multivariateGaussian hp]
    have h2 : ∀ i, ((vac_perm π).symm t) (π i) = t i := fun i => by
      rw [← vac_perm_apply, LinearIsometryEquiv.apply_symm_apply]
    have h3 : ((vac_perm π).symm t).ofLp ⬝ᵥ S *ᵥ ((vac_perm π).symm t).ofLp = t.ofLp ⬝ᵥ S *ᵥ t.ofLp := by
      simp only [dotProduct, Matrix.mulVec]
      rw [← π.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h2, ← π.sum_comp]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [h2, hS])
    rw [h3]
    simp
  · rw [multivariateGaussian_of_not_posSemidef _ hp, Measure.map_dirac' (vac_perm π).continuous.measurable,
      map_zero]

/-- Integrals against such a law are invariant. No measurability is needed. -/
lemma vac_integral_perm {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) (π : ι ≃ ι)
    (hS : ∀ i j, S (π i) (π j) = S i j) (f : EuclideanSpace ℝ ι → ℝ) :
    ∫ Z, f (vac_perm π Z) ∂(multivariateGaussian 0 S) = ∫ Z, f Z ∂(multivariateGaussian 0 S) := by
  conv_rhs => rw [← vac_gaussian_perm S π hS]
  exact ((vac_perm π).toHomeomorph.measurableEmbedding.integral_map f).symm

end PCMMassGap
