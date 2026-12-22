-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionFourFreshNorm30B
import Mathlib

/-!
# Section 4: lifting torus sums to the plane

A sum over a torus against a periodized kernel is a sum over the plane against the kernel itself. The
fine torus splits into the blocks over the coarse sites, and the averaging kernel only sees one block.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-- The fine torus site at offset `x` from the corner of the block over the coarse site `O`. -/
def blkSite (L n : ℕ) [NeZero n] (O : TorusSite n) (x : LatticeSite) : TorusSite (n * L) :=
  projTorus (n * L) (latAdd (latScale (L : ℤ) (liftSite O)) x)

lemma latAdd_comm_sff (a b : LatticeSite) : latAdd a b = latAdd b a := by
  unfold latAdd; ext <;> simp [add_comm]

lemma projTorus_add_sff (n : ℕ) (a b : LatticeSite) :
    projTorus n (latAdd a b) = projTorus n a + projTorus n b := by
  unfold projTorus latAdd; ext <;> simp

lemma projTorus_liftSite_sff (n : ℕ) [NeZero n] (Y : TorusSite n) : projTorus n (liftSite Y) = Y := by
  unfold projTorus liftSite; ext <;> simp

/-- Translation of the plane. -/
def latShift (a : LatticeSite) : LatticeSite ≃ LatticeSite where
  toFun := fun u => latAdd a u
  invFun := fun y => (y.1 - a.1, y.2 - a.2)
  left_inv := fun u => by simp [latAdd]
  right_inv := fun y => by simp [latAdd]

/-- A sum over the plane of a kernel row against a periodic function, sorted by torus sites. -/
lemma hasSum_periodize_sff {n : ℕ} [NeZero n] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {g : LatticeSite → ℝ} (hg : Summable (fun y => |g y|)) (v : TorusSite n → G) :
    HasSum (fun y => g y • v (projTorus n y))
      (∑ Y : TorusSite n, (∑' k : LatticeSite, g (latAdd (liftSite Y) (latScale (n : ℤ) k))) • v Y) := by
  let B : ℝ := ∑ Y : TorusSite n, ‖v Y‖
  have hv : ∀ Y, ‖v Y‖ ≤ B := fun Y =>
    Finset.single_le_sum (f := fun Y' : TorusSite n => ‖v Y'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ Y)
  have hs : Summable (fun y => g y • v (projTorus n y)) :=
    Summable.of_norm_bounded (hg.mul_right B) fun y => by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hv _) (abs_nonneg _)
  have hcomp : Summable (fun c : TorusSite n × LatticeSite =>
      g (torusLatticeEquiv n c) • v (projTorus n (torusLatticeEquiv n c))) :=
    (torusLatticeEquiv n).summable_iff.mpr hs
  have hgc : Summable (fun c : TorusSite n × LatticeSite => g (torusLatticeEquiv n c)) :=
    (torusLatticeEquiv n).summable_iff.mpr (Summable.of_abs hg)
  refine (hs.hasSum_iff).mpr ?_
  rw [← (torusLatticeEquiv n).tsum_eq (fun y => g y • v (projTorus n y)),
    hcomp.tsum_prod' (fun Y => hcomp.prod_factor Y), tsum_fintype (β := TorusSite n)]
  refine Finset.sum_congr rfl fun Y _ => ?_
  have hproj : ∀ k : LatticeSite, projTorus n (torusLatticeEquiv n (Y, k)) = Y := fun k => by
    change projTorus n (latAdd (liftSite Y) (latScale (n : ℤ) k)) = Y
    rw [projTorus_add_sff, projTorus_liftSite_sff]
    unfold projTorus latScale; ext <;> simp
  simp_rw [hproj]
  rw [(hgc.prod_factor Y).tsum_smul_const]
  rfl

private lemma liftSite_projTorus_add_sff (n : ℕ) [NeZero n] (x : LatticeSite) :
    latAdd (liftSite (projTorus n x)) (latScale (n : ℤ) (x.1 / (n : ℤ), x.2 / (n : ℤ))) = x := by
  have hn : (0 : ℤ) < (n : ℤ) := by exact_mod_cast NeZero.pos n
  have h1 : ∀ a : ℤ, ((ZMod.val (a : ZMod n) : ℕ) : ℤ) + (n : ℤ) * (a / (n : ℤ)) = a := fun a => by
    have hv : ((ZMod.val (a : ZMod n) : ℕ) : ℤ) = a % (n : ℤ) := by
      have hnn : 0 ≤ a % (n : ℤ) := Int.emod_nonneg a hn.ne'
      have hlt : a % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos a hn
      have heq : (a : ZMod n) = (((a % (n : ℤ)).toNat : ℕ) : ZMod n) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
        have hdiv : a = (n : ℤ) * (a / (n : ℤ)) + a % (n : ℤ) := (Int.mul_ediv_add_emod a (n : ℤ)).symm
        conv_lhs => rw [hdiv]
        rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_add]
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg hnn]
    rw [hv, add_comm]; exact Int.mul_ediv_add_emod a (n : ℤ)
  unfold latAdd latScale liftSite projTorus
  ext <;> dsimp only [] <;> exact h1 _

private lemma torusK_projTorus_eq_tsum_sff {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h u : ℕ) [NeZero u]
    (x y : LatticeSite) :
    torusK fam h (u * L) (projTorus (u * L) x) (projTorus (u * L) y) =
      ∑' k : LatticeSite, fam.K h x (latAdd y (latScale ((u * L : ℕ) : ℤ) k)) := by
  unfold torusK
  let N : ℕ := u * L
  let qx : LatticeSite := (x.1 / (N : ℤ), x.2 / (N : ℤ))
  let qy : LatticeSite := (y.1 / (N : ℤ), y.2 / (N : ℤ))
  have hx : latAdd (liftSite (projTorus N x)) (latScale (N : ℤ) qx) = x :=
    liftSite_projTorus_add_sff N x
  have hy : latAdd (liftSite (projTorus N y)) (latScale (N : ℤ) qy) = y :=
    liftSite_projTorus_add_sff N y
  let eShift : LatticeSite ≃ LatticeSite :=
    { toFun := fun k => (k.1 + qx.1 - qy.1, k.2 + qx.2 - qy.2)
      invFun := fun k => (k.1 - qx.1 + qy.1, k.2 - qx.2 + qy.2)
      left_inv := fun ⟨a, b⟩ => by apply Prod.ext <;> dsimp only [] <;> ring
      right_inv := fun ⟨a, b⟩ => by apply Prod.ext <;> dsimp only [] <;> ring }
  rw [← eShift.tsum_eq (fun k => fam.K h x (latAdd y (latScale (N : ℤ) k)))]
  refine tsum_congr fun k => ?_
  have hK_inv := (fam_trans_inv hL fam h).1 (latScale (N : ℤ) qx)
    (liftSite (projTorus N x)) (latAdd (liftSite (projTorus N y)) (latScale (N : ℤ) k))
  rw [← hK_inv]
  have h2 : latAdd (latAdd (liftSite (projTorus N y)) (latScale (N : ℤ) k))
      (latScale (N : ℤ) qx) =
      latAdd y (latScale (N : ℤ) (eShift k)) := by
    have h2' : latAdd (latAdd (liftSite (projTorus N y)) (latScale (N : ℤ) k))
        (latScale (N : ℤ) qx) =
        latAdd (latAdd (liftSite (projTorus N y)) (latScale (N : ℤ) qy))
          (latScale (N : ℤ) (eShift k)) := by
      apply Prod.ext <;> dsimp only [latAdd, latScale, eShift, Equiv.coe_fn_mk, N] <;> push_cast <;> ring
    rw [h2', hy]
  rw [hx, h2]

section lift

variable {L : ℕ} [NeZero L] (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
  (h n : ℕ) [NeZero n]

omit [NeZero L] in
lemma summable_abs_P_sff (x : LatticeSite) : Summable (fun y : LatticeSite => |fam.P h x y|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun y => le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg fam.hm_op.le (siteDistToCoarse_nonneg_sfb L x y))))
    (summable_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 x))

omit [NeZero L] in
lemma tsum_abs_P_le_sff (x : LatticeSite) : ∑' y : LatticeSite, |fam.P h x y| ≤ fam.C0 :=
  Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) fun S =>
    (Finset.sum_le_sum fun y _ => le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg fam.hm_op.le (siteDistToCoarse_nonneg_sfb L x y)))).trans
      ((fam.P_row_bounds h).1 x S)

omit [NeZero L] in
lemma summable_abs_K_sff (x : LatticeSite) : Summable (fun y : LatticeSite => |fam.K h x y|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun y => le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg fam.hm_op.le (latDist_nonneg_sff x y)))) (fam_K_exp_tsum fam h x).1

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

include hL in
/-- Rows of the torus kernel `P` as plane sums around the coarse site `O`. -/
lemma hasSum_P_sff (O : TorusSite n) (x : LatticeSite) (v : TorusSite n → G) :
    HasSum (fun u => fam.P h x u • v (O + projTorus n u))
      (∑ Y : TorusSite n, torusP fam h n (blkSite L n O x) Y • v Y) := by
  let X : LatticeSite := latAdd (latScale (L : ℤ) (liftSite O)) x
  have h1 := hasSum_periodize_sff (summable_abs_P_sff fam h X) v
  have hval : (∑ Y : TorusSite n, (∑' k : LatticeSite, fam.P h X (latAdd (liftSite Y) (latScale (n : ℤ) k))) • v Y) =
      ∑ Y : TorusSite n, torusP fam h n (blkSite L n O x) Y • v Y := by
    refine Finset.sum_congr rfl fun Y _ => ?_
    have hP := torusP_projTorus_eq_tsum hL fam h n X (liftSite Y)
    rw [projTorus_liftSite_sff] at hP
    rw [← hP]; rfl
  rw [hval] at h1
  have h2 := (latShift (liftSite O)).hasSum_iff.mpr h1
  have hfun : (fun u => fam.P h x u • v (O + projTorus n u)) =
      (fun y => fam.P h X y • v (projTorus n y)) ∘ latShift (liftSite O) := by
    funext u
    change fam.P h x u • v (O + projTorus n u) =
      fam.P h (latAdd (latScale (L : ℤ) (liftSite O)) x) (latAdd (liftSite O) u) •
        v (projTorus n (latAdd (liftSite O) u))
    rw [projTorus_add_sff, projTorus_liftSite_sff, latAdd_comm_sff _ x, latAdd_comm_sff _ u,
      (fam_trans_inv hL fam h).2.2]
  rw [hfun]; exact h2

include hL in
/-- Rows of the torus kernel `K` as plane sums around a fine site. -/
lemma hasSum_K_sff (O : TorusSite n) (x : LatticeSite) (v : TorusSite (n * L) → G) :
    HasSum (fun u => fam.K h x u • v (blkSite L n O u))
      (∑ j : TorusSite (n * L), torusK fam h (n * L) (blkSite L n O x) j • v j) := by
  let X : LatticeSite := latAdd (latScale (L : ℤ) (liftSite O)) x
  have h1 := hasSum_periodize_sff (summable_abs_K_sff fam h X) v
  have hval : (∑ Y : TorusSite (n * L),
        (∑' k : LatticeSite, fam.K h X (latAdd (liftSite Y) (latScale ((n * L : ℕ) : ℤ) k))) • v Y) =
      ∑ Y : TorusSite (n * L), torusK fam h (n * L) (blkSite L n O x) Y • v Y := by
    refine Finset.sum_congr rfl fun Y _ => ?_
    have hK := torusK_projTorus_eq_tsum_sff hL fam h n X (liftSite Y)
    rw [projTorus_liftSite_sff] at hK
    rw [← hK]; rfl
  rw [hval] at h1
  have h2 := (latShift (latScale (L : ℤ) (liftSite O))).hasSum_iff.mpr h1
  have hfun : (fun u => fam.K h x u • v (blkSite L n O u)) =
      (fun y => fam.K h X y • v (projTorus (n * L) y)) ∘ latShift (latScale (L : ℤ) (liftSite O)) := by
    funext u
    change fam.K h x u • v (blkSite L n O u) =
      fam.K h (latAdd (latScale (L : ℤ) (liftSite O)) x) (latAdd (latScale (L : ℤ) (liftSite O)) u) •
        v (blkSite L n O u)
    rw [latAdd_comm_sff _ x, latAdd_comm_sff _ u, (fam_trans_inv hL fam h).1]
  rw [hfun]; exact h2

end lift

private def torusBlockProdEquiv_sff (m L : ℕ) [NeZero m] [NeZero L] :
    TorusSite m × (Fin L × Fin L) ≃ TorusSite (m * L) where
  toFun := fun p =>
    (((p.1.1.val * L + p.2.1.val : ℕ) : ZMod (m * L)),
     ((p.1.2.val * L + p.2.2.val : ℕ) : ZMod (m * L)))
  invFun := fun x =>
    ((((x.1.val / L : ℕ) : ZMod m), ((x.2.val / L : ℕ) : ZMod m)),
     (⟨x.1.val % L, Nat.mod_lt _ (NeZero.pos L)⟩,
      ⟨x.2.val % L, Nat.mod_lt _ (NeZero.pos L)⟩))
  left_inv := fun ⟨⟨y1, y2⟩, ⟨a1, a2⟩⟩ => by
    have hL : 0 < L := NeZero.pos L
    have hy1 := y1.val_lt; have hy2 := y2.val_lt
    have ha1 := a1.isLt; have ha2 := a2.isLt
    have h1 : y1.val * L + a1.val < m * L := by nlinarith
    have h2 : y2.val * L + a2.val < m * L := by nlinarith
    apply Prod.ext
    · apply Prod.ext
      · apply ZMod.val_injective m
        change ZMod.val (((ZMod.val ((y1.val * L + a1.val : ℕ) : ZMod (m * L)) / L : ℕ) : ZMod m)) = y1.val
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt h1, mul_comm y1.val L, Nat.mul_add_div hL,
          Nat.div_eq_of_lt ha1, add_zero, Nat.mod_eq_of_lt hy1]
      · apply ZMod.val_injective m
        change ZMod.val (((ZMod.val ((y2.val * L + a2.val : ℕ) : ZMod (m * L)) / L : ℕ) : ZMod m)) = y2.val
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt h2, mul_comm y2.val L, Nat.mul_add_div hL,
          Nat.div_eq_of_lt ha2, add_zero, Nat.mod_eq_of_lt hy2]
    · apply Prod.ext <;> apply Fin.ext
      · change (ZMod.val ((y1.val * L + a1.val : ℕ) : ZMod (m * L))) % L = a1.val
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha1]
      · change (ZMod.val ((y2.val * L + a2.val : ℕ) : ZMod (m * L))) % L = a2.val
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha2]
  right_inv := fun ⟨x1, x2⟩ => by
    have hL : 0 < L := NeZero.pos L
    have hd1 : x1.val / L < m := Nat.div_lt_of_lt_mul (by have := x1.val_lt; nlinarith)
    have hd2 : x2.val / L < m := Nat.div_lt_of_lt_mul (by have := x2.val_lt; nlinarith)
    have hx1 : x1.val / L * L + x1.val % L = x1.val := by have := Nat.div_add_mod x1.val L; linarith
    have hx2 : x2.val / L * L + x2.val % L = x2.val := by have := Nat.div_add_mod x2.val L; linarith
    ext
    · change (((ZMod.val ((x1.val / L : ℕ) : ZMod m) * L + x1.val % L : ℕ) : ZMod (m * L))) = x1
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd1, hx1, ZMod.natCast_zmod_val]
    · change (((ZMod.val ((x2.val / L : ℕ) : ZMod m) * L + x2.val % L : ℕ) : ZMod (m * L))) = x2
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd2, hx2, ZMod.natCast_zmod_val]

section blocks

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- The block over the origin, listed by its two offsets. -/
lemma sum_anchor_eq_sff {α : Type*} [AddCommMonoid α] (f : LatticeSite → α) :
    ∑ o ∈ blockAnchorSites L (0, 0), f o =
      ∑ p : Fin L × Fin L, f ((p.1.val : ℤ), (p.2.val : ℤ)) := by
  symm
  refine Finset.sum_bij (fun p _ => ((p.1.val : ℤ), (p.2.val : ℤ))) (fun p _ => ?_) (fun p _ p' _ hp => ?_)
    (fun o ho => ?_) (fun _ _ => rfl)
  · have h1 := p.1.isLt
    have h2 := p.2.isLt
    simp only [blockAnchorSites, Finset.mem_product, Finset.mem_Ico]
    omega
  · have h1 := congrArg Prod.fst hp
    have h2 := congrArg Prod.snd hp
    dsimp only at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · have h1 := mem_blockAnchorSites ho
    refine ⟨(⟨o.1.toNat, by omega⟩, ⟨o.2.toNat, by omega⟩), Finset.mem_univ _, ?_⟩
    ext <;> dsimp only <;> omega

omit [NeZero L] in
lemma blkSite_eq_sff (n : ℕ) [NeZero n] (O : TorusSite n) (p : Fin L × Fin L) :
    blkSite L n O ((p.1.val : ℤ), (p.2.val : ℤ)) =
      (((O.1.val * L + p.1.val : ℕ) : ZMod (n * L)), ((O.2.val * L + p.2.val : ℕ) : ZMod (n * L))) := by
  unfold blkSite projTorus latAdd latScale liftSite
  ext <;> push_cast <;> ring

/-- A sum over the fine torus, sorted by blocks. -/
lemma sum_fine_eq_sff {α : Type*} [AddCommMonoid α] (n : ℕ) [NeZero n] (f : TorusSite (n * L) → α) :
    ∑ i, f i = ∑ O : TorusSite n, ∑ o ∈ blockAnchorSites L (0, 0), f (blkSite L n O o) := by
  rw [← (torusBlockProdEquiv_sff n L).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun O _ => ?_
  rw [sum_anchor_eq_sff fun o => f (blkSite L n O o)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [blkSite_eq_sff]; rfl

omit [NeZero L] in
lemma blockAvgKernel_nonneg_sff (w x : LatticeSite) :
    0 ≤ blockAvgKernel smoothL5Profile1D L w x := by
  unfold blockAvgKernel
  split_ifs with h
  · unfold blockAvgWeight
    exact div_nonneg (mul_nonneg (smoothL5Profile1D.nonneg _) (smoothL5Profile1D.nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (smoothL5Profile1D.nonneg _) (smoothL5Profile1D.nonneg _))
  · exact le_rfl

omit [NeZero L] in
lemma blockAvgKernel_bump_sff (hL : 6 ≤ L) (p : Fin L × Fin L) :
    blockAvgKernel smoothL5Profile1D L (0, 0) ((p.1.val : ℤ), (p.2.val : ℤ)) = smoothL5BumpWeight L p := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  unfold blockAvgKernel
  rw [ite_eq_left (by dsimp only; omega)]
  simp only [mul_zero, sub_zero, Int.toNat_natCast]
  exact blockAvgWeight_smoothL5Profile1D_eq hL p

omit [NeZero L] in
lemma blockAvgKernel_sum_one_sff (hL : 6 ≤ L) :
    ∑ o ∈ blockAnchorSites L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) o = 1 := by
  rw [sum_anchor_eq_sff]
  simp_rw [blockAvgKernel_bump_sff hL]
  exact smoothL5BumpWeight_sum L hL

/-- The torus averaging kernel only sees the block over its coarse site. -/
lemma torusQ_sum_sff (hL : 6 ≤ L) (n : ℕ) [NeZero n] {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (O : TorusSite n) (g : TorusSite (n * L) → α) :
    ∑ i, torusQ smoothL5Profile1D L n O i • g i =
      ∑ o ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o • g (blkSite L n O o) := by
  classical
  have hpt : ∀ i, torusQ smoothL5Profile1D L n O i =
      ∑ p : Fin L × Fin L, smoothL5BumpWeight L p *
        (if blkSite L n O ((p.1.val : ℤ), (p.2.val : ℤ)) = i then 1 else 0) := fun i => by
    have h1 := torusQ_apply_eq hL n O (fun j => if j = i then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [blkSite_eq_sff]; split_ifs <;> simp
  rw [sum_anchor_eq_sff]
  simp_rw [blockAvgKernel_bump_sff hL, hpt, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (blkSite L n O ((p.1.val : ℤ), (p.2.val : ℤ)))]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · intro hi; exact absurd (Finset.mem_univ _) hi

end blocks

end PCMMassGap
