-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionFourFreshLift30B
import Mathlib

/-!
# Section 4: the fresh quadratic list on a field with values in a Hilbert space

A field `F` on the coarse torus with values in a Hilbert space carries its covariance as its inner
products. For one anchor `O` the increments of `F` are paired with the fresh quadratic list. The result
is an explicit expression in the vectors `Y_i = ∑ P(i, y) F(y)` over the block of `O`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

section pairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The linear list `α` sums absolutely, and pairs with the vectors `d` to `s`. -/
def LRep (d : LatticeSite → E) (α : LatticeSite → ℝ) (s : E) : Prop :=
  Summable (fun u => |α u|) ∧ HasSum (fun u => α u • d u) s

/-- The quadratic list `c` pairs with the inner products of the vectors `d` to `q`. -/
def QRep (d : LatticeSite → E) (c : LatticeSite × LatticeSite → ℝ) (q : ℝ) : Prop :=
  HasSum (fun p => c p * inner ℝ (d p.1) (d p.2)) q

variable {d : LatticeSite → E}

omit [CompleteSpace E] in
lemma LRep.add {α β : LatticeSite → ℝ} {s t : E} (hα : LRep d α s) (hβ : LRep d β t) :
    LRep d (fun u => α u + β u) (s + t) :=
  ⟨Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun _ => abs_add_le _ _) (hα.1.add hβ.1), by
    simpa only [add_smul] using hα.2.add hβ.2⟩

omit [CompleteSpace E] in
lemma LRep.smul {α : LatticeSite → ℝ} {s : E} (c : ℝ) (hα : LRep d α s) :
    LRep d (fun u => c * α u) (c • s) :=
  ⟨by simpa only [abs_mul] using hα.1.mul_left |c|, by simpa only [mul_smul] using hα.2.const_smul c⟩

omit [CompleteSpace E] in
lemma LRep.sum {κ : Type*} (S : Finset κ) {α : κ → LatticeSite → ℝ} {s : κ → E}
    (h : ∀ k ∈ S, LRep d (α k) (s k)) : LRep d (fun u => ∑ k ∈ S, α k u) (∑ k ∈ S, s k) := by
  refine ⟨Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun _ => Finset.abs_sum_le_sum_abs _ _)
    (summable_sum fun k hk => (h k hk).1), ?_⟩
  simp only [Finset.sum_smul]
  exact hasSum_sum fun k hk => (h k hk).2

omit [CompleteSpace E] in
lemma LRep.sub {α β : LatticeSite → ℝ} {s t : E} (hα : LRep d α s) (hβ : LRep d β t) :
    LRep d (fun u => α u - β u) (s - t) := by
  have h := hα.add (hβ.smul (-1))
  simpa [sub_eq_add_neg] using h

omit [CompleteSpace E] in
lemma QRep.add {a b : LatticeSite × LatticeSite → ℝ} {s t : ℝ} (ha : QRep d a s) (hb : QRep d b t) :
    QRep d (fun p => a p + b p) (s + t) := by
  unfold QRep at *; simpa only [add_mul] using HasSum.add ha hb

omit [CompleteSpace E] in
lemma QRep.sub {a b : LatticeSite × LatticeSite → ℝ} {s t : ℝ} (ha : QRep d a s) (hb : QRep d b t) :
    QRep d (fun p => a p - b p) (s - t) := by
  unfold QRep at *; simpa only [sub_mul] using HasSum.sub ha hb

omit [CompleteSpace E] in
lemma QRep.smul {a : LatticeSite × LatticeSite → ℝ} {s : ℝ} (c : ℝ) (ha : QRep d a s) :
    QRep d (fun p => c * a p) (c * s) := by
  unfold QRep at *; simpa only [mul_assoc] using HasSum.mul_left c ha

omit [CompleteSpace E] in
lemma QRep.sum {κ : Type*} (S : Finset κ) {a : κ → LatticeSite × LatticeSite → ℝ} {s : κ → ℝ}
    (h : ∀ k ∈ S, QRep d (a k) (s k)) : QRep d (fun p => ∑ k ∈ S, a k p) (∑ k ∈ S, s k) := by
  unfold QRep at *
  simp only [Finset.sum_mul]
  exact hasSum_sum h

omit [CompleteSpace E] in
/-- Products of linear lists pair to the inner product. -/
lemma LRep.tensor {α β : LatticeSite → ℝ} {s t : E} {m : ℝ} (hd : ∀ u, ‖d u‖ ≤ m)
    (hα : LRep d α s) (hβ : LRep d β t) :
    QRep d (fun p => α p.1 * β p.2) (inner ℝ s t) := by
  have hm : 0 ≤ m := (norm_nonneg _).trans (hd (0, 0))
  have hs : Summable (fun p : LatticeSite × LatticeSite => α p.1 * β p.2 * inner ℝ (d p.1) (d p.2)) := by
    refine Summable.of_norm_bounded
      ((hα.1.mul_of_nonneg hβ.1 (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).mul_right (m * m))
      fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hd _) (hd _) (norm_nonneg _) hm)
  have hfib : ∀ u, HasSum (fun v => α u * β v * inner ℝ (d u) (d v)) (inner ℝ (α u • d u) t) := fun u => by
    have h1 := (innerSL ℝ (α u • d u)).hasSum hβ.2
    have he : (fun v => α u * β v * inner ℝ (d u) (d v)) =
        fun v => innerSL ℝ (α u • d u) (β v • d v) := by
      funext v
      rw [innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right]; ring
    rw [he]; exact h1
  have h2 := hs.hasSum.prod_fiberwise hfib
  have h3 : HasSum (fun u => inner ℝ (α u • d u) t) (inner ℝ s t) := by
    have h1 := (innerSL ℝ t).hasSum hα.2
    have he : (fun u => inner ℝ (α u • d u) t) = fun u => innerSL ℝ t (α u • d u) := by
      funext u; rw [innerSL_apply_apply, real_inner_comm]
    have hv : inner ℝ s t = innerSL ℝ t s := by rw [innerSL_apply_apply, real_inner_comm]
    rw [he, hv]; exact h1
  have h4 := hs.hasSum
  rwa [h2.unique h3] at h4

omit [CompleteSpace E] in
/-- The diagonal embedding of a linear list pairs with the squares. -/
lemma QRep.diag {α : LatticeSite → ℝ} {q : ℝ} (h : HasSum (fun u => α u * inner ℝ (d u) (d u)) q) :
    QRep d (fun p => if p.1 = p.2 then α p.1 else 0) q := by
  let dg : LatticeSite → LatticeSite × LatticeSite := fun u => (u, u)
  have hinj : Function.Injective dg := fun _ _ h => congrArg Prod.fst h
  refine (hinj.hasSum_iff ?_).mp ?_
  · rintro ⟨a, b⟩ hnot
    have hne : a ≠ b := fun hab => hnot ⟨a, by simp [dg, hab]⟩
    simp [hne]
  · have he : (fun p : LatticeSite × LatticeSite =>
        (if p.1 = p.2 then α p.1 else 0) * inner ℝ (d p.1) (d p.2)) ∘ dg =
        fun u => α u * inner ℝ (d u) (d u) := by funext u; simp [dg]
    rw [he]; exact h

omit [CompleteSpace E] in
/-- A kernel sum of squares of linear lists pairs to the kernel sum of the squared norms. -/
lemma QRep.ktsum {k : LatticeSite → ℝ} (hk : Summable (fun j => |k j|))
    {a : LatticeSite → LatticeSite → ℝ} {s : LatticeSite → E} {A m : ℝ} (hd : ∀ u, ‖d u‖ ≤ m)
    (ha : ∀ j, LRep d (a j) (s j)) (hA : ∀ j, ∑' u, |a j u| ≤ A) :
    QRep d (fun p => ∑' j, k j * (a j p.1 * a j p.2)) (∑' j, k j * inner ℝ (s j) (s j)) := by
  have hm : 0 ≤ m := (norm_nonneg _).trans (hd (0, 0))
  have hnn : ∀ j, 0 ≤ ∑' u, |a j u| := fun j => tsum_nonneg fun _ => abs_nonneg _
  have hpair : ∀ j, Summable (fun p : LatticeSite × LatticeSite => |a j p.1| * |a j p.2|) := fun j =>
    (ha j).1.mul_of_nonneg (ha j).1 (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  let f : LatticeSite × (LatticeSite × LatticeSite) → ℝ := fun q =>
    k q.1 * (a q.1 q.2.1 * a q.1 q.2.2) * inner ℝ (d q.2.1) (d q.2.2)
  have hD : Summable (fun q : LatticeSite × (LatticeSite × LatticeSite) =>
      |k q.1| * (|a q.1 q.2.1| * |a q.1 q.2.2|) * (m * m)) := by
    refine (summable_prod_of_nonneg fun q => by positivity).mpr
      ⟨fun j => ((hpair j).mul_left |k j|).mul_right (m * m), ?_⟩
    refine Summable.of_nonneg_of_le (fun j => tsum_nonneg fun p => by positivity) (fun j => ?_)
      ((hk.mul_right (A * A)).mul_right (m * m))
    dsimp only
    rw [tsum_mul_right, tsum_mul_left, ← (ha j).1.tsum_mul_tsum (ha j).1 (hpair j)]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (by positivity)
    exact mul_le_mul (hA j) (hA j) (hnn j) ((hnn j).trans (hA j))
  have hs : Summable f := Summable.of_norm_bounded hD fun q => by
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hd _) (hd _) (norm_nonneg _) hm)
  have h1 : HasSum (fun j => k j * inner ℝ (s j) (s j)) (∑' q, f q) :=
    hs.hasSum.prod_fiberwise fun j => by
      have h2 := HasSum.mul_left (k j) ((ha j).tensor hd (ha j))
      simpa only [f, mul_assoc] using h2
  have h3 : HasSum (fun p : LatticeSite × LatticeSite =>
      (∑' j, k j * (a j p.1 * a j p.2)) * inner ℝ (d p.1) (d p.2)) (∑' q, f q) := by
    have h5 : HasSum (fun q : (LatticeSite × LatticeSite) × LatticeSite => f q.swap) (∑' q, f q) :=
      (Equiv.prodComm _ _).hasSum_iff.mpr hs.hasSum
    refine h5.prod_fiberwise fun p => ?_
    have h4 := (hs.prod_symm.prod_factor p).hasSum
    rw [← tsum_mul_right]; exact h4
  rw [h1.tsum_eq]; exact h3

end pairing

/-- The common form of one step of the fresh quadratic term around one anchor, in terms of its numbers
`a, p, t, u, X` and of the squares `D, |l|², r·l, |r|²`. -/
def freshCore (I : Finset LatticeSite) (c₁ c₂ : ℝ) (q a p : LatticeSite → ℝ) (t u X : ℝ)
    (Dq ll rl : LatticeSite → ℝ) (rr : ℝ) : ℝ :=
  c₁ * ((∑ i ∈ I, a i * Dq i) + (t - u) * rr + (2 * u - t) * ∑ i ∈ I, q i * ll i) -
    c₂ * (X + 2 * ∑ i ∈ I, q i * p i * (ll i + 2 * rl i))

section torusVectors

variable {L : ℕ} [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The predicted fine field `Y_i = ∑ P(i, y) F(y)`. -/
noncomputable def torY (F : TorusSite n → E) (i : TorusSite (n * L)) : E :=
  ∑ y : TorusSite n, torusP fam h n i y • F y

/-- The defect `|Y_i|² - ∑ P(i, y) |F(y)|²`. -/
noncomputable def torD (F : TorusSite n → E) (i : TorusSite (n * L)) : ℝ :=
  inner ℝ (torY fam h n F i) (torY fam h n F i) -
    ∑ y : TorusSite n, torusP fam h n i y * inner ℝ (F y) (F y)

/-- The block average of the predicted field. -/
noncomputable def torAvg (F : TorusSite n → E) (O : TorusSite n) : E :=
  ∑ i : TorusSite (n * L), torusQ smoothL5Profile1D L n O i • torY fam h n F i

/-- The bulk numbers `t = ∑ q_i C_ii`. -/
noncomputable def bulkT : ℝ :=
  ∑ i ∈ blockAnchorSites L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) i * fam.C_ker h i i

/-- The bulk numbers `u = ∑ q_i P(i, 0)`. -/
noncomputable def bulkU : ℝ :=
  ∑ i ∈ blockAnchorSites L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) i * fam.P h i (0, 0)

/-- The bulk numbers `a_i = ∑_j K_ij C_jj + q_i t`. -/
noncomputable def bulkA (i : LatticeSite) : ℝ :=
  (∑' j : LatticeSite, fam.K h i j * fam.C_ker h j j) +
    blockAvgKernel smoothL5Profile1D L (0, 0) i * bulkT fam h

/-- The bulk form of the term `∑ K_ij C_ij |Y_i - Y_j|²` over the block of `O`. -/
noncomputable def bulkX (F : TorusSite n → E) (O : TorusSite n) : ℝ :=
  ∑ i ∈ blockAnchorSites L (0, 0), ∑' j : LatticeSite, fam.K h i j * fam.C_ker h i j *
    inner ℝ (torY fam h n F (blkSite L n O i) - torY fam h n F (blkSite L n O j))
      (torY fam h n F (blkSite L n O i) - torY fam h n F (blkSite L n O j))

variable [CompleteSpace E] (hL : 6 ≤ L)

include hL

/-- The rows of `P` pair with the increments around `O` to `Y - F(O)`. -/
lemma lrep_P_sff (F : TorusSite n → E) (O : TorusSite n) (x : LatticeSite) :
    LRep (fun u => F (O + projTorus n u) - F O) (fam.P h x) (torY fam h n F (blkSite L n O x) - F O) := by
  refine ⟨summable_abs_P_sff fam h x, ?_⟩
  have h1 := hasSum_P_sff hL fam h n O x (fun Y => F Y - F O)
  have h2 : ∑ Y : TorusSite n, torusP fam h n (blkSite L n O x) Y • (F Y - F O) =
      torY fam h n F (blkSite L n O x) - F O := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, torusP_row_sum_one fam h n, one_smul]; rfl
  rwa [h2] at h1

omit [CompleteSpace E] in
lemma torAvg_eq_sff (F : TorusSite n → E) (O : TorusSite n) :
    torAvg fam h n F O = ∑ o ∈ blockAnchorSites L (0, 0),
      blockAvgKernel smoothL5Profile1D L (0, 0) o • torY fam h n F (blkSite L n O o) :=
  torusQ_sum_sff hL n O _

lemma lrep_freshKr_sff (F : TorusSite n → E) (O : TorusSite n) :
    LRep (fun u => F (O + projTorus n u) - F O) (freshKr fam h) (F O - torAvg fam h n F O) := by
  have h1 := (LRep.sum (blockAnchorSites L (0, 0)) fun o _ =>
    (lrep_P_sff fam h n hL F O o).smul (blockAvgKernel smoothL5Profile1D L (0, 0) o)).smul (-1)
  have h2 : (-1 : ℝ) • ∑ o ∈ blockAnchorSites L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) o •
      (torY fam h n F (blkSite L n O o) - F O) = F O - torAvg fam h n F O := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, blockAvgKernel_sum_one_sff hL, one_smul,
      ← torAvg_eq_sff fam h n hL, neg_one_smul, neg_sub]
  have h3 : freshKr fam h = fun u => (-1 : ℝ) * ∑ o ∈ blockAnchorSites L (0, 0),
      blockAvgKernel smoothL5Profile1D L (0, 0) o * fam.P h o u := by
    funext u; simp [freshKr]
  rw [h2] at h1; rw [h3]; exact h1

lemma lrep_freshKrel_sff (F : TorusSite n → E) (O : TorusSite n) (o : LatticeSite) :
    LRep (fun u => F (O + projTorus n u) - F O) (freshKrel fam h o)
      (torY fam h n F (blkSite L n O o) - torAvg fam h n F O) := by
  have h1 := (lrep_P_sff fam h n hL F O o).add (lrep_freshKr_sff fam h n hL F O)
  have h2 : torY fam h n F (blkSite L n O o) - F O + (F O - torAvg fam h n F O) =
      torY fam h n F (blkSite L n O o) - torAvg fam h n F O := by abel
  rw [h2] at h1; exact h1

omit hL [CompleteSpace E] [NeZero L] [NeZero n] [InnerProductSpace ℝ E] in
lemma norm_increment_le_sff {F : TorusSite n → E} {s : ℝ} (hF : ∀ y, ‖F y‖ ≤ s) (O : TorusSite n)
    (u : LatticeSite) : ‖F (O + projTorus n u) - F O‖ ≤ 2 * s :=
  (norm_sub_le _ _).trans (by linarith [hF (O + projTorus n u), hF O])

lemma qrep_freshKD_sff {F : TorusSite n → E} {s : ℝ} (hF : ∀ y, ‖F y‖ ≤ s) (O : TorusSite n)
    (o : LatticeSite) :
    QRep (fun u => F (O + projTorus n u) - F O) (fun p => freshKD fam h o p.1 p.2)
      (torD fam h n F (blkSite L n O o)) := by
  have h1 := (lrep_P_sff fam h n hL F O o).tensor (norm_increment_le_sff n hF O)
    (lrep_P_sff fam h n hL F O o)
  have h2 := hasSum_P_sff hL fam h n O o (fun Y => inner ℝ (F Y - F O) (F Y - F O))
  have h3 := QRep.diag (d := fun u => F (O + projTorus n u) - F O) (α := fam.P h o) h2
  have h4 : inner ℝ (torY fam h n F (blkSite L n O o) - F O) (torY fam h n F (blkSite L n O o) - F O) -
      ∑ Y : TorusSite n, torusP fam h n (blkSite L n O o) Y • inner ℝ (F Y - F O) (F Y - F O) =
      torD fam h n F (blkSite L n O o) := by
    have h5 : ∑ Y : TorusSite n, torusP fam h n (blkSite L n O o) Y • inner ℝ (F Y - F O) (F Y - F O) =
        ∑ Y : TorusSite n, torusP fam h n (blkSite L n O o) Y * inner ℝ (F Y) (F Y) -
          2 * inner ℝ (torY fam h n F (blkSite L n O o)) (F O) + inner ℝ (F O) (F O) := by
      have h6 : inner ℝ (torY fam h n F (blkSite L n O o)) (F O) =
          ∑ Y : TorusSite n, torusP fam h n (blkSite L n O o) Y * inner ℝ (F Y) (F O) := by
        unfold torY; rw [sum_inner]
        exact Finset.sum_congr rfl fun Y _ => real_inner_smul_left _ _ _
      have h7 : inner ℝ (F O) (F O) =
          ∑ Y : TorusSite n, torusP fam h n (blkSite L n O o) Y * inner ℝ (F O) (F O) := by
        rw [← Finset.sum_mul, torusP_row_sum_one fam h n, one_mul]
      rw [h6, h7, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [smul_eq_mul, real_inner_sub_sub_self]; ring
    rw [h5, real_inner_sub_sub_self]; unfold torD; ring
  rw [← h4]; exact h1.sub h3

/-- The fresh quadratic list, paired with the increments of `F` around the anchor `O`. -/
theorem qrep_S2_fresh_sff (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {F : TorusSite n → E} {s : ℝ} (hF : ∀ y, ‖F y‖ ≤ s) (O : TorusSite n) :
    QRep (fun u => F (O + projTorus n u) - F O) (S2_fresh_coeff M T fam h)
      (freshCore (blockAnchorSites L (0, 0)) (lieCasimirSqNorm T / (4 * (M.dim : ℝ)))
        (lieAnticommSqSum T / (16 * (M.dim : ℝ)))
        (blockAvgKernel smoothL5Profile1D L (0, 0)) (bulkA fam h) (fun i => fam.P h i (0, 0))
        (bulkT fam h) (bulkU fam h) (bulkX fam h n F O)
        (fun o => torD fam h n F (blkSite L n O o))
        (fun o => inner ℝ (torY fam h n F (blkSite L n O o) - torAvg fam h n F O)
          (torY fam h n F (blkSite L n O o) - torAvg fam h n F O))
        (fun o => inner ℝ (F O - torAvg fam h n F O)
          (torY fam h n F (blkSite L n O o) - torAvg fam h n F O))
        (inner ℝ (F O - torAvg fam h n F O) (F O - torAvg fam h n F O))) := by
  have hd := norm_increment_le_sff n hF O
  have hr := lrep_freshKr_sff fam h n hL F O
  have hl := lrep_freshKrel_sff fam h n hL F O
  have hS : QRep (fun u => F (O + projTorus n u) - F O) (fun p => freshKS fam h p.1 p.2)
      (∑ o ∈ blockAnchorSites L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) o *
        inner ℝ (torY fam h n F (blkSite L n O o) - torAvg fam h n F O)
          (torY fam h n F (blkSite L n O o) - torAvg fam h n F O)) := by
    have h1 := QRep.sum (blockAnchorSites L (0, 0)) fun o _ =>
      ((hl o).tensor hd (hl o)).smul (blockAvgKernel smoothL5Profile1D L (0, 0) o)
    simpa only [freshKS, mul_assoc] using h1
  have hC : ∀ x y, |fam.C_ker h x y| ≤ fam.C_cov := fun x y => by
    refine (fam.C_decay h x y).trans (mul_le_of_le_one_right fam.hC_cov (Real.exp_le_one_iff.mpr ?_))
    have := latDist_nonneg_sff x y
    unfold latDist at this
    nlinarith [fam.hm_C]
  have hX : ∀ o, QRep (fun u => F (O + projTorus n u) - F O)
      (fun p => ∑' j : LatticeSite, fam.K h o j * fam.C_ker h o j *
        ((fam.P h o p.1 - fam.P h j p.1) * (fam.P h o p.2 - fam.P h j p.2)))
      (∑' j : LatticeSite, fam.K h o j * fam.C_ker h o j *
        inner ℝ (torY fam h n F (blkSite L n O o) - torY fam h n F (blkSite L n O j))
          (torY fam h n F (blkSite L n O o) - torY fam h n F (blkSite L n O j))) := fun o => by
    refine QRep.ktsum (k := fun j => fam.K h o j * fam.C_ker h o j)
      (a := fun j u => fam.P h o u - fam.P h j u) (A := 2 * fam.C0) ?_ hd (fun j => ?_) (fun j => ?_)
    · refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_)
        ((summable_abs_K_sff fam h o).mul_right fam.C_cov)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC o j) (abs_nonneg _)
    · have h1 := (lrep_P_sff fam h n hL F O o).sub (lrep_P_sff fam h n hL F O j)
      rwa [sub_sub_sub_cancel_right] at h1
    · have so := summable_abs_P_sff fam h o
      have sj := summable_abs_P_sff fam h j
      have hle : ∀ u, |fam.P h o u - fam.P h j u| ≤ |fam.P h o u| + |fam.P h j u| := fun u => abs_sub _ _
      refine ((Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle (so.add sj)).tsum_le_tsum hle
        (so.add sj)).trans ?_
      rw [so.tsum_add sj]
      linarith [tsum_abs_P_le_sff fam h o, tsum_abs_P_le_sff fam h j]
  exact ((((QRep.sum _ fun o _ => (qrep_freshKD_sff fam h n hL hF O o).smul (bulkA fam h o)).add
      ((hr.tensor hd hr).smul (bulkT fam h - bulkU fam h))).add
      (hS.smul (2 * bulkU fam h - bulkT fam h))).smul _).sub
    (((QRep.sum _ fun o _ => hX o).add
      ((QRep.sum _ fun o _ => (((hl o).tensor hd (hl o)).add ((hr.tensor hd (hl o)).smul 2)).smul
        (blockAvgKernel smoothL5Profile1D L (0, 0) o * fam.P h o (0, 0))).smul 2)).smul _)

end torusVectors

end PCMMassGap
