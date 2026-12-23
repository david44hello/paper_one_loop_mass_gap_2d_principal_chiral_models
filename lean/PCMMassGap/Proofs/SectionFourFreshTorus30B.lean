-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionFourFreshPair30B
import Mathlib

/-!
# Section 4: the fresh quadratic term on the torus

`torusFreshQuadForm` is the quadratic term of one integration step, with the colors already traced
out. It splits into blocks. On each block it has the same form `freshCore` as the bulk list, with the
covariance of the torus in place of the covariance of the plane.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

section form

variable {L : ℕ} [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The fresh quadratic term of one integration step for a field with values in a Hilbert space, with
color constants `J` and `W`. -/
noncomputable def torusFreshQuadForm (J W : ℝ) (F : TorusSite n → E) : ℝ :=
  let Q := torusQ smoothL5Profile1D L n
  let P := torusP fam h n
  let C := torusC fam h n
  let A : TorusSite (n * L) → TorusSite (n * L) → ℝ :=
    fun i j => torusK fam h (n * L) i j + ∑ w : TorusSite n, Q w i * Q w j
  let Y := torY fam h n F
  let u : TorusSite n → ℝ := fun y => ∑ i, Q y i * P i y
  let t : TorusSite n → ℝ := fun y => ∑ i, Q y i * C i i
  let r : TorusSite n → E := fun y => F y - torAvg fam h n F y
  let l : TorusSite n → TorusSite (n * L) → E := fun y i => Y i - torAvg fam h n F y
  (∑ i, ∑ j, A i j * (C j j * (J * torD fam h n F i))) / 4 -
    (1 / 16 : ℝ) * ∑ i, ∑ j, A i j * (C i j * (W * inner ℝ (Y i - Y j) (Y i - Y j))) +
    (1 / 8 : ℝ) * ∑ y : TorusSite n,
      (2 * (t y - u y) * (J * inner ℝ (r y) (r y)) +
        2 * (2 * u y - t y) * (J * ∑ i, Q y i * inner ℝ (l y i) (l y i)) -
        2 * ∑ i, Q y i * P i y * (W * inner ℝ (r y) (l y i)) -
        ∑ i, ∑ j, Q y i * Q y j * C i j * (W * inner ℝ (l y i) (l y j)))

/-- The torus number `t` at the coarse site `O`. -/
noncomputable def torT (O : TorusSite n) : ℝ :=
  ∑ i ∈ blockAnchorSites L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) i *
    torusC fam h n (blkSite L n O i) (blkSite L n O i)

/-- The torus number `u` at the coarse site `O`. -/
noncomputable def torU (O : TorusSite n) : ℝ :=
  ∑ i ∈ blockAnchorSites L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) i *
    torusP fam h n (blkSite L n O i) O

/-- The torus numbers `a_i` in the block over `O`. -/
noncomputable def torA (O : TorusSite n) (i : LatticeSite) : ℝ :=
  (∑' j : LatticeSite, fam.K h i j * torusC fam h n (blkSite L n O j) (blkSite L n O j)) +
    blockAvgKernel smoothL5Profile1D L (0, 0) i * torT fam h n O

/-- The torus form of the term `∑ K_ij C_ij |Y_i - Y_j|²` over the block of `O`. -/
noncomputable def torX (F : TorusSite n → E) (O : TorusSite n) : ℝ :=
  ∑ i ∈ blockAnchorSites L (0, 0), ∑' j : LatticeSite,
    fam.K h i j * torusC fam h n (blkSite L n O i) (blkSite L n O j) *
    inner ℝ (torY fam h n F (blkSite L n O i) - torY fam h n F (blkSite L n O j))
      (torY fam h n F (blkSite L n O i) - torY fam h n F (blkSite L n O j))

/-- The three covariance terms of one block combine, by the symmetry of `C`. -/
lemma cross_terms_sff (I : Finset LatticeSite) (q ll p : LatticeSite → ℝ)
    (C g₁ g₂ : LatticeSite → LatticeSite → ℝ) (hC : ∀ i j, C i j = C j i)
    (hp : ∀ i ∈ I, p i = ∑ j ∈ I, q j * C i j) (hg : ∀ i j, g₁ i j + 2 * g₂ i j = ll i + ll j) :
    (∑ i ∈ I, q i * ∑ j ∈ I, q j * (C i j * g₁ i j)) +
      2 * ∑ i ∈ I, ∑ j ∈ I, q i * q j * C i j * g₂ i j = 2 * ∑ i ∈ I, q i * p i * ll i := by
  have h1 : (∑ i ∈ I, q i * ∑ j ∈ I, q j * (C i j * g₁ i j)) +
      2 * ∑ i ∈ I, ∑ j ∈ I, q i * q j * C i j * g₂ i j =
      ∑ i ∈ I, ∑ j ∈ I, (q i * q j * C i j * ll i + q i * q j * C i j * ll j) := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (q i * q j * C i j) * hg i j
  have h2 : ∑ i ∈ I, ∑ j ∈ I, q i * q j * C i j * ll i = ∑ i ∈ I, q i * p i * ll i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hp i hi, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ i ∈ I, ∑ j ∈ I, q i * q j * C i j * ll j = ∑ i ∈ I, q i * p i * ll i := by
    rw [Finset.sum_comm, ← h2]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hC j i]; ring
  rw [h1]
  simp_rw [Finset.sum_add_distrib]
  rw [h2, h3]; ring

/-- The torus term as a sum over blocks. -/
theorem torusFreshQuadForm_eq_sff (hL : 6 ≤ L) (J W : ℝ) (F : TorusSite n → E) :
    torusFreshQuadForm fam h n J W F = ∑ O : TorusSite n,
      freshCore (blockAnchorSites L (0, 0)) (J / 4) (W / 16)
        (blockAvgKernel smoothL5Profile1D L (0, 0)) (torA fam h n O)
        (fun i => torusP fam h n (blkSite L n O i) O)
        (torT fam h n O) (torU fam h n O) (torX fam h n F O)
        (fun o => torD fam h n F (blkSite L n O o))
        (fun o => inner ℝ (torY fam h n F (blkSite L n O o) - torAvg fam h n F O)
          (torY fam h n F (blkSite L n O o) - torAvg fam h n F O))
        (fun o => inner ℝ (F O - torAvg fam h n F O)
          (torY fam h n F (blkSite L n O o) - torAvg fam h n F O))
        (inner ℝ (F O - torAvg fam h n F O) (F O - torAvg fam h n F O)) := by
  let I := blockAnchorSites L (0, 0)
  let q := blockAvgKernel smoothL5Profile1D L (0, 0)
  have hQ : ∀ (O : TorusSite n) (g : TorusSite (n * L) → ℝ),
      ∑ i, torusQ smoothL5Profile1D L n O i * g i = ∑ o ∈ I, q o * g (blkSite L n O o) := fun O g => by
    simpa only [smul_eq_mul] using torusQ_sum_sff hL n O g
  have hK : ∀ (O : TorusSite n) (o : LatticeSite) (g : TorusSite (n * L) → ℝ),
      ∑ j, torusK fam h (n * L) (blkSite L n O o) j * g j =
        ∑' j : LatticeSite, fam.K h o j * g (blkSite L n O j) := fun O o g => by
    simpa only [smul_eq_mul] using (hasSum_K_sff hL fam h n O o g).tsum_eq.symm
  have hA : ∀ H : TorusSite (n * L) → TorusSite (n * L) → ℝ,
      ∑ i, ∑ j, (torusK fam h (n * L) i j +
        ∑ w : TorusSite n, torusQ smoothL5Profile1D L n w i * torusQ smoothL5Profile1D L n w j) * H i j =
      ∑ O : TorusSite n, ((∑ o ∈ I, ∑' j : LatticeSite, fam.K h o j * H (blkSite L n O o) (blkSite L n O j)) +
        ∑ o ∈ I, q o * ∑ o' ∈ I, q o' * H (blkSite L n O o) (blkSite L n O o')) := by
    intro H
    have h1 : ∑ i, ∑ j, torusK fam h (n * L) i j * H i j =
        ∑ O : TorusSite n, ∑ o ∈ I, ∑' j : LatticeSite,
          fam.K h o j * H (blkSite L n O o) (blkSite L n O j) := by
      rw [sum_fine_eq_sff n fun i => ∑ j, torusK fam h (n * L) i j * H i j]
      exact Finset.sum_congr rfl fun O _ => Finset.sum_congr rfl fun o _ => hK O o _
    have h2 : ∑ i, ∑ j, (∑ w : TorusSite n,
          torusQ smoothL5Profile1D L n w i * torusQ smoothL5Profile1D L n w j) * H i j =
        ∑ O : TorusSite n, ∑ o ∈ I, q o * ∑ o' ∈ I, q o' * H (blkSite L n O o) (blkSite L n O o') := by
      have h3 : ∀ w : TorusSite n, ∑ o ∈ I, q o * ∑ o' ∈ I, q o' * H (blkSite L n w o) (blkSite L n w o') =
          ∑ i, ∑ j, torusQ smoothL5Profile1D L n w i * torusQ smoothL5Profile1D L n w j * H i j := fun w => by
        rw [← hQ w fun i => ∑ o' ∈ I, q o' * H i (blkSite L n w o')]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hQ w fun j => H i j, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h3, Finset.sum_mul]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (TorusSite n)))]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [Finset.sum_add_distrib, ← h1, ← h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hP : ∀ (O : TorusSite n) (o : LatticeSite), torusP fam h n (blkSite L n O o) O =
      ∑ o' ∈ I, q o' * torusC fam h n (blkSite L n O o) (blkSite L n O o') := fun O o => by
    rw [torus_P_eq_C_Qstar hL fam h n, ← hQ O fun z => torusC fam h n (blkSite L n O o) z]
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  unfold torusFreshQuadForm
  dsimp only
  rw [hA fun i j => torusC fam h n j j * (J * torD fam h n F i),
    hA fun i j => torusC fam h n i j * (W * inner ℝ (torY fam h n F i - torY fam h n F j)
      (torY fam h n F i - torY fam h n F j)),
    Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun O _ => ?_
  -- the pieces of one block
  have e1 : (∑ o ∈ I, ∑' j : LatticeSite, fam.K h o j *
        (torusC fam h n (blkSite L n O j) (blkSite L n O j) * (J * torD fam h n F (blkSite L n O o)))) +
      ∑ o ∈ I, q o * ∑ o' ∈ I, q o' * (torusC fam h n (blkSite L n O o') (blkSite L n O o') *
        (J * torD fam h n F (blkSite L n O o))) =
      J * ∑ o ∈ I, torA fam h n O o * torD fam h n F (blkSite L n O o) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    have h1 : ∑' j : LatticeSite, fam.K h o j *
        (torusC fam h n (blkSite L n O j) (blkSite L n O j) * (J * torD fam h n F (blkSite L n O o))) =
        (∑' j : LatticeSite, fam.K h o j * torusC fam h n (blkSite L n O j) (blkSite L n O j)) *
          (J * torD fam h n F (blkSite L n O o)) := by
      rw [← tsum_mul_right]; exact tsum_congr fun j => by ring
    have h2 : ∑ o' ∈ I, q o' * (torusC fam h n (blkSite L n O o') (blkSite L n O o') *
        (J * torD fam h n F (blkSite L n O o))) =
        torT fam h n O * (J * torD fam h n F (blkSite L n O o)) := by
      unfold torT; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]; unfold torA; ring
  have e2 : ∑ o ∈ I, ∑' j : LatticeSite, fam.K h o j *
        (torusC fam h n (blkSite L n O o) (blkSite L n O j) *
          (W * inner ℝ (torY fam h n F (blkSite L n O o) - torY fam h n F (blkSite L n O j))
            (torY fam h n F (blkSite L n O o) - torY fam h n F (blkSite L n O j)))) =
      W * torX fam h n F O := by
    unfold torX
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun j => by ring
  have e3 := cross_terms_sff I q
    (fun o => inner ℝ (torY fam h n F (blkSite L n O o) - torAvg fam h n F O)
      (torY fam h n F (blkSite L n O o) - torAvg fam h n F O))
    (fun o => torusP fam h n (blkSite L n O o) O)
    (fun o o' => torusC fam h n (blkSite L n O o) (blkSite L n O o'))
    (fun o o' => inner ℝ (torY fam h n F (blkSite L n O o) - torY fam h n F (blkSite L n O o'))
      (torY fam h n F (blkSite L n O o) - torY fam h n F (blkSite L n O o')))
    (fun o o' => inner ℝ (torY fam h n F (blkSite L n O o) - torAvg fam h n F O)
      (torY fam h n F (blkSite L n O o') - torAvg fam h n F O))
    (fun o o' => torusC_symm hL fam h n _ _) (fun o _ => hP O o) (fun o o' => by
      rw [← sub_sub_sub_cancel_right (torY fam h n F (blkSite L n O o))
        (torY fam h n F (blkSite L n O o')) (torAvg fam h n F O), real_inner_sub_sub_self]
      ring)
  have e4 : ∑ o ∈ I, q o * ∑ o' ∈ I, q o' * (torusC fam h n (blkSite L n O o) (blkSite L n O o') *
        (W * inner ℝ (torY fam h n F (blkSite L n O o) - torY fam h n F (blkSite L n O o'))
          (torY fam h n F (blkSite L n O o) - torY fam h n F (blkSite L n O o')))) =
      W * ∑ o ∈ I, q o * ∑ o' ∈ I, q o' * (torusC fam h n (blkSite L n O o) (blkSite L n O o') *
        inner ℝ (torY fam h n F (blkSite L n O o) - torY fam h n F (blkSite L n O o'))
          (torY fam h n F (blkSite L n O o) - torY fam h n F (blkSite L n O o'))) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun o' _ => by ring
  have e5 : ∑ i, torusQ smoothL5Profile1D L n O i * torusP fam h n i O *
        (W * inner ℝ (F O - torAvg fam h n F O) (torY fam h n F i - torAvg fam h n F O)) =
      W * ∑ o ∈ I, q o * torusP fam h n (blkSite L n O o) O *
        inner ℝ (F O - torAvg fam h n F O) (torY fam h n F (blkSite L n O o) - torAvg fam h n F O) := by
    have h1 := hQ O fun i => torusP fam h n i O *
      (W * inner ℝ (F O - torAvg fam h n F O) (torY fam h n F i - torAvg fam h n F O))
    simp_rw [mul_assoc (torusQ smoothL5Profile1D L n O _)]
    rw [h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ => by ring
  have e6 : ∑ i, ∑ j, torusQ smoothL5Profile1D L n O i * torusQ smoothL5Profile1D L n O j *
        torusC fam h n i j * (W * inner ℝ (torY fam h n F i - torAvg fam h n F O)
          (torY fam h n F j - torAvg fam h n F O)) =
      W * ∑ o ∈ I, ∑ o' ∈ I, q o * q o' * torusC fam h n (blkSite L n O o) (blkSite L n O o') *
        inner ℝ (torY fam h n F (blkSite L n O o) - torAvg fam h n F O)
          (torY fam h n F (blkSite L n O o') - torAvg fam h n F O) := by
    have h1 : ∀ i, ∑ j, torusQ smoothL5Profile1D L n O i * torusQ smoothL5Profile1D L n O j *
        torusC fam h n i j * (W * inner ℝ (torY fam h n F i - torAvg fam h n F O)
          (torY fam h n F j - torAvg fam h n F O)) =
        torusQ smoothL5Profile1D L n O i * ∑ o' ∈ I, q o' * (torusC fam h n i (blkSite L n O o') *
          (W * inner ℝ (torY fam h n F i - torAvg fam h n F O)
            (torY fam h n F (blkSite L n O o') - torAvg fam h n F O))) := fun i => by
      rw [← hQ O fun j => torusC fam h n i j * (W * inner ℝ (torY fam h n F i - torAvg fam h n F O)
        (torY fam h n F j - torAvg fam h n F O)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [hQ O fun i => ∑ o' ∈ I, q o' * (torusC fam h n i (blkSite L n O o') *
      (W * inner ℝ (torY fam h n F i - torAvg fam h n F O)
        (torY fam h n F (blkSite L n O o') - torAvg fam h n F O)))]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun o' _ => by ring
  have e7 : ∑ o ∈ I, q o * torusP fam h n (blkSite L n O o) O *
      (inner ℝ (torY fam h n F (blkSite L n O o) - torAvg fam h n F O)
          (torY fam h n F (blkSite L n O o) - torAvg fam h n F O) +
        2 * inner ℝ (F O - torAvg fam h n F O) (torY fam h n F (blkSite L n O o) - torAvg fam h n F O)) =
      ∑ o ∈ I, q o * torusP fam h n (blkSite L n O o) O *
        inner ℝ (torY fam h n F (blkSite L n O o) - torAvg fam h n F O)
          (torY fam h n F (blkSite L n O o) - torAvg fam h n F O) +
      2 * ∑ o ∈ I, q o * torusP fam h n (blkSite L n O o) O *
        inner ℝ (F O - torAvg fam h n F O) (torY fam h n F (blkSite L n O o) - torAvg fam h n F O) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun o _ => by ring
  rw [e1, e2, e4, e5, e6, hQ O fun i => torusP fam h n i O, hQ O fun i => torusC fam h n i i,
    hQ O fun i => inner ℝ (torY fam h n F i - torAvg fam h n F O) (torY fam h n F i - torAvg fam h n F O)]
  unfold freshCore torT torU
  dsimp only [I, q] at e3 e7 ⊢
  rw [e7]
  linear_combination (-(W / 16)) * e3

end form

end PCMMassGap
