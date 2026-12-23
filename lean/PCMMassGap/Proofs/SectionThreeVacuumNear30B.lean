-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumFar30B
public import PCMMassGap.Proofs.SectionThreeVacuumBall30B
public import PCMMassGap.Proofs.SectionThreeStepTests30B
import Mathlib

/-!
# Section 3, the vacuum part: the kinetic energy of near pairs

* `nearSum_good`: on a good ball the energy of the near pairs is `kinBall`.
* `exists_near_le`: the energy of the near pairs is at most `C t` on all configurations. The mask of a row bounds
  the chords near the row, and the kernel decays faster than the mask grows.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical Extract

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- The near pairs. -/
def nearSet (R : ℕ) : Finset (LatticeSite × LatticeSite) := latticeBall R ×ˢ latticeBall R

lemma mem_nearSet {R : ℕ} {p : LatticeSite × LatticeSite} : p ∈ nearSet R ↔ nearPair R p := Finset.mem_product

/-- Energy of the near pairs. -/
noncomputable def nearSum {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (M : PCMGroupRep) (h R : ℕ)
    (d0 t : ℝ) (q : LatticeSite → M.G) : ℝ := ∑ p ∈ nearSet R, pairEnergy fam M h R d0 t p q

/-! ### 1. Squares of rows -/

/-- Chord as a matrix. -/
noncomputable def chordMat (q : LatticeSite → M.G) (y : LatticeSite) : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  M.ρ (q y) - M.ρ (q (0, 0))

lemma ip_eq_chord (p : LatticeSite × LatticeSite) (q : LatticeSite → M.G) :
    ip M p q = frobInner (chordMat q p.1) (chordMat q p.2) := by
  rw [ip_eq]
  have hU := rho_mul_conjTranspose M (q (0, 0))
  have hU' := M.ρ_unitary (q (0, 0))
  have h1 : ∀ y, M.ρ (q y) * (M.ρ (q (0, 0)))ᴴ - 1 = chordMat q y * (M.ρ (q (0, 0)))ᴴ := fun y => by
    unfold chordMat; rw [sub_mul, hU]
  rw [h1, h1]
  unfold frobInner
  congr 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  calc _ = (chordMat q p.2 * ((M.ρ (q (0, 0)))ᴴ * M.ρ (q (0, 0))) * (chordMat q p.1)ᴴ).trace := by
        simp only [mul_assoc]
    _ = _ := by rw [hU', mul_one, Matrix.trace_mul_comm]

lemma frobNormSq_sum_smul {N : ℕ} (s : Finset LatticeSite) (a : LatticeSite → ℝ)
    (A : LatticeSite → Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (∑ y ∈ s, (a y : ℂ) • A y) = ∑ p ∈ s ×ˢ s, a p.1 * a p.2 * frobInner (A p.1) (A p.2) := by
  unfold frobNormSq
  rw [frobInner_sum_left_t, Finset.sum_product]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [frobInner_sum_right_t]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [frobInner_smul_left_t, frobInner_smul_right_t]
  ring

/-- The square of one row over the near pairs. -/
lemma sum_near_ip (R : ℕ) (a : LatticeSite → ℝ) (q : LatticeSite → M.G) :
    ∑ p ∈ nearSet R, a p.1 * a p.2 * ip M p q = frobNormSq (∑ y ∈ latticeBall R, (a y : ℂ) • chordMat q y) := by
  rw [frobNormSq_sum_smul]
  exact Finset.sum_congr rfl fun p _ => by rw [ip_eq_chord]

/-! ### 2. The near pairs on a good ball -/

lemma row_direct {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) {R : ℕ} (hR : 1 ≤ R)
    (k : Fin 2) (q : LatticeSite → M.G) :
    ∑ y ∈ latticeBall R, (rowKer fam h ⟨k.1, by omega⟩ y : ℂ) • chordMat q y =
      (Real.sqrt fam.c0 : ℂ) • chordMat q (ax k) := by
  have h0 : chordMat q (0, 0) = 0 := sub_self _
  have hk : ax k ∈ latticeBall R := by rw [mem_ball, len_ax]; exact hR
  have h1 : ∀ y ∈ latticeBall R, (rowKer fam h ⟨k.1, by omega⟩ y : ℂ) • chordMat q y =
      if y = ax k then (Real.sqrt fam.c0 : ℂ) • chordMat q (ax k) else 0 := by
    intro y _
    rw [rowKer_direct]
    have hne : ax k ≠ (0, 0) := fun h => by
      have := len_ax k; rw [h] at this; simp [len] at this
    by_cases hy : y = ax k
    · rw [ite_eq_left hy, ite_eq_left hy, ite_eq_right (hy ▸ hne), hy]; simp
    · rw [ite_eq_right hy, ite_eq_right hy]
      by_cases hy0 : y = (0, 0)
      · rw [hy0, h0, smul_zero]
      · rw [ite_eq_right hy0]; simp
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', ite_eq_left hk]

lemma frobNormSq_smul_vac {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq ((c : ℂ) • A) = c ^ 2 * frobNormSq A := by
  unfold frobNormSq
  rw [frobInner_smul_left_t, frobInner_smul_right_t]; ring

/-- Composition with the quarter turn on the right permutes the turns. -/
lemma sum_turn_right (F : Fin 8 → ℝ) : ∑ g : Fin 8, F (vac_mul g 1) = ∑ g : Fin 8, F g := by
  have hb : Function.Bijective fun g : Fin 8 => vac_mul g 1 := by decide
  exact Fintype.sum_bijective _ hb _ _ fun g => rfl

lemma turn_ax : squareSym 1 (ax 0) = ax 1 := by simp [squareSym, ax, unitAxisStep]

/-- **On a good ball the energy of the near pairs is `kinBall`.** -/
theorem nearSum_good {σ : ℝ} (𝒟 : VacData M σ) (hR : 1 ≤ 𝒟.R') (d0 : ℝ) {t : ℝ} (ht : 0 < t)
    {q : LatticeSite → M.G} (hq : GoodOn M t (latticeBall (8 * 𝒟.R')) q) :
    nearSum 𝒟.fam M (𝒟.h + 1) 𝒟.R' d0 t q = 𝒟.kinBall q := by
  set R := 𝒟.R' with hRdef
  set fam := 𝒟.fam
  set h := 𝒟.h + 1
  let D : Fin 8 → Fin 2 → ℝ := fun g k => frobNormSq (chordMat (fun x => q (squareSym g x)) (ax k))
  let A : Fin 8 → Fin 2 → ℝ := fun g j => frobNormSq (∑ y ∈ latticeBall R, (auxKer fam h j y : ℂ) •
    chordMat (fun x => q (squareSym g x)) y)
  have hgood : ∀ g : Fin 8, GoodOn M t (latticeBall (8 * R)) fun x => q (squareSym g x) := fun g =>
    (goodOn_sym g (ball_image_sym _ g) q).mpr hq
  have hax : ((ax 0, ax 0) : LatticeSite × LatticeSite) ∈ nearSet R := by
    rw [mem_nearSet]; constructor <;> · rw [mem_ball, len_ax]; exact hR
  -- the near sum
  have h1 : nearSum fam M h R d0 t q = (1 / 8 : ℝ) * ∑ g : Fin 8, ((1 / 2 : ℝ) * ∑ j : Fin 2, A g j +
      fam.c0 * D g 0) := by
    unfold nearSum pairEnergy
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    have e1 : ∀ p ∈ nearSet R, pairOne fam M h R d0 t p (fun x => q (squareSym g x)) =
        (1 / 2 : ℝ) * ∑ j : Fin 2, auxKer fam h j p.1 * auxKer fam h j p.2 *
          ip M p (fun x => q (squareSym g x)) +
          if p = (ax 0, ax 0) then fam.c0 * ip M p (fun x => q (squareSym g x)) else 0 := fun p _ => by
      rw [pairOne_good fam hR h d0 ht p (hgood g)]
      unfold kinCoeff
      rw [add_mul, mul_assoc, Finset.sum_mul]
      congr 1
      split_ifs <;> simp
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_ite_eq' (nearSet R) (ax 0, ax 0), ite_eq_left hax]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun j _ => sum_near_ip R (auxKer fam h j) _
    · rw [ip_eq_chord]; rfl
  -- the rows of `kinBall`
  have h2 : 𝒟.kinBall q = (1 / 16 : ℝ) * ∑ g : Fin 8, (fam.c0 * (D g 0 + D g 1) + ∑ j : Fin 2, A g j) := by
    rw [kinBall_eq]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    have hrow : ∀ c : Fin 4, kinRow 𝒟 g c q = ∑ y ∈ latticeBall R, (rowKer fam h c y : ℂ) •
        chordMat (fun x => q (squareSym g x)) y := fun c => by
      unfold kinRow chordMat
      simp only [vac_sym_zero]
      rfl
    have hd : ∀ k : Fin 2, frobNormSq (kinRow 𝒟 g ⟨k.1, by omega⟩ q) = fam.c0 * D g k := fun k => by
      rw [hrow, row_direct fam h hR k, frobNormSq_smul_vac, Real.sq_sqrt fam.hc0.le]
    have ha : ∀ j : Fin 2, frobNormSq (kinRow 𝒟 g ⟨j.1 + 2, by omega⟩ q) = A g j := fun j => by
      rw [hrow]; rfl
    rw [Fin.sum_univ_four, Fin.sum_univ_two]
    have e0 := hd 0; have e1 := hd 1; have e2 := ha 0; have e3 := ha 1
    have f0 : (⟨(0 : Fin 2).1, by omega⟩ : Fin 4) = 0 := rfl
    have f1 : (⟨(1 : Fin 2).1, by omega⟩ : Fin 4) = 1 := rfl
    have f2 : (⟨(0 : Fin 2).1 + 2, by omega⟩ : Fin 4) = 2 := rfl
    have f3 : (⟨(1 : Fin 2).1 + 2, by omega⟩ : Fin 4) = 3 := rfl
    rw [f0] at e0; rw [f1] at e1; rw [f2] at e2; rw [f3] at e3
    rw [e0, e1, e2, e3]; ring
  have h3 : ∑ g : Fin 8, D g 1 = ∑ g : Fin 8, D g 0 := by
    rw [← sum_turn_right fun g => D g 0]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [D, chordMat, vac_sym_zero]
    rw [← turn_ax, vac_sym_mul]
  rw [h1, h2]
  simp only [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
  rw [h3]; ring

/-! ### 3. The near pairs on all configurations -/

/-- The mask of a row bounds the chords from its base point. -/
lemma chord_le_of_lmask {R : ℕ} {t Rs : ℝ} (ht : 0 ≤ t) (hRs : 0 < Rs) {j : Fin 2} {q : LatticeSite → M.G}
    (hm : lmask M R t Rs j q) {y : LatticeSite} (hy : y ∈ latticeBall R) :
    M.chordDist (q y) (q (0, 0)) ≤ t * Real.exp ((latNorm y + 1) / Rs) * latNorm y := by
  refine chord_le_of_path (X := path y) subset_rfl fun e h1 h2 => ?_
  have hb : ∀ x ∈ path y, len x ≤ len y := fun x hx => (mem_ball _ _).mp (path_subset_ball y hx)
  have hR : len y ≤ R := (mem_ball _ _).mp hy
  have hin : ∀ x ∈ path y, x ∈ latticeBall (8 * R) := fun x hx => by
    rw [mem_ball]; have := hb x hx; omega
  refine (hm e (hin _ h1) (hin _ h2)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hRs.le)) ht
  have h3 : latSymm j e ≤ len y + 1 := by
    unfold latSymm
    split_ifs
    · omega
    · have h4 : latDistNat (0, 0) e.1 = len e.1 := by unfold latDistNat len; simp
      have h5 := hb _ h1
      unfold latMinDist
      omega
  rw [latNorm_eq_len]
  exact_mod_cast h3

/-- The energy of the near pairs is at most `C t`. The constant depends on the moments of the kernels only. -/
theorem exists_near_le (M : PCMGroupRep) {m CM : ℝ} (hm : 0 < m) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L), fam.m_op = m → fam.C_M = CM →
    ∀ (d0 t : ℝ), 0 ≤ d0 → d0 ≤ 1 → 0 < t → t ≤ 1 → ∀ (h R : ℕ), 1 ≤ R → ∀ q : LatticeSite → M.G,
      |nearSum fam M h R d0 t q| ≤ C * t := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_pow_le_exp 1 (by positivity : 0 < m / 2)
  set k : ℝ := Real.exp (m / 8) * C₁ with hk
  have hk0 : 0 ≤ k := by positivity
  set N : ℝ := 2 * Real.sqrt M.repDim with hN
  have hN0 : 0 ≤ N := by positivity
  set W : ℝ := k * auxBound m CM with hW
  refine ⟨1 + W ^ 2 + 2 * (1 + N), by nlinarith [sq_nonneg W], fun {L} fam hfm hfC d0 t hd0 hd1 ht ht1 h R hR q => ?_⟩
  subst hfm; subst hfC
  set m := fam.m_op
  have hRs : maskLen fam = 8 / m := rfl
  have hRs0 : 0 < maskLen fam := by rw [hRs]; positivity
  -- one row
  have hrow : ∀ (j : Fin 2) (q' : LatticeSite → M.G), lmask M R t (maskLen fam) j q' →
      |∑ p ∈ nearSet R, auxKer fam h j p.1 * auxKer fam h j p.2 * ip M p q'| ≤ (W * t) ^ 2 := by
    intro j q' hq'
    have h2 : ∀ y ∈ latticeBall R, |auxKer fam h j y| * M.chordDist (q' y) (q' (0, 0)) ≤
        k * t * (|auxKer fam h j y| * Real.exp (m * latNorm y)) := by
      intro y hy
      have n1 := latNorm_nonneg y
      have h3 := chord_le_of_lmask ht.le hRs0 hq' hy
      have h4 : Real.exp ((latNorm y + 1) / maskLen fam) * latNorm y ≤ k * Real.exp (m * latNorm y) := by
        have h5 := h1 (latNorm y) n1
        rw [pow_one] at h5
        rw [hRs]
        calc Real.exp ((latNorm y + 1) / (8 / m)) * latNorm y
            ≤ Real.exp ((latNorm y + 1) / (8 / m)) * (C₁ * Real.exp (m / 2 * latNorm y)) :=
              mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
          _ = k * Real.exp (m / 8 * latNorm y + m / 2 * latNorm y) := by
              rw [show (latNorm y + 1) / (8 / m) = m / 8 + m / 8 * latNorm y by field_simp; ring, Real.exp_add,
                Real.exp_add, hk]; ring
          _ ≤ k * Real.exp (m * latNorm y) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hk0
              nlinarith [mul_nonneg hm.le n1]
      calc |auxKer fam h j y| * M.chordDist (q' y) (q' (0, 0))
          ≤ |auxKer fam h j y| * (t * (k * Real.exp (m * latNorm y))) := by
            refine mul_le_mul_of_nonneg_left (h3.trans ?_) (abs_nonneg _)
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h4 ht.le
        _ = _ := by ring
    have h6 : ∑ y ∈ latticeBall R, |auxKer fam h j y| * M.chordDist (q' y) (q' (0, 0)) ≤ W * t := by
      refine (Finset.sum_le_sum h2).trans ?_
      rw [← Finset.mul_sum]
      calc k * t * ∑ y ∈ latticeBall R, |auxKer fam h j y| * Real.exp (m * latNorm y)
          ≤ k * t * auxBound m fam.C_M := mul_le_mul_of_nonneg_left (auxKer_mom fam h j _) (by positivity)
        _ = W * t := by rw [hW]; ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p ∈ nearSet R, |auxKer fam h j p.1 * auxKer fam h j p.2 * ip M p q'|
        ≤ ∑ p ∈ nearSet R, (|auxKer fam h j p.1| * M.chordDist (q' p.1) (q' (0, 0))) *
          (|auxKer fam h j p.2| * M.chordDist (q' p.2) (q' (0, 0))) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have h7 : |ip M p q'| ≤ M.chordDist (q' p.1) (q' (0, 0)) * M.chordDist (q' p.2) (q' (0, 0)) := by
            rw [ip_eq_chord]; exact abs_frobInner_le_sqrt_mul _ _
          rw [abs_mul, abs_mul]
          calc _ ≤ |auxKer fam h j p.1| * |auxKer fam h j p.2| *
                (M.chordDist (q' p.1) (q' (0, 0)) * M.chordDist (q' p.2) (q' (0, 0))) :=
                mul_le_mul_of_nonneg_left h7 (by positivity)
            _ = _ := by ring
      _ = (∑ y ∈ latticeBall R, |auxKer fam h j y| * M.chordDist (q' y) (q' (0, 0))) ^ 2 := by
          unfold nearSet; rw [Finset.sum_product, sq, Finset.sum_mul_sum]
      _ ≤ (W * t) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun y _ =>
          mul_nonneg (abs_nonneg _) (chord_nonneg M _ _)) h6 2
  have ht2 : t ^ 2 ≤ t := by nlinarith
  -- the direct part
  have hdir : ∀ q' : LatticeSite → M.G, |dirS M fam.c0 d0 t q'| ≤ 2 * (1 + N) * t := by
    intro q'
    have h2 := chordDist_le_two_sqrt_repDim M (q' (ax 0)) (q' (0, 0))
    have h3 := chord_nonneg M (q' (ax 0)) (q' (0, 0))
    have h4 := fam.hc0
    have h5 := fam.hc0_le_one
    unfold dirS
    split_ifs with h6
    · rw [abs_of_nonneg (by positivity)]
      have h7 : M.chordDist (q' (ax 0)) (q' (0, 0)) ^ 2 ≤ t := (pow_le_pow_left₀ h3 h6 2).trans ht2
      have h8 : fam.c0 / 2 * M.chordDist (q' (ax 0)) (q' (0, 0)) ^ 2 ≤ 1 * t :=
        mul_le_mul (by linarith) h7 (sq_nonneg _) zero_le_one
      nlinarith [mul_nonneg hN0 ht.le]
    · rw [abs_of_nonneg (by positivity)]
      have h8 : d0 * t * M.chordDist (q' (ax 0)) (q' (0, 0)) ≤ 1 * t * N :=
        mul_le_mul (mul_le_mul_of_nonneg_right hd1 ht.le) h2 h3 (by positivity)
      nlinarith
  -- all pairs, before the mean over the turns
  have hone : ∀ q' : LatticeSite → M.G, |∑ p ∈ nearSet R, pairOne fam M h R d0 t p q'| ≤
      (W ^ 2 + 2 * (1 + N)) * t := by
    intro q'
    have e1 : ∑ p ∈ nearSet R, pairOne fam M h R d0 t p q' = (1 / 2 : ℝ) * ∑ j : Fin 2,
        (if lmask M R t (maskLen fam) j q' then
          ∑ p ∈ nearSet R, auxKer fam h j p.1 * auxKer fam h j p.2 * ip M p q' else 0) +
        if ((ax 0, ax 0) : LatticeSite × LatticeSite) ∈ nearSet R then dirS M fam.c0 d0 t q' else 0 := by
      unfold pairOne
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm,
        Finset.sum_ite_eq' (nearSet R) (ax 0, ax 0)]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rfl
      · simp
    rw [e1]
    have e2 : ∀ j : Fin 2, |if lmask M R t (maskLen fam) j q' then
        ∑ p ∈ nearSet R, auxKer fam h j p.1 * auxKer fam h j p.2 * ip M p q' else 0| ≤ (W * t) ^ 2 := fun j => by
      split_ifs with hj
      · exact hrow j q' hj
      · rw [abs_zero]; positivity
    have e3 := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => e2 j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e3
    push_cast at e3
    have e4 : |if ((ax 0, ax 0) : LatticeSite × LatticeSite) ∈ nearSet R then dirS M fam.c0 d0 t q' else 0| ≤
        2 * (1 + N) * t := by
      split_ifs
      · exact hdir q'
      · rw [abs_zero]; positivity
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have e5 : (W * t) ^ 2 ≤ W ^ 2 * t := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left ht2 (sq_nonneg _)
    linarith
  unfold nearSum pairEnergy
  rw [← Finset.mul_sum, Finset.sum_comm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  have e6 := (Finset.abs_sum_le_sum_abs (fun g : Fin 8 => ∑ p ∈ nearSet R, pairOne fam M h R d0 t p
    fun x => q (squareSym g x)) Finset.univ).trans (Finset.sum_le_sum fun g _ => hone _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e6
  push_cast at e6
  linarith

end PCMMassGap
