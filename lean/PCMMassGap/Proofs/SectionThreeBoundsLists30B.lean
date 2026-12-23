-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCommon30B
public import PCMMassGap.Proofs.SectionThreeTests30B
public import PCMMassGap.Proofs.SectionThreeCoverMask30B
public import PCMMassGap.Proofs.SectionThreeC8Calculus30B
public import PCMMassGap.Proofs.ConcreteCellHigherDerivs29
import Mathlib

/-!
# Section 3, bounds of the parts: bounds and measurability of the regular part

`v1.tex` lines 1328-1332. On the mask a chart coordinate `y_o(x)` is at most `|x| t`, since it is bounded by the
sum of the chords on a path inside the ball. A term of degree `n` then costs `(u t)^n`, and the path weight pays
`u^n`. The regular errors are at most their cap at every anchor.
-/

@[expose] public section

namespace PCMMassGap

namespace Bd

open scoped BigOperators Matrix
open MeasureTheory Classical Filter

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-! ### 1. The chart on a good ball -/

/-- A bound for the pairing with the frame. It is used for every `T`, not only for an orthonormal frame. -/
noncomputable def frameK (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ℝ :=
  1 + ∑ a, Real.sqrt (frobNormSq (T a))

lemma one_le_frameK : 1 ≤ frameK T :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)

lemma rho_rel (u v : M.G) : M.ρ u * (M.ρ v)ᴴ = M.ρ (u * v⁻¹) := by
  have h1 : (M.ρ v)ᴴ = M.ρ v⁻¹ := by
    calc (M.ρ v)ᴴ = (M.ρ v)ᴴ * (M.ρ v * M.ρ v⁻¹) := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = M.ρ v⁻¹ := by rw [← mul_assoc, M.ρ_unitary, one_mul]
  rw [h1, map_mul]

lemma abs_relCoord_le_chord (q : LatticeSite → M.G) (x : LatticeSite) (a : Fin M.dim) :
    |relCoord M T q x a| ≤ frameK T * M.chordDist (q x) (q (0, 0)) := by
  have h := abs_frobInner_le_sqrt_mul (T a) (M.ρ (q x) * (M.ρ (q (0, 0)))ᴴ - 1)
  have h2 : Real.sqrt (frobNormSq (M.ρ (q x) * (M.ρ (q (0, 0)))ᴴ - 1)) = M.chordDist (q x) (q (0, 0)) := by
    have h3 := chordDist_mul_right M (q x) (q (0, 0)) (q (0, 0))⁻¹
    rw [mul_inv_cancel] at h3
    rw [← h3, rho_rel]
    unfold PCMGroupRep.chordDist
    rw [map_one]
  rw [h2] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have h4 := Finset.single_le_sum (f := fun a => Real.sqrt (frobNormSq (T a)))
    (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ a)
  unfold frameK
  linarith

lemma mem_ball {r : ℕ} {x : LatticeSite} : x ∈ latticeBall r ↔ x.1.natAbs + x.2.natAbs ≤ r := by
  rw [mem_latticeBall_iff]
  simp only [Int.abs_eq_natAbs]
  omega

/-- On a good ball the chord to the center grows at most linearly. -/
lemma chord_ball {t : ℝ} {r : ℕ} {q : LatticeSite → M.G} (hq : GoodOn M t (latticeBall r) q) :
    ∀ (k : ℕ) (x : LatticeSite), x.1.natAbs + x.2.natAbs = k → k ≤ r →
      M.chordDist (q x) (q (0, 0)) ≤ t * k := by
  intro k
  induction k with
  | zero =>
    intro x hx _
    have h1 : x = (0, 0) := Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    rw [h1, chordDist_self']; simp
  | succ k ih =>
    intro x hx hk
    have key : ∀ y : LatticeSite, y.1.natAbs + y.2.natAbs = k → M.chordDist (q x) (q y) ≤ t →
        M.chordDist (q x) (q (0, 0)) ≤ t * ((k + 1 : ℕ) : ℝ) := fun y hy h1 => by
      have h2 := chordDist_triangle M (q x) (q y) (q (0, 0))
      have h3 := ih y hy (by omega)
      push_cast; linarith
    have bond : ∀ e : LatticeBond, e.1.1.natAbs + e.1.2.natAbs ≤ r →
        (latBondTip e).1.natAbs + (latBondTip e).2.natAbs ≤ r →
        M.chordDist (q e.1) (q (latBondTip e)) ≤ t := fun e h1 h2 =>
      hq e (mem_ball.mpr h1) (mem_ball.mpr h2)
    obtain ⟨a, b⟩ := x
    simp only at hx
    rcases lt_trichotomy a 0 with h | h | h
    · refine key (a + 1, b) (by dsimp only; omega) ?_
      exact bond ((a, b), false) (by dsimp only; omega) (by simp only [latBondTip]; simp; omega)
    · rcases lt_trichotomy b 0 with h' | h' | h'
      · refine key (a, b + 1) (by dsimp only; omega) ?_
        exact bond ((a, b), true) (by dsimp only; omega) (by simp only [latBondTip]; simp; omega)
      · omega
      · refine key (a, b - 1) (by dsimp only; omega) ?_
        have h1 := bond ((a, b - 1), true) (by dsimp only; omega) (by simp only [latBondTip]; simp; omega)
        have h2 : latBondTip ((a, b - 1), true) = (a, b) := by simp [latBondTip]
        rw [h2] at h1
        rwa [chordDist_symm_def]
    · refine key (a - 1, b) (by dsimp only; omega) ?_
      have h1 := bond ((a - 1, b), false) (by dsimp only; omega) (by simp only [latBondTip]; simp; omega)
      have h2 : latBondTip ((a - 1, b), false) = (a, b) := by simp [latBondTip]
      rw [h2] at h1
      rwa [chordDist_symm_def]

lemma latNorm_eq_nat (x : LatticeSite) : latNorm x = ((x.1.natAbs + x.2.natAbs : ℕ) : ℝ) := by
  unfold latNorm; push_cast; simp

lemma latNorm_nn (x : LatticeSite) : 0 ≤ latNorm x := by rw [latNorm_eq_nat]; positivity

/-- On a good ball a chart coordinate is at most a constant times `|x| t`. -/
lemma abs_relCoord_le_ball {t : ℝ} {r : ℕ} {q : LatticeSite → M.G} (hq : GoodOn M t (latticeBall r) q)
    {x : LatticeSite} (hx : x ∈ latticeBall r) (a : Fin M.dim) :
    |relCoord M T q x a| ≤ frameK T * (t * latNorm x) := by
  refine (abs_relCoord_le_chord q x a).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [one_le_frameK (T := T)]))
  rw [latNorm_eq_nat]
  exact chord_ball hq _ x rfl (mem_ball.mp hx)

/-! ### 2. The path weight -/

lemma exists_pow_le_exp_bd (k : ℕ) {s : ℝ} (hs : 0 < s) : ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
    u ^ k ≤ C * Real.exp (s * u) := by
  refine ⟨1 + (k.factorial : ℝ) / s ^ k, le_add_of_nonneg_right (by positivity), fun u hu => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (s * u) (by positivity) k
  have h2 : u ^ k = (k.factorial : ℝ) / s ^ k * ((s * u) ^ k / k.factorial) := by
    rw [mul_pow]; field_simp
  rw [h2]
  have h3 : (0 : ℝ) ≤ (k.factorial : ℝ) / s ^ k := by positivity
  calc (k.factorial : ℝ) / s ^ k * ((s * u) ^ k / k.factorial)
      ≤ (k.factorial : ℝ) / s ^ k * Real.exp (s * u) := by gcongr
    _ ≤ (1 + (k.factorial : ℝ) / s ^ k) * Real.exp (s * u) := by gcongr; linarith

lemma le_pathParam_bd {n : ℕ} (r : Fin n → LatticeSite) (i : Fin n) : 1 + latNorm (r i) ≤ pathParam r := by
  unfold pathParam
  have h := Finset.single_le_sum (f := fun i => latNorm (r i)) (fun i _ => latNorm_nn _) (Finset.mem_univ i)
  have h2 : ∑ i, latNorm (r i) = ∑ i, ((|(r i).1| + |(r i).2| : ℤ) : ℝ) := rfl
  linarith

lemma one_le_pathParam_bd {n : ℕ} (r : Fin n → LatticeSite) : 1 ≤ pathParam r := by
  unfold pathParam
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => latNorm_nn (r i))

lemma exp_le_pathWeight_bd (s : ℝ) {u : ℝ} (hu : 0 ≤ u) : Real.exp (s * u) ≤ pathWeight s u := by
  unfold pathWeight
  exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ (by linarith))

/-- The path parameter of a pair. -/
noncomputable def pairU (p : LatticeSite × LatticeSite) : ℝ :=
  1 + ((|p.1.1| + |p.1.2| + |p.2.1| + |p.2.2| : ℤ) : ℝ)

lemma pairU_eq (p : LatticeSite × LatticeSite) : pairU p = 1 + latNorm p.1 + latNorm p.2 := by
  unfold pairU latNorm; push_cast; ring

lemma pathWeight_le_quad_bd {s : ℝ} (p : LatticeSite × LatticeSite) :
    pathWeight s (pairU p) ≤ quadPacketWeight s p := by
  unfold quadPacketWeight
  refine le_add_of_nonneg_right (mul_nonneg ?_ ?_)
  · positivity
  · unfold pathWeight; positivity

/-- A ball that contains a site of norm less than `u`. -/
lemma mem_maskBall {R : ℕ} {u : ℝ} {x : LatticeSite} (h : latNorm x ≤ u) : x ∈ latticeBall (listMaskRad R u) := by
  rw [mem_ball]
  rw [latNorm_eq_nat] at h
  have h1 : ((x.1.natAbs + x.2.natAbs : ℕ) : ℝ) ≤ (⌈u⌉₊ : ℝ) := h.trans (Nat.le_ceil u)
  have h2 : x.1.natAbs + x.2.natAbs ≤ ⌈u⌉₊ := by exact_mod_cast h1
  unfold listMaskRad
  omega

/-! ### 3. The seven lists -/

/-- A sum dominated by the terms of a weighted list. -/
lemma abs_tsum_list_le {ι : Type*} {w : ι → ℝ} (c : WeightedL1 ι w) {f : ι → ℝ} {K : ℝ}
    (h : ∀ i, |f i| ≤ K * w i) :
    |∑' i, c.coeff i * f i| ≤ K * weightedL1Norm c := by
  have h1 : HasSum (fun i => K * (|c.coeff i| * w i)) (K * weightedL1Norm c) := c.summable.hasSum.mul_left K
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded h1 fun i => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc |c.coeff i| * |f i| ≤ |c.coeff i| * (K * w i) := mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
    _ = _ := by ring

/-- With its mask a list of degree `n` is of order `tⁿ`. -/
theorem exists_color_le (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (c : ColorList M n σ) (t : ℝ), 0 < t → ∀ (R : ℕ) (q : LatticeSite → M.G),
      |evalColor T c (ballMask M t R q) q| ≤ C * t ^ n * weightedL1Norm c := by
  obtain ⟨C₂, hC₂, h2⟩ := exists_pow_le_exp_bd n hσ
  have hK := one_le_frameK (T := T)
  refine ⟨frameK T ^ n * C₂, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK) hC₂, fun c t ht R q => ?_⟩
  refine abs_tsum_list_le c fun p => ?_
  have hu : 1 ≤ pathParam p.2 := one_le_pathParam_bd p.2
  have hw : 0 ≤ pathWeight σ (pathParam p.2) := (Real.exp_pos _).le.trans (exp_le_pathWeight_bd σ (by linarith))
  split_ifs with hm
  · rw [Finset.abs_prod]
    calc ∏ i, |relCoord M T q (p.2 i) (p.1 i)| ≤ ∏ _i : Fin n, frameK T * (t * pathParam p.2) := by
          refine prod_le_prod_nonneg _ (fun i _ => abs_nonneg _) fun i _ => ?_
          have h5 := le_pathParam_bd p.2 i
          refine (abs_relCoord_le_ball hm.2 (mem_maskBall (by linarith)) _).trans ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) ht.le) (by linarith)
      _ = frameK T ^ n * t ^ n * pathParam p.2 ^ n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_pow]; ring
      _ ≤ frameK T ^ n * t ^ n * (C₂ * pathWeight σ (pathParam p.2)) :=
          mul_le_mul_of_nonneg_left ((h2 _ (by linarith)).trans (mul_le_mul_of_nonneg_left
            (exp_le_pathWeight_bd σ (by linarith)) (by linarith))) (by positivity)
      _ = _ := by ring
  · rw [abs_zero]; positivity

lemma latNorm_square (g : Fin 8) (x : LatticeSite) : latNorm (squareSym g x) = latNorm x := by
  have h := squareSym_dist g x (0, 0)
  rw [squareSym_zero] at h
  unfold latNorm
  simp only [sub_zero] at h
  rw [h]

lemma compS_le {r₀ : ℝ} {q : LatticeSite → M.G}
    (h : ∀ e ∈ unitSteps2D, ∀ a, |relCoord M T q e a| ≤ r₀) : |compS M T q| ≤ M.dim * r₀ ^ 2 := by
  unfold compS
  have h1 : ∀ e ∈ unitSteps2D, ∑ a, relCoord M T q e a ^ 2 ≤ M.dim * r₀ ^ 2 := by
    intro e he
    calc ∑ a, relCoord M T q e a ^ 2 ≤ ∑ _a : Fin M.dim, r₀ ^ 2 := Finset.sum_le_sum fun a _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h e he a) 2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h5 : unitSteps2D.card = 4 := by decide
  have h6 : (∑ e ∈ unitSteps2D, ∑ a, relCoord M T q e a ^ 2) ≤ 4 * (M.dim * r₀ ^ 2) := by
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, h5, nsmul_eq_mul]; norm_num
  have h7 : 0 ≤ ∑ e ∈ unitSteps2D, ∑ a, relCoord M T q e a ^ 2 := by positivity
  rw [abs_of_nonneg (by positivity)]
  linarith

lemma unitSteps_norm {e : LatticeSite} (he : e ∈ unitSteps2D) : latNorm e = 1 := by
  unfold unitSteps2D at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [latNorm]

lemma compS_le_ball {t : ℝ} {r : ℕ} (hr : 1 ≤ r) {q : LatticeSite → M.G}
    (hq : GoodOn M t (latticeBall r) q) : |compS M T q| ≤ M.dim * frameK T ^ 2 * t ^ 2 := by
  have h := compS_le (T := T) (q := q) (r₀ := frameK T * t) fun e he a => by
    have h1 := unitSteps_norm he
    have h2 : e ∈ latticeBall r := by
      rw [mem_ball]
      rw [latNorm_eq_nat] at h1
      have h3 : e.1.natAbs + e.2.natAbs = 1 := by exact_mod_cast h1
      omega
    have h3 := abs_relCoord_le_ball (T := T) hq h2 a
    rwa [h1, mul_one] at h3
  refine h.trans (le_of_eq (by ring))

/-- A compensated packet, for a chart that is at most `ρ |x|` on the turns of the pair and at most `ρ` on
the unit steps. -/
lemma quadPacket_le {q : LatticeSite → M.G} {ρ : ℝ} (hρ : 0 ≤ ρ) (p : LatticeSite × LatticeSite)
    (h1 : ∀ (g : Fin 8) a, |relCoord M T q (squareSym g p.1) a| ≤ ρ * pairU p)
    (h2 : ∀ (g : Fin 8) a, |relCoord M T q (squareSym g p.2) a| ≤ ρ * pairU p)
    (hS : |compS M T q| ≤ M.dim * ρ ^ 2) :
    |quadPacket M T q p| ≤ 2 * M.dim * ρ ^ 2 * pairU p ^ 2 := by
  have n1 := latNorm_nn p.1
  have n2 := latNorm_nn p.2
  have hu : 0 ≤ pairU p := by rw [pairU_eq]; linarith
  have h3 : |(1 / 8 : ℝ) * ∑ g : Fin 8, ∑ a, relCoord M T q (squareSym g p.1) a *
      relCoord M T q (squareSym g p.2) a| ≤ M.dim * ρ ^ 2 * pairU p ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have h4 : |∑ g : Fin 8, ∑ a, relCoord M T q (squareSym g p.1) a * relCoord M T q (squareSym g p.2) a| ≤
        ∑ _g : Fin 8, ∑ _a : Fin M.dim, ρ ^ 2 * pairU p ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_))
      rw [abs_mul]
      calc _ ≤ (ρ * pairU p) * (ρ * pairU p) := mul_le_mul (h1 g a) (h2 g a) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    push_cast at h4
    linarith
  have hdot : |((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ)| ≤ pairU p ^ 2 := by
    have e1 : (|p.1.1 * p.2.1 + p.1.2 * p.2.2| : ℤ) ≤ (|p.1.1| + |p.1.2|) * (|p.2.1| + |p.2.2|) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg p.1.1, abs_nonneg p.1.2, abs_nonneg p.2.1, abs_nonneg p.2.2,
        mul_nonneg (abs_nonneg p.1.1) (abs_nonneg p.2.2), mul_nonneg (abs_nonneg p.1.2) (abs_nonneg p.2.1)]
    have e2 : |((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ)| ≤ latNorm p.1 * latNorm p.2 := by
      rw [← Int.cast_abs]
      unfold latNorm
      exact_mod_cast e1
    rw [pairU_eq]; nlinarith
  have h5 : |((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ) * compS M T q| ≤ pairU p ^ 2 * (M.dim * ρ ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul hdot hS (abs_nonneg _) (by positivity)
  unfold quadPacket
  refine (abs_sub _ _).trans ((add_le_add h3 h5).trans (le_of_eq (by ring)))

/-- With its mask a list of packets is of order `t²`. -/
theorem exists_quad_le (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (c : FullQuadCoeffSpace σ) (t : ℝ), 0 < t → ∀ (R : ℕ) (q : LatticeSite → M.G),
      |evalQuad T c (ballMask M t R q) q| ≤ C * t ^ 2 * weightedL1Norm c := by
  obtain ⟨C₂, hC₂, h2⟩ := exists_pow_le_exp_bd 2 hσ
  have hK := one_le_frameK (T := T)
  refine ⟨(2 * M.dim * frameK T ^ 2 + 1) * C₂, one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (by positivity)) hC₂, fun c t ht R q => ?_⟩
  refine abs_tsum_list_le c fun p => ?_
  have n1 := latNorm_nn p.1
  have n2 := latNorm_nn p.2
  have hu : 1 ≤ pairU p := by rw [pairU_eq]; linarith
  have hw : Real.exp (σ * pairU p) ≤ quadPacketWeight σ p :=
    (exp_le_pathWeight_bd σ (by linarith)).trans (pathWeight_le_quad_bd p)
  have hw0 : 0 ≤ quadPacketWeight σ p := (Real.exp_pos _).le.trans hw
  change |if ballMask M t R q (pairU p) then quadPacket M T q p else 0| ≤ _
  split_ifs with hm
  · have hx : ∀ {x : LatticeSite}, latNorm x ≤ pairU p → ∀ (g : Fin 8) a,
        |relCoord M T q (squareSym g x) a| ≤ frameK T * t * pairU p := fun {x} hx g a => by
      refine (abs_relCoord_le_ball hm.2 (mem_maskBall (by rwa [latNorm_square])) a).trans ?_
      rw [latNorm_square, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx ht.le) (by linarith)
    have hr : 1 ≤ listMaskRad R (pairU p) := by
      have : 1 ≤ ⌈pairU p⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
      unfold listMaskRad; omega
    have h3 := quadPacket_le (T := T) (q := q) (ρ := frameK T * t) (by positivity) p
      (hx (by rw [pairU_eq]; linarith)) (hx (by rw [pairU_eq]; linarith))
      ((compS_le_ball hr hm.2).trans (le_of_eq (by ring)))
    refine h3.trans ?_
    calc 2 * M.dim * (frameK T * t) ^ 2 * pairU p ^ 2
        ≤ 2 * M.dim * (frameK T * t) ^ 2 * (C₂ * quadPacketWeight σ p) :=
          mul_le_mul_of_nonneg_left ((h2 _ (by linarith)).trans (mul_le_mul_of_nonneg_left hw (by linarith)))
            (by positivity)
      _ = 2 * M.dim * frameK T ^ 2 * (C₂ * t ^ 2 * quadPacketWeight σ p) := by ring
      _ ≤ (2 * M.dim * frameK T ^ 2 + 1) * (C₂ * t ^ 2 * quadPacketWeight σ p) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  · rw [abs_zero]; positivity

/-- With their masks the seven lists have the size `b t⁴ + t²`. -/
theorem exists_lists_le (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : CanonLists M σ) (B : ℝ), P.CapLe B → ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ b : ℝ, 1 ≤ b →
      ∀ (R : ℕ) (q : LatticeSite → M.G), |listsAt T P b (ballMask M t R q) q| ≤ C * B * (b * t ^ 4 + t ^ 2) := by
  obtain ⟨C4, h4, k4⟩ := exists_color_le T 4 hσ
  obtain ⟨C5, h5, k5⟩ := exists_color_le T 5 hσ
  obtain ⟨C3, h3, k3⟩ := exists_color_le T 3 hσ
  obtain ⟨C6, h6, k6⟩ := exists_color_le T 6 hσ
  obtain ⟨C2, h2, k2⟩ := exists_quad_le T hσ
  refine ⟨2 * C4 + 2 * C2 + C5 + C3 + C6, by linarith, fun P B hP t ht ht1 b hb R q => ?_⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hP
  have hB : 0 ≤ B := (weightedL1Norm_nonneg (fun p => by unfold pathWeight; positivity) P.P4).trans p1
  have t3 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have t42 : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have t5 : t ^ 5 ≤ t ^ 4 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have t6 : t ^ 6 ≤ t ^ 4 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have hb0 : 0 < b := by linarith
  have hbi : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have hbi0 : 0 ≤ b⁻¹ := by positivity
  have key : ∀ {x c w p e : ℝ}, |x| ≤ c * p * w → 1 ≤ c → w ≤ B → p ≤ e → 0 ≤ p → |x| ≤ c * B * e := by
    intro x c w p e h hc hw hp hp0
    calc |x| ≤ c * p * w := h
      _ ≤ c * p * B := mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ c * e * B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by linarith)) hB
      _ = _ := by ring
  have e1 := key (k4 P.P4 t ht R q) h4 p1 le_rfl (by positivity)
  have e2 := key (k2 P.I2 t ht R q) h2 p2 le_rfl (by positivity)
  have e3 := key (k5 P.P5 t ht R q) h5 p3 t5 (by positivity)
  have e4 := key (k3 P.I3 t ht R q) h3 p4 t3 (by positivity)
  have e5 := key (k6 P.P6 t ht R q) h6 p5 t6 (by positivity)
  have e6 := key (k4 P.I4 t ht R q) h4 p6 t42 (by positivity)
  have e7 := key (k2 P.J2 t ht R q) h2 p7 le_rfl (by positivity)
  have hmul : ∀ {x k : ℝ}, |x| ≤ k → |b * x| ≤ b * k := fun h => by
    rw [abs_mul, abs_of_pos hb0]; exact mul_le_mul_of_nonneg_left h hb0.le
  have hmul' : ∀ {x k : ℝ}, |x| ≤ k → |b⁻¹ * x| ≤ k := fun {x k} h => by
    rw [abs_mul, abs_of_nonneg hbi0]
    exact (mul_le_of_le_one_left (abs_nonneg x) hbi).trans h
  unfold listsAt
  have f1 := hmul e1
  have f3 := hmul e3
  have f5 := hmul e5
  have f7 := hmul' e7
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add f1 e2)) f3)) e4)) f5)) e6)) f7).trans ?_)
  have g0 : 0 ≤ B * t ^ 2 := by positivity
  have g1 : 0 ≤ B * (b * t ^ 4) := by positivity
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C4) g0, mul_nonneg (by linarith : (0 : ℝ) ≤ C4) g1,
    mul_nonneg (by linarith : (0 : ℝ) ≤ C5) g0, mul_nonneg (by linarith : (0 : ℝ) ≤ C6) g0,
    mul_nonneg (by linarith : (0 : ℝ) ≤ C3) g1, mul_nonneg (by linarith : (0 : ℝ) ≤ C2) g1]

/-! ### 4. The cutoff for large `H` -/

/-- For large `H` the cutoff is at most `1`, and `b t⁴ ≤ 2` in the band of the coupling. -/
lemma exists_cutoff_small (P : ℝ) : ∃ H₀ : ℝ, 8 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
    0 < terminalCutoff P H ∧ terminalCutoff P H ≤ 1 ∧ ∀ b : ℝ, 0 ≤ b → b ≤ 2 * H →
      b * terminalCutoff P H ^ 4 ≤ 2 := by
  have h1 := (isLittleO_log_rpow_rpow_atTop P (show (0 : ℝ) < 1 / 4 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨H₁, hH₁⟩ := eventually_atTop.mp h1
  refine ⟨max 8 H₁, le_max_left _ _, fun H hH => ?_⟩
  have h8 : 8 ≤ H := (le_max_left _ _).trans hH
  have h0 : 0 < H := by linarith
  have hl : 0 < Real.log H := Real.log_pos (by linarith)
  have h2 := hH₁ H ((le_max_right _ _).trans hH)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _), Real.norm_of_nonneg (Real.rpow_nonneg h0.le _), one_mul] at h2
  have ht0 : 0 < terminalCutoff P H := mul_pos (Real.rpow_pos_of_pos h0 _) (Real.rpow_pos_of_pos hl _)
  have ht : terminalCutoff P H ≤ H ^ (-(1 / 4) : ℝ) := by
    calc terminalCutoff P H ≤ H ^ (-(1 / 2 : ℝ)) * H ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg h0.le _)
      _ = _ := by rw [← Real.rpow_add h0]; norm_num
  refine ⟨ht0, ht.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)), fun b hb0 hb => ?_⟩
  have h4 : terminalCutoff P H ^ 4 ≤ H⁻¹ := by
    calc terminalCutoff P H ^ 4 ≤ (H ^ (-(1 / 4) : ℝ)) ^ 4 := pow_le_pow_left₀ ht0.le ht 4
      _ = H⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
          norm_num
          exact Real.rpow_neg_one H
  calc b * terminalCutoff P H ^ 4 ≤ (2 * H) * H⁻¹ := mul_le_mul hb h4 (by positivity) (by linarith)
    _ = 2 := by field_simp

/-! ### 5. The errors at one anchor -/

section Err

variable {L : ℕ} {Cadm P H A cap : ℝ} {F : ErrFamily M}

/-- The bulk terms at one anchor are dominated by one summable family, uniformly in the configuration. -/
lemma err_bulk_maj (hF : F.Reg T L Cadm P H A cap) (hA : 0 ≤ A) (ht : 0 < terminalCutoff P H) :
    ∃ g : Finset LatticeSite × ℕ → ℝ, Summable g ∧ ∑' l, g l ≤ cap ∧ ∀ l (q : LatticeSite → M.G),
      GoodOn M (terminalCutoff P H) l.1 q → |F.bulk l.1 l.2 q| ≤ g l := by
  obtain ⟨N, h1, h2, h3⟩ := hF.bulk_bound
  have h4 : ∀ l : Finset LatticeSite × ℕ, N l ≤ Real.exp (A * l.2) * N l := fun l =>
    le_mul_of_one_le_left (h1 l) (Real.one_le_exp (by positivity))
  have h5 : ∀ S : Finset (Finset LatticeSite × ℕ), ∑ l ∈ S, N l ≤ cap := fun S =>
    (Finset.sum_le_sum fun l _ => h4 l).trans (h3 S)
  have h6 : Summable N := summable_of_sum_le h1 h5
  refine ⟨N, h6, h6.tsum_le_of_sum_le h5, fun l q hq => ?_⟩
  exact (h2 l.1 l.2).abs_le (smallOn_of_goodOn ht hq)

lemma err_wind_maj (hF : F.Reg T L Cadm P H A cap) (hA : 0 ≤ A) (ht : 0 < terminalCutoff P H) (n : ℕ) [NeZero n]
    (hn : LevelPeriod M L Cadm H n) (o : TorusSite n) :
    ∃ g : Finset (TorusSite n) × ℕ → ℝ, Summable g ∧ ∑' l, g l ≤ cap ∧ ∀ l (V : TorusConfig M n),
      GoodOnTorus M n (terminalCutoff P H) l.1 V → |F.wind n o l.1 l.2 V| ≤ g l := by
  obtain ⟨N, h1, h2, h3⟩ := hF.wind_bound n hn o
  have h4 : ∀ l : Finset (TorusSite n) × ℕ, N l ≤ Real.exp (A * l.2) * N l := fun l =>
    le_mul_of_one_le_left (h1 l) (Real.one_le_exp (by positivity))
  have h5 : ∀ S : Finset (Finset (TorusSite n) × ℕ), ∑ l ∈ S, N l ≤ cap := fun S =>
    (Finset.sum_le_sum fun l _ => h4 l).trans (h3 S)
  have h6 : Summable N := summable_of_sum_le h1 h5
  refine ⟨N, h6, h6.tsum_le_of_sum_le h5, fun l V hV => ?_⟩
  exact (h2 l.1 l.2).abs_le (smallOnTorus_of_goodOnTorus ht hV)

/-- The errors at one anchor are at most twice the cap. -/
lemma anchorSum_le (hF : F.Reg T L Cadm P H A cap) (hA : 0 ≤ A) (ht : 0 < terminalCutoff P H) (n : ℕ) [NeZero n]
    (hn : LevelPeriod M L Cadm H n) (V : TorusConfig M n) (o : TorusSite n) :
    |F.anchorSum (levelRad H) n (terminalCutoff P H) V o| ≤ 2 * cap := by
  obtain ⟨g, hg, hg1, hg2⟩ := err_bulk_maj hF hA ht
  obtain ⟨k, hk, hk1, hk2⟩ := err_wind_maj hF hA ht n hn o
  have hg0 : ∀ l, 0 ≤ g l := fun l => (abs_nonneg _).trans (hg2 l (fun _ => 1) fun e _ _ => by
    unfold latBondChord; rw [chordDist_self']; exact ht.le)
  have hk0 : ∀ l, 0 ≤ k l := fun l => (abs_nonneg _).trans (hk2 l (fun _ => 1) fun e _ _ => by
    unfold torusBondChord torusEdgeChord; rw [chordDist_self']; exact ht.le)
  unfold ErrFamily.anchorSum
  have e1 := tsum_of_norm_bounded hg.hasSum (f := fun l : Finset LatticeSite × ℕ =>
    if IsShort n (levelRad H) l.2 ∧ GoodOn M (terminalCutoff P H) l.1 (anchoredCfg V o) then
      F.bulk l.1 l.2 (anchoredCfg V o) else 0) fun l => by
    split_ifs with h
    · exact hg2 l _ h.2
    · rw [norm_zero]; exact hg0 l
  have e2 := tsum_of_norm_bounded hk.hasSum (f := fun l : Finset (TorusSite n) × ℕ =>
    if GoodOnTorus M n (terminalCutoff P H) l.1 V then F.wind n o l.1 l.2 V else 0) fun l => by
    split_ifs with h
    · exact hk2 l _ h
    · rw [norm_zero]; exact hk0 l
  rw [Real.norm_eq_abs] at e1 e2
  refine (abs_add_le _ _).trans ?_
  linarith

end Err

/-! ### 6. The regular part -/

/-- The regular part of a density of the class is at most `C_R n²`. TeX: 1328-1332. -/
theorem regularPart_bound_aux (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {σ B : ℝ} (hσ : 0 < σ)
    (hB : 0 ≤ B) (L : ℕ) (Cadm P : ℝ) :
    ∃ CR H₀ : ℝ, 0 ≤ CR ∧ ∀ H : ℝ, H₀ ≤ H → ∀ b : ℝ, H / 2 ≤ b → b ≤ 2 * H →
      ∀ lists : CanonLists M σ, lists.CapLe B → ∀ S : ClassState M, InClass T L Cadm P H S →
      ∀ (n : ℕ) [NeZero n], LevelPeriod M L Cadm H n → ∀ V : TorusConfig M n,
        |S.regularPart T lists P H b n V| ≤ CR * (n : ℝ) ^ 2 := by
  obtain ⟨C, hC, hlist⟩ := exists_lists_le T hσ
  obtain ⟨H₀, h8, hcut⟩ := exists_cutoff_small P
  refine ⟨C * B * 3 + M.dim * frameK T ^ 2 + 2, H₀, by positivity, fun H hH b hb1 hb2 lists hl S hS n _ hn V => ?_⟩
  obtain ⟨ht0, ht1, hbt⟩ := hcut H hH
  have hH8 : 8 ≤ H := h8.trans hH
  set t := terminalCutoff P H with ht
  have t2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht1
  have hcard : (Fintype.card (TorusSite n) : ℝ) = (n : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  have key : ∀ o : TorusSite n, |listsAt T lists b (ballMask M t (levelRad H) (anchoredCfg V o)) (anchoredCfg V o) +
      (if GoodOn M t (latticeBall 1) (anchoredCfg V o) then S.theta * compS M T (anchoredCfg V o) else 0) +
      S.err.anchorSum (levelRad H) n t V o| ≤ C * B * 3 + M.dim * frameK T ^ 2 + 2 := by
    intro o
    have e1 : |listsAt T lists b (ballMask M t (levelRad H) (anchoredCfg V o)) (anchoredCfg V o)| ≤ C * B * 3 := by
      refine (hlist lists B hl t ht0 ht1 b (by linarith) _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      linarith [hbt b (by linarith) hb2]
    have e2 : |if GoodOn M t (latticeBall 1) (anchoredCfg V o) then S.theta * compS M T (anchoredCfg V o) else 0| ≤
        M.dim * frameK T ^ 2 := by
      split_ifs with h
      · have h1 : |S.theta| ≤ 1 := hS.theta_le.trans
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
        rw [abs_mul]
        calc |S.theta| * |compS M T (anchoredCfg V o)| ≤ 1 * (M.dim * frameK T ^ 2 * t ^ 2) :=
              mul_le_mul h1 (compS_le_ball le_rfl h) (abs_nonneg _) zero_le_one
          _ ≤ _ := by rw [one_mul]; exact mul_le_of_le_one_right (by positivity) t2
      · rw [abs_zero]; positivity
    have e3 : |S.err.anchorSum (levelRad H) n t V o| ≤ 2 := by
      refine (anchorSum_le hS.err_reg (by norm_num [classExponent]) ht0 n hn V o).trans ?_
      have h1 : errCap H ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      linarith
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) e3)
  unfold ClassState.regularPart
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun o _ => key o).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring

/-! ### 7. Measurability -/

/-- A pointwise summable countable sum of measurable functions is measurable. -/
lemma measurable_tsum_real {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {f : ι → Ω → ℝ}
    (hf : ∀ i, Measurable (f i)) (hs : ∀ ω, Summable fun i => f i ω) : Measurable fun ω => ∑' i, f i ω := by
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset ι)) (f := fun s ω => ∑ i ∈ s, f i ω)
    (fun s => Finset.measurable_sum _ fun i _ => hf i) (tendsto_pi_nhds.mpr fun ω => ?_)
  have h := (hs ω).hasSum
  unfold HasSum at h
  simpa using h

lemma measurable_anchoredCfg_bd {n : ℕ} (o : TorusSite n) :
    Measurable fun V : TorusConfig M n => anchoredCfg V o :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

lemma measurable_relCoord_bd (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (x : LatticeSite)
    (a : Fin M.dim) : Measurable fun q : LatticeSite → M.G => relCoord M T q x a := by
  have h1 : (fun q : LatticeSite → M.G => relCoord M T q x a) =
      fun q => frobInner (T a) (M.ρ (q x * (q (0, 0))⁻¹) - 1) := by
    funext q; unfold relCoord; rw [rho_rel]
  rw [h1]
  have h2 : Continuous fun g : M.G => frobInner (T a) (M.ρ g - 1) := by
    unfold frobInner
    exact Complex.continuous_re.comp ((continuous_const.matrix_mul
      (M.ρ_continuous.sub continuous_const)).matrix_trace)
  exact h2.measurable.comp ((measurable_pi_apply x).mul (measurable_pi_apply _).inv)

lemma measurable_compS_bd (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Measurable fun q : LatticeSite → M.G => compS M T q := by
  unfold compS
  exact measurable_const.mul (Finset.measurable_sum _ fun e _ => Finset.measurable_sum _ fun a _ =>
    (measurable_relCoord_bd T e a).pow_const 2)

lemma measurable_quadPacket_bd (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (p : LatticeSite × LatticeSite) : Measurable fun q : LatticeSite → M.G => quadPacket M T q p := by
  unfold quadPacket
  exact (measurable_const.mul (Finset.measurable_sum _ fun g _ => Finset.measurable_sum _ fun a _ =>
    (measurable_relCoord_bd T _ _).mul (measurable_relCoord_bd T _ _))).sub
    (measurable_const.mul (measurable_compS_bd T))

lemma measurableSet_ballMask (t : ℝ) (R : ℕ) (u : ℝ) :
    MeasurableSet {q : LatticeSite → M.G | ballMask M t R q u} := by
  unfold ballMask
  exact (MeasurableSet.const (u ≤ R)).inter (measurableSet_goodOn t _)

/-- The sums of a masked list have finitely many terms, since the path length is at most `R`. -/
lemma color_finite (R : ℕ) (n : ℕ) : {p : (Fin n → Fin M.dim) × (Fin n → LatticeSite) |
    pathParam p.2 ≤ R}.Finite := by
  refine ((Finset.univ : Finset (Fin n → Fin M.dim)) ×ˢ
    Fintype.piFinset fun _ : Fin n => latticeBall R).finite_toSet.subset fun p hp => ?_
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  intro i
  have h1 := le_pathParam_bd p.2 i
  have h2 : pathParam p.2 ≤ R := hp
  rw [latNorm_eq_nat] at h1
  rw [mem_ball]
  have h3 : (((p.2 i).1.natAbs + (p.2 i).2.natAbs : ℕ) : ℝ) ≤ (R : ℝ) := by linarith
  exact_mod_cast h3

lemma quad_finite (R : ℕ) : {p : LatticeSite × LatticeSite | pairU p ≤ R}.Finite := by
  refine (latticeBall R ×ˢ latticeBall R).finite_toSet.subset fun p hp => ?_
  have h2 : pairU p ≤ R := hp
  have n1 := latNorm_nn p.1
  have n2 := latNorm_nn p.2
  rw [pairU_eq] at h2
  have key : ∀ x : LatticeSite, latNorm x ≤ R → x ∈ latticeBall R := fun x hx => by
    rw [latNorm_eq_nat] at hx
    rw [mem_ball]; exact_mod_cast hx
  exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨key _ (by linarith), key _ (by linarith)⟩)

lemma measurable_evalColor (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (t : ℝ) (R : ℕ) {n : ℕ} {σ : ℝ}
    (c : ColorList M n σ) : Measurable fun q : LatticeSite → M.G => evalColor T c (ballMask M t R q) q := by
  unfold evalColor
  refine measurable_tsum_real (fun p => measurable_const.mul (Measurable.ite (measurableSet_ballMask t R _)
    (Finset.measurable_prod _ fun i _ => measurable_relCoord_bd T _ _) measurable_const)) fun q => ?_
  refine summable_of_ne_finset_zero (s := (color_finite (M := M) R n).toFinset) fun p hp => ?_
  rw [ite_eq_right fun hm => hp ((color_finite (M := M) R n).mem_toFinset.mpr hm.1), mul_zero]

lemma measurable_evalQuad (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (t : ℝ) (R : ℕ) {σ : ℝ}
    (c : FullQuadCoeffSpace σ) : Measurable fun q : LatticeSite → M.G => evalQuad T c (ballMask M t R q) q := by
  unfold evalQuad
  refine measurable_tsum_real (fun p => measurable_const.mul (Measurable.ite (measurableSet_ballMask t R _)
    (measurable_quadPacket_bd T p) measurable_const)) fun q => ?_
  refine summable_of_ne_finset_zero (s := (quad_finite R).toFinset) fun p hp => ?_
  rw [ite_eq_right fun hm => hp ((quad_finite R).mem_toFinset.mpr hm.1), mul_zero]

lemma measurable_listsAt (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (t : ℝ) (R : ℕ) {σ : ℝ}
    (P : CanonLists M σ) (b : ℝ) :
    Measurable fun q : LatticeSite → M.G => listsAt T P b (ballMask M t R q) q := by
  unfold listsAt
  exact ((((((measurable_const.mul (measurable_evalColor T t R _)).add (measurable_evalQuad T t R _)).add
    (measurable_const.mul (measurable_evalColor T t R _))).add (measurable_evalColor T t R _)).add
    (measurable_const.mul (measurable_evalColor T t R _))).add (measurable_evalColor T t R _)).add
    (measurable_const.mul (measurable_evalQuad T t R _))

/-- The regular part is measurable. -/
theorem regularPart_measurable_aux (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {σ : ℝ} (L : ℕ)
    (Cadm P H b : ℝ) (ht : 0 < terminalCutoff P H) (lists : CanonLists M σ) (S : ClassState M)
    (hS : InClass T L Cadm P H S) (n : ℕ) [NeZero n] (hn : LevelPeriod M L Cadm H n) :
    Measurable (S.regularPart T lists P H b n) := by
  have hA : (0 : ℝ) ≤ classExponent := by norm_num [classExponent]
  unfold ClassState.regularPart
  refine Finset.measurable_sum _ fun o _ => ((((measurable_listsAt T _ _ lists b).comp
    (measurable_anchoredCfg_bd o)).add ?_).add ?_)
  · exact Measurable.ite (measurable_anchoredCfg_bd o (measurableSet_goodOn _ _))
      (measurable_const.mul ((measurable_compS_bd T).comp (measurable_anchoredCfg_bd o))) measurable_const
  · unfold ErrFamily.anchorSum
    refine Measurable.add ?_ ?_
    · obtain ⟨g, hg, -, hg2⟩ := err_bulk_maj hS.err_reg hA ht
      refine measurable_tsum_real (fun l => Measurable.ite ?_
        ((hS.err_reg.bulk_meas l.1 l.2).comp (measurable_anchoredCfg_bd o)) measurable_const) fun V => ?_
      · exact (MeasurableSet.const _).inter (measurable_anchoredCfg_bd o (measurableSet_goodOn _ _))
      · refine Summable.of_norm_bounded hg fun l => ?_
        split_ifs with h
        · exact hg2 l _ h.2
        · rw [norm_zero]
          exact (abs_nonneg _).trans (hg2 l (fun _ => 1) fun e _ _ => by
            unfold latBondChord; rw [chordDist_self']; exact ht.le)
    · obtain ⟨g, hg, -, hg2⟩ := err_wind_maj hS.err_reg hA ht n hn o
      refine measurable_tsum_real (fun l => Measurable.ite (measurableSet_goodOnTorus _ _)
        (hS.err_reg.wind_meas n hn o l.1 l.2) measurable_const) fun V => ?_
      refine Summable.of_norm_bounded hg fun l => ?_
      split_ifs with h
      · exact hg2 l _ h
      · rw [norm_zero]
        exact (abs_nonneg _).trans (hg2 l (fun _ => 1) fun e _ _ => by
          unfold torusBondChord torusEdgeChord; rw [chordDist_self']; exact ht.le)

end Bd

end PCMMassGap
