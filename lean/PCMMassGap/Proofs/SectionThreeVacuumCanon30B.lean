-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumSlots30B
public import PCMMassGap.Proofs.SectionThreeVacuumNear30B
public import PCMMassGap.Proofs.SectionThreeVacuumBall30B
import Mathlib

/-!
# Section 3, the vacuum part: the canonical form as a function of the angles

The kinetic energy and the seven lists at the spins `exp(u)` are sums of products of relative coordinates
(`latSum`), with summable coefficients.

* `evalColor_expU`, `evalQuad_expU`, `kinBall_expU`, `kinAnchor_expU`: these formulas.
* `colC_sum`, `exists_quadC_sum`, `exists_kinC_sum`: bounds for the sums of the coefficients. Terms of length at least `r` carry
  a factor `exp(-c r)`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical
open Extract (rel unitMat rowKer Mom pairPar ip)

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {σ : ℝ}

/-- The spins `exp(u)`. -/
noncomputable def expU (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (u : LatticeSite → Fin M.dim → ℝ) : LatticeSite → M.G := fun z => expG M T (u z)

lemma relCoord_expU (hT : IsLieFrame M T) (u : LatticeSite → Fin M.dim → ℝ) (x : LatticeSite) (a : Fin M.dim) :
    relCoord M T (expU M T u) x a = relA T (.inl a) (u x, u (0, 0)) := by
  rw [relCoord_eq_rel]; exact rel_expG hT _ u x

/-- The functions `relA` are bounded. -/
lemma exists_relA_bound (hT : IsLieFrame M T) : ∃ G : ℝ, 1 ≤ G ∧ ∀ (b : TestIdx M) (v w : Fin M.dim → ℝ),
    |relA T b (v, w)| ≤ G := by
  obtain ⟨G, hG, h⟩ := exists_rel_bound T
  refine ⟨G, hG, fun b v w => ?_⟩
  have h1 := h b (1, 0) (fun z => expG M T (if z = (0, 0) then w else v))
  rwa [rel_expG hT b (fun z => if z = (0, 0) then w else v), ite_eq_right (by simp), ite_eq_left rfl] at h1

/-- The terms of a sum with summable coefficients are summable at every field. -/
lemma latSum_summable' (hT : IsLieFrame M T) {n : ℕ} {I : Type*} {c : I → ℝ} (hc : Summable fun i => |c i|)
    (b : I → Fin n → TestIdx M) (x : I → Fin n → LatticeSite) (u : LatticeSite → Fin M.dim → ℝ) :
    Summable fun i => c i * ∏ k, relA T (b i k) (u (x i k), u (0, 0)) := by
  obtain ⟨G, hG, h⟩ := exists_relA_bound hT
  refine Summable.of_norm_bounded (hc.mul_right (G ^ n)) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ k, |relA T (b i k) (u (x i k), u (0, 0))| ≤ ∏ _k : Fin n, G :=
        prod_le_prod_nonneg _ (fun _ _ => abs_nonneg _) fun k _ => h _ _ _
    _ = G ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### 1. Color lists -/

/-- Coefficients of a list with a condition on the path length. -/
noncomputable def colC {n : ℕ} (c : ColorList M n σ) (mask : ℝ → Prop)
    (p : (Fin n → Fin M.dim) × (Fin n → LatticeSite)) : ℝ := if mask (pathParam p.2) then c.coeff p else 0

lemma evalColor_expU (hT : IsLieFrame M T) {n : ℕ} (c : ColorList M n σ) (mask : ℝ → Prop)
    (u : LatticeSite → Fin M.dim → ℝ) :
    evalColor T c mask (expU M T u) = latSum T (colC c mask) (fun p k => .inl (p.1 k)) (fun p => p.2) u := by
  unfold evalColor latSum colC
  refine tsum_congr fun p => ?_
  split_ifs
  · congr 1; exact Finset.prod_congr rfl fun k _ => relCoord_expU hT u _ _
  · rw [mul_zero, zero_mul]

lemma colC_sum (hσ : 0 < σ) {n : ℕ} (c : ColorList M n σ) {mask : ℝ → Prop} {r : ℝ} (hr : 0 ≤ r)
    (hm : ∀ u, mask u → r ≤ u) : (Summable fun p => |colC c mask p|) ∧
      ∑' p, |colC c mask p| ≤ weightedL1Norm c * Real.exp (-(σ / 2 * r)) := by
  have h1 : ∀ p, |colC c mask p| ≤ |c.coeff p| * pathWeight σ (pathParam p.2) * Real.exp (-(σ / 2 * r)) := fun p => by
    have hu := Extract.one_le_pathParam p.2
    have hw : 0 ≤ pathWeight σ (pathParam p.2) := by unfold pathWeight; positivity
    unfold colC
    split_ifs with h
    · have h2 := hm _ h
      have h3 := Extract.exp_le_pathWeight σ (by linarith : 0 ≤ pathParam p.2)
      have h4 : 1 ≤ pathWeight σ (pathParam p.2) * Real.exp (-(σ / 2 * r)) := by
        have h5 : 1 ≤ Real.exp (σ * pathParam p.2) * Real.exp (-(σ / 2 * r)) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
        exact h5.trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
      rw [mul_assoc]; exact le_mul_of_one_le_right (abs_nonneg _) h4
    · rw [abs_zero]; positivity
  have hs := c.summable.mul_right (Real.exp (-(σ / 2 * r)))
  have h2 : Summable fun p => |colC c mask p| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) h1 hs
  refine ⟨h2, (h2.tsum_le_tsum h1 hs).trans (le_of_eq ?_)⟩
  rw [tsum_mul_right]; rfl

/-! ### 2. Quadratic lists -/

/-- Index of the terms of a compensated packet. -/
abbrev QuadJ (M : PCMGroupRep) := (Fin 8 ⊕ {e : LatticeSite // e ∈ unitSteps2D}) × Fin M.dim

/-- Weight of a term of a compensated packet. -/
noncomputable def quadW (rs : LatticeSite × LatticeSite) : Fin 8 ⊕ {e : LatticeSite // e ∈ unitSteps2D} → ℝ
  | .inl _ => 1 / 8
  | .inr _ => -(((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) * (1 / 4))

/-- Sites of a term of a compensated packet. -/
def quadX (rs : LatticeSite × LatticeSite) : Fin 8 ⊕ {e : LatticeSite // e ∈ unitSteps2D} → Fin 2 → LatticeSite
  | .inl g => ![squareSym g rs.1, squareSym g rs.2]
  | .inr e => ![e.1, e.1]

/-- Coefficients of a quadratic list with a condition on the path length. -/
noncomputable def quadC (M : PCMGroupRep) (c : FullQuadCoeffSpace σ) (mask : ℝ → Prop)
    (i : (LatticeSite × LatticeSite) × QuadJ M) : ℝ :=
  (if mask (pairPar i.1) then c.coeff i.1 else 0) * quadW i.1 i.2.1

lemma quadW_sum (rs : LatticeSite × LatticeSite) : ∑ j : QuadJ M, |quadW rs j.1| ≤
    M.dim * (1 + 4 * pairPar rs ^ 2) := by
  have h1 : ∑ j : QuadJ M, |quadW rs j.1| = M.dim * ∑ k, |quadW rs k| := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ∑ _a : Fin M.dim, |quadW rs k| = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Fintype.sum_sum_type]
  have h2 : ∑ g : Fin 8, |quadW rs (.inl g)| = 1 := by
    simp only [quadW]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [abs_of_pos (by norm_num)]; norm_num
  have hcard : Fintype.card {e : LatticeSite // e ∈ unitSteps2D} ≤ 4 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_four)
  have h3 : |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)| ≤ pairPar rs ^ 2 := by
    have h4 : |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)| ≤
        |(rs.1.1 : ℝ)| * |(rs.2.1 : ℝ)| + |(rs.1.2 : ℝ)| * |(rs.2.2 : ℝ)| := by
      push_cast; rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    refine h4.trans ?_
    unfold pairPar
    push_cast
    nlinarith [abs_nonneg (rs.1.1 : ℝ), abs_nonneg (rs.1.2 : ℝ), abs_nonneg (rs.2.1 : ℝ), abs_nonneg (rs.2.2 : ℝ),
      mul_nonneg (abs_nonneg (rs.1.1 : ℝ)) (abs_nonneg (rs.2.1 : ℝ)),
      mul_nonneg (abs_nonneg (rs.1.1 : ℝ)) (abs_nonneg (rs.1.2 : ℝ)),
      mul_nonneg (abs_nonneg (rs.1.1 : ℝ)) (abs_nonneg (rs.2.2 : ℝ)),
      mul_nonneg (abs_nonneg (rs.1.2 : ℝ)) (abs_nonneg (rs.2.1 : ℝ)),
      mul_nonneg (abs_nonneg (rs.1.2 : ℝ)) (abs_nonneg (rs.2.2 : ℝ)),
      mul_nonneg (abs_nonneg (rs.2.1 : ℝ)) (abs_nonneg (rs.2.2 : ℝ))]
  have h5 : ∑ e : {e : LatticeSite // e ∈ unitSteps2D}, |quadW rs (.inr e)| ≤ 4 * pairPar rs ^ 2 := by
    simp only [quadW]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h6 : (Fintype.card {e : LatticeSite // e ∈ unitSteps2D} : ℝ) ≤ 4 := by exact_mod_cast hcard
    have h7 := abs_nonneg ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)
    nlinarith [sq_nonneg (pairPar rs)]
  rw [h2]; linarith

lemma exists_quadC_sum (M : PCMGroupRep) (hσ : 0 < σ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (c : FullQuadCoeffSpace σ) (mask : ℝ → Prop)
    (r : ℝ), (∀ u, mask u → r ≤ u) → (Summable fun i => |quadC M c mask i|) ∧
      ∑' i, |quadC M c mask i| ≤ C * weightedL1Norm c * Real.exp (-(σ / 2 * r)) := by
  obtain ⟨C₂, hC₂, h2⟩ := Extract.exists_pow_le_exp 2 (half_pos hσ)
  set C : ℝ := 1 + M.dim * (5 * C₂) with hC
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, hC1, fun c mask r hm => ?_⟩
  have hpar : ∀ p : LatticeSite × LatticeSite, 1 ≤ pairPar p := fun p => by
    rw [Extract.pairPar_eq]; have := Extract.latNorm_nonneg p.1; have := Extract.latNorm_nonneg p.2; linarith
  have hrow : ∀ p : LatticeSite × LatticeSite, ∑ j : QuadJ M, |quadC M c mask (p, j)| ≤
      C * (|c.coeff p| * quadPacketWeight σ p) * Real.exp (-(σ / 2 * r)) := fun p => by
    have hu := hpar p
    have h3 : ∑ j : QuadJ M, |quadC M c mask (p, j)| =
        |if mask (pairPar p) then c.coeff p else 0| * ∑ j : QuadJ M, |quadW p j.1| := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => abs_mul _ _
    rw [h3]
    split_ifs with h
    · have h4 := hm _ h
      have h5 : (1 : ℝ) + 4 * pairPar p ^ 2 ≤ 5 * C₂ * Real.exp (σ / 2 * pairPar p) := by
        have h6 := h2 (pairPar p) (by linarith)
        have h7 : (1 : ℝ) ≤ pairPar p ^ 2 := one_le_pow₀ hu
        linarith
      have h8 : Real.exp (σ / 2 * pairPar p) ≤ quadPacketWeight σ p * Real.exp (-(σ / 2 * r)) := by
        have h9 : Real.exp (σ / 2 * pairPar p) ≤ Real.exp (σ * pairPar p) * Real.exp (-(σ / 2 * r)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        exact h9.trans (mul_le_mul_of_nonneg_right ((Extract.exp_le_pathWeight σ (by linarith)).trans
          (Extract.pathWeight_le_quad p)) (Real.exp_pos _).le)
      have hw : 0 ≤ quadPacketWeight σ p := (quadPacketWeight_pos σ p).le
      calc |c.coeff p| * ∑ j : QuadJ M, |quadW p j.1| ≤ |c.coeff p| * (M.dim * (1 + 4 * pairPar p ^ 2)) :=
            mul_le_mul_of_nonneg_left (quadW_sum p) (abs_nonneg _)
        _ ≤ |c.coeff p| * (M.dim * (5 * C₂ * (quadPacketWeight σ p * Real.exp (-(σ / 2 * r))))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (abs_nonneg _)
            exact h5.trans (mul_le_mul_of_nonneg_left h8 (by linarith))
        _ = (M.dim * (5 * C₂)) * (|c.coeff p| * quadPacketWeight σ p) * Real.exp (-(σ / 2 * r)) := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (Real.exp_pos _).le
            rw [hC]; linarith
    · rw [abs_zero, zero_mul]
      have := (quadPacketWeight_pos σ p).le
      have := zero_le_one.trans hC1
      positivity
  have hs : Summable fun p => C * (|c.coeff p| * quadPacketWeight σ p) * Real.exp (-(σ / 2 * r)) :=
    (c.summable.mul_left C).mul_right _
  have hs1 : Summable fun p : LatticeSite × LatticeSite => ∑' j : QuadJ M, |quadC M c mask (p, j)| := by
    simp only [tsum_fintype]
    exact Summable.of_nonneg_of_le (fun p => Finset.sum_nonneg fun _ _ => abs_nonneg _) hrow hs
  have hs2 : Summable fun i => |quadC M c mask i| :=
    (summable_prod_of_nonneg fun _ => abs_nonneg _).mpr ⟨fun p => (hasSum_fintype _).summable, hs1⟩
  refine ⟨hs2, ?_⟩
  rw [hs2.tsum_prod]
  refine (hs1.tsum_le_tsum (fun p => by rw [tsum_fintype]; exact hrow p) hs).trans (le_of_eq ?_)
  rw [tsum_mul_right, tsum_mul_left]; rfl

lemma evalQuad_expU (hT : IsLieFrame M T) (hσ : 0 < σ) (c : FullQuadCoeffSpace σ) (mask : ℝ → Prop)
    (u : LatticeSite → Fin M.dim → ℝ) :
    evalQuad T c mask (expU M T u) =
      latSum T (quadC M c mask) (fun i _ => .inl i.2.2) (fun i => quadX i.1 i.2.1) u := by
  obtain ⟨C, -, h⟩ := exists_quadC_sum M hσ
  have hs : Summable fun i => |quadC M c mask i| := by
    by_cases hbd : ∃ r, ∀ u, mask u → r ≤ u
    · obtain ⟨r, hr⟩ := hbd; exact (h c mask r hr).1
    · -- the condition matters only for positive lengths
      have h1 := (h c (fun u => 0 ≤ u) 0 fun u hu => hu).1
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => ?_) h1
      have hp : (0 : ℝ) ≤ pairPar i.1 := by
        rw [Extract.pairPar_eq]
        have := Extract.latNorm_nonneg i.1.1; have := Extract.latNorm_nonneg i.1.2; linarith
      unfold quadC
      rw [abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [ite_eq_left hp]
      split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
  unfold latSum
  rw [(latSum_summable' hT hs _ _ u).tsum_prod]
  unfold evalQuad
  refine tsum_congr fun rs => ?_
  rw [tsum_fintype]
  have h1 : ∑ j : QuadJ M, quadC M c mask (rs, j) *
      ∏ k : Fin 2, relA T (.inl j.2) (u (quadX rs j.1 k), u (0, 0)) =
      (if mask (pairPar rs) then c.coeff rs else 0) * quadPacket M T (expU M T u) rs := by
    unfold quadC quadPacket compS
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type, sub_eq_add_neg]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.prod_univ_two, relCoord_expU hT, relCoord_expU hT]; rfl
    · rw [← Finset.sum_coe_sort unitSteps2D, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.prod_univ_two, relCoord_expU hT]
      simp only [quadW, quadX, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  refine Eq.trans ?_ h1.symm
  change _ * (if mask (pairPar rs) then _ else 0) = _
  split_ifs <;> simp

/-! ### 3. The kinetic energy -/

/-- Index of the terms of the kinetic energy: turn, component, matrix unit, and two sites. -/
abbrev KinJ (M : PCMGroupRep) := Fin 8 × Fin 4 × (Fin M.repDim × Fin M.repDim × Bool)

/-- Coefficients of the kinetic energy with a condition on the pair of sites. -/
noncomputable def kinC {L : ℕ} (M : PCMGroupRep) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (μ : LatticeSite × LatticeSite → Prop) (i : KinJ M × (LatticeSite × LatticeSite)) : ℝ :=
  if μ i.2 then 1 / 16 * (rowKer fam h i.1.2.1 i.2.1 * rowKer fam h i.1.2.1 i.2.2) else 0

/-- Matrix units of the terms. -/
def kinB (i : KinJ M × (LatticeSite × LatticeSite)) : Fin 2 → TestIdx M := fun _ => .inr i.1.2.2

/-- Sites of the terms. -/
def kinX (i : KinJ M × (LatticeSite × LatticeSite)) : Fin 2 → LatticeSite :=
  ![squareSym i.1.1 i.2.1, squareSym i.1.1 i.2.2]

section Kin

variable {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)

/-- Moments of the four rows, uniformly in the depth. -/
lemma exists_row_mom : ∃ W : ℝ, 0 ≤ W ∧ ∀ h j, Mom (rowKer fam h j) fam.m_op W := by
  refine ⟨max (Extract.auxBound fam.m_op fam.C_M) (2 * (Real.sqrt fam.c0 * Real.exp fam.m_op)),
    le_max_of_le_right (by positivity), fun h j S => ?_⟩
  have hj : (∃ k : Fin 2, j = ⟨k.1, by omega⟩) ∨ ∃ k : Fin 2, j = ⟨k.1 + 2, by omega⟩ := by
    fin_cases j
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
  rcases hj with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine le_trans ?_ (le_max_right _ _)
    have hm := fam.hm_op.le
    have h1 : ∀ y ∈ S, |rowKer fam h ⟨k.1, by omega⟩ y| * Real.exp (fam.m_op * latNorm y) ≤
        (if y = Extract.ax k then Real.sqrt fam.c0 * Real.exp fam.m_op else 0) +
          if y = (0, 0) then Real.sqrt fam.c0 * Real.exp fam.m_op else 0 := fun y _ => by
      rw [Extract.rowKer_direct]
      by_cases hy : y = Extract.ax k
      · subst hy
        rw [ite_eq_left rfl, ite_eq_right (Extract.ax_ne_zero k), ite_eq_left rfl, ite_eq_right (Extract.ax_ne_zero k),
          Extract.latNorm_eq_len, Extract.len_ax, sub_zero, mul_one, abs_of_nonneg (Real.sqrt_nonneg _), Nat.cast_one,
          mul_one, add_zero]
      · by_cases hy0 : y = (0, 0)
        · subst hy0
          rw [ite_eq_right hy, ite_eq_right hy, ite_eq_left rfl, ite_eq_left rfl, zero_sub, mul_neg, mul_one, abs_neg,
            abs_of_nonneg (Real.sqrt_nonneg _), zero_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
          rw [show latNorm (0, 0) = 0 by simp [latNorm], mul_zero]; exact hm
        · rw [ite_eq_right hy, ite_eq_right hy, ite_eq_right hy0, ite_eq_right hy0]; simp
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    have h2 : 0 ≤ Real.sqrt fam.c0 * Real.exp fam.m_op := by positivity
    split_ifs <;> linarith
  · exact (Extract.auxKer_mom fam h k S).trans (le_max_left _ _)

lemma exists_kinC_sum (M : PCMGroupRep) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (h : ℕ) (μ : LatticeSite × LatticeSite → Prop) (r : ℝ),
    (∀ p, μ p → r ≤ latNorm p.1 + latNorm p.2) → (Summable fun i => |kinC M fam h μ i|) ∧
      ∑' i, |kinC M fam h μ i| ≤ C * Real.exp (-(fam.m_op * r)) := by
  obtain ⟨W, hW, hmom⟩ := exists_row_mom fam
  set C : ℝ := 1 + Fintype.card (KinJ M) * (W * W) with hC
  refine ⟨C, le_add_of_nonneg_right (by positivity), fun h μ r hμ => ?_⟩
  let w : Fin 4 → LatticeSite → ℝ := fun j y => |rowKer fam h j y| * Real.exp (fam.m_op * latNorm y)
  have hw0 : ∀ j y, 0 ≤ w j y := fun j y => by positivity
  have hws : ∀ j, Summable (w j) := fun j => summable_of_sum_le (hw0 j) (hmom h j)
  have hwt : ∀ j, ∑' y, w j y ≤ W := fun j => Real.tsum_le_of_sum_le (hw0 j) (hmom h j)
  have hpair : ∀ j, Summable fun p : LatticeSite × LatticeSite => w j p.1 * w j p.2 := fun j =>
    (hws j).mul_of_nonneg (hws j) (hw0 j) (hw0 j)
  have hle : ∀ (a : KinJ M) (p : LatticeSite × LatticeSite), |kinC M fam h μ (a, p)| ≤
      w a.2.1 p.1 * w a.2.1 p.2 * Real.exp (-(fam.m_op * r)) := fun a p => by
    unfold kinC
    dsimp only
    split_ifs with hp
    · have h1 := hμ p hp
      have h2 : 1 ≤ Real.exp (fam.m_op * latNorm p.1) * Real.exp (fam.m_op * latNorm p.2) *
          Real.exp (-(fam.m_op * r)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have := mul_le_mul_of_nonneg_left h1 fam.hm_op.le
        linarith
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
      have h3 : 0 ≤ |rowKer fam h a.2.1 p.1| * |rowKer fam h a.2.1 p.2| := by positivity
      calc 1 / 16 * (|rowKer fam h a.2.1 p.1| * |rowKer fam h a.2.1 p.2|)
          ≤ |rowKer fam h a.2.1 p.1| * |rowKer fam h a.2.1 p.2| := by linarith
        _ ≤ (|rowKer fam h a.2.1 p.1| * |rowKer fam h a.2.1 p.2|) *
            (Real.exp (fam.m_op * latNorm p.1) * Real.exp (fam.m_op * latNorm p.2) * Real.exp (-(fam.m_op * r))) :=
            le_mul_of_one_le_right h3 h2
        _ = _ := by simp only [w]; ring
    · rw [abs_zero]; exact mul_nonneg (mul_nonneg (hw0 _ _) (hw0 _ _)) (Real.exp_pos _).le
  have hs1 : ∀ a : KinJ M, Summable fun p => |kinC M fam h μ (a, p)| := fun a =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hle a) ((hpair a.2.1).mul_right _)
  have hs2 : Summable fun i => |kinC M fam h μ i| :=
    (summable_prod_of_nonneg fun _ => abs_nonneg _).mpr ⟨hs1, (hasSum_fintype _).summable⟩
  refine ⟨hs2, ?_⟩
  rw [hs2.tsum_prod, tsum_fintype]
  have h4 : ∀ a : KinJ M, ∑' p, |kinC M fam h μ (a, p)| ≤ W * W * Real.exp (-(fam.m_op * r)) := fun a => by
    refine ((hs1 a).tsum_le_tsum (hle a) ((hpair a.2.1).mul_right _)).trans ?_
    rw [tsum_mul_right]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [← (hws a.2.1).tsum_mul_tsum (hws a.2.1) (hpair a.2.1)]
    exact mul_le_mul (hwt _) (hwt _) (tsum_nonneg (hw0 _)) hW
  refine (Finset.sum_le_sum fun a _ => h4 a).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [hC]; linarith

/-- The pairing of two rows at the spins `exp(u)`, seen from a turn. -/
lemma ip_expU (hT : IsLieFrame M T) (g : Fin 8) (p : LatticeSite × LatticeSite) (u : LatticeSite → Fin M.dim → ℝ) :
    ip M p (fun x => expU M T u (squareSym g x)) = ∑ k, relA T (.inr k) (u (squareSym g p.1), u (0, 0)) *
      relA T (.inr k) (u (squareSym g p.2), u (0, 0)) := by
  unfold ip
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∀ y, rel M (unitMat M.repDim k) y (fun x => expU M T u (squareSym g x)) =
      relA T (.inr k) (u (squareSym g y), u (0, 0)) := fun y => by
    rw [← rel_expG hT]
    unfold rel expU
    simp only [vac_sym_zero]; rfl
  rw [h1, h1]

/-- The sum over all terms, turn by turn and component by component. -/
lemma kin_latSum (hT : IsLieFrame M T) (h : ℕ) (μ : LatticeSite × LatticeSite → Prop)
    (u : LatticeSite → Fin M.dim → ℝ) (hs : Summable fun i => |kinC M fam h μ i|) :
    latSum T (kinC M fam h μ) kinB kinX u = 1 / 16 * ∑ g : Fin 8, ∑ c : Fin 4,
      ∑' p : LatticeSite × LatticeSite, if μ p then rowKer fam h c p.1 * rowKer fam h c p.2 *
        ip M p (fun x => expU M T u (squareSym g x)) else 0 := by
  have hs' := latSum_summable' hT hs kinB kinX u
  unfold latSum
  rw [hs'.tsum_prod, tsum_fintype, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : ∀ k, Summable fun p : LatticeSite × LatticeSite => kinC M fam h μ ((g, c, k), p) *
      ∏ i, relA T (kinB (((g, c, k), p) : KinJ M × _) i) (u (kinX (((g, c, k), p) : KinJ M × _) i), u (0, 0)) :=
    fun k => hs'.prod_factor (g, c, k)
  rw [← Summable.tsum_finsetSum fun k _ => h1 k, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [ip_expU hT]
  unfold kinC
  dsimp only
  split_ifs
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.prod_univ_two]
    simp only [kinB, kinX, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp

/-- Kinetic energy of the ball. -/
lemma kinBall_expU {𝒟 : VacData M σ} (hT : IsLieFrame M T) (hTe : 𝒟.T = T) (u : LatticeSite → Fin M.dim → ℝ) :
    𝒟.kinBall (expU M T u) = latSum T (kinC M 𝒟.fam (𝒟.h + 1) (nearPair 𝒟.R')) kinB kinX u := by
  obtain ⟨C, -, hsum⟩ := exists_kinC_sum 𝒟.fam M
  have hs := (hsum (𝒟.h + 1) (nearPair 𝒟.R') 0 fun p _ =>
    add_nonneg (Extract.latNorm_nonneg _) (Extract.latNorm_nonneg _)).1
  rw [kin_latSum 𝒟.fam hT _ _ u hs, kinBall_eq]
  congr 1
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c _ => ?_
  have h1 : kinRow 𝒟 g c (expU M T u) = ∑ y ∈ latticeBall 𝒟.R', (rowKer 𝒟.fam (𝒟.h + 1) c y : ℂ) •
      chordMat (fun x => expU M T u (squareSym g x)) y := by
    unfold kinRow chordMat
    simp only [vac_sym_zero]; rfl
  rw [h1, ← sum_near_ip, tsum_eq_sum (s := nearSet 𝒟.R') fun p hp => ite_eq_right fun h => hp (mem_nearSet.mpr h)]
  exact Finset.sum_congr rfl fun p hp => (ite_eq_left (mem_nearSet.mp hp)).symm

/-! ### 4. The kinetic energy on a torus -/

/-- A row of the kernel on the torus as a sum over `ℤ²`. -/
lemma fold_row' (h n : ℕ) [NeZero n] (j : Fin 4) (x : TorusSite n) (φ : TorusSite n → ℝ) :
    ∑ y : TorusSite n, torusXAt fam h n (j, x) y * φ y =
      ∑' z : LatticeSite, rowKer fam h j z * φ (Extract.place x z) := by
  obtain ⟨W, -, hW⟩ := exists_row_mom fam
  have hsa : Summable (rowKer fam h j) := (hW h j).summable fam.hm_op.le
  have hφ : ∃ C, ∀ y, |φ y| ≤ C := ⟨∑ y, |φ y|, fun y =>
    Finset.single_le_sum (f := fun y => |φ y|) (fun y _ => abs_nonneg _) (Finset.mem_univ y)⟩
  obtain ⟨C, hC⟩ := hφ
  let F : LatticeSite → ℝ := fun v => rowKer fam h j (v - liftSite x) * φ (projTorus n v)
  have hF : Summable F := by
    have h1 : Summable fun v => rowKer fam h j (v - liftSite x) := (Equiv.subRight (liftSite x)).summable_iff.mpr hsa
    refine Summable.of_norm_bounded (h1.norm.mul_right C) fun v => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have hF' : Summable fun p : TorusSite n × LatticeSite => F (torusLatticeEquiv n p) :=
    (torusLatticeEquiv n).summable_iff.mpr hF
  have hproj : ∀ p : TorusSite n × LatticeSite, projTorus n (torusLatticeEquiv n p) = p.1 := fun p => by
    have h1 := (torusLatticeEquiv n).symm_apply_apply p
    exact congrArg Prod.fst h1
  have e1 : ∀ y : TorusSite n, torusXAt fam h n (j, x) y * φ y = ∑' k, F (torusLatticeEquiv n (y, k)) := fun y => by
    unfold torusXAt
    rw [← tsum_mul_right]
    refine tsum_congr fun k => ?_
    simp only [F, hproj]
    rw [Extract.X_ker_eq]
    rfl
  simp only [e1]
  rw [← tsum_fintype (L := .unconditional _), ← hF'.tsum_prod, (torusLatticeEquiv n).tsum_eq F,
    ← (Equiv.addRight (liftSite x)).tsum_eq F]
  refine tsum_congr fun z => ?_
  simp only [F, Equiv.coe_addRight, add_sub_cancel_right]
  congr 2
  have h2 : projTorus n (z + liftSite x) = projTorus n z + projTorus n (liftSite x) := by
    unfold projTorus; ext <;> simp
  rw [h2, projTorus_lift, add_comm]; rfl

/-- The square of one row is a sum over pairs. -/
theorem row_sq' (h n : ℕ) [NeZero n] (j : Fin 4) (x : TorusSite n) (V : TorusConfig M n) :
    frobNormSq (∑ y : TorusSite n, (torusXAt fam h n (j, x) y : ℂ) • (M.ρ (V y) - 1)) =
      ∑' p : LatticeSite × LatticeSite, rowKer fam h j p.1 * rowKer fam h j p.2 * ip M p (anchoredCfg V x) := by
  have hU1 : (M.ρ (V x))ᴴ * ((M.ρ (V x))ᴴ)ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact M.ρ_unitary _
  have hq0 : anchoredCfg V x (0, 0) = V x := by
    change V (Extract.place x (0, 0)) = V x
    rw [Extract.place_zero]
  have hXsum : ∑ y, torusXAt fam h n (j, x) y = 0 := by
    have h1 := fold_row' fam h n j x fun _ => 1
    simp only [mul_one] at h1
    exact h1.trans (Extract.rowKer_sum fam h j)
  obtain ⟨W, -, hW⟩ := exists_row_mom fam
  have hsa : Summable (rowKer fam h j) := (hW h j).summable fam.hm_op.le
  refine Extract.frob_pairs _ (M.ρ (V x))ᴴ hU1 (rowKer fam h j)
    (fun k z => rel M (unitMat M.repDim k) z (anchoredCfg V x))
    (fun k => Summable.of_norm_bounded (hsa.norm.mul_right (Real.sqrt (frobNormSq (unitMat M.repDim k)) *
      (2 * Real.sqrt M.repDim))) fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (Extract.abs_rel_le _ _ _) (norm_nonneg _)) fun k => ?_
  rw [Extract.row_coord _ hXsum, fold_row' fam h n j x fun y =>
    frobInner (unitMat M.repDim k) (M.ρ (V y) * (M.ρ (V x))ᴴ - 1)]
  refine tsum_congr fun z => ?_
  unfold rel
  rw [hq0]
  rfl

/-- **Kinetic energy at the anchor `0` of a torus.** -/
theorem kinAnchor_expU {𝒟 : VacData M σ} (hT : IsLieFrame M T) (m : ℕ) [NeZero m] (Y : TorusSite m → Fin M.dim → ℝ) :
    𝒟.full.kinAnchor m (fun x => expG M T (Y x)) =
      latSum T (kinC M 𝒟.fam (𝒟.h + 1) fun _ => True) kinB kinX (perU Y) := by
  obtain ⟨C, -, hsum⟩ := exists_kinC_sum 𝒟.fam M
  have hs := (hsum (𝒟.h + 1) (fun _ => True) 0 fun p _ =>
    add_nonneg (Extract.latNorm_nonneg _) (Extract.latNorm_nonneg _)).1
  rw [kin_latSum 𝒟.fam hT _ _ _ hs]
  set V : TorusConfig M m := fun x => expG M T (Y x) with hV
  have h0 : ∀ (g : Fin 8) (Z : TorusSite m), coarseTurn m g Z = 0 ↔ Z = 0 := fun g Z => by
    have h1 : coarseTurn m g (0 : TorusSite m) = 0 := by
      have h2 := vac_proj_sym m g (0, 0)
      rw [vac_sym_zero] at h2
      have h3 : projTorus m (0, 0) = (0 : TorusSite m) := by unfold projTorus; ext <;> simp
      rw [h3] at h2; exact h2.symm
    constructor
    · intro h2; exact (vac_turn (0 : ZMod m) g).injective (h2.trans h1.symm)
    · rintro rfl; exact h1
  have hstack : ∀ (g : Fin 8) (c : Fin 4), frobNormSq (𝒟.full.coarseStack m V (g, c, 0)) =
      1 / 8 * ∑' p : LatticeSite × LatticeSite, rowKer 𝒟.fam (𝒟.h + 1) c p.1 * rowKer 𝒟.fam (𝒟.h + 1) c p.2 *
        ip M p (fun x => expU M T (perU Y) (squareSym g x)) := fun g c => by
    have h1 : 𝒟.full.coarseStack m V (g, c, 0) = ((StepModel.rowWeight : ℝ) : ℂ) • ∑ Z : TorusSite m,
        (torusXAt 𝒟.fam (𝒟.h + 1) m (c, 0) Z : ℂ) • (M.ρ (V (coarseTurn m g Z)) - 1) := by
      have h2 : ∑ Z : TorusSite m, torusXAt 𝒟.fam (𝒟.h + 1) m (c, 0) Z = 0 := by
        have h3 := fold_row' 𝒟.fam (𝒟.h + 1) m c 0 fun _ => 1
        simp only [mul_one] at h3
        exact h3.trans (Extract.rowKer_sum 𝒟.fam (𝒟.h + 1) c)
      have h4 : ∑ Z : TorusSite m, (torusXAt 𝒟.fam (𝒟.h + 1) m (c, 0) Z : ℂ) • (M.ρ (V (coarseTurn m g Z)) - 1) =
          ∑ Z : TorusSite m, (torusXAt 𝒟.fam (𝒟.h + 1) m (c, 0) Z : ℂ) • M.ρ (V (coarseTurn m g Z)) := by
        simp only [smul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_smul, ← Complex.ofReal_sum, h2, Complex.ofReal_zero, zero_smul, sub_zero]
      rw [h4]
      unfold StepModel.coarseStack
      congr 1
      refine Finset.sum_congr rfl fun Z _ => ?_
      congr 2
      unfold StepModel.kerX' torusXAt
      refine tsum_congr fun k => ?_
      exact ite_eq_left (c := 𝒟.full.cut (𝒟.L * latDist (liftSite (0 : TorusSite m))
        (latAdd (liftSite Z) (latScale (m : ℤ) k)))) trivial
    rw [h1, frobNormSq_smul_vac, row_sq' 𝒟.fam (𝒟.h + 1) m c 0 fun Z => V (coarseTurn m g Z)]
    have h5 : StepModel.rowWeight ^ 2 = 1 / 8 := by unfold StepModel.rowWeight; rw [Real.sq_sqrt (by norm_num)]
    rw [h5]
    have h6 : anchoredCfg (fun Z => V (coarseTurn m g Z)) 0 = fun x => expU M T (perU Y) (squareSym g x) := by
      funext z
      change V (coarseTurn m g (0 + projTorus m z)) = V (projTorus m (squareSym g z))
      rw [zero_add, vac_proj_sym]; rfl
    rw [h6]
  unfold StepModel.kinAnchor
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, h0, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [hstack]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

end Kin

end PCMMassGap
