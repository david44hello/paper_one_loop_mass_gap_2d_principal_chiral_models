-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExpFull30B
public import PCMMassGap.Proofs.SectionThreeVacuumCanon30B
import Mathlib

/-!
# Section 3, the vacuum part: the vertices for cut and for complete kernels

* `PB.list`, `vacx_color_pb`, `vacx_quad_pb`: a list that is cut at the path length `R` and the same list without a cut have
  close values at close spins.
* `VacData.CmpV`: the conditions of `Cmp`, together with conditions on the projection, on the lists and on the Haar density.
* `VacData.CmpV.vertex`: each vertex of the model with cut kernels is close to the vertex with complete kernels, if the
  angles of both models are small.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology Matrix.Norms.Operator
open Classical Filter
open Extract (pairPar)

variable {M : PCMGroupRep} {σ : ℝ}

/-! ### 1. Lists -/

section Lists

variable {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {A K a : ℝ}

/-- Sums against two families of coefficients below a common one. -/
lemma PB.list (hA : 0 ≤ A) {ι : Type*} {c₀ c₁ c c' : ι → ℝ} (h0 : Summable fun i => |c₀ i|) (h0' : ∑' i, |c₀ i| ≤ a)
    (h1 : Summable fun i => |c₁ i|) (h1' : A * ∑' i, |c₁ i| ≤ a) (e1 : ∀ i, |c i| ≤ |c₀ i|) (e2 : ∀ i, |c' i| ≤ |c₀ i|)
    (e3 : ∀ i, |c i - c' i| ≤ |c₁ i|) {f g : ι → ℝ} (hf : ∀ i, PB A K (f i) (g i)) (hK : 0 ≤ K) :
    PB A (2 * a * K) (∑' i, c i * f i) (∑' i, c' i * g i) := by
  have s1 : Summable fun i => |c i| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) e1 h0
  have s2 : Summable fun i => |c' i| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) e2 h0
  have s3 : Summable fun i => |c i - c' i| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) e3 h1
  exact PB.tsum hA s1 s2 ((s1.tsum_le_tsum e1 h0).trans h0') ((s2.tsum_le_tsum e2 h0).trans h0')
    ((mul_le_mul_of_nonneg_left (s3.tsum_le_tsum e3 h1) hA).trans h1') hf hK

/-- Color lists. -/
lemma vacx_color_pb (hσ : 0 < σ) {n : ℕ} (hn : n ≤ 6) (c : ColorList M n σ) {R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hc : weightedL1Norm c ≤ a) (hAR : A * Real.exp (-(σ / 2 * R)) ≤ 1) (hK : 1 ≤ K) {q q' : LatticeSite → M.G}
    (h : ∀ x i, PB A K (relCoord M T q x i) (relCoord M T q' x i)) :
    PB A (2 * a * (2 * K) ^ 6) (evalColor T c (fun u => u ≤ R) q) (evalColor T c (fun _ => True) q') := by
  have e : ∀ (mask : ℝ → Prop) (q : LatticeSite → M.G), evalColor T c mask q =
      ∑' p, colC c mask p * ∏ i, relCoord M T q (p.2 i) (p.1 i) := fun mask q => by
    unfold evalColor colC
    refine tsum_congr fun p => ?_
    split_ifs
    · rfl
    · rw [mul_zero, zero_mul]
  obtain ⟨s0, b0⟩ := colC_sum hσ c (mask := fun u => 0 ≤ u) le_rfl fun u hu => hu
  obtain ⟨s1, b1⟩ := colC_sum hσ c (mask := fun u => R ≤ u) hR fun u hu => hu
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at b0
  have ha : 0 ≤ a := (tsum_nonneg fun _ => abs_nonneg _).trans (b0.trans hc)
  have hpos : ∀ p : (Fin n → Fin M.dim) × (Fin n → LatticeSite), 0 ≤ pathParam p.2 := fun p =>
    zero_le_one.trans (Extract.one_le_pathParam p.2)
  have b1' : A * ∑' p, |colC c (fun u => R ≤ u) p| ≤ a := by
    have hw : 0 ≤ weightedL1Norm c := (tsum_nonneg fun _ => abs_nonneg _).trans b0
    calc _ ≤ A * (weightedL1Norm c * Real.exp (-(σ / 2 * R))) := mul_le_mul_of_nonneg_left b1 hA
      _ = weightedL1Norm c * (A * Real.exp (-(σ / 2 * R))) := by ring
      _ ≤ weightedL1Norm c * 1 := mul_le_mul_of_nonneg_left hAR hw
      _ ≤ a := by rw [mul_one]; exact hc
  rw [e, e]
  have hK2 : (1 : ℝ) ≤ 2 * K := by linarith
  refine PB.list hA s0 (b0.trans hc) s1 b1' (fun p => ?_) (fun p => ?_) (fun p => ?_) (fun p => ?_)
    (pow_nonneg (by linarith) 6)
  · unfold colC
    rw [ite_eq_left (hpos p)]
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  · unfold colC
    rw [ite_eq_left (hpos p), ite_eq_left trivial]
  · unfold colC
    rw [ite_eq_left trivial]
    by_cases h1 : pathParam p.2 ≤ R
    · rw [ite_eq_left h1, sub_self, abs_zero]; exact abs_nonneg _
    · rw [ite_eq_right h1, ite_eq_left (not_le.mp h1).le, zero_sub, abs_neg]
  · have h1 := PB.prod hA (Finset.univ : Finset (Fin n)) hK fun i _ => h (p.2 i) (p.1 i)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact h1.mono (pow_le_pow_right₀ hK2 hn)

/-- A quadratic list as one sum over products of two coordinates. -/
lemma vacx_evalQuad_tsum (hσ : 0 < σ) (c : FullQuadCoeffSpace σ) {mask : ℝ → Prop} {r : ℝ} (hr : ∀ u, mask u → r ≤ u)
    (q : LatticeSite → M.G) : evalQuad T c mask q =
      ∑' i, quadC M c mask i * ∏ k : Fin 2, relCoord M T q (quadX i.1 i.2.1 k) i.2.2 := by
  obtain ⟨C, -, h⟩ := exists_quadC_sum M hσ
  have hs := (h c mask r hr).1
  obtain ⟨G, hG, hb⟩ := exists_rel_bound T
  have hs' : Summable fun i => quadC M c mask i * ∏ k : Fin 2, relCoord M T q (quadX i.1 i.2.1 k) i.2.2 := by
    refine Summable.of_norm_bounded (hs.mul_right (G * G)) fun i => ?_
    rw [Real.norm_eq_abs, abs_mul, Fin.prod_univ_two, abs_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (abs_nonneg _) (by linarith)) (abs_nonneg _)
    · rw [relCoord_eq_rel]; exact hb _ _ _
    · rw [relCoord_eq_rel]; exact hb _ _ _
  rw [hs'.tsum_prod]
  unfold evalQuad
  refine tsum_congr fun rs => ?_
  rw [tsum_fintype]
  have h1 : ∑ j : QuadJ M, quadC M c mask (rs, j) * ∏ k : Fin 2, relCoord M T q (quadX rs j.1 k) j.2 =
      (if mask (pairPar rs) then c.coeff rs else 0) * quadPacket M T q rs := by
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
      rw [Fin.prod_univ_two]; rfl
    · rw [← Finset.sum_coe_sort unitSteps2D, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.prod_univ_two]
      simp only [quadW, quadX, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  refine Eq.trans ?_ h1.symm
  change _ * (if mask (pairPar rs) then _ else 0) = _
  split_ifs <;> simp

/-- Quadratic lists. -/
lemma vacx_quad_pb (hσ : 0 < σ) (c : FullQuadCoeffSpace σ) {R : ℝ} (hA : 0 ≤ A)
    (hc : ∀ (mask : ℝ → Prop) (r : ℝ), (∀ u, mask u → r ≤ u) →
      ∑' i, |quadC M c mask i| ≤ a * Real.exp (-(σ / 2 * r)))
    (hAR : A * Real.exp (-(σ / 2 * R)) ≤ 1) (hK : 1 ≤ K) {q q' : LatticeSite → M.G}
    (h : ∀ x i, PB A K (relCoord M T q x i) (relCoord M T q' x i)) :
    PB A (2 * a * (2 * K) ^ 6) (evalQuad T c (fun u => u ≤ R) q) (evalQuad T c (fun _ => True) q') := by
  obtain ⟨C, -, hsum⟩ := exists_quadC_sum M hσ
  have s0 := (hsum c (fun u => 0 ≤ u) 0 fun u hu => hu).1
  have s1 := (hsum c (fun u => R ≤ u) R fun u hu => hu).1
  have b0 := hc (fun u => 0 ≤ u) 0 fun u hu => hu
  have b1 := hc (fun u => R ≤ u) R fun u hu => hu
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at b0
  have ha : 0 ≤ a := (tsum_nonneg fun _ => abs_nonneg _).trans b0
  have hpos : ∀ p : LatticeSite × LatticeSite, 0 ≤ pairPar p := fun p => by
    rw [Extract.pairPar_eq]
    have := Extract.latNorm_nonneg p.1; have := Extract.latNorm_nonneg p.2; linarith
  have b1' : A * ∑' p, |quadC M c (fun u => R ≤ u) p| ≤ a := by
    calc _ ≤ A * (a * Real.exp (-(σ / 2 * R))) := mul_le_mul_of_nonneg_left b1 hA
      _ = a * (A * Real.exp (-(σ / 2 * R))) := by ring
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hAR ha
      _ = a := mul_one a
  -- the length of a pair is never negative
  have epos : ∀ (mask : ℝ → Prop) (q : LatticeSite → M.G),
      evalQuad T c mask q = evalQuad T c (fun u => 0 ≤ u ∧ mask u) q := fun mask q => by
    unfold evalQuad
    refine tsum_congr fun rs => ?_
    congr 1
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨hpos rs, h1⟩ h2
    · exact absurd h2.2 h1
    · rfl
  rw [epos, epos (fun _ => True), vacx_evalQuad_tsum hσ c (r := 0) (fun u hu => hu.1),
    vacx_evalQuad_tsum hσ c (r := 0) fun u hu => hu.1]
  have hK2 : (1 : ℝ) ≤ 2 * K := by linarith
  refine PB.list hA s0 b0 s1 b1' (fun p => ?_) (fun p => ?_) (fun p => ?_) (fun p => ?_) (pow_nonneg (by linarith) 6)
  · unfold quadC
    rw [abs_mul, abs_mul, ite_eq_left (hpos p.1)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  · unfold quadC
    rw [ite_eq_left (hpos p.1), ite_eq_left ⟨hpos p.1, trivial⟩]
  · unfold quadC
    rw [ite_eq_left (⟨hpos p.1, trivial⟩ : 0 ≤ pairPar p.1 ∧ True), ← sub_mul, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    by_cases h1 : pairPar p.1 ≤ R
    · rw [ite_eq_left ⟨hpos p.1, h1⟩, sub_self, abs_zero]; exact abs_nonneg _
    · rw [ite_eq_right fun h2 => h1 h2.2, ite_eq_left (not_le.mp h1).le, zero_sub, abs_neg]
  · have h1 := PB.prod hA (Finset.univ : Finset (Fin 2)) hK fun k _ => h (quadX p.1 p.2.1 k) p.2.2
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact h1.mono (pow_le_pow_right₀ hK2 (by norm_num))

end Lists

/-! ### 2. The conditions -/

/-- Conditions for the comparison of the vertices. -/
structure VacData.CmpV (𝒟 : VacData M σ) (m : ℕ) [NeZero m] (A a r : ℝ) : Prop where
  base : 𝒟.Cmp m A a r
  sig : 0 < σ
  lie : IsLieFrame M 𝒟.T
  r_pos : 0 < r
  tube : a * (r * r) < 𝒟.spec.δ ^ 2
  haar : ∀ u v : Fin M.dim → ℝ, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖logHaar M 𝒟.T u - logHaar M 𝒟.T v‖ ≤ a * ‖u - v‖
  cap : 𝒟.lists.CapLe a
  quad : ∀ c : FullQuadCoeffSpace σ, (c = 𝒟.lists.I2 ∨ c = 𝒟.lists.J2) → ∀ (mask : ℝ → Prop) (r : ℝ),
    (∀ u, mask u → r ≤ u) → ∑' i, |quadC M c mask i| ≤ a * Real.exp (-(σ / 2 * r))
  list : A * Real.exp (-(σ / 2 * 𝒟.R)) ≤ 1
  b_one : 1 ≤ 𝒟.b

namespace VacData.CmpV

open StepModel

variable {𝒟 : VacData M σ} {m : ℕ} [NeZero m] {A a r : ℝ}

/-! ### 3. Rows for general angles -/

/-- Linear parts of the fine rows. -/
lemma lin (h : 𝒟.CmpV m A a r) {ξ ξ' : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ} (hξ : ∀ x, PB A (a ^ 20) (ξ x) (ξ' x))
    (f : FineRow m 𝒟.L) (i : Fin M.dim) : PB A (a ^ 22) (𝒟.model.linF m ξ f i) (𝒟.full.linF m ξ' f i) := by
  have hA := h.base.A_pos.le
  have h1 := PB.ker hA (h.base.kX f.2) (fun y => (hξ (fineTurn m 𝒟.L f.1 y)).coord hA i) (pow_nonneg h.base.a_pos.le 20)
  exact ((h1.smul hA rowWeight).mono (h.base.rw_le h1.nonneg)).mono (h.base.kstep 20)

lemma torusQ_row (h : 𝒟.CmpV m A a r) (Y : TorusSite m) : ∑ x, |torusQ smoothL5Profile1D 𝒟.L m Y x| ≤ a := by
  have hL := h.base.six_le
  have h1 : ∀ x, |torusQ smoothL5Profile1D 𝒟.L m Y x| ≤ ∑ p : Fin 𝒟.L × Fin 𝒟.L,
      if blockPt m 𝒟.L Y p = x then smoothL5BumpWeight 𝒟.L p else 0 := fun x => by
    rw [torusQ_eq_sum hL]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
    split_ifs
    · rw [mul_one, abs_of_nonneg (smoothL5BumpWeight_nonneg 𝒟.L hL p)]
    · rw [mul_zero, abs_zero]
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [smoothL5BumpWeight_sum 𝒟.L hL]; exact h.base.one_le

/-- Linear parts of the observation rows. -/
lemma linObs (h : 𝒟.CmpV m A a r) {ξ ξ' : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ} (hξ : ∀ x, PB A (a ^ 20) (ξ x) (ξ' x))
    (o : ObsRow m) (i : Fin M.dim) : PB A (a ^ 22) (StepModel.linO (M := M) (L := 𝒟.L) m ξ o i)
      (StepModel.linO (M := M) (L := 𝒟.L) m ξ' o i) := by
  have hA := h.base.A_pos.le
  have h1 := PB.ker hA (KB.refl (A := A) (h.torusQ_row (coarseTurn m o.1 o.2))) (fun x => (hξ x).coord hA i)
    (pow_nonneg h.base.a_pos.le 20)
  exact (((h1.smul hA rowWeight).mono (h.base.rw_le h1.nonneg)).mono (h.base.kstep 20)).neg

/-- Sums of squares over the colors. -/
lemma squares (h : 𝒟.CmpV m A a r) {u u' v v' : Fin M.dim → ℝ} (hu : ∀ i, PB A (a ^ 22) (u i) (u' i))
    (hv : ∀ i, PB A (a ^ 11) (v i) (v' i)) :
    PB A (a ^ 48) (∑ i, (u i + v i) ^ 2) (∑ i, (u' i + v' i) ^ 2) := by
  have hA := h.base.A_pos.le
  have h1 : ∀ i, PB A (a ^ 47) ((u i + v i) ^ 2) ((u' i + v' i) ^ 2) := fun i => by
    have h2 := ((hu i).add hA (hv i)).mono (K' := a ^ 23) (by
      calc a ^ 22 + a ^ 11 ≤ a ^ 22 + a ^ 22 := add_le_add_right (h.base.pw (by norm_num)) _
        _ = 2 * a ^ 22 := by ring
        _ ≤ _ := h.base.dbl _)
    have h3 := (h2.mul hA h2).mono (K' := a ^ 47) (by
      calc 2 * (a ^ 23 * a ^ 23) = 2 * a ^ 46 := by ring
        _ ≤ _ := h.base.dbl _)
    rw [sq, sq]; exact h3
  refine (PB.sum hA Finset.univ fun i _ => h1 i).mono ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (M.dim : ℝ) * a ^ 47 ≤ a * a ^ 47 := mul_le_mul_of_nonneg_right h.base.dim (pow_nonneg h.base.a_pos.le _)
    _ = a ^ 48 := by ring

/-- Squares of norms. -/
lemma nsq (h : 𝒟.CmpV m A a r) {k : ℕ} {X Y : EMat M.repDim} (hX : PB A (a ^ k) X Y) :
    PB A (a ^ (2 * k + 2)) (frobNormSq X) (frobNormSq Y) := by
  refine (PB.frob h.base.A_pos.le h.base.a_pos.le h.base.frob hX hX).mono ?_
  calc 2 * a * (a ^ k * a ^ k) = 2 * a ^ (2 * k + 1) := by ring
    _ ≤ _ := h.base.dbl _

/-- Factors of the vertices. -/
lemma fac (h : 𝒟.CmpV m A a r) {k : ℕ} (hk : k ≤ 341) {x y : ℝ} (hx : PB A (a ^ k) x y) :
    PB A (𝒟.b * a ^ 341) (𝒟.b * x) (𝒟.b * y) ∧ PB A (𝒟.b * a ^ 341) (𝒟.b / 2 * x) (𝒟.b / 2 * y) := by
  have hA := h.base.A_pos.le
  have hb : 0 < 𝒟.b := by linarith [h.b_one]
  have h1 := hx.mono (h.base.pw hk)
  constructor
  · have h2 := h1.smul hA 𝒟.b
    rwa [abs_of_pos hb] at h2
  · have h2 := h1.smul hA (𝒟.b / 2)
    rw [abs_of_pos (by positivity)] at h2
    exact h2.mono (mul_le_mul_of_nonneg_right (by linarith) h1.nonneg)

/-! ### 4. The spins -/

section Spins

variable (h : 𝒟.CmpV m A a r) (V : TorusConfig M m) {Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)}
  (hZ : ∀ p, |Real.sqrt 𝒟.b⁻¹ * Z p| ≤ 1) (h1 : ∀ x, a * ‖𝒟.model.angle m 𝒟.b V Z x‖ ≤ r)
  (h2 : ∀ x, a * ‖𝒟.full.angle m 𝒟.b V Z x‖ ≤ r)

include h

lemma small_r {n : ℕ} {ξ : Fin n → ℝ} (hξ : a * ‖ξ‖ ≤ r) : ‖ξ‖ ≤ r :=
  (le_mul_of_one_le_left (norm_nonneg _) h.base.one_le).trans hξ

/-- An exponential of a small angle is close to one. -/
lemma expo_small {ξ : Fin M.dim → ℝ} (hξ : a * ‖ξ‖ ≤ r) : ‖expMat 𝒟.T ξ - 1‖ ≤ r := by
  have e1 := h.base.exp_lip ξ 0 (h.small_r hξ) (by rw [norm_zero]; exact h.r_pos.le)
  rw [expMat_zero, sub_self, sub_zero, sub_zero] at e1
  exact e1.trans hξ

omit h in
lemma rho_spin (hT : IsLieFrame M 𝒟.T) (𝒮 : StepModel M 𝒟.L σ) (hS : 𝒮.T = 𝒟.T) (x : TorusSite (m * 𝒟.L)) :
    M.ρ (𝒮.spin m 𝒟.b V Z x) = expMat 𝒟.T (𝒮.angle m 𝒟.b V Z x) * M.ρ (V (blockOfFine m 𝒟.L x)) := by
  unfold StepModel.spin
  rw [map_mul, hS, hT.rho_expG_eq]

include hZ h1 h2

lemma expo (x : TorusSite (m * 𝒟.L)) : PB A (a ^ 22) (expMat 𝒟.T (𝒟.model.angle m 𝒟.b V Z x))
    (expMat 𝒟.T (𝒟.full.angle m 𝒟.b V Z x)) := by
  have hA := h.base.A_pos.le
  have e1 := PB.lip hA (f := fun u => expMat 𝒟.T u - 1) h.base.a_pos.le h.base.exp_lip
    (by rw [expMat_zero, sub_self]) (h.base.ang V hZ x) (h.small_r (h1 x)) (h.small_r (h2 x))
  have e2 := e1.add hA (PB.const (A := A) h.base.one)
  simp only [sub_add_cancel] at e2
  refine e2.mono ?_
  calc a * a ^ 20 + a = a ^ 21 + a ^ 1 := by ring
    _ ≤ a ^ 21 + a ^ 21 := add_le_add_right (h.base.pw (by norm_num)) _
    _ = 2 * a ^ 21 := by ring
    _ ≤ _ := h.base.dbl _

lemma sp (x : TorusSite (m * 𝒟.L)) : PB A (a ^ 24) (M.ρ (𝒟.model.spin m 𝒟.b V Z x) : EMat M.repDim)
    (M.ρ (𝒟.full.spin m 𝒟.b V Z x)) := by
  rw [rho_spin V h.lie 𝒟.model rfl, rho_spin V h.lie 𝒟.full rfl]
  refine ((h.expo V hZ h1 h2 x).mat_mul h.base.A_pos.le (h.base.rhoC _)).mono ?_
  calc 2 * (a ^ 22 * a ^ 1) = 2 * a ^ 23 := by ring
    _ ≤ _ := h.base.dbl _

omit hZ h1 h2 in
/-- Inverses of close elements. -/
lemma star {g g' : M.G} {k : ℕ} (hk : 1 ≤ k) (hg : PB A (a ^ k) (M.ρ g : EMat M.repDim) (M.ρ g')) :
    PB A (a ^ (k + 2)) ((M.ρ g)ᴴ : EMat M.repDim) (M.ρ g')ᴴ := by
  have ha := h.base.a_pos.le
  have h3 : ∀ g : M.G, ‖((M.ρ g)ᴴ : EMat M.repDim)‖ ≤ a := fun g => by rw [Extract.rho_star]; exact h.base.rho _
  have h4 : a ≤ a ^ (k + 2) := by
    calc a = a ^ 1 := (pow_one a).symm
      _ ≤ _ := h.base.pw (by omega)
  refine ⟨(h3 g).trans h4, (h3 g').trans h4, ?_⟩
  have e : ((M.ρ g)ᴴ : EMat M.repDim) - (M.ρ g')ᴴ = -((M.ρ g)ᴴ * (M.ρ g - M.ρ g') * (M.ρ g')ᴴ) := by
    have e1 : (M.ρ g)ᴴ * M.ρ g = 1 := M.ρ_unitary g
    have e2 : M.ρ g' * (M.ρ g')ᴴ = 1 := by rw [Extract.rho_star, ← map_mul, mul_inv_cancel, map_one]
    rw [mul_sub, sub_mul, e1, one_mul, mul_assoc, e2, mul_one, neg_sub]
  rw [e, norm_neg]
  calc A * ‖(M.ρ g)ᴴ * (M.ρ g - M.ρ g') * (M.ρ g')ᴴ‖ ≤ A * (a * ‖(M.ρ g : EMat M.repDim) - M.ρ g'‖ * a) := by
        refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) h.base.A_pos.le
        exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h3 g) (norm_nonneg _))) (h3 g')
          (norm_nonneg _) (by positivity)
    _ = a * a * (A * ‖(M.ρ g : EMat M.repDim) - M.ρ g'‖) := by ring
    _ ≤ a * a * a ^ k := mul_le_mul_of_nonneg_left hg.dist (by positivity)
    _ = a ^ (k + 2) := by ring

/-- Relative coordinates of the spins. -/
lemma rel (x₀ : TorusSite (m * 𝒟.L)) (x : LatticeSite) (i : Fin M.dim) :
    PB A (a ^ 55) (relCoord M 𝒟.T (anchoredCfg (𝒟.model.spin m 𝒟.b V Z) x₀) x i)
      (relCoord M 𝒟.T (anchoredCfg (𝒟.full.spin m 𝒟.b V Z) x₀) x i) := by
  have hA := h.base.A_pos.le
  have e1 := h.sp V hZ h1 h2 (x₀ + projTorus (m * 𝒟.L) x)
  have e2 := h.star (by norm_num) (h.sp V hZ h1 h2 (x₀ + projTorus (m * 𝒟.L) (0, 0)))
  have e3 := (e1.mat_mul hA e2).mono (K' := a ^ 51) (by
    calc 2 * (a ^ 24 * a ^ (24 + 2)) = 2 * a ^ 50 := by ring
      _ ≤ _ := h.base.dbl _)
  have e4 := (e3.sub hA (PB.const (A := A) h.base.one)).mono (K' := a ^ 52) (by
    calc a ^ 51 + a = a ^ 51 + a ^ 1 := by ring
      _ ≤ a ^ 51 + a ^ 51 := add_le_add_right (h.base.pw (by norm_num)) _
      _ = 2 * a ^ 51 := by ring
      _ ≤ _ := h.base.dbl _)
  exact h.base.coord e4 i

/-! ### 5. Block means and projections -/

/-- Mean of the exponentials over a block. -/
lemma mean_block (Y : TorusSite m) :
    PB A (a ^ 22) (∑ p, 𝒟.spec.b_wt p • expMat 𝒟.T (𝒟.model.angle m 𝒟.b V Z (blockPt m 𝒟.L Y p)))
      (∑ p, 𝒟.spec.b_wt p • expMat 𝒟.T (𝒟.full.angle m 𝒟.b V Z (blockPt m 𝒟.L Y p))) := by
  have hA := h.base.A_pos.le
  refine (PB.sum hA Finset.univ fun p _ => (h.expo V hZ h1 h2 (blockPt m 𝒟.L Y p)).smul hA (𝒟.spec.b_wt p)).mono
    (le_of_eq ?_)
  rw [← Finset.sum_mul]
  simp only [abs_of_nonneg (𝒟.spec.hb_nonneg _)]
  rw [𝒟.spec.hb_sum, one_mul]

omit hZ h1 h2 in
/-- The mean of the exponentials of small angles is close to one. -/
lemma mean_small {ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ} (hξ : ∀ x, a * ‖ξ x‖ ≤ r) (Y : TorusSite m) :
    ‖(∑ p, 𝒟.spec.b_wt p • expMat 𝒟.T (ξ (blockPt m 𝒟.L Y p))) - 1‖ ≤ r := by
  have e1 : (∑ p, 𝒟.spec.b_wt p • expMat 𝒟.T (ξ (blockPt m 𝒟.L Y p))) - 1 =
      ∑ p, 𝒟.spec.b_wt p • (expMat 𝒟.T (ξ (blockPt m 𝒟.L Y p)) - 1) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, 𝒟.spec.hb_sum, one_smul]
  rw [e1]
  calc _ ≤ ∑ p, 𝒟.spec.b_wt p * r := (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (𝒟.spec.hb_nonneg p)]
        exact mul_le_mul_of_nonneg_left (h.expo_small (hξ _)) (𝒟.spec.hb_nonneg p))
    _ = r := by rw [← Finset.sum_mul, 𝒟.spec.hb_sum, one_mul]

omit h hZ h1 h2 in
lemma mean_eq (hT : IsLieFrame M 𝒟.T) (𝒮 : StepModel M 𝒟.L σ) (hS : 𝒮.T = 𝒟.T) (hS' : 𝒮.spec = 𝒟.spec)
    (Y : TorusSite m) : 𝒮.blockMean m (𝒮.spin m 𝒟.b V Z) Y =
      (∑ p, 𝒟.spec.b_wt p • expMat 𝒟.T (𝒮.angle m 𝒟.b V Z (blockPt m 𝒟.L Y p))) * M.ρ (V Y) := by
  unfold StepModel.blockMean blockMatrixMean
  rw [hS', Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [readTorusBlock_apply, rho_spin V hT 𝒮 hS, blockOf_blockPt, real_smul_mat, Matrix.smul_mul]

omit hZ h1 h2 in
/-- The projection of a matrix near the identity, times a group element. -/
lemma proj_eq {X : EMat M.repDim} (hX : ‖X - 1‖ ≤ r) (g : M.G) :
    M.ρ (𝒟.spec.proj (X * M.ρ g)) = M.ρ (𝒟.spec.proj X) * M.ρ g := by
  refine envv_proj_shift 𝒟.spec g ?_
  have e1 := (le_abs_self _).trans (h.base.frob (X - 1) (X - 1))
  have e2 : a * (‖X - 1‖ * ‖X - 1‖) ≤ a * (r * r) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hX hX (norm_nonneg _) h.r_pos.le) h.base.a_pos.le
  exact (e1.trans e2).trans_lt h.tube

/-- The block means. -/
lemma blockM (Y : TorusSite m) : PB A (a ^ 24) (𝒟.model.blockMean m (𝒟.model.spin m 𝒟.b V Z) Y)
    (𝒟.full.blockMean m (𝒟.full.spin m 𝒟.b V Z) Y) := by
  rw [mean_eq V h.lie 𝒟.model rfl rfl, mean_eq V h.lie 𝒟.full rfl rfl]
  refine ((h.mean_block V hZ h1 h2 Y).mat_mul h.base.A_pos.le (h.base.rhoC _)).mono ?_
  calc 2 * (a ^ 22 * a ^ 1) = 2 * a ^ 23 := by ring
    _ ≤ _ := h.base.dbl _

/-- The projected block means. -/
lemma projM (Y : TorusSite m) :
    PB A (a ^ 25) (M.ρ (𝒟.spec.proj (𝒟.model.blockMean m (𝒟.model.spin m 𝒟.b V Z) Y)) : EMat M.repDim)
      (M.ρ (𝒟.spec.proj (𝒟.full.blockMean m (𝒟.full.spin m 𝒟.b V Z) Y))) := by
  rw [mean_eq V h.lie 𝒟.model rfl rfl, mean_eq V h.lie 𝒟.full rfl rfl]
  have s1 := h.mean_small h1 Y
  have s2 := h.mean_small h2 Y
  rw [h.proj_eq s1, h.proj_eq s2]
  have hX := h.mean_block V hZ h1 h2 Y
  set X := ∑ p, 𝒟.spec.b_wt p • expMat 𝒟.T (𝒟.model.angle m 𝒟.b V Z (blockPt m 𝒟.L Y p))
  set X' := ∑ p, 𝒟.spec.b_wt p • expMat 𝒟.T (𝒟.full.angle m 𝒟.b V Z (blockPt m 𝒟.L Y p))
  have ha := h.base.a_pos.le
  have h4 : a ≤ a ^ 23 := by
    calc a = a ^ 1 := (pow_one a).symm
      _ ≤ _ := h.base.pw (by norm_num)
  have h3 : PB A (a ^ 23) (M.ρ (𝒟.spec.proj X) : EMat M.repDim) (M.ρ (𝒟.spec.proj X')) := by
    refine ⟨(h.base.rho _).trans h4, (h.base.rho _).trans h4, ?_⟩
    calc A * ‖(M.ρ (𝒟.spec.proj X) : EMat M.repDim) - M.ρ (𝒟.spec.proj X')‖ ≤ A * (a * ‖X - X'‖) :=
          mul_le_mul_of_nonneg_left (h.base.proj_lip X X' s1 s2) h.base.A_pos.le
      _ = a * (A * ‖X - X'‖) := by ring
      _ ≤ a * a ^ 22 := mul_le_mul_of_nonneg_left hX.dist ha
      _ = a ^ 23 := by ring
  refine (h3.mat_mul h.base.A_pos.le (h.base.rhoC _)).mono ?_
  calc 2 * (a ^ 23 * a ^ 1) = 2 * a ^ 24 := by ring
    _ ≤ _ := h.base.dbl _

/-- The errors of the projection. -/
lemma projE (Y : TorusSite m) : PB A (a ^ 26) (𝒟.model.projError m (𝒟.model.spin m 𝒟.b V Z) Y)
    (𝒟.full.projError m (𝒟.full.spin m 𝒟.b V Z) Y) := by
  refine ((h.blockM V hZ h1 h2 Y).sub h.base.A_pos.le (h.projM V hZ h1 h2 Y)).mono ?_
  calc a ^ 24 + a ^ 25 ≤ a ^ 25 + a ^ 25 := add_le_add_left (h.base.pw (by norm_num)) _
    _ = 2 * a ^ 25 := by ring
    _ ≤ _ := h.base.dbl _

/-! ### 6. The vertices -/

/-- The lists at one site. -/
lemma listsV (x : TorusSite (m * 𝒟.L)) : PB A (𝒟.b * a ^ 341)
    (listsAt 𝒟.T 𝒟.lists 𝒟.b (fun u => u ≤ 𝒟.R) (anchoredCfg (𝒟.model.spin m 𝒟.b V Z) x))
    (listsAt 𝒟.T 𝒟.lists 𝒟.b (fun _ => True) (anchoredCfg (𝒟.full.spin m 𝒟.b V Z) x)) := by
  have hA := h.base.A_pos.le
  have ha := h.base.a_pos.le
  have hb := h.b_one
  have hR : (0 : ℝ) ≤ 𝒟.R := Nat.cast_nonneg _
  have hK : (1 : ℝ) ≤ a ^ 55 := one_le_pow₀ h.base.one_le
  have hrel := h.rel V hZ h1 h2 x
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h.cap
  have hs : 2 * a * (2 * a ^ 55) ^ 6 ≤ a ^ 338 := by
    calc 2 * a * (2 * a ^ 55) ^ 6 ≤ 2 * a * (a ^ 56) ^ 6 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (h.base.dbl 55) 6) (by positivity)
      _ = 2 * a ^ 337 := by ring
      _ ≤ _ := h.base.dbl _
  have p4 := (vacx_color_pb h.sig (by norm_num) 𝒟.lists.P4 hA hR c1 h.list hK hrel).mono hs
  have i2 := (vacx_quad_pb h.sig 𝒟.lists.I2 hA (h.quad _ (.inl rfl)) h.list hK hrel).mono hs
  have p5 := (vacx_color_pb h.sig (by norm_num) 𝒟.lists.P5 hA hR c3 h.list hK hrel).mono hs
  have i3 := (vacx_color_pb h.sig (by norm_num) 𝒟.lists.I3 hA hR c4 h.list hK hrel).mono hs
  have p6 := (vacx_color_pb h.sig (by norm_num) 𝒟.lists.P6 hA hR c5 h.list hK hrel).mono hs
  have i4 := (vacx_color_pb h.sig (by norm_num) 𝒟.lists.I4 hA hR c6 h.list hK hrel).mono hs
  have j2 := (vacx_quad_pb h.sig 𝒟.lists.J2 hA (h.quad _ (.inr rfl)) h.list hK hrel).mono hs
  have hp : (0 : ℝ) ≤ a ^ 338 := pow_nonneg ha _
  have hb0 : 0 < 𝒟.b := by linarith
  have big : ∀ {u v : ℝ}, PB A (a ^ 338) u v → PB A (𝒟.b * a ^ 338) u v := fun hu =>
    hu.mono (le_mul_of_one_le_left hp hb)
  have mb : ∀ {u v : ℝ}, PB A (a ^ 338) u v → PB A (𝒟.b * a ^ 338) (𝒟.b * u) (𝒟.b * v) := fun hu => by
    have h3 := hu.smul hA 𝒟.b
    rwa [abs_of_pos hb0] at h3
  have mi : PB A (𝒟.b * a ^ 338) (𝒟.b⁻¹ * evalQuad 𝒟.T 𝒟.lists.J2 (fun u => u ≤ 𝒟.R)
      (anchoredCfg (𝒟.model.spin m 𝒟.b V Z) x)) (𝒟.b⁻¹ * evalQuad 𝒟.T 𝒟.lists.J2 (fun _ => True)
      (anchoredCfg (𝒟.full.spin m 𝒟.b V Z) x)) := by
    have h3 := j2.smul hA 𝒟.b⁻¹
    rw [abs_of_pos (inv_pos.mpr hb0)] at h3
    exact h3.mono (mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ hb).trans hb) hp)
  have tot := ((((((mb p4).add hA (big i2)).add hA (mb p5)).add hA (big i3)).add hA (mb p6)).add hA (big i4)).add hA mi
  refine tot.mono ?_
  have h8 : (7 : ℝ) ≤ a ^ 3 := by
    calc (7 : ℝ) ≤ 2 ^ 3 := by norm_num
      _ ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) h.base.two_le 3
  calc _ = 7 * (𝒟.b * a ^ 338) := by ring
    _ ≤ a ^ 3 * (𝒟.b * a ^ 338) := mul_le_mul_of_nonneg_right h8 (by positivity)
    _ = 𝒟.b * a ^ 341 := by ring

/-- **Each vertex with cut kernels is close to the vertex with complete kernels.** -/
theorem vertex (i : VacIdx m 𝒟.L) :
    PB A (𝒟.b * a ^ 341) (𝒟.model.vertex m 𝒟.b V Z i) (𝒟.full.vertex m 𝒟.b V Z i) := by
  have hA := h.base.A_pos.le
  have hang := h.base.ang V hZ
  have hmu : ∀ x, PB A (a ^ 20) (𝒟.model.predMean m V x) (𝒟.full.predMean m V x) := fun x =>
    (h.base.mean V x).mono (h.base.pw (by norm_num))
  rcases i with (f | o) | E | (f | o) | x | x
  · have e1 := h.nsq (h.base.resF V (k := 24) (by norm_num) (h.sp V hZ h1 h2) f)
    have e2 := h.squares (fun i => h.lin hang f i) fun i => h.base.affF V f i
    refine (h.fac (k := 61) (by norm_num) ((e1.sub hA e2).mono ?_)).2
    calc a ^ (2 * (24 + 5) + 2) + a ^ 48 ≤ a ^ 60 + a ^ 60 := add_le_add (h.base.pw (by norm_num)) (h.base.pw (by norm_num))
      _ = 2 * a ^ 60 := by ring
      _ ≤ _ := h.base.dbl _
  · have e1 := h.nsq (h.base.resO V (k := 25) (by norm_num) o (h.projM V hZ h1 h2 _))
    have e2 := h.squares (fun i => h.linObs hang o i) fun i => h.base.affO V o i
    refine (h.fac (k := 63) (by norm_num) ((e1.sub hA e2).mono ?_)).2
    calc a ^ (2 * (25 + 5) + 2) + a ^ 48 ≤ a ^ 62 + a ^ 62 := add_le_add (h.base.pw (by norm_num)) (h.base.pw (by norm_num))
      _ = 2 * a ^ 62 := by ring
      _ ≤ _ := h.base.dbl _
  · have e1 : ∀ Y : TorusSite m, PB A (a ^ 26)
        (((rowWeight : ℝ) : ℂ) • 𝒟.model.projError m (𝒟.model.spin m 𝒟.b V Z) (coarseTurn m E.1 Y))
        (((rowWeight : ℝ) : ℂ) • 𝒟.full.projError m (𝒟.full.spin m 𝒟.b V Z) (coarseTurn m E.1 Y)) := fun Y => by
      have e2 := h.projE V hZ h1 h2 (coarseTurn m E.1 Y)
      exact (e2.smul_mat hA rowWeight).mono (h.base.rw_le e2.nonneg)
    have e3 := (PB.ker_mat hA (h.base.kMcr E.2) e1 (pow_nonneg h.base.a_pos.le 26)).mono (h.base.kstep 26)
    have e4 := (PB.frob hA h.base.a_pos.le h.base.frob (h.base.coarse V E) e3).mono (K' := a ^ 33) (by
      calc 2 * a * (a ^ 3 * a ^ (26 + 2)) = 2 * a ^ 32 := by ring
        _ ≤ _ := h.base.dbl _)
    exact (h.fac (by norm_num) e4).1
  · exact (h.fac (by norm_num) (h.squares (fun i => h.lin hmu f i) fun i => h.base.affF V f i)).2
  · exact (h.fac (by norm_num) (h.squares (fun i => h.linObs hmu o i) fun i => h.base.affO V o i)).2
  · exact h.listsV V hZ h1 h2 x
  · have e1 := PB.lip hA (f := logHaar M 𝒟.T) h.base.a_pos.le h.haar (logHaar_zero M 𝒟.T) (hang x)
      (h.small_r (h1 x)) (h.small_r (h2 x))
    have hb := h.b_one
    refine e1.mono ?_
    calc a * a ^ 20 = a ^ 21 := by ring
      _ ≤ a ^ 341 := h.base.pw (by norm_num)
      _ ≤ 𝒟.b * a ^ 341 := le_mul_of_one_le_left (pow_nonneg h.base.a_pos.le _) hb

end Spins

end VacData.CmpV

end PCMMassGap
