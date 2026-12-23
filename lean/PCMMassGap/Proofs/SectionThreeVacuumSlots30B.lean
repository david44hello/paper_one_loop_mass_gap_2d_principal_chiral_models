-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumTaylor30B
public import PCMMassGap.Proofs.SectionThreeExtractKin30B
import Mathlib

/-!
# Section 3, the vacuum part: sums of products of relative coordinates

* `relA`: a matrix element of `exp(u) exp(-v) - 1` as a function of the two angles.
* `latSum`: a sum over a family of monomials in these functions, with coefficients and sites of `ℤ²`.
* `latSum_cap`: read on a torus, such a sum is an analytic function of the angles. Eight derivatives are bounded by
  the sum of the absolute values of the coefficients, at every period.
* `latSum_low`: a sum of products with at least two factors vanishes to second order.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical
open Extract (rel lie sandwich unitMat)

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-! ### 1. One relative coordinate -/

/-- Index of the matrices against which the rows are tested. -/
abbrev TestIdx (M : PCMGroupRep) := Fin M.dim ⊕ (Fin M.repDim × Fin M.repDim × Bool)

/-- The frame and the matrix units. -/
noncomputable def testMat (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    TestIdx M → Matrix (Fin M.repDim) (Fin M.repDim) ℂ
  | .inl a => T a
  | .inr k => unitMat M.repDim k

/-- Matrix element of `exp(u) exp(-v) - 1`. -/
noncomputable def relA (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (b : TestIdx M)
    (p : Extract.Two M) : ℝ := sandwich T (testMat T b) 1 p - frobInner (testMat T b) 1

lemma contDiff_relA (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (b : TestIdx M) :
    ContDiff ℝ ⊤ (relA T b) := (Extract.contDiff_sandwich T _ _).sub contDiff_const

lemma relA_zero (b : TestIdx M) : relA T b (0, 0) = 0 := by
  unfold relA sandwich
  have h1 : lie T (0 : Fin M.dim → ℝ) = 0 := by unfold lie; simp
  dsimp only
  rw [neg_zero, h1, NormedSpace.exp_zero, one_mul, one_mul, sub_self]

/-- The relative coordinate of the spins `exp(u)`. -/
lemma rel_expG (hT : IsLieFrame M T) (b : TestIdx M) (u : LatticeSite → Fin M.dim → ℝ) (x : LatticeSite) :
    rel M (testMat T b) x (fun z => expG M T (u z)) = relA T b (u x, u (0, 0)) := by
  unfold rel relA sandwich
  dsimp only
  rw [Extract.rho_star, ← Extract.expG_neg hT, hT.rho_expG, hT.rho_expG, mul_one]
  have h1 : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      frobInner (testMat T b) (X - 1) = frobInner (testMat T b) X - frobInner (testMat T b) 1 := fun X =>
    map_sub (Extract.pairL (testMat T b)) X 1
  rw [h1]
  rfl

lemma relCoord_eq_rel (q : LatticeSite → M.G) (x : LatticeSite) (a : Fin M.dim) :
    relCoord M T q x a = rel M (testMat T (.inl a)) x q := rfl

/-- The relative coordinates are bounded. -/
lemma exists_rel_bound (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ (b : TestIdx M) x q, |rel M (testMat T b) x q| ≤ G := by
  refine ⟨1 + ∑ b, Real.sqrt (frobNormSq (testMat T b)) * (2 * Real.sqrt M.repDim),
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity), fun b x q => ?_⟩
  refine (Extract.abs_rel_le _ x q).trans ?_
  have h1 := Finset.single_le_sum (f := fun b => Real.sqrt (frobNormSq (testMat T b)) * (2 * Real.sqrt M.repDim))
    (fun _ _ => by positivity) (Finset.mem_univ b)
  linarith

/-! ### 2. Monomials -/

/-- A product of `n` relative coordinates. The slot `0` is the anchor. -/
noncomputable def monoA (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {n : ℕ} (b : Fin n → TestIdx M)
    (w : Fin (n + 1) → Fin M.dim → ℝ) : ℝ := ∏ i, relA T (b i) (w i.succ, w 0)

lemma contDiff_factor (b : TestIdx M) {n : ℕ} (i : Fin n) :
    ContDiff ℝ ⊤ fun w : Fin (n + 1) → Fin M.dim → ℝ => relA T b (w i.succ, w 0) := by
  have h1 : ∀ j : Fin (n + 1), ContDiff ℝ ⊤ fun w : Fin (n + 1) → Fin M.dim → ℝ => w j := fun j =>
    contDiff_pi.mp contDiff_id j
  exact (contDiff_relA T b).comp ((h1 i.succ).prodMk (h1 0))

lemma contDiff_monoA {n : ℕ} (b : Fin n → TestIdx M) : ContDiff ℝ ⊤ (monoA T b) :=
  contDiff_prod fun i _ => contDiff_factor (b i) i

lemma monoA_zero {n : ℕ} (hn : 1 ≤ n) (b : Fin n → TestIdx M) : monoA T b 0 = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin n)) (relA_zero _)

lemma fderiv_monoA {n : ℕ} (hn : 2 ≤ n) (b : Fin n → TestIdx M) : fderiv ℝ (monoA T b) 0 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  let f₁ : (Fin (k + 2 + 1) → Fin M.dim → ℝ) → ℝ := fun w => relA T (b 0) (w (0 : Fin (k + 2)).succ, w 0)
  let f₂ : (Fin (k + 2 + 1) → Fin M.dim → ℝ) → ℝ := fun w =>
    ∏ i : Fin (k + 1), relA T (b i.succ) (w i.succ.succ, w 0)
  have h1 : monoA T b = fun w => f₁ w * f₂ w := funext fun w => by
    unfold monoA; rw [Fin.prod_univ_succ]
  have hd₁ : DifferentiableAt ℝ f₁ 0 := ((contDiff_factor (b 0) 0).differentiable (by simp)) 0
  have hd₂ : DifferentiableAt ℝ f₂ 0 :=
    ((contDiff_prod fun i _ => contDiff_factor (T := T) (b i.succ) i.succ).differentiable (by simp)) 0
  have z₁ : f₁ 0 = 0 := relA_zero _
  have z₂ : f₂ 0 = 0 := Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1))) (relA_zero _)
  rw [h1, fderiv_fun_mul hd₁ hd₂, z₁, z₂, zero_smul, zero_smul, add_zero]

/-- One bound for all monomials with at most six factors. -/
lemma exists_mono_cap (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n ≤ 6, ∀ b : Fin n → TestIdx M, JetCap C (monoA T b) := by
  have h1 : ∀ (n : ℕ) (b : Fin n → TestIdx M), ∃ K, JetCap K (monoA T b) := fun n b =>
    exists_jetCap (contDiff_monoA b)
  choose K hK using h1
  refine ⟨1 + ∑ n ∈ Finset.range 7, ∑ b : Fin n → TestIdx M, K n b,
    le_add_of_nonneg_right (Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun b _ => (hK n b).nonneg),
    fun n hn b => (hK n b).mono ?_⟩
  have h2 := Finset.single_le_sum (f := fun b => K n b) (fun b _ => (hK n b).nonneg) (Finset.mem_univ b)
  have h3 := Finset.single_le_sum (f := fun n => ∑ b : Fin n → TestIdx M, K n b)
    (fun n _ => Finset.sum_nonneg fun b _ => (hK n b).nonneg) (Finset.mem_range.mpr (by omega : n < 7))
  linarith

/-! ### 3. Sums -/

/-- Reading a field at finitely many sites. -/
noncomputable def selL {S : Type*} [Fintype S] {k d : ℕ} (X : Fin k → S) :
    (S → Fin d → ℝ) →L[ℝ] (Fin k → Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (X i)

lemma selL_norm {S : Type*} [Fintype S] {k d : ℕ} (X : Fin k → S) : ‖selL (d := d) X‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Y => ?_
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg Y)).mpr fun i => norm_le_pi_norm Y (X i)

/-- A sum over a family of monomials. -/
noncomputable def latSum (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {n : ℕ} {I : Type*} (c : I → ℝ)
    (b : I → Fin n → TestIdx M) (x : I → Fin n → LatticeSite) (u : LatticeSite → Fin M.dim → ℝ) : ℝ :=
  ∑' i, c i * ∏ k, relA T (b i k) (u (x i k), u (0, 0))

section Fiber

variable {I J : Type*} [Fintype J] [DecidableEq J] {c : I → ℝ}

lemma summable_fiber (hc : Summable fun i => |c i|) (π : I → J) (j : J) :
    Summable fun i => if π i = j then c i else 0 :=
  Summable.of_norm_bounded hc fun i => by split_ifs <;> simp

lemma summable_mul_fiber (hc : Summable fun i => |c i|) (π : I → J) (F : J → ℝ) :
    Summable fun i => c i * F (π i) := by
  refine Summable.of_norm_bounded (hc.mul_right (∑ j, |F j|)) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => |F j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (π i))) (abs_nonneg _)

/-- A sum of a function of finitely many classes. -/
lemma tsum_fiber (hc : Summable fun i => |c i|) (π : I → J) (F : J → ℝ) :
    ∑' i, c i * F (π i) = ∑ j, (∑' i, if π i = j then c i else 0) * F j := by
  have h1 : ∀ i, c i * F (π i) = ∑ j, (if π i = j then c i else 0) * F j := fun i => by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [tsum_congr h1]
  rw [Summable.tsum_finsetSum fun j _ => (summable_fiber hc π j).mul_right _]
  exact Finset.sum_congr rfl fun j _ => tsum_mul_right

lemma sum_fiber_le (hc : Summable fun i => |c i|) (π : I → J) :
    ∑ j, |∑' i, if π i = j then c i else 0| ≤ ∑' i, |c i| := by
  have h0 : ∀ j, Summable fun i => |if π i = j then c i else 0| := fun j => (summable_fiber hc π j).abs
  calc ∑ j, |∑' i, if π i = j then c i else 0| ≤ ∑ j, ∑' i, |if π i = j then c i else 0| :=
        Finset.sum_le_sum fun j _ => by
          have h : ‖∑' i, if π i = j then c i else 0‖ ≤ ∑' i, ‖if π i = j then c i else 0‖ :=
            norm_tsum_le_tsum_norm (summable_fiber hc π j).norm
          simp only [Real.norm_eq_abs] at h
          exact h
    _ = ∑' i, ∑ j, |if π i = j then c i else 0| := (Summable.tsum_finsetSum fun j _ => h0 j).symm
    _ = ∑' i, |c i| := tsum_congr fun i => by
        have h1 : ∀ j, |if π i = j then c i else 0| = if π i = j then |c i| else 0 := fun j => by
          split_ifs <;> simp
        simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Fiber

section Torus

variable {n : ℕ} {I : Type*} {c : I → ℝ} {b : I → Fin n → TestIdx M} {x : I → Fin n → LatticeSite} {m : ℕ} [NeZero m]

/-- A field on the torus, unfolded to `ℤ²`. -/
def perU {d m : ℕ} (Y : TorusSite m → Fin d → ℝ) : LatticeSite → Fin d → ℝ := fun z => Y (projTorus m z)

/-- The class of a monomial on the torus. -/
def slotCls (m : ℕ) (b : I → Fin n → TestIdx M) (x : I → Fin n → LatticeSite) (i : I) :
    (Fin n → TestIdx M) × (Fin n → TorusSite m) := (b i, fun k => projTorus m (x i k))

/-- The sites of a class, with the anchor in the slot `0`. -/
def slotPt (m : ℕ) {n : ℕ} (X : Fin n → TorusSite m) : Fin (n + 1) → TorusSite m :=
  Fin.cons (projTorus m (0, 0)) X

lemma mono_cls (Y : TorusSite m → Fin M.dim → ℝ) (i : I) :
    ∏ k, relA T (b i k) (perU Y (x i k), perU Y (0, 0)) =
      monoA T (slotCls m b x i).1 (selL (slotPt m (slotCls m b x i).2) Y) := rfl

/-- On the torus the sum is finite. -/
lemma latSum_eq (hc : Summable fun i => |c i|) (Y : TorusSite m → Fin M.dim → ℝ) :
    latSum T c b x (perU Y) = ∑ j : (Fin n → TestIdx M) × (Fin n → TorusSite m),
      (∑' i, if slotCls m b x i = j then c i else 0) * monoA T j.1 (selL (slotPt m j.2) Y) := by
  unfold latSum
  simp only [mono_cls]
  exact tsum_fiber hc (slotCls m b x) fun j => monoA T j.1 (selL (slotPt m j.2) Y)

lemma latSum_summable (hc : Summable fun i => |c i|) (Y : TorusSite m → Fin M.dim → ℝ) :
    Summable fun i => c i * ∏ k, relA T (b i k) (perU Y (x i k), perU Y (0, 0)) := by
  simp only [mono_cls]
  exact summable_mul_fiber hc (slotCls m b x) fun j => monoA T j.1 (selL (slotPt m j.2) Y)

lemma latSum_add {c' : I → ℝ} (hc : Summable fun i => |c i|) (hc' : Summable fun i => |c' i|)
    (Y : TorusSite m → Fin M.dim → ℝ) :
    latSum T (fun i => c i + c' i) b x (perU Y) = latSum T c b x (perU Y) + latSum T c' b x (perU Y) := by
  unfold latSum
  rw [← (latSum_summable hc Y).tsum_add (latSum_summable hc' Y)]
  exact tsum_congr fun i => add_mul _ _ _

/-- **Bounds at every period.** -/
theorem latSum_cap {C B : ℝ} (hC : ∀ b : Fin n → TestIdx M, JetCap C (monoA T b)) (hC0 : 0 ≤ C)
    (hc : Summable fun i => |c i|) (hB : ∑' i, |c i| ≤ B) :
    JetCap (C * B) fun Y : TorusSite m → Fin M.dim → ℝ => latSum T c b x (perU Y) := by
  simp only [latSum_eq hc]
  refine (JetCap.sum Finset.univ fun j _ =>
    (((hC j.1).comp (selL (slotPt m j.2)) (selL_norm _)).const_mul (∑' i, if slotCls m b x i = j then c i else 0))).mono ?_
  rw [← Finset.sum_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((sum_fiber_le hc (slotCls m b x)).trans hB) hC0

/-- The value at zero, and the first derivative at zero. -/
theorem latSum_low (hc : Summable fun i => |c i|) (Y : TorusSite m → Fin M.dim → ℝ) :
    (1 ≤ n → tayl 0 (fun Y : TorusSite m → Fin M.dim → ℝ => latSum T c b x (perU Y)) Y = 0) ∧
      (2 ≤ n → tayl 1 (fun Y : TorusSite m → Fin M.dim → ℝ => latSum T c b x (perU Y)) Y = 0) := by
  have hsm : ∀ j : (Fin n → TestIdx M) × (Fin n → TorusSite m),
      ContDiff ℝ ⊤ fun Y : TorusSite m → Fin M.dim → ℝ => monoA T j.1 (selL (slotPt m j.2) Y) := fun j =>
    (contDiff_monoA j.1).comp (selL (slotPt m j.2)).contDiff
  have key : ∀ k, tayl k (fun Y : TorusSite m → Fin M.dim → ℝ => latSum T c b x (perU Y)) Y =
      ∑ j : (Fin n → TestIdx M) × (Fin n → TorusSite m), (∑' i, if slotCls m b x i = j then c i else 0) *
        tayl k (monoA T j.1) (selL (slotPt m j.2) Y) := fun k => by
    simp only [latSum_eq hc]
    rw [tayl_sum _ fun j _ => contDiff_const.mul (hsm j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tayl_const_mul (hsm j), tayl_comp (contDiff_monoA j.1)]
  constructor
  · intro hn
    rw [key]
    exact Finset.sum_eq_zero fun j _ => by rw [tayl_zero, monoA_zero hn, mul_zero]
  · intro hn
    rw [key]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [tayl_one (monoA_zero (by omega) _), fderiv_monoA hn]
    simp

end Torus

end PCMMassGap
