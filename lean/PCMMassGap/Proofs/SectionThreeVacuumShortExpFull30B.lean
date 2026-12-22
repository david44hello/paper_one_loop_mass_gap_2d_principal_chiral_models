-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExpPair30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpWin30B
public import PCMMassGap.Proofs.SectionThreeGasSectorGramRows30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsMean30B
import Mathlib

/-!
# Section 3, the vacuum part: the rows and the predictions for cut and for complete kernels

`VacData.Cmp A a r`: the kernels of the two models are close in the sense of `KB A a`, and the smooth functions in the
vertices are Lipschitz with the constant `a` on the ball of radius `r`. Under these conditions all rows and the predicted
angles of the two models are close, with a fixed power of `a`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology Matrix.Norms.Operator
open Classical Filter

variable {M : PCMGroupRep} {σ : ℝ}

/-- Conditions for the comparison of the two models. -/
structure VacData.Cmp (𝒟 : VacData M σ) (m : ℕ) [NeZero m] (A a r : ℝ) : Prop where
  A_pos : 0 < A
  two_le : 2 ≤ a
  six_le : 6 ≤ 𝒟.L
  op_le : opC 𝒟.fam + 1 ≤ a
  tail : A * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L ≤ 1
  cov : ∀ x, KB A a (𝒟.model.cov m x) (𝒟.full.cov m x)
  rho : ∀ g : M.G, ‖(M.ρ g : EMat M.repDim)‖ ≤ a
  one : ‖(1 : EMat M.repDim)‖ ≤ a
  frob : ∀ X Y : EMat M.repDim, |frobInner X Y| ≤ a * (‖X‖ * ‖Y‖)
  frame : ∀ i, ‖(𝒟.T i : EMat M.repDim)‖ ≤ a
  dim : (M.dim : ℝ) ≤ a
  exp_lip : ∀ u v : Fin M.dim → ℝ, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖(expMat 𝒟.T u - 1) - (expMat 𝒟.T v - 1)‖ ≤ a * ‖u - v‖
  proj_lip : ∀ X Y : EMat M.repDim, ‖X - 1‖ ≤ r → ‖Y - 1‖ ≤ r →
    ‖M.ρ (𝒟.spec.proj X) - M.ρ (𝒟.spec.proj Y)‖ ≤ a * ‖X - Y‖

namespace VacData.Cmp

variable {𝒟 : VacData M σ} {m : ℕ} [NeZero m] {A a r : ℝ}

lemma a_pos (h : 𝒟.Cmp m A a r) : 0 < a := by linarith [h.two_le]
lemma one_le (h : 𝒟.Cmp m A a r) : 1 ≤ a := by linarith [h.two_le]
lemma pw (h : 𝒟.Cmp m A a r) {j k : ℕ} (hjk : j ≤ k) : a ^ j ≤ a ^ k := pow_le_pow_right₀ h.one_le hjk

/-- A factor two is absorbed by one power. -/
lemma dbl (h : 𝒟.Cmp m A a r) (k : ℕ) : 2 * a ^ k ≤ a ^ (k + 1) := by
  rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left h.two_le (pow_nonneg h.a_pos.le k)

lemma kstep (h : 𝒟.Cmp m A a r) (k : ℕ) : 2 * a * a ^ k ≤ a ^ (k + 2) := by
  calc 2 * a * a ^ k = 2 * a ^ (k + 1) := by ring
    _ ≤ _ := h.dbl _

/-! ### 1. The kernels -/

lemma opC_le (h : 𝒟.Cmp m A a r) : opC 𝒟.fam ≤ a := by linarith [h.op_le]

lemma tail_le (h : 𝒟.Cmp m A a r) {x : ℝ} (hx : x ≤ opC 𝒟.fam * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L) : A * x ≤ a := by
  have h1 := (opC_pos 𝒟.fam).le
  calc A * x ≤ A * (opC 𝒟.fam * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L) := mul_le_mul_of_nonneg_left hx h.A_pos.le
    _ = opC 𝒟.fam * (A * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L) := by ring
    _ ≤ opC 𝒟.fam * 1 := mul_le_mul_of_nonneg_left h.tail h1
    _ ≤ a := by rw [mul_one]; exact h.opC_le

lemma hcut : ∀ d : ℝ, 𝒟.model.cut d ↔ d ≤ ((kernelRange 𝒟.R : ℕ) : ℝ) := fun _ => Iff.rfl

lemma kX (h : 𝒟.Cmp m A a r) (e : Fin 4 × TorusSite (m * 𝒟.L)) : KB A a (𝒟.model.kerX m e) (𝒟.full.kerX m e) :=
  ⟨(𝒟.model.kerX_row m e).trans h.opC_le, (𝒟.full.kerX_row m e).trans h.opC_le,
    h.tail_le (𝒟.model.kerX_tail m hcut (Nat.cast_nonneg _) e)⟩

lemma kXc (h : 𝒟.Cmp m A a r) (y : TorusSite (m * 𝒟.L)) :
    KB A a (fun e => 𝒟.model.kerX m e y) (fun e => 𝒟.full.kerX m e y) :=
  ⟨(𝒟.model.secg_kerX_col m y).trans h.opC_le, (𝒟.full.secg_kerX_col m y).trans h.opC_le,
    h.tail_le (𝒟.model.secg_kerX_col_tail m hcut (Nat.cast_nonneg _) y)⟩

lemma kX' (h : 𝒟.Cmp m A a r) (E : Fin 4 × TorusSite m) : KB A a (𝒟.model.kerX' m E) (𝒟.full.kerX' m E) :=
  ⟨(𝒟.model.kerX'_row m E).trans h.opC_le, (𝒟.full.kerX'_row m E).trans h.opC_le, h.tail_le (𝒟.model.kerX'_tail m hcut E)⟩

lemma kX'c (h : 𝒟.Cmp m A a r) (Y : TorusSite m) :
    KB A a (fun E => 𝒟.model.kerX' m E Y) (fun E => 𝒟.full.kerX' m E Y) :=
  ⟨(𝒟.model.kerX'_col m Y).trans h.opC_le, (𝒟.full.kerX'_col m Y).trans h.opC_le, h.tail_le (𝒟.model.kerX'_col_tail m hcut Y)⟩

lemma kMf (h : 𝒟.Cmp m A a r) (f : Fin 4 × TorusSite (m * 𝒟.L)) : KB A a (𝒟.model.kerMf m f) (𝒟.full.kerMf m f) := by
  have h1 := (opC_pos 𝒟.fam).le
  have hL : (1 : ℝ) ≤ 𝒟.L := by exact_mod_cast NeZero.pos 𝒟.L
  have h2 : opC 𝒟.fam / 𝒟.L ≤ opC 𝒟.fam := div_le_self h1 hL
  refine ⟨((𝒟.model.kerMf_row m f).trans h2).trans h.opC_le, ((𝒟.full.kerMf_row m f).trans h2).trans h.opC_le,
    h.tail_le ((𝒟.model.kerMf_row_tail m hcut f).trans (mul_le_mul_of_nonneg_right h2 (cutTail_pos _ _ _).le))⟩

lemma kMc (h : 𝒟.Cmp m A a r) (Y : TorusSite m) : KB A a (𝒟.model.kerMc m Y) (𝒟.full.kerMc m Y) := by
  have h1 := h.kX'c Y
  have e1 : 𝒟.model.kerMc m Y = fun E => 𝒟.model.kerX' m E Y := funext fun E => 𝒟.model.kerMc_eq m Y E
  have e2 : 𝒟.full.kerMc m Y = fun E => 𝒟.full.kerX' m E Y := funext fun E => 𝒟.full.kerMc_eq m Y E
  rw [e1, e2]; exact h1

lemma kMcr (h : 𝒟.Cmp m A a r) (E : Fin 4 × TorusSite m) :
    KB A a (fun Y => 𝒟.model.kerMc m Y E) (fun Y => 𝒟.full.kerMc m Y E) := by
  have h1 := h.kX' E
  have e1 : (fun Y => 𝒟.model.kerMc m Y E) = 𝒟.model.kerX' m E := funext fun Y => 𝒟.model.kerMc_eq m Y E
  have e2 : (fun Y => 𝒟.full.kerMc m Y E) = 𝒟.full.kerX' m E := funext fun Y => 𝒟.full.kerMc_eq m Y E
  rw [e1, e2]; exact h1

/-- Equal kernels. -/
lemma _root_.PCMMassGap.KB.refl {ι : Type*} [Fintype ι] {k : ι → ℝ} {c : ℝ} (hk : ∑ i, |k i| ≤ c) : KB A c k k :=
  ⟨hk, hk, by simpa using (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hk⟩

/-! ### 2. The stacks -/

lemma rw_le (h : 𝒟.Cmp m A a r) {K : ℝ} (hK : 0 ≤ K) : |StepModel.rowWeight| * K ≤ K := by
  rw [abs_of_nonneg StepModel.rowWeight_pos.le]
  exact mul_le_of_le_one_left hK StepModel.rowWeight_le_one

lemma rhoC (h : 𝒟.Cmp m A a r) (g : M.G) : PB A (a ^ 1) (M.ρ g : EMat M.repDim) (M.ρ g) :=
  PB.const (by rw [pow_one]; exact h.rho g)

lemma rhoS (h : 𝒟.Cmp m A a r) (g : M.G) : PB A (a ^ 1) ((M.ρ g)ᴴ : EMat M.repDim) (M.ρ g)ᴴ := by
  rw [Extract.rho_star]; exact h.rhoC _

lemma coarse (h : 𝒟.Cmp m A a r) (V : TorusConfig M m) (E : CoarseRow m) :
    PB A (a ^ 3) (𝒟.model.coarseStack m V E : EMat M.repDim) (𝒟.full.coarseStack m V E) := by
  have h1 := PB.ker_mat h.A_pos.le (h.kX' E.2) (fun Z => h.rhoC (V (coarseTurn m E.1 Z))) (pow_nonneg h.a_pos.le 1)
  have h2 := h1.smul_mat h.A_pos.le StepModel.rowWeight
  exact h2.mono ((h.rw_le h1.nonneg).trans (h.kstep 1))

lemma nu (h : 𝒟.Cmp m A a r) (V : TorusConfig M m) (f : FineRow m 𝒟.L) :
    PB A (a ^ 5) (𝒟.model.nuOf m (𝒟.model.coarseStack m V) f : EMat M.repDim)
      (𝒟.full.nuOf m (𝒟.full.coarseStack m V) f) :=
  (PB.ker_mat h.A_pos.le (h.kMf f.2) (fun E => h.coarse V (f.1, E)) (pow_nonneg h.a_pos.le 3)).mono (h.kstep 3)

lemma wo (h : 𝒟.Cmp m A a r) (V : TorusConfig M m) (o : ObsRow m) :
    PB A (a ^ 5) (𝒟.model.wOf m (𝒟.model.coarseStack m V) o : EMat M.repDim)
      (𝒟.full.wOf m (𝒟.full.coarseStack m V) o) :=
  (PB.ker_mat h.A_pos.le (h.kMc o.2) (fun E => h.coarse V (o.1, E)) (pow_nonneg h.a_pos.le 3)).mono (h.kstep 3)

/-- The fine rows at two configurations that are close. -/
lemma resF (h : 𝒟.Cmp m A a r) (V : TorusConfig M m) {q q' : TorusConfig M (m * 𝒟.L)} {k : ℕ} (hk : 3 ≤ k)
    (hq : ∀ x, PB A (a ^ k) (M.ρ (q x) : EMat M.repDim) (M.ρ (q' x))) (f : FineRow m 𝒟.L) :
    PB A (a ^ (k + 5)) (𝒟.model.resF m V q f : EMat M.repDim) (𝒟.full.resF m V q' f) := by
  have hA := h.A_pos.le
  have h1 := PB.ker_mat hA (h.kX f.2) (fun y => hq (fineTurn m 𝒟.L f.1 y)) (pow_nonneg h.a_pos.le k)
  have h2 := (h1.smul_mat hA StepModel.rowWeight).mono ((h.rw_le h1.nonneg).trans (h.kstep k))
  have h3 := (h2.sub hA (h.nu V f)).mono (K' := a ^ (k + 3)) (by
    calc a ^ (k + 2) + a ^ 5 ≤ a ^ (k + 2) + a ^ (k + 2) := add_le_add_right (h.pw (by omega)) _
      _ = 2 * a ^ (k + 2) := by ring
      _ ≤ _ := h.dbl _)
  refine (h3.mat_mul hA (h.rhoS (V (StepModel.refF m f)))).mono ?_
  calc 2 * (a ^ (k + 3) * a ^ 1) = 2 * a ^ (k + 4) := by ring
    _ ≤ _ := h.dbl _

/-- The observation rows. -/
lemma resO (h : 𝒟.Cmp m A a r) (V : TorusConfig M m) {q q' : TorusConfig M (m * 𝒟.L)} {k : ℕ} (hk : 3 ≤ k) (o : ObsRow m)
    (hP : PB A (a ^ k) (M.ρ (𝒟.spec.proj (𝒟.model.blockMean m q (coarseTurn m o.1 o.2))) : EMat M.repDim)
      (M.ρ (𝒟.spec.proj (𝒟.full.blockMean m q' (coarseTurn m o.1 o.2))))) :
    PB A (a ^ (k + 5)) (𝒟.model.resO m V q o : EMat M.repDim) (𝒟.full.resO m V q' o) := by
  have hA := h.A_pos.le
  have h1 := ((h.rhoC (V (coarseTurn m o.1 o.2))).sub hA hP).mono (K' := a ^ (k + 1)) (by
    calc a ^ 1 + a ^ k ≤ a ^ k + a ^ k := add_le_add_left (h.pw (by omega)) _
      _ = 2 * a ^ k := by ring
      _ ≤ _ := h.dbl _)
  have h2 := (h1.smul_mat hA StepModel.rowWeight).mono (h.rw_le h1.nonneg)
  have h3 := (h2.sub hA (h.wo V o)).mono (K' := a ^ (k + 3)) (by
    calc a ^ (k + 1) + a ^ 5 ≤ a ^ (k + 2) + a ^ (k + 2) := add_le_add (h.pw (by omega)) (h.pw (by omega))
      _ = 2 * a ^ (k + 2) := by ring
      _ ≤ _ := h.dbl _)
  refine (h3.mat_mul hA (h.rhoS (V (coarseTurn m o.1 o.2)))).mono ?_
  calc 2 * (a ^ (k + 3) * a ^ 1) = 2 * a ^ (k + 4) := by ring
    _ ≤ _ := h.dbl _

/-- Coordinates in the frame. -/
lemma coord (h : 𝒟.Cmp m A a r) {k : ℕ} {X Y : EMat M.repDim} (hX : PB A (a ^ k) X Y) (i : Fin M.dim) :
    PB A (a ^ (k + 3)) (frobInner (𝒟.T i) X) (frobInner (𝒟.T i) Y) := by
  have h1 := PB.frob h.A_pos.le h.a_pos.le h.frob (PB.const (A := A) (h.frame i)) hX
  refine h1.mono ?_
  calc 2 * a * (a * a ^ k) = 2 * a ^ (k + 2) := by ring
    _ ≤ _ := h.dbl _

lemma affF (h : 𝒟.Cmp m A a r) (V : TorusConfig M m) (f : FineRow m 𝒟.L) (i : Fin M.dim) :
    PB A (a ^ 11) (𝒟.model.affF m V f i) (𝒟.full.affF m V f i) :=
  h.coord (h.resF V (k := 3) le_rfl (fun x => (h.rhoC _).mono (h.pw (by norm_num))) f) i

lemma affO (h : 𝒟.Cmp m A a r) (V : TorusConfig M m) (o : ObsRow m) (i : Fin M.dim) :
    PB A (a ^ 11) (𝒟.model.affO m V o i) (𝒟.full.affO m V o i) := by
  refine h.coord (h.resO V (k := 3) le_rfl o ?_) i
  have e1 : M.ρ (𝒟.spec.proj (𝒟.model.blockMean m (StepModel.baseCfg m V) (coarseTurn m o.1 o.2))) = M.ρ (V (coarseTurn m o.1 o.2)) :=
    𝒟.model.obs_base m V _
  have e2 : M.ρ (𝒟.spec.proj (𝒟.full.blockMean m (StepModel.baseCfg m V) (coarseTurn m o.1 o.2))) = M.ρ (V (coarseTurn m o.1 o.2)) :=
    𝒟.full.obs_base m V _
  rw [e1, e2]
  exact (h.rhoC _).mono (h.pw (by norm_num))

/-! ### 3. The predictions -/

/-- Columns of the kernels over all turns. -/
lemma turn_sum {K : Fin 4 × TorusSite (m * 𝒟.L) → TorusSite (m * 𝒟.L) → ℝ} {c : ℝ}
    (hK : ∀ y, ∑ e, |K e y| ≤ c) (x : TorusSite (m * 𝒟.L)) :
    ∑ p : FineRow m 𝒟.L × TorusSite (m * 𝒟.L), |if fineTurn m 𝒟.L p.1.1 p.2 = x then K p.1.2 p.2 else 0| ≤ 8 * c := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  calc ∑ g : Fin 8, ∑ e : Fin 4 × TorusSite (m * 𝒟.L), ∑ y, |if fineTurn m 𝒟.L g y = x then K e y else 0|
      ≤ ∑ _g : Fin 8, c := Finset.sum_le_sum fun g _ => by
        rw [Finset.sum_comm]
        obtain ⟨y₀, hy₀⟩ := (fineTurn_bijective m 𝒟.L g).surjective x
        rw [Finset.sum_eq_single y₀]
        · simp only [hy₀, ite_true]; exact hK y₀
        · intro y _ hy
          have h1 : fineTurn m 𝒟.L g y ≠ x := fun h2 => hy ((fineTurn_bijective m 𝒟.L g).injective (h2.trans hy₀.symm))
          simp only [h1, ite_false, abs_zero, Finset.sum_const_zero]
        · intro h2; exact absurd (Finset.mem_univ _) h2
    _ = 8 * c := by simp

lemma turnKB (h : 𝒟.Cmp m A a r) (x : TorusSite (m * 𝒟.L)) :
    KB A (8 * a) (fun p : FineRow m 𝒟.L × TorusSite (m * 𝒟.L) => if fineTurn m 𝒟.L p.1.1 p.2 = x then
      𝒟.model.kerX m p.1.2 p.2 else 0) (fun p => if fineTurn m 𝒟.L p.1.1 p.2 = x then 𝒟.full.kerX m p.1.2 p.2 else 0) := by
  refine ⟨turn_sum (fun y => (h.kXc y).left) x, turn_sum (fun y => (h.kXc y).right) x, ?_⟩
  have h1 : ∀ y, ∑ e, |𝒟.model.kerX m e y - 𝒟.full.kerX m e y| ≤ a / A := fun y => by
    rw [le_div_iff₀ h.A_pos, mul_comm]; exact (h.kXc y).dist
  have h2 := turn_sum (K := fun e y => 𝒟.model.kerX m e y - 𝒟.full.kerX m e y) h1 x
  have h3 : ∑ p : FineRow m 𝒟.L × TorusSite (m * 𝒟.L), |(if fineTurn m 𝒟.L p.1.1 p.2 = x then
      𝒟.model.kerX m p.1.2 p.2 else 0) - (if fineTurn m 𝒟.L p.1.1 p.2 = x then 𝒟.full.kerX m p.1.2 p.2 else 0)| =
      ∑ p : FineRow m 𝒟.L × TorusSite (m * 𝒟.L), |if fineTurn m 𝒟.L p.1.1 p.2 = x then
        𝒟.model.kerX m p.1.2 p.2 - 𝒟.full.kerX m p.1.2 p.2 else 0| :=
    Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  rw [h3]
  calc _ ≤ A * (8 * (a / A)) := mul_le_mul_of_nonneg_left h2 h.A_pos.le
    _ = 8 * a := by have := h.A_pos.ne'; field_simp

lemma obsKB (h : 𝒟.Cmp m A a r) (x : TorusSite (m * 𝒟.L)) : KB A (8 : ℝ)
    (fun o : ObsRow m => torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) x)
    (fun o : ObsRow m => torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) x) := by
  refine KB.refl ?_
  have h0 : ∀ Y, |torusQ smoothL5Profile1D 𝒟.L m Y x| ≤ if Y = blockOfFine m 𝒟.L x then 1 else 0 := fun Y => by
    rw [torusQ_eq_sum h.six_le]
    split_ifs with h1
    · refine le_trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_))
        (smoothL5BumpWeight_sum 𝒟.L h.six_le).le
      have h2 := smoothL5BumpWeight_nonneg 𝒟.L h.six_le p
      split_ifs
      · rw [mul_one, abs_of_nonneg h2]
      · rw [mul_zero, abs_zero]; exact h2
    · rw [Finset.sum_eq_zero fun p _ => ?_, abs_zero]
      split_ifs with h3
      · exact absurd (by rw [← h3, blockOf_blockPt]) h1
      · rw [mul_zero]
  rw [Fintype.sum_prod_type]
  calc ∑ g : Fin 8, ∑ Y : TorusSite m, |torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m g Y) x|
      ≤ ∑ g : Fin 8, ∑ Y : TorusSite m, (if coarseTurn m g Y = blockOfFine m 𝒟.L x then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun Y _ => h0 _
    _ ≤ ∑ _g : Fin 8, (1 : ℝ) := Finset.sum_le_sum fun g _ => by
        obtain ⟨Y₀, hY₀⟩ := (coarseTurn_bijective m g).surjective (blockOfFine m 𝒟.L x)
        rw [Finset.sum_eq_single Y₀]
        · rw [ite_eq_left hY₀]
        · intro Y _ hY
          exact ite_eq_right fun h2 => hY ((coarseTurn_bijective m g).injective (h2.trans hY₀.symm))
        · intro h2; exact absurd (Finset.mem_univ _) h2
    _ = 8 := by simp

lemma grad (h : 𝒟.Cmp m A a r) (V : TorusConfig M m) (x : TorusSite (m * 𝒟.L)) (i : Fin M.dim) :
    PB A (a ^ 17) (𝒟.model.affGrad m V x i) (𝒟.full.affGrad m V x i) := by
  have hA := h.A_pos.le
  have h1 := PB.ker hA (h.turnKB x) (fun p => h.affF V p.1 i) (pow_nonneg h.a_pos.le 11)
  have h2 := PB.ker hA (h.obsKB x) (fun o => h.affO V o i) (pow_nonneg h.a_pos.le 11)
  have h1' := (h1.smul hA StepModel.rowWeight).mono (h.rw_le h1.nonneg)
  have h2' := (h2.smul hA StepModel.rowWeight).mono (h.rw_le h2.nonneg)
  have h3 := h1'.sub hA h2'
  have e : ∀ 𝒮 : StepModel M 𝒟.L σ, 𝒮.affGrad m V x i = StepModel.rowWeight • (∑ p : FineRow m 𝒟.L × TorusSite (m * 𝒟.L),
      (if fineTurn m 𝒟.L p.1.1 p.2 = x then 𝒮.kerX m p.1.2 p.2 else 0) • 𝒮.affF m V p.1 i) -
        StepModel.rowWeight • ∑ o : ObsRow m, torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) x • 𝒮.affO m V o i :=
    fun 𝒮 => by
      have e1 : (∑ p : FineRow m 𝒟.L × TorusSite (m * 𝒟.L),
          (if fineTurn m 𝒟.L p.1.1 p.2 = x then 𝒮.kerX m p.1.2 p.2 else 0) • 𝒮.affF m V p.1 i) =
          ∑ f : FineRow m 𝒟.L, ∑ y : TorusSite (m * 𝒟.L),
            if fineTurn m 𝒟.L f.1 y = x then 𝒮.kerX m f.2 y * 𝒮.affF m V f i else 0 := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun y _ => by
          simp only [smul_eq_mul, ite_mul, zero_mul]
      rw [e1]
      rfl
  rw [e, e]
  refine h3.mono ?_
  have h4 : (32 : ℝ) ≤ a ^ 5 := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ a ^ 5 := pow_le_pow_left₀ (by norm_num) h.two_le 5
  have h5 : a ^ 11 ≤ a ^ 12 := h.pw (by norm_num)
  calc 2 * (8 * a) * a ^ 11 + 2 * 8 * a ^ 11 = 16 * a ^ 12 + 16 * a ^ 11 := by ring
    _ ≤ 32 * a ^ 12 := by linarith
    _ ≤ a ^ 5 * a ^ 12 := mul_le_mul_of_nonneg_right h4 (pow_nonneg h.a_pos.le 12)
    _ = a ^ 17 := by ring

/-- **The predictions of the two models are close.** -/
theorem mean (h : 𝒟.Cmp m A a r) (V : TorusConfig M m) (x : TorusSite (m * 𝒟.L)) :
    PB A (a ^ 19) (𝒟.model.predMean m V x) (𝒟.full.predMean m V x) :=
  PB.pi (pow_nonneg h.a_pos.le 19) h.A_pos fun i =>
    ((PB.ker h.A_pos.le (h.cov x) (fun y => h.grad V y i) (pow_nonneg h.a_pos.le 17)).mono (h.kstep 17)).neg

/-- The angles. -/
lemma ang (h : 𝒟.Cmp m A a r) (V : TorusConfig M m) {Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)}
    (hZ : ∀ p, |Real.sqrt 𝒟.b⁻¹ * Z p| ≤ 1) (x : TorusSite (m * 𝒟.L)) :
    PB A (a ^ 20) (𝒟.model.angle m 𝒟.b V Z x) (𝒟.full.angle m 𝒟.b V Z x) := by
  have h1 : PB A 1 (fun i => Real.sqrt 𝒟.b⁻¹ * Z (x, i)) fun i => Real.sqrt 𝒟.b⁻¹ * Z (x, i) :=
    PB.const ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => hZ _)
  refine ((h.mean V x).add h.A_pos.le h1).mono ?_
  calc a ^ 19 + 1 ≤ a ^ 19 + a ^ 19 := add_le_add_right (one_le_pow₀ h.one_le) _
    _ = 2 * a ^ 19 := by ring
    _ ≤ _ := h.dbl _

end VacData.Cmp

end PCMMassGap
