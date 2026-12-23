-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExpAnglePB30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExp30B
public import PCMMassGap.Proofs.SectionThreeGasSectorGramRows30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsMean30B
public import PCMMassGap.Proofs.SectionThreeVacuumLawPolCov30B
import Mathlib

/-!
# Section 3, the vacuum part: the predictions for cut and for complete kernels

* `VacData.VacuCmp.mean`: if the kernels of the two models are close, the predicted angles are close.
* `vacu_cov_row`: the rows of the window covariance and of the complete covariance are close.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology Matrix.Norms.Operator
open Classical Filter

variable {M : PCMGroupRep} {σ : ℝ}

/-- Conditions for the comparison of the two models. -/
structure VacData.VacuCmp (𝒟 : VacData M σ) (m : ℕ) [NeZero m] (A a : ℝ) : Prop where
  A_pos : 0 < A
  two_le : 2 ≤ a
  six_le : 6 ≤ 𝒟.L
  op_le : opC 𝒟.fam + 1 ≤ a
  tail : A * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L ≤ 1
  cov : ∀ x, VacuKB A a (𝒟.model.cov m x) (𝒟.full.cov m x)
  rho : ∀ g : M.G, ‖(M.ρ g : EMat M.repDim)‖ ≤ a
  one : ‖(1 : EMat M.repDim)‖ ≤ a
  frob : ∀ X Y : EMat M.repDim, |frobInner X Y| ≤ a * (‖X‖ * ‖Y‖)
  frame : ∀ i, ‖(𝒟.T i : EMat M.repDim)‖ ≤ a
  dim : (M.dim : ℝ) ≤ a

namespace VacData.VacuCmp

variable {𝒟 : VacData M σ} {m : ℕ} [NeZero m] {A a : ℝ}

lemma a_pos (h : 𝒟.VacuCmp m A a) : 0 < a := by linarith [h.two_le]
lemma one_le (h : 𝒟.VacuCmp m A a) : 1 ≤ a := by linarith [h.two_le]
lemma pw (h : 𝒟.VacuCmp m A a) {j k : ℕ} (hjk : j ≤ k) : a ^ j ≤ a ^ k := pow_le_pow_right₀ h.one_le hjk

/-- A factor two is absorbed by one power. -/
lemma dbl (h : 𝒟.VacuCmp m A a) (k : ℕ) : 2 * a ^ k ≤ a ^ (k + 1) := by
  rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left h.two_le (pow_nonneg h.a_pos.le k)

lemma kstep (h : 𝒟.VacuCmp m A a) (k : ℕ) : 2 * a * a ^ k ≤ a ^ (k + 2) := by
  calc 2 * a * a ^ k = 2 * a ^ (k + 1) := by ring
    _ ≤ _ := h.dbl _

/-! ### 1. The kernels -/

lemma opC_le (h : 𝒟.VacuCmp m A a) : opC 𝒟.fam ≤ a := by linarith [h.op_le]

lemma tail_le (h : 𝒟.VacuCmp m A a) {x : ℝ} (hx : x ≤ opC 𝒟.fam * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L) : A * x ≤ a := by
  have h1 := (opC_pos 𝒟.fam).le
  calc A * x ≤ A * (opC 𝒟.fam * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L) := mul_le_mul_of_nonneg_left hx h.A_pos.le
    _ = opC 𝒟.fam * (A * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L) := by ring
    _ ≤ opC 𝒟.fam * 1 := mul_le_mul_of_nonneg_left h.tail h1
    _ ≤ a := by rw [mul_one]; exact h.opC_le

lemma hcut : ∀ d : ℝ, 𝒟.model.cut d ↔ d ≤ ((kernelRange 𝒟.R : ℕ) : ℝ) := fun _ => Iff.rfl

lemma kX (h : 𝒟.VacuCmp m A a) (e : Fin 4 × TorusSite (m * 𝒟.L)) : VacuKB A a (𝒟.model.kerX m e) (𝒟.full.kerX m e) :=
  ⟨(𝒟.model.kerX_row m e).trans h.opC_le, (𝒟.full.kerX_row m e).trans h.opC_le,
    h.tail_le (𝒟.model.kerX_tail m hcut (Nat.cast_nonneg _) e)⟩

lemma kXc (h : 𝒟.VacuCmp m A a) (y : TorusSite (m * 𝒟.L)) :
    VacuKB A a (fun e => 𝒟.model.kerX m e y) (fun e => 𝒟.full.kerX m e y) :=
  ⟨(𝒟.model.secg_kerX_col m y).trans h.opC_le, (𝒟.full.secg_kerX_col m y).trans h.opC_le,
    h.tail_le (𝒟.model.secg_kerX_col_tail m hcut (Nat.cast_nonneg _) y)⟩

lemma kX' (h : 𝒟.VacuCmp m A a) (E : Fin 4 × TorusSite m) : VacuKB A a (𝒟.model.kerX' m E) (𝒟.full.kerX' m E) :=
  ⟨(𝒟.model.kerX'_row m E).trans h.opC_le, (𝒟.full.kerX'_row m E).trans h.opC_le, h.tail_le (𝒟.model.kerX'_tail m hcut E)⟩

lemma kX'c (h : 𝒟.VacuCmp m A a) (Y : TorusSite m) :
    VacuKB A a (fun E => 𝒟.model.kerX' m E Y) (fun E => 𝒟.full.kerX' m E Y) :=
  ⟨(𝒟.model.kerX'_col m Y).trans h.opC_le, (𝒟.full.kerX'_col m Y).trans h.opC_le, h.tail_le (𝒟.model.kerX'_col_tail m hcut Y)⟩

lemma kMf (h : 𝒟.VacuCmp m A a) (f : Fin 4 × TorusSite (m * 𝒟.L)) : VacuKB A a (𝒟.model.kerMf m f) (𝒟.full.kerMf m f) := by
  have h1 := (opC_pos 𝒟.fam).le
  have hL : (1 : ℝ) ≤ 𝒟.L := by exact_mod_cast NeZero.pos 𝒟.L
  have h2 : opC 𝒟.fam / 𝒟.L ≤ opC 𝒟.fam := div_le_self h1 hL
  refine ⟨((𝒟.model.kerMf_row m f).trans h2).trans h.opC_le, ((𝒟.full.kerMf_row m f).trans h2).trans h.opC_le,
    h.tail_le ((𝒟.model.kerMf_row_tail m hcut f).trans (mul_le_mul_of_nonneg_right h2 (cutTail_pos _ _ _).le))⟩

lemma kMc (h : 𝒟.VacuCmp m A a) (Y : TorusSite m) : VacuKB A a (𝒟.model.kerMc m Y) (𝒟.full.kerMc m Y) := by
  have h1 := h.kX'c Y
  have e1 : 𝒟.model.kerMc m Y = fun E => 𝒟.model.kerX' m E Y := funext fun E => 𝒟.model.kerMc_eq m Y E
  have e2 : 𝒟.full.kerMc m Y = fun E => 𝒟.full.kerX' m E Y := funext fun E => 𝒟.full.kerMc_eq m Y E
  rw [e1, e2]; exact h1

lemma kMcr (h : 𝒟.VacuCmp m A a) (E : Fin 4 × TorusSite m) :
    VacuKB A a (fun Y => 𝒟.model.kerMc m Y E) (fun Y => 𝒟.full.kerMc m Y E) := by
  have h1 := h.kX' E
  have e1 : (fun Y => 𝒟.model.kerMc m Y E) = 𝒟.model.kerX' m E := funext fun Y => 𝒟.model.kerMc_eq m Y E
  have e2 : (fun Y => 𝒟.full.kerMc m Y E) = 𝒟.full.kerX' m E := funext fun Y => 𝒟.full.kerMc_eq m Y E
  rw [e1, e2]; exact h1

/-- Equal kernels. -/
lemma _root_.PCMMassGap.VacuKB.refl {ι : Type*} [Fintype ι] {k : ι → ℝ} {c : ℝ} (hk : ∑ i, |k i| ≤ c) : VacuKB A c k k :=
  ⟨hk, hk, by simpa using (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hk⟩

/-! ### 2. The stacks -/

lemma rw_le (h : 𝒟.VacuCmp m A a) {K : ℝ} (hK : 0 ≤ K) : |StepModel.rowWeight| * K ≤ K := by
  rw [abs_of_nonneg StepModel.rowWeight_pos.le]
  exact mul_le_of_le_one_left hK StepModel.rowWeight_le_one

lemma rhoC (h : 𝒟.VacuCmp m A a) (g : M.G) : VacuPB A (a ^ 1) (M.ρ g : EMat M.repDim) (M.ρ g) :=
  VacuPB.const (by rw [pow_one]; exact h.rho g)

lemma rhoS (h : 𝒟.VacuCmp m A a) (g : M.G) : VacuPB A (a ^ 1) ((M.ρ g)ᴴ : EMat M.repDim) (M.ρ g)ᴴ := by
  rw [Extract.rho_star]; exact h.rhoC _

lemma coarse (h : 𝒟.VacuCmp m A a) (V : TorusConfig M m) (E : CoarseRow m) :
    VacuPB A (a ^ 3) (𝒟.model.coarseStack m V E : EMat M.repDim) (𝒟.full.coarseStack m V E) := by
  have h1 := VacuPB.ker_mat h.A_pos.le (h.kX' E.2) (fun Z => h.rhoC (V (coarseTurn m E.1 Z))) (pow_nonneg h.a_pos.le 1)
  have h2 := h1.smul_mat h.A_pos.le StepModel.rowWeight
  exact h2.mono ((h.rw_le h1.nonneg).trans (h.kstep 1))

lemma nu (h : 𝒟.VacuCmp m A a) (V : TorusConfig M m) (f : FineRow m 𝒟.L) :
    VacuPB A (a ^ 5) (𝒟.model.nuOf m (𝒟.model.coarseStack m V) f : EMat M.repDim)
      (𝒟.full.nuOf m (𝒟.full.coarseStack m V) f) :=
  (VacuPB.ker_mat h.A_pos.le (h.kMf f.2) (fun E => h.coarse V (f.1, E)) (pow_nonneg h.a_pos.le 3)).mono (h.kstep 3)

lemma wo (h : 𝒟.VacuCmp m A a) (V : TorusConfig M m) (o : ObsRow m) :
    VacuPB A (a ^ 5) (𝒟.model.wOf m (𝒟.model.coarseStack m V) o : EMat M.repDim)
      (𝒟.full.wOf m (𝒟.full.coarseStack m V) o) :=
  (VacuPB.ker_mat h.A_pos.le (h.kMc o.2) (fun E => h.coarse V (o.1, E)) (pow_nonneg h.a_pos.le 3)).mono (h.kstep 3)

/-- The fine rows at two configurations that are close. -/
lemma resF (h : 𝒟.VacuCmp m A a) (V : TorusConfig M m) {q q' : TorusConfig M (m * 𝒟.L)} {k : ℕ} (hk : 3 ≤ k)
    (hq : ∀ x, VacuPB A (a ^ k) (M.ρ (q x) : EMat M.repDim) (M.ρ (q' x))) (f : FineRow m 𝒟.L) :
    VacuPB A (a ^ (k + 5)) (𝒟.model.resF m V q f : EMat M.repDim) (𝒟.full.resF m V q' f) := by
  have hA := h.A_pos.le
  have h1 := VacuPB.ker_mat hA (h.kX f.2) (fun y => hq (fineTurn m 𝒟.L f.1 y)) (pow_nonneg h.a_pos.le k)
  have h2 := (h1.smul_mat hA StepModel.rowWeight).mono ((h.rw_le h1.nonneg).trans (h.kstep k))
  have h3 := (h2.sub hA (h.nu V f)).mono (K' := a ^ (k + 3)) (by
    calc a ^ (k + 2) + a ^ 5 ≤ a ^ (k + 2) + a ^ (k + 2) := add_le_add_right (h.pw (by omega)) _
      _ = 2 * a ^ (k + 2) := by ring
      _ ≤ _ := h.dbl _)
  refine (h3.mat_mul hA (h.rhoS (V (StepModel.refF m f)))).mono ?_
  calc 2 * (a ^ (k + 3) * a ^ 1) = 2 * a ^ (k + 4) := by ring
    _ ≤ _ := h.dbl _

/-- The observation rows. -/
lemma resO (h : 𝒟.VacuCmp m A a) (V : TorusConfig M m) {q q' : TorusConfig M (m * 𝒟.L)} {k : ℕ} (hk : 3 ≤ k) (o : ObsRow m)
    (hP : VacuPB A (a ^ k) (M.ρ (𝒟.spec.proj (𝒟.model.blockMean m q (coarseTurn m o.1 o.2))) : EMat M.repDim)
      (M.ρ (𝒟.spec.proj (𝒟.full.blockMean m q' (coarseTurn m o.1 o.2))))) :
    VacuPB A (a ^ (k + 5)) (𝒟.model.resO m V q o : EMat M.repDim) (𝒟.full.resO m V q' o) := by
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
lemma coord (h : 𝒟.VacuCmp m A a) {k : ℕ} {X Y : EMat M.repDim} (hX : VacuPB A (a ^ k) X Y) (i : Fin M.dim) :
    VacuPB A (a ^ (k + 3)) (frobInner (𝒟.T i) X) (frobInner (𝒟.T i) Y) := by
  have h1 := VacuPB.frob h.A_pos.le h.a_pos.le h.frob (VacuPB.const (A := A) (h.frame i)) hX
  refine h1.mono ?_
  calc 2 * a * (a * a ^ k) = 2 * a ^ (k + 2) := by ring
    _ ≤ _ := h.dbl _

lemma affF (h : 𝒟.VacuCmp m A a) (V : TorusConfig M m) (f : FineRow m 𝒟.L) (i : Fin M.dim) :
    VacuPB A (a ^ 11) (𝒟.model.affF m V f i) (𝒟.full.affF m V f i) :=
  h.coord (h.resF V (k := 3) le_rfl (fun x => (h.rhoC _).mono (h.pw (by norm_num))) f) i

lemma affO (h : 𝒟.VacuCmp m A a) (V : TorusConfig M m) (o : ObsRow m) (i : Fin M.dim) :
    VacuPB A (a ^ 11) (𝒟.model.affO m V o i) (𝒟.full.affO m V o i) := by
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

lemma turnKB (h : 𝒟.VacuCmp m A a) (x : TorusSite (m * 𝒟.L)) :
    VacuKB A (8 * a) (fun p : FineRow m 𝒟.L × TorusSite (m * 𝒟.L) => if fineTurn m 𝒟.L p.1.1 p.2 = x then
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

lemma obsKB (h : 𝒟.VacuCmp m A a) (x : TorusSite (m * 𝒟.L)) : VacuKB A (8 : ℝ)
    (fun o : ObsRow m => torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) x)
    (fun o : ObsRow m => torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) x) := by
  refine VacuKB.refl ?_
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

lemma grad (h : 𝒟.VacuCmp m A a) (V : TorusConfig M m) (x : TorusSite (m * 𝒟.L)) (i : Fin M.dim) :
    VacuPB A (a ^ 17) (𝒟.model.affGrad m V x i) (𝒟.full.affGrad m V x i) := by
  have hA := h.A_pos.le
  have h1 := VacuPB.ker hA (h.turnKB x) (fun p => h.affF V p.1 i) (pow_nonneg h.a_pos.le 11)
  have h2 := VacuPB.ker hA (h.obsKB x) (fun o => h.affO V o i) (pow_nonneg h.a_pos.le 11)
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
theorem mean (h : 𝒟.VacuCmp m A a) (V : TorusConfig M m) (x : TorusSite (m * 𝒟.L)) :
    VacuPB A (a ^ 19) (𝒟.model.predMean m V x) (𝒟.full.predMean m V x) :=
  VacuPB.pi (pow_nonneg h.a_pos.le 19) h.A_pos fun i =>
    ((VacuPB.ker h.A_pos.le (h.cov x) (fun y => h.grad V y i) (pow_nonneg h.a_pos.le 17)).mono (h.kstep 17)).neg

end VacData.VacuCmp

/-! ### 4. The covariances and the group -/

/-- The window covariance has finite range. -/
lemma vacu_windowCov_supp {L : ℕ} [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m R : ℕ) [NeZero m]
    {x y : TorusSite (m * L)} (hne : windowCov fam h m R x y ≠ 0) : torusSiteDist (m * L) x y ≤ kernelRange R := by
  by_contra hcon
  have hcon' : ¬ torusL1Dist (m * L) x y ≤ (kernelRange R : ℝ) := by
    rw [torusL1Dist_eq_cast]; exact_mod_cast hcon
  refine hne ?_
  have key : ∀ (hx : x ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L))))
      (hy : y ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L)))),
      (1 / 2 : ℝ) * (principalWindowInvMat
        (fun x y : {z // z ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L)))} => cutPrec fam h m R x.1 y.1)
        (holeExtWindow m L ∅ (kernelRange R : ℝ)) ⟨x, hx⟩ ⟨y, hy⟩ + principalWindowInvMat
        (fun x y : {z // z ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L)))} => cutPrec fam h m R x.1 y.1)
        (holeExtWindow m L ∅ (kernelRange R : ℝ)) ⟨y, hy⟩ ⟨x, hx⟩) = 0 := fun hx hy => by
    have hx' : (⟨x, hx⟩ : {z // z ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L)))}) ∉
        holeExtWindow m L ∅ (kernelRange R : ℝ) ⟨y, hy⟩ := by
      simp only [holeExtWindow, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [torusL1Dist_eq_cast, torusSiteDist_symm, ← torusL1Dist_eq_cast]
    have hy' : (⟨y, hy⟩ : {z // z ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L)))}) ∉
        holeExtWindow m L ∅ (kernelRange R : ℝ) ⟨x, hx⟩ := by
      simp only [holeExtWindow, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcon'
    simp only [principalWindowInvMat]
    rw [dite_eq_right hx', dite_eq_right hy']
    simp
  exact key _ _

/-- **Rows of the two covariances.** -/
theorem vacu_cov_row {L : ℕ} [NeZero L] (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350) {τ : ℝ} (hτ : 0 < τ)
    (htor : ∃ K : ℝ, 1 ≤ K ∧ ∀ (h m : ℕ) [NeZero m] (x y : TorusSite (m * L)),
      |torusC fam h m x y| ≤ K * Real.exp (-(8 * τ) * (torusL1Dist (m * L) x y / L))) :
    ∃ E c r₀ : ℝ, 1 ≤ E ∧ 0 < c ∧ ∀ (h m R : ℕ) [NeZero m], r₀ ≤ R → 1 ≤ R → ∀ A : ℝ, 0 < A → A ≤ Real.exp (c * R) →
      ∀ x : TorusSite (m * L), VacuKB A (E * (R : ℝ) ^ 2) (windowCov fam h m R x) (torusC fam h m x) := by
  obtain ⟨K, c, r₀, hK, hc, hw⟩ := vacq_window_cov hL fam hhist
  obtain ⟨K₂, hK₂, ht⟩ := htor
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  set α : ℝ := 4 * τ / L with hα
  have hα0 : 0 < α := by positivity
  set S : ℝ := envqS α with hS
  have hS0 : 0 < S := envq_S_pos hα0
  have hK₂0 : 0 < K₂ := by linarith
  have hK0 : 0 < K := by linarith
  set E : ℝ := 9 * K + K₂ * S * Real.exp α with hE
  have hE1 : 0 ≤ K₂ * S * Real.exp α := by positivity
  have hE2 : K₂ * S ≤ K₂ * S * Real.exp α := le_mul_of_one_le_right (by positivity) (Real.one_le_exp hα0.le)
  refine ⟨E, min c (α / 1000), r₀, by linarith, lt_min hc (by positivity), fun h m R _ hR hR1 A hA hAR x => ?_⟩
  obtain ⟨-, hw1, -, hw2⟩ := hw h m R hR
  have hR1' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hR2 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := one_le_pow₀ hR1'
  have hkR : kernelRange R ≤ R := Nat.div_le_self _ _
  have hkR' : (kernelRange R : ℝ) ≤ R := by exact_mod_cast hkR
  have hkR0 : (0 : ℝ) ≤ kernelRange R := Nat.cast_nonneg _
  -- the count
  have hcount : ∀ B : ℝ, 0 ≤ B → ∑ y, (if torusSiteDist (m * L) x y ≤ kernelRange R then B else 0) ≤ 9 * (R : ℝ) ^ 2 * B :=
    fun B hB => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hB
      have h1 : ((Finset.univ.filter fun y => torusSiteDist (m * L) x y ≤ kernelRange R).card : ℝ) ≤
          (2 * (kernelRange R : ℝ) + 1) ^ 2 := by exact_mod_cast torusSiteDist_ball_card_le (m * L) x (kernelRange R)
      refine h1.trans ?_
      calc (2 * (kernelRange R : ℝ) + 1) ^ 2 ≤ (3 * (R : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = _ := by ring
  -- the decay
  have hdec : ∀ y, |torusC fam h m x y| ≤ K₂ * (Real.exp (-α * torusL1Dist (m * L) x y) *
      Real.exp (-α * torusL1Dist (m * L) x y)) := fun y => by
    refine (ht h m x y).trans (mul_le_mul_of_nonneg_left ?_ hK₂0.le)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr (le_of_eq ?_)
    rw [hα]; field_simp; ring
  have hd0 : ∀ y, 0 ≤ torusL1Dist (m * L) x y := fun y => by rw [torusL1Dist_eq_cast]; exact Nat.cast_nonneg _
  have hle1 : ∀ y, Real.exp (-α * torusL1Dist (m * L) x y) ≤ 1 := fun y =>
    Real.exp_le_one_iff.mpr (by have := mul_nonneg hα0.le (hd0 y); linarith)
  have hsumS := envq_exp_sum (m * L) hα0 x
  refine ⟨?_, ?_, ?_⟩
  · calc ∑ y, |windowCov fam h m R x y| ≤ ∑ y, (if torusSiteDist (m * L) x y ≤ kernelRange R then K else 0) := by
          refine Finset.sum_le_sum fun y _ => ?_
          split_ifs with h1
          · exact hw1 x y
          · by_contra h2
            exact h1 (vacu_windowCov_supp fam h m R fun h3 => h2 (by rw [h3, abs_zero]))
      _ ≤ 9 * (R : ℝ) ^ 2 * K := hcount K hK0.le
      _ = 9 * K * (R : ℝ) ^ 2 := by ring
      _ ≤ E * (R : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · calc ∑ y, |torusC fam h m x y| ≤ ∑ y, K₂ * Real.exp (-α * torusL1Dist (m * L) x y) := by
          refine Finset.sum_le_sum fun y _ => (hdec y).trans (mul_le_mul_of_nonneg_left ?_ hK₂0.le)
          exact mul_le_of_le_one_right (Real.exp_pos _).le (hle1 y)
      _ ≤ K₂ * S := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsumS hK₂0.le
      _ ≤ E * 1 := by rw [mul_one]; linarith
      _ ≤ E * (R : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hR2 (by linarith)
  · -- the difference
    have hpt : ∀ y, |windowCov fam h m R x y - torusC fam h m x y| ≤
        (if torusSiteDist (m * L) x y ≤ kernelRange R then K * Real.exp (-(c * R)) else 0) +
          K₂ * Real.exp (-(α * kernelRange R)) * Real.exp (-α * torusL1Dist (m * L) x y) := fun y => by
      split_ifs with h1
      · exact (hw2 x y).trans (le_add_of_nonneg_right (by positivity))
      · have h2 : windowCov fam h m R x y = 0 := by
          by_contra h3; exact h1 (vacu_windowCov_supp fam h m R h3)
        rw [h2, zero_sub, abs_neg, zero_add, mul_assoc]
        refine (hdec y).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hK₂0.le)
        refine Real.exp_le_exp.mpr ?_
        have h3 : (kernelRange R : ℝ) ≤ torusL1Dist (m * L) x y := by
          rw [torusL1Dist_eq_cast]; exact_mod_cast (not_le.mp h1).le
        have := mul_le_mul_of_nonneg_left h3 hα0.le
        linarith
    have hA1 : A * Real.exp (-(c * R)) ≤ 1 := by
      calc A * Real.exp (-(c * R)) ≤ Real.exp (min c (α / 1000) * R) * Real.exp (-(c * R)) :=
            mul_le_mul_of_nonneg_right hAR (Real.exp_pos _).le
        _ ≤ 1 := by
            rw [← Real.exp_add]
            refine Real.exp_le_one_iff.mpr ?_
            have := mul_le_mul_of_nonneg_right (min_le_left c (α / 1000)) (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
            linarith
    have hA2 : A * Real.exp (-(α * kernelRange R)) ≤ Real.exp α := by
      calc A * Real.exp (-(α * kernelRange R)) ≤ Real.exp (min c (α / 1000) * R) * Real.exp (-(α * kernelRange R)) :=
            mul_le_mul_of_nonneg_right hAR (Real.exp_pos _).le
        _ ≤ Real.exp α := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have h1 := mul_le_mul_of_nonneg_right (min_le_right c (α / 1000)) (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
            have h2 : (R : ℝ) ≤ 1000 * ((kernelRange R : ℝ) + 1) := by
              have h3 : R ≤ 1000 * (kernelRange R + 1) := by unfold kernelRange; omega
              exact_mod_cast h3
            have h3 := mul_le_mul_of_nonneg_left h2 hα0.le
            linarith
    have hsum : ∑ y, |windowCov fam h m R x y - torusC fam h m x y| ≤
        9 * (R : ℝ) ^ 2 * (K * Real.exp (-(c * R))) + K₂ * Real.exp (-(α * kernelRange R)) * S := by
      refine (Finset.sum_le_sum fun y _ => hpt y).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (hcount _ (by positivity)) (mul_le_mul_of_nonneg_left hsumS (by positivity))
    calc A * ∑ y, |windowCov fam h m R x y - torusC fam h m x y|
        ≤ A * (9 * (R : ℝ) ^ 2 * (K * Real.exp (-(c * R))) + K₂ * Real.exp (-(α * kernelRange R)) * S) :=
          mul_le_mul_of_nonneg_left hsum hA.le
      _ = 9 * K * (R : ℝ) ^ 2 * (A * Real.exp (-(c * R))) + K₂ * S * (A * Real.exp (-(α * kernelRange R))) := by ring
      _ ≤ 9 * K * (R : ℝ) ^ 2 * 1 + K₂ * S * Real.exp α :=
          add_le_add (mul_le_mul_of_nonneg_left hA1 (by positivity)) (mul_le_mul_of_nonneg_left hA2 (by positivity))
      _ ≤ 9 * K * (R : ℝ) ^ 2 + K₂ * S * Real.exp α * (R : ℝ) ^ 2 := by
          rw [mul_one]; exact add_le_add_right (le_mul_of_one_le_right hE1 hR2) _
      _ = E * (R : ℝ) ^ 2 := by rw [hE]; ring

/-- The matrices of the group are bounded. -/
lemma vacu_rho_bound (M : PCMGroupRep) : ∃ C : ℝ, 1 ≤ C ∧ ∀ g : M.G, ‖(M.ρ g : EMat M.repDim)‖ ≤ C := by
  have hC0 : (0 : ℝ) ≤ 1 + M.repDim * (1 + M.repDim) := by positivity
  refine ⟨1 + M.repDim * (1 + M.repDim), le_add_of_nonneg_right (by positivity), fun g => ?_⟩
  have h0 : ∀ i j, ‖M.ρ g i j‖ ≤ 1 + M.repDim := fun i j => by
    have h1 := frobNormSq_rho_eq_repDim M g
    rw [frobNormSq_eq_sum_normSq] at h1
    have h2 : Complex.normSq (M.ρ g i j) ≤ M.repDim := by
      rw [← h1]
      exact (Finset.single_le_sum (f := fun i => Complex.normSq (M.ρ g i j)) (fun _ _ => Complex.normSq_nonneg _)
        (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun j => ∑ i, Complex.normSq (M.ρ g i j))
        (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j))
    rw [Complex.normSq_eq_norm_sq] at h2
    nlinarith [norm_nonneg (M.ρ g i j), sq_nonneg (‖M.ρ g i j‖ - 1)]
  rw [Matrix.linfty_opNorm_def, ← Real.coe_toNNReal _ hC0, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hC0, NNReal.coe_sum]
  simp only [coe_nnnorm]
  refine (Finset.sum_le_sum fun j _ => h0 i j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

end PCMMassGap
