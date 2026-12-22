-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.TransverseBoundTrig
public import PCMMassGap.Proofs.ConcretePhysicalContact29
public import PCMMassGap.Proofs.ConcreteEqRes1And2Bounds29
public import PCMMassGap.Proofs.OrderedScoreDerivations

/-!
# Scalar interface to the conditional currents

The transverse estimate works with currents tested against fields of the form
(fixed colour) times (scalar function of the position). This module fixes the data of one conditional
law in the structure `TBCell`, defines the current `J A f` for a colour `A` and a pair `f` of scalar
functions, evaluated at the edge midpoints and at the cell corners, and proves

* linearity in the scalar function and in the colour,
* the score identity and the derivative formula of TeX lines 380 to 450 for rotations about one
  fixed axis `a`, with the remainder split into a part that depends only on the ring and a part that
  is linear in the noise.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- The data of one conditional law: a permitted cell of side `R L`, a stiffness bound `h` on the
small cells, and an orthonormal basis of the Lie algebra. -/
structure TBCell (M : PCMGroupRep) where
  β : ℝ
  h : ℝ
  R : ℕ
  L : ℕ
  hM : IsSimpleNonAbelianModel M
  hβ : 0 < β
  hh : 0 ≤ h
  hR : 1 ≤ R
  hL : 1 ≤ L
  C : PinnedCellData M β (R * L)
  T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ
  hskew : ∀ a, (T a)ᴴ = -T a
  horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0
  hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a)
  hspan : ∀ Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
    Yᴴ = -Y → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • Y)) →
    Y ∈ Submodule.span ℝ (Set.range T)
  hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T)
  hsup : concretePinnedHessianSup M β R ≤ h

/-- Centered difference of step `1 / S` in direction `μ`, multiplied by `S`. -/
noncomputable def tbCd (S : ℕ) (φ : ℝ → ℝ → ℝ) (μ : Fin 2) (x y : ℝ) : ℝ :=
  if μ = 0 then (S : ℝ) * (φ (x + (2 * (S : ℝ))⁻¹) y - φ (x - (2 * (S : ℝ))⁻¹) y)
  else (S : ℝ) * (φ x (y + (2 * (S : ℝ))⁻¹) - φ x (y - (2 * (S : ℝ))⁻¹))

/-- Average over the two half steps `± 1 / (2 S)` in direction `μ`. -/
noncomputable def tbAv (S : ℕ) (φ : ℝ → ℝ → ℝ) (μ : Fin 2) (x y : ℝ) : ℝ :=
  if μ = 0 then (φ (x + (2 * (S : ℝ))⁻¹) y + φ (x - (2 * (S : ℝ))⁻¹) y) / 2
  else (φ x (y + (2 * (S : ℝ))⁻¹) + φ x (y - (2 * (S : ℝ))⁻¹)) / 2

namespace TBCell

variable {M : PCMGroupRep} (X : TBCell M)

/-- The side of the large cell. -/
def S : ℕ := X.R * X.L

/-- The Lie algebra as a real subspace. -/
noncomputable def lie : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
  Submodule.span ℝ (Set.range X.T)

/-- The joint configuration space of ring spins and noises. -/
abbrev Om : Type := ({x // x ∈ ringSites X.R X.L} → M.G) × (CellNoiseIdx M X.L → ℝ)

/-- The joint law of ring spins and noises. -/
noncomputable def mu : Measure X.Om := jointCellMeasure M X.C

instance : IsProbabilityMeasure X.mu := jointCellMeasure_isProb M X.hR X.hL X.C

lemma S_pos : 0 < X.S := Nat.mul_pos X.hR X.hL

lemma S_cast : (X.S : ℝ) = (X.R : ℝ) * (X.L : ℝ) := by unfold S; push_cast; rfl

lemma S_ne : (X.S : ℝ) ≠ 0 := by exact_mod_cast X.S_pos.ne'

lemma L_pos : (0 : ℝ) < X.L := by exact_mod_cast X.hL

lemma R_pos : (0 : ℝ) < X.R := by exact_mod_cast X.hR

lemma T_mem (a : Fin M.dim) : X.T a ∈ X.lie := Submodule.subset_span ⟨a, rfl⟩

lemma isLie {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hA : A ∈ X.lie) : IsInLieAlg M A :=
  mem_span_isInLieAlg M X.T X.hskew X.horth X.hexp hA

lemma ad_mem {A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hA : A ∈ X.lie) (hB : B ∈ X.lie) :
    matAd A B ∈ X.lie := matAd_mem_span_of_closed X.T X.hclosed hA hB

lemma smul_mem {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hA : A ∈ X.lie) (r : ℝ) :
    ((r : ℝ) : ℂ) • A ∈ X.lie := X.lie.smul_mem r hA

/-- Values of `f · A` at the midpoints of horizontal edges. -/
noncomputable def edge₁ (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (f : ℝ → ℝ → ℝ) :
    LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun p =>
  ((f (((p.1 : ℝ) + 1 / 2) / (X.S : ℝ)) ((p.2 : ℝ) / (X.S : ℝ)) : ℝ) : ℂ) • A

/-- Values of `f · A` at the midpoints of vertical edges. -/
noncomputable def edge₂ (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (f : ℝ → ℝ → ℝ) :
    LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun p =>
  ((f ((p.1 : ℝ) / (X.S : ℝ)) (((p.2 : ℝ) + 1 / 2) / (X.S : ℝ)) : ℝ) : ℂ) • A

/-- Coordinates of `f · A` at the lower left corners of the cells. -/
noncomputable def anc (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (f : Fin 2 → ℝ → ℝ → ℝ) :
    Fin X.L × Fin X.L → Fin 2 × Fin M.dim → ℝ := fun c i =>
  f i.1 ((c.1.1 : ℝ) / (X.L : ℝ)) ((c.2.1 : ℝ) / (X.L : ℝ)) * frobInner (X.T i.2) A

/-- The current tested against `f · A`, with the Gaussian augmentation. -/
noncomputable def J (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (f : Fin 2 → ℝ → ℝ → ℝ)
    (p : X.Om) : ℝ :=
  jointCurrentOfField M X.C X.h X.T (X.edge₁ A (f 0)) (X.edge₂ A (f 1)) (X.anc A f) p

/-- The conditional mean of the current tested against `f · A`. -/
noncomputable def j (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (f : Fin 2 → ℝ → ℝ → ℝ)
    (ω : {x // x ∈ ringSites X.R X.L} → M.G) : ℝ :=
  ringFieldCurrent M X.C (X.edge₁ A (f 0)) (X.edge₂ A (f 1)) ω

/-! ### Linearity -/

lemma J_sum {ι : Type*} (s : Finset ι) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (d : ι → ℝ) (f : ι → Fin 2 → ℝ → ℝ → ℝ) (p : X.Om) :
    X.J A (fun μ x y => ∑ i ∈ s, d i * f i μ x y) p = ∑ i ∈ s, d i * X.J A (f i) p := by
  unfold J
  have h1 : X.edge₁ A ((fun μ x y => ∑ i ∈ s, d i * f i μ x y) 0) =
      fun q => ∑ i ∈ s, ((d i : ℝ) : ℂ) • X.edge₁ A (f i 0) q := by
    funext q; unfold edge₁
    simp only [smul_smul]; push_cast; rw [Finset.sum_smul]
  have h2 : X.edge₂ A ((fun μ x y => ∑ i ∈ s, d i * f i μ x y) 1) =
      fun q => ∑ i ∈ s, ((d i : ℝ) : ℂ) • X.edge₂ A (f i 1) q := by
    funext q; unfold edge₂
    simp only [smul_smul]; push_cast; rw [Finset.sum_smul]
  have h3 : X.anc A (fun μ x y => ∑ i ∈ s, d i * f i μ x y) =
      fun c j => ∑ i ∈ s, d i * X.anc A (f i) c j := by
    funext c j; unfold anc
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2, h3, jointCurrentOfField_sum]
  exact Finset.sum_congr rfl fun i _ => jointCurrentOfField_smul M X.C X.h X.T (d i) _ _ _ p

lemma j_sum {ι : Type*} (s : Finset ι) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (d : ι → ℝ) (f : ι → Fin 2 → ℝ → ℝ → ℝ) (ω : {x // x ∈ ringSites X.R X.L} → M.G) :
    X.j A (fun μ x y => ∑ i ∈ s, d i * f i μ x y) ω = ∑ i ∈ s, d i * X.j A (f i) ω := by
  unfold j
  have h1 : X.edge₁ A ((fun μ x y => ∑ i ∈ s, d i * f i μ x y) 0) =
      fun q => ∑ i ∈ s, ((d i : ℝ) : ℂ) • X.edge₁ A (f i 0) q := by
    funext q; unfold edge₁
    simp only [smul_smul]; push_cast; rw [Finset.sum_smul]
  have h2 : X.edge₂ A ((fun μ x y => ∑ i ∈ s, d i * f i μ x y) 1) =
      fun q => ∑ i ∈ s, ((d i : ℝ) : ℂ) • X.edge₂ A (f i 1) q := by
    funext q; unfold edge₂
    simp only [smul_smul]; push_cast; rw [Finset.sum_smul]
  rw [h1, h2, ringFieldCurrent_sum]
  exact Finset.sum_congr rfl fun i _ => ringFieldCurrent_smul M X.C (d i) _ _ ω

lemma J_color_sum {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (A : ι → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (f : Fin 2 → ℝ → ℝ → ℝ) (p : X.Om) :
    X.J (∑ i ∈ s, ((d i : ℝ) : ℂ) • A i) f p = ∑ i ∈ s, d i * X.J (A i) f p := by
  unfold J
  have h1 : X.edge₁ (∑ i ∈ s, ((d i : ℝ) : ℂ) • A i) (f 0) =
      fun q => ∑ i ∈ s, ((d i : ℝ) : ℂ) • X.edge₁ (A i) (f 0) q := by
    funext q; unfold edge₁
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  have h2 : X.edge₂ (∑ i ∈ s, ((d i : ℝ) : ℂ) • A i) (f 1) =
      fun q => ∑ i ∈ s, ((d i : ℝ) : ℂ) • X.edge₂ (A i) (f 1) q := by
    funext q; unfold edge₂
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  have h3 : X.anc (∑ i ∈ s, ((d i : ℝ) : ℂ) • A i) f =
      fun c j => ∑ i ∈ s, d i * X.anc (A i) f c j := by
    funext c j; unfold anc
    have h4 : frobInner (X.T j.2) (∑ i ∈ s, ((d i : ℝ) : ℂ) • A i) =
        ∑ i ∈ s, d i * frobInner (X.T j.2) (A i) := by
      unfold frobInner
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [h4, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2, h3, jointCurrentOfField_sum]
  exact Finset.sum_congr rfl fun i _ => jointCurrentOfField_smul M X.C X.h X.T (d i) _ _ _ p

lemma J_smul (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (r : ℝ) (f : Fin 2 → ℝ → ℝ → ℝ)
    (p : X.Om) : X.J A (fun μ x y => r * f μ x y) p = r * X.J A f p := by
  simpa using X.J_sum ({()} : Finset Unit) A (fun _ => r) (fun _ => f) p

lemma J_add (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (f g : Fin 2 → ℝ → ℝ → ℝ) (p : X.Om) :
    X.J A (fun μ x y => f μ x y + g μ x y) p = X.J A f p + X.J A g p := by
  simpa [Fintype.sum_bool] using
    X.J_sum (Finset.univ : Finset Bool) A (fun _ => 1) (fun b => if b then f else g) p

lemma J_sub (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (f g : Fin 2 → ℝ → ℝ → ℝ) (p : X.Om) :
    X.J A (fun μ x y => f μ x y - g μ x y) p = X.J A f p - X.J A g p := by
  have h := X.J_add A f (fun μ x y => (-1 : ℝ) * g μ x y) p
  rw [X.J_smul A (-1) g p] at h
  have he : (fun μ x y => f μ x y + (-1 : ℝ) * g μ x y) = fun μ x y => f μ x y - g μ x y := by
    funext μ x y; ring
  rw [he] at h; linarith

/-- `J` is an admissible (smooth, polynomially growing) observable. -/
lemma J_smooth (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (f : Fin 2 → ℝ → ℝ → ℝ) :
    JointSmoothPoly M X.R X.L (X.J A f) :=
  jointSmoothPoly_jointCurrentOfField M X.hM X.hβ X.hh X.hR X.C X.T X.hskew X.horth X.hexp X.hsup
    _ _ _

/-! ### Rotations about one axis -/

/-- The potential `φ` vanishes on the boundary of the large cell. -/
def Vanish (φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ cellBoundary (X.R * X.L), φ ((x.1 : ℝ) / (X.S : ℝ)) ((x.2 : ℝ) / (X.S : ℝ)) = 0

/-- The rotation direction with axis `a` and angle `φ`. -/
noncomputable def dir {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) : ConcreteRotDir M X.R X.L where
  u := fun x => ((φ ((x.1 : ℝ) / (X.S : ℝ)) ((x.2 : ℝ) / (X.S : ℝ)) : ℝ) : ℂ) • a
  hu := fun _ => X.isLie (X.smul_mem ha _)
  hbdry := fun x hx => by rw [hφ x hx]; simp
  u_anc := fun c => ((φ (((subcellShiftSite X.R c (0, 0)).1 : ℝ) / (X.S : ℝ))
    (((subcellShiftSite X.R c (0, 0)).2 : ℝ) / (X.S : ℝ)) : ℝ) : ℂ) • a
  hu_anc_skew := fun _ => (X.isLie (X.smul_mem ha _)).1
  dSu_anc := X.anc a (tbCd X.S φ)

/-- The calculus of rotations: all directions at once. -/
noncomputable def alg : ScoreDerivAlgebra X.Om X.mu (ConcreteRotDir M X.R X.L) :=
  haveI : IsProbabilityMeasure (jointCellMeasure M X.C) := jointCellMeasure_isProb M X.hR X.hL X.C
  concreteScoreDerivAlgebra M X.hM X.hβ X.hh X.hR X.hL X.C X.T X.hskew X.horth X.hexp X.hsup id

lemma corner_eq (c : Fin X.L × Fin X.L) :
    ((subcellShiftSite X.R c (0, 0)).1 : ℝ) / (X.S : ℝ) = (c.1.1 : ℝ) / (X.L : ℝ) ∧
    ((subcellShiftSite X.R c (0, 0)).2 : ℝ) / (X.S : ℝ) = (c.2.1 : ℝ) / (X.L : ℝ) := by
  have hR := X.R_pos.ne'; have hL := X.L_pos.ne'
  rw [X.S_cast]
  constructor <;> · simp only [subcellShiftSite, zero_add]; push_cast; field_simp

lemma grad_dir {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) :
    discreteGradField (X.R * X.L) (X.dir ha hφ).u =
      (X.edge₁ a (tbCd X.S φ 0), X.edge₂ a (tbCd X.S φ 1)) := by
  have hS := X.S_ne
  have hSS : ((X.R * X.L : ℕ) : ℝ) = (X.S : ℝ) := rfl
  unfold discreteGradField
  refine Prod.ext ?_ ?_
  · funext p
    dsimp only [dir, edge₁, tbCd]
    rw [← sub_smul, smul_smul, hSS]
    congr 1
    push_cast
    have e1 : ((p.1 : ℝ) + 1 / 2) / (X.S : ℝ) + (2 * (X.S : ℝ))⁻¹ = ((p.1 : ℝ) + 1) / (X.S : ℝ) := by
      field_simp; ring
    have e2 : ((p.1 : ℝ) + 1 / 2) / (X.S : ℝ) - (2 * (X.S : ℝ))⁻¹ = (p.1 : ℝ) / (X.S : ℝ) := by
      field_simp; ring
    simp only [e1, e2]
  · funext p
    dsimp only [dir, edge₂, tbCd]
    rw [← sub_smul, smul_smul, hSS]
    congr 1
    push_cast
    have e1 : ((p.2 : ℝ) + 1 / 2) / (X.S : ℝ) + (2 * (X.S : ℝ))⁻¹ = ((p.2 : ℝ) + 1) / (X.S : ℝ) := by
      field_simp; ring
    have e2 : ((p.2 : ℝ) + 1 / 2) / (X.S : ℝ) - (2 * (X.S : ℝ))⁻¹ = (p.2 : ℝ) / (X.S : ℝ) := by
      field_simp; ring
    simp only [e1, e2]

/-- The score of the direction `(a, φ)` is the current tested against the gradient of `φ · a`. -/
lemma score_dir {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) : X.alg.Z (X.dir ha hφ) = X.J a (tbCd X.S φ) := by
  funext p
  change jointCurrentOfField M X.C X.h X.T (discreteGradField (X.R * X.L) (X.dir ha hφ).u).1
    (discreteGradField (X.R * X.L) (X.dir ha hφ).u).2 (X.dir ha hφ).dSu_anc p = _
  rw [X.grad_dir ha hφ]; rfl

lemma bracket_dir {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (f : Fin 2 → ℝ → ℝ → ℝ) :
    endpointAvgBracketField (X.dir ha hφ).u (X.edge₁ B (f 0)) (X.edge₂ B (f 1)) =
      (X.edge₁ (matAd B a) (fun x y => f 0 x y * tbAv X.S φ 0 x y),
       X.edge₂ (matAd B a) (fun x y => f 1 x y * tbAv X.S φ 1 x y)) := by
  have hS := X.S_ne
  have hbr : ∀ (r s t : ℝ) (B a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      matAd (((r : ℝ) : ℂ) • B) (((1 / 2 : ℝ) : ℂ) • (((s : ℝ) : ℂ) • a + ((t : ℝ) : ℂ) • a)) =
        ((r * ((t + s) / 2) : ℝ) : ℂ) • matAd B a := by
    intro r s t B a
    unfold matAd
    rw [← add_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, ← mul_comm (r : ℂ), ← smul_sub]
    congr 1; push_cast; ring
  unfold endpointAvgBracketField
  refine Prod.ext ?_ ?_
  · funext p
    dsimp only [dir, edge₁, tbAv]
    rw [hbr]
    have e1 : ((p.1 : ℝ) + 1 / 2) / (X.S : ℝ) + (2 * (X.S : ℝ))⁻¹ = ((p.1 : ℝ) + 1) / (X.S : ℝ) := by
      field_simp; ring
    have e2 : ((p.1 : ℝ) + 1 / 2) / (X.S : ℝ) - (2 * (X.S : ℝ))⁻¹ = (p.1 : ℝ) / (X.S : ℝ) := by
      field_simp; ring
    simp only [e1, e2, ite_true]
    push_cast; rfl
  · funext p
    dsimp only [dir, edge₂, tbAv]
    rw [hbr]
    have e1 : ((p.2 : ℝ) + 1 / 2) / (X.S : ℝ) + (2 * (X.S : ℝ))⁻¹ = ((p.2 : ℝ) + 1) / (X.S : ℝ) := by
      field_simp; ring
    have e2 : ((p.2 : ℝ) + 1 / 2) / (X.S : ℝ) - (2 * (X.S : ℝ))⁻¹ = (p.2 : ℝ) / (X.S : ℝ) := by
      field_simp; ring
    simp only [e1, e2, one_ne_zero, ite_false]
    push_cast; rfl

/-- The derivative of the square root of the conditional covariance along a rotation, after the
rotation of the corner is subtracted (the matrix `E_c(u)` of `v1.tex:438`). -/
noncomputable def Ec (d : ConcreteRotDir M X.R X.L) (ω : {x // x ∈ ringSites X.R X.L} → M.G)
    (c : Fin X.L × Fin X.L) : Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ :=
  subcellSqrtDeriv M X.C X.h X.T d.u d.hu ω c -
    (adMatrix M X.T (d.u_anc c) * subcellSqrtMat M X.C X.h X.T ω c -
      subcellSqrtMat M X.C X.h X.T ω c * adMatrix M X.T (d.u_anc c))

/-- The part of the remainder that depends on the ring only. -/
noncomputable def ringErr {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (f : Fin 2 → ℝ → ℝ → ℝ) (ω : {x // x ∈ ringSites X.R X.L} → M.G) : ℝ :=
  jointDerivRDet M X.C X.T (X.dir ha hφ).u (X.anc a (tbCd X.S φ)) (X.anc B f)
      (X.edge₁ B (f 0)) (X.edge₂ B (f 1)) ω +
    X.j (matAd B a) (fun μ x y => f μ x y * (tbAv X.S φ μ x y - φ x y)) ω

/-- The part of the remainder that is linear in the noise. -/
noncomputable def noiseErr {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (f : Fin 2 → ℝ → ℝ → ℝ) (p : X.Om) : ℝ :=
  (X.L : ℝ)⁻¹ * ∑ c : Fin X.L × Fin X.L,
    dotProduct ((X.anc B f c) ∘ finProdFinEquiv.symm)
      ((X.Ec (X.dir ha hφ) p.1 c).mulVec fun i => p.2 (c, finProdFinEquiv.symm i))

/-- The mean over the corners of the product of two pairs of scalar functions. -/
noncomputable def cornerMean (f g : Fin 2 → ℝ → ℝ → ℝ) : ℝ :=
  ((X.L : ℝ) ^ 2)⁻¹ * ∑ c : Fin X.L × Fin X.L, ∑ μ : Fin 2,
    f μ ((c.1.1 : ℝ) / (X.L : ℝ)) ((c.2.1 : ℝ) / (X.L : ℝ)) *
      g μ ((c.1.1 : ℝ) / (X.L : ℝ)) ((c.2.1 : ℝ) / (X.L : ℝ))

lemma u_anc_dir {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) (c : Fin X.L × Fin X.L) :
    (X.dir ha hφ).u_anc c =
      ((φ ((c.1.1 : ℝ) / (X.L : ℝ)) ((c.2.1 : ℝ) / (X.L : ℝ)) : ℝ) : ℂ) • a := by
  dsimp only [dir]; rw [(X.corner_eq c).1, (X.corner_eq c).2]

/-- The adjoint action of the corner value moves the colour of a test field. -/
lemma adMatrix_anc {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) {B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hB : B ∈ X.lie) (f : Fin 2 → ℝ → ℝ → ℝ) (c : Fin X.L × Fin X.L) :
    (adMatrix M X.T ((X.dir ha hφ).u_anc c)).mulVec ((X.anc B f c) ∘ finProdFinEquiv.symm) =
      -((X.anc (matAd B a) (fun μ x y => f μ x y * φ x y) c) ∘ finProdFinEquiv.symm) := by
  rw [X.u_anc_dir ha hφ c]
  set r : ℝ := φ ((c.1.1 : ℝ) / (X.L : ℝ)) ((c.2.1 : ℝ) / (X.L : ℝ)) with hr
  funext i
  have hTs := X.hskew (finProdFinEquiv.symm i).2
  have has : aᴴ = -a := (X.isLie ha).1
  have hadl : ∀ Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      frobInner (X.T (finProdFinEquiv.symm i).2) (matAd (((r : ℝ) : ℂ) • a) Y) =
        r * frobInner (matAd (X.T (finProdFinEquiv.symm i).2) a) Y := by
    intro Y
    have h1 : matAd (((r : ℝ) : ℂ) • a) Y = -(((r : ℝ) : ℂ) • matAd Y a) := by
      unfold matAd; rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]; abel
    have h2 : ∀ Z : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        frobInner (X.T (finProdFinEquiv.symm i).2) (-(((r : ℝ) : ℂ) • Z)) =
          -(r * frobInner (X.T (finProdFinEquiv.symm i).2) Z) := by
      intro Z; unfold frobInner
      rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul,
        Complex.neg_re, Complex.re_ofReal_mul]
    rw [h1, h2, frobInner_matAd_skew_adj _ _ _ hTs has]; ring
  have hcomm : ∀ Y Z : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, frobInner Y Z = frobInner Z Y := by
    intro Y Z; unfold frobInner
    have : (Zᴴ * Y) = (Yᴴ * Z)ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [this, Matrix.trace_conjTranspose]; simp
  simp only [Matrix.mulVec, dotProduct, adMatrix, Matrix.of_apply, Function.comp_apply, Pi.neg_apply,
    anc]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single (finProdFinEquiv.symm i).1]
  · simp only [ite_true]
    have hpars := frobInner_eq_sum_coords_of_mem_span M X.T X.hskew X.horth
      (X.ad_mem (X.T_mem (finProdFinEquiv.symm i).2) ha) hB
    have h3 : frobInner (X.T (finProdFinEquiv.symm i).2) (matAd B a) =
        -frobInner (matAd (X.T (finProdFinEquiv.symm i).2) a) B :=
      frobInner_matAd_skew_adj _ _ _ hTs has
    rw [h3, ← hpars]
    simp only [hadl, ← hr]
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hcomm (matAd (X.T (finProdFinEquiv.symm i).2) a) (X.T b)]; ring
  · intro b _ hb
    exact Finset.sum_eq_zero fun x _ => ite_eq_right (Ne.symm hb)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The derivative formula of `v1.tex:400` along a rotation about the axis `a` with angle `φ`. -/
theorem D_J {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) {B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hB : B ∈ X.lie) (f : Fin 2 → ℝ → ℝ → ℝ) (p : X.Om) :
    X.alg.D (X.dir ha hφ) (X.J B f) p =
      (X.h + 1) * (frobInner a B * X.cornerMean (tbCd X.S φ) f) +
        X.J (matAd B a) (fun μ x y => f μ x y * φ x y) p +
        X.ringErr ha hφ B f p.1 + X.noiseErr ha hφ B f p := by
  have hform := jointDeriv_jointCurrentOfField_eq_named M X.hM X.hβ X.hh X.hR X.hL X.C X.T X.hskew
    X.horth X.hexp X.hsup (X.dir ha hφ).u (X.dir ha hφ).hu (X.dir ha hφ).hbdry (X.dir ha hφ).u_anc
    (X.dir ha hφ).hu_anc_skew (X.dir ha hφ).dSu_anc (X.anc B f)
    (X.anc (matAd B a) (fun μ x y => f μ x y * φ x y)) (X.edge₁ B (f 0)) (X.edge₂ B (f 1)) p
  change jointDeriv M X.C X.h X.T (X.dir ha hφ).u (X.dir ha hφ).hu (X.dir ha hφ).u_anc
    (X.dir ha hφ).dSu_anc (jointCurrentOfField M X.C X.h X.T (X.edge₁ B (f 0)) (X.edge₂ B (f 1))
      (X.anc B f)) p = _
  rw [hform, X.bracket_dir ha hφ B f]
  have hcontact : ((X.L : ℝ) ^ 2)⁻¹ * ∑ c : Fin X.L × Fin X.L,
        dotProduct (((X.dir ha hφ).dSu_anc c) ∘ finProdFinEquiv.symm)
          ((X.anc B f c) ∘ finProdFinEquiv.symm) =
      frobInner a B * X.cornerMean (tbCd X.S φ) f := by
    unfold cornerMean
    rw [mul_left_comm (frobInner a B)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [dotProduct, Function.comp_apply, dir, anc]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← frobInner_eq_sum_coords_of_mem_span M X.T X.hskew X.horth ha hB, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hJ : jointCurrentOfField M X.C X.h X.T
        (X.edge₁ (matAd B a) (fun x y => f 0 x y * tbAv X.S φ 0 x y))
        (X.edge₂ (matAd B a) (fun x y => f 1 x y * tbAv X.S φ 1 x y))
        (X.anc (matAd B a) (fun μ x y => f μ x y * φ x y)) p =
      X.J (matAd B a) (fun μ x y => f μ x y * φ x y) p +
        X.j (matAd B a) (fun μ x y => f μ x y * (tbAv X.S φ μ x y - φ x y)) p.1 := by
    have h1 := X.j_sum (Finset.univ : Finset Bool) (matAd B a) (fun _ => 1)
      (fun b => if b then (fun μ x y => f μ x y * φ x y)
        else (fun μ x y => f μ x y * (tbAv X.S φ μ x y - φ x y))) p.1
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, one_mul] at h1
    have h2 : (fun (μ : Fin 2) (x y : ℝ) => f μ x y * φ x y + f μ x y * (tbAv X.S φ μ x y - φ x y)) =
        fun μ x y => f μ x y * tbAv X.S φ μ x y := by funext μ x y; ring
    rw [h2] at h1
    unfold J jointCurrentOfField
    unfold j at h1 ⊢
    linarith
  have hnoise : jointDerivRNoise M (h := X.h) X.C X.T (X.dir ha hφ).u (X.dir ha hφ).hu
        (X.dir ha hφ).u_anc (X.anc B f) (X.anc (matAd B a) (fun μ x y => f μ x y * φ x y)) p =
      X.noiseErr ha hφ B f p := by
    unfold jointDerivRNoise noiseErr
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only
    rw [X.adMatrix_anc ha hφ hB f c, neg_neg, sub_self, zero_dotProduct, add_zero]
    rfl
  rw [hcontact]
  simp only []
  rw [hJ, hnoise]
  unfold ringErr
  have hd : (X.dir ha hφ).dSu_anc = X.anc a (tbCd X.S φ) := rfl
  rw [hd]; ring

end TBCell

end PCMMassGap
