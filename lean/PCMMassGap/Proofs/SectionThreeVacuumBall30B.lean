-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumData30B
public import PCMMassGap.Proofs.SectionThreeVacuumSquare30B
public import PCMMassGap.Proofs.SectionThreeVacuumAdd30B
public import PCMMassGap.Proofs.SectionThreeExtractList30B
import Mathlib

/-!
# Section 3, the vacuum part: the ball around an anchor, the kinetic energy and the lists on it

* `vac_ball_shape`: the ball is a bulk support of a fixed load.
* `kinBall_exact`, `listBall_exact`: locality, measurability and symmetries.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical
open VacData (ballLoad)

/-! ### 1. The ball -/

/-- Steps of the grid with spacing `8 R` and `17 × 17` points. -/
def gridStep (a b : ℤ × ℤ) : Prop :=
  (|a.1| ≤ 8 ∧ |a.2| ≤ 8) ∧ (|b.1| ≤ 8 ∧ |b.2| ≤ 8) ∧ |a.1 - b.1| + |a.2 - b.2| ≤ 1

lemma gridStep_symm {a b : ℤ × ℤ} (h : gridStep a b) : gridStep b a :=
  ⟨h.2.1, h.1, by rw [abs_sub_comm b.1, abs_sub_comm b.2]; exact h.2.2⟩

lemma grid_reach (n : ℕ) : ∀ a : ℤ × ℤ, |a.1| ≤ 8 → |a.2| ≤ 8 → a.1.natAbs + a.2.natAbs = n →
    Relation.ReflTransGen gridStep a (0, 0) := by
  induction n with
  | zero =>
    intro a _ _ h
    have h1 : a = (0, 0) := Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    rw [h1]
  | succ n ih =>
    intro a h1 h2 h
    rw [abs_le] at h1 h2
    have key : ∀ b : ℤ × ℤ, |b.1| ≤ 8 → |b.2| ≤ 8 → b.1.natAbs + b.2.natAbs = n → |a.1 - b.1| + |a.2 - b.2| ≤ 1 →
        Relation.ReflTransGen gridStep a (0, 0) := fun b h3 h4 h5 h6 =>
      Relation.ReflTransGen.head ⟨⟨abs_le.mpr h1, abs_le.mpr h2⟩, ⟨h3, h4⟩, h6⟩ (ih b h3 h4 h5)
    rcases lt_trichotomy a.1 0 with h3 | h3 | h3
    · refine key (a.1 + 1, a.2) (abs_le.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩) (abs_le.mpr h2)
        (by dsimp only; omega) ?_
      dsimp only; rw [show a.1 - (a.1 + 1) = -1 by ring, sub_self]; norm_num
    · rcases lt_trichotomy a.2 0 with h4 | h4 | h4
      · refine key (a.1, a.2 + 1) (abs_le.mpr h1) (abs_le.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩)
          (by dsimp only; omega) ?_
        dsimp only; rw [show a.2 - (a.2 + 1) = -1 by ring, sub_self]; norm_num
      · omega
      · refine key (a.1, a.2 - 1) (abs_le.mpr h1) (abs_le.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩)
          (by dsimp only; omega) ?_
        dsimp only; rw [show a.2 - (a.2 - 1) = 1 by ring, sub_self]; norm_num
    · refine key (a.1 - 1, a.2) (abs_le.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩) (abs_le.mpr h2)
        (by dsimp only; omega) ?_
      dsimp only; rw [show a.1 - (a.1 - 1) = 1 by ring, sub_self]; norm_num

lemma grid_conn {a b : ℤ × ℤ} (ha : |a.1| ≤ 8 ∧ |a.2| ≤ 8) (hb : |b.1| ≤ 8 ∧ |b.2| ≤ 8) :
    Relation.ReflTransGen gridStep a b := by
  refine (grid_reach _ a ha.1 ha.2 rfl).trans ?_
  have h := grid_reach _ b hb.1 hb.2 rfl
  have hs : Std.Symm gridStep := ⟨fun _ _ => gridStep_symm⟩
  exact (Relation.ReflTransGen.stdSymm (r := gridStep)).symm _ _ h

lemma round_near {R : ℤ} (hR : 0 < R) {x : ℤ} (hx : |x| ≤ 64 * R) :
    ∃ i : ℤ, |i| ≤ 8 ∧ |x - 8 * R * i| ≤ 4 * R := by
  refine ⟨(x + 4 * R) / (8 * R), ?_, ?_⟩
  · rw [abs_le] at hx ⊢
    constructor
    · rw [Int.le_ediv_iff_mul_le (by linarith)]; nlinarith
    · have h1 : (x + 4 * R) / (8 * R) < 9 := by
        rw [Int.ediv_lt_iff_lt_mul (by linarith)]; nlinarith
      omega
  · have h1 := Int.emod_add_mul_ediv (x + 4 * R) (8 * R)
    have h2 := Int.emod_nonneg (x + 4 * R) (show 8 * R ≠ 0 by linarith)
    have h3 := Int.emod_lt_of_pos (x + 4 * R) (show 0 < 8 * R by linarith)
    rw [abs_le]
    constructor <;> linarith

/-- The ball of radius `64 R` has a record of load `17²`. -/
lemma ball_record_64 {R : ℕ} (hR : 1 ≤ R) : LatRecord R (latticeBall (64 * R)) ballLoad := by
  have hR0 : (0 : ℤ) < R := by exact_mod_cast hR
  let f : ℤ × ℤ → LatticeSite := fun a => (8 * R * a.1, 8 * R * a.2)
  let box : Finset (ℤ × ℤ) := Finset.Icc (-8) 8 ×ˢ Finset.Icc (-8) 8
  have hbox : ∀ a : ℤ × ℤ, a ∈ box ↔ |a.1| ≤ 8 ∧ |a.2| ≤ 8 := fun a => by
    simp only [box, Finset.mem_product, Finset.mem_Icc, abs_le]
  refine ⟨box.image f, ?_, fun x hx => ?_, fun u hu v hv => ?_⟩
  · refine Finset.card_image_le.trans (le_of_eq ?_)
    simp [box, ballLoad]
  · rw [Extract.mem_ball] at hx
    unfold Extract.len at hx
    obtain ⟨i, hi, hi'⟩ := round_near hR0 (x := x.1) (by rw [Int.abs_eq_natAbs]; norm_cast; omega)
    obtain ⟨j, hj, hj'⟩ := round_near hR0 (x := x.2) (by rw [Int.abs_eq_natAbs]; norm_cast; omega)
    refine ⟨f (i, j), Finset.mem_image_of_mem _ ((hbox _).mpr ⟨hi, hj⟩), ?_⟩
    push_cast
    change |x.1 - 8 * R * i| + |x.2 - 8 * R * j| ≤ 8 * R
    linarith
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    refine Relation.ReflTransGen.lift f (fun c d hcd => ?_) _ _ (grid_conn ((hbox a).mp ha) ((hbox b).mp hb))
    refine ⟨Finset.mem_image_of_mem _ ((hbox c).mpr hcd.1), Finset.mem_image_of_mem _ ((hbox d).mpr hcd.2.1), ?_⟩
    change |8 * R * c.1 - 8 * R * d.1| + |8 * R * c.2 - 8 * R * d.2| ≤ _
    have h8 : ∀ u v : ℤ, |8 * (R : ℤ) * u - 8 * R * v| = 8 * R * |u - v| := fun u v => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    rw [h8, h8, ← mul_add]
    push_cast
    nlinarith [hcd.2.2]

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : VacData M σ}

lemma vac_ball_square (n : ℕ) (g : Fin 8) : (latticeBall n).image (squareSym g) = latticeBall n :=
  Extract.ball_image_sym n g

lemma vac_ball_shape (hR : 1 ≤ 𝒟.R') : BulkShape 𝒟.R' 𝒟.ball ballLoad :=
  ⟨by unfold ballLoad; norm_num, Extract.zero_mem_ball _, Extract.ball_connected _, ball_record_64 hR⟩

/-! ### 2. Kinetic energy on the ball -/

lemma ballR_subset : latticeBall 𝒟.R' ⊆ 𝒟.ball :=
  Extract.ball_mono (by unfold VacData.ballRad; omega)

lemma mem_ball_sym {n : ℕ} {y : LatticeSite} (hy : y ∈ latticeBall n) (g : Fin 8) :
    squareSym g y ∈ latticeBall n := by
  rw [← vac_ball_square n g]; exact Finset.mem_image_of_mem _ hy

lemma continuous_frobNormSq_vac {N : ℕ} : Continuous fun A : Matrix (Fin N) (Fin N) ℂ => frobNormSq A := by
  unfold frobNormSq frobInner
  exact Complex.continuous_re.comp ((Continuous.matrix_mul (Continuous.matrix_conjTranspose continuous_id)
    continuous_id).matrix_trace)

lemma measurable_of_continuous_cfg {f : (LatticeSite → M.G) → ℝ} (h : Continuous f) : Measurable f :=
  h.measurable

/-- One row of the kinetic energy on the ball. -/
noncomputable def kinRow (𝒟 : VacData M σ) (g : Fin 8) (c : Fin 4) (q : LatticeSite → M.G) :
    Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  ∑ y ∈ latticeBall 𝒟.R', (𝒟.fam.X_ker (𝒟.h + 1) (c, (0, 0)) y : ℂ) •
    (M.ρ (q (squareSym g y)) - M.ρ (q (0, 0)))

lemma kinBall_eq (𝒟 : VacData M σ) (q : LatticeSite → M.G) :
    𝒟.kinBall q = (1 / 16 : ℝ) * ∑ g : Fin 8, ∑ c : Fin 4, frobNormSq (kinRow 𝒟 g c q) := rfl

lemma kinRow_local (g : Fin 8) (c : Fin 4) {q q' : LatticeSite → M.G} (h : ∀ x ∈ 𝒟.ball, q x = q' x) :
    kinRow 𝒟 g c q = kinRow 𝒟 g c q' := by
  unfold kinRow
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [h _ (ballR_subset (mem_ball_sym hy g)), h (0, 0) (Extract.zero_mem_ball _)]

lemma continuous_kinRow (g : Fin 8) (c : Fin 4) : Continuous (kinRow (M := M) 𝒟 g c) := by
  unfold kinRow
  refine continuous_finsetSum _ fun y _ => (continuous_const_smul _).comp ?_
  have h1 : ∀ x : LatticeSite, Continuous fun q : LatticeSite → M.G => M.ρ (q x) := fun x =>
    M.ρ_continuous.comp (continuous_apply x)
  exact (h1 (squareSym g y)).sub (h1 (0, 0))

lemma frobNormSq_unitary {N : ℕ} (U A W : Matrix (Fin N) (Fin N) ℂ) (hU : Uᴴ * U = 1) (hW : W * Wᴴ = 1) :
    frobNormSq (U * A * W) = frobNormSq A := by
  unfold frobNormSq frobInner
  congr 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc (Wᴴ * (Aᴴ * Uᴴ) * (U * A * W)).trace = (Wᴴ * (Aᴴ * (Uᴴ * U) * A * W)).trace := by simp only [mul_assoc]
    _ = (Aᴴ * A * (W * Wᴴ)).trace := by rw [hU, mul_one, Matrix.trace_mul_comm]; simp only [mul_assoc]
    _ = (Aᴴ * A).trace := by rw [hW, mul_one]

lemma kinRow_spin (g : Fin 8) (c : Fin 4) (u v : M.G) (q : LatticeSite → M.G) :
    kinRow 𝒟 g c (fun x => u * q x * v) = M.ρ u * kinRow 𝒟 g c q * M.ρ v := by
  unfold kinRow
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
  simp only [map_mul]

lemma kinRow_square (s g : Fin 8) (c : Fin 4) (q : LatticeSite → M.G) :
    kinRow 𝒟 g c (fun x => q (squareSym s x)) = kinRow 𝒟 (vac_mul s g) c q := by
  unfold kinRow
  simp only [vac_sym_zero, vac_sym_mul]

/-- Locality, measurability and symmetries of `kinBall`. -/
theorem kinBall_exact (𝒟 : VacData M σ) : DependsOnSites 𝒟.ball 𝒟.kinBall ∧ Measurable 𝒟.kinBall ∧
    (∀ (u v : M.G) q, 𝒟.kinBall (fun x => u * q x * v) = 𝒟.kinBall q) ∧
    ∀ (g : Fin 8) q, 𝒟.kinBall (fun x => q (squareSym g x)) = 𝒟.kinBall q := by
  refine ⟨fun q q' h => ?_, measurable_of_continuous_cfg ?_, fun u v q => ?_, fun s q => ?_⟩
  · rw [kinBall_eq, kinBall_eq]
    simp only [fun g c => kinRow_local (𝒟 := 𝒟) g c h]
  · refine Continuous.congr (f := fun q => (1 / 16 : ℝ) * ∑ g : Fin 8, ∑ c : Fin 4, frobNormSq (kinRow 𝒟 g c q))
      ?_ fun q => (kinBall_eq 𝒟 q).symm
    exact continuous_const.mul (continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun c _ =>
      continuous_frobNormSq_vac.comp (continuous_kinRow g c))
  · rw [kinBall_eq, kinBall_eq]
    simp only [kinRow_spin, frobNormSq_unitary _ _ _ (M.ρ_unitary u) (rho_mul_conjTranspose M v)]
  · rw [kinBall_eq, kinBall_eq]
    have h1 := (vac_mulEquiv s).sum_comp fun k => ∑ c : Fin 4, frobNormSq (kinRow 𝒟 k c q)
    simp only [vac_mulEquiv_apply] at h1
    simp only [kinRow_square, h1]

/-! ### 3. Lists on the ball -/

/-- Locality, measurability and symmetries of the lists with a mask of finite range. -/
theorem listsAt_exact {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T)
    {P : CanonLists M σ} (hP : P.IsInvariant T) {R : ℕ} (hR : 1 ≤ R) (b : ℝ)
    {mask : (LatticeSite → M.G) → ℝ → Prop} (hm : Extract.GoodMask M R mask) :
    DependsOnSites (latticeBall (8 * R)) (fun q => listsAt T P b (mask q) q) ∧
    Measurable (fun q => listsAt T P b (mask q) q) ∧
    (∀ (u v : M.G) q, listsAt T P b (mask fun x => u * q x * v) (fun x => u * q x * v) = listsAt T P b (mask q) q) ∧
    ∀ (g : Fin 8) q, listsAt T P b (mask fun x => q (squareSym g x)) (fun x => q (squareSym g x)) =
      listsAt T P b (mask q) q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hP
  refine ⟨fun q q' h => ?_, ?_, fun u v q => ?_, fun s q => ?_⟩
  · have hc : ∀ {n : ℕ} (c : ColorList M n σ), evalColor T c (mask q) q = evalColor T c (mask q') q' := fun c =>
      Extract.evalColor_local hm c q q' h
    have hq : ∀ c : FullQuadCoeffSpace σ, evalQuad T c (mask q) q = evalQuad T c (mask q') q' := fun c =>
      Extract.evalQuad_local hR hm c q q' h
    simp only [listsAt, hc, hq]
  · have hc : ∀ {n : ℕ} (c : ColorList M n σ), Measurable fun q => evalColor T c (mask q) q :=
      fun c => Extract.evalColor_meas hm c
    have hq : ∀ c : FullQuadCoeffSpace σ, Measurable fun q => evalQuad T c (mask q) q :=
      fun c => Extract.evalQuad_meas hm c
    exact ((((((hc _).const_mul _).add (hq _)).add ((hc _).const_mul _)).add (hc _)).add
      ((hc _).const_mul _)).add (hc _) |>.add ((hq _).const_mul _)
  · have hc : ∀ {n : ℕ} {c : ColorList M n σ}, c.IsInvariant T →
        evalColor T c (mask fun x => u * q x * v) (fun x => u * q x * v) = evalColor T c (mask q) q :=
      fun hc => Extract.evalColor_spin' hT hm hc u v q
    have hq : ∀ c : FullQuadCoeffSpace σ, evalQuad T c (mask fun x => u * q x * v) (fun x => u * q x * v) =
        evalQuad T c (mask q) q := fun c => Extract.evalQuad_spin' hT hm c u v q
    simp only [listsAt, hc h1, hc h2, hc h3, hc h4, hc h5, hq]
  · have hc : ∀ {n : ℕ} {c : ColorList M n σ}, c.IsInvariant T →
        evalColor T c (mask fun x => q (squareSym s x)) (fun x => q (squareSym s x)) = evalColor T c (mask q) q :=
      fun hc => Extract.evalColor_sym' hm hc q s
    have hq : ∀ c : FullQuadCoeffSpace σ, evalQuad T c (mask fun x => q (squareSym s x))
        (fun x => q (squareSym s x)) = evalQuad T c (mask q) q := fun c => Extract.evalQuad_sym' hm c q s
    simp only [listsAt, hc h1, hc h2, hc h3, hc h4, hc h5, hq]

lemma ball8_subset : latticeBall (8 * 𝒟.R') ⊆ 𝒟.ball := Extract.ball_mono (by unfold VacData.ballRad; omega)

/-- Locality, measurability and symmetries of `listBall`. -/
theorem listBall_exact (𝒟 : VacData M σ) (hT : IsLieFrame M 𝒟.T) (hl : 𝒟.lists'.IsInvariant 𝒟.T)
    (hR : 1 ≤ 𝒟.R') : DependsOnSites 𝒟.ball 𝒟.listBall ∧ Measurable 𝒟.listBall ∧
    (∀ (u v : M.G) q, 𝒟.listBall (fun x => u * q x * v) = 𝒟.listBall q) ∧
    ∀ (g : Fin 8) q, 𝒟.listBall (fun x => q (squareSym g x)) = 𝒟.listBall q := by
  obtain ⟨h1, h2, h3, h4⟩ := listsAt_exact hT hl hR 𝒟.b' (Extract.goodMask_const (M := M) 𝒟.R')
  exact ⟨fun q q' h => h1 q q' fun x hx => h x (ball8_subset hx), h2, h3, h4⟩

end PCMMassGap
