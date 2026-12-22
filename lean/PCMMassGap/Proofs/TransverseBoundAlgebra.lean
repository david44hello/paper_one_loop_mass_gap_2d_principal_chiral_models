-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.OrderedScoreDerivations

/-!
# Integration by parts for a finite family of rotations

For a family of directions `u i` and observables `Y i` put `D = ∑ᵢ (Z(uᵢ) Yᵢ - D_{uᵢ} Yᵢ)`. Then
`E F D = ∑ᵢ E (D_{uᵢ} F) Yᵢ`, and the second moment of `D` is the sum of the Hessian term, the
crossed term and a commutator term (TeX lines 324 to 350, Liu (6.7)). The commutator term is kept,
because the vector fields commute only up to the derivative of the noise covariance.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open MeasureTheory

namespace ScoreDerivAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Dir : Type*}
  (A : ScoreDerivAlgebra Ω P Dir)

lemma smooth_zero : A.Smooth (fun _ => 0) := A.smooth_const 0

lemma smooth_sum {ι : Type*} (s : Finset ι) {F : ι → Ω → ℝ} (hF : ∀ i ∈ s, A.Smooth (F i)) :
    A.Smooth (fun ω => ∑ i ∈ s, F i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using A.smooth_const 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact A.smooth_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma smooth_smul (r : ℝ) {F : Ω → ℝ} (hF : A.Smooth F) : A.Smooth (fun ω => r * F ω) :=
  A.smooth_mul (A.smooth_const r) hF

lemma D_sum (u : Dir) {ι : Type*} (s : Finset ι) {F : ι → Ω → ℝ} (hF : ∀ i ∈ s, A.Smooth (F i))
    (ω : Ω) : A.D u (fun ω => ∑ i ∈ s, F i ω) ω = ∑ i ∈ s, A.D u (F i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using A.D_const u 0 ω
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [A.D_add u (hF a (Finset.mem_insert_self a s))
      (A.smooth_sum s fun i hi => hF i (Finset.mem_insert_of_mem hi)) ω,
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

lemma integral_sum' {ι : Type*} (s : Finset ι) {F : ι → Ω → ℝ} (hF : ∀ i ∈ s, A.Smooth (F i)) :
    ∫ ω, ∑ i ∈ s, F i ω ∂P = ∑ i ∈ s, ∫ ω, F i ω ∂P :=
  integral_finsetSum s fun i hi => A.smooth_integrable (hF i hi)

/-- The adjoint of one rotation, `Z(u) Y - D_u Y`. -/
def adj (u : Dir) (Y : Ω → ℝ) (ω : Ω) : ℝ := A.Z u ω * Y ω - A.D u Y ω

lemma smooth_adj (u : Dir) {Y : Ω → ℝ} (hY : A.Smooth Y) : A.Smooth (A.adj u Y) :=
  A.smooth_sub (A.smooth_mul (A.smooth_Z u) hY) (A.smooth_D u hY)

/-- `E F (Z(u) Y - D_u Y) = E (D_u F) Y`. -/
lemma integral_mul_adj (u : Dir) {F Y : Ω → ℝ} (hF : A.Smooth F) (hY : A.Smooth Y) :
    ∫ ω, F ω * A.adj u Y ω ∂P = ∫ ω, A.D u F ω * Y ω ∂P := by
  have hFY := A.smooth_mul hF hY
  have h1 := A.ibp u hFY
  have hi1 : Integrable (fun ω => A.Z u ω * (F ω * Y ω)) P :=
    A.smooth_integrable (A.smooth_mul (A.smooth_Z u) hFY)
  have hi2 : Integrable (fun ω => F ω * A.D u Y ω) P :=
    A.smooth_integrable (A.smooth_mul hF (A.smooth_D u hY))
  have hi3 : Integrable (A.D u fun ω => F ω * Y ω) P := A.smooth_integrable (A.smooth_D u hFY)
  have e1 : (fun ω => F ω * A.adj u Y ω) =
      fun ω => A.Z u ω * (F ω * Y ω) - F ω * A.D u Y ω := by
    funext ω; unfold adj; ring
  have e2 : (fun ω => A.D u F ω * Y ω) =
      fun ω => A.D u (fun ω => F ω * Y ω) ω - F ω * A.D u Y ω := by
    funext ω; rw [A.D_mul u hF hY ω]; ring
  rw [e1, e2, integral_sub hi1 hi2, integral_sub hi3 hi2, h1]

/-- `E F D = ∑ᵢ E (D_{uᵢ} F) Yᵢ`. -/
lemma integral_mul_sum_adj {ι : Type*} [Fintype ι] (u : ι → Dir) {Y : ι → Ω → ℝ}
    (hY : ∀ i, A.Smooth (Y i)) {F : Ω → ℝ} (hF : A.Smooth F) :
    ∫ ω, F ω * ∑ i, A.adj (u i) (Y i) ω ∂P = ∑ i, ∫ ω, A.D (u i) F ω * Y i ω ∂P := by
  simp_rw [Finset.mul_sum]
  rw [A.integral_sum' Finset.univ fun i _ => A.smooth_mul hF (A.smooth_adj (u i) (hY i))]
  exact Finset.sum_congr rfl fun i _ => A.integral_mul_adj (u i) hF (hY i)

/-- The second moment of `D`: Hessian term, crossed term and commutator term. -/
theorem integral_sum_adj_sq {ι : Type*} [Fintype ι] (u : ι → Dir) {Y : ι → Ω → ℝ}
    (hY : ∀ i, A.Smooth (Y i)) :
    ∫ ω, (∑ i, A.adj (u i) (Y i) ω) ^ 2 ∂P =
      ∑ l, ∑ i, ((∫ ω, Y l ω * A.D (u l) (A.Z (u i)) ω * Y i ω ∂P) +
        (∫ ω, A.D (u i) (Y l) ω * A.D (u l) (Y i) ω ∂P) +
        ∫ ω, Y l ω * (A.D (u i) (A.D (u l) (Y i)) ω - A.D (u l) (A.D (u i) (Y i)) ω) ∂P) := by
  have hZ := fun i => A.smooth_Z (u i)
  have hD := fun l i => A.smooth_D (u l) (hY i)
  have hadj := fun i => A.smooth_adj (u i) (hY i)
  have hS : A.Smooth (fun ω => ∑ i, A.adj (u i) (Y i) ω) := A.smooth_sum Finset.univ fun i _ => hadj i
  have h1 : ∫ ω, (∑ i, A.adj (u i) (Y i) ω) ^ 2 ∂P =
      ∑ l, ∫ ω, A.D (u l) (fun ω => ∑ i, A.adj (u i) (Y i) ω) ω * Y l ω ∂P := by
    rw [← A.integral_mul_sum_adj u hY hS]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
  rw [h1]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h2 : ∀ ω, A.D (u l) (fun ω => ∑ i, A.adj (u i) (Y i) ω) ω * Y l ω =
      ∑ i, (A.D (u l) (A.adj (u i) (Y i)) ω * Y l ω) := fun ω => by
    rw [A.D_sum (u l) Finset.univ (fun i _ => hadj i) ω, Finset.sum_mul]
  simp_rw [h2]
  rw [A.integral_sum' Finset.univ fun i _ => A.smooth_mul (A.smooth_D (u l) (hadj i)) (hY l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- expand the derivative of one adjoint
  have h3 : ∀ ω, A.D (u l) (A.adj (u i) (Y i)) ω * Y l ω =
      Y l ω * A.D (u l) (A.Z (u i)) ω * Y i ω +
        (A.Z (u i) ω * (Y l ω * A.D (u l) (Y i) ω) - Y l ω * A.D (u l) (A.D (u i) (Y i)) ω) := by
    intro ω
    have e1 : A.D (u l) (A.adj (u i) (Y i)) ω =
        A.D (u l) (fun ω => A.Z (u i) ω * Y i ω) ω - A.D (u l) (A.D (u i) (Y i)) ω :=
      A.D_sub (u l) (A.smooth_mul (hZ i) (hY i)) (hD i i) ω
    rw [e1, A.D_mul (u l) (hZ i) (hY i) ω]; ring
  simp_rw [h3]
  have s1 : A.Smooth (fun ω => Y l ω * A.D (u l) (A.Z (u i)) ω * Y i ω) :=
    A.smooth_mul (A.smooth_mul (hY l) (A.smooth_D (u l) (hZ i))) (hY i)
  have sYD : A.Smooth (fun ω => Y l ω * A.D (u l) (Y i) ω) := A.smooth_mul (hY l) (hD l i)
  have s2 : A.Smooth (fun ω => A.Z (u i) ω * (Y l ω * A.D (u l) (Y i) ω)) := A.smooth_mul (hZ i) sYD
  have s3 : A.Smooth (fun ω => Y l ω * A.D (u l) (A.D (u i) (Y i)) ω) :=
    A.smooth_mul (hY l) (A.smooth_D (u l) (hD i i))
  have s4 : A.Smooth (fun ω => A.D (u i) (Y l) ω * A.D (u l) (Y i) ω) :=
    A.smooth_mul (hD i l) (hD l i)
  have s5 : A.Smooth (fun ω => Y l ω * A.D (u i) (A.D (u l) (Y i)) ω) :=
    A.smooth_mul (hY l) (A.smooth_D (u i) (hD l i))
  rw [integral_add (A.smooth_integrable s1) (A.smooth_integrable (A.smooth_sub s2 s3)),
    integral_sub (A.smooth_integrable s2) (A.smooth_integrable s3), ← A.ibp (u i) sYD]
  have h4 : ∀ ω, A.D (u i) (fun ω => Y l ω * A.D (u l) (Y i) ω) ω =
      A.D (u i) (Y l) ω * A.D (u l) (Y i) ω + Y l ω * A.D (u i) (A.D (u l) (Y i)) ω := fun ω =>
    A.D_mul (u i) (hY l) (hD l i) ω
  simp_rw [h4, mul_sub]
  rw [integral_add (A.smooth_integrable s4) (A.smooth_integrable s5),
    integral_sub (A.smooth_integrable s5) (A.smooth_integrable s3)]
  ring

end ScoreDerivAlgebra

end PCMMassGap
