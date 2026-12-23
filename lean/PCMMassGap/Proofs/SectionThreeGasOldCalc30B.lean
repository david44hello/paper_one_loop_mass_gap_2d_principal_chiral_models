-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeC8Curve30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsAlong30B
import Mathlib

/-!
# Section 3, the gas of one step: eight derivatives with one common bound

* `OldSm h x S`: the function `h` is eight times differentiable at `x`, and all derivatives through order eight,
  the value included, are at most `S`.
* Rules: sums, linear and bilinear maps, finite products of spaces.
* `old_sm_lin`, `old_sm_quad`: composition with a fixed smooth function that vanishes at `0` to first or to second
  order. The bound is `C S` or `C S²`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators ContDiff Topology
open Classical

/-- `h` is eight times differentiable at `x`, and all derivatives through order eight are at most `S`. -/
def OldSm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : E → F) (x : E) (S : ℝ) : Prop :=
  ContDiffAt ℝ 8 h x ∧ ∀ i : ℕ, i ≤ 8 → ‖iteratedFDeriv ℝ i h x‖ ≤ S

section Rules

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {h h' : E → F} {x : E} {S S' : ℝ}

lemma old_cast {i : ℕ} (hi : i ≤ 8) : ((i : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hi

lemma OldSm.nonneg (hh : OldSm h x S) : 0 ≤ S := (norm_nonneg _).trans (hh.2 0 (Nat.zero_le _))

lemma OldSm.norm_le (hh : OldSm h x S) : ‖h x‖ ≤ S := by
  have := hh.2 0 (Nat.zero_le _)
  rwa [norm_iteratedFDeriv_zero] at this

lemma OldSm.mono (hh : OldSm h x S) (hS : S ≤ S') : OldSm h x S' := ⟨hh.1, fun i hi => (hh.2 i hi).trans hS⟩

lemma OldSm.congr (hh : OldSm h x S) (he : h' =ᶠ[𝓝 x] h) : OldSm h' x S :=
  ⟨hh.1.congr_of_eventuallyEq he, fun i hi => by
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]; exact hh.2 i hi⟩

lemma old_sm_const (c : F) : OldSm (fun _ : E => c) x ‖c‖ := by
  refine ⟨contDiffAt_const, fun i _ => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne hi.ne']; simp

lemma OldSm.add (hh : OldSm h x S) (hh' : OldSm h' x S') : OldSm (fun y => h y + h' y) x (S + S') := by
  refine ⟨hh.1.add hh'.1, fun i hi => ?_⟩
  have h1 := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := i) (hh.1.of_le (old_cast hi)) (hh'.1.of_le (old_cast hi))
  change ‖iteratedFDeriv ℝ i (h + h') x‖ ≤ _
  rw [h1]
  exact (norm_add_le _ _).trans (add_le_add (hh.2 i hi) (hh'.2 i hi))

lemma OldSm.clm (hh : OldSm h x S) (A : F →L[ℝ] G) : OldSm (fun y => A (h y)) x (‖A‖ * S) := by
  refine ⟨A.contDiff.contDiffAt.comp x hh.1, fun i hi => ?_⟩
  change ‖iteratedFDeriv ℝ i (A ∘ h) x‖ ≤ _
  exact (A.norm_iteratedFDeriv_comp_left hh.1 (old_cast hi)).trans
    (mul_le_mul_of_nonneg_left (hh.2 i hi) (norm_nonneg _))

lemma OldSm.smul (hh : OldSm h x S) (c : ℝ) : OldSm (fun y => c • h y) x (|c| * S) := by
  refine ⟨contDiffAt_const.smul hh.1, fun i hi => ?_⟩
  have h1 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := i) (a := c) (x := x) (hh.1.of_le (old_cast hi))
  change ‖iteratedFDeriv ℝ i (c • h) x‖ ≤ _
  rw [h1, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hh.2 i hi) (abs_nonneg _)

lemma OldSm.neg (hh : OldSm h x S) : OldSm (fun y => -h y) x S := by
  have h1 := hh.smul (-1)
  simp only [neg_smul, one_smul, abs_neg, abs_one, one_mul] at h1
  exact h1

lemma OldSm.sub (hh : OldSm h x S) (hh' : OldSm h' x S') : OldSm (fun y => h y - h' y) x (S + S') := by
  simp only [sub_eq_add_neg]
  exact hh.add hh'.neg

lemma old_sm_sum {ι : Type*} (s : Finset ι) {f : ι → E → F} {k : ι → ℝ} (hf : ∀ j ∈ s, OldSm (f j) x (k j)) :
    OldSm (fun y => ∑ j ∈ s, f j y) x (∑ j ∈ s, k j) := by
  induction s using Finset.induction_on with
  | empty => simpa using old_sm_const (E := E) (x := x) (0 : F)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- A family of functions into a finite product, with one common bound. -/
lemma old_sm_pi {ι : Type*} [Fintype ι] {F' : ι → Type*} [∀ j, NormedAddCommGroup (F' j)]
    [∀ j, NormedSpace ℝ (F' j)] {f : E → ∀ j, F' j} (hS : 0 ≤ S) (hf : ∀ j, OldSm (fun y => f y j) x S) :
    OldSm f x S := by
  have hc : ContDiffAt ℝ 8 f x := contDiffAt_pi.mpr fun j => (hf j).1
  refine ⟨hc, fun i hi => ContinuousMultilinearMap.opNorm_le_bound hS fun m => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hS (Finset.prod_nonneg fun _ _ => norm_nonneg _))).mpr fun j => ?_
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := F') j).iteratedFDeriv_comp_left hc (old_cast hi)
  have h2 : (iteratedFDeriv ℝ i f x m) j = iteratedFDeriv ℝ i (fun y => f y j) x m :=
    (congrFun (congrArg DFunLike.coe h1) m).symm
  rw [h2]
  exact (ContinuousMultilinearMap.le_opNorm _ m).trans
    (mul_le_mul_of_nonneg_right ((hf j).2 i hi) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

lemma OldSm.prodMk {f : E → F} {g : E → G} (hf : OldSm f x S) (hg : OldSm g x S) :
    OldSm (fun y => (f y, g y)) x S :=
  ⟨hf.1.prodMk hg.1, fun i hi => by
    have hc := hf.1.prodMk hg.1
    refine ContinuousMultilinearMap.opNorm_le_bound hf.nonneg fun m => ?_
    have h1 := (ContinuousLinearMap.fst ℝ F G).iteratedFDeriv_comp_left hc (old_cast hi)
    have h2 := (ContinuousLinearMap.snd ℝ F G).iteratedFDeriv_comp_left hc (old_cast hi)
    have h3 : (iteratedFDeriv ℝ i (fun y => (f y, g y)) x m).1 = iteratedFDeriv ℝ i f x m :=
      (congrFun (congrArg DFunLike.coe h1) m).symm
    have h4 : (iteratedFDeriv ℝ i (fun y => (f y, g y)) x m).2 = iteratedFDeriv ℝ i g x m :=
      (congrFun (congrArg DFunLike.coe h2) m).symm
    have hP : 0 ≤ ∏ j, ‖m j‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    rw [Prod.norm_def, h3, h4]
    exact max_le ((ContinuousMultilinearMap.le_opNorm _ m).trans (mul_le_mul_of_nonneg_right (hf.2 i hi) hP))
      ((ContinuousMultilinearMap.le_opNorm _ m).trans (mul_le_mul_of_nonneg_right (hg.2 i hi) hP))⟩

/-- Product rule for a bilinear map. -/
lemma OldSm.bilin (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} (hf : OldSm f x S) (hg : OldSm g x S') :
    OldSm (fun y => B (f y) (g y)) x (‖B‖ * (2 ^ 8 * (S * S'))) := by
  obtain ⟨U, hUo, hU0, hU⟩ := exists_isOpen_contDiffOn hf.1
  obtain ⟨W, hWo, hW0, hW⟩ := exists_isOpen_contDiffOn hg.1
  have hVo : IsOpen (U ∩ W) := hUo.inter hWo
  have hV0 : x ∈ U ∩ W := ⟨hU0, hW0⟩
  refine ⟨B.isBoundedBilinearMap.contDiff.contDiffAt.comp x (hf.1.prodMk hg.1), fun i hi => ?_⟩
  have h1 := B.norm_iteratedFDerivWithin_le_of_bilinear (n := i) (N := 8) (hU.mono Set.inter_subset_left)
    (hW.mono Set.inter_subset_right) hVo.uniqueDiffOn hV0 (old_cast hi)
  rw [iteratedFDerivWithin_of_isOpen i hVo hV0] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg B))
  have hSS : 0 ≤ S * S' := mul_nonneg hf.nonneg hg.nonneg
  calc _ ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (S * S') := Finset.sum_le_sum fun k hk => by
        have hk' : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [iteratedFDerivWithin_of_isOpen k hVo hV0, iteratedFDerivWithin_of_isOpen (i - k) hVo hV0, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hf.2 k (hk'.trans hi)) (hg.2 _ ((Nat.sub_le _ _).trans hi))
          (norm_nonneg _) hf.nonneg) (Nat.cast_nonneg _)
    _ = 2 ^ i * (S * S') := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose i
    _ ≤ 2 ^ 8 * (S * S') := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hSS

/-- An affine function of the parameters. -/
lemma old_sm_affine {r : ℕ} (hr : r ≤ 8) (c : F) (ℓ : Fin r → F) {u : ℝ} (hc : ‖c‖ ≤ u) (hℓ : ∀ i, ‖ℓ i‖ ≤ u) :
    OldSm (fun θ : Fin r → ℝ => c + ∑ i, θ i • ℓ i) 0 (9 * u) := by
  have hu : 0 ≤ u := (norm_nonneg _).trans hc
  let J : (Fin r → ℝ) →L[ℝ] F := ∑ i : Fin r,
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i : (Fin r → ℝ) →L[ℝ] ℝ)).smulRight (ℓ i)
  have hJ : ∀ θ, J θ = ∑ i, θ i • ℓ i := fun θ => by simp [J]
  have hJn : ‖J‖ ≤ 8 * u := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun θ => ?_
    rw [hJ]
    calc ‖∑ i, θ i • ℓ i‖ ≤ ∑ _i : Fin r, ‖θ‖ * u := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
            rw [norm_smul]; exact mul_le_mul (norm_le_pi_norm θ i) (hℓ i) (norm_nonneg _) (norm_nonneg _))
      _ = r * (‖θ‖ * u) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 8 * (‖θ‖ * u) := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
      _ = 8 * u * ‖θ‖ := by ring
  have hid : OldSm (fun θ : Fin r → ℝ => J θ) 0 (8 * u) := by
    refine ⟨J.contDiff.contDiffAt, fun i _ => ?_⟩
    rcases Nat.lt_trichotomy i 1 with h | h | h
    · obtain rfl : i = 0 := by omega
      rw [norm_iteratedFDeriv_zero, map_zero, norm_zero]; positivity
    · subst h
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
      change ‖fderiv ℝ J 0‖ ≤ _
      rw [J.fderiv]; exact hJn
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
      rw [← norm_iteratedFDeriv_fderiv]
      have h2 : fderiv ℝ (fun θ => J θ) = fun _ => J := by funext y; exact J.fderiv
      rw [h2, iteratedFDeriv_const_of_ne (by omega)]
      simp only [Pi.zero_apply, norm_zero]; positivity
  have h3 := (old_sm_const (E := Fin r → ℝ) (x := 0) c).add hid
  simp only [hJ] at h3
  exact h3.mono (by linarith)

end Rules

/-! ### Composition with a fixed smooth function -/

section Comp

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Composition at one point. The function `Ψ` is scaled by `S`, so its derivative of order `j` brings `S ^ j`. -/
lemma old_sm_comp_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ψ : F → G} {h : E → F} {x : E}
    {S K : ℝ} (hS : 0 < S) (hh : OldSm h x S) (hΨ : ContDiffAt ℝ 8 Ψ (h x))
    (hK : ∀ j : ℕ, j ≤ 8 → S ^ j * ‖iteratedFDeriv ℝ j Ψ (h x)‖ ≤ K) :
    OldSm (fun y => Ψ (h y)) x ((8 : ℕ).factorial * K) := by
  have hK0 : 0 ≤ K := le_trans (by positivity) (hK 0 (Nat.zero_le _))
  let A : F →L[ℝ] F := S • ContinuousLinearMap.id ℝ F
  have hA : ∀ y, A y = S • y := fun y => rfl
  have hAn : ‖A‖ ≤ S := by
    refine ContinuousLinearMap.opNorm_le_bound _ hS.le fun y => ?_
    rw [hA, norm_smul, Real.norm_of_nonneg hS.le]
  have hk := hh.smul S⁻¹
  have hAk : ∀ y, A (S⁻¹ • h y) = h y := fun y => by rw [hA, smul_smul, mul_inv_cancel₀ hS.ne', one_smul]
  have hΨ' : ContDiffAt ℝ 8 Ψ (A (S⁻¹ • h x)) := by rw [hAk]; exact hΨ
  have hcomp : (fun y => Ψ (h y)) = (Ψ ∘ A) ∘ fun y => S⁻¹ • h y := by
    funext y; simp only [Function.comp, hAk]
  have h1 : ContDiffAt ℝ 8 (Ψ ∘ A) (S⁻¹ • h x) := hΨ'.comp _ A.contDiff.contDiffAt
  rw [hcomp]
  refine ⟨h1.comp x hk.1, fun i hi => ?_⟩
  have h2 := norm_iteratedFDeriv_comp_le_at (g := Ψ ∘ A) (u := fun y => S⁻¹ • h y) h1 hk.1 hi (C := K) (D := 1)
    (fun j hj => by
      refine (spin_comp_linear A hΨ' (hj.trans hi)).trans ?_
      rw [hAk, mul_comm]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hAn j) (norm_nonneg _)).trans
        (hK j (hj.trans hi)))
    (fun j _ hj => by
      refine (hk.2 j (hj.trans hi)).trans (le_of_eq ?_)
      rw [abs_of_pos (inv_pos.mpr hS), inv_mul_cancel₀ hS.ne', one_pow])
  refine h2.trans ?_
  rw [one_pow, mul_one]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hK0

variable [FiniteDimensional ℝ F]

/-- Near `0` the derivatives of a smooth function are bounded. -/
lemma old_sm_bound {Ψ : F → G} {r : ℝ} (hr : 0 < r) (hΨ : ContDiffOn ℝ 8 Ψ (Metric.ball 0 r)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j : ℕ, j ≤ 8 → ∀ a ∈ Metric.closedBall (0 : F) (r / 2), ‖iteratedFDeriv ℝ j Ψ a‖ ≤ B := by
  have hin : Metric.closedBall (0 : F) (r / 2) ⊆ Metric.ball 0 r := Metric.closedBall_subset_ball (by linarith)
  have hbd : ∀ j : ℕ, ∃ B : ℝ, j ≤ 8 → ∀ a ∈ Metric.closedBall (0 : F) (r / 2), ‖iteratedFDeriv ℝ j Ψ a‖ ≤ B := by
    intro j
    by_cases hj : j ≤ 8
    · have h1 := (hΨ.continuousOn_iteratedFDerivWithin (old_cast hj) Metric.isOpen_ball.uniqueDiffOn).mono hin
      obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : F) (r / 2)).exists_bound_of_continuousOn h1
      refine ⟨B, fun _ a ha => ?_⟩
      rw [← iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball (hin ha)]
      exact hB a ha
    · exact ⟨0, fun h => absurd h hj⟩
  choose B hB using hbd
  refine ⟨1 + ∑ j ∈ Finset.range 9, |B j|, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    fun j hj a ha => (hB j hj a ha).trans ?_⟩
  have h1 := Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (by omega : j < 9))
  have h2 := le_abs_self (B j)
  linarith

lemma old_sm_value {Ψ : F → G} {r B : ℝ} (hr : 0 < r) (hΨ : ContDiffOn ℝ 8 Ψ (Metric.ball 0 r)) (h0 : Ψ 0 = 0)
    (hB : ∀ a ∈ Metric.closedBall (0 : F) (r / 2), ‖iteratedFDeriv ℝ 1 Ψ a‖ ≤ B) {a : F}
    (ha : ‖a‖ ≤ r / 2) : ‖Ψ a‖ ≤ B * ‖a‖ := by
  have hin : Metric.closedBall (0 : F) (r / 2) ⊆ Metric.ball 0 r := Metric.closedBall_subset_ball (by linarith)
  have h1 := (convex_closedBall (0 : F) (r / 2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Ψ) (C := B)
    (fun y hy => ((hΨ.contDiffAt (Metric.isOpen_ball.mem_nhds (hin hy))).differentiableAt (by norm_num)))
    (fun y hy => by
      have h2 := hB y hy
      rwa [show (1 : ℕ) = 0 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h2)
    (Metric.mem_closedBall_self (by positivity)) (mem_closedBall_zero_iff.mpr ha)
  rwa [h0, sub_zero, sub_zero] at h1

/-- **Composition with a function that vanishes at `0`.** -/
theorem old_sm_lin {Ψ : F → G} {r : ℝ} (hr : 0 < r) (hΨ : ContDiffOn ℝ 8 Ψ (Metric.ball 0 r)) (h0 : Ψ 0 = 0) :
    ∃ C ρ : ℝ, 1 ≤ C ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ r / 2 ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : E → F)
      (x : E) (S : ℝ), 0 < S → S ≤ ρ → OldSm h x S → OldSm (fun y => Ψ (h y)) x (C * S) := by
  obtain ⟨B, hB1, hB⟩ := old_sm_bound hr hΨ
  have h81 : (1 : ℝ) ≤ (8 : ℕ).factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 8)
  refine ⟨(8 : ℕ).factorial * B, min 1 (r / 2), one_le_mul_of_one_le_of_one_le h81 hB1, by positivity,
    min_le_left _ _, min_le_right _ _, ?_⟩
  intro E _ _ h x S hS hSρ hh
  have hS1 : S ≤ 1 := hSρ.trans (min_le_left _ _)
  have hx : ‖h x‖ ≤ r / 2 := hh.norm_le.trans (hSρ.trans (min_le_right _ _))
  have hmem : h x ∈ Metric.closedBall (0 : F) (r / 2) := mem_closedBall_zero_iff.mpr hx
  have h1 : ContDiffAt ℝ 8 Ψ (h x) :=
    hΨ.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by linarith) hmem))
  have h2 := old_sm_comp_scaled (K := B * S) hS hh h1 fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
      exact (old_sm_value hr hΨ h0 (hB 1 (by norm_num)) hx).trans
        (mul_le_mul_of_nonneg_left hh.norm_le (by linarith))
    · calc S ^ j * ‖iteratedFDeriv ℝ j Ψ (h x)‖ ≤ S * B := by
            refine mul_le_mul ?_ (hB j hj _ hmem) (norm_nonneg _) hS.le
            calc S ^ j ≤ S ^ 1 := pow_le_pow_of_le_one hS.le hS1 hj0
              _ = S := pow_one S
        _ = B * S := mul_comm _ _
  exact h2.mono (by rw [mul_assoc])

/-- **Composition with a function that vanishes at `0` to second order.** -/
theorem old_sm_quad {Ψ : F → G} {r : ℝ} (hr : 0 < r) (hΨ : ContDiffOn ℝ 8 Ψ (Metric.ball 0 r)) (h0 : Ψ 0 = 0)
    (h0' : fderiv ℝ Ψ 0 = 0) :
    ∃ C ρ : ℝ, 1 ≤ C ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ r / 2 ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : E → F)
      (x : E) (S : ℝ), 0 < S → S ≤ ρ → OldSm h x S → OldSm (fun y => Ψ (h y)) x (C * S ^ 2) := by
  obtain ⟨B, hB1, hB⟩ := old_sm_bound hr hΨ
  have h81 : (1 : ℝ) ≤ (8 : ℕ).factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 8)
  have hin : Metric.closedBall (0 : F) (r / 2) ⊆ Metric.ball 0 r := Metric.closedBall_subset_ball (by linarith)
  have hdiff : ∀ y ∈ Metric.closedBall (0 : F) (r / 2), ContDiffAt ℝ 8 Ψ y := fun y hy =>
    hΨ.contDiffAt (Metric.isOpen_ball.mem_nhds (hin hy))
  -- the first derivative is at most `B |a|`, the value at most `B |a|²`
  have hd1 : ∀ a ∈ Metric.closedBall (0 : F) (r / 2), ‖fderiv ℝ Ψ a‖ ≤ B * ‖a‖ := by
    intro a ha
    have h1 := (convex_closedBall (0 : F) (r / 2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ Ψ)
      (C := B) (fun y hy => ((hdiff y hy).fderiv_right (m := 7) (by norm_num)).differentiableAt (by norm_num))
      (fun y hy => by
        have h2 := hB 2 (by norm_num) y hy
        rwa [show (2 : ℕ) = 0 + 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
          norm_iteratedFDeriv_zero] at h2)
      (Metric.mem_closedBall_self (by positivity)) ha
    rwa [h0', sub_zero, sub_zero] at h1
  have hd0 : ∀ a ∈ Metric.closedBall (0 : F) (r / 2), ‖Ψ a‖ ≤ B * ‖a‖ * ‖a‖ := by
    intro a ha
    have hsub : Metric.closedBall (0 : F) ‖a‖ ⊆ Metric.closedBall 0 (r / 2) :=
      Metric.closedBall_subset_closedBall (mem_closedBall_zero_iff.mp ha)
    have h1 := (convex_closedBall (0 : F) ‖a‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Ψ)
      (C := B * ‖a‖) (fun y hy => (hdiff y (hsub hy)).differentiableAt (by norm_num))
      (fun y hy => (hd1 y (hsub hy)).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) (by linarith)))
      (Metric.mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.mpr le_rfl)
    rwa [h0, sub_zero, sub_zero] at h1
  refine ⟨(8 : ℕ).factorial * B, min 1 (r / 2), one_le_mul_of_one_le_of_one_le h81 hB1, by positivity,
    min_le_left _ _, min_le_right _ _, ?_⟩
  intro E _ _ h x S hS hSρ hh
  have hS1 : S ≤ 1 := hSρ.trans (min_le_left _ _)
  have hx : ‖h x‖ ≤ r / 2 := hh.norm_le.trans (hSρ.trans (min_le_right _ _))
  have hmem : h x ∈ Metric.closedBall (0 : F) (r / 2) := mem_closedBall_zero_iff.mpr hx
  have hB0 : 0 ≤ B := by linarith
  have h2 := old_sm_comp_scaled (K := B * S ^ 2) hS hh (hdiff _ hmem) fun j hj => by
    rcases Nat.lt_trichotomy j 1 with hj1 | hj1 | hj1
    · obtain rfl : j = 0 := by omega
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
      refine (hd0 _ hmem).trans ?_
      calc B * ‖_‖ * ‖_‖ ≤ B * S * S := by
            have := hh.norm_le
            gcongr
        _ = B * S ^ 2 := by ring
    · subst hj1
      rw [show (1 : ℕ) = 0 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, zero_add, pow_one]
      calc S * ‖_‖ ≤ S * (B * S) :=
            mul_le_mul_of_nonneg_left ((hd1 _ hmem).trans (mul_le_mul_of_nonneg_left hh.norm_le hB0)) hS.le
        _ = B * S ^ 2 := by ring
    · calc S ^ j * ‖iteratedFDeriv ℝ j Ψ (h x)‖ ≤ S ^ 2 * B := by
            refine mul_le_mul (pow_le_pow_of_le_one hS.le hS1 hj1) (hB j hj _ hmem) (norm_nonneg _) (by positivity)
        _ = B * S ^ 2 := mul_comm _ _
  exact h2.mono (by rw [mul_assoc])

end Comp

end PCMMassGap
