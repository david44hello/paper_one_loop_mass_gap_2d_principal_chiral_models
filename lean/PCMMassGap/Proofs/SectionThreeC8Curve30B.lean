-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeC8Calculus30B
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib

/-!
# Section 3: a function with `C8Bound` along a curved family of spins

`C8Bound` measures derivatives along the straight directions `exp(∑ θ_i v_i) q`. The integrated step needs them
along curved families, for example `exp(μ(V) + g Z) V`.

* `chartFun`: a function of the spins in `X`, read in the exponential chart at a configuration. The coordinate
  at `x` is scaled by `t (1 + dist x)⁸`.
* `C8Bound.contDiffAt_chartFun`, `C8Bound.norm_chartFun_le`: it is eight times differentiable, and all
  its derivatives through order eight are at most the bound of `C8Bound`.
* `C8Bound.along`: if the exponents `y θ x` of a family `exp(y θ x) q x` have derivatives of order `i` at most
  `D ^ i * (t (1 + dist x)⁸)`, then the derivatives of the function along the family are at most
  `i ! * K * D ^ i`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ContDiff
open Classical

/-- The bound of `norm_iteratedFDeriv_comp_le` at one point, for functions that are smooth near it. -/
lemma norm_iteratedFDeriv_comp_le_at {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {u : E → F} {x : E} (hg : ContDiffAt ℝ 8 g (u x)) (hu : ContDiffAt ℝ 8 u x) {i : ℕ}
    (hi : i ≤ 8) {C D : ℝ} (hC : ∀ j ≤ i, ‖iteratedFDeriv ℝ j g (u x)‖ ≤ C)
    (hD : ∀ j, 1 ≤ j → j ≤ i → ‖iteratedFDeriv ℝ j u x‖ ≤ D ^ j) :
    ‖iteratedFDeriv ℝ i (g ∘ u) x‖ ≤ i.factorial * C * D ^ i := by
  obtain ⟨U, hUo, hU0, hUF⟩ := exists_isOpen_contDiffOn hg
  obtain ⟨W, hWo, hW0, hWu⟩ := exists_isOpen_contDiffOn hu
  have hW'o : IsOpen (W ∩ u ⁻¹' U) := hWu.continuousOn.isOpen_inter_preimage hWo hUo
  have hmem : x ∈ W ∩ u ⁻¹' U := ⟨hW0, hU0⟩
  have h := norm_iteratedFDerivWithin_comp_le (n := i) (N := 8) hUF (hWu.mono Set.inter_subset_left)
    (by exact_mod_cast hi) hUo.uniqueDiffOn hW'o.uniqueDiffOn (fun θ hθ => hθ.2) hmem (C := C) (D := D)
    (fun j hj => by rw [iteratedFDerivWithin_of_isOpen j hUo hU0]; exact hC j hj)
    (fun j hj1 hj => by rw [iteratedFDerivWithin_of_isOpen j hW'o hmem]; exact hD j hj1 hj)
  rwa [iteratedFDerivWithin_of_isOpen i hW'o hmem] at h

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
  {S : Type*} {dist : S → ℝ} {t : ℝ} {dom : Set (S → M.G)} {f : (S → M.G) → ℝ} {K : ℝ}

/-- Coordinates at the sites of `X`, with the Euclidean norm at each site and the maximum over the sites. -/
abbrev SiteDir {S : Type*} (d : ℕ) (X : Finset S) := {x // x ∈ X} → EuclideanSpace ℝ (Fin d)

/-- The direction with coordinates `u`, scaled by `t (1 + dist x)⁸` at `x`. It vanishes outside `X`. -/
noncomputable def dirScale (dist : S → ℝ) (t : ℝ) {d : ℕ} {X : Finset S} (u : SiteDir d X) (x : S)
    (a : Fin d) : ℝ :=
  if hx : x ∈ X then t * (1 + dist x) ^ 8 * u ⟨x, hx⟩ a else 0

lemma dirScale_le {d : ℕ} {X : Finset S} {u : SiteDir d X} (hu : ‖u‖ ≤ 1) :
    DirectionLe dist t (dirScale dist t u) := by
  intro x
  by_cases hx : x ∈ X
  · have h1 : ∀ a, dirScale dist t u x a = t * (1 + dist x) ^ 8 * u ⟨x, hx⟩ a := fun a => by
      simp [dirScale, hx]
    simp only [h1, mul_pow, ← Finset.mul_sum]
    have h2 : ∑ a, u ⟨x, hx⟩ a ^ 2 ≤ 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq]
      have h3 : ‖u ⟨x, hx⟩‖ ≤ 1 := (norm_le_pi_norm u ⟨x, hx⟩).trans hu
      nlinarith [norm_nonneg (u ⟨x, hx⟩)]
    calc t ^ 2 * ((1 + dist x) ^ 8) ^ 2 * ∑ a, u ⟨x, hx⟩ a ^ 2
        ≤ t ^ 2 * ((1 + dist x) ^ 8) ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = t ^ 2 * ((1 + dist x) ^ 8) ^ 2 := mul_one _
  · have h1 : ∀ a, dirScale dist t u x a = 0 := fun a => by simp [dirScale, hx]
    simp only [h1]
    simpa using sq_nonneg (t * (1 + dist x) ^ 8)

/-- A function of the spins, read in the exponential chart at `q` with scaled coordinates. -/
noncomputable def chartFun (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (dist : S → ℝ) (t : ℝ)
    (X : Finset S) (f : (S → M.G) → ℝ) (q : S → M.G) (u : SiteDir M.dim X) : ℝ :=
  f fun x => expG M T (dirScale dist t u x) * q x

/-- On a finite number of directions `chartFun` is the family of `C8Bound`. -/
lemma chartFun_sum {X : Finset S} (q : S → M.G) {k : ℕ} (w : Fin k → SiteDir M.dim X) (θ : Fin k → ℝ) :
    chartFun T dist t X f q (∑ i, θ i • w i) =
      f (moveCfg M T (fun i => dirScale dist t (w i)) θ q) := by
  unfold chartFun moveCfg
  congr 1
  funext x
  congr 2
  funext a
  by_cases hx : x ∈ X
  · simp only [dirScale, hx, dite_true]
    have h1 : (∑ i, θ i • w i) ⟨x, hx⟩ a = ∑ i, θ i * w i ⟨x, hx⟩ a := by
      simp [Finset.sum_apply]
    rw [h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp [dirScale, hx]

/-- In the chart the function is eight times differentiable. -/
lemma C8Bound.contDiffAt_chartFun (hf : C8Bound M T dist t dom f K) (X : Finset S) {q : S → M.G}
    (hq : q ∈ dom) : ContDiffAt ℝ 8 (chartFun T dist t X f q) 0 := by
  let e : Fin (Fintype.card ({x // x ∈ X} × Fin M.dim)) ≃ {x // x ∈ X} × Fin M.dim :=
    (Fintype.equivFin _).symm
  let w : Fin (Fintype.card ({x // x ∈ X} × Fin M.dim)) → SiteDir M.dim X := fun i =>
    Pi.single (e i).1 (EuclideanSpace.single (e i).2 (1 : ℝ))
  have hw : ∀ i, ‖w i‖ ≤ 1 := fun i => by
    refine le_of_eq ?_
    simp [w, Pi.norm_single]
  let P : SiteDir M.dim X →L[ℝ] (Fin (Fintype.card ({x // x ∈ X} × Fin M.dim)) → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) (e i).2).comp (ContinuousLinearMap.proj (e i).1)
  have hP : ∀ u i, P u i = u (e i).1 (e i).2 := fun u i => rfl
  have hsum : ∀ u : SiteDir M.dim X, ∑ i, P u i • w i = u := by
    intro u
    have h1 : ∑ i, P u i • w i = ∑ p : {x // x ∈ X} × Fin M.dim,
        u p.1 p.2 • (Pi.single p.1 (EuclideanSpace.single p.2 (1 : ℝ)) : SiteDir M.dim X) :=
      e.sum_comp fun p => u p.1 p.2 •
        (Pi.single p.1 (EuclideanSpace.single p.2 (1 : ℝ)) : SiteDir M.dim X)
    rw [h1, Fintype.sum_prod_type]
    funext x
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum]
    rw [Finset.sum_eq_single x (fun y _ hy => by
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Pi.single_eq_of_ne (Ne.symm hy)]; simp) (fun h => absurd (Finset.mem_univ x) h)]
    rw [Finset.sum_eq_single a (fun b _ hb => by
      rw [Pi.single_eq_same]; simp [Ne.symm hb]) (fun h => absurd (Finset.mem_univ a) h)]
    rw [Pi.single_eq_same]; simp
  have h1 := (hf _ (fun i => dirScale dist t (w i)) (fun i => dirScale_le (hw i)) q hq).1
  have h2 : chartFun T dist t X f q =
      (fun θ => f (moveCfg M T (fun i => dirScale dist t (w i)) θ q)) ∘ P := by
    funext u
    have h3 := chartFun_sum (T := T) (dist := dist) (t := t) (f := f) q w (P u)
    rw [hsum u] at h3
    exact h3
  rw [h2]
  refine ContDiffAt.comp (0 : SiteDir M.dim X) ?_ P.contDiff.contDiffAt
  rw [map_zero]
  exact h1

/-- In the chart all derivatives through order eight are at most the bound. -/
lemma C8Bound.norm_chartFun_le (hf : C8Bound M T dist t dom f K) (X : Finset S) {q : S → M.G}
    (hq : q ∈ dom) {k : ℕ} (hk : k ≤ 8) :
    ‖iteratedFDeriv ℝ k (chartFun T dist t X f q) 0‖ ≤ K := by
  refine ContinuousMultilinearMap.opNorm_le_bound (hf.nonneg hq) fun m => ?_
  let w : Fin k → SiteDir M.dim X := fun i => ‖m i‖⁻¹ • m i
  have hw : ∀ i, ‖w i‖ ≤ 1 := fun i => by
    simp only [w, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have hm : m = fun i => ‖m i‖ • w i := by
    funext i
    by_cases h0 : m i = 0
    · simp [w, h0]
    · simp only [w, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]
  let g : (Fin k → ℝ) →L[ℝ] SiteDir M.dim X :=
    ∑ i : Fin k, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i :
      (Fin k → ℝ) →L[ℝ] ℝ)).smulRight (w i)
  have hg : ∀ θ, g θ = ∑ i, θ i • w i := fun θ => by simp [g]
  have hg0 : g 0 = 0 := map_zero g
  have hcomp : chartFun T dist t X f q ∘ g =
      fun θ => f (moveCfg M T (fun i => dirScale dist t (w i)) θ q) := by
    funext θ
    simp only [Function.comp, hg]
    exact chartFun_sum q w θ
  have hsingle : ∀ i : Fin k, g (Pi.single i 1) = w i := fun i => by
    rw [hg, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_smul]
  have h1 := (hf.at_le hk (fun i => dirScale dist t (w i)) (fun i => dirScale_le (hw i)) q hq).2
  rw [← hcomp, iteratedFDeriv_comp_linear_at g (by rw [hg0]; exact hf.contDiffAt_chartFun X hq) hk, hg0,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] at h1
  simp only [hsingle] at h1
  conv_lhs => rw [hm]
  rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm,
    abs_of_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg (m i))]
  exact mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun i _ => norm_nonneg (m i))

/-- **Chain rule.** A function with `C8Bound` that depends on the spins in `X` only, along a family
`exp(y θ x) q x` that starts at `q`. The parameters `θ` lie in any normed space. -/
theorem C8Bound.along (hf : C8Bound M T dist t dom f K) {X : Finset S} (hX : DependsOnSites X f)
    (ht : 0 < t) (hdist : ∀ x ∈ X, 0 ≤ dist x) {q : S → M.G} (hq : q ∈ dom)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ₀ : E}
    {y : E → S → EuclideanSpace ℝ (Fin M.dim)} (hy : ∀ x ∈ X, ContDiffAt ℝ 8 (fun θ => y θ x) θ₀)
    (hy0 : ∀ x ∈ X, y θ₀ x = 0) {D : ℝ} (hD : 0 ≤ D)
    (hyD : ∀ x ∈ X, ∀ i : ℕ, 1 ≤ i → i ≤ 8 →
      ‖iteratedFDeriv ℝ i (fun θ => y θ x) θ₀‖ ≤ D ^ i * (t * (1 + dist x) ^ 8)) :
    ContDiffAt ℝ 8 (fun θ => f fun x => expG M T (y θ x) * q x) θ₀ ∧
      ∀ i : ℕ, i ≤ 8 →
        ‖iteratedFDeriv ℝ i (fun θ => f fun x => expG M T (y θ x) * q x) θ₀‖ ≤ i.factorial * K * D ^ i := by
  have hs : ∀ x ∈ X, 0 < t * (1 + dist x) ^ 8 := fun x hx => by
    have := hdist x hx; positivity
  let u : E → SiteDir M.dim X := fun θ x => (t * (1 + dist x.1) ^ 8)⁻¹ • y θ x.1
  have hu : ContDiffAt ℝ 8 u θ₀ := contDiffAt_pi.mpr fun x => (hy x.1 x.2).const_smul _
  have hu0 : u θ₀ = 0 := by
    funext x
    simp [u, hy0 x.1 x.2]
  have hcomp : (fun θ => f fun x => expG M T (y θ x) * q x) = chartFun T dist t X f q ∘ u := by
    funext θ
    refine hX _ _ fun x hx => ?_
    simp only
    congr 2
    funext a
    simp only [dirScale, hx, dite_true, u, PiLp.smul_apply, smul_eq_mul]
    rw [mul_inv_cancel_left₀ (hs x hx).ne']
  have hF : ContDiffAt ℝ 8 (chartFun T dist t X f q) (u θ₀) := by
    rw [hu0]; exact hf.contDiffAt_chartFun X hq
  rw [hcomp]
  refine ⟨hF.comp θ₀ hu, fun i hi => ?_⟩
  -- the derivatives of the scaled coordinates
  have huD : ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j u θ₀‖ ≤ D ^ j := by
    intro j hj1 hj8
    refine ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg hD j) fun m => ?_
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg hD j)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _))).mpr fun x => ?_
    let π : SiteDir M.dim X →L[ℝ] EuclideanSpace ℝ (Fin M.dim) := ContinuousLinearMap.proj x
    have h1 := π.iteratedFDeriv_comp_left hu (i := j) (by exact_mod_cast hj8)
    have h2 : (iteratedFDeriv ℝ j u θ₀ m) x = iteratedFDeriv ℝ j (π ∘ u) θ₀ m := by rw [h1]; rfl
    have h3 : π ∘ u = (t * (1 + dist x.1) ^ 8)⁻¹ • fun θ => y θ x.1 := rfl
    have h4 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := j) (a := (t * (1 + dist x.1) ^ 8)⁻¹) (x := θ₀)
      ((hy x.1 x.2).of_le (by exact_mod_cast hj8))
    rw [h2, h3, h4]
    refine (ContinuousMultilinearMap.le_opNorm _ m).trans
      (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hs x.1 x.2).le, inv_mul_le_iff₀ (hs x.1 x.2), mul_comm]
    exact hyD x.1 x.2 j hj1 hj8
  exact norm_iteratedFDeriv_comp_le_at hF hu hi (fun j hj => by
    rw [hu0]; exact hf.norm_chartFun_le X hq (hj.trans hi)) fun j hj1 hj => huD j hj1 (hj.trans hi)

end PCMMassGap
