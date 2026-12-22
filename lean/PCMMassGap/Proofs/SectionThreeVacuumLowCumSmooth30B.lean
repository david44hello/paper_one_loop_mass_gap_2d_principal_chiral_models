-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumParam30B
public import PCMMassGap.Proofs.SectionThreeVacuumTaylor30B
import Mathlib

/-!
# Section 3, the vacuum part: the symbol of one term and its Taylor remainder

* `vaclSym`: the derivative in the coupling of the marked letters of a product of at most four letters, as a function of
  finitely many real variables.
* `vacl_sym_cap`: eight derivatives of all symbols have one bound.
* `vacl_rem_jet`: the Taylor remainder of order five of a symbol, at functions with eight derivatives of size `κ`, has
  eight derivatives of size `κ^5`.
* `vacl_integral_jet`: means of functions with eight uniformly bounded derivatives.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Topology
open MeasureTheory Classical Filter

set_option linter.unusedSectionVars false

/-! ### 1. The symbols -/

/-- The product of the letters `exp(-(r + e) x_l) - 1` for the marked variables and `exp(-r x_l) - 1` for the others,
differentiated in `e` at zero. -/
noncomputable def vaclSym {s : ℕ} (P : Fin s → Prop) (r : ℝ) (x : Fin s → ℝ) : ℝ :=
  ∑ l, (∏ j ∈ Finset.univ.erase l, (Real.exp (-(r * x j)) - 1)) *
    (if P l then -(x l * Real.exp (-(r * x l))) else 0)

lemma vacl_sym_deriv {s : ℕ} (P : Fin s → Prop) (r : ℝ) (x : Fin s → ℝ) (e : ℝ) :
    HasDerivAt (fun e : ℝ => ∏ l, (Real.exp (-((r + if P l then e else 0) * x l)) - 1))
      (∑ l, (∏ j ∈ Finset.univ.erase l, (Real.exp (-((r + if P j then e else 0) * x j)) - 1)) *
        (if P l then -(x l * Real.exp (-((r + e) * x l))) else 0)) e := by
  have h := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin s))) (x := e)
    (f := fun l (e : ℝ) => Real.exp (-((r + if P l then e else 0) * x l)) - 1)
    (f' := fun l => if P l then -(x l * Real.exp (-((r + e) * x l))) else 0) fun l _ => ?_
  · simpa only [smul_eq_mul] using h
  · by_cases hl : P l
    · simp only [hl, ite_true]
      have h1 : HasDerivAt (fun e : ℝ => -((r + e) * x l)) (-(x l)) e := by
        have h2 := (((hasDerivAt_id e).const_add r).mul_const (x l)).fun_neg
        rw [one_mul] at h2
        exact h2
      have h3 := h1.exp.sub_const 1
      convert h3 using 1
      ring
    · simp only [hl, ite_false]
      exact hasDerivAt_const _ _

/-- All symbols together, as a function of the coupling and of the variables. -/
lemma vacl_sym_contDiff {s : ℕ} (P : Fin s → Prop) :
    ContDiff ℝ ⊤ fun p : ℝ × (Fin s → ℝ) => vaclSym P p.1 p.2 := by
  have hx : ∀ l : Fin s, ContDiff ℝ ⊤ fun p : ℝ × (Fin s → ℝ) => p.2 l := fun l =>
    contDiff_pi.mp contDiff_snd l
  unfold vaclSym
  refine ContDiff.sum fun l _ => ContDiff.mul (contDiff_prod fun j _ => ?_) ?_
  · exact ((contDiff_fst.mul (hx j)).neg.exp).sub contDiff_const
  · split_ifs
    · exact ((hx l).mul (contDiff_fst.mul (hx l)).neg.exp).neg
    · exact contDiff_const

/-- A smooth function of a parameter in the unit interval and of finitely many variables. -/
lemma vacl_param_cap {s : ℕ} {F : ℝ × (Fin s → ℝ) → ℝ} (hF : ContDiff ℝ ⊤ F) :
    ∃ K : ℝ, ∀ r : ℝ, |r| ≤ 1 → JetCap K fun x => F (r, x) := by
  have hc : ∀ j : ℕ, ∃ C : ℝ, ∀ z ∈ Metric.closedBall (0 : ℝ × (Fin s → ℝ)) 1, ‖iteratedFDeriv ℝ j F z‖ ≤ C :=
    fun j => (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (hF.continuous_iteratedFDeriv (m := j) le_top).continuousOn
  choose C hC using hc
  refine ⟨∑ j ∈ Finset.range 9, |C j|, fun r hr => ⟨hF.comp (contDiff_const.prodMk contDiff_id), fun j hj z hz => ?_⟩⟩
  obtain ⟨L, hL⟩ : ∃ L : (Fin s → ℝ) →L[ℝ] ℝ × (Fin s → ℝ), L = ContinuousLinearMap.inr ℝ ℝ (Fin s → ℝ) := ⟨_, rfl⟩
  have hL1 : ‖L‖ ≤ 1 := hL ▸ ContinuousLinearMap.norm_inr_le_one ℝ ℝ (Fin s → ℝ)
  have hLz : ∀ x, ((r, 0) : ℝ × (Fin s → ℝ)) + L x = (r, x) := fun x => by rw [hL]; simp
  have h2 : (fun x => F (r, x)) = (fun p => F ((r, 0) + p)) ∘ L := by
    funext x; rw [Function.comp, hLz]
  have h3 : ContDiff ℝ ⊤ fun p => F ((r, 0) + p) := hF.comp (contDiff_const.add contDiff_id)
  have h4 := L.iteratedFDeriv_comp_right (h3.of_le (le_top : ((j : ℕ) : WithTop ℕ∞) ≤ ⊤)) z le_rfl
  have h5 := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := F) j ((r, 0) : ℝ × (Fin s → ℝ)) (L z)
  rw [h2, h4]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, h5, hLz]
  have h6 : (r, z) ∈ Metric.closedBall (0 : ℝ × (Fin s → ℝ)) 1 := by
    rw [mem_closedBall_zero_iff]
    exact max_le (by rwa [Real.norm_eq_abs]) hz
  have h8 := (hC j _ h6).trans (le_abs_self _)
  have h9 : |C j| ≤ ∑ j ∈ Finset.range 9, |C j| :=
    Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
  calc _ ≤ |C j| * 1 := mul_le_mul h8 (pow_le_one₀ (norm_nonneg _) hL1) (by positivity) (abs_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact h9

/-- **One bound for all symbols** with at most four variables and couplings in the unit interval. -/
theorem vacl_sym_cap : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℕ, s ≤ 4 → ∀ (P : Fin s → Prop) (r : ℝ), |r| ≤ 1 →
    JetCap K (vaclSym P r) := by
  have h1 : ∀ (s : ℕ) (P : Fin s → Prop), ∃ K : ℝ, ∀ r : ℝ, |r| ≤ 1 → JetCap K (vaclSym P r) := fun s P =>
    vacl_param_cap (vacl_sym_contDiff P)
  choose K hK using h1
  refine ⟨∑ s ∈ Finset.range 5, ∑ P : Fin s → Prop, |K s P|, Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun s hs P r hr => (hK s P r hr).mono ?_⟩
  refine (le_abs_self _).trans ?_
  refine (Finset.single_le_sum (f := fun P => |K s P|) (fun _ _ => abs_nonneg _) (Finset.mem_univ P)).trans ?_
  exact Finset.single_le_sum (f := fun s => ∑ P : Fin s → Prop, |K s P|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))

/-! ### 2. The remainder at small functions -/

section Rem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Taylor remainder of order five at functions of size `κ`. -/
theorem vacl_rem_jet {n : ℕ} {f : (Fin n → ℝ) → ℝ} {K : ℝ} (hf : JetCap K f) {x : E → Fin n → ℝ} {y : E} {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hx : ContDiffAt ℝ 8 x y) (hxb : ∀ k ≤ 8, ‖iteratedFDeriv ℝ k x y‖ ≤ κ) :
    ContDiffAt ℝ 8 (fun y => taylR 5 f (x y)) y ∧
      ∀ k ≤ 8, ‖iteratedFDeriv ℝ k (fun y => taylR 5 f (x y)) y‖ ≤ 362880 * K * κ ^ 5 := by
  have hK := hf.nonneg
  let g : (Fin n → ℝ) → ℝ := fun z => taylR 5 f (κ • z)
  let φ : E → Fin n → ℝ := fun y => κ⁻¹ • x y
  have hg : ContDiff ℝ 8 g := ((contDiff_taylR hf.1 5).comp (contDiff_const_smul κ)).of_le le_top
  have hφ : ContDiffAt ℝ 8 φ y := hx.const_smul κ⁻¹
  have hφb : ∀ k ≤ 8, ‖iteratedFDeriv ℝ k φ y‖ ≤ 1 := fun k hk => by
    have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hk
    have h1 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := k) (a := κ⁻¹) (x := y) (hx.of_le hk')
    change ‖iteratedFDeriv ℝ k (κ⁻¹ • x) y‖ ≤ 1
    rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hκ, mul_one]
    exact hxb k hk
  have hφ1 : ‖φ y‖ ≤ 1 := by
    have h1 := hφb 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero] at h1
  have heq : (fun y => taylR 5 f (x y)) = g ∘ φ := by
    funext z
    simp only [Function.comp, g, φ, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
  have hgb : ∀ j ≤ 8, ‖iteratedFDeriv ℝ j g (φ y)‖ ≤ 9 * K * κ ^ 5 := fun j hj => by
    have h1 := (taylor_jet hf (N := 5) (by norm_num) hκ hκ1 (ρ := 1) le_rfl (by rwa [mul_one])
      (D := Metric.closedBall 0 1) (fun z hz => by rwa [mem_closedBall_zero_iff] at hz) (φ y)
      (by rwa [mem_closedBall_zero_iff])).2 j hj
    have h2 : (fun z : Fin n → ℝ => f (κ • z) - ∑ k ∈ Finset.range 5, κ ^ k * tayl k f z) = g := by
      funext z; simp only [g, taylR, tayl_smul]
    rw [h2, one_pow, mul_one] at h1
    exact h1
  rw [heq]
  refine ⟨hg.contDiffAt.comp y hφ, fun k hk => ?_⟩
  refine (norm_iteratedFDeriv_comp_at hk hg.contDiffAt hφ (C := 9 * K * κ ^ 5) (D := 1)
    (fun i hi => hgb i (hi.trans hk)) (fun i _ hi => by rw [one_pow]; exact hφb i (hi.trans hk))).trans ?_
  rw [one_pow, mul_one]
  have h3 : ((k.factorial : ℕ) : ℝ) ≤ 40320 := by exact_mod_cast (Nat.factorial_le hk).trans (le_of_eq (by decide))
  calc _ ≤ 40320 * (9 * K * κ ^ 5) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

end Rem

/-! ### 3. Means -/

/-- Fields as functions of one index. -/
noncomputable def vaclCurry (X : Type) [Fintype X] (d : ℕ) : (X × Fin d → ℝ) ≃ₗᵢ[ℝ] (X → Fin d → ℝ) :=
  { LinearEquiv.curry ℝ ℝ X (Fin d) with
    norm_map' := fun f => by
      change ‖(fun x a => f (x, a) : X → Fin d → ℝ)‖ = ‖f‖
      refine le_antisymm ?_ ?_
      · exact (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun x =>
          (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun a => norm_le_pi_norm f (x, a)
      · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun p => ?_
        exact (norm_le_pi_norm (fun a => f (p.1, a)) p.2).trans
          (norm_le_pi_norm (fun x a => f (x, a) : X → Fin d → ℝ) p.1) }

/-- Means of functions with eight derivatives that are bounded uniformly on an open set of fields. -/
theorem vacl_integral_jet {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Type} [Fintype X]
    {d : ℕ} {D : Set (X → Fin d → ℝ)} (hD : IsOpen D) {f : Ω → (X → Fin d → ℝ) → ℝ} {K : ℝ}
    (hm : ∀ y ∈ D, AEStronglyMeasurable (fun ω => f ω y) ν) (h : ∀ ω, JetLe D K (f ω)) :
    JetLe D K fun y => ∫ ω, f ω y ∂ν := by
  let e := vaclCurry X d
  have hU : IsOpen (e ⁻¹' D) := hD.preimage e.continuous
  have hj : ∀ ω, ∀ θ ∈ e ⁻¹' D, ∀ k : ℕ, ‖iteratedFDeriv ℝ k (fun θ => f ω (e θ)) θ‖ = ‖iteratedFDeriv ℝ k (f ω) (e θ)‖ :=
    fun ω θ _ k => e.norm_iteratedFDeriv_comp_right (f ω) θ k
  have h1 := integral_param (μ := ν) (κ := X × Fin d) 8 hU (g := fun θ ω => f ω (e θ)) (K := K)
    (fun θ hθ => hm _ hθ)
    (fun ω θ hθ => by
      have h2 := ((h ω (e θ) hθ).1.comp θ e.contDiff.contDiffAt).contDiffWithinAt (s := e ⁻¹' D)
      exact_mod_cast h2)
    (fun k hk θ hθ ω => by rw [hj ω θ hθ k]; exact (h ω _ hθ).2 k hk)
  intro y hy
  have hy' : e.symm y ∈ e ⁻¹' D := by rw [Set.mem_preimage, e.apply_symm_apply]; exact hy
  have h3 : (fun y => ∫ ω, f ω y ∂ν) = (fun θ => ∫ ω, f ω (e θ) ∂ν) ∘ e.symm := by
    funext z; simp only [Function.comp, e.apply_symm_apply]
  rw [h3]
  refine ⟨?_, fun k hk => ?_⟩
  · have h4 := h1.1.contDiffAt (hU.mem_nhds hy')
    exact (by exact_mod_cast h4 : ContDiffAt ℝ 8 _ _).comp y e.symm.contDiff.contDiffAt
  · rw [e.symm.norm_iteratedFDeriv_comp_right]
    exact h1.2 _ hy' k hk K fun ω => by rw [hj ω _ hy' k]; exact (h ω _ hy').2 k hk

end PCMMassGap
