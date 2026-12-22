-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeC8Curve30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsAlong30B
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib

/-!
# Section 3, the gas of one step: eight derivatives with a rate and a size

`EnvJet f x D s`: the derivatives of order `j ≤ 8` of `f` at `x` are at most `D ^ j * s`. Rules for sums, bilinear
maps, products of cutoffs, and for composition with a fixed smooth function that vanishes to first or second order.
A letter for a general pattern of seeds is a constant function here, so size and derivatives have one proof.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators ContDiff Topology
open Classical Filter

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- `f` is eight times differentiable at `x`, and the derivatives of order `j ≤ 8` are at most `D ^ j * s`. -/
def EnvJet (f : E → F) (x : E) (D s : ℝ) : Prop :=
  ContDiffAt ℝ 8 f x ∧ ∀ j : ℕ, j ≤ 8 → ‖iteratedFDeriv ℝ j f x‖ ≤ D ^ j * s

/-! ### 1. Elementary rules -/

lemma envv_order {j : ℕ} (hj : j ≤ 8) : ((j : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj

lemma envv_jet_size {f : E → F} {x : E} {D s : ℝ} (h : EnvJet f x D s) : ‖f x‖ ≤ s := by
  have h1 := h.2 0 (Nat.zero_le _)
  rwa [norm_iteratedFDeriv_zero, pow_zero, one_mul] at h1

lemma envv_jet_nonneg {f : E → F} {x : E} {D s : ℝ} (h : EnvJet f x D s) : 0 ≤ s :=
  (norm_nonneg _).trans (envv_jet_size h)

lemma envv_jet_const {x : E} {D s : ℝ} (hD : 0 ≤ D) (c : F) (hc : ‖c‖ ≤ s) : EnvJet (fun _ : E => c) x D s := by
  refine ⟨contDiffAt_const, fun j _ => ?_⟩
  have hs : 0 ≤ s := (norm_nonneg _).trans hc
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rwa [norm_iteratedFDeriv_zero, pow_zero, one_mul]
  · rw [iteratedFDeriv_const_of_ne hj.ne']
    simp only [Pi.zero_apply, norm_zero]
    positivity

lemma envv_jet_mono {f : E → F} {x : E} {D D' s s' : ℝ} (hD : 0 ≤ D) (hDD : D ≤ D') (hss : s ≤ s')
    (h : EnvJet f x D s) : EnvJet f x D' s' := by
  refine ⟨h.1, fun j hj => (h.2 j hj).trans ?_⟩
  exact mul_le_mul (pow_le_pow_left₀ hD hDD j) hss (envv_jet_nonneg h) (pow_nonneg (hD.trans hDD) j)

lemma envv_jet_congr {f g : E → F} {x : E} {D s : ℝ} (h : EnvJet f x D s) (hfg : g =ᶠ[𝓝 x] f) : EnvJet g x D s :=
  ⟨h.1.congr_of_eventuallyEq hfg, fun j hj => by
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hfg j).eq_of_nhds]; exact h.2 j hj⟩

lemma envv_jet_add {f g : E → F} {x : E} {D s s' : ℝ} (hf : EnvJet f x D s) (hg : EnvJet g x D s') :
    EnvJet (fun y => f y + g y) x D (s + s') := by
  refine ⟨hf.1.add hg.1, fun j hj => ?_⟩
  have h1 := iteratedFDeriv_add_apply (𝕜 := ℝ) (hf.1.of_le (envv_order hj)) (hg.1.of_le (envv_order hj))
  change ‖iteratedFDeriv ℝ j (f + g) x‖ ≤ _
  rw [h1, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 j hj) (hg.2 j hj))

/-- Image under a fixed linear map. -/
lemma envv_jet_linear {f : E → F} {x : E} {D s C : ℝ} (_hD : 0 ≤ D) (B : F →L[ℝ] G) (hB : ‖B‖ ≤ C)
    (hf : EnvJet f x D s) : EnvJet (fun y => B (f y)) x D (C * s) := by
  refine ⟨B.contDiff.contDiffAt.comp x hf.1, fun j hj => ?_⟩
  have h1 := B.norm_iteratedFDeriv_comp_left hf.1 (envv_order hj)
  refine h1.trans ?_
  calc ‖B‖ * ‖iteratedFDeriv ℝ j f x‖ ≤ C * (D ^ j * s) :=
        mul_le_mul hB (hf.2 j hj) (norm_nonneg _) ((norm_nonneg _).trans hB)
    _ = _ := by ring

lemma envv_jet_smul {f : E → F} {x : E} {D s : ℝ} (hD : 0 ≤ D) (c : ℝ) (hf : EnvJet f x D s) :
    EnvJet (fun y => c • f y) x D (|c| * s) := by
  refine envv_jet_linear hD (c • ContinuousLinearMap.id ℝ F) ?_ hf
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun v => ?_
  change ‖c • v‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]

lemma envv_jet_neg {f : E → F} {x : E} {D s : ℝ} (hf : EnvJet f x D s) : EnvJet (fun y => -f y) x D s := by
  refine ⟨hf.1.neg, fun j hj => ?_⟩
  change ‖iteratedFDeriv ℝ j (-f) x‖ ≤ _
  rw [iteratedFDeriv_neg_apply, norm_neg]
  exact hf.2 j hj

lemma envv_jet_sub {f g : E → F} {x : E} {D s s' : ℝ} (hf : EnvJet f x D s) (hg : EnvJet g x D s') :
    EnvJet (fun y => f y - g y) x D (s + s') :=
  envv_jet_congr (envv_jet_add hf (envv_jet_neg hg)) (Eventually.of_forall fun _ => sub_eq_add_neg _ _)

lemma envv_jet_sum {ι : Type*} (S : Finset ι) {f : ι → E → F} {x : E} {D : ℝ} {s : ι → ℝ} (hD : 0 ≤ D)
    (h : ∀ k ∈ S, EnvJet (f k) x D (s k)) : EnvJet (fun y => ∑ k ∈ S, f k y) x D (∑ k ∈ S, s k) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact envv_jet_const hD 0 (by rw [norm_zero])
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact envv_jet_add (h a (Finset.mem_insert_self a S)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- A combination with bounded coefficients. Terms with coefficient zero need no bound. -/
lemma envv_jet_comb {ι : Type*} [Fintype ι] (c : ι → ℝ) {f : ι → E → F} {x : E} {D s C : ℝ} (hD : 0 ≤ D)
    (hs : 0 ≤ s) (hc : ∑ k, |c k| ≤ C) (h : ∀ k, c k ≠ 0 → EnvJet (f k) x D s) :
    EnvJet (fun y => ∑ k, c k • f k y) x D (C * s) := by
  have h1 : EnvJet (fun y => ∑ k, c k • f k y) x D (∑ k, |c k| * s) := by
    refine envv_jet_sum _ hD fun k _ => ?_
    by_cases hk : c k = 0
    · simp only [hk, zero_smul, abs_zero, zero_mul]
      exact envv_jet_const hD 0 (by rw [norm_zero])
    · exact envv_jet_smul hD _ (h k hk)
  refine envv_jet_mono hD le_rfl ?_ h1
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hc hs

/-- Coordinates. -/
lemma envv_jet_pi {ι : Type*} [Fintype ι] {f : E → ι → F} {x : E} {D s : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s)
    (h : ∀ k, EnvJet (fun y => f y k) x D s) : EnvJet f x D s := by
  have hf : ContDiffAt ℝ 8 f x := contDiffAt_pi.mpr fun k => (h k).1
  refine ⟨hf, fun j hj => ?_⟩
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F) k).iteratedFDeriv_comp_left hf (envv_order hj)
  have h2 : iteratedFDeriv ℝ j f x v k = iteratedFDeriv ℝ j (fun y => f y k) x v :=
    (congrFun (congrArg DFunLike.coe h1) v).symm
  rw [h2]
  exact (ContinuousMultilinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right ((h k).2 j hj) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

lemma envv_jet_coord {ι : Type*} [Fintype ι] {f : E → ι → F} {x : E} {D s : ℝ} (hD : 0 ≤ D)
    (h : EnvJet f x D s) (k : ι) : EnvJet (fun y => f y k) x D s := by
  have h1 := envv_jet_linear hD (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F) k) (C := 1) ?_ h
  · rwa [one_mul] at h1
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]; exact norm_le_pi_norm v k

lemma envv_jet_prodMk {f : E → F} {g : E → G} {x : E} {D s : ℝ} (hf : EnvJet f x D s) (hg : EnvJet g x D s) :
    EnvJet (fun y => (f y, g y)) x D s := by
  refine ⟨hf.1.prodMk hg.1, fun j hj => ?_⟩
  have hs := (norm_nonneg _).trans (hf.2 j hj)
  refine ContinuousMultilinearMap.opNorm_le_bound hs fun v => ?_
  have h1 := (ContinuousLinearMap.fst ℝ F G).iteratedFDeriv_comp_left (hf.1.prodMk hg.1) (envv_order hj)
  have h2 := (ContinuousLinearMap.snd ℝ F G).iteratedFDeriv_comp_left (hf.1.prodMk hg.1) (envv_order hj)
  have h3 : (iteratedFDeriv ℝ j (fun y => (f y, g y)) x v).1 = iteratedFDeriv ℝ j f x v :=
    (congrFun (congrArg DFunLike.coe h1) v).symm
  have h4 : (iteratedFDeriv ℝ j (fun y => (f y, g y)) x v).2 = iteratedFDeriv ℝ j g x v :=
    (congrFun (congrArg DFunLike.coe h2) v).symm
  have hP : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [Prod.norm_def, h3, h4]
  exact max_le ((ContinuousMultilinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hf.2 j hj) hP))
    ((ContinuousMultilinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hg.2 j hj) hP))

/-- A bilinear map. -/
lemma envv_jet_bilin (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} {x : E} {D s s' C : ℝ} (hD : 0 ≤ D)
    (hB : ‖B‖ ≤ C) (hf : EnvJet f x D s) (hg : EnvJet g x D s') :
    EnvJet (fun y => B (f y) (g y)) x D (C * 256 * (s * s')) := by
  have hs := envv_jet_nonneg hf
  have hs' := envv_jet_nonneg hg
  have hC : 0 ≤ C := (norm_nonneg B).trans hB
  refine ⟨(B.contDiff.contDiffAt.comp x hf.1).clm_apply hg.1, fun j hj => ?_⟩
  obtain ⟨U, hUo, hU0, hU⟩ := exists_isOpen_contDiffOn hf.1
  obtain ⟨W, hWo, hW0, hW⟩ := exists_isOpen_contDiffOn hg.1
  have hO : IsOpen (U ∩ W) := hUo.inter hWo
  have hx : x ∈ U ∩ W := ⟨hU0, hW0⟩
  have h1 := B.norm_iteratedFDerivWithin_le_of_bilinear (hU.mono Set.inter_subset_left)
    (hW.mono Set.inter_subset_right) hO.uniqueDiffOn hx (n := j) (envv_order hj)
  rw [iteratedFDerivWithin_of_isOpen j hO hx] at h1
  refine h1.trans ?_
  have h2 : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f (U ∩ W) x‖ *
      ‖iteratedFDerivWithin ℝ (j - i) g (U ∩ W) x‖ ≤ 256 * (D ^ j * (s * s')) := by
    calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (D ^ j * (s * s')) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [iteratedFDerivWithin_of_isOpen i hO hx, iteratedFDerivWithin_of_isOpen (j - i) hO hx, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          refine (mul_le_mul (hf.2 i (hi'.trans hj)) (hg.2 (j - i) ((Nat.sub_le j i).trans hj)) (norm_nonneg _)
            (by positivity)).trans (le_of_eq ?_)
          calc D ^ i * s * (D ^ (j - i) * s') = D ^ i * D ^ (j - i) * (s * s') := by ring
            _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hi']
      _ = (2 : ℝ) ^ j * (D ^ j * (s * s')) := by
          rw [← Finset.sum_mul]
          congr 1
          have := Nat.sum_range_choose j
          exact_mod_cast this
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (2 : ℝ) ^ j ≤ 2 ^ 8 := pow_le_pow_right₀ one_le_two hj
            _ = 256 := by norm_num
  calc _ ≤ C * (256 * (D ^ j * (s * s'))) := mul_le_mul hB h2
        (Finset.sum_nonneg fun i _ => by positivity) hC
    _ = _ := by ring

/-- Product of real functions. -/
lemma envv_jet_mul {f g : E → ℝ} {x : E} {D s s' : ℝ} (hD : 0 ≤ D) (hf : EnvJet f x D s) (hg : EnvJet g x D s') :
    EnvJet (fun y => f y * g y) x D (256 * (s * s')) := by
  have h := envv_jet_bilin (ContinuousLinearMap.mul ℝ ℝ) hD (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) hf hg
  rwa [one_mul] at h

/-- Product of matrices, or in any normed algebra. -/
lemma envv_jet_mul_alg {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : E → A} {x : E} {D s s' : ℝ}
    (hD : 0 ≤ D) (hf : EnvJet f x D s) (hg : EnvJet g x D s') :
    EnvJet (fun y => f y * g y) x D (256 * (s * s')) := by
  have h := envv_jet_bilin (ContinuousLinearMap.mul ℝ A) hD (ContinuousLinearMap.opNorm_mul_le ℝ A) hf hg
  rwa [one_mul] at h

/-- A function with values at most one: the size goes into the rate. -/
lemma envv_jet_unit {f : E → F} {x : E} {D s : ℝ} (hD : 0 ≤ D) (hs : 1 ≤ s) (h1 : ‖f x‖ ≤ 1) (h : EnvJet f x D s) :
    EnvJet f x (D * s) 1 := by
  refine ⟨h.1, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rwa [norm_iteratedFDeriv_zero, pow_zero, one_mul]
  · rw [mul_one, mul_pow]
    exact (h.2 j hj).trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hs (by omega)) (pow_nonneg hD j))

/-- A finite product of functions with values at most one. The rate grows with the number of factors. -/
lemma envv_jet_prod {ι : Type*} (S : Finset ι) {f : ι → E → ℝ} {x : E} {D : ℝ}
    (h : ∀ k ∈ S, EnvJet (f k) x D 1) : EnvJet (fun y => ∏ k ∈ S, f k y) x (S.card * D) 1 := by
  refine ⟨contDiffAt_prod fun k hk => (h k hk).1, fun j hj => ?_⟩
  refine (norm_iteratedFDeriv_prod_le_at S f (fun k hk => (h k hk).1) hj).trans ?_
  rw [mul_one, mul_pow, ← sum_sym_countPerms S j, Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hp' : ∀ a ∈ (p : Multiset ι), a ∈ S := Finset.mem_sym_iff.mp hp
  have hcard : Multiset.card (p : Multiset ι) = j := p.2
  calc ∏ k ∈ S, ‖iteratedFDeriv ℝ ((p : Multiset ι).count k) (f k) x‖ ≤ ∏ k ∈ S, D ^ (p : Multiset ι).count k := by
        refine prod_le_prod_nonneg S (fun k _ => norm_nonneg _) fun k hk => ?_
        have h1 := (h k hk).2 ((p : Multiset ι).count k) (((Multiset.count_le_card k _).trans hcard.le).trans hj)
        rwa [mul_one] at h1
    _ = D ^ ∑ k ∈ S, (p : Multiset ι).count k := Finset.prod_pow_eq_pow_sum _ _ _
    _ = D ^ j := by rw [Multiset.sum_count_eq_card hp', hcard]

/-- The mixed derivative along the coordinate directions. -/
lemma envv_jet_mixed {r : ℕ} (hr : r ≤ 8) {f : (Fin r → ℝ) → ℝ} {D s : ℝ} (h : EnvJet f 0 D s) :
    |iteratedFDeriv ℝ r f 0 (fun i => Pi.single i 1)| ≤ D ^ r * s := by
  rw [← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have h1 : ∏ i : Fin r, ‖(Pi.single i 1 : Fin r → ℝ)‖ = 1 := Finset.prod_eq_one fun i _ => by
    rw [Pi.norm_single, norm_one]
  rw [h1, mul_one]
  exact h.2 r hr

/-! ### 2. Composition with a fixed smooth function -/

/-- Composition. The derivatives of the outer function are weighted with the size of the inner one. -/
lemma envv_jet_comp {g : F → G} {u : E → F} {x : E} {D s B : ℝ} (hD : 0 ≤ D) (hs : 0 < s)
    (hg : ContDiffAt ℝ 8 g (u x)) (hu : EnvJet u x D s)
    (hB : ∀ j : ℕ, j ≤ 8 → s ^ j * ‖iteratedFDeriv ℝ j g (u x)‖ ≤ B) :
    EnvJet (fun y => g (u y)) x D ((8 : ℕ).factorial * B) := by
  refine ⟨hg.comp x hu.1, fun j hj => ?_⟩
  let J : F →L[ℝ] F := s • ContinuousLinearMap.id ℝ F
  have hJ : ‖J‖ ≤ s := ContinuousLinearMap.opNorm_le_bound _ hs.le fun v => by
    change ‖s • v‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hs.le]
  let w : E → F := fun y => s⁻¹ • u y
  have hJw : ∀ y, J (w y) = u y := fun y => by
    change s • s⁻¹ • u y = u y
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hw : EnvJet w x D 1 := by
    have h1 := envv_jet_smul hD s⁻¹ hu
    rwa [abs_of_pos (inv_pos.mpr hs), inv_mul_cancel₀ hs.ne'] at h1
  have hgJ : ContDiffAt ℝ 8 g (J (w x)) := by rw [hJw]; exact hg
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0 (Nat.zero_le _))
  have h1 := norm_iteratedFDeriv_comp_le_at (g := g ∘ J) (u := w) (x := x) (hgJ.comp _ J.contDiff.contDiffAt) hw.1 hj
    (C := B) (D := D) (fun k hk => by
      refine (spin_comp_linear J hgJ (hk.trans hj)).trans ?_
      rw [hJw]
      calc _ ≤ ‖iteratedFDeriv ℝ k g (u x)‖ * s ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hJ k) (norm_nonneg _)
        _ = s ^ k * ‖iteratedFDeriv ℝ k g (u x)‖ := mul_comm _ _
        _ ≤ B := hB k (hk.trans hj))
    fun k _ hk => by
      have h2 := hw.2 k (hk.trans hj)
      rwa [mul_one] at h2
  have h2 : (g ∘ J) ∘ w = fun y => g (u y) := funext fun y => congrArg g (hJw y)
  rw [h2] at h1
  refine h1.trans ?_
  have h3 : (j.factorial : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.factorial_le hj
  calc (j.factorial : ℝ) * B * D ^ j ≤ (8 : ℕ).factorial * B * D ^ j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hB0) (pow_nonneg hD j)
    _ = _ := by ring

/-- Near a point of smoothness all derivatives have a common bound. -/
lemma envv_local_bound {g : F → G} {a : F} (hg : ContDiffAt ℝ 8 g a) : ∃ ρ K : ℝ, 0 < ρ ∧ 1 ≤ K ∧
    ∀ y ∈ Metric.ball a ρ, ContDiffAt ℝ 8 g y ∧ ∀ j : ℕ, j ≤ 8 → ‖iteratedFDeriv ℝ j g y‖ ≤ K := by
  obtain ⟨U, hUo, hU0, hU⟩ := exists_isOpen_contDiffOn hg
  have h1 : ∀ j ∈ Finset.range 9, ∀ᶠ y in 𝓝 a, ‖iteratedFDeriv ℝ j g y‖ ≤ ‖iteratedFDeriv ℝ j g a‖ + 1 := by
    intro j hj
    have hj' : j ≤ 8 := by rw [Finset.mem_range] at hj; omega
    have h2 : ContinuousOn (iteratedFDerivWithin ℝ j g U) U :=
      hU.continuousOn_iteratedFDerivWithin (envv_order hj') hUo.uniqueDiffOn
    have h3 : ContinuousAt (iteratedFDeriv ℝ j g) a := by
      refine (h2.continuousAt (hUo.mem_nhds hU0)).congr ?_
      filter_upwards [hUo.mem_nhds hU0] with y hy
      exact iteratedFDerivWithin_of_isOpen j hUo hy
    exact (h3.norm.eventually_lt_const (lt_add_one _)).mono fun y hy => hy.le
  have h2 := ((Finset.eventually_all (Finset.range 9)).mpr h1).and (hUo.mem_nhds hU0)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp h2
  refine ⟨ρ, 1 + ∑ j ∈ Finset.range 9, (‖iteratedFDeriv ℝ j g a‖ + 1), hρ,
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => by positivity), fun y hy => ?_⟩
  obtain ⟨h3, h4⟩ := hball y hy
  refine ⟨hU.contDiffAt (hUo.mem_nhds h4), fun j hj => ?_⟩
  have h5 : j ∈ Finset.range 9 := by rw [Finset.mem_range]; omega
  refine (h3 j h5).trans ?_
  have h6 := Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j g a‖ + 1) (fun j _ => by positivity) h5
  linarith

lemma envv_norm_fderiv {g : F → G} (y : F) : ‖fderiv ℝ g y‖ = ‖iteratedFDeriv ℝ 1 g y‖ := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]

lemma envv_norm_fderiv2 {g : F → G} (y : F) : ‖fderiv ℝ (fderiv ℝ g) y‖ = ‖iteratedFDeriv ℝ 2 g y‖ := by
  rw [envv_norm_fderiv, norm_iteratedFDeriv_fderiv]

/-- **First order.** A smooth function that vanishes at `0`, applied to a small family. -/
theorem envv_jet_small1 {g : F → G} (hg : ContDiffAt ℝ 8 g 0) (h0 : g 0 = 0) : ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → F} {x : E} {D s : ℝ}, 0 ≤ D → 0 < s → s ≤ r₁ →
      EnvJet u x D s → EnvJet (fun y => g (u y)) x D (C * s) := by
  obtain ⟨ρ, K, hρ, hK, hb⟩ := envv_local_bound hg
  refine ⟨min 1 (ρ / 2), (8 : ℕ).factorial * K, lt_min one_pos (by positivity), ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 8)
    nlinarith
  intro E _ _ u x D s hD hs hsr hu
  have hs1 : s ≤ 1 := hsr.trans (min_le_left _ _)
  have hux : u x ∈ Metric.ball (0 : F) ρ := by
    rw [mem_ball_zero_iff]
    have := (envv_jet_size hu).trans (hsr.trans (min_le_right _ _))
    linarith
  rw [mul_assoc]
  refine envv_jet_comp hD hs (hb _ hux).1 hu fun j hj => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
    have h1 := (convex_ball (0 : F) ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g) (C := K)
      (fun y hy => (hb y hy).1.differentiableAt (by norm_num))
      (fun y hy => by rw [envv_norm_fderiv]; exact (hb y hy).2 1 (by norm_num)) (Metric.mem_ball_self hρ) hux
    rw [h0, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (envv_jet_size hu) (by linarith))
  · calc s ^ j * ‖iteratedFDeriv ℝ j g (u x)‖ ≤ s ^ 1 * K :=
          mul_le_mul (pow_le_pow_of_le_one hs.le hs1 hj0) ((hb _ hux).2 j hj) (norm_nonneg _) (by positivity)
      _ = K * s := by rw [pow_one, mul_comm]

/-- **Second order.** A smooth function that vanishes at `0` with its first derivative, applied to a small
family. -/
theorem envv_jet_small2 {g : F → G} (hg : ContDiffAt ℝ 8 g 0) (h0 : g 0 = 0) (h0' : fderiv ℝ g 0 = 0) :
    ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → F} {x : E} {D s : ℝ}, 0 ≤ D → 0 < s → s ≤ r₁ →
      EnvJet u x D s → EnvJet (fun y => g (u y)) x D (C * s ^ 2) := by
  obtain ⟨ρ, K, hρ, hK, hb⟩ := envv_local_bound hg
  refine ⟨min 1 (ρ / 2), (8 : ℕ).factorial * K, lt_min one_pos (by positivity), ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 8)
    nlinarith
  intro E _ _ u x D s hD hs hsr hu
  have hs1 : s ≤ 1 := hsr.trans (min_le_left _ _)
  have hus := envv_jet_size hu
  have hsρ : s < ρ := by have := hsr.trans (min_le_right _ _); linarith
  have hux : u x ∈ Metric.ball (0 : F) ρ := by rw [mem_ball_zero_iff]; linarith
  have hdiff : ∀ y ∈ Metric.ball (0 : F) ρ, DifferentiableAt ℝ (fderiv ℝ g) y := fun y hy =>
    ((hb y hy).1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- the first derivative is of first order
  have hfd : ∀ y ∈ Metric.ball (0 : F) ρ, ‖fderiv ℝ g y‖ ≤ K * ‖y‖ := fun y hy => by
    have h1 := (convex_ball (0 : F) ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ g) (C := K)
      hdiff (fun z hz => by rw [envv_norm_fderiv2]; exact (hb z hz).2 2 (by norm_num)) (Metric.mem_ball_self hρ) hy
    rwa [h0', sub_zero, sub_zero] at h1
  rw [mul_assoc]
  refine envv_jet_comp hD hs (hb _ hux).1 hu fun j hj => ?_
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · interval_cases j
    · rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
      have hsub : Metric.closedBall (0 : F) s ⊆ Metric.ball 0 ρ := Metric.closedBall_subset_ball hsρ
      have h1 := (convex_closedBall (0 : F) s).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g) (C := K * s)
        (fun y hy => (hb y (hsub hy)).1.differentiableAt (by norm_num))
        (fun y hy => (hfd y (hsub hy)).trans
          (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) (by linarith)))
        (Metric.mem_closedBall_self hs.le) (mem_closedBall_zero_iff.mpr hus)
      rw [h0, sub_zero, sub_zero] at h1
      calc _ ≤ K * s * s := h1.trans (mul_le_mul_of_nonneg_left hus (by positivity))
        _ = _ := by ring
    · rw [pow_one, ← envv_norm_fderiv]
      calc s * ‖fderiv ℝ g (u x)‖ ≤ s * (K * s) := mul_le_mul_of_nonneg_left
            ((hfd _ hux).trans (mul_le_mul_of_nonneg_left hus (by linarith))) hs.le
        _ = _ := by ring
  · calc s ^ j * ‖iteratedFDeriv ℝ j g (u x)‖ ≤ s ^ 2 * K :=
          mul_le_mul (pow_le_pow_of_le_one hs.le hs1 hj2) ((hb _ hux).2 j hj) (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- **A letter.** `exp(-v) - 1` for a small exponent. -/
theorem envv_jet_letter : ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ} {x : E} {D s : ℝ}, 0 ≤ D → 0 < s → s ≤ r₁ →
      EnvJet u x D s → EnvJet (fun y => Real.exp (-u y) - 1) x D (C * s) := by
  refine envv_jet_small1 (g := fun z : ℝ => Real.exp (-z) - 1) ?_ (by simp)
  exact ((Real.contDiff_exp.comp contDiff_neg).sub contDiff_const).contDiffAt

end PCMMassGap
