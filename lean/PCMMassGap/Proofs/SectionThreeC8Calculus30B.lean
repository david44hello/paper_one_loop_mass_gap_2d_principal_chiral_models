-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeDefs30B
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib

/-!
# Section 3: calculus of the eight normalized derivatives

Rules for `C8Bound` on a general set of sites `S` and for general functions:

* change of the domain, the bound, the cutoff `t` and the distance;
* finite sums, multiples, constants;
* finite products, with the constant `8 ^ 8 * (n + 1) ^ 8` for `n` factors;
* convergent sums (`C8Bound.tsum`), if the terms have summable bounds near each base point;
* pullback along a map of sites, and restriction to a smaller family of directions.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ContDiff Topology
open Classical

/-! ### 1. Derivatives at a point of functions that are smooth near this point -/

lemma exists_isOpen_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} (hf : ContDiffAt ℝ 8 f x) :
    ∃ u : Set E, IsOpen u ∧ x ∈ u ∧ ContDiffOn ℝ 8 f u := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := 8) le_rfl (by simp)
  obtain ⟨w, hwu, hwo, hxw⟩ := mem_nhds_iff.mp hu
  exact ⟨w, hwo, hxw, hfu.mono hwu⟩

/-- Chain rule for a linear map on the right, at one point. -/
lemma iteratedFDeriv_comp_linear_at {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (g : E' →L[ℝ] E) {x : E'} (hf : ContDiffAt ℝ 8 f (g x)) {i : ℕ} (hi : i ≤ 8) :
    iteratedFDeriv ℝ i (f ∘ g) x =
      (iteratedFDeriv ℝ i f (g x)).compContinuousLinearMap fun _ => g := by
  obtain ⟨u, huo, hxu, hfu⟩ := exists_isOpen_contDiffOn hf
  have hgo : IsOpen (g ⁻¹' u) := huo.preimage g.continuous
  have h := g.iteratedFDerivWithin_comp_right hfu huo.uniqueDiffOn hgo.uniqueDiffOn (x := x) hxu
    (i := i) (by exact_mod_cast hi)
  rwa [iteratedFDerivWithin_of_isOpen i hgo hxu, iteratedFDerivWithin_of_isOpen i huo hxu] at h

/-- The norm of a derivative of a product, at one point. -/
lemma norm_iteratedFDeriv_prod_le_at {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) {x : E} (hf : ∀ j ∈ s, ContDiffAt ℝ 8 (f j) x) {n : ℕ}
    (hn : n ≤ 8) :
    ‖iteratedFDeriv ℝ n (fun y => ∏ j ∈ s, f j y) x‖ ≤
      ∑ p ∈ s.sym n, ((Multiset.countPerms (p : Multiset ι) : ℕ) : ℝ) *
        ∏ j ∈ s, ‖iteratedFDeriv ℝ ((p : Multiset ι).count j) (f j) x‖ := by
  have hex : ∀ j ∈ s, ∃ u : Set E, IsOpen u ∧ x ∈ u ∧ ContDiffOn ℝ 8 (f j) u :=
    fun j hj => exists_isOpen_contDiffOn (hf j hj)
  choose! u huo hxu hfu using hex
  let w : Set E := ⋂ j ∈ s, u j
  have hwo : IsOpen w := isOpen_biInter_finset fun j hj => huo j hj
  have hxw : x ∈ w := Set.mem_iInter₂.mpr fun j hj => hxu j hj
  have h := norm_iteratedFDerivWithin_prod_le (u := s) (f := f) (N := 8) (s := w)
    (fun j hj => (hfu j hj).mono (Set.biInter_subset_of_mem hj)) hwo.uniqueDiffOn hxw (n := n)
    (by exact_mod_cast hn)
  rw [iteratedFDerivWithin_of_isOpen n hwo hxw] at h
  refine h.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun p _ => ?_
  refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  rw [iteratedFDerivWithin_of_isOpen (Multiset.count j (p : Multiset ι)) hwo hxw]

lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) fun i hi => h i (Finset.mem_insert_of_mem hi))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (h a (Finset.mem_insert_self a s)))

lemma sum_sym_countPerms {ι : Type*} (s : Finset ι) (n : ℕ) :
    ∑ p ∈ s.sym n, ((Multiset.countPerms (p : Multiset ι) : ℕ) : ℝ) = (s.card : ℝ) ^ n := by
  have h := Finset.sum_pow (R := ℝ) (s := s) (x := fun _ => 1) (n := n)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Multiset.map_const', Multiset.prod_replicate,
    one_pow] at h
  exact h.symm

/-! ### 2. Elementary rules -/

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
  {S : Type*} {dist : S → ℝ} {t : ℝ} {dom : Set (S → M.G)} {f : (S → M.G) → ℝ} {K : ℝ}

lemma moveCfg_zero {r : ℕ} (v : Fin r → S → Fin M.dim → ℝ) (q : S → M.G) :
    moveCfg M T v 0 q = q := by
  funext x
  have h : (fun a => ∑ i, (0 : Fin r → ℝ) i * v i x a) = 0 := by funext a; simp
  unfold moveCfg
  rw [h, expG_zero, one_mul]

/-- A linear change of the parameters is a change of the directions. -/
lemma moveCfg_linear {r i : ℕ} (v : Fin r → S → Fin M.dim → ℝ) (J : Fin i → Fin r → ℝ)
    (θ : Fin i → ℝ) (q : S → M.G) :
    moveCfg M T v (fun j => ∑ k, θ k * J k j) q =
      moveCfg M T (fun k x a => ∑ j, J k j * v j x a) θ q := by
  funext x
  unfold moveCfg
  congr 2
  funext a
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

/-- Smoothness and the bound for at most eight directions. -/
lemma C8Bound.at_le (hf : C8Bound M T dist t dom f K) {r : ℕ} (hr : r ≤ 8)
    (v : Fin r → S → Fin M.dim → ℝ) (hv : ∀ i, DirectionLe dist t (v i)) (q : S → M.G) (hq : q ∈ dom) :
    ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => f (moveCfg M T v θ q)) 0 ∧
      |iteratedFDeriv ℝ r (fun θ : Fin r → ℝ => f (moveCfg M T v θ q)) 0 (fun i => Pi.single i 1)| ≤ K :=
  ⟨(hf r v hv q hq).1, (hf r v hv q hq).2 hr⟩

/-- The value is bounded on the domain. -/
lemma C8Bound.abs_le (hf : C8Bound M T dist t dom f K) {q : S → M.G} (hq : q ∈ dom) : |f q| ≤ K := by
  have h := (hf.at_le (Nat.zero_le 8) (fun i => i.elim0) (fun i => i.elim0) q hq).2
  rw [iteratedFDeriv_zero_apply] at h
  rwa [show moveCfg M T (fun i : Fin 0 => i.elim0) 0 q = q from moveCfg_zero _ q] at h

lemma C8Bound.nonneg (hf : C8Bound M T dist t dom f K) {q : S → M.G} (hq : q ∈ dom) : 0 ≤ K :=
  (abs_nonneg _).trans (hf.abs_le hq)

lemma DirectionLe.mono {d : ℕ} {dist' : S → ℝ} {t' : ℝ} {v : S → Fin d → ℝ}
    (hv : DirectionLe dist' t' v) (h : ∀ x, 0 ≤ t' * (1 + dist' x) ^ 8 ∧
      t' * (1 + dist' x) ^ 8 ≤ t * (1 + dist x) ^ 8) : DirectionLe dist t v := fun x =>
  (hv x).trans (pow_le_pow_left₀ (h x).1 (h x).2 2)

/-- Smaller domain, larger bound, fewer directions. -/
lemma C8Bound.mono {dist' : S → ℝ} {t' K' : ℝ} {dom' : Set (S → M.G)}
    (hf : C8Bound M T dist t dom f K) (hdom : dom' ⊆ dom) (hK : K ≤ K')
    (h : ∀ x, 0 ≤ t' * (1 + dist' x) ^ 8 ∧ t' * (1 + dist' x) ^ 8 ≤ t * (1 + dist x) ^ 8) :
    C8Bound M T dist' t' dom' f K' := fun r v hv q hq =>
  let h1 := hf r v (fun i => (hv i).mono h) q (hdom hq)
  ⟨h1.1, fun hr => (h1.2 hr).trans hK⟩

/-- Smaller domain and larger bound. -/
lemma C8Bound.weaken {K' : ℝ} {dom' : Set (S → M.G)} (hf : C8Bound M T dist t dom f K)
    (hdom : dom' ⊆ dom) (hK : K ≤ K') : C8Bound M T dist t dom' f K' := fun r v hv q hq =>
  ⟨(hf r v hv q (hdom hq)).1, fun hr => ((hf r v hv q (hdom hq)).2 hr).trans hK⟩

lemma C8Bound.congr {f' : (S → M.G) → ℝ} (hf : C8Bound M T dist t dom f K) (h : f' = f) :
    C8Bound M T dist t dom f' K := h ▸ hf

lemma C8Bound.const (c : ℝ) : C8Bound M T dist t dom (fun _ => c) |c| := by
  intro r v _ q _
  refine ⟨contDiffAt_const, fun _ => ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · rw [iteratedFDeriv_zero_apply]
  · rw [iteratedFDeriv_const_of_ne hr0.ne']
    simp

lemma C8Bound.zero (hK : 0 ≤ K) : C8Bound M T dist t dom (fun _ => 0) K :=
  (C8Bound.const (M := M) (T := T) (dist := dist) (t := t) (dom := dom) 0).weaken subset_rfl
    (by simpa using hK)

/-- Finite sums. -/
lemma C8Bound.sum {ι : Type*} (s : Finset ι) {g : ι → (S → M.G) → ℝ} {k : ι → ℝ}
    (hg : ∀ j ∈ s, C8Bound M T dist t dom (g j) (k j)) :
    C8Bound M T dist t dom (fun q => ∑ j ∈ s, g j q) (∑ j ∈ s, k j) := by
  intro r v hv q hq
  have hc : ∀ j ∈ s, ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => g j (moveCfg M T v θ q)) 0 :=
    fun j hj => (hg j hj r v hv q hq).1
  refine ⟨ContDiffAt.sum hc, fun hr => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply fun j hj => (hc j hj).of_le (by exact_mod_cast hr)]
  rw [_root_.sum_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j hj => (hg j hj r v hv q hq).2 hr)

lemma C8Bound.const_mul (hf : C8Bound M T dist t dom f K) (c : ℝ) :
    C8Bound M T dist t dom (fun q => c * f q) (|c| * K) := by
  intro r v hv q hq
  obtain ⟨h1, h2⟩ := hf r v hv q hq
  refine ⟨contDiffAt_const.mul h1, fun hr => ?_⟩
  have h3 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := r) (a := c) (x := (0 : Fin r → ℝ))
    (h1.of_le (by exact_mod_cast hr))
  have h4 : (fun θ : Fin r → ℝ => c * f (moveCfg M T v θ q)) =
      c • fun θ : Fin r → ℝ => f (moveCfg M T v θ q) := by funext θ; simp
  rw [h4, h3, _root_.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (h2 hr) (abs_nonneg c)

lemma C8Bound.neg (hf : C8Bound M T dist t dom f K) : C8Bound M T dist t dom (fun q => -f q) K :=
  ((hf.const_mul (-1)).congr (by funext q; ring)).weaken subset_rfl (by simp)

lemma C8Bound.add {g : (S → M.G) → ℝ} {K' : ℝ} (hf : C8Bound M T dist t dom f K)
    (hg : C8Bound M T dist t dom g K') : C8Bound M T dist t dom (fun q => f q + g q) (K + K') := by
  have h := C8Bound.sum (M := M) (T := T) (dist := dist) (t := t) (dom := dom) Finset.univ
    (g := fun b : Bool => if b then f else g) (k := fun b => if b then K else K')
    (fun b _ => by cases b <;> simpa)
  simpa using h

lemma C8Bound.sub {g : (S → M.G) → ℝ} {K' : ℝ} (hf : C8Bound M T dist t dom f K)
    (hg : C8Bound M T dist t dom g K') : C8Bound M T dist t dom (fun q => f q - g q) (K + K') :=
  (hf.add hg.neg).congr (by funext q; ring)

/-! ### 3. Pullback and change of scale -/

/-- Pullback along a map of sites that does not increase the distance. -/
lemma C8Bound.pullback {S' : Type*} {dist' : S' → ℝ} {dom' : Set (S' → M.G)}
    {g : (S' → M.G) → ℝ} (hg : C8Bound M T dist' t dom' g K) (φ : S' → S)
    (h : ∀ x, 0 ≤ t * (1 + dist (φ x)) ^ 8 ∧ t * (1 + dist (φ x)) ^ 8 ≤ t * (1 + dist' x) ^ 8)
    (hdom : ∀ q ∈ dom, (fun x => q (φ x)) ∈ dom') :
    C8Bound M T dist t dom (fun q => g fun x => q (φ x)) K := by
  intro r v hv q hq
  exact hg r (fun i x => v i (φ x))
    (fun i x => (hv i (φ x)).trans (pow_le_pow_left₀ (h x).1 (h x).2 2)) _ (hdom q hq)

/-- Larger directions cost a power of the scale. -/
lemma C8Bound.rescale {c : ℝ} (hc : 1 ≤ c) (hf : C8Bound M T dist (t / c) dom f K) :
    C8Bound M T dist t dom f (c ^ 8 * K) := by
  intro r v hv q hq
  have hc0 : 0 < c := by linarith
  have hv' : ∀ i, DirectionLe dist (t / c) (fun x a => c⁻¹ * v i x a) := fun i x => by
    have h1 : ∑ a, (c⁻¹ * v i x a) ^ 2 = (c⁻¹) ^ 2 * ∑ a, v i x a ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [h1, show (t / c * (1 + dist x) ^ 8) ^ 2 = (c⁻¹) ^ 2 * (t * (1 + dist x) ^ 8) ^ 2 by
      rw [div_eq_mul_inv]; ring]
    exact mul_le_mul_of_nonneg_left (hv i x) (by positivity)
  obtain ⟨h1, h2⟩ := hf r (fun i x a => c⁻¹ * v i x a) hv' q hq
  let g : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := c • ContinuousLinearMap.id ℝ _
  have hg0 : g 0 = 0 := map_zero g
  have hfg : (fun θ : Fin r → ℝ => f (moveCfg M T v θ q)) =
      (fun θ : Fin r → ℝ => f (moveCfg M T (fun i x a => c⁻¹ * v i x a) θ q)) ∘ g := by
    funext θ
    have h3 : moveCfg M T v θ q = moveCfg M T (fun i x a => c⁻¹ * v i x a) (g θ) q := by
      funext x
      unfold moveCfg
      congr 2
      funext a
      refine Finset.sum_congr rfl fun i _ => ?_
      have h4 : g θ i = c * θ i := rfl
      rw [h4]; field_simp
    simp only [Function.comp, h3]
  have h1' : ContDiffAt ℝ 8
      (fun θ : Fin r → ℝ => f (moveCfg M T (fun i x a => c⁻¹ * v i x a) θ q)) (g 0) := by
    rw [hg0]; exact h1
  rw [hfg]
  refine ⟨h1'.comp 0 g.contDiff.contDiffAt, fun hr => ?_⟩
  rw [iteratedFDeriv_comp_linear_at g h1' hr, hg0, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h5 : (fun i : Fin r => g (Pi.single i 1)) = fun i => c • (Pi.single i (1 : ℝ) : Fin r → ℝ) := rfl
  rw [h5, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul (pow_le_pow_right₀ hc hr) (h2 hr) (abs_nonneg _) (by positivity)

/-! ### 4. Products -/

/-- All derivatives of order at most eight in the parameters are bounded, not only the mixed ones. -/
lemma C8Bound.norm_iteratedFDeriv_le (hf : C8Bound M T dist t dom f K) {q : S → M.G} (hq : q ∈ dom)
    {r : ℕ} (v : Fin r → S → Fin M.dim → ℝ) (hv : ∀ i, DirectionLe dist t (v i))
    {i : ℕ} (hi : i ≤ 8) :
    ‖iteratedFDeriv ℝ i (fun θ : Fin r → ℝ => f (moveCfg M T v θ q)) 0‖ ≤ (r : ℝ) ^ i * K := by
  have hK : 0 ≤ K := hf.nonneg hq
  have hF := (hf r v hv q hq).1
  set F : (Fin r → ℝ) → ℝ := fun θ => f (moveCfg M T v θ q) with hFdef
  -- the derivative on a tuple of basis vectors
  have hbasis : ∀ J : Fin i → Fin r,
      |iteratedFDeriv ℝ i F 0 (fun k => Pi.single (J k) 1)| ≤ K := by
    intro J
    let g : (Fin i → ℝ) →L[ℝ] (Fin r → ℝ) :=
      ∑ k : Fin i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin i => ℝ) k).smulRight
        (Pi.single (J k) (1 : ℝ) : Fin r → ℝ)
    have hg : ∀ θ, g θ = fun j => ∑ k, θ k * (Pi.single (J k) (1 : ℝ) : Fin r → ℝ) j := by
      intro θ; funext j
      simp [g, Finset.sum_apply]
    have hg0 : g 0 = 0 := map_zero g
    have hcomp : F ∘ g = fun θ : Fin i → ℝ => f (moveCfg M T (fun k => v (J k)) θ q) := by
      funext θ
      simp only [Function.comp, hFdef, hg]
      rw [moveCfg_linear v (fun k => (Pi.single (J k) (1 : ℝ) : Fin r → ℝ)) θ q]
      congr 2
      funext k x a
      simp [Pi.single_apply]
    have h2 := (hf i (fun k => v (J k)) (fun k => hv (J k)) q hq).2 hi
    rw [← hcomp, iteratedFDeriv_comp_linear_at g (by rw [hg0]; exact hF) hi, hg0,
      ContinuousMultilinearMap.compContinuousLinearMap_apply] at h2
    have h3 : (fun k : Fin i => g (Pi.single k 1)) =
        fun k => (Pi.single (J k) (1 : ℝ) : Fin r → ℝ) := by
      funext k; rw [hg]; funext j
      rw [Finset.sum_eq_single k (fun x _ hx => by rw [Pi.single_eq_of_ne hx, zero_mul])
        (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same, one_mul]
    rwa [h3] at h2
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  have hm : m = fun k => ∑ j : Fin r, m k j • (Pi.single j (1 : ℝ) : Fin r → ℝ) := by
    funext k
    exact (pi_eq_sum_univ' (m k)).trans (Finset.sum_congr rfl fun j _ => by
      congr 1)
  conv_lhs => rw [hm]
  rw [ContinuousMultilinearMap.map_sum, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ J : Fin i → Fin r,
      |iteratedFDeriv ℝ i F 0 (fun k => m k (J k) • (Pi.single (J k) (1 : ℝ) : Fin r → ℝ))| ≤
        K * ∏ k, ‖m k‖ := by
    intro J
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, abs_mul, mul_comm, Finset.abs_prod]
    exact mul_le_mul (hbasis J) (prod_le_prod_nonneg _ (fun k _ => abs_nonneg _) fun k _ =>
      norm_le_pi_norm (m k) (J k)) (Finset.prod_nonneg fun k _ => abs_nonneg _) hK
  refine (Finset.sum_le_sum fun J _ => hterm J).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- Finite products. -/
lemma C8Bound.prod {ι : Type*} (s : Finset ι) {g : ι → (S → M.G) → ℝ} {k : ι → ℝ}
    (hg : ∀ j ∈ s, C8Bound M T dist t dom (g j) (k j)) :
    C8Bound M T dist t dom (fun q => ∏ j ∈ s, g j q)
      (8 ^ 8 * ((s.card : ℝ) + 1) ^ 8 * ∏ j ∈ s, k j) := by
  intro r v hv q hq
  have hk : ∀ j ∈ s, 0 ≤ k j := fun j hj => (hg j hj).nonneg hq
  have hP : 0 ≤ ∏ j ∈ s, k j := Finset.prod_nonneg hk
  have hc : ∀ j ∈ s, ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => g j (moveCfg M T v θ q)) 0 :=
    fun j hj => (hg j hj r v hv q hq).1
  refine ⟨contDiffAt_prod hc, fun hr => ?_⟩
  have h1 := norm_iteratedFDeriv_prod_le_at s
    (fun j (θ : Fin r → ℝ) => g j (moveCfg M T v θ q)) hc hr
  have hop := (iteratedFDeriv ℝ r (fun θ : Fin r → ℝ => ∏ j ∈ s, g j (moveCfg M T v θ q)) 0).le_opNorm
    (fun i => Pi.single i 1)
  have hone : ∏ i : Fin r, ‖(Pi.single i (1 : ℝ) : Fin r → ℝ)‖ = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Pi.norm_single]; simp
  rw [hone, mul_one, Real.norm_eq_abs] at hop
  refine hop.trans (h1.trans ?_)
  have hterm : ∀ p ∈ s.sym r, ((Multiset.countPerms (p : Multiset ι) : ℕ) : ℝ) *
      ∏ j ∈ s, ‖iteratedFDeriv ℝ ((p : Multiset ι).count j)
        (fun θ : Fin r → ℝ => g j (moveCfg M T v θ q)) 0‖ ≤
      ((Multiset.countPerms (p : Multiset ι) : ℕ) : ℝ) * ((r : ℝ) ^ r * ∏ j ∈ s, k j) := by
    intro p hp
    have hps : ∀ j, j ∈ (p : Multiset ι) → j ∈ s := fun j hj => Finset.mem_sym_iff.mp hp j hj
    have hcard : Multiset.card (p : Multiset ι) = r := p.2
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcount : ∑ j ∈ s, (p : Multiset ι).count j = r := by
      exact (Multiset.sum_count_eq_card hps).trans hcard
    calc ∏ j ∈ s, ‖iteratedFDeriv ℝ ((p : Multiset ι).count j)
          (fun θ : Fin r → ℝ => g j (moveCfg M T v θ q)) 0‖
        ≤ ∏ j ∈ s, ((r : ℝ) ^ ((p : Multiset ι).count j) * k j) :=
          prod_le_prod_nonneg _ (fun j _ => norm_nonneg _) fun j hj =>
            (hg j hj).norm_iteratedFDeriv_le hq v hv
              ((Multiset.count_le_card j _).trans (hcard.le.trans hr))
      _ = (r : ℝ) ^ r * ∏ j ∈ s, k j := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hcount]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, sum_sym_countPerms]
  have h2 : (s.card : ℝ) ^ r ≤ ((s.card : ℝ) + 1) ^ 8 :=
    (pow_le_pow_left₀ (by positivity) (by linarith) r).trans
      (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]) hr)
  have h3 : (r : ℝ) ^ r ≤ 8 ^ 8 := by
    have h4 : (r : ℝ) ≤ 8 := by exact_mod_cast hr
    exact (pow_le_pow_left₀ (by positivity) h4 r).trans (pow_le_pow_right₀ (by norm_num) hr)
  calc (s.card : ℝ) ^ r * ((r : ℝ) ^ r * ∏ j ∈ s, k j)
      ≤ ((s.card : ℝ) + 1) ^ 8 * (8 ^ 8 * ∏ j ∈ s, k j) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_right h3 hP) (by positivity) (by positivity)
    _ = 8 ^ 8 * ((s.card : ℝ) + 1) ^ 8 * ∏ j ∈ s, k j := by ring

/-! ### 5. Convergent sums -/

section Tsum

variable {ι E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [CompleteSpace E'] {fs : ι → E → E'} {s : Set E} {B : ι → ℝ}

/-- One step of termwise differentiation. -/
lemma hasFDerivAt_tsum_iteratedFDeriv (hs : IsOpen s) (hc : IsPreconnected s)
    (hf : ∀ i, ContDiffOn ℝ 8 (fs i) s) (hB : Summable B)
    (hbd : ∀ i, ∀ k : ℕ, k ≤ 8 → ∀ x ∈ s, ‖iteratedFDeriv ℝ k (fs i) x‖ ≤ B i) {k : ℕ} (hk : k < 8)
    {x : E} (hx : x ∈ s) : HasFDerivAt (fun y => ∑' i, iteratedFDeriv ℝ k (fs i) y)
      (∑' i, fderiv ℝ (iteratedFDeriv ℝ k (fs i)) x) x := by
  refine hasFDerivAt_tsum_of_isPreconnected hB hs hc (fun i y hy => ?_) (fun i y hy => ?_) hx ?_ hx
  · have h1 : ContDiffAt ℝ 8 (fs i) y := (hf i).contDiffAt (hs.mem_nhds hy)
    exact (h1.differentiableAt_iteratedFDeriv (by exact_mod_cast hk)).hasFDerivAt
  · rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
    exact hbd i (k + 1) hk y hy
  · exact Summable.of_norm_bounded hB fun i => hbd i k hk.le x hx

/-- Termwise differentiation on a connected open set. -/
lemma iteratedFDeriv_tsum_on (hs : IsOpen s) (hc : IsPreconnected s) (hf : ∀ i, ContDiffOn ℝ 8 (fs i) s)
    (hB : Summable B) (hbd : ∀ i, ∀ k : ℕ, k ≤ 8 → ∀ x ∈ s, ‖iteratedFDeriv ℝ k (fs i) x‖ ≤ B i) {k : ℕ}
    (hk : k ≤ 8) :
    ∀ x ∈ s, iteratedFDeriv ℝ k (fun y => ∑' i, fs i y) x = ∑' i, iteratedFDeriv ℝ k (fs i) x := by
  induction k with
  | zero =>
    intro x _
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E E').symm.toContinuousLinearEquiv.map_tsum
  | succ k ih =>
    intro x hx
    have h1 := hasFDerivAt_tsum_iteratedFDeriv hs hc hf hB hbd (Nat.lt_of_succ_le hk) hx
    have h2 : iteratedFDeriv ℝ k (fun y => ∑' i, fs i y) =ᶠ[𝓝 x] fun y => ∑' i, iteratedFDeriv ℝ k (fs i) y :=
      Filter.eventuallyEq_of_mem (hs.mem_nhds hx) (ih (Nat.le_of_succ_le hk))
    simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    rw [h2.fderiv_eq, h1.fderiv]
    exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) => E) E').symm.toContinuousLinearEquiv.map_tsum

/-- A convergent sum with summable local bounds is smooth. -/
lemma contDiffOn_tsum_open (hs : IsOpen s) (hc : IsPreconnected s) (hf : ∀ i, ContDiffOn ℝ 8 (fs i) s)
    (hB : Summable B) (hbd : ∀ i, ∀ k : ℕ, k ≤ 8 → ∀ x ∈ s, ‖iteratedFDeriv ℝ k (fs i) x‖ ≤ B i) :
    ContDiffOn ℝ 8 (fun y => ∑' i, fs i y) s := by
  have hw : ∀ k : ℕ, k ≤ 8 → Set.EqOn (fun x => iteratedFDerivWithin ℝ k (fun y => ∑' i, fs i y) s x)
      (fun x => ∑' i, iteratedFDeriv ℝ k (fs i) x) s := fun k hk x hx =>
    (iteratedFDerivWithin_of_isOpen k hs hx).trans (iteratedFDeriv_tsum_on hs hc hf hB hbd hk x hx)
  refine contDiffOn_of_continuousOn_differentiableOn (n := 8) (fun k hk => ?_) fun k hk => ?_
  · have hk' : k ≤ 8 := by exact_mod_cast hk
    refine ContinuousOn.congr ?_ (hw k hk')
    refine continuousOn_tsum (fun i x hx => ?_) hB fun i x hx => hbd i k hk' x hx
    have h1 : ContDiffAt ℝ 8 (fs i) x := (hf i).contDiffAt (hs.mem_nhds hx)
    exact (h1.continuousAt_iteratedFDeriv (by exact_mod_cast hk)).continuousWithinAt
  · have hk' : k < 8 := by exact_mod_cast hk
    refine DifferentiableOn.congr (fun x hx => ?_) (hw k hk'.le)
    exact (hasFDerivAt_tsum_iteratedFDeriv hs hc hf hB hbd hk' hx).differentiableAt.differentiableWithinAt

end Tsum

/-- **Convergent sums.** `C8Bound` controls the derivatives at the base point only. To differentiate a
convergent sum term by term one also needs summable bounds near the base point, for each family of
directions. These bounds may depend on the directions and do not enter the result. -/
lemma C8Bound.tsum {ι : Type*} {g : ι → (S → M.G) → ℝ} {k : ι → ℝ}
    (hg : ∀ i, C8Bound M T dist t dom (g i) (k i)) (hk : Summable k)
    (hloc : ∀ (r : ℕ) (v : Fin r → S → Fin M.dim → ℝ), (∀ i, DirectionLe dist t (v i)) →
      ∀ q ∈ dom, ∃ ρ : ℝ, 0 < ρ ∧ ∃ B : ι → ℝ, Summable B ∧ ∀ i,
        ContDiffOn ℝ 8 (fun θ : Fin r → ℝ => g i (moveCfg M T v θ q)) (Metric.ball 0 ρ) ∧
        ∀ n : ℕ, n ≤ 8 → ∀ θ ∈ Metric.ball (0 : Fin r → ℝ) ρ,
          ‖iteratedFDeriv ℝ n (fun θ : Fin r → ℝ => g i (moveCfg M T v θ q)) θ‖ ≤ B i) :
    C8Bound M T dist t dom (fun q => ∑' i, g i q) (∑' i, k i) := by
  intro r v hv q hq
  obtain ⟨ρ, hρ, B, hB, h⟩ := hloc r v hv q hq
  have h0 : (0 : Fin r → ℝ) ∈ Metric.ball (0 : Fin r → ℝ) ρ := Metric.mem_ball_self hρ
  have hs := Metric.isOpen_ball (x := (0 : Fin r → ℝ)) (ε := ρ)
  have hc := (convex_ball (0 : Fin r → ℝ) ρ).isPreconnected
  have hf := fun i => (h i).1
  have hbd := fun i => (h i).2
  refine ⟨(contDiffOn_tsum_open hs hc hf hB hbd).contDiffAt (hs.mem_nhds h0), fun hr => ?_⟩
  rw [iteratedFDeriv_tsum_on hs hc hf hB hbd hr 0 h0]
  have hsum : Summable fun i => iteratedFDeriv ℝ r (fun θ : Fin r → ℝ => g i (moveCfg M T v θ q)) 0 :=
    Summable.of_norm_bounded hB fun i => hbd i r hr 0 h0
  rw [ContinuousMultilinearMap.tsum_eval hsum]
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hk.hasSum fun i => ?_
  rw [Real.norm_eq_abs]
  exact (hg i r v hv q hq).2 hr

end PCMMassGap
