-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitCanon30B
public import PCMMassGap.Proofs.SectionThreeOrbitPoly30B
import Mathlib

/-!
# Section 3, the canonical orbit: homogeneous parts of the canonical coefficients

`Pkd h l k d` is the part of degree `d` in the coarse field of the coefficient of `g ^ k`. A family for a pair of depths has these
values in its two components (`pkd_fst`, `pkd_snd`). The parts are invariant under the adjoint action and the square group.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Homogeneous parts -/

/-- Polynomials that agree have equal coefficients. -/
lemma deg_unique {c d : ℕ → ℝ} {N : ℕ} (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∑ n ∈ Finset.range (N + 1), t ^ n * c n = ∑ n ∈ Finset.range (N + 1), t ^ n * d n) {n : ℕ} (hn : n ≤ N) :
    c n = d n := by
  have h1 := coeffs_zero_of_order (J := N) (k := N + 1) (fun n => c n - d n) (C := 0) one_pos (fun t ht ht1 => by
    have : ∑ j ∈ Finset.range (N + 1), t ^ j * (c j - d j) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]; rw [h t ht ht1, sub_self]
    rw [this]; simp) n (by omega) hn
  exact sub_eq_zero.mp h1

namespace Fam

variable {Λ : Type} {A B : ℝ} {w : Λ → ℝ}

/-- The monomials of degree `n`. -/
def degF (P : Fam Λ) (n : ℕ) : Fam Λ := ⟨{i : P.ι // (P.m i).length = n}, fun i => P.a i, fun i => P.m i⟩

lemma degF_homog (P : Fam Λ) (n : ℕ) : (P.degF n).Homog n := fun i => i.2

lemma degF_normLe {P : Fam Λ} (h : P.NormLe A w B) (n : ℕ) : (P.degF n).NormLe A w B := fun S => by
  classical
  have h1 := h (S.map (Function.Embedding.subtype fun i : P.ι => (P.m i).length = n))
  have h2 := Finset.sum_map S (Function.Embedding.subtype fun i : P.ι => (P.m i).length = n)
    fun i => pairNorm A (P.a i) * mprod w (P.m i)
  exact (le_of_eq h2.symm).trans h1

/-- Summability at bounded fields, if monomials with a coefficient have bounded degree. -/
lemma summable_term_deg {P : Fam Λ} (hA : 0 ≤ A) (hw : ∀ x, 1 ≤ w x) (h : P.NormLe A w B) {N : ℕ}
    (hlen : ∀ i, P.a i ≠ 0 → (P.m i).length ≤ N) {ζ : Λ → ℝ} (hζ : ∃ R : ℝ, ∀ x, |ζ x| ≤ R) :
    Summable (P.term ζ) := by
  obtain ⟨R, hR⟩ := hζ
  have hw0 : ∀ x, 0 ≤ w x := fun x => zero_le_one.trans (hw x)
  refine Summable.of_norm_bounded ((h.summable hA hw0).mul_left ((|R| + 1) ^ N)) fun i => ?_
  unfold term
  rw [norm_smul, Real.norm_eq_abs]
  by_cases ha : P.a i = 0
  · rw [ha, norm_zero, mul_zero, pairNorm_zero, zero_mul, mul_zero]
  · have h2 : |mprod ζ (P.m i)| ≤ (|R| + 1) ^ N := by
      rw [abs_mprod]
      refine (mprod_le_mprod (fun _ => abs_nonneg _)
        (fun y => (hR y).trans (by linarith [le_abs_self R] : R ≤ |R| + 1)) _).trans ?_
      rw [mprod_const]
      exact pow_le_pow_right₀ (by linarith [abs_nonneg R]) (hlen i ha)
    exact mul_le_mul h2 ((norm_le_pairNorm hA _).trans (le_mul_of_one_le_right (pairNorm_nonneg hA _)
      (one_le_mprod hw _))) (norm_nonneg _) (by positivity)

lemma degF_ev_sum {P : Fam Λ} (hA : 0 ≤ A) (hw : ∀ x, 1 ≤ w x) (h : P.NormLe A w B) {N : ℕ}
    (hlen : ∀ i, P.a i ≠ 0 → (P.m i).length ≤ N) {ζ : Λ → ℝ} (hζ : ∃ R : ℝ, ∀ x, |ζ x| ≤ R) :
    P.ev ζ = ∑ n ∈ Finset.range (N + 1), (P.degF n).ev ζ := by
  classical
  have hs := summable_term_deg hA hw h hlen hζ
  have h1 : ∀ n, Summable fun i => if (P.m i).length = n then P.term ζ i else 0 := fun n => by
    refine Summable.of_norm_bounded hs.norm fun i => ?_
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have h2 : ∀ n, (P.degF n).ev ζ = ∑' i, if (P.m i).length = n then P.term ζ i else 0 := fun n => by
    unfold ev
    have h3 := tsum_subtype {i : P.ι | (P.m i).length = n} (P.term ζ)
    refine h3.trans (tsum_congr fun i => ?_)
    rw [Set.indicator_apply]; rfl
  simp only [h2]
  rw [← Summable.tsum_finsetSum fun n _ => h1 n]
  unfold ev
  refine tsum_congr fun i => ?_
  by_cases ha : P.a i = 0
  · have : P.term ζ i = 0 := by unfold term; rw [ha, smul_zero]
    rw [this]; simp
  · rw [Finset.sum_ite_eq (Finset.range (N + 1)) (P.m i).length]
    rw [ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen i ha)))]

lemma degF_sw (P : Fam Λ) (n : ℕ) : (P.sw).degF n = (P.degF n).sw := rfl

/-- Two families with equal values in one component have equal homogeneous parts there. -/
lemma degF_unique {P Q : Fam Λ} {A' B' : ℝ} {w' : Λ → ℝ} (hA : 0 ≤ A) (hw : ∀ x, 1 ≤ w x) (hP : P.NormLe A w B)
    (hA' : 0 ≤ A') (hw' : ∀ x, 1 ≤ w' x) (hQ : Q.NormLe A' w' B') {N : ℕ}
    (hPl : ∀ i, P.a i ≠ 0 → (P.m i).length ≤ N) (hQl : ∀ i, Q.a i ≠ 0 → (Q.m i).length ≤ N) (π₁ π₂ : RPair →ₗ[ℝ] ℝ)
    {ζ ξ : Λ → ℝ} (hζ : ∃ R : ℝ, ∀ x, |ζ x| ≤ R) (hξ : ∃ R : ℝ, ∀ x, |ξ x| ≤ R)
    (heq : ∀ t : ℝ, 0 < t → t ≤ 1 → π₁ (P.ev fun x => t * ζ x) = π₂ (Q.ev fun x => t * ξ x)) {n : ℕ} (hn : n ≤ N) :
    π₁ ((P.degF n).ev ζ) = π₂ ((Q.degF n).ev ξ) := by
  have hsc : ∀ {ζ : Λ → ℝ}, (∃ R : ℝ, ∀ x, |ζ x| ≤ R) → ∀ t : ℝ, ∃ R : ℝ, ∀ x, |t * ζ x| ≤ R := fun h t => by
    obtain ⟨R, hR⟩ := h
    exact ⟨|t| * |R|, fun x => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hR x).trans (le_abs_self R)) (abs_nonneg t)⟩
  refine deg_unique (c := fun n => π₁ ((P.degF n).ev ζ)) (d := fun n => π₂ ((Q.degF n).ev ξ)) (fun t ht ht1 => ?_) hn
  have h1 := heq t ht ht1
  rw [degF_ev_sum hA hw hP hPl (hsc hζ t), degF_ev_sum hA' hw' hQ hQl (hsc hξ t), map_sum, map_sum] at h1
  simp only [ev_smul_field (degF_homog _ _), map_smul, smul_eq_mul] at h1
  exact h1

end Fam

/-- Expansions of one function through order four have equal coefficients. -/
lemma poly4_unique {a b : Fin 4 → ℝ} {F : ℝ → ℝ} {C₁ C₂ t₀ : ℝ} (ht₀ : 0 < t₀)
    (h1 : ∀ t, 0 < t → t ≤ t₀ → |F t - ∑ j : Fin 4, t ^ ((j : ℕ) + 1) * a j| ≤ C₁ * t ^ 5)
    (h2 : ∀ t, 0 < t → t ≤ t₀ → |F t - ∑ j : Fin 4, t ^ ((j : ℕ) + 1) * b j| ≤ C₂ * t ^ 5) : a = b := by
  funext j
  set c : ℕ → ℝ := fun i => if hi : 1 ≤ i ∧ i ≤ 4 then a ⟨i - 1, by omega⟩ - b ⟨i - 1, by omega⟩ else 0 with hc
  have h3 := coeffs_zero_of_order (J := 4) (k := 5) c ht₀ (C := C₁ + C₂) fun t ht htt => by
    have e3 : ∑ i ∈ Finset.range (4 + 1), t ^ i * c i = (F t - ∑ j : Fin 4, t ^ ((j : ℕ) + 1) * b j) -
        (F t - ∑ j : Fin 4, t ^ ((j : ℕ) + 1) * a j) := by
      rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.sum_range]
      have : c 0 = 0 := by simp [hc]
      rw [this, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : c ((j : ℕ) + 1) = a j - b j := by
        simp only [hc]
        rw [dite_eq_left (show 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ 4 from ⟨by omega, by omega⟩)]
        rfl
      rw [this]; ring
    rw [e3]
    refine (abs_sub _ _).trans ((add_le_add (h2 t ht htt) (h1 t ht htt)).trans (le_of_eq (by ring)))
  have h4 := h3 ((j : ℕ) + 1) (by omega) (by omega)
  simp only [hc] at h4
  rw [dite_eq_left (show 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ 4 from ⟨by omega, by omega⟩)] at h4
  exact sub_eq_zero.mp h4

section Model

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β : ℝ}

/-! ### 2. Every pair represents both depths -/

lemma VertexOrders.exp_fst {s : DI M L σ β} {B r : ℝ} {V : Fin 4 → Fam (Leg M.dim)} (hτ : 0 ≤ τ) (hr : 0 < r)
    (hV : VertexOrders M T fam spec s τ B r V) {ζ : Leg M.dim → ℝ} {S : ℝ} (hS : 1 ≤ S) (hb : ∀ x, |ζ x| ≤ S) :
    ∀ t, 0 < t → t ≤ min 1 (r / S) → |aFun M T fam spec s.h s.l t ζ - ∑ j : Fin 4, t ^ ((j : ℕ) + 1) * ((V j).ev ζ).1| ≤
      B * S ^ 7 * t ^ 5 := fun t ht htt => by
  have hS0 : 0 < S := by linarith
  have hw : ∀ x, 1 ≤ lwt (d := M.dim) L τ 0 x := fun x => one_le_lwt L hτ 0 x
  have h1 := hV.exp ζ t S ht (htt.trans (min_le_left _ _)) hS (fun x => by
    rw [abs_mul, abs_of_pos ht]
    calc t * |ζ x| ≤ r / S * S := mul_le_mul (htt.trans (min_le_right _ _)) (hb x) (abs_nonneg _) (by positivity)
      _ = r := div_mul_cancel₀ _ hS0.ne') (fun x => (hb x).trans (le_mul_of_one_le_right hS0.le (hw x))) ⟨S, hb⟩
  refine (le_trans (le_trans (le_of_eq ?_) (norm_fst_le _)) h1).trans (le_of_eq (by ring))
  rw [Real.norm_eq_abs, Prod.fst_sub, Prod.fst_sum]; rfl

lemma aFun_ev_fst {β' : ℝ} {s : DI M L σ β} {s' : DI M L σ β'} {B r B' r' : ℝ} {V V' : Fin 4 → Fam (Leg M.dim)}
    (hτ : 0 ≤ τ) (hr : 0 < r) (hV : VertexOrders M T fam spec s τ B r V) (hr' : 0 < r')
    (hV' : VertexOrders M T fam spec s' τ B' r' V') (hs : s'.h = s.h) (hs' : s'.l = s.l) {ζ : Leg M.dim → ℝ}
    (hζ : ∃ R : ℝ, ∀ x, |ζ x| ≤ R) (j : Fin 4) : ((V j).ev ζ).1 = ((V' j).ev ζ).1 := by
  obtain ⟨R, hR⟩ := hζ
  have hS1 : 1 ≤ |R| + 1 := by linarith [abs_nonneg R]
  have hb : ∀ x, |ζ x| ≤ |R| + 1 := fun x => (hR x).trans (by linarith [le_abs_self R])
  have h1 := hV.exp_fst hτ hr hS1 hb
  have h2 := hV'.exp_fst hτ hr' hS1 hb
  rw [hs, hs'] at h2
  exact congrFun (poly4_unique (a := fun j => ((V j).ev ζ).1) (b := fun j => ((V' j).ev ζ).1)
    (t₀ := min (min 1 (r / (|R| + 1))) (min 1 (r' / (|R| + 1)))) (by positivity)
    (fun t ht htt => h1 t ht (htt.trans (min_le_left _ _)))
    fun t ht htt => h2 t ht (htt.trans (min_le_right _ _))) j

lemma planeCov_fst (h : ℕ) (x y : FLeg M.dim) :
    (planeCov fam h x y).1 = if x.2 = y.2 then fam.C_ker h x.1 y.1 else 0 := by
  unfold planeCov; split_ifs <;> rfl

lemma vbound_zero {s : DI M L σ β} {B r : ℝ} {V : Fin 4 → Fam (Leg M.dim)}
    (hV : VertexOrders M T fam spec s τ B r V) : VBound L 0 τ B V :=
  ⟨le_rfl, fun j S => (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (pairNorm_zero_le s.hA _)
    (mprod_nonneg (fun x => (lwt_pos L τ 0 x).le) _)).trans (hV.norm j S), hV.len⟩

/-- **First component.** -/
theorem pk_fst (H : TorCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) {s : DI M L σ β} {B r : ℝ}
    {V : Fin 4 → Fam (Leg M.dim)} (hB : 0 ≤ B) (hr : 0 < r) (hV : VertexOrders M T fam spec s τ B r V) (k : ℕ)
    {Y : CLeg M.dim → ℝ} (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) :
    ((kFam L (planeCov fam s.h) V k).ev Y).1 = Pk T fam spec τ s.h s.l k Y := by
  obtain ⟨B', r', hB', hr', _, hV'⟩ := chV_spec H.toStepCtx hσ s.h s.l
  obtain ⟨K, hK, hC⟩ := planeCov_le H.toStepCtx
  have hC0 := hC s.h 0 le_rfl (by norm_num)
  exact kFam_unique H s.l hK s.h hC0 hC0 (planeCov_fst s.h) (planeCov_fst s.h) hB hB' (vbound_zero hV)
    (vbound_zero hV') (fun j ζ hζ => aFun_ev_fst H.τ_pos.le hr hV hr' hV' rfl rfl hζ j) k hY

lemma kFam_summable (H : StepCtx M T L fam spec τ) {s : DI M L σ β} {B r : ℝ} {V : Fin 4 → Fam (Leg M.dim)}
    (hV : VertexOrders M T fam spec s τ B r V) (k : ℕ) {Y : CLeg M.dim → ℝ} (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) :
    Summable ((kFam L (planeCov fam s.h) V k).term Y) := by
  obtain ⟨B', _, hnorm⟩ := exists_kFam_norm (σ := σ) (β := β) H (B := B) (ρ := 0) le_rfl
    (by have := H.τ_pos; linarith)
  exact Fam.summable_term_deg s.hA (fun y => one_le_cwt le_rfl y)
    (hnorm s V hV.norm (fun j i => by have := (hV.len j i).1; omega) k)
    (fun i hi => (kFam_length (planeCov fam s.h) hV.len k i hi).1) hY

/-- **Second component.** -/
theorem pk_snd (H : TorCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) {s : DI M L σ β} {B r : ℝ}
    {V : Fin 4 → Fam (Leg M.dim)} (hB : 0 ≤ B) (hr : 0 < r) (hV : VertexOrders M T fam spec s τ B r V) (k : ℕ)
    {Y : CLeg M.dim → ℝ} (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) :
    ((kFam L (planeCov fam s.h) V k).ev Y).2 = Pk T fam spec τ (s.h + 1) s.l' k Y := by
  obtain ⟨B', r', hB', hr', _, hV'⟩ := chV_spec H.toStepCtx hσ (s.h + 1) s.l'
  obtain ⟨K, hK, hC⟩ := planeCov_le H.toStepCtx
  have h1 : ((kFam L (planeCov fam s.h) V k).ev Y).2 =
      ((kFam L (fun x y => (planeCov fam s.h x y).swap) (fun j => (V j).sw) k).ev Y).1 := by
    rw [kFam_sw, Fam.sw_ev (kFam_summable H.toStepCtx hV k hY)]; rfl
  rw [h1]
  have hV0 := vbound_zero hV
  have hw : ∀ x, 1 ≤ lwt (d := M.dim) L τ 0 x := fun x => one_le_lwt L H.τ_pos.le 0 x
  have hVs : VBound L 0 τ B fun j => (V j).sw := ⟨le_rfl, fun j => Fam.sw_normLe (hV0.norm j), hV.len⟩
  refine kFam_unique H s.l' hK (s.h + 1) (fun x y => ?_) (hC (s.h + 1) 0 le_rfl (by norm_num)) (fun x y => ?_)
    (planeCov_fst (s.h + 1)) hB hB' hVs (vbound_zero hV') (fun j ζ hζ => ?_) k hY
  · rw [Fam.pairNorm_swap]; exact hC s.h 0 le_rfl (by norm_num) x y
  · unfold planeCov; split_ifs <;> rfl
  · have hs : Summable ((V j).term ζ) := Fam.summable_term_deg le_rfl hw (hV0.norm j) (N := 6)
      (fun i _ => by have := (hV.len j i).1; omega) hζ
    rw [Fam.sw_ev hs]
    exact aFun_ev_snd hr H.τ_pos.le hV hr' hV' rfl rfl hζ j

/-! ### 3. Homogeneous parts -/

/-- **Part of degree `d`** of the coefficient of `g ^ k`. -/
noncomputable def Pkd (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L) (τ : ℝ) (h : ℕ)
    (l : CanonLists M σ) (k d : ℕ) (Y : CLeg M.dim → ℝ) : ℝ :=
  (((kFam L (planeCov fam h) (chV T fam spec τ h l) k).degF d).ev Y).1

lemma kFam_norm0 (H : StepCtx M T L fam spec τ) {s : DI M L σ β} {B r : ℝ} {V : Fin 4 → Fam (Leg M.dim)}
    (hV : VertexOrders M T fam spec s τ B r V) (k : ℕ) :
    ∃ B' : ℝ, (kFam L (planeCov fam s.h) V k).NormLe s.A (cwt 0) B' := by
  obtain ⟨B', _, hnorm⟩ := exists_kFam_norm (σ := σ) (β := β) H (B := B) (ρ := 0) le_rfl
    (by have := H.τ_pos; linarith)
  exact ⟨B', hnorm s V hV.norm (fun j i => by have := (hV.len j i).1; omega) k⟩

lemma scale_bdd {Λ : Type} {ζ : Λ → ℝ} (hζ : ∃ R : ℝ, ∀ x, |ζ x| ≤ R) (t : ℝ) : ∃ R : ℝ, ∀ x, |t * ζ x| ≤ R := by
  obtain ⟨R, hR⟩ := hζ
  exact ⟨|t| * |R|, fun x => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hR x).trans (le_abs_self R)) (abs_nonneg t)⟩

theorem pkd_fst (H : TorCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) {s : DI M L σ β} {B r : ℝ}
    {V : Fin 4 → Fam (Leg M.dim)} (hB : 0 ≤ B) (hr : 0 < r) (hV : VertexOrders M T fam spec s τ B r V) (k : ℕ)
    {d : ℕ} (hd : d ≤ k + 2) {Y : CLeg M.dim → ℝ} (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) :
    (((kFam L (planeCov fam s.h) V k).degF d).ev Y).1 = Pkd T fam spec τ s.h s.l k d Y := by
  obtain ⟨B', r', hB', hr', _, hV'⟩ := chV_spec H.toStepCtx hσ s.h s.l
  obtain ⟨b, hb⟩ := kFam_norm0 H.toStepCtx hV k
  obtain ⟨b', hb'⟩ := kFam_norm0 H.toStepCtx hV' k
  exact Fam.degF_unique s.hA (fun y => one_le_cwt le_rfl y) hb le_rfl (fun y => one_le_cwt le_rfl y) hb'
    (fun i hi => (kFam_length _ hV.len k i hi).1) (fun i hi => (kFam_length _ hV'.len k i hi).1)
    (LinearMap.fst ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ) hY hY
    (fun t _ _ => pk_fst H hσ hB hr hV k (scale_bdd hY t)) hd

theorem pkd_snd (H : TorCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) {s : DI M L σ β} {B r : ℝ}
    {V : Fin 4 → Fam (Leg M.dim)} (hB : 0 ≤ B) (hr : 0 < r) (hV : VertexOrders M T fam spec s τ B r V) (k : ℕ)
    {d : ℕ} (hd : d ≤ k + 2) {Y : CLeg M.dim → ℝ} (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) :
    (((kFam L (planeCov fam s.h) V k).degF d).ev Y).2 = Pkd T fam spec τ (s.h + 1) s.l' k d Y := by
  obtain ⟨B', r', hB', hr', _, hV'⟩ := chV_spec H.toStepCtx hσ (s.h + 1) s.l'
  obtain ⟨b, hb⟩ := kFam_norm0 H.toStepCtx hV k
  obtain ⟨b', hb'⟩ := kFam_norm0 H.toStepCtx hV' k
  exact Fam.degF_unique s.hA (fun y => one_le_cwt le_rfl y) hb le_rfl (fun y => one_le_cwt le_rfl y) hb'
    (fun i hi => (kFam_length _ hV.len k i hi).1) (fun i hi => (kFam_length _ hV'.len k i hi).1)
    (LinearMap.snd ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ) hY hY
    (fun t _ _ => pk_snd H hσ hB hr hV k (scale_bdd hY t)) hd

/-- The coefficient is the sum of its homogeneous parts. -/
theorem pk_eq_sum (H : StepCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ) (l : CanonLists M σ) (k : ℕ)
    {Y : CLeg M.dim → ℝ} (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) :
    Pk T fam spec τ h l k Y = ∑ d ∈ Finset.range (k + 2 + 1), Pkd T fam spec τ h l k d Y := by
  obtain ⟨B', r', hB', hr', _, hV'⟩ := chV_spec H hσ h l
  obtain ⟨b', hb'⟩ := kFam_norm0 H hV' k
  unfold Pk
  have h1 := Fam.degF_ev_sum le_rfl (fun y => one_le_cwt le_rfl y) hb'
    (fun i hi => (kFam_length _ hV'.len k i hi).1) hY
  have h2 := congrArg Prod.fst h1
  rw [Prod.fst_sum] at h2
  exact h2

/-- Parts of the wrong parity vanish. -/
theorem pkd_parity (H : StepCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ) (l : CanonLists M σ) {k d : ℕ}
    (hd : d % 2 ≠ k % 2) (Y : CLeg M.dim → ℝ) : Pkd T fam spec τ h l k d Y = 0 := by
  obtain ⟨B', r', hB', hr', _, hV'⟩ := chV_spec H hσ h l
  unfold Pkd Fam.ev
  have h1 : ∀ i, ((kFam L (planeCov fam h) (chV T fam spec τ h l) k).degF d).term Y i = 0 := fun i => by
    unfold Fam.term
    have h2 : ((kFam L (planeCov fam h) (chV T fam spec τ h l) k).degF d).a i = 0 := by
      by_contra ha
      have h3 := (kFam_length (planeCov fam h) hV'.len k i.1 ha).2
      rw [i.2] at h3
      exact hd h3
    rw [h2, smul_zero]
  simp only [h1, tsum_zero]; rfl

lemma pkd_smul (h : ℕ) (l : CanonLists M σ) (k d : ℕ) (t : ℝ) (Y : CLeg M.dim → ℝ) :
    Pkd T fam spec τ h l k d (fun y => t * Y y) = t ^ d * Pkd T fam spec τ h l k d Y := by
  unfold Pkd
  rw [Fam.ev_smul_field (Fam.degF_homog _ _)]; rfl

/-- Linear maps that keep the coefficient keep its homogeneous parts. -/
lemma pkd_of_pk (H : StepCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ) (l : CanonLists M σ) (k : ℕ) {d : ℕ}
    (hd : d ≤ k + 2) {Y Y' : CLeg M.dim → ℝ} (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) (hY' : ∃ R : ℝ, ∀ y, |Y' y| ≤ R)
    (heq : ∀ t : ℝ, Pk T fam spec τ h l k (fun y => t * Y' y) = Pk T fam spec τ h l k fun y => t * Y y) :
    Pkd T fam spec τ h l k d Y' = Pkd T fam spec τ h l k d Y := by
  obtain ⟨B', r', hB', hr', _, hV'⟩ := chV_spec H hσ h l
  obtain ⟨b', hb'⟩ := kFam_norm0 H hV' k
  exact Fam.degF_unique le_rfl (fun y => one_le_cwt le_rfl y) hb' le_rfl (fun y => one_le_cwt le_rfl y) hb'
    (fun i hi => (kFam_length _ hV'.len k i hi).1) (fun i hi => (kFam_length _ hV'.len k i hi).1)
    (LinearMap.fst ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ) hY' hY (fun t _ _ => heq t) hd

lemma sigma_nonneg_of (H : StepCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) : 0 ≤ σ := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  by_contra hneg
  push Not at hneg
  have := mul_neg_of_neg_of_pos hneg hL
  linarith [H.τ_pos]

/-- **Adjoint invariance of the parts.** -/
theorem pkd_ad (H : TorCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ) {l : CanonLists M σ}
    (hl : l.IsInvariant T) (u : M.G) (k : ℕ) {d : ℕ} (hd : d ≤ k + 2) {Y : CLeg M.dim → ℝ}
    (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) : Pkd T fam spec τ h l k d (cAd T u Y) = Pkd T fam spec τ h l k d Y := by
  obtain ⟨B', r', hB', hr', _, hV'⟩ := chV_spec H.toStepCtx hσ h l
  have hb : ∃ R : ℝ, ∀ y, |cAd T u Y y| ≤ R := by
    obtain ⟨R, hR⟩ := hY; exact ⟨M.dim * R, fun y => abs_adAct_le H.frame u (fun b => hR _) y.2⟩
  refine pkd_of_pk H.toStepCtx hσ h l k hd hY hb fun t => ?_
  have h1 : (fun y => t * cAd T u Y y) = cAd T u fun y => t * Y y := by
    funext y; exact (adAct_smul u t _ y.2).symm
  rw [h1]
  exact kFam_ad hB' hr' H (sigma_nonneg_of H.toStepCtx hσ) hV' hl u k (scale_bdd hY t)

/-- **Square invariance of the parts.** -/
theorem pkd_turn (H : TorCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ) {l : CanonLists M σ}
    (hl : l.IsInvariant T) (g : Fin 8) (k : ℕ) {d : ℕ} (hd : d ≤ k + 2) {Y : CLeg M.dim → ℝ}
    (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) : Pkd T fam spec τ h l k d (cSq g Y) = Pkd T fam spec τ h l k d Y := by
  obtain ⟨B', r', hB', hr', _, hV'⟩ := chV_spec H.toStepCtx hσ h l
  have hb : ∃ R : ℝ, ∀ y, |cSq g Y y| ≤ R := by obtain ⟨R, hR⟩ := hY; exact ⟨R, fun y => hR _⟩
  exact pkd_of_pk H.toStepCtx hσ h l k hd hY hb fun t =>
    kFam_turn hB' hr' H hV' hl g k (scale_bdd hY t)

end Model

end PCMMassGap
