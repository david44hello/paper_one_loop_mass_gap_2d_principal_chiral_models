-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitTurn30B
import Mathlib

/-!
# Section 3, the canonical orbit: invariance of the coefficients

The coefficient families of the anchored vertex are determined by the vertex. So their values are invariant under the adjoint
action and under the square group. The law of the fluctuation is invariant as well. The coefficients on the torus are then
invariant, and the coefficients on `ℤ²` are their limits.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Invariance of a Gaussian law -/

/-- A measurable map whose transpose preserves the quadratic form of the covariance preserves the law. -/
lemma gaussian_map_eq {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {θ θ' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hθ : Measurable θ)
    (hadj : ∀ x t, ∑ i, θ x i * t i = ∑ i, x i * θ' t i)
    (hquad : ∀ t, (θ' t).ofLp ⬝ᵥ S *ᵥ (θ' t).ofLp = t.ofLp ⬝ᵥ S *ᵥ t.ofLp) :
    (multivariateGaussian 0 S).map θ = multivariateGaussian 0 S := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hin : ∀ x y : EuclideanSpace ℝ ι, inner ℝ x y = ∑ i, x i * y i := fun x y => by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have h1 : charFun ((multivariateGaussian 0 S).map θ) t = charFun (multivariateGaussian 0 S) (θ' t) := by
    rw [charFun_apply, charFun_apply, integral_map hθ.aemeasurable]
    · congr 1; funext x; rw [hin, hin, hadj]
    · refine Continuous.aestronglyMeasurable ?_
      fun_prop
  rw [h1, charFun_multivariateGaussian hS, charFun_multivariateGaussian hS, hquad]
  simp

section Model

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β : ℝ}

/-- The covariance matrix of the fluctuation in all colors. -/
noncomputable def covMat (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m d : ℕ) [NeZero m] :
    Matrix (TorusSite (m * L) × Fin d) (TorusSite (m * L) × Fin d) ℝ :=
  Matrix.of fun p p' => if p.2 = p'.2 then torusC fam h m p.1 p'.1 else 0

lemma covMat_quad (h m d : ℕ) [NeZero m] (t : TorusSite (m * L) × Fin d → ℝ) :
    t ⬝ᵥ covMat fam h m d *ᵥ t = ∑ x : TorusSite (m * L), ∑ y : TorusSite (m * L),
      torusC fam h m x y * ∑ a : Fin d, t (x, a) * t (y, a) := by
  have h1 : ∀ (x : TorusSite (m * L)) (a : Fin d), (covMat fam h m d *ᵥ t) (x, a) =
      ∑ y : TorusSite (m * L), torusC fam h m x y * t (y, a) := fun x a => by
    change ∑ p : TorusSite (m * L) × Fin d, (if a = p.2 then torusC fam h m x p.1 else 0) * t p = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ a]
    simp
  change ∑ p : TorusSite (m * L) × Fin d, t p * (covMat fam h m d *ᵥ t) p = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => by ring

/-- The folded covariance with arbitrary lifts. -/
lemma torusC_lift (hL : 6 ≤ L) (h m : ℕ) [NeZero m] (a b : LatticeSite) :
    torusC fam h m (projTorus (m * L) a) (projTorus (m * L) b) =
      ∑' k : LatticeSite, fam.C_ker h a (latAdd b (latScale ((m * L : ℕ) : ℤ) k)) := by
  set n : ℕ := m * L with hn
  have e : ∀ x : LatticeSite, x = latAdd (liftSite (projTorus n x)) (latScale (n : ℤ) (x.1 / n, x.2 / n)) := fun x => by
    unfold latAdd latScale liftSite projTorus
    ext
    · simp only [ZMod.val_intCast]; have := Int.emod_add_mul_ediv x.1 n; linarith
    · simp only [ZMod.val_intCast]; have := Int.emod_add_mul_ediv x.2 n; linarith
  set ja : LatticeSite := (a.1 / n, a.2 / n)
  set jb : LatticeSite := (b.1 / n, b.2 / n)
  unfold torusC
  rw [← (trE (jb.1 - ja.1, jb.2 - ja.2)).tsum_eq]
  refine tsum_congr fun k => ?_
  -- both arguments are moved by the same multiple of the period
  have hs : ∀ j : LatticeSite, latScale (n : ℤ) j = latScale (L : ℤ) (latScale (m : ℤ) j) := fun j => by
    unfold latScale; rw [hn]; push_cast; ext <;> simp only <;> ring
  have h1 := C_shift fam hL h (liftSite (projTorus n a)) (latAdd (liftSite (projTorus n b))
    (latScale (n : ℤ) ((trE (jb.1 - ja.1, jb.2 - ja.2)) k))) (latScale (m : ℤ) ja)
  rw [← h1, ← hs]
  have h2 : latAdd (liftSite (projTorus n a)) (latScale (n : ℤ) ja) = a := (e a).symm
  have h3 : latAdd (latAdd (liftSite (projTorus n b)) (latScale (n : ℤ) ((trE (jb.1 - ja.1, jb.2 - ja.2)) k)))
      (latScale (n : ℤ) ja) = latAdd b (latScale (n : ℤ) k) := by
    conv_rhs => rw [e b]
    change latAdd (latAdd _ (latScale (n : ℤ) (latAdd k (jb.1 - ja.1, jb.2 - ja.2)))) _ = _
    unfold latAdd latScale
    ext <;> simp only [jb] <;> ring
  rw [h2, h3]

lemma torusC_turn (hL : 6 ≤ L) (h m : ℕ) [NeZero m] (g : Fin 8) (x y : TorusSite (m * L)) :
    torusC fam h m (fineTurn m L g x) (fineTurn m L g y) = torusC fam h m x y := by
  rw [← projTorus_cen x, ← projTorus_cen y, proj_tF, proj_tF, torusC_lift hL, torusC_lift hL,
    ← (tCE g).tsum_eq]
  refine tsum_congr fun k => ?_
  have h1 : latAdd (tF L g (cen y)) (latScale ((m * L : ℕ) : ℤ) (tC g k)) =
      tF L g (latAdd (cen y) (latScale ((m * L : ℕ) : ℤ) k)) := by
    have hs : ∀ j : LatticeSite, latScale ((m * L : ℕ) : ℤ) j = latScale (L : ℤ) (latScale (m : ℤ) j) := fun j => by
      unfold latScale; push_cast; ext <;> simp only <;> ring
    rw [hs, hs, tF_add]
    congr 2
    fin_cases g <;> simp [tC, squareAct, latScale]
  change fam.C_ker h (tF L g (cen x)) (latAdd (tF L g (cen y)) (latScale ((m * L : ℕ) : ℤ) (tC g k))) = _
  rw [h1, (fam_square_inv fam hL g h).2.1]

/-! ### 2. The coefficients of the vertex are determined -/

variable {s : DI M L σ β} {B r : ℝ} {V : Fin 4 → Fam (Leg M.dim)}

/-- Equal vertices have equal coefficients. -/
lemma VertexOrders.ev_eq (hr : 0 < r) (hτ : 0 ≤ τ) (h : VertexOrders M T fam spec s τ B r V)
    {ζ ζ' : Leg M.dim → ℝ} (hζ : ∃ R : ℝ, ∀ x, |ζ x| ≤ R) (hζ' : ∃ R : ℝ, ∀ x, |ζ' x| ≤ R) {g₀ : ℝ} (hg₀ : 0 < g₀)
    (heq : ∀ g, 0 < g → g ≤ g₀ → aFun M T fam spec s.h s.l g ζ' = aFun M T fam spec s.h s.l g ζ) (j : Fin 4) :
    ((V j).ev ζ').1 = ((V j).ev ζ).1 := by
  obtain ⟨R₁, hR₁⟩ := hζ
  obtain ⟨R₂, hR₂⟩ := hζ'
  set S : ℝ := |R₁| + |R₂| + 1 with hS
  have hS1 : 1 ≤ S := by rw [hS]; linarith [abs_nonneg R₁, abs_nonneg R₂]
  have hS0 : 0 < S := by linarith
  have hb1 : ∀ x, |ζ x| ≤ S := fun x => ((hR₁ x).trans (le_abs_self _)).trans (by linarith [abs_nonneg R₂])
  have hb2 : ∀ x, |ζ' x| ≤ S := fun x => ((hR₂ x).trans (le_abs_self _)).trans (by linarith [abs_nonneg R₁])
  have hw : ∀ x, 1 ≤ lwt (d := M.dim) L τ 0 x := fun x => one_le_lwt L hτ 0 x
  set t₀ : ℝ := min (min 1 g₀) (r / S) with ht₀
  have ht₀0 : 0 < t₀ := lt_min (lt_min one_pos hg₀) (div_pos hr hS0)
  have hexp : ∀ ζ₁ : Leg M.dim → ℝ, (∀ x, |ζ₁ x| ≤ S) → ∀ t, 0 < t → t ≤ t₀ →
      |aFun M T fam spec s.h s.l t ζ₁ - ∑ j : Fin 4, t ^ ((j : ℕ) + 1) * ((V j).ev ζ₁).1| ≤ B * (t ^ 5 * S ^ 7) := by
    intro ζ₁ hζ₁ t ht htt
    have h1 := h.exp ζ₁ t S ht (htt.trans ((min_le_left _ _).trans (min_le_left _ _))) hS1 (fun x => by
      rw [abs_mul, abs_of_pos ht]
      calc t * |ζ₁ x| ≤ r / S * S := mul_le_mul (htt.trans (min_le_right _ _)) (hζ₁ x) (abs_nonneg _) (by positivity)
        _ = r := div_mul_cancel₀ _ hS0.ne')
      (fun x => (hζ₁ x).trans (le_mul_of_one_le_right hS0.le (hw x))) ⟨S, hζ₁⟩
    refine le_trans (le_trans (le_of_eq ?_) (norm_fst_le _)) h1
    rw [Real.norm_eq_abs, Prod.fst_sub, Prod.fst_sum]; rfl
  -- the difference is a polynomial of order five
  set c : ℕ → ℝ := fun i => if hi : 1 ≤ i ∧ i ≤ 4 then
    ((V ⟨i - 1, by omega⟩).ev ζ').1 - ((V ⟨i - 1, by omega⟩).ev ζ).1 else 0 with hc
  have h2 := coeffs_zero_of_order (J := 4) (k := 5) c ht₀0 (C := 2 * B * S ^ 7) fun t ht htt => by
    have e1 := hexp ζ hb1 t ht htt
    have e2 := hexp ζ' hb2 t ht htt
    rw [heq t ht (htt.trans ((min_le_left _ _).trans (min_le_right _ _)))] at e2
    have e3 : ∑ i ∈ Finset.range (4 + 1), t ^ i * c i =
        (aFun M T fam spec s.h s.l t ζ - ∑ j : Fin 4, t ^ ((j : ℕ) + 1) * ((V j).ev ζ).1) -
          (aFun M T fam spec s.h s.l t ζ - ∑ j : Fin 4, t ^ ((j : ℕ) + 1) * ((V j).ev ζ').1) := by
      rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.sum_range]
      have : c 0 = 0 := by simp [hc]
      rw [this, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : c ((j : ℕ) + 1) = ((V j).ev ζ').1 - ((V j).ev ζ).1 := by
        simp only [hc]
        rw [dite_eq_left (show 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ 4 from ⟨by omega, by omega⟩)]
        rfl
      rw [this]; ring
    rw [e3]
    refine (abs_sub _ _).trans ((add_le_add e1 e2).trans (le_of_eq (by ring)))
  have h3 := h2 ((j : ℕ) + 1) (by omega) (by omega)
  simp only [hc] at h3
  rw [dite_eq_left (show 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ 4 from ⟨by omega, by omega⟩)] at h3
  exact sub_eq_zero.mp h3

/-- Turn by the adjoint action. -/
noncomputable def adFld (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (u : M.G) (ζ : Leg M.dim → ℝ) :
    Leg M.dim → ℝ
  | .inl p => adAct T u (fun b => ζ (.inl (p.1, b))) p.2
  | .inr p => adAct T u (fun b => ζ (.inr (p.1, b))) p.2

omit [NeZero L] in
lemma abs_adCoord_le (hT : IsLieFrame M T) (u : M.G) (a b : Fin M.dim) : |adCoord M T u a b| ≤ 1 := by
  have h1 := sum_adAct_mul hT u (Pi.single b 1) (Pi.single b 1)
  have h2 : ∀ a, adAct T u (Pi.single b 1) a = adCoord M T u a b := fun a => by unfold adAct; simp [Pi.single_apply]
  simp only [h2] at h1
  have h3 : ∑ a : Fin M.dim, (Pi.single b (1 : ℝ) : Fin M.dim → ℝ) a * (Pi.single b (1 : ℝ) : Fin M.dim → ℝ) a = 1 := by
    simp [Pi.single_apply]
  rw [h3] at h1
  have h4 := Finset.single_le_sum (f := fun a => adCoord M T u a b * adCoord M T u a b)
    (fun a _ => mul_self_nonneg _) (Finset.mem_univ a)
  rw [h1] at h4
  exact abs_le_of_sq_le_sq (by nlinarith) zero_le_one

omit [NeZero L] in
lemma abs_adAct_le (hT : IsLieFrame M T) (u : M.G) {x : Fin M.dim → ℝ} {R : ℝ} (hx : ∀ b, |x b| ≤ R) (a : Fin M.dim) :
    |adAct T u x a| ≤ M.dim * R := by
  unfold adAct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _b : Fin M.dim, R := Finset.sum_le_sum fun b _ => by
        rw [abs_mul]
        calc _ ≤ 1 * R := mul_le_mul (abs_adCoord_le hT u a b) (hx b) (abs_nonneg _) zero_le_one
          _ = R := one_mul R
    _ = _ := by simp

omit [NeZero L] in
lemma adFld_bdd (hT : IsLieFrame M T) (u : M.G) {ζ : Leg M.dim → ℝ} (hζ : ∃ R : ℝ, ∀ x, |ζ x| ≤ R) :
    ∃ R : ℝ, ∀ x, |adFld T u ζ x| ≤ R := by
  obtain ⟨R, hR⟩ := hζ
  exact ⟨M.dim * R, fun x => by rcases x with p | p <;> exact abs_adAct_le hT u (fun b => hR _) _⟩

omit [NeZero L] in
lemma twoSided_ad (hT : IsLieFrame M T) (u : M.G) (ζ : Leg M.dim → ℝ) (g : ℝ) :
    TwoSided T u u⁻¹ (fun x => g * ζ x) (fun x => g * adFld T u ζ x) where
  c Y := by
    unfold pV
    rw [rho_inv_oc, ← expMat_adAct hT]
    congr 1; funext a
    exact (adAct_smul u g _ a).symm
  f x a := (adAct_smul u g _ a).symm

/-- Coefficients of the vertex and the adjoint action. -/
lemma VertexOrders.ev_ad (H₀ : StepCtx M T L fam spec τ) (hr : 0 < r) (hσ : 0 ≤ σ)
    (h : VertexOrders M T fam spec s τ B r V) (hl : s.l.IsInvariant T) (u : M.G) {ζ : Leg M.dim → ℝ}
    (hζ : ∃ R : ℝ, ∀ x, |ζ x| ≤ R) (j : Fin 4) : ((V j).ev (adFld T u ζ)).1 = ((V j).ev ζ).1 := by
  obtain ⟨r₁, hr₁, htube⟩ := exists_tube (fam := fam) (spec := spec) s.h H₀
  obtain ⟨R, hR⟩ := hζ
  have hR1 : 0 < |R| + 1 := by positivity
  refine h.ev_eq hr H₀.τ_pos.le ⟨R, hR⟩ (adFld_bdd H₀.frame u ⟨R, hR⟩) (g₀ := r₁ / (|R| + 1)) (by positivity)
    (fun g hg hgg => ?_) j
  have hsm : ∀ x, |g * ζ x| ≤ r₁ := fun x => by
    rw [abs_mul, abs_of_pos hg]
    calc g * |ζ x| ≤ r₁ / (|R| + 1) * (|R| + 1) := mul_le_mul hgg ((hR x).trans (by linarith [le_abs_self R]))
          (abs_nonneg _) (by positivity)
      _ = r₁ := div_mul_cancel₀ _ hR1.ne'
  obtain ⟨e1, e2, e3⟩ := parts_two_sided s.h H₀ (twoSided_ad H₀.frame u ζ g) ⟨r₁, hsm⟩ (htube _ hsm) hσ hl
  unfold aFun
  rw [e1, e2, e3]

/-- Coefficients of the vertex and the square group. -/
lemma VertexOrders.ev_turn (H₀ : StepCtx M T L fam spec τ) (hr : 0 < r)
    (h : VertexOrders M T fam spec s τ B r V) (hl : s.l.IsInvariant T) (g₀ : Fin 8) {ζ : Leg M.dim → ℝ}
    (hζ : ∃ R : ℝ, ∀ x, |ζ x| ≤ R) (j : Fin 4) : ((V j).ev (sqFld L g₀ ζ)).1 = ((V j).ev ζ).1 := by
  obtain ⟨R, hR⟩ := hζ
  refine h.ev_eq hr H₀.τ_pos.le ⟨R, hR⟩ ⟨R, fun x => by rcases x with p | p <;> exact hR _⟩ (g₀ := 1) one_pos
    (fun g hg hgg => ?_) j
  have hfld : (fun x => g * sqFld L g₀ ζ x) = sqFld L g₀ fun x => g * ζ x := by
    funext x; rcases x with p | p <;> rfl
  obtain ⟨e1, e2, e3⟩ := parts_turn (fam := fam) (spec := spec) s.h g₀ (fun x => g * ζ x) H₀ hl
  unfold aFun
  rw [hfld, e1, e2, e3]

end Model

end PCMMassGap
