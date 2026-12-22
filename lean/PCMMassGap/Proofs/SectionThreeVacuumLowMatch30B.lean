-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumListMatch30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpEnd30B
public import PCMMassGap.Proofs.SectionThreeVacuumFullExp30B
public import PCMMassGap.Proofs.SectionThreeVacuumChartJet30B
public import PCMMassGap.Proofs.SectionThreeVacuumPoly30B
public import PCMMassGap.Proofs.SectionThreeVacuumBall30B
public import PCMMassGap.Proofs.SectionThreeVacuumAnchor30B
public import PCMMassGap.Proofs.SectionThreeVacuumScales30B
import Mathlib

/-!
# Section 3, the vacuum part: the short part of the logarithm is its canonical form

* `canon_poly`: by the canonical step the two expansions on a large torus have almost the same
  coefficients, as polynomials.
* `low_match`: the function `lowRest` has eight normalized derivatives of size `loss * 2 H'^(-2.1)`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Filter Classical
open VacData (ballLoad)

variable {M : PCMGroupRep} {σ : ℝ}

/-! ### 1. Fields on the ball, read on the torus -/

/-- The variable of the ball that a variable of the torus stands for, or zero. -/
noncomputable def VacData.ballVar (𝒟 : VacData M σ) (m : ℕ) (p : TorusSite m × Fin M.dim) :
    MvPolynomial ({x // x ∈ 𝒟.ball} × Fin M.dim) ℝ :=
  if h : cellLift p.1 ∈ 𝒟.ball then MvPolynomial.X (⟨cellLift p.1, h⟩, p.2) else 0

lemma VacData.eval_ballVar (𝒟 : VacData M σ) (m : ℕ) (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ)
    (p : TorusSite m × Fin M.dim) :
    MvPolynomial.eval (fun i => y i.1 i.2) (𝒟.ballVar m p) = 𝒟.extTor m y p := by
  unfold VacData.ballVar VacData.extTor VacData.extBall
  split_ifs with h
  · rw [MvPolynomial.eval_X]
  · simp

lemma VacData.ballVar_degree (𝒟 : VacData M σ) (m : ℕ) (p : TorusSite m × Fin M.dim) :
    (𝒟.ballVar m p).totalDegree ≤ 1 := by
  unfold VacData.ballVar
  split_ifs
  · exact (MvPolynomial.totalDegree_X _).le
  · simp

/-- A polynomial of the torus, evaluated on fields of the ball. -/
lemma VacData.eval_extTor (𝒟 : VacData M σ) (m : ℕ) (q : MvPolynomial (TorusSite m × Fin M.dim) ℝ)
    (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) :
    q.eval (𝒟.extTor m y) = (MvPolynomial.aeval (𝒟.ballVar m) q).eval fun i => y i.1 i.2 := by
  have h : (fun p => MvPolynomial.eval (fun i => y i.1 i.2) (𝒟.ballVar m p)) = 𝒟.extTor m y :=
    funext (𝒟.eval_ballVar m y)
  rw [eval_aeval_sub, h]

lemma VacData.abs_extTor_le (𝒟 : VacData M σ) (m : ℕ) {y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ}
    (hy : ∀ x a, |y x a| ≤ 1) (p : TorusSite m × Fin M.dim) : |𝒟.extTor m y p| ≤ 1 := by
  unfold VacData.extTor VacData.extBall
  split_ifs
  · exact hy _ _
  · simp

/-! ### 2. The canonical step -/

/-- The canonical step holds for the data of the regime. -/
lemma regime_step {hM : IsSimpleNonAbelianModel M} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    {K : O4Consts} {d0 : ℝ} : VacRegime M hM T K d0 σ fun 𝒟 _ =>
      𝒟.full.IsCanonicalStep 𝒟.lists' 𝒟.al 𝒟.ka ∧ 𝒟.lists'.IsInvariant 𝒟.T ∧ 𝒟.lists.IsInvariant 𝒟.T ∧
        𝒟.T = T ∧ 16 ≤ 𝒟.L ∧ 0 < 𝒟.b :=
  ⟨16, le_rfl, fun L hL neL hL₀ hk fam hK hr δ hδ hδ_le orb => ⟨0, 0, fun Cadm P hC hP ε hε =>
    ⟨1 + |blockGamma M L|, fun H' hH h b hb hb' => ⟨orb.step h, orb.lists_inv (h + 1), orb.lists_inv h, rfl, hL₀,
      by linarith [neg_abs_le (blockGamma M L)]⟩⟩⟩⟩

/-- On a large torus the difference of the two expansions is close to its constant term, on the unit cube. -/
lemma canon_coeff {𝒟 : VacData M σ} (h : 𝒟.full.IsCanonicalStep 𝒟.lists' 𝒟.al 𝒟.ka) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (m : ℕ) [NeZero m], 4 ≤ m → ∀ q q', 𝒟.FullExp m q → 𝒟.ListExp m q' →
      ∀ Y : TorusSite m → Fin M.dim → ℝ, (∀ x a, |Y x a| ≤ 1) → ∀ k,
        |((q k - q' k).eval fun p => Y p.1 p.2) - (q k - q' k).eval 0| ≤ C * Real.exp (-c * m) := by
  obtain ⟨scal, r₀, C, c, hr₀, hC, hc, h1⟩ := h
  refine ⟨2 * C, c, by positivity, hc, fun m _ hm q q' hq hq' Y hY k => ?_⟩
  have key : ∀ Z : TorusSite m → Fin M.dim → ℝ, (∀ x a, |Z x a| ≤ 1) →
      |((q k - q' k).eval fun p => Z p.1 p.2) - scal k| ≤ C * Real.exp (-c * m) := by
    intro Z hZ
    obtain ⟨r₁, hr₁, h2⟩ := hq.2 Z
    obtain ⟨d, hd, h3⟩ := h1 (min r₀ r₁) (lt_min hr₀ hr₁) (min_le_left _ _) m hm Z hZ
    have e1 := h2 (min r₀ r₁) (lt_min hr₀ hr₁) (min_le_right _ _)
    have e2 := hq'.2 Z
    have e3 : ExpandsTo (fun g => 𝒟.full.anchorLog m (min r₀ r₁) g Z - 𝒟.canonForm m g Z) d := by
      refine h3.congr_left fun g => ?_
      rfl
    have e4 := congrFun (e3.unique (e1.sub e2)) k
    rw [Pi.sub_apply] at e4
    rw [map_sub, ← e4]
    exact hd k
  have h0 := key 0 fun x a => by simp
  have hY' := key Y hY
  have h00 : (fun p : TorusSite m × Fin M.dim => (0 : TorusSite m → Fin M.dim → ℝ) p.1 p.2) = 0 := rfl
  rw [h00] at h0
  calc _ = |(((q k - q' k).eval fun p => Y p.1 p.2) - scal k) - ((q k - q' k).eval 0 - scal k)| := by
        congr 1; ring
    _ ≤ C * Real.exp (-c * m) + C * Real.exp (-c * m) := (abs_sub _ _).trans (add_le_add hY' h0)
    _ = _ := by ring

/-- **The two expansions agree in the limit of large periods**, on every ball of fields, with derivatives. -/
theorem canon_poly {𝒟 : VacData M σ} (h : 𝒟.full.IsCanonicalStep 𝒟.lists' 𝒟.al 𝒟.ka) (r : ℝ) {η : ℝ}
    (hη : 0 < η) : ∃ m₁ : ℕ, ∀ (m : ℕ) [NeZero m], m₁ ≤ m → ∀ q q', 𝒟.FullExp m q → 𝒟.ListExp m q' →
      JetLe (Metric.ball 0 r) η fun y => 𝒟.expValue m q y - 𝒟.expValue m q' y := by
  obtain ⟨C, c, hC, hc, h1⟩ := canon_coeff h
  obtain ⟨C', hC', h2⟩ := poly_jet {x // x ∈ 𝒟.ball} M.dim 16 r
  have hlim : Tendsto (fun m : ℕ => ∑ k : Fin 5, |𝒟.g ^ (k : ℕ)| * (C' * (C * Real.exp (-c * m)))) atTop
      (nhds 0) := by
    have h3 : Tendsto (fun m : ℕ => Real.exp (-c * m)) atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
    have h4 : Tendsto (fun m : ℕ => ∑ k : Fin 5, |𝒟.g ^ (k : ℕ)| * (C' * (C * Real.exp (-c * m)))) atTop
        (nhds (∑ k : Fin 5, |𝒟.g ^ (k : ℕ)| * (C' * (C * 0)))) :=
      tendsto_finsetSum _ fun k _ => ((h3.const_mul C).const_mul C').const_mul _
    simpa using h4
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 η hη)
  refine ⟨max m₁ 4, fun m _ hm q q' hq hq' => ?_⟩
  have hm4 : 4 ≤ m := (le_max_right _ _).trans hm
  have h5 : (fun y => 𝒟.expValue m q y - 𝒟.expValue m q' y) = fun y => ∑ k : Fin 5, 𝒟.g ^ (k : ℕ) *
      MvPolynomial.eval (fun i : {x // x ∈ 𝒟.ball} × Fin M.dim => y i.1 i.2)
        (MvPolynomial.aeval (𝒟.ballVar m) (q k - q' k) - MvPolynomial.C ((q k - q' k).eval 0)) := by
    funext y
    unfold VacData.expValue
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sub, ← 𝒟.eval_extTor m _ y, MvPolynomial.eval_C, map_sub, map_sub]
    ring
  rw [h5]
  refine (JetLe.sum Finset.univ fun k _ => (h2 _ ?_ (C * Real.exp (-c * m)) (by positivity) fun y hy =>
    ?_).const_mul _).mono (hm₁ m ((le_max_left _ _).trans hm)).le
  · refine (MvPolynomial.totalDegree_sub _ _).trans
      (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; norm_num))
    exact (totalDegree_aeval_le (𝒟.ballVar_degree m) _).trans
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le (hq.1 k) (hq'.1 k)))
  · rw [map_sub, ← 𝒟.eval_extTor m _ y, MvPolynomial.eval_C]
    exact h1 m hm4 q q' hq hq' (fun x a => 𝒟.extTor m y (x, a)) (fun x a => 𝒟.abs_extTor_le m hy _) k

/-! ### 3. The match -/

/-- `lowRest` is local, measurable, and has the symmetries of a bulk error with the ball as support. -/
theorem lowRest_shape (G_kp : KoteckyPreissFacts) (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) : VacRegime M hM T K d0 σ fun 𝒟 _ =>
      (ErrFamily.single 𝒟.ball ballLoad 𝒟.lowRest).Str 𝒟.R' 𝒟.Per := by
  refine ((lowAnchor_exact G_kp M hM T hT K d0 hσ).and (regime_step.and VacData.scales)).mono
    fun 𝒟 ε _ ⟨⟨a1, a2, a3, a4, _⟩, ⟨_, h2, _, h4, _⟩, hs⟩ => ?_
  have hR := hs.one_le_R'
  obtain ⟨k1, k2, k3, k4⟩ := kinBall_exact 𝒟
  obtain ⟨l1, l2, l3, l4⟩ := listBall_exact 𝒟 (h4 ▸ hT) h2 hR
  refine single_str _ _ (vac_ball_shape hR) (fun q q' h => ?_) ?_ (fun u v q => ?_) (fun g q => ?_)
    fun g => vac_ball_square _ g
  · unfold VacData.lowRest; rw [a1 q q' h, k1 q q' h, l1 q q' h]
  · exact (a2.sub measurable_const).add ((k2.const_mul _).add l2)
  · unfold VacData.lowRest; rw [a3, k3, l3]
  · unfold VacData.lowRest; rw [a4, k4, l4]

/-- **The short part of the logarithm at one anchor is its canonical form.** -/
theorem low_match (G_kp : KoteckyPreissFacts) (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) : VacRegime M hM T K d0 σ fun 𝒟 _ =>
      C8Bound M 𝒟.T latNorm 𝒟.t' {q | SmallOn M (4 * 𝒟.t') 𝒟.ball q} 𝒟.lowRest
        (𝒟.loss * (3 * 𝒟.H' ^ (-(21 / 10 : ℝ)))) := by
  refine ((lowRest_shape G_kp M hM T hT K d0 hσ).and ((chart_jet M hM T hT K d0 hσ).and
    ((full_expansion M hM T hT K d0 hσ).and ((list_expansion M hM T hT K d0 hσ).and
      ((low_vs_full G_kp M hM T hT K d0 hσ).and ((list_vs_full M hM T hT K d0 hσ).and
        (regime_step.and VacData.scales))))))).mono ?_
  rintro 𝒟 ε - ⟨hshape, hchart, hfull, hlist, ⟨m₁, h1⟩, ⟨m₂, h2⟩, ⟨hstep, -⟩, hs⟩
  have hH0 : 0 < 𝒟.H' := by linarith [hs.one_le_H']
  obtain ⟨m₃, h3⟩ := canon_poly hstep 𝒟.jetRad (Real.rpow_pos_of_pos hH0 (-(21 / 10 : ℝ)))
  set m := m₁ + m₂ + m₃ + 4 with hm
  have : NeZero m := ⟨by omega⟩
  obtain ⟨q, hq⟩ := hfull m (by omega)
  obtain ⟨q', hq'⟩ := hlist m (by omega)
  have hf : ∀ q, (ErrFamily.single 𝒟.ball ballLoad 𝒟.lowRest).bulk 𝒟.ball ballLoad q = 𝒟.lowRest q :=
    fun q => ite_eq_left ⟨rfl, rfl⟩
  refine hchart 𝒟.lowRest _ (fun q q' h => ?_) (fun u v q => ?_) ?_
  · have := hshape.bulk_local 𝒟.ball ballLoad q q' h
    rwa [hf, hf] at this
  · have := hshape.bulk_spin 𝒟.ball ballLoad u v q
    rwa [hf, hf] at this
  · have hsub : 𝒟.jetDom ⊆ Metric.ball 0 𝒟.jetRad := fun y hy => mem_ball_zero_iff.mpr hy.1
    have e1 := h1 m (by omega) q hq
    have e2 := h2 m (by omega) q' hq'
    have e3 := ((h3 m (by omega) q q' hq hq').subset hsub).const_mul (-1)
    refine JetLe.mono (((e1.add e2).add e3).congr fun y => ?_) (le_of_eq ?_)
    · unfold VacData.lowRest; ring
    · rw [abs_neg, abs_one]; ring

end PCMMassGap
