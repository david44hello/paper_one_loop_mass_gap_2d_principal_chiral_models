-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExpLoc30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpWin30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpTay30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpPoly30B
import Mathlib

/-!
# Section 3, the vacuum part: the vertices on good fields

* `vacx_short_full_proof`: at small fields the vertices with cut kernels and with complete kernels differ by `exp(-c R)`.
* `vacx_angle`: the predicted angles near the anchor are small against the cutoffs.
* `vacx_good_of`: the comparison `vacx_good` at one period. The remainder of the Taylor expansion of the short vertices has
  eight derivatives, and what is left is a polynomial in the coarse field, so it is enough to bound it on the unit cube.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical Filter

variable {M : PCMGroupRep} {σ : ℝ}

/-! ### 1. Two inputs -/

/-! ### 2. Polynomials in the field on the ball -/

section Poly

variable (𝒟 : VacData M σ) (m : ℕ) [NeZero m]

/-- The variable of the ball that a variable of the torus stands for, or zero. -/
noncomputable def VacData.extVar (p : TorusSite m × Fin M.dim) :
    MvPolynomial ({x // x ∈ 𝒟.ball} × Fin M.dim) ℝ :=
  if h : cellLift p.1 ∈ 𝒟.ball then MvPolynomial.X (⟨cellLift p.1, h⟩, p.2) else 0

variable {𝒟 m}

omit [NeZero m] in
lemma vacx_eval_extVar (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) (p : TorusSite m × Fin M.dim) :
    MvPolynomial.eval (fun i => y i.1 i.2) (𝒟.extVar m p) = 𝒟.extTor m y p := by
  unfold VacData.extVar VacData.extTor VacData.extBall
  split_ifs with h
  · rw [MvPolynomial.eval_X]
  · simp

omit [NeZero m] in
lemma vacx_extVar_degree (p : TorusSite m × Fin M.dim) : (𝒟.extVar m p).totalDegree ≤ 1 := by
  unfold VacData.extVar
  split_ifs
  · exact (MvPolynomial.totalDegree_X _).le
  · simp

/-- A polynomial of the torus is a polynomial in the field on the ball. -/
lemma vacx_poly_ext (q : MvPolynomial (TorusSite m × Fin M.dim) ℝ) :
    ∃ q' : MvPolynomial ({x // x ∈ 𝒟.ball} × Fin M.dim) ℝ, q'.totalDegree ≤ q.totalDegree ∧
      ∀ y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ, (q'.eval fun i => y i.1 i.2) = q.eval (𝒟.extTor m y) := by
  refine ⟨MvPolynomial.aeval (𝒟.extVar m) q, totalDegree_aeval_le vacx_extVar_degree q, fun y => ?_⟩
  rw [eval_aeval_sub]
  exact congrArg (fun z => MvPolynomial.eval z q) (funext (vacx_eval_extVar y))

/-- The polynomials of the vertices are polynomials in the field on the ball. -/
lemma vacx_polAt_poly {β τ B r : ℝ} {V : Fin 4 → Fam (Leg M.dim)} (hV : 𝒟.IsCoef β τ B r V) (hτ : 0 ≤ τ) (O : TorusSite m)
    (Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)) :
    ∃ q : MvPolynomial ({x // x ∈ 𝒟.ball} × Fin M.dim) ℝ, q.totalDegree ≤ 6 ∧
      ∀ y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ, (q.eval fun i => y i.1 i.2) = 𝒟.polAt m V y O Z := by
  obtain ⟨s, -, -, hV⟩ := hV
  have h1 : ∀ j : Fin 4, ∃ q : MvPolynomial (TorusSite m × Fin M.dim) ℝ, q.totalDegree ≤ 6 ∧
      ∀ Y : TorusSite m × Fin M.dim → ℝ, q.eval Y =
        ((V j).ev fun x => Sum.elim Y (fun q => Z q) (legCls 𝒟.L m (cen O) x)).1 := fun j => by
    obtain ⟨J, _, p, l, h2, h3⟩ := coef_polyIn (m := m) hV hτ (cen O) j
    refine ⟨∑ k, MvPolynomial.C (mprod (fun q => Z q) (l k)) * p k, ?_, fun Y => ?_⟩
    · refine MvPolynomial.totalDegree_finsetSum_le fun k _ => (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      have := h2 k; omega
    · refine Eq.trans ?_ (h3 Y fun q => Z q).symm
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, MvPolynomial.eval_C, mul_comm]
  choose q hq1 hq2 using h1
  obtain ⟨q', h2, h3⟩ := vacx_poly_ext (𝒟 := 𝒟) (∑ j : Fin 4, MvPolynomial.C (𝒟.g ^ ((j : ℕ) + 1)) * q j)
  refine ⟨q', h2.trans ?_, fun y => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun k _ => (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hq1 k
  · rw [h3, map_sum]
    unfold VacData.polAt
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, MvPolynomial.eval_C, hq2, legCls_eq]
    rfl

end Poly

/-! ### 3. The embedding of the field and of the scale -/

section Embed

variable (𝒟 : VacData M σ) (m : ℕ) [NeZero m]

/-- The field on the ball as a field on the torus with the extra site, as a linear map. -/
noncomputable def VacData.embL : ({x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) →L[ℝ] WinE M m :=
  ContinuousLinearMap.pi fun o => match o with
    | some x => if h : cellLift x ∈ 𝒟.ball then
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {x // x ∈ 𝒟.ball} => Fin M.dim → ℝ) ⟨cellLift x, h⟩ else 0
    | none => 0

/-- The constant `p` at the extra site. -/
def VacData.embC (_𝒟 : VacData M σ) (m : ℕ) (p : ℝ) : WinE M m := fun o => match o with
  | some _ => 0
  | none => fun _ => p

variable {𝒟 m}

omit [NeZero m] in
lemma vacx_embL_some (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) (x : TorusSite m) :
    𝒟.embL m y (some x) = 𝒟.torY m y x := by
  funext a
  change ((if h : cellLift x ∈ 𝒟.ball then ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : {x // x ∈ 𝒟.ball} => Fin M.dim → ℝ) ⟨cellLift x, h⟩ else 0) y) a = 𝒟.extBall y (cellLift x) a
  unfold VacData.extBall
  by_cases h : cellLift x ∈ 𝒟.ball
  · rw [dite_eq_left h, dite_eq_left h]; rfl
  · rw [dite_eq_right h, dite_eq_right h]; rfl

omit [NeZero m] in
lemma vacx_embL_none (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) : 𝒟.embL m y none = 0 := rfl

lemma vacx_embL_norm : ‖𝒟.embL m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun o => ?_
  rcases o with _ | x
  · rw [vacx_embL_none, norm_zero]; exact norm_nonneg y
  · rw [vacx_embL_some]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun a => ?_
    change ‖𝒟.extBall y (cellLift x) a‖ ≤ ‖y‖
    unfold VacData.extBall
    split_ifs with h
    · exact (norm_le_pi_norm (y ⟨_, h⟩) a).trans (norm_le_pi_norm y _)
    · rw [Pi.zero_apply, norm_zero]; exact norm_nonneg y

lemma vacx_embC_norm {p : ℝ} (hp : 0 ≤ p) : ‖𝒟.embC m p‖ ≤ p := by
  refine (pi_norm_le_iff_of_nonneg hp).mpr fun o => ?_
  rcases o with _ | x
  · refine (pi_norm_le_iff_of_nonneg hp).mpr fun _ => ?_
    change ‖p‖ ≤ p
    rw [Real.norm_of_nonneg hp]
  · change ‖(0 : Fin M.dim → ℝ)‖ ≤ p
    rw [norm_zero]; exact hp

end Embed

/-- Precomposition with an affine contraction. -/
lemma vacx_jet_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : F → ℝ} {D : Set E} {D' : Set F} {K : ℝ} (hh : JetLe D' K h) (Λ : E →L[ℝ] F) (hΛ : ‖Λ‖ ≤ 1) (c : F)
    (hD : ∀ y ∈ D, Λ y + c ∈ D') : JetLe D K fun y => h (Λ y + c) := by
  intro y hy
  have h1 := hh _ (hD y hy)
  have hsh : ContDiffAt ℝ 8 (fun z => h (z + c)) (Λ y) := ContDiffAt.comp (Λ y) h1.1 (contDiffAt_id.add contDiffAt_const)
  refine ⟨hsh.comp y Λ.contDiff.contDiffAt, fun k hk => ?_⟩
  have h2 := spin_comp_linear Λ (x := y) hsh hk
  refine h2.trans ?_
  rw [iteratedFDeriv_comp_add_right]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hΛ)).trans (h1.2 k hk)

lemma vacx_jet_congr_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : E → ℝ} {D : Set E} {K : ℝ}
    (hD : IsOpen D) (h : JetLe D K f) (hf : ∀ y ∈ D, f' y = f y) : JetLe D K f' :=
  vacx_jet_iff.mpr fun y hy => envv_jet_congr (vacx_jet_iff.mp h y hy) (by
    filter_upwards [hD.mem_nhds hy] with z hz using hf z hz)

/-! ### 4. The cutoffs are one -/

lemma vacx_angleCut_one {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {ξ : Fin d → ℝ} (h : ∀ a, |ξ a| ≤ ρ / (d + 1)) :
    StepModel.angleCut ρ ξ = 1 := by
  unfold StepModel.angleCut
  refine Real.smoothTransition.one_of_one_le ?_
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : ∑ a, ξ a ^ 2 ≤ d * (ρ / (d + 1)) ^ 2 := by
    calc ∑ a, ξ a ^ 2 ≤ ∑ _a : Fin d, (ρ / (d + 1)) ^ 2 := Finset.sum_le_sum fun a _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h a) 2
      _ = _ := by simp
  have h2 : (d : ℝ) * (ρ / (d + 1)) ^ 2 ≤ ρ ^ 2 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have : (d : ℝ) ≤ (d + 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ρ]
  have h3 : (∑ a, ξ a ^ 2) / ρ ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (h1.trans h2)
  linarith

/-! ### 5. The comparison at one period -/

/-- The numbers used at one period. `s` is the size of the window, `Nl` the number of vertices at one anchor. -/
structure GoodNums (𝒟 : VacData M σ) (B r C C₆ Nl s : ℝ) : Prop where
  s_pos : 0 < s
  g_pos : 0 < 𝒟.g
  g_le : 𝒟.g ≤ 1
  g_sq : 𝒟.b = (𝒟.g ^ 2)⁻¹
  pn_one : 1 ≤ 𝒟.pn
  rad_one : 1 ≤ 𝒟.jetRad
  step : 2 * 𝒟.g / s ≤ 1
  step' : 2 * 𝒟.g / s * (𝒟.jetRad + 𝒟.pn) ≤ 1
  gr : 𝒟.g * (1 + 𝒟.pn) ≤ r
  Nl_nonneg : 0 ≤ Nl
  C_nonneg : 0 ≤ C
  noise : 𝒟.g * 𝒟.pn ≤ 𝒟.R * 𝒟.t / (2 * (M.dim + 1))
  cut : 2 * 𝒟.R / 𝒟.L + 2 ≤ 𝒟.R'
  final : 9 * (Nl * (C * (𝒟.R : ℝ) ^ 12 * (𝒟.b * s ^ 3))) * ((2 * 𝒟.g / s) ^ 7 * (𝒟.jetRad + 𝒟.pn) ^ 7) +
    C₆ * 𝒟.jetRad ^ 6 * (9 * (Nl * (C * (𝒟.R : ℝ) ^ 12 * (𝒟.b * s ^ 3))) *
      ((2 * 𝒟.g / s) ^ 7 * (𝒟.jetRad + 𝒟.pn) ^ 7) + 𝒟.H' ^ (-(5 / 2 : ℝ)) + B * (𝒟.g ^ 5 * (1 + 𝒟.pn) ^ 7)) ≤
        𝒟.H' ^ (-(9 / 4 : ℝ))

/-- **Good fields, at one period.** -/
theorem vacx_good_of {𝒟 : VacData M σ} {β τ B r C C₆ Nl s : ℝ} {V : Fin 4 → Fam (Leg M.dim)} {m : ℕ} [NeZero m]
    (hF : 𝒟.FrameOK β) (hV : 𝒟.IsCoef β τ B r V) (hτ : 0 ≤ τ) (hL6 : 6 ≤ 𝒟.L) (hN : GoodNums 𝒟 B r C C₆ Nl s)
    (hwin : ∀ (z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)), (∀ p, |z p| ≤ 1) → ∀ w : WinE M m, ‖w‖ < s →
      ∀ i : StepModel.VacIdx m 𝒟.L, EnvJet (fun w => 𝒟.model.vertex m 𝒟.b (cfgE 𝒟.T w) (𝒟.fldE m z w) i) w s⁻¹
        (C * (𝒟.R : ℝ) ^ 12 * (𝒟.b * s ^ 3)))
    (hC₆ : ∀ {S : Type} [Fintype S] {d : ℕ} (p : MvPolynomial (S × Fin d) ℝ), p.totalDegree ≤ 6 → ∀ η ρ : ℝ, 0 ≤ η →
      1 ≤ ρ → (∀ y : S → Fin d → ℝ, (∀ x a, |y x a| ≤ 1) → |p.eval fun i => y i.1 i.2| ≤ η) →
      JetLe (Metric.ball 0 ρ) (C₆ * ρ ^ 6 * η) fun y : S → Fin d → ℝ => p.eval fun i => y i.1 i.2)
    (hcard : ∀ O : TorusSite m, ((Finset.univ.filter fun i : StepModel.VacIdx m 𝒟.L =>
      StepModel.vacAnchor m i = O).card : ℝ) ≤ Nl)
    (hm : 2 ^ 12 * (𝒟.R' + 1) ≤ m)
    (hshort : ∀ y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ, (∀ x a, |y x a| ≤ 1) →
      ∀ Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim), (∀ p, |Z p| ≤ 𝒟.pn) → ∀ O : TorusSite m,
        |anchorAt m 𝒟.model 𝒟.b (𝒟.torV m y) Z O - anchorAt m 𝒟.full 𝒟.b (𝒟.torV m y) Z O| ≤ 𝒟.H' ^ (-(5 / 2 : ℝ)))
    (hangle : ∀ y ∈ 𝒟.jetDom, ∀ O ∈ 𝒟.nearTor m, ∀ x ∈ 𝒟.regTor m O, ∀ a,
      |𝒟.model.predMean m (𝒟.torV m y) x a| ≤ 𝒟.R * 𝒟.t / (2 * (M.dim + 1)))
    {O : TorusSite m} (hO : O ∈ 𝒟.nearTor m) {Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)}
    (hZ : Z ∈ 𝒟.goodZ m O) :
    JetLe 𝒟.jetDom (𝒟.H' ^ (-(9 / 4 : ℝ))) fun y => 𝒟.cutAt m y O Z - 𝒟.polAt m V y O (𝒟.cutZ m O Z) := by
  have hs := hN.s_pos
  have hg := hN.g_pos
  have hpn0 : 0 < 𝒟.pn := by linarith [hN.pn_one]
  have hRt : 0 < (𝒟.R : ℝ) * 𝒟.t := mul_pos (by
    have := hF.nums.one_le_R'; have := hF.nums.R'_le; exact_mod_cast (by omega : 0 < 𝒟.R)) hF.nums.t_pos
  have hdim : (0 : ℝ) < 2 * (M.dim + 1) := by positivity
  set Z' := 𝒟.cutZ m O Z with hZ'
  have hZ'le : ∀ p, |Z' p| ≤ 𝒟.pn := fun p => by
    by_cases hp : p.1 ∈ 𝒟.regTor m O
    · rw [hZ', VacData.cutZ_of_mem hp]; exact hZ p hp
    · rw [hZ', VacData.cutZ_of_notMem hp, abs_zero]; exact hpn0.le
  have hsq : Real.sqrt 𝒟.b * 𝒟.g = 1 := by
    have h1 : 𝒟.b ≠ 0 := by rw [hN.g_sq]; positivity
    have h2 : 0 ≤ 𝒟.b := by rw [hN.g_sq]; positivity
    unfold VacData.g
    rw [← Real.sqrt_mul h2, mul_inv_cancel₀ h1, Real.sqrt_one]
  have hgeq : Real.sqrt 𝒟.b⁻¹ = 𝒟.g := rfl
  -- 1. the cutoffs are one
  have hcut : ∀ y ∈ 𝒟.jetDom, 𝒟.cutAt m y O Z = anchorAt m 𝒟.model 𝒟.b (𝒟.torV m y) Z' O := by
    intro y hy
    unfold VacData.cutAt anchorAt
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : StepModel.vacAnchor m i = O
    · rw [ite_eq_left hi, ite_eq_left hi, vacx_cutV_local hF hm, hi]
      change (∏ x ∈ _, StepModel.angleCut (𝒟.R * 𝒟.t) (𝒟.model.angle m 𝒟.b (𝒟.torV m y) Z' x)) * _ = _
      rw [Finset.prod_eq_one fun x hx => ?_, one_mul]
      obtain ⟨z, hz1, hz2⟩ := (Finset.mem_filter.mp hx).2
      have hxreg : x ∈ 𝒟.regTor m O := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hi, ← hz1]
        refine (spin_block_dist_div z x).trans (le_trans ?_ hN.cut)
        exact Nat.add_le_add_right (Nat.div_le_div_right hz2) 2
      refine vacx_angleCut_one hRt fun a => ?_
      have h1 := hangle y hy O hO x hxreg a
      have h2 : |Real.sqrt 𝒟.b⁻¹ * Z' (x, a)| ≤ 𝒟.R * 𝒟.t / (2 * (M.dim + 1)) := by
        rw [hgeq, abs_mul, abs_of_pos hg]
        exact (mul_le_mul_of_nonneg_left (hZ'le _) hg.le).trans hN.noise
      have h3 : (𝒟.R : ℝ) * 𝒟.t / (2 * (M.dim + 1)) + 𝒟.R * 𝒟.t / (2 * (M.dim + 1)) = 𝒟.R * 𝒟.t / (M.dim + 1) := by
        field_simp; ring
      calc |𝒟.model.predMean m (𝒟.torV m y) x a + Real.sqrt 𝒟.b⁻¹ * Z' (x, a)| ≤ _ := abs_add_le _ _
        _ ≤ 𝒟.R * 𝒟.t / (2 * (M.dim + 1)) + 𝒟.R * 𝒟.t / (2 * (M.dim + 1)) := add_le_add h1 h2
        _ = _ := h3
    · rw [ite_eq_right hi, ite_eq_right hi]
  -- 2. the short vertices as a function of one field
  set z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) := 𝒟.pn⁻¹ • Z' with hz
  have hz1 : ∀ p, |z p| ≤ 1 := fun p => by
    change |𝒟.pn⁻¹ * Z' p| ≤ 1
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpn0), inv_mul_le_iff₀ hpn0, mul_one]; exact hZ'le p
  let F : WinE M m → ℝ := fun w => anchorAt m 𝒟.model 𝒟.b (cfgE 𝒟.T w) (𝒟.fldE m z w) O
  set K₀ : ℝ := Nl * (C * (𝒟.R : ℝ) ^ 12 * (𝒟.b * s ^ 3)) with hK₀
  have hb0 : 0 < 𝒟.b := by rw [hN.g_sq]; positivity
  have hsz0 : 0 ≤ C * (𝒟.R : ℝ) ^ 12 * (𝒟.b * s ^ 3) := by have := hN.C_nonneg; positivity
  have hFjet : ∀ w : WinE M m, ‖w‖ < s → EnvJet F w s⁻¹ K₀ := fun w hw => by
    have h1 := envv_jet_sum (Finset.univ.filter fun i : StepModel.VacIdx m 𝒟.L => StepModel.vacAnchor m i = O)
      (inv_nonneg.mpr hs.le) fun i _ => hwin z hz1 w hw i
    have h2 : F = fun w => ∑ i ∈ Finset.univ.filter (fun i : StepModel.VacIdx m 𝒟.L => StepModel.vacAnchor m i = O),
        𝒟.model.vertex m 𝒟.b (cfgE 𝒟.T w) (𝒟.fldE m z w) i := by
      funext w
      change ∑ i : StepModel.VacIdx m 𝒟.L, (if StepModel.vacAnchor m i = O then _ else 0) = _
      rw [Finset.sum_filter]
    rw [h2]
    refine envv_jet_mono (inv_nonneg.mpr hs.le) le_rfl ?_ h1
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcard O) hsz0
  -- 3. Taylor expansion
  let f : WinE M m → ℝ := fun w => F ((s / 2) • w)
  have hball : BallCap K₀ f := fun w hw => by
    have hw' : ‖(s / 2) • w‖ < s := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; nlinarith
    obtain ⟨h1, h2⟩ := hFjet _ hw'
    refine ⟨h1.comp w (contDiff_const_smul (s / 2)).contDiffAt, fun j hj => ?_⟩
    have h3 := spin_comp_linear ((s / 2) • ContinuousLinearMap.id ℝ (WinE M m)) (x := w) (g := F) h1 hj
    refine h3.trans ?_
    have h4 : ‖(s / 2) • ContinuousLinearMap.id ℝ (WinE M m)‖ ≤ s := by
      refine ContinuousLinearMap.opNorm_le_bound _ hs.le fun v => ?_
      change ‖(s / 2) • v‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
    have h5 := h2 j hj
    have hK0 : 0 ≤ K₀ := mul_nonneg hN.Nl_nonneg hsz0
    calc _ ≤ (s⁻¹ ^ j * K₀) * s ^ j := mul_le_mul h5 (pow_le_pow_left₀ (norm_nonneg _) h4 j) (by positivity)
          (by positivity)
      _ = K₀ := by rw [inv_pow]; field_simp
  set g' : ℝ := 2 * 𝒟.g / s with hg'
  have hg'0 : 0 < g' := by positivity
  set ρ : ℝ := 𝒟.jetRad + 𝒟.pn with hρ
  have hρ1 : 1 ≤ ρ := by linarith [hN.pn_one, hN.rad_one]
  set ε₁ : ℝ := 9 * K₀ * (g' ^ 7 * ρ ^ 7) with hε₁
  have htay := vacx_taylor_unit hball (N := 7) (by norm_num) hg'0 hN.step hρ1 hN.step'
    (D := {w : WinE M m | ‖w‖ ≤ ρ}) fun w hw => hw
  -- the field and the scale
  have hemb : ∀ y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ, ‖y‖ ≤ 𝒟.jetRad → ‖𝒟.embL m y + 𝒟.embC m 𝒟.pn‖ ≤ ρ := fun y hy =>
    (norm_add_le _ _).trans (add_le_add (((𝒟.embL m).le_opNorm y).trans
      ((mul_le_of_le_one_left (norm_nonneg y) vacx_embL_norm).trans hy)) (vacx_embC_norm hpn0.le))
  have hFy : ∀ y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ, f (g' • (𝒟.embL m y + 𝒟.embC m 𝒟.pn)) =
      anchorAt m 𝒟.model 𝒟.b (𝒟.torV m y) Z' O := fun y => by
    have h1 : (s / 2) • g' • (𝒟.embL m y + 𝒟.embC m 𝒟.pn) = 𝒟.g • (𝒟.embL m y + 𝒟.embC m 𝒟.pn) := by
      rw [smul_smul]; congr 1; rw [hg']; field_simp
    change anchorAt m 𝒟.model 𝒟.b (cfgE 𝒟.T ((s / 2) • g' • (𝒟.embL m y + 𝒟.embC m 𝒟.pn)))
      (𝒟.fldE m z ((s / 2) • g' • (𝒟.embL m y + 𝒟.embC m 𝒟.pn))) O = _
    rw [h1]
    have h2 : cfgE 𝒟.T (𝒟.g • (𝒟.embL m y + 𝒟.embC m 𝒟.pn)) = 𝒟.torV m y := by
      funext x
      unfold cfgE VacData.torV
      refine congrArg (expG M 𝒟.T) (funext fun a => ?_)
      change 𝒟.g * (𝒟.embL m y (some x) a + 0) = 𝒟.g * 𝒟.torY m y x a
      rw [add_zero, vacx_embL_some]
    have h3 : 𝒟.fldE m z (𝒟.g • (𝒟.embL m y + 𝒟.embC m 𝒟.pn)) = Z' := by
      have h4 : scaleE (𝒟.g • (𝒟.embL m y + 𝒟.embC m 𝒟.pn)) = 𝒟.g * 𝒟.pn := by
        change 𝒟.g * ((0 : ℝ) + 𝒟.pn) = _
        rw [zero_add]
      unfold VacData.fldE
      rw [h4, hz, smul_smul, ← mul_assoc, hsq, one_mul, mul_inv_cancel₀ hpn0.ne', one_smul]
    rw [h2, h3]
  let Q₁ : ({x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) → ℝ := fun y =>
    ∑ k ∈ Finset.range 7, g' ^ k * tayl k f (𝒟.embL m y + 𝒟.embC m 𝒟.pn)
  have hE1 : JetLe 𝒟.jetDom ε₁ fun y => 𝒟.cutAt m y O Z - Q₁ y := by
    refine vacx_jet_congr_on 𝒟.jetDom_open (vacx_jet_affine htay (𝒟.embL m) vacx_embL_norm (𝒟.embC m 𝒟.pn)
      fun y hy => hemb y hy.1.le) fun y hy => ?_
    rw [hcut y hy, ← hFy y]
  -- 4. the difference of the polynomials
  have hQ₁ : ∃ q : MvPolynomial ({x // x ∈ 𝒟.ball} × Fin M.dim) ℝ, q.totalDegree ≤ 6 ∧
      ∀ y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ, (q.eval fun i => y i.1 i.2) = Q₁ y := by
    choose p hp1 hp2 using fun k => tayl_poly (S := Option (TorusSite m)) (d := M.dim) k f
    let v : Option (TorusSite m) × Fin M.dim → MvPolynomial ({x // x ∈ 𝒟.ball} × Fin M.dim) ℝ := fun q =>
      match q.1 with
      | some x => 𝒟.extVar m (x, q.2)
      | none => MvPolynomial.C 𝒟.pn
    have hv1 : ∀ q, (v q).totalDegree ≤ 1 := by
      rintro ⟨_ | x, a⟩
      · change (MvPolynomial.C 𝒟.pn : MvPolynomial ({x // x ∈ 𝒟.ball} × Fin M.dim) ℝ).totalDegree ≤ 1
        rw [MvPolynomial.totalDegree_C]; norm_num
      · exact vacx_extVar_degree _
    have hv2 : ∀ (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) q, MvPolynomial.eval (fun i => y i.1 i.2) (v q) =
        (𝒟.embL m y + 𝒟.embC m 𝒟.pn) q.1 q.2 := by
      rintro y ⟨_ | x, a⟩
      · change MvPolynomial.eval _ (MvPolynomial.C 𝒟.pn) = (0 : ℝ) + 𝒟.pn
        rw [MvPolynomial.eval_C, zero_add]
      · change MvPolynomial.eval _ (𝒟.extVar m (x, a)) = 𝒟.embL m y (some x) a + 0
        rw [vacx_eval_extVar, vacx_embL_some, add_zero]; rfl
    refine ⟨∑ k ∈ Finset.range 7, MvPolynomial.C (g' ^ k) * MvPolynomial.aeval v (p k), ?_, fun y => ?_⟩
    · refine MvPolynomial.totalDegree_finsetSum_le fun k hk => (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      have h1 := (totalDegree_aeval_le hv1 (p k)).trans (hp1 k)
      have := Finset.mem_range.mp hk; omega
    · rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, MvPolynomial.eval_C, eval_aeval_sub, ← hp2]
      congr 1
      exact congrArg (fun z => MvPolynomial.eval z (p k)) (funext (hv2 y))
  obtain ⟨q₁, hq₁, hq₁'⟩ := hQ₁
  obtain ⟨q₂, hq₂, hq₂'⟩ := vacx_polAt_poly hV hτ O Z'
  set ε₂ : ℝ := ε₁ + 𝒟.H' ^ (-(5 / 2 : ℝ)) + B * (𝒟.g ^ 5 * (1 + 𝒟.pn) ^ 7) with hε₂
  have hsup : ∀ y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ, (∀ x a, |y x a| ≤ 1) →
      |(q₁ - q₂).eval fun i => y i.1 i.2| ≤ ε₂ := by
    intro y hy
    rw [map_sub, hq₁', hq₂']
    have hynorm : ‖y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => by rw [Real.norm_eq_abs]; exact hy x a
    -- Taylor
    have h1 : |anchorAt m 𝒟.model 𝒟.b (𝒟.torV m y) Z' O - Q₁ y| ≤ ε₁ := by
      have h2 := vacx_jet_abs htay (y := 𝒟.embL m y + 𝒟.embC m 𝒟.pn) (hemb y (hynorm.trans hN.rad_one))
      rwa [hFy y] at h2
    -- cut kernels against complete kernels
    have h2 := hshort y hy Z' hZ'le O
    -- the complete vertices
    obtain ⟨sd, hsh, hsl, hVo⟩ := hV
    have hY : ∀ x a, |𝒟.torY m y x a| ≤ 1 := fun x a => by
      change |𝒟.extBall y (cellLift x) a| ≤ 1
      unfold VacData.extBall
      split_ifs
      · exact hy _ _
      · simp
    have hζ : ∀ x, |shFld 𝒟.L (cen O) (zFld (L := 𝒟.L) (𝒟.torY m y) Z') x| ≤ 1 + 𝒟.pn := fun x => by
      rcases x with p | p
      · exact (hY _ _).trans (by linarith)
      · exact (hZ'le _).trans (by linarith)
    have h3 : |anchorAt m 𝒟.full 𝒟.b (𝒟.torV m y) Z' O - 𝒟.polAt m V y O Z'| ≤ B * (𝒟.g ^ 5 * (1 + 𝒟.pn) ^ 7) := by
      have h4 := hVo.exp (shFld 𝒟.L (cen O) (zFld (L := 𝒟.L) (𝒟.torY m y) Z')) 𝒟.g (1 + 𝒟.pn) hg hN.g_le (by linarith)
        (fun x => by
          rw [abs_mul, abs_of_pos hg]
          exact (mul_le_mul_of_nonneg_left (hζ x) hg.le).trans hN.gr)
        (fun x => (hζ x).trans (le_mul_of_one_le_right (by linarith) (one_le_lwt 𝒟.L hτ 0 x)))
        ⟨1 + 𝒟.pn, hζ⟩
      refine le_trans (le_of_eq ?_) ((norm_fst_le _).trans h4)
      rw [Real.norm_eq_abs, Prod.fst_sub, Prod.fst_sum]
      have h5 : anchorAt m 𝒟.full 𝒟.b (𝒟.torV m y) Z' O =
          aFun M 𝒟.T 𝒟.fam 𝒟.spec 𝒟.h 𝒟.lists 𝒟.g (shFld 𝒟.L (cen O) (zFld (L := 𝒟.L) (𝒟.torY m y) Z')) := by
        rw [← anchorAt_aFun hF.lie hL6 𝒟.h 𝒟.lists m hg (𝒟.torY m y) Z' O, ← hN.g_sq]
        rfl
      have h6 : (vFun M 𝒟.T 𝒟.fam 𝒟.spec sd 𝒟.g (shFld 𝒟.L (cen O) (zFld (L := 𝒟.L) (𝒟.torY m y) Z'))).1 =
          aFun M 𝒟.T 𝒟.fam 𝒟.spec 𝒟.h 𝒟.lists 𝒟.g (shFld 𝒟.L (cen O) (zFld (L := 𝒟.L) (𝒟.torY m y) Z')) := by
        rw [← hsh, ← hsl]; rfl
      rw [h5, h6]
      rfl
    have h7 : Q₁ y - 𝒟.polAt m V y O Z' = -(anchorAt m 𝒟.model 𝒟.b (𝒟.torV m y) Z' O - Q₁ y) +
        (anchorAt m 𝒟.model 𝒟.b (𝒟.torV m y) Z' O - anchorAt m 𝒟.full 𝒟.b (𝒟.torV m y) Z' O) +
        (anchorAt m 𝒟.full 𝒟.b (𝒟.torV m y) Z' O - 𝒟.polAt m V y O Z') := by ring
    rw [h7]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ h2)) h3)
    rw [abs_neg]; exact h1
  have hε₂0 : 0 ≤ ε₂ := (abs_nonneg _).trans (hsup 0 fun x a => by simp)
  have hE2 := (hC₆ (q₁ - q₂) ((MvPolynomial.totalDegree_sub _ _).trans (max_le hq₁ hq₂)) ε₂ 𝒟.jetRad hε₂0 hN.rad_one
    hsup).subset (D' := 𝒟.jetDom) fun y hy => mem_ball_zero_iff.mpr hy.1
  -- 5. the sum
  refine ((hE1.add hE2).mono hN.final).congr fun y => ?_
  rw [map_sub, hq₁', hq₂']; ring

end PCMMassGap
