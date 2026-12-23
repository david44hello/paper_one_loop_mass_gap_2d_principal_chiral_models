-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExp30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpJet30B
public import PCMMassGap.Proofs.SectionThreeVacuumMeas30B
import Mathlib

/-!
# Section 3, the vacuum part: the vertices with cutoffs against the polynomials of the complete vertices

* `VacData.regTor`, `VacData.cutZ`, `VacData.goodZ`: the fine sites that the vertices at one anchor read, a field cut off
  outside of them, and the fields that are at most `(log H')^P` there.
* `vacx_good`: on good fields the difference has order five.
* `vacx_cutV_jet_proof`: size of one vertex with its cutoff, for all fields.
* `vacx_pol_jet_proof`: size of the polynomials, and the effect of the sites far from the anchor.
* `vacx_bad`: bad fields are rare.
* `vacx_cut_pol_of`: the comparison of the connected expectations.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter

variable {M : PCMGroupRep} {σ : ℝ}

/-! ### 1. Good fields -/

namespace VacData

variable (𝒟 : VacData M σ) (m : ℕ) [NeZero m]

/-- The fine sites in the blocks within `R'` of `O`. The vertices at the anchor `O` and their cutoffs read the field at
these sites only. -/
noncomputable def regTor (O : TorusSite m) : Finset (TorusSite (m * 𝒟.L)) :=
  Finset.univ.filter fun x => torusSiteDist m O (blockOfFine m 𝒟.L x) ≤ 𝒟.R'

/-- A field, set to zero outside of `regTor`. -/
noncomputable def cutZ (O : TorusSite m) (Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)) :
    EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) :=
  WithLp.toLp 2 fun p => if p.1 ∈ 𝒟.regTor m O then Z p else 0

variable {𝒟 m} in
lemma cutZ_of_mem {O : TorusSite m} {p : TorusSite (m * 𝒟.L) × Fin M.dim} (hp : p.1 ∈ 𝒟.regTor m O)
    (Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)) : 𝒟.cutZ m O Z p = Z p := ite_eq_left hp

variable {𝒟 m} in
lemma cutZ_of_notMem {O : TorusSite m} {p : TorusSite (m * 𝒟.L) × Fin M.dim} (hp : p.1 ∉ 𝒟.regTor m O)
    (Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)) : 𝒟.cutZ m O Z p = 0 := ite_eq_right hp

/-- The fields that are at most `(log H')^P` on `regTor`. -/
def goodZ (O : TorusSite m) : Set (EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)) :=
  {Z | ∀ p, p.1 ∈ 𝒟.regTor m O → |Z p| ≤ 𝒟.pn}

lemma goodZ_meas (O : TorusSite m) : MeasurableSet (𝒟.goodZ m O) := by
  have h1 : 𝒟.goodZ m O = ⋂ p, {Z | p.1 ∈ 𝒟.regTor m O → |Z p| ≤ 𝒟.pn} := by
    ext Z; simp only [goodZ, Set.mem_setOf_eq, Set.mem_iInter]
  rw [h1]
  refine MeasurableSet.iInter fun p => ?_
  by_cases hp : p.1 ∈ 𝒟.regTor m O
  · simp only [hp, true_imp_iff]
    have h2 : Measurable fun Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) => Z p :=
      (measurable_pi_apply p).comp (PiLp.continuous_ofLp 2 _).measurable
    exact measurableSet_le (continuous_abs.measurable.comp h2) measurable_const
  · simp only [hp, false_imp_iff, Set.setOf_true, MeasurableSet.univ]

lemma zero_mem_nearTor : (0 : TorusSite m) ∈ 𝒟.nearTor m := by
  refine Finset.mem_image.mpr ⟨(0, 0), ?_, by unfold projTorus; ext <;> simp⟩
  unfold nearBall; exact Extract.zero_mem_ball _

/-- The normalized angles on good supports form an open set. -/
lemma jetDom_open : IsOpen 𝒟.jetDom := by
  have h1 : 𝒟.jetDom = {y | ‖y‖ < 𝒟.jetRad} ∩ ⋂ x : {x // x ∈ 𝒟.ball}, ⋂ x' : {x // x ∈ 𝒟.ball}, ⋂ d : Bool,
      {y | latBondTip (x.1, d) = x'.1 → ‖y x - y x'‖ < Real.sqrt 𝒟.R' * 𝒟.pn} := by
    ext y
    simp only [jetDom, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    refine and_congr_right fun _ => ⟨fun h x x' d hx => ?_, fun h e h1 h2 => h ⟨e.1, h1⟩ ⟨latBondTip e, h2⟩ e.2 rfl⟩
    have h3 := h (x.1, d) x.2 (by rw [hx]; exact x'.2)
    have h4 : (⟨latBondTip (x.1, d), by rw [hx]; exact x'.2⟩ : {x // x ∈ 𝒟.ball}) = x' := Subtype.ext hx
    rwa [h4] at h3
  rw [h1]
  refine (isOpen_lt continuous_norm continuous_const).inter (isOpen_iInter_of_finite fun x => isOpen_iInter_of_finite
    fun x' => isOpen_iInter_of_finite fun d => ?_)
  by_cases h : latBondTip (x.1, d) = x'.1
  · simp only [h, true_imp_iff]
    exact isOpen_lt (((continuous_apply x).sub (continuous_apply x')).norm) continuous_const
  · simp only [h, false_imp_iff, Set.setOf_true, isOpen_univ]

end VacData

/-! ### 2. The parts of the comparison -/

/-- Numbers and measurability used in the comparison. -/
structure VacData.CutNums (𝒟 : VacData M σ) (C₀ : ℝ) : Prop where
  one_le : 1 ≤ 𝒟.H'
  meas : ∀ (m : ℕ) [NeZero m] (V : TorusConfig M m) (i : StepModel.VacIdx m 𝒟.L), Measurable (𝒟.cutV m V i)
  card : ∀ (m : ℕ) [NeZero m] (O : TorusSite m), ((Finset.univ.filter fun i : StepModel.VacIdx m 𝒟.L =>
    StepModel.vacAnchor m i = O).card : ℝ) * 𝒟.H' ^ (-(19 / 40 : ℝ)) ≤ 𝒟.H' ^ (-(9 / 20 : ℝ))
  near : C₀ * (1 + (𝒟.nearBall.card : ℝ)) ^ 3 * 𝒟.H' ^ (-(11 / 5 : ℝ)) ≤ 𝒟.quarter
  small : 16 * 𝒟.H' ^ (-(9 / 5 : ℝ)) * 𝒟.H' ^ (1 / 100 : ℝ) ≤ 1
  delta : 128 * (𝒟.H' ^ (-(9 : ℝ)) * 𝒟.H' ^ (1 / 100 : ℝ)) + 128 * 𝒟.H' ^ (-(9 / 5 : ℝ)) *
    (𝒟.H' ^ (20 : ℝ) * 𝒟.H' ^ (-(40 : ℝ)) + 𝒟.H' ^ (-(20 : ℝ)) * 𝒟.H' ^ (1 / 100 : ℝ)) ≤ (𝒟.H' ^ (-(11 / 5 : ℝ))) ^ 4

/-! ### 3. The comparison -/

section Final

variable {𝒟 : VacData M σ}

lemma vacx_cons_eq {m : ℕ} [NeZero m] {n : ℕ}
    (f : TorusSite m → EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) → ℝ) (O : Fin n → TorusSite m) :
    (Fin.cons (f 0) fun t => f (O t) : Fin (n + 1) → EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) → ℝ) =
      fun t => f ((Fin.cons 0 O : Fin (n + 1) → TorusSite m) t) := by
  funext t
  refine Fin.cases ?_ (fun t => ?_) t <;> rfl

/-- The comparison from its parts, at one period. -/
theorem vacx_cut_pol_of {C₀ : ℝ} {m : ℕ} [NeZero m] {V : Fin 4 → Fam (Leg M.dim)} (hN : 𝒟.CutNums (4 * C₀))
    (hC₀ : 1 ≤ C₀)
    (hC : ∀ n ≤ 3, ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {B : Type} [Fintype B] {d : ℕ}
      {D : Set (B → Fin d → ℝ)}, IsOpen D → ∀ {δ : ℝ}, 0 < δ →
    ∀ (f h : Fin (n + 1) → Ω → (B → Fin d → ℝ) → ℝ) (A Δ : Fin (n + 1) → Ω → ℝ),
      (∀ t ω, 0 ≤ A t ω) → (∀ t ω, 0 ≤ Δ t ω) →
      (∀ t, Integrable (fun ω => A t ω ^ 4) μ) → (∀ t, ∫ ω, A t ω ^ 4 ∂μ ≤ 1) →
      (∀ t, Integrable (fun ω => Δ t ω ^ 4) μ) → (∀ t, ∫ ω, Δ t ω ^ 4 ∂μ ≤ δ ^ 4) →
      (∀ t, ∀ y ∈ D, AEStronglyMeasurable (fun ω => f t ω y) μ) →
      (∀ t, ∀ y ∈ D, AEStronglyMeasurable (fun ω => h t ω y) μ) →
      (∀ t ω, JetLe D (A t ω) (f t ω)) → (∀ t ω, JetLe D (A t ω) (h t ω)) →
      (∀ t ω, JetLe D (Δ t ω) fun y => f t ω y - h t ω y) →
      JetLe D (C₀ * δ) fun y => cexp μ (fun t ω => f t ω y) - cexp μ fun t ω => h t ω y)
    (h1 : ∀ O ∈ 𝒟.nearTor m, ∀ Z ∈ 𝒟.goodZ m O, JetLe 𝒟.jetDom (𝒟.H' ^ (-(9 / 4 : ℝ))) fun y =>
      𝒟.cutAt m y O Z - 𝒟.polAt m V y O (𝒟.cutZ m O Z))
    (h2 : ∀ (i : StepModel.VacIdx m 𝒟.L) Z, JetLe 𝒟.jetDom (𝒟.H' ^ (-(19 / 40 : ℝ))) fun y => 𝒟.cutV m (𝒟.torV m y) i Z)
    (h3 : ∀ O : TorusSite m, ∃ φ : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) → ℝ, (∀ Z, 1 ≤ φ Z) ∧
        Integrable (fun Z => φ Z ^ 8) (𝒟.model.law m) ∧ ∫ Z, φ Z ^ 8 ∂(𝒟.model.law m) ≤ 𝒟.H' ^ (1 / 100 : ℝ) ∧
        Measurable φ ∧ (∀ y ∈ 𝒟.jetDom, Measurable fun Z => 𝒟.polAt m V y O Z) ∧
        ∀ Z, JetLe 𝒟.jetDom (𝒟.H' ^ (-(9 / 20 : ℝ)) * φ Z) (fun y => 𝒟.polAt m V y O Z) ∧
          JetLe 𝒟.jetDom (𝒟.H' ^ (-(9 / 4 : ℝ)) * φ Z) fun y =>
            𝒟.polAt m V y O Z - 𝒟.polAt m V y O (𝒟.cutZ m O Z))
    (h4 : ∀ O : TorusSite m, (𝒟.model.law m).real (𝒟.goodZ m O)ᶜ ≤ 𝒟.H' ^ (-(40 : ℝ))) :
    JetLe 𝒟.jetDom 𝒟.quarter fun y =>
      𝒟.cumAt m (𝒟.model.law m) (𝒟.cutAt m y) - 𝒟.cumAt m (𝒟.model.law m) (𝒟.polAt m V y) := by
  have hH0 : 0 < 𝒟.H' := by linarith [hN.one_le]
  have hprob : IsProbabilityMeasure (𝒟.model.law m) := by unfold StepModel.law; infer_instance
  choose φ p1 p2 p3 p4 p5 p6 using h3
  set μ := 𝒟.model.law m with hμ
  set a : ℝ := 𝒟.H' ^ (-(9 / 20 : ℝ)) with ha
  set e : ℝ := 𝒟.H' ^ (-(9 / 4 : ℝ)) with he
  set δ : ℝ := 𝒟.H' ^ (-(11 / 5 : ℝ)) with hδ
  have ha0 : 0 < a := Real.rpow_pos_of_pos hH0 _
  have he0 : 0 < e := Real.rpow_pos_of_pos hH0 _
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hH0 _
  have ha4 : a ^ 4 = 𝒟.H' ^ (-(9 / 5 : ℝ)) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hH0.le]; norm_num
  have he4 : e ^ 4 = 𝒟.H' ^ (-(9 : ℝ)) := by
    rw [he, ← Real.rpow_natCast, ← Real.rpow_mul hH0.le]; norm_num
  let A : TorusSite m → EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) → ℝ := fun O Z => 2 * a * φ O Z
  let Bd : TorusSite m → EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) → ℝ := fun O Z =>
    if Z ∈ 𝒟.goodZ m O then 0 else 1
  let Δ : TorusSite m → EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) → ℝ := fun O Z =>
    2 * e * φ O Z + Bd O Z * A O Z
  have hφ0 : ∀ O Z, 0 < φ O Z := fun O Z => zero_lt_one.trans_le (p1 O Z)
  have hA0 : ∀ O Z, 0 ≤ A O Z := fun O Z => by have := hφ0 O Z; positivity
  have hBd0 : ∀ O Z, 0 ≤ Bd O Z := fun O Z => by simp only [Bd]; split_ifs <;> norm_num
  have hBd1 : ∀ O Z, Bd O Z ≤ 1 := fun O Z => by simp only [Bd]; split_ifs <;> norm_num
  have hΔ0 : ∀ O Z, 0 ≤ Δ O Z := fun O Z => add_nonneg (by have := hφ0 O Z; positivity) (mul_nonneg (hBd0 O Z) (hA0 O Z))
  have hBdm : ∀ O, Measurable (Bd O) := fun O => Measurable.ite (𝒟.goodZ_meas m O) measurable_const measurable_const
  have hAm : ∀ O, Measurable (A O) := fun O => (p4 O).const_mul _
  have hΔm : ∀ O, Measurable (Δ O) := fun O => ((p4 O).const_mul _).add ((hBdm O).mul (hAm O))
  have hφ48 : ∀ O Z, φ O Z ^ 4 ≤ φ O Z ^ 8 := fun O Z => pow_le_pow_right₀ (p1 O Z) (by norm_num)
  have hφ4 : ∀ O, Integrable (fun Z => φ O Z ^ 4) μ := fun O => (p2 O).mono' ((p4 O).pow_const 4).aestronglyMeasurable
    (Eventually.of_forall fun Z => by rw [Real.norm_of_nonneg (pow_nonneg (hφ0 O Z).le 4)]; exact hφ48 O Z)
  have hφ4' : ∀ O, ∫ Z, φ O Z ^ 4 ∂μ ≤ 𝒟.H' ^ (1 / 100 : ℝ) := fun O =>
    (integral_mono (hφ4 O) (p2 O) (hφ48 O)).trans (p3 O)
  have hAint : ∀ O, Integrable (fun Z => A O Z ^ 4) μ := fun O =>
    ((hφ4 O).const_mul ((2 * a) ^ 4)).congr (Eventually.of_forall fun Z => by simp only [A]; ring)
  have hA1 : ∀ O, ∫ Z, A O Z ^ 4 ∂μ ≤ 1 := fun O => by
    have h5 : ∫ Z, A O Z ^ 4 ∂μ = (2 * a) ^ 4 * ∫ Z, φ O Z ^ 4 ∂μ := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun Z => by simp only [A]; ring)
    rw [h5]
    refine le_trans ?_ hN.small
    calc (2 * a) ^ 4 * ∫ Z, φ O Z ^ 4 ∂μ ≤ (2 * a) ^ 4 * 𝒟.H' ^ (1 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left (hφ4' O) (by positivity)
      _ = _ := by rw [← ha4]; ring
  -- the bad part
  have hBdint : ∀ O, Integrable (Bd O) μ := fun O => Integrable.of_bound (hBdm O).aestronglyMeasurable 1
    (Eventually.of_forall fun Z => by rw [Real.norm_of_nonneg (hBd0 O Z)]; exact hBd1 O Z)
  have hBdval : ∀ O, ∫ Z, Bd O Z ∂μ ≤ 𝒟.H' ^ (-(40 : ℝ)) := fun O => by
    refine le_trans (le_of_eq ?_) (h4 O)
    have h5 : Bd O = Set.indicator (𝒟.goodZ m O)ᶜ 1 := by
      funext Z
      by_cases hZ : Z ∈ 𝒟.goodZ m O
      · simp [Bd, hZ]
      · simp [Bd, hZ]
    rw [h5, integral_indicator_one (𝒟.goodZ_meas m O).compl]
  set Λ : ℝ := 𝒟.H' ^ (20 : ℝ) with hΛ
  have hΛ0 : 0 < Λ := Real.rpow_pos_of_pos hH0 _
  have hΛinv : Λ⁻¹ = 𝒟.H' ^ (-(20 : ℝ)) := by rw [hΛ, Real.rpow_neg hH0.le]
  have hamgm : ∀ O Z, Bd O Z * φ O Z ^ 4 ≤ Λ * Bd O Z + Λ⁻¹ * φ O Z ^ 8 := fun O Z => by
    have h5 : 0 ≤ Λ⁻¹ * φ O Z ^ 8 := by have := hφ0 O Z; positivity
    by_cases hZ : Z ∈ 𝒟.goodZ m O
    · simp only [Bd, hZ, ite_true, zero_mul, mul_zero, zero_add]; exact h5
    · simp only [Bd, hZ, ite_false, one_mul, mul_one]
      have h6 : 2 * φ O Z ^ 4 ≤ Λ + Λ⁻¹ * φ O Z ^ 8 := by
        have h7 := sq_nonneg (Λ - φ O Z ^ 4)
        have h8 : Λ⁻¹ * (Λ - φ O Z ^ 4) ^ 2 = Λ - 2 * φ O Z ^ 4 + Λ⁻¹ * φ O Z ^ 8 := by field_simp; ring
        have h9 : 0 ≤ Λ⁻¹ * (Λ - φ O Z ^ 4) ^ 2 := by positivity
        linarith
      have h7 : 0 ≤ φ O Z ^ 4 := pow_nonneg (hφ0 O Z).le 4
      linarith
  have hΔle : ∀ O Z, Δ O Z ^ 4 ≤ 128 * e ^ 4 * φ O Z ^ 4 + 128 * a ^ 4 * (Λ * Bd O Z + Λ⁻¹ * φ O Z ^ 8) := fun O Z => by
    have h5 : ∀ u v : ℝ, (u + v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := fun u v => by
      nlinarith [sq_nonneg (u - v), sq_nonneg (u ^ 2 - v ^ 2), sq_nonneg (u + v), sq_nonneg (u * v),
        mul_nonneg (sq_nonneg (u - v)) (sq_nonneg (u + v)), mul_nonneg (sq_nonneg (u - v)) (sq_nonneg (u - v)),
        mul_nonneg (sq_nonneg (u - v)) (sq_nonneg u), mul_nonneg (sq_nonneg (u - v)) (sq_nonneg v)]
    refine (h5 _ _).trans ?_
    have h6 : Bd O Z ^ 4 = Bd O Z := by simp only [Bd]; split_ifs <;> norm_num
    have h7 : (Bd O Z * A O Z) ^ 4 = 16 * a ^ 4 * (Bd O Z * φ O Z ^ 4) := by rw [mul_pow, h6]; simp only [A]; ring
    rw [h7]
    have h8 := mul_le_mul_of_nonneg_left (hamgm O Z) (by positivity : 0 ≤ 128 * a ^ 4)
    nlinarith
  have hΔbint : ∀ O, Integrable (fun Z => 128 * e ^ 4 * φ O Z ^ 4 + 128 * a ^ 4 * (Λ * Bd O Z + Λ⁻¹ * φ O Z ^ 8)) μ :=
    fun O => ((hφ4 O).const_mul _).add ((((hBdint O).const_mul _).add ((p2 O).const_mul _)).const_mul _)
  have hΔint : ∀ O, Integrable (fun Z => Δ O Z ^ 4) μ := fun O => (hΔbint O).mono'
    ((hΔm O).pow_const 4).aestronglyMeasurable (Eventually.of_forall fun Z => by
      rw [Real.norm_of_nonneg (pow_nonneg (hΔ0 O Z) 4)]; exact hΔle O Z)
  have hΔ1 : ∀ O, ∫ Z, Δ O Z ^ 4 ∂μ ≤ δ ^ 4 := fun O => by
    refine (integral_mono (hΔint O) (hΔbint O) (hΔle O)).trans (le_trans ?_ hN.delta)
    have k1 : Integrable (fun Z => 128 * e ^ 4 * φ O Z ^ 4) μ := (hφ4 O).const_mul _
    have k2 : Integrable (fun Z => Λ * Bd O Z) μ := (hBdint O).const_mul _
    have k3 : Integrable (fun Z => Λ⁻¹ * φ O Z ^ 8) μ := (p2 O).const_mul _
    have k4 : Integrable (fun Z => 128 * a ^ 4 * (Λ * Bd O Z + Λ⁻¹ * φ O Z ^ 8)) μ := (k2.add k3).const_mul _
    have i1 : ∫ Z, (128 * e ^ 4 * φ O Z ^ 4 + 128 * a ^ 4 * (Λ * Bd O Z + Λ⁻¹ * φ O Z ^ 8)) ∂μ =
        128 * e ^ 4 * ∫ Z, φ O Z ^ 4 ∂μ + 128 * a ^ 4 * (Λ * ∫ Z, Bd O Z ∂μ + Λ⁻¹ * ∫ Z, φ O Z ^ 8 ∂μ) := by
      rw [integral_add k1 k4, integral_const_mul, integral_const_mul, integral_add k2 k3, integral_const_mul,
        integral_const_mul]
    rw [i1, ← he4, ← ha4, ← hΛinv]
    have h5 := mul_le_mul_of_nonneg_left (hφ4' O) (by positivity : 0 ≤ 128 * e ^ 4)
    have h6 := mul_le_mul_of_nonneg_left (hBdval O) hΛ0.le
    have h7 := mul_le_mul_of_nonneg_left (p3 O) (inv_nonneg.mpr hΛ0.le)
    have h8 := mul_le_mul_of_nonneg_left (add_le_add h6 h7) (by positivity : 0 ≤ 128 * a ^ 4)
    calc _ ≤ 128 * e ^ 4 * 𝒟.H' ^ (1 / 100 : ℝ) + 128 * a ^ 4 *
          (Λ * 𝒟.H' ^ (-(40 : ℝ)) + Λ⁻¹ * 𝒟.H' ^ (1 / 100 : ℝ)) := add_le_add h5 h8
      _ = _ := by ring
  -- the jets
  have hjcut : ∀ O Z, JetLe 𝒟.jetDom a fun y => 𝒟.cutAt m y O Z := fun O Z => by
    have h5 : JetLe 𝒟.jetDom (∑ i ∈ Finset.univ.filter (fun i : StepModel.VacIdx m 𝒟.L => StepModel.vacAnchor m i = O),
        𝒟.H' ^ (-(19 / 40 : ℝ))) fun y => ∑ i ∈ Finset.univ.filter (fun i : StepModel.VacIdx m 𝒟.L =>
          StepModel.vacAnchor m i = O), 𝒟.cutV m (𝒟.torV m y) i Z := JetLe.sum _ fun i _ => h2 i Z
    refine (h5.mono ?_).congr fun y => ?_
    · rw [Finset.sum_const, nsmul_eq_mul]; exact hN.card m O
    · unfold VacData.cutAt; rw [Finset.sum_filter]
  have hjA : ∀ O Z, JetLe 𝒟.jetDom (A O Z) fun y => 𝒟.cutAt m y O Z := fun O Z => (hjcut O Z).mono (by
    have := p1 O Z; simp only [A]; nlinarith)
  have hjP : ∀ O Z, JetLe 𝒟.jetDom (A O Z) fun y => 𝒟.polAt m V y O Z := fun O Z => ((p6 O Z).1).mono (by
    have h5 : 0 ≤ a * φ O Z := by have := hφ0 O Z; positivity
    simp only [A]; linarith)
  have hjd : ∀ O ∈ 𝒟.nearTor m, ∀ Z, JetLe 𝒟.jetDom (Δ O Z) fun y => 𝒟.cutAt m y O Z - 𝒟.polAt m V y O Z := by
    intro O hO Z
    by_cases hZ : Z ∈ 𝒟.goodZ m O
    · refine ((vacx_jet_sub (h1 O hO Z hZ) (p6 O Z).2).mono ?_).congr fun y => by ring
      have h5 := p1 O Z
      simp only [Δ, Bd, hZ, ite_true, zero_mul, add_zero]
      nlinarith
    · refine (vacx_jet_sub (hjcut O Z) (p6 O Z).1).mono ?_
      have h5 := p1 O Z
      have h6 : 0 ≤ 2 * e * φ O Z := by have := hφ0 O Z; positivity
      simp only [Δ, Bd, hZ, ite_false, one_mul, A]
      nlinarith
  -- measurability
  have hmcut : ∀ O y, Measurable fun Z => 𝒟.cutAt m y O Z := fun O y => by
    unfold VacData.cutAt
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    split_ifs
    · exact hN.meas m _ i
    · exact measurable_const
  -- one connected expectation
  have hone : ∀ n ≤ 3, ∀ O ∈ Fintype.piFinset fun _ : Fin n => 𝒟.nearTor m, JetLe 𝒟.jetDom (C₀ * δ) fun y =>
      cexp μ (Fin.cons (𝒟.cutAt m y 0) fun t => 𝒟.cutAt m y (O t)) -
        cexp μ (Fin.cons (𝒟.polAt m V y 0) fun t => 𝒟.polAt m V y (O t)) := by
    intro n hn O hO
    set O' : Fin (n + 1) → TorusSite m := Fin.cons 0 O with hO'
    have hnear : ∀ t, O' t ∈ 𝒟.nearTor m := fun t => by
      refine Fin.cases ?_ (fun t => ?_) t
      · exact 𝒟.zero_mem_nearTor m
      · exact Fintype.mem_piFinset.mp hO t
    have h5 := hC n hn μ (𝒟.jetDom_open) hδ0 (fun t Z y => 𝒟.cutAt m y (O' t) Z) (fun t Z y => 𝒟.polAt m V y (O' t) Z)
      (fun t => A (O' t)) (fun t => Δ (O' t)) (fun t => hA0 _) (fun t => hΔ0 _) (fun t => hAint _) (fun t => hA1 _)
      (fun t => hΔint _) (fun t => hΔ1 _) (fun t y _ => (hmcut _ y).aestronglyMeasurable)
      (fun t y hy => (p5 _ y hy).aestronglyMeasurable) (fun t => hjA _) (fun t => hjP _) fun t => hjd _ (hnear t)
    refine h5.congr fun y => ?_
    rw [vacx_cons_eq (𝒟 := 𝒟) (𝒟.cutAt m y) O, vacx_cons_eq (𝒟 := 𝒟) (𝒟.polAt m V y) O]
  set c : ℝ := (𝒟.nearBall.card : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hcard : ∀ n ≤ 3, ((Fintype.piFinset fun _ : Fin n => 𝒟.nearTor m).card : ℝ) ≤ (1 + c) ^ 3 := fun n hn => by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    have h5 : ((𝒟.nearTor m).card : ℝ) ≤ 1 + c := by
      have h6 : (𝒟.nearTor m).card ≤ 𝒟.nearBall.card := by unfold VacData.nearTor; exact Finset.card_image_le
      have h7 : ((𝒟.nearTor m).card : ℝ) ≤ c := by rw [hc]; exact_mod_cast h6
      linarith
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h5 n).trans (pow_le_pow_right₀ (by linarith) hn)
  have hsum : JetLe 𝒟.jetDom (∑ _n ∈ Finset.range 4, (1 + c) ^ 3 * (C₀ * δ)) fun y => ∑ n ∈ Finset.range 4,
      ((-1) ^ n / ((n + 1).factorial : ℝ)) * ∑ O ∈ Fintype.piFinset fun _ : Fin n => 𝒟.nearTor m,
        (cexp μ (Fin.cons (𝒟.cutAt m y 0) fun t => 𝒟.cutAt m y (O t)) -
          cexp μ (Fin.cons (𝒟.polAt m V y 0) fun t => 𝒟.polAt m V y (O t))) := by
    refine JetLe.sum _ fun n hn => ?_
    have hn3 : n ≤ 3 := by have := Finset.mem_range.mp hn; omega
    have h5 := (JetLe.sum (Fintype.piFinset fun _ : Fin n => 𝒟.nearTor m) fun O hO => hone n hn3 O hO).const_mul
      ((-1) ^ n / ((n + 1).factorial : ℝ))
    refine h5.mono ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h6 : |(-1) ^ n / ((n + 1).factorial : ℝ)| ≤ 1 := abs_pickWt_le n
    have h7 : 0 ≤ C₀ * δ := by positivity
    calc _ ≤ 1 * ((1 + c) ^ 3 * (C₀ * δ)) := mul_le_mul h6 (mul_le_mul_of_nonneg_right (hcard n hn3) h7)
          (by positivity) zero_le_one
      _ = _ := one_mul _
  refine (hsum.mono ?_).congr fun y => ?_
  · refine le_trans (le_of_eq ?_) hN.near
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  · unfold VacData.cumAt
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]

end Final

end PCMMassGap
