-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExp30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpPoly30B
public import PCMMassGap.Proofs.SectionThreeVacuumLawPolTerm30B
public import PCMMassGap.Proofs.SectionThreeVacuumLawPolCov30B
import Mathlib

/-!
# Section 3, the vacuum part: the connected expectations of the polynomials of the vertices

* `vacq_cumAt_eq`: `cumAt` of the polynomials as a finite sum over orders and anchors.
* `vacq_cumAt_poly`: it is a polynomial of degree at most `24` in the field on the ball.
* The sizes of the scales that are used in the two comparisons.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter

variable {M : PCMGroupRep} {σ : ℝ}

/-! ### 1. The sum over the orders -/

section Orders

variable {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ β : ℝ}
  {s : DI M L σ β} {B r : ℝ} {V : Fin 4 → Fam (Leg M.dim)}

/-- The polynomial of the vertices at one anchor. -/
noncomputable def vacq_pol {m : ℕ} [NeZero m] (g : ℝ) (V : Fin 4 → Fam (Leg M.dim)) (Y : TorusSite m → Fin M.dim → ℝ)
    (O : TorusSite m) (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) : ℝ :=
  ∑ j : Fin 4, g ^ ((j : ℕ) + 1) * ((V j).ev (shFld L (cen O) (zFld (L := L) Y Z))).1

/-- The connected expectation is multilinear in the orders. -/
lemma vacq_cexp_pol (hτ : 0 ≤ τ) (hV : VertexOrders M T fam spec s τ B r V) (hc : ∀ j, Countable (V j).ι)
    (hB : 0 ≤ B) {m : ℕ} [NeZero m] {S : TorusSite (m * L) → TorusSite (m * L) → ℝ}
    {Q : Matrix (TorusSite (m * L) × Fin M.dim) (TorusSite (m * L) × Fin M.dim) ℝ} {c : ℝ}
    (hprec : IsPrec (vacq_col M.dim S) Q c) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {Y : TorusSite m → Fin M.dim → ℝ}
    (hY : ∀ x a, |Y x a| ≤ R₀) (g : ℝ) {n : ℕ} (O : Fin n → TorusSite m) :
    cexp (multivariateGaussian 0 (vacq_col M.dim S))
        (Fin.cons (vacq_pol (L := L) g V Y 0) fun t => vacq_pol (L := L) g V Y (O t)) =
      ∑ js : Fin (n + 1) → Fin 4, g ^ pickOrd js * vacq_exp S V Y js fun t => cen (O t) := by
  have hN1 : ∀ Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim), 1 ≤ zN (L := L) R₀ Z :=
    fun Z => one_le_zN hR₀ Z
  set G : ℝ := ∑ j : Fin 4, |g| ^ ((j : ℕ) + 1) with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun j _ => by positivity
  set K : ℝ := (G + 1) * (B + 1) with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hBK : B ≤ K := by rw [hK]; nlinarith
  have hGK : G * B ≤ K := by rw [hK]; nlinarith
  set Hb : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) → ℝ := fun Z => K * zN (L := L) R₀ Z ^ 7 with hHb
  have hHb1 : ∀ Z, 1 ≤ Hb Z := fun Z => one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ (hN1 Z))
  have hHint : Integrable (fun Z => Hb Z ^ (n + 1)) (multivariateGaussian 0 (vacq_col M.dim S)) := by
    refine ((vacq_integrable_zN hprec hR₀ (7 * (n + 1))).const_mul (K ^ (n + 1))).congr
      (Eventually.of_forall fun Z => ?_)
    simp only [Hb]
    rw [mul_pow K, ← pow_mul]
  have hz0 : ∀ Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim), 0 ≤ zN (L := L) R₀ Z ^ 7 := fun Z =>
    pow_nonneg (zero_le_one.trans (hN1 Z)) 7
  have hev : ∀ (j : Fin 4) (O : LatticeSite), (fun Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) =>
      ((V j).ev (shFld L O (zFld (L := L) Y Z))).1) ∈ BddBy (multivariateGaussian 0 (vacq_col M.dim S)) Hb :=
    fun j O => ⟨(measurable_ev hτ hV.bd hc hR₀ hY j O).aestronglyMeasurable, fun Z =>
      (hV.bd.coef_le hB hτ hR₀ hY Z O j).trans (mul_le_mul_of_nonneg_right hBK (hz0 Z))⟩
  have hpol : ∀ O : TorusSite m, vacq_pol (L := L) g V Y O ∈ BddBy (multivariateGaussian 0 (vacq_col M.dim S)) Hb :=
    fun O => ⟨(Finset.measurable_sum _ fun j _ =>
      (measurable_ev hτ hV.bd hc hR₀ hY j (cen O)).const_mul _).aestronglyMeasurable, fun Z => by
        unfold vacq_pol
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ j : Fin 4, |g| ^ ((j : ℕ) + 1) * (B * zN (L := L) R₀ Z ^ 7) := Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_pow]
              exact mul_le_mul_of_nonneg_left (hV.bd.coef_le hB hτ hR₀ hY Z (cen O) j) (by positivity)
          _ = G * B * zN (L := L) R₀ Z ^ 7 := by rw [← Finset.sum_mul]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hGK (hz0 Z)⟩
  have hsum := hasSum_cexp (μ := multivariateGaussian 0 (vacq_col M.dim S)) (n := n) (κ := fun _ => Fin 4)
    (f := Fin.cons (vacq_pol (L := L) g V Y 0) fun t => vacq_pol (L := L) g V Y (O t))
    (g := fun t j Z => ((V j).ev (shFld L (shifts (fun t => cen (O t)) t) (zFld (L := L) Y Z))).1)
    (a := fun _ j => g ^ ((j : ℕ) + 1)) hHb1 hHint
    (fun t => by
      refine Fin.cases ?_ (fun t => ?_) t
      · exact hpol 0
      · exact hpol (O t)) (fun t j => hev j _) (fun t => Summable.of_finite) (fun t Z => by
      rw [tsum_fintype]
      refine Fin.cases ?_ (fun t => ?_) t
      · change vacq_pol (L := L) g V Y 0 Z = _
        unfold vacq_pol
        rw [cen_zero]; rfl
      · rfl)
  have h1 := hsum.tsum_eq
  rw [tsum_fintype] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun js _ => ?_
  congr 1
  unfold pickOrd
  exact Finset.prod_pow_eq_pow_sum _ _ _

/-- Monomials in the fluctuation are integrable. -/
lemma vacq_integrable_mprod {m : ℕ} [NeZero m] {S : TorusSite (m * L) → TorusSite (m * L) → ℝ}
    {Q : Matrix (TorusSite (m * L) × Fin M.dim) (TorusSite (m * L) × Fin M.dim) ℝ} {c : ℝ}
    (hprec : IsPrec (vacq_col M.dim S) Q c) (w : List (TorusSite (m * L) × Fin M.dim)) :
    Integrable (fun Z => mprod (fun q => Z q) w) (multivariateGaussian 0 (vacq_col M.dim S)) := by
  refine (vacq_integrable_zN hprec le_rfl w.length).mono'
    (measurable_mprod (ζ := fun (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) q => Z q)
      (fun q => (measurable_pi_apply q).comp (PiLp.continuous_ofLp 2 _).measurable) w).aestronglyMeasurable
    (Eventually.of_forall fun Z => ?_)
  rw [Real.norm_eq_abs]
  have h2 : ∀ q, |Z q| ≤ zN (L := L) 0 Z * 1 := fun q => by
    have h3 := Finset.single_le_sum (f := fun q => |Z q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q)
    unfold zN
    dsimp only at h3
    linarith
  refine (abs_mprod_le (w := fun _ => 1) h2 w).trans (le_of_eq ?_)
  simp [mprod]

end Orders

/-! ### 2. The connected expectations of one step -/

section Cum

variable (𝒟 : VacData M σ) {m : ℕ} [NeZero m] {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
  {spec : GroupObsSpec M 𝒟.L} {τ β : ℝ} {s : DI M 𝒟.L σ β} {B r : ℝ} {V : Fin 4 → Fam (Leg M.dim)}

lemma vacq_torY_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ} (hy : ∀ x a, |y x a| ≤ R₀)
    (x : TorusSite m) (a : Fin M.dim) : |𝒟.torY m y x a| ≤ R₀ := by
  unfold VacData.torY VacData.extTor VacData.extBall
  dsimp only
  split_ifs with h
  · exact hy _ _
  · simpa using hR₀

lemma vacq_law_full : 𝒟.full.law m = multivariateGaussian 0 (vacq_col M.dim (torusC 𝒟.fam 𝒟.h m)) :=
  law_full 𝒟.h 𝒟.lists m

lemma vacq_law_short : 𝒟.model.law m = multivariateGaussian 0 (vacq_col M.dim (windowCov 𝒟.fam 𝒟.h m 𝒟.R)) := by
  unfold StepModel.law VacData.model shortModel vacq_col
  simp only [NeZero.ne m, dite_false]

/-- **The connected expectations as a finite sum.** -/
theorem vacq_cumAt_eq (hτ : 0 ≤ τ) (hV : VertexOrders M T 𝒟.fam spec s τ B r V) (hc : ∀ j, Countable (V j).ι)
    (hB : 0 ≤ B) {S : TorusSite (m * 𝒟.L) → TorusSite (m * 𝒟.L) → ℝ}
    {Q : Matrix (TorusSite (m * 𝒟.L) × Fin M.dim) (TorusSite (m * 𝒟.L) × Fin M.dim) ℝ} {c : ℝ}
    (hprec : IsPrec (vacq_col M.dim S) Q c) {y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ} (hy : ∀ x a, |y x a| ≤ 1) :
    𝒟.cumAt m (multivariateGaussian 0 (vacq_col M.dim S)) (𝒟.polAt m V y) =
      ∑ n ∈ Finset.range 4, pickWt n * ∑ O ∈ Fintype.piFinset fun _ : Fin n => 𝒟.nearTor m,
        ∑ js : Fin (n + 1) → Fin 4, 𝒟.g ^ pickOrd js * vacq_exp S V (𝒟.torY m y) js fun t => cen (O t) := by
  unfold VacData.cumAt
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold pickWt
  congr 1
  refine Finset.sum_congr rfl fun O _ => ?_
  exact vacq_cexp_pol hτ hV hc hB hprec zero_le_one (vacq_torY_le 𝒟 zero_le_one hy) 𝒟.g O

/-- A polynomial in the field on the torus is a polynomial in the field on the ball. -/
lemma vacq_subst (p : MvPolynomial (TorusSite m × Fin M.dim) ℝ) :
    ∃ q : MvPolynomial ({x // x ∈ 𝒟.ball} × Fin M.dim) ℝ, q.totalDegree ≤ p.totalDegree ∧
      ∀ y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ, (q.eval fun i => y i.1 i.2) = p.eval (𝒟.extTor m y) := by
  let v : TorusSite m × Fin M.dim → MvPolynomial ({x // x ∈ 𝒟.ball} × Fin M.dim) ℝ := fun i =>
    if h : cellLift i.1 ∈ 𝒟.ball then MvPolynomial.X (⟨cellLift i.1, h⟩, i.2) else 0
  refine ⟨MvPolynomial.aeval v p, totalDegree_aeval_le (fun i => ?_) p, fun y => ?_⟩
  · simp only [v]
    split_ifs
    · exact (MvPolynomial.totalDegree_X _).le
    · simp
  · rw [eval_aeval_sub]
    refine congrArg (fun z => MvPolynomial.eval z p) (funext fun i => ?_)
    unfold VacData.extTor VacData.extBall
    simp only [v]
    split_ifs <;> simp

/-- **The connected expectations are polynomials.** -/
theorem vacq_cumAt_poly (hτ : 0 ≤ τ) (hV : VertexOrders M T 𝒟.fam spec s τ B r V)
    {μ : Measure (EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim))}
    (hint : ∀ l : List (TorusSite (m * 𝒟.L) × Fin M.dim), Integrable (fun Z => mprod (fun q => Z q) l) μ) :
    ∃ p : MvPolynomial ({x // x ∈ 𝒟.ball} × Fin M.dim) ℝ, p.totalDegree ≤ 24 ∧
      ∀ y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ, (p.eval fun i => y i.1 i.2) = 𝒟.cumAt m μ (𝒟.polAt m V y) := by
  let v : TorusSite m → (TorusSite m × Fin M.dim → ℝ) → (TorusSite (m * 𝒟.L) × Fin M.dim → ℝ) → ℝ := fun O Y Z =>
    ∑ j : Fin 4, 𝒟.g ^ ((j : ℕ) + 1) * ((V j).ev fun x => Sum.elim Y Z (legCls 𝒟.L m (cen O) x)).1
  have hv : ∀ O, PolyIn 6 (v O) := fun O => PolyIn.sum fun j =>
    ((coef_polyIn hV hτ (cen O) j).mono (by omega)).const_mul _
  have hvp : ∀ (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) (O : TorusSite m)
      (Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)),
      𝒟.polAt m V y O Z = v O (𝒟.extTor m y) fun q => Z q := fun y O Z => by
    unfold VacData.polAt
    exact Finset.sum_congr rfl fun j _ => by rw [legCls_eq]; rfl
  have hc : ∀ (n : ℕ) (O : Fin n → TorusSite m), ∃ p : MvPolynomial (TorusSite m × Fin M.dim) ℝ,
      p.totalDegree ≤ 6 + 6 * n ∧ ∀ y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ,
        p.eval (𝒟.extTor m y) = cexp μ (Fin.cons (𝒟.polAt m V y 0) fun t => 𝒟.polAt m V y (O t)) := fun n O => by
    let f : Fin (n + 1) → (TorusSite m × Fin M.dim → ℝ) → (TorusSite (m * 𝒟.L) × Fin M.dim → ℝ) → ℝ :=
      Fin.cons (v 0) fun t => v (O t)
    have hf : ∀ t, PolyIn 6 (f t) := fun t => by
      refine Fin.cases ?_ (fun t => ?_) t
      · exact hv 0
      · exact hv (O t)
    obtain ⟨p, hp1, hp2⟩ := cexp_poly (e := fun _ => 6)
      (ζ := fun (Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)) q => Z q) hint hf
    refine ⟨p, hp1.trans (by simp [mul_comm]), fun y => ?_⟩
    rw [hp2]
    congr 1
    funext t Z
    refine Fin.cases ?_ (fun t => ?_) t
    · exact (hvp y 0 Z).symm
    · exact (hvp y (O t) Z).symm
  choose p hp1 hp2 using hc
  obtain ⟨q, hq1, hq2⟩ := vacq_subst 𝒟 (∑ n ∈ Finset.range 4, MvPolynomial.C ((-1) ^ n / ((n + 1).factorial : ℝ)) *
    ∑ O ∈ Fintype.piFinset fun _ : Fin n => 𝒟.nearTor m, p n O)
  refine ⟨q, hq1.trans ?_, fun y => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun n hn => (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have := Finset.mem_range.mp hn
    exact MvPolynomial.totalDegree_finsetSum_le fun O _ => (hp1 n O).trans (by omega)
  · rw [hq2, map_sum]
    unfold VacData.cumAt
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, MvPolynomial.eval_C, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun O _ => hp2 n O y

/-- Small polynomials on the domain of the fields. -/
lemma vacq_jet {N : ℕ} {C : ℝ} (hC : ∀ {S : Type} [Fintype S] {d : ℕ} (p : MvPolynomial (S × Fin d) ℝ),
    p.totalDegree ≤ N → ∀ η ρ : ℝ, 0 ≤ η → 1 ≤ ρ →
      (∀ y : S → Fin d → ℝ, (∀ x a, |y x a| ≤ 1) → |p.eval fun i => y i.1 i.2| ≤ η) →
      JetLe (Metric.ball 0 ρ) (C * ρ ^ N * η) fun y : S → Fin d → ℝ => p.eval fun i => y i.1 i.2)
    {p : MvPolynomial ({x // x ∈ 𝒟.ball} × Fin M.dim) ℝ} (hp : p.totalDegree ≤ N) {η K : ℝ} (hη : 0 ≤ η)
    (hρ : 1 ≤ 𝒟.jetRad) (h : ∀ y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ, (∀ x a, |y x a| ≤ 1) →
      |p.eval fun i => y i.1 i.2| ≤ η) (hK : C * 𝒟.jetRad ^ N * η ≤ K)
    {f : ({x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) → ℝ} (hf : ∀ y, f y = p.eval fun i => y i.1 i.2) :
    JetLe 𝒟.jetDom K f :=
  (((hC p hp η 𝒟.jetRad hη hρ h).subset fun y hy => by
    rw [mem_ball_zero_iff]; exact hy.1).mono hK).congr hf

end Cum

/-! ### 3. Sizes -/

section Sizes

variable {𝒟 : VacData M σ}

lemma vacq_jetRad (h : 𝒟.Nums) : 1 ≤ 𝒟.jetRad := by
  have h1 : (1 : ℝ) ≤ 𝒟.R' := by exact_mod_cast h.one_le_R'
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) h.one_le_pn

lemma vacq_card_near (h : 𝒟.Nums) (m : ℕ) [NeZero m] :
    ((𝒟.nearTor m).card : ℝ) ≤ 2 ^ 15 * (𝒟.R' : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ 𝒟.R' := by exact_mod_cast h.one_le_R'
  have h2 : (𝒟.nearTor m).card ≤ (2 * (8 * 𝒟.R') + 1) ^ 2 := by
    refine Finset.card_image_le.trans ?_
    unfold VacData.nearBall latticeBall
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Int.card_Icc]
    have : ((((8 * 𝒟.R' : ℕ) : ℤ) + 1 - -((8 * 𝒟.R' : ℕ) : ℤ))).toNat = 2 * (8 * 𝒟.R') + 1 := by omega
    rw [this, sq]
  have h3 : ((𝒟.nearTor m).card : ℝ) ≤ (2 * (8 * (𝒟.R' : ℝ)) + 1) ^ 2 := by exact_mod_cast h2
  refine h3.trans ?_
  nlinarith

lemma vacq_g_nonneg : 0 ≤ 𝒟.g := Real.sqrt_nonneg _

lemma vacq_g_le_one (h : 𝒟.Nums) : 𝒟.g ≤ 1 :=
  Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ h.b_one)

lemma vacq_g_five (h : 𝒟.Nums) : 𝒟.g ^ 5 ≤ 8 * 𝒟.H' ^ (-(5 / 2) : ℝ) := by
  have hH : 0 < 𝒟.H' := by linarith [h.one_le_H']
  have hb : 0 < 𝒟.b := by linarith [h.b_one]
  have h1 : 𝒟.b⁻¹ ≤ 2 * 𝒟.H'⁻¹ := by
    rw [inv_le_comm₀ hb (by positivity)]
    calc (2 * 𝒟.H'⁻¹)⁻¹ = 𝒟.H' / 2 := by field_simp
      _ ≤ _ := h.b_ge
  have h2 : 𝒟.g ^ 5 = 𝒟.b⁻¹ ^ (5 / 2 : ℝ) := by
    unfold VacData.g
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  rw [h2]
  calc 𝒟.b⁻¹ ^ (5 / 2 : ℝ) ≤ (2 * 𝒟.H'⁻¹) ^ (5 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ = 2 ^ (5 / 2 : ℝ) * 𝒟.H' ^ (-(5 / 2) : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow hH.le, ← Real.rpow_neg hH.le]
    _ ≤ 2 ^ (3 : ℝ) * 𝒟.H' ^ (-(5 / 2) : ℝ) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by positivity)
    _ = _ := by norm_num

/-- Exponentials of the radius are smaller than every power. -/
lemma vacq_exp_small {c : ℝ} (hc : 0 < c) (q : ℝ) :
    ∀ᶠ H' : ℝ in atTop, Real.exp (-(c * (levelRad H' : ℝ))) ≤ H' ^ (-q) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (q / c)), eventually_gt_atTop 0] with H' h1 h2
  have h3 : 1 ≤ Real.log H' := (le_max_left _ _).trans h1
  have h4 : q ≤ Real.log H' * c := (div_le_iff₀ hc).mp ((le_max_right _ _).trans h1)
  have h5 : Real.log H' ^ 2 ≤ (levelRad H' : ℝ) := Nat.le_ceil _
  rw [Real.rpow_def_of_pos h2]
  refine Real.exp_le_exp.mpr ?_
  have h6 := mul_le_mul_of_nonneg_left h5 hc.le
  nlinarith

/-- The powers of the scales that occur, in front of a small number. -/
lemma vacq_size (C : ℝ) (P : ℝ) : ∀ᶠ H' : ℝ in atTop, ∀ 𝒟 : VacData M σ, 𝒟.H' = H' → 𝒟.P = P → 𝒟.Nums →
    C * (𝒟.jetRad ^ 24 * (𝒟.R' : ℝ) ^ 6) * H' ^ (-(5 / 2) : ℝ) ≤ 1 / 8 * H' ^ (-(21 / 10) : ℝ) := by
  filter_upwards [eventually_polylog_mul_le (8 * |C|) 54 P (show (-(5 / 2) : ℝ) < -(21 / 10) by norm_num),
    eventually_gt_atTop 0] with H' h1 h2 𝒟 e1 e2 hN
  have hR : (1 : ℝ) ≤ 𝒟.R' := by exact_mod_cast hN.one_le_R'
  have hp := hN.one_le_pn
  have h3 : 𝒟.jetRad ^ 24 * (𝒟.R' : ℝ) ^ 6 ≤ (levelRad H' : ℝ) ^ 54 * (Real.log H' ^ P) ^ 54 := by
    have h4 : (levelRad H' : ℝ) = 𝒟.R' := by unfold VacData.R'; rw [e1]
    have h5 : Real.log H' ^ P = 𝒟.pn := by unfold VacData.pn; rw [e1, e2]
    rw [h4, h5]
    unfold VacData.jetRad
    calc _ = (𝒟.R' : ℝ) ^ 54 * 𝒟.pn ^ 24 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (by norm_num)) (by positivity)
  have h6 : 0 ≤ 𝒟.jetRad ^ 24 * (𝒟.R' : ℝ) ^ 6 := by
    have := vacq_jetRad hN; positivity
  have h7 : 0 ≤ H' ^ (-(5 / 2) : ℝ) := by positivity
  have h8 : C * (𝒟.jetRad ^ 24 * (𝒟.R' : ℝ) ^ 6) ≤ |C| * ((levelRad H' : ℝ) ^ 54 * (Real.log H' ^ P) ^ 54) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) h6).trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg C))
  have h9 := mul_le_mul_of_nonneg_right h8 h7
  linarith

end Sizes

end PCMMassGap
