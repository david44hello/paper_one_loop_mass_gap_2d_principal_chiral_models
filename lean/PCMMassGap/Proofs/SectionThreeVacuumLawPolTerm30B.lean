-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitPlaneCoef30B
public import PCMMassGap.Proofs.SectionThreeVacuumFullExp30B
import Mathlib

/-!
# Section 3, the vacuum part: connected expectations of the coefficient families under a Gaussian law

* `vacq_hasSum_torTerm`: the connected expectation is the sum of contractions, for every covariance with a precision.
* `vacq_exp_lip`: Lipschitz dependence on the covariance.
* `vacq_exp_decay`: decay in the distance of the anchors, for the complete covariance.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β : ℝ}

/-! ### 1. The sum of contractions -/

/-- The covariance `S` in all colors. -/
def vacq_col {n : ℕ} (d : ℕ) (S : TorusSite n → TorusSite n → ℝ) :
    Matrix (TorusSite n × Fin d) (TorusSite n × Fin d) ℝ :=
  Matrix.of fun p p' => if p.2 = p'.2 then S p.1 p'.1 else 0

/-- The covariance `S` as a function of fine letters. -/
def vacq_cov {n : ℕ} {d : ℕ} (S : TorusSite n → TorusSite n → ℝ) (x y : FLeg d) : ℝ :=
  if x.2 = y.2 then S (projTorus n x.1) (projTorus n y.1) else 0

/-- One connected expectation of the coefficient families: orders `js`, anchors `O`. -/
noncomputable def vacq_exp {m : ℕ} [NeZero m] (S : TorusSite (m * L) → TorusSite (m * L) → ℝ) (V : Fin 4 → Fam (Leg M.dim))
    (Y : TorusSite m → Fin M.dim → ℝ) {n : ℕ} (js : Fin (n + 1) → Fin 4) (O : Fin n → LatticeSite) : ℝ :=
  cexp (ProbabilityTheory.multivariateGaussian 0 (vacq_col M.dim S))
    fun t Z => ((V (js t)).ev (shFld L (shifts O t) (zFld (L := L) Y Z))).1

variable {s : DI M L σ β} {B r : ℝ} {V : Fin 4 → Fam (Leg M.dim)}

/-- Powers of the size of the fluctuation are integrable. -/
lemma vacq_integrable_zN {m : ℕ} [NeZero m] {S : TorusSite (m * L) → TorusSite (m * L) → ℝ}
    {Q : Matrix (TorusSite (m * L) × Fin M.dim) (TorusSite (m * L) × Fin M.dim) ℝ} {c R₀ : ℝ}
    (hprec : IsPrec (vacq_col M.dim S) Q c) (hR₀ : 0 ≤ R₀) (k : ℕ) :
    Integrable (fun Z => zN (L := L) R₀ Z ^ k) (ProbabilityTheory.multivariateGaussian 0 (vacq_col M.dim S)) := by
  have hc0 := hprec.pos
  obtain ⟨C₁, hC₁⟩ := zN_pow_le (M := M) (L := L) (m := m) hR₀ (show 0 < c / 4 by positivity) k
  have h1 := hprec.integrable_exp_sq (a := c / 4) (by linarith)
  refine (h1.const_mul C₁).mono' ((measurable_zN R₀).pow_const k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun Z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (zero_le_one.trans (one_le_zN hR₀ Z)) _)]
  exact hC₁ Z

/-- Contraction of one choice of orders and anchors, for every covariance with a precision. -/
lemma vacq_hasSum_torTerm (hτ : 0 ≤ τ) (hV : VertexOrders M T fam spec s τ B r V) (hc : ∀ j, Countable (V j).ι)
    (hB : 0 ≤ B) {m : ℕ} [NeZero m] {S : TorusSite (m * L) → TorusSite (m * L) → ℝ}
    {Q : Matrix (TorusSite (m * L) × Fin M.dim) (TorusSite (m * L) × Fin M.dim) ℝ} {c : ℝ}
    (hprec : IsPrec (vacq_col M.dim S) Q c)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {Y : TorusSite m → Fin M.dim → ℝ} (hY : ∀ x a, |Y x a| ≤ R₀) {n : ℕ}
    (js : Fin (n + 1) → Fin 4) (O : Fin n → LatticeSite) :
    HasSum (fun i : ∀ t, (V (js t)).ι => torTerm L (vacq_cov S) (fun t => V (js t)) (yFld Y) i O)
      (vacq_exp S V Y js O) := by
  unfold vacq_exp
  have : ∀ t, Countable (V (js t)).ι := fun t => hc (js t)
  have hN1 : ∀ Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim), 1 ≤ zN (L := L) R₀ Z :=
    fun Z => one_le_zN hR₀ Z
  have hw : ∀ x, 1 ≤ lwt (d := M.dim) L τ 0 x := fun x => one_le_lwt L hτ 0 x
  set Hb : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) → ℝ := fun Z =>
    (B + 1) * zN (L := L) R₀ Z ^ 7 with hHb
  have hHb1 : ∀ Z, 1 ≤ Hb Z := fun Z =>
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (hN1 Z))
  have hHint : Integrable (fun Z => Hb Z ^ (n + 1))
      (ProbabilityTheory.multivariateGaussian 0 (vacq_col M.dim S)) := by
    refine ((vacq_integrable_zN hprec hR₀ (7 * (n + 1))).const_mul ((B + 1) ^ (n + 1))).congr
      (Filter.Eventually.of_forall fun Z => ?_)
    simp only [Hb]
    rw [mul_pow, ← pow_mul]
  let W : ∀ t, (V (js t)).ι → ℝ := fun t i => mprod (lwt L τ 0) ((V (js t)).m i)
  have hW1 : ∀ t i, 1 ≤ W t i := fun t i => one_le_mprod hw _
  have hsum := hasSum_cexp (μ := ProbabilityTheory.multivariateGaussian 0 (vacq_col M.dim S)) (n := n)
    (κ := fun t => (V (js t)).ι)
    (f := fun t Z => ((V (js t)).ev (shFld L (shifts O t) (zFld (L := L) Y Z))).1)
    (g := fun t i Z => (W t i)⁻¹ * mprod (shFld L (shifts O t) (zFld (L := L) Y Z)) ((V (js t)).m i))
    (a := fun t i => W t i * ((V (js t)).a i).1) hHb1 hHint
    (fun t => ⟨(measurable_ev hτ hV.bd hc hR₀ hY (js t) (shifts O t)).aestronglyMeasurable, fun Z =>
      (hV.bd.coef_le hB hτ hR₀ hY Z (shifts O t) (js t)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (zero_le_one.trans (hN1 Z)) 7))⟩)
    (fun t i => ⟨((measurable_mprod (measurable_zFld Y (shifts O t)) _).const_mul _).aestronglyMeasurable, fun Z => by
      have h1 := abs_mprod_le (ζ := shFld L (shifts O t) (zFld (L := L) Y Z)) (w := lwt L τ 0)
        (s := zN (L := L) R₀ Z) (fun x => (zFld_le hR₀ hY Z (shifts O t) x).trans
          (le_mul_of_one_le_right (zero_le_one.trans (hN1 Z)) (hw x))) ((V (js t)).m i)
      have hW0 : 0 < W t i := zero_lt_one.trans_le (hW1 t i)
      have hlen : ((V (js t)).m i).length ≤ 7 := by have := (hV.len (js t) i).1; omega
      rw [abs_mul, abs_of_pos (inv_pos.mpr hW0), inv_mul_le_iff₀ hW0]
      calc _ ≤ zN (L := L) R₀ Z ^ ((V (js t)).m i).length * W t i := h1
        _ ≤ zN (L := L) R₀ Z ^ 7 * W t i :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hN1 Z) hlen) hW0.le
        _ ≤ Hb Z * W t i := mul_le_mul_of_nonneg_right (by
            simp only [Hb]
            exact le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans (hN1 Z)) 7) (by linarith)) hW0.le
        _ = _ := mul_comm _ _⟩)
    (fun t => by
      refine Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => ?_)
        ((hV.norm (js t)).summable s.hA fun x => zero_le_one.trans (hw x))
      rw [abs_mul, abs_of_nonneg (zero_le_one.trans (hW1 t i)), mul_comm]
      exact mul_le_mul_of_nonneg_right ((norm_fst_le _).trans (norm_le_pairNorm s.hA _))
        (zero_le_one.trans (hW1 t i)))
    (fun t Z => by
      have h1 := ((hV.norm (js t)).norm_ev_le_deg s.hA hw (n := 7)
        (fun i => by have := (hV.len (js t) i).1; omega) (hN1 Z)
        fun x => (zFld_le hR₀ hY Z (shifts O t) x).trans
          (le_mul_of_one_le_right (zero_le_one.trans (hN1 Z)) (hw x))).1
      have h2 : ((V (js t)).ev (shFld L (shifts O t) (zFld (L := L) Y Z))).1 =
          ∑' i, ((V (js t)).term (shFld L (shifts O t) (zFld (L := L) Y Z)) i).1 :=
        ((h1.hasSum.map (AddMonoidHom.fst ℝ ℝ) continuous_fst).tsum_eq).symm
      rw [h2]
      refine tsum_congr fun i => ?_
      have hW0 : W t i ≠ 0 := (zero_lt_one.trans_le (hW1 t i)).ne'
      unfold Fam.term
      rw [Prod.smul_fst, smul_eq_mul]
      field_simp)
  refine Eq.mp (congrArg (fun F => HasSum F _) (funext fun i => ?_)) hsum
  have h1 : (fun (t : Fin (n + 1)) (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) =>
      (W t (i t))⁻¹ * mprod (shFld L (shifts O t) (zFld (L := L) Y Z)) ((V (js t)).m (i t))) =
      fun t Z => ((W t (i t))⁻¹ * mprod (yFld Y) ((cPart ((V (js t)).m (i t))).map (shC (shifts O t)))) *
        mprod (fun x : FLeg M.dim => Z (projTorus (m * L) x.1, x.2)) (fLists L (fun t => (V (js t)).m (i t)) O t) := by
    funext t Z; rw [mprod_zFld]; unfold fLists; ring
  rw [h1, cexp_scale, cexp_monomials hprec (projTorus (m * L) 0, ⟨0, M.dim_pos⟩)
    (fun x : FLeg M.dim => (projTorus (m * L) x.1, x.2)) (fLists L (fun t => (V (js t)).m (i t)) O)]
  unfold torTerm cList
  rw [mprod_flatten_ofFn, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have h2 : (∏ t, W t (i t)) * ∏ t, (W t (i t))⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun t _ => mul_inv_cancel₀ (zero_lt_one.trans_le (hW1 t (i t))).ne'
  have h3 : conn (fun x y : FLeg M.dim => vacq_col M.dim S (projTorus (m * L) x.1, x.2) (projTorus (m * L) y.1, y.2))
      (fLists L (fun t => (V (js t)).m (i t)) O) = conn (vacq_cov S) (fLists L (fun t => (V (js t)).m (i t)) O) := rfl
  rw [h3]
  calc _ = ((∏ t, W t (i t)) * ∏ t, (W t (i t))⁻¹) * ((∏ t, ((V (js t)).a (i t)).1) *
        conn (vacq_cov S) (fLists L (fun t => (V (js t)).m (i t)) O) *
        ∏ t, mprod (yFld Y) ((cPart ((V (js t)).m (i t))).map (shC (shifts O t)))) := by ring
    _ = _ := by rw [h2, one_mul]

/-! ### 2. Bounds -/

section Bounds

variable {r' : ℕ} {W : Fin (r' + 1) → Fam (Leg M.dim)} {Y : CLeg M.dim → ℝ}

/-- Sum over all monomials of a bound of the connected parts. -/
lemma vacq_tsum_le (hτ : 0 ≤ τ) (hW : ∀ t, (W t).NormLe 0 (lwt L τ 0) B) (hY : ∀ y, |Y y| ≤ 1)
    (O : Fin r' → LatticeSite) (F : (∀ t, (W t).ι) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ i, |F i| ≤ K * Real.exp (τ * ∑ t, fRad L ((W t).m (i t))))
    (hs : Summable fun i => (∏ t, ((W t).a (i t)).1) * F i * mprod Y (cList (fun t => (W t).m (i t)) O)) :
    |∑' i, (∏ t, ((W t).a (i t)).1) * F i * mprod Y (cList (fun t => (W t).m (i t)) O)| ≤ K * |B| ^ (r' + 1) := by
  classical
  let U : (∀ t, (W t).ι) → ℝ := fun i => ∏ t, pairNorm 0 ((W t).a (i t)) * mprod (lwt L τ 0) ((W t).m (i t))
  have hU0 : ∀ i, 0 ≤ U i := fun i => Finset.prod_nonneg fun t _ => mul_nonneg
    (pairNorm_nonneg le_rfl _) (mprod_nonneg (fun y => (lwt_pos L τ 0 y).le) _)
  have hUs : ∀ S : Finset (∀ t, (W t).ι), ∑ i ∈ S, U i ≤ |B| ^ (r' + 1) := fun S =>
    (sum_pi_le_of_le (f := fun t i => pairNorm 0 ((W t).a i) * mprod (lwt L τ 0) ((W t).m i))
      (fun t i => mul_nonneg (pairNorm_nonneg le_rfl _) (mprod_nonneg (fun y => (lwt_pos L τ 0 y).le) _))
      (b := fun _ => |B|) (fun t S'' => (hW t S'').trans (le_abs_self B)) S).trans (by simp)
  have hUsum : Summable U := summable_of_sum_le hU0 hUs
  have hcoef : ∀ i : ∀ t, (W t).ι,
      |∏ t, ((W t).a (i t)).1| * Real.exp (τ * ∑ t, fRad L ((W t).m (i t))) ≤ U i := fun i => by
    rw [Finset.abs_prod, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    simp only [U]
    gcongr with t _
    · exact pairNorm_nonneg le_rfl _
    · exact (norm_fst_le _).trans (norm_le_pairNorm le_rfl _)
    · rw [mprod_eq_parts (lwt L τ 0), mprod_fine_lwt]
      have h1 : 1 ≤ mprod (fun y => lwt L τ 0 (.inl y)) (cPart ((W t).m (i t))) :=
        one_le_mprod (fun y => one_le_lwt L hτ 0 _) _
      exact le_mul_of_one_le_left (Real.exp_pos _).le h1
  have hY1 : ∀ i : ∀ t, (W t).ι, |mprod Y (cList (fun t => (W t).m (i t)) O)| ≤ 1 := fun i => by
    rw [abs_mprod]
    refine (mprod_le_mprod (fun _ => abs_nonneg _) hY _).trans (le_of_eq ?_)
    rw [mprod_const, one_pow]
  have hterm : ∀ i, ‖(∏ t, ((W t).a (i t)).1) * F i * mprod Y (cList (fun t => (W t).m (i t)) O)‖ ≤ K * U i := fun i => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hY1 i)).trans ?_
    calc _ ≤ |∏ t, ((W t).a (i t)).1| * (K * Real.exp (τ * ∑ t, fRad L ((W t).m (i t)))) :=
          mul_le_mul_of_nonneg_left (hF i) (abs_nonneg _)
      _ = K * (|∏ t, ((W t).a (i t)).1| * Real.exp (τ * ∑ t, fRad L ((W t).m (i t)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcoef i) hK
  rw [← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded (hUsum.mul_left K).hasSum hterm).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le hU0 hUs) hK

end Bounds

lemma vacq_pair_abs {X : Type} {n : ℕ} (C : X → X → ℝ) (l : Fin (n + 1) → List X) :
    |conn C l| = pairNorm 0 (conn (fun x y => ((C x y, C x y) : RPair)) l) := by
  have h1 : conn (fun x y => ((C x y, C x y) : RPair)) l = (conn C l, conn C l) :=
    Prod.ext (conn_fst _ _) (conn_snd _ _)
  rw [h1, pairNorm_diag]

/-- **Lipschitz dependence on the covariance.** -/
theorem vacq_exp_lip (n : ℕ) {K : ℝ} (hK : 1 ≤ K) : ∃ K' : ℝ, 1 ≤ K' ∧
    ∀ {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
      {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β : ℝ}
      {s : DI M L σ β} {B r : ℝ} {V : Fin 4 → Fam (Leg M.dim)}, 0 ≤ τ → VertexOrders M T fam spec s τ B r V →
      (∀ j, Countable (V j).ι) → 0 ≤ B → ∀ {m : ℕ} [NeZero m] {S S' : TorusSite (m * L) → TorusSite (m * L) → ℝ}
      {Q Q' : Matrix (TorusSite (m * L) × Fin M.dim) (TorusSite (m * L) × Fin M.dim) ℝ} {c c' η : ℝ},
      IsPrec (vacq_col M.dim S) Q c → IsPrec (vacq_col M.dim S') Q' c' → 0 ≤ η → (∀ x y, |S x y| ≤ K) →
      (∀ x y, |S' x y| ≤ K) → (∀ x y, |S x y - S' x y| ≤ η) → ∀ {Y : TorusSite m → Fin M.dim → ℝ},
      (∀ x a, |Y x a| ≤ 1) → ∀ (js : Fin (n + 1) → Fin 4) (O : Fin n → LatticeSite),
        |vacq_exp S V Y js O - vacq_exp S' V Y js O| ≤ K' * η * B ^ (n + 1) := by
  obtain ⟨K', hK', hlip⟩ := conn_lipschitz n ((n + 1) * 6) hK
  refine ⟨K', hK', fun {M T L _ fam spec τ σ β s B r V} hτ hV hc hB {m _ S S' Q Q' c c' η} hQ hQ' hη hS hS' hSS {Y} hY
    js O => ?_⟩
  have h1 := vacq_hasSum_torTerm hτ hV hc hB hQ zero_le_one hY js O
  have h2 := vacq_hasSum_torTerm hτ hV hc hB hQ' zero_le_one hY js O
  have hnorm : ∀ j, (V j).NormLe 0 (lwt L τ 0) B := fun j S => (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (by
      unfold pairNorm; have := mul_nonneg s.hA (abs_nonneg (((V j).a i).1 - ((V j).a i).2)); linarith)
      (mprod_nonneg (fun x => (lwt_pos L τ 0 x).le) _)).trans (hV.norm j S)
  have hlen : ∀ j i, ((V j).m i).length ≤ 6 := fun j i => by have := (hV.len j i).1; omega
  have hcov : ∀ {S : TorusSite (m * L) → TorusSite (m * L) → ℝ}, (∀ x y, |S x y| ≤ K) → ∀ x y : FLeg M.dim,
      |vacq_cov S x y| ≤ K := fun h x y => by
    unfold vacq_cov
    split_ifs
    · exact h _ _
    · rw [abs_zero]; linarith
  have hd := h1.sub h2
  have heq : ∀ i : ∀ t, (V (js t)).ι, torTerm L (vacq_cov S) (fun t => V (js t)) (yFld Y) i O -
      torTerm L (vacq_cov S') (fun t => V (js t)) (yFld Y) i O = (∏ t, ((V (js t)).a (i t)).1) *
        (conn (vacq_cov S) (fLists L (fun t => (V (js t)).m (i t)) O) -
          conn (vacq_cov S') (fLists L (fun t => (V (js t)).m (i t)) O)) *
        mprod (yFld Y) (cList (fun t => (V (js t)).m (i t)) O) := fun i => by unfold torTerm; ring
  rw [← hd.tsum_eq, tsum_congr heq]
  have h3 := vacq_tsum_le (L := L) (W := fun t => V (js t)) (Y := yFld Y) hτ (fun t => hnorm (js t))
    (fun y => hY _ _) O (fun i => conn (vacq_cov S) (fLists L (fun t => (V (js t)).m (i t)) O) -
      conn (vacq_cov S') (fLists L (fun t => (V (js t)).m (i t)) O)) (K := K' * η) (by positivity) (fun i => ?_)
    (hd.summable.congr heq)
  · rwa [abs_of_nonneg hB] at h3
  · have h4 := (hlip (A := 0) (η := η) le_rfl hη (fLists L (fun t => (V (js t)).m (i t)) O)
      (fun x y => ((vacq_cov S x y, vacq_cov S x y) : RPair)) (fun x y => ((vacq_cov S' x y, vacq_cov S' x y) : RPair))
      (sum_length_fLists_le L (fun t => hlen (js t) (i t)) O)
      (fun _ _ x _ y _ => by rw [pairNorm_diag]; exact hcov hS x y)
      (fun _ _ x _ y _ => by rw [pairNorm_diag]; exact hcov hS' x y)
      fun _ _ x _ y _ => by
        rw [Prod.mk_sub_mk, pairNorm_diag]
        unfold vacq_cov
        split_ifs
        · exact hSS _ _
        · rw [sub_zero, abs_zero]; exact hη).2
    have h5 : ∀ S : TorusSite (m * L) → TorusSite (m * L) → ℝ,
        conn (fun x y => ((vacq_cov S x y, vacq_cov S x y) : RPair)) (fLists L (fun t => (V (js t)).m (i t)) O) =
        (conn (vacq_cov S) (fLists L (fun t => (V (js t)).m (i t)) O),
          conn (vacq_cov S) (fLists L (fun t => (V (js t)).m (i t)) O)) := fun S =>
      Prod.ext (conn_fst _ _) (conn_snd _ _)
    rw [h5, h5, Prod.mk_sub_mk, pairNorm_diag] at h4
    refine h4.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg hτ ?_)))
    exact Finset.sum_nonneg fun t _ => fRad_nonneg L _

/-- **Decay in the distance of the anchors.** -/
theorem vacq_exp_decay (n : ℕ) {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 ≤ ε) : ∃ K' : ℝ, 1 ≤ K' ∧
    ∀ {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
      {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β : ℝ}
      {s : DI M L σ β} {B r : ℝ} {V : Fin 4 → Fam (Leg M.dim)}, ε ≤ τ → VertexOrders M T fam spec s τ B r V →
      (∀ j, Countable (V j).ι) → 0 ≤ B → ∀ {m : ℕ} [NeZero m] {S : TorusSite (m * L) → TorusSite (m * L) → ℝ}
      {Q : Matrix (TorusSite (m * L) × Fin M.dim) (TorusSite (m * L) × Fin M.dim) ℝ} {c : ℝ},
      IsPrec (vacq_col M.dim S) Q c → (∀ x y, |S x y| ≤ K * Real.exp (-ε * (torusL1Dist (m * L) x y / L))) →
      ∀ {Y : TorusSite m → Fin M.dim → ℝ}, (∀ x a, |Y x a| ≤ 1) → ∀ (js : Fin (n + 1) → Fin 4)
      (O : Fin n → TorusSite m), |vacq_exp S V Y js fun t => cen (O t)| ≤
        K' * Real.exp (-(ε / (n + 1) ^ 2) * ∑ t, latDist (cen (O t)) 0) * B ^ (n + 1) := by
  obtain ⟨K', hK', hdec⟩ := conn_shift_decay n 6 hK
  refine ⟨K', hK', fun {M T L _ fam spec τ σ β s B r V} hετ hV hc hB {m _ S Q c} hQ hS {Y} hY js O => ?_⟩
  have hτ : 0 ≤ τ := hε.trans hετ
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have h1 := vacq_hasSum_torTerm hτ hV hc hB hQ zero_le_one hY js fun t => cen (O t)
  have hnorm : ∀ j, (V j).NormLe 0 (lwt L τ 0) B := fun j S => (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (by
      unfold pairNorm; have := mul_nonneg s.hA (abs_nonneg (((V j).a i).1 - ((V j).a i).2)); linarith)
      (mprod_nonneg (fun x => (lwt_pos L τ 0 x).le) _)).trans (hV.norm j S)
  have hlen : ∀ j i, ((V j).m i).length ≤ 6 := fun j i => by have := (hV.len j i).1; omega
  rw [← h1.tsum_eq]
  have h3 := vacq_tsum_le (L := L) (W := fun t => V (js t)) (Y := yFld Y) hτ (fun t => hnorm (js t))
    (fun y => hY _ _) (fun t => cen (O t))
    (fun i => conn (vacq_cov S) (fLists L (fun t => (V (js t)).m (i t)) fun t => cen (O t)))
    (K := K' * Real.exp (-(ε / (n + 1) ^ 2) * ∑ t, latDist (cen (O t)) 0)) (by positivity) (fun i => ?_) h1.summable
  · rw [abs_of_nonneg hB] at h3
    exact h3
  · let δ : LatticeSite → LatticeSite → ℝ := fun a b =>
      torusL1Dist (m * L) (projTorus (m * L) a) (projTorus (m * L) b) / L
    have hr0 : 0 ≤ ∑ t, fRad L ((V (js t)).m (i t)) := Finset.sum_nonneg fun t _ => fRad_nonneg L _
    have h4 := hdec (A := 0) le_rfl hε (d := M.dim) (L := L) δ
      (fun a b => div_nonneg (torusL1Dist_nonneg _ _ _) hL.le)
      (fun a => by simp only [δ]; rw [torusL1Dist_self, zero_div])
      (fun a b => by simp only [δ]; rw [torusL1Dist_symm])
      (fun a b c => by
        simp only [δ]; rw [← add_div]
        exact div_le_div_of_nonneg_right (torusL1Dist_triangle _ _ _ _) hL.le)
      (fun a b => div_le_div_of_nonneg_right (torusL1Dist_proj_le a b) hL.le)
      (fun x y => ((vacq_cov S x y, vacq_cov S x y) : RPair)) (fun x y => by
        rw [pairNorm_diag]
        unfold vacq_cov
        split_ifs
        · exact hS _ _
        · rw [abs_zero]; positivity) (fun t => (V (js t)).m (i t)) (fun t => cen (O t)) (fun t => hlen (js t) (i t))
      fun t => by
        simp only [δ]
        rw [torusL1Dist_cen (L := L) (O t), mul_div_cancel_left₀ _ hL.ne']
    rw [vacq_pair_abs]
    refine h4.trans ?_
    have h5 : Real.exp (ε * ∑ t, fRad L ((V (js t)).m (i t))) ≤ Real.exp (τ * ∑ t, fRad L ((V (js t)).m (i t))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hετ hr0)
    calc _ ≤ K' * Real.exp (τ * ∑ t, fRad L ((V (js t)).m (i t))) *
          Real.exp (-(ε / (n + 1) ^ 2) * ∑ t, latDist (cen (O t)) 0) := by gcongr
      _ = _ := by ring

end PCMMassGap
