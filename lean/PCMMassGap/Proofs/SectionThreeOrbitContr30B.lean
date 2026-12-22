-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitTorusLap30B
public import PCMMassGap.Proofs.SectionThreeOrbitTorus30B
public import PCMMassGap.Proofs.SectionThreeOrbitConn30B
import Mathlib

/-!
# Section 3, the canonical orbit: the coefficients on the torus are contractions

The connected Gaussian expectation of monomials is the contraction `conn`. The expansion coefficient of the anchored
logarithm is therefore a sum of contractions over all monomials and all anchors of the torus.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Monomials -/

lemma cexp_scale {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ} (c : Fin (n + 1) → ℝ)
    (f : Fin (n + 1) → Ω → ℝ) : cexp μ (fun t ω => c t * f t ω) = (∏ t, c t) * cexp μ f := by
  have h := ursell_scale (fun S : Finset (Fin n) => ∫ ω, f 0 ω * ∏ t ∈ S, f t.succ ω ∂μ)
    (fun S => ∫ ω, ∏ t ∈ S, f t.succ ω ∂μ) (c 0) (fun t => c t.succ) Finset.univ
  unfold cexp
  rw [Fin.prod_univ_succ, ← h]
  refine ursell_congr (fun T _ => ?_) fun T _ => ?_
  · rw [← integral_const_mul]
    congr 1; funext ω
    rw [Finset.prod_mul_distrib]; ring
  · rw [← integral_const_mul]
    congr 1; funext ω
    rw [Finset.prod_mul_distrib]

lemma prod_range_get {X : Type} (F : X → ℝ) (c : ℝ) (l : List X) :
    ∏ k ∈ Finset.range l.length, (match l[k]? with
      | some x => F x
      | none => c) = mprod F l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Finset.prod_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, mprod_cons]
    rw [ih, mul_comm]

section Monomials

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S Q : Matrix ι ι ℝ} {c : ℝ} {r : ℕ} {X : Type}

/-- The coordinate of a label. -/
def lblIdx (ix : X → ι) (i₀ : ι) (l : Fin (r + 1) → List X) (p : Lbl r) : ι :=
  match (l (ofLex p).1)[(ofLex p).2]? with
  | some x => ix x
  | none => i₀

lemma prod_lab (ix : X → ι) (i₀ : ι) (l : Fin (r + 1) → List X) (z : ι → ℝ) (t : Fin (r + 1)) :
    ∏ p ∈ lab l t, z (lblIdx ix i₀ l p) = mprod (fun x => z (ix x)) (l t) := by
  unfold lab
  rw [Finset.prod_image fun a _ b _ h => by simpa using h, ← prod_range_get (fun x => z (ix x)) (z i₀) (l t)]
  refine Finset.prod_congr rfl fun k _ => ?_
  unfold lblIdx
  simp only [ofLex_toLex]
  cases (l t)[k]? <;> rfl

lemma prod_labsD (ix : X → ι) (i₀ : ι) (l : Fin (r + 1) → List X) (z : ι → ℝ) (T : Finset (Fin r)) :
    ∏ p ∈ labsD l T, z (lblIdx ix i₀ l p) = ∏ t ∈ T, mprod (fun x => z (ix x)) (l t.succ) := by
  unfold labsD
  rw [Finset.prod_biUnion]
  · exact Finset.prod_congr rfl fun t _ => prod_lab ix i₀ l z t.succ
  · intro s _ t _ hst
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hq
    exact hst (Fin.succ_injective _ ((mem_lab.mp hp).1.symm.trans (mem_lab.mp hq).1))

lemma prod_labsN (ix : X → ι) (i₀ : ι) (l : Fin (r + 1) → List X) (z : ι → ℝ) (T : Finset (Fin r)) :
    ∏ p ∈ labsN l T, z (lblIdx ix i₀ l p) =
      mprod (fun x => z (ix x)) (l 0) * ∏ t ∈ T, mprod (fun x => z (ix x)) (l t.succ) := by
  unfold labsN
  rw [Finset.prod_union, prod_lab, prod_labsD]
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨t, _, ht, _⟩ := mem_labsD.mp hq
  exact (Fin.succ_ne_zero t) (ht.symm.trans (mem_lab.mp hp).1)

lemma wick_lbl (ix : X → ι) (i₀ : ι) (l : Fin (r + 1) → List X) {s : Finset (Lbl r)}
    (hs : s ⊆ labsN l Finset.univ) :
    wick (fun p q => S (lblIdx ix i₀ l p) (lblIdx ix i₀ l q)) s = wick (pv (fun x y => S (ix x) (ix y)) l) s := by
  refine wick_congr fun p hp q hq => ?_
  obtain ⟨x, _, hx⟩ := exists_letter (hs hp)
  obtain ⟨y, _, hy⟩ := exists_letter (hs hq)
  unfold lblIdx pv
  rw [hx, hy]

/-- **The connected expectation of monomials is their contraction.** -/
theorem cexp_monomials (h : IsPrec S Q c) (i₀ : ι) (ix : X → ι) (l : Fin (r + 1) → List X) :
    cexp (ProbabilityTheory.multivariateGaussian 0 S)
      (fun t (z : EuclideanSpace ℝ ι) => mprod (fun x => z (ix x)) (l t)) =
        conn (fun x y => S (ix x) (ix y)) l := by
  unfold cexp conn
  refine ursell_congr (fun T _ => ?_) fun T _ => ?_
  · rw [← wick_lbl (S := S) ix i₀ l (s := labsN l T) (Finset.union_subset_union subset_rfl
      (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ T))),
      ← (h.integral_prod_eq_wick (lblIdx ix i₀ l) (labsN l T)).2]
    congr 1; funext z
    exact (prod_labsN ix i₀ l (fun i => z i) T).symm
  · rw [← wick_lbl (S := S) ix i₀ l (s := labsD l T) ((labsD_subset l T).trans
      (Finset.union_subset_union subset_rfl
        (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ T)))),
      ← (h.integral_prod_eq_wick (lblIdx ix i₀ l) (labsD l T)).2]
    congr 1; funext z
    exact (prod_labsD ix i₀ l (fun i => z i) T).symm

end Monomials

/-! ### 2. The coefficients of the model -/

section Model

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β : ℝ}

/-- The unfolded coarse field. -/
def yFld {m : ℕ} (Y : TorusSite m → Fin M.dim → ℝ) (y : CLeg M.dim) : ℝ := Y (projTorus m y.1) y.2

/-- Covariance of the fluctuation on the torus as a function of fine letters. -/
noncomputable def torCov (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m] {d : ℕ}
    (x y : FLeg d) : ℝ :=
  if x.2 = y.2 then torusC fam h m (projTorus (m * L) x.1) (projTorus (m * L) y.1) else 0

lemma mprod_zFld {m : ℕ} (Y : TorusSite m → Fin M.dim → ℝ)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) (O : LatticeSite) (l : List (Leg M.dim)) :
    mprod (shFld L O (zFld (L := L) Y Z)) l = mprod (yFld Y) ((cPart l).map (shC O)) *
      mprod (fun x : FLeg M.dim => Z (projTorus (m * L) x.1, x.2)) ((fPart l).map (shF L O)) := by
  rw [mprod_eq_parts, mprod_map, mprod_map]
  rfl

variable {A B : ℝ} {V : Fin 4 → Fam (Leg M.dim)}

/-- Contraction of one choice of orders and anchors. -/
lemma hasSum_torTerm (hτ : 0 ≤ τ) (hV : VBound L A τ B V) (hc : ∀ j, Countable (V j).ι)
    (hL : 6 ≤ L) (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350) (hB : 0 ≤ B) (h m : ℕ) [NeZero m]
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {Y : TorusSite m → Fin M.dim → ℝ} (hY : ∀ x a, |Y x a| ≤ R₀) {n : ℕ}
    (js : Fin (n + 1) → Fin 4) (O : Fin n → LatticeSite) :
    HasSum (fun i : ∀ t, (V (js t)).ι => torTerm L (torCov fam h m) (fun t => V (js t)) (yFld Y) i O)
      (cexp (ProbabilityTheory.multivariateGaussian 0
        (Matrix.of fun p p' : TorusSite (m * L) × Fin M.dim =>
          if p.2 = p'.2 then torusC fam h m p.1 p'.1 else 0))
        fun t Z => ((V (js t)).ev (shFld L (shifts O t) (zFld (L := L) Y Z))).1) := by
  have hprec := isPrec_colorCov hL fam hhist h m M.dim
  set S : Matrix (TorusSite (m * L) × Fin M.dim) (TorusSite (m * L) × Fin M.dim) ℝ :=
    Matrix.of fun p p' => if p.2 = p'.2 then torusC fam h m p.1 p'.1 else 0 with hS
  have : ∀ t, Countable (V (js t)).ι := fun t => hc (js t)
  have hN1 : ∀ Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim), 1 ≤ zN (L := L) R₀ Z :=
    fun Z => one_le_zN hR₀ Z
  have hw : ∀ x, 1 ≤ lwt (d := M.dim) L τ 0 x := fun x => one_le_lwt L hτ 0 x
  -- the common bound of the factors
  set Hb : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) → ℝ := fun Z =>
    (B + 1) * zN (L := L) R₀ Z ^ 7 with hHb
  have hHb1 : ∀ Z, 1 ≤ Hb Z := fun Z =>
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (hN1 Z))
  have hHint : Integrable (fun Z => Hb Z ^ (n + 1)) (ProbabilityTheory.multivariateGaussian 0 S) := by
    have hc0 : 0 < holePrecLowerConst L := holePrecLowerConst_pos hL
    obtain ⟨C₁, hC₁⟩ := zN_pow_le (M := M) (L := L) (m := m) hR₀
      (show 0 < holePrecLowerConst L / 4 by positivity) (7 * (n + 1))
    have h1 := hprec.integrable_exp_sq (a := holePrecLowerConst L / 4) (by linarith)
    refine (h1.const_mul ((B + 1) ^ (n + 1) * C₁)).mono'
      ((((measurable_zN R₀).pow_const 7).const_mul _).pow_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (zero_le_one.trans (hHb1 Z)) _)]
    simp only [Hb]
    rw [mul_pow, ← pow_mul]
    calc _ ≤ (B + 1) ^ (n + 1) * (C₁ * Real.exp (holePrecLowerConst L / 4 * ∑ p, Z p ^ 2)) :=
          mul_le_mul_of_nonneg_left (hC₁ Z) (by positivity)
      _ = _ := by ring
  -- factors: weight of a monomial and normalized monomial
  let W : ∀ t, (V (js t)).ι → ℝ := fun t i => mprod (lwt L τ 0) ((V (js t)).m i)
  have hW1 : ∀ t i, 1 ≤ W t i := fun t i => one_le_mprod hw _
  have hsum := hasSum_cexp (μ := ProbabilityTheory.multivariateGaussian 0 S) (n := n)
    (κ := fun t => (V (js t)).ι)
    (f := fun t Z => ((V (js t)).ev (shFld L (shifts O t) (zFld (L := L) Y Z))).1)
    (g := fun t i Z => (W t i)⁻¹ * mprod (shFld L (shifts O t) (zFld (L := L) Y Z)) ((V (js t)).m i))
    (a := fun t i => W t i * ((V (js t)).a i).1) hHb1 hHint
    (fun t => ⟨(measurable_ev hτ hV hc hR₀ hY (js t) (shifts O t)).aestronglyMeasurable, fun Z =>
      (hV.coef_le hB hτ hR₀ hY Z (shifts O t) (js t)).trans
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
        ((hV.norm (js t)).summable hV.hA fun x => zero_le_one.trans (hw x))
      rw [abs_mul, abs_of_nonneg (zero_le_one.trans (hW1 t i)), mul_comm]
      exact mul_le_mul_of_nonneg_right ((norm_fst_le _).trans (norm_le_pairNorm hV.hA _))
        (zero_le_one.trans (hW1 t i)))
    (fun t Z => by
      have h1 := ((hV.norm (js t)).norm_ev_le_deg hV.hA hw (n := 7)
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
  -- one term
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
  have h3 : conn (fun x y : FLeg M.dim => S (projTorus (m * L) x.1, x.2) (projTorus (m * L) y.1, y.2))
      (fLists L (fun t => (V (js t)).m (i t)) O) = conn (torCov fam h m) (fLists L (fun t => (V (js t)).m (i t)) O) := rfl
  rw [h3]
  calc _ = ((∏ t, W t (i t)) * ∏ t, (W t (i t))⁻¹) * ((∏ t, ((V (js t)).a (i t)).1) *
        conn (torCov fam h m) (fLists L (fun t => (V (js t)).m (i t)) O) *
        ∏ t, mprod (yFld Y) ((cPart ((V (js t)).m (i t))).map (shC (shifts O t)))) := by ring
    _ = _ := by rw [h2, one_mul]

/-- The sum over the anchors of the vertices after the first. -/
lemma cexp_pick (hτ : 0 ≤ τ) (hV : VBound L A τ B V) (hc : ∀ j, Countable (V j).ι)
    (hL : 6 ≤ L) (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350) (hB : 0 ≤ B) (h m : ℕ) [NeZero m]
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {Y : TorusSite m → Fin M.dim → ℝ} (hY : ∀ x a, |Y x a| ≤ R₀) {n : ℕ}
    (js : Fin (n + 1) → Fin 4) :
    cexp (ProbabilityTheory.multivariateGaussian 0
        (Matrix.of fun p p' : TorusSite (m * L) × Fin M.dim =>
          if p.2 = p'.2 then torusC fam h m p.1 p'.1 else 0)) (pickVW (vCo (L := L) V Y) (wCo (L := L) V Y) js) =
      ∑ z : Fin n → TorusSite m, cexp (ProbabilityTheory.multivariateGaussian 0
        (Matrix.of fun p p' : TorusSite (m * L) × Fin M.dim =>
          if p.2 = p'.2 then torusC fam h m p.1 p'.1 else 0))
        fun t Z => ((V (js t)).ev (shFld L (shifts (fun t => cen (z t)) t) (zFld (L := L) Y Z))).1 := by
  classical
  have hprec := isPrec_colorCov hL fam hhist h m M.dim
  set S : Matrix (TorusSite (m * L) × Fin M.dim) (TorusSite (m * L) × Fin M.dim) ℝ :=
    Matrix.of fun p p' => if p.2 = p'.2 then torusC fam h m p.1 p'.1 else 0 with hS
  have hN1 : ∀ Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim), 1 ≤ zN (L := L) R₀ Z :=
    fun Z => one_le_zN hR₀ Z
  set K : ℝ := (((Fintype.card (TorusSite m) : ℕ) : ℝ) + 1) * (B + 1) with hK
  have hcard : (0 : ℝ) ≤ ((Fintype.card (TorusSite m) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hBK : B ≤ K := by rw [hK]; nlinarith
  set Hb : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) → ℝ := fun Z => K * zN (L := L) R₀ Z ^ 7 with hHb
  have hHb1 : ∀ Z, 1 ≤ Hb Z := fun Z => one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ (hN1 Z))
  have hHint : Integrable (fun Z => Hb Z ^ (n + 1)) (ProbabilityTheory.multivariateGaussian 0 S) := by
    have hc0 : 0 < holePrecLowerConst L := holePrecLowerConst_pos hL
    obtain ⟨C₁, hC₁⟩ := zN_pow_le (M := M) (L := L) (m := m) hR₀
      (show 0 < holePrecLowerConst L / 4 by positivity) (7 * (n + 1))
    have h1 := hprec.integrable_exp_sq (a := holePrecLowerConst L / 4) (by linarith)
    refine (h1.const_mul (K ^ (n + 1) * C₁)).mono'
      ((((measurable_zN R₀).pow_const 7).const_mul _).pow_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (zero_le_one.trans (hHb1 Z)) _)]
    simp only [Hb]
    rw [mul_pow, ← pow_mul]
    calc _ ≤ K ^ (n + 1) * (C₁ * Real.exp (holePrecLowerConst L / 4 * ∑ p, Z p ^ 2)) :=
          mul_le_mul_of_nonneg_left (hC₁ Z) (by positivity)
      _ = _ := by ring
  have hev : ∀ (j : Fin 4) (O : LatticeSite), (fun Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) =>
      ((V j).ev (shFld L O (zFld (L := L) Y Z))).1) ∈ BddBy (ProbabilityTheory.multivariateGaussian 0 S) Hb :=
    fun j O => ⟨(measurable_ev hτ hV hc hR₀ hY j O).aestronglyMeasurable, fun Z =>
      (hV.coef_le hB hτ hR₀ hY Z O j).trans
        (mul_le_mul_of_nonneg_right hBK (pow_nonneg (zero_le_one.trans (hN1 Z)) 7))⟩
  have hw : ∀ j : Fin 4, wCo (L := L) V Y j ∈ BddBy (ProbabilityTheory.multivariateGaussian 0 S) Hb := fun j =>
    ⟨(Finset.measurable_sum _ fun O _ => measurable_ev hτ hV hc hR₀ hY j (cen O)).aestronglyMeasurable, fun Z => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _O : TorusSite m, B * zN (L := L) R₀ Z ^ 7 :=
            Finset.sum_le_sum fun O _ => hV.coef_le hB hτ hR₀ hY Z (cen O) j
        _ = (((Fintype.card (TorusSite m) : ℕ) : ℝ) * B) * zN (L := L) R₀ Z ^ 7 := by simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hK]; nlinarith) (pow_nonneg (zero_le_one.trans (hN1 Z)) 7)⟩
  let a : Fin (n + 1) → TorusSite m → ℝ := Fin.cons (fun O => if O = 0 then 1 else 0) fun _ _ => 1
  have hsum := hasSum_cexp (μ := ProbabilityTheory.multivariateGaussian 0 S) (n := n)
    (κ := fun _ => TorusSite m) (f := pickVW (vCo (L := L) V Y) (wCo (L := L) V Y) js)
    (g := fun t O Z => ((V (js t)).ev (shFld L (cen O) (zFld (L := L) Y Z))).1) (a := a) hHb1 hHint
    (fun t => by
      refine Fin.cases ?_ (fun t => ?_) t
      · have h1 := hev (js 0) 0
        simp only [shFld_zero] at h1
        exact h1
      · exact hw (js t.succ))
    (fun t O => hev (js t) (cen O)) (fun t => Summable.of_finite) (fun t Z => by
      rw [tsum_fintype]
      refine Fin.cases ?_ (fun t => ?_) t
      · change vCo (L := L) V Y (js 0) Z = ∑ O, (if O = 0 then 1 else 0) * _
        simp only [ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq' Finset.univ]
        simp only [Finset.mem_univ, ite_true]
        rw [cen_zero, shFld_zero]; rfl
      · change wCo (L := L) V Y (js t.succ) Z = ∑ O, 1 * _
        simp only [one_mul]; rfl)
  have h1 := hsum.tsum_eq
  rw [tsum_fintype] at h1
  rw [← h1, ← (Fin.consEquiv fun _ : Fin (n + 1) => TorusSite m).sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single 0]
  · refine Finset.sum_congr rfl fun z _ => ?_
    have h2 : ∏ t, a t ((Fin.consEquiv fun _ : Fin (n + 1) => TorusSite m) (0, z) t) = 1 := by
      rw [Fin.prod_univ_succ]
      have : a 0 ((Fin.consEquiv fun _ : Fin (n + 1) => TorusSite m) (0, z) 0) = 1 := by
        change (if (0 : TorusSite m) = 0 then (1 : ℝ) else 0) = 1
        simp
      rw [this, one_mul]
      exact Finset.prod_eq_one fun t _ => rfl
    rw [h2, one_mul]
    congr 1
    funext t Z
    refine Fin.cases ?_ (fun t => ?_) t
    · change ((V (js 0)).ev (shFld L (cen 0) _)).1 = ((V (js 0)).ev (shFld L 0 _)).1
      rw [cen_zero]
    · rfl
  · intro O _ hO
    refine Finset.sum_eq_zero fun z _ => ?_
    have : ∏ t, a t ((Fin.consEquiv fun _ : Fin (n + 1) => TorusSite m) (O, z) t) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
      change (if O = 0 then (1 : ℝ) else 0) = 0
      rw [ite_eq_right hO]
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end Model

end PCMMassGap
