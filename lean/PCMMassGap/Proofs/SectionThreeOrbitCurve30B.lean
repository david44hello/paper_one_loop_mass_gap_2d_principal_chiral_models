-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitTorFam30B
import Mathlib

/-!
# Section 3, the canonical orbit: moving the coarse field to zero at the anchor

A right translation by the inverse of the anchor spin replaces the field `g U` by `g Zc U g` with `Zc U g = 0` at the anchor. `Zc` is
approximated by the curve `Jc`, which is a polynomial in `g`. `pk_curve`: the coefficients of the anchored logarithm have the same
sum along the curve through order four.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

section Curve

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- The chosen relative logarithm. -/
structure RelLog (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) where
  W : (TwoL M.dim → ℝ) → Fin M.dim → ℝ
  P : Fin M.dim → ℕ → Fam (TwoL M.dim)
  B : ℝ
  r : ℝ
  B_nonneg : 0 ≤ B
  r_pos : 0 < r
  r_le : r ≤ 1
  tay : ∀ a, TayAt 0 (fun _ => 1) 6 r B (fun ζ => (W ζ a, W ζ a)) (P a)
  exp : ∀ ζ : TwoL M.dim → ℝ, (∀ x, |ζ x| ≤ r) →
    expMat T (W ζ) = expMat T (fun a => ζ (.inl a)) * (expMat T fun a => ζ (.inr a))ᴴ
  diag : ∀ x : Fin M.dim → ℝ, W (Sum.elim x x) = 0

lemma nonempty_relLog (hT : IsLieFrame M T) {L : ℕ} (spec : GroupObsSpec M L) : Nonempty (RelLog T) := by
  obtain ⟨W, P, B, r, h1, h2, h3, h4, h5, h6⟩ := exists_rel_log hT spec
  exact ⟨⟨W, P, B, r, h1, h2, h3, h4, h5, h6⟩⟩

variable (w : RelLog T)

/-- The curve at one pair of values. -/
noncomputable def jc (t : ℝ) (x y : Fin M.dim → ℝ) (a : Fin M.dim) : ℝ :=
  ∑ j ∈ Finset.range 6, t ^ j * ((w.P a (j + 1)).ev (Sum.elim x y)).1

/-- The translated value, divided by the coupling. -/
noncomputable def zc (t : ℝ) (x y : Fin M.dim → ℝ) (a : Fin M.dim) : ℝ :=
  t⁻¹ * w.W (Sum.elim (fun b => t * x b) fun b => t * y b) a

lemma elim_le {x y : Fin M.dim → ℝ} {R : ℝ} (hx : ∀ a, |x a| ≤ R) (hy : ∀ a, |y a| ≤ R) (l : TwoL M.dim) :
    |(Sum.elim x y : TwoL M.dim → ℝ) l| ≤ R := by rcases l with a | a; exacts [hx a, hy a]

lemma elim_smul (t : ℝ) (x y : Fin M.dim → ℝ) :
    (Sum.elim (fun b => t * x b) fun b => t * y b : TwoL M.dim → ℝ) = fun l => t * (Sum.elim x y : TwoL M.dim → ℝ) l := by
  funext l; rcases l with a | a <;> rfl

lemma w_const (a : Fin M.dim) (ζ : TwoL M.dim → ℝ) : (w.P a 0).ev ζ = 0 := by
  rw [(w.tay a).ev_zero w.r_pos.le ζ]
  have h1 := w.diag 0
  have h2 : (Sum.elim (0 : Fin M.dim → ℝ) 0 : TwoL M.dim → ℝ) = fun _ => 0 := by funext l; rcases l with a | a <;> rfl
  rw [h2] at h1
  rw [h1]; rfl

/-- The curve is close to the translated value. -/
lemma zc_sub_jc {R : ℝ} (hR : 1 ≤ R) {x y : Fin M.dim → ℝ} (hx : ∀ a, |x a| ≤ R) (hy : ∀ a, |y a| ≤ R) {t : ℝ}
    (ht : 0 < t) (htr : t * R ≤ w.r) (a : Fin M.dim) : |zc w t x y a - jc w t x y a| ≤ w.B * R ^ 7 * t ^ 6 := by
  have hR0 : 0 < R := by linarith
  have hsz : ∀ l, |t * (Sum.elim x y : TwoL M.dim → ℝ) l| ≤ t * R := fun l => by
    rw [abs_mul, abs_of_pos ht]; exact mul_le_mul_of_nonneg_left (elim_le hx hy l) ht.le
  have h1 := (w.tay a).rem (fun l => t * (Sum.elim x y : TwoL M.dim → ℝ) l) (t * R) (by positivity)
    (htr.trans w.r_le) (fun l => (hsz l).trans htr) fun l => by rw [mul_one]; exact hsz l
  have h2 := (norm_fst_le _).trans h1
  rw [Prod.fst_sub, Prod.fst_sum, Finset.sum_range_succ'] at h2
  have h3 : ((w.P a 0).ev fun l => t * (Sum.elim x y : TwoL M.dim → ℝ) l).1 = 0 := by rw [w_const]; rfl
  rw [h3, add_zero] at h2
  have h4 : ∀ j ∈ Finset.range 6, ((w.P a (j + 1)).ev fun l => t * (Sum.elim x y : TwoL M.dim → ℝ) l).1 =
      t * (t ^ j * ((w.P a (j + 1)).ev (Sum.elim x y)).1) := fun j _ => by
    rw [Fam.ev_smul_field ((w.tay a).homog _), Prod.smul_fst, smul_eq_mul, pow_succ]; ring
  rw [Finset.sum_congr rfl h4, ← Finset.mul_sum, Real.norm_eq_abs, ← elim_smul] at h2
  have h5 : zc w t x y a - jc w t x y a = t⁻¹ * (w.W (Sum.elim (fun b => t * x b) fun b => t * y b) a -
      t * ∑ j ∈ Finset.range 6, t ^ j * ((w.P a (j + 1)).ev (Sum.elim x y)).1) := by
    unfold zc jc; field_simp
  rw [h5, abs_mul, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht]
  refine h2.trans (le_of_eq ?_)
  rw [mul_pow]; ring

/-- Bound of the curve. -/
lemma jc_le {R : ℝ} (hR : 1 ≤ R) {x y : Fin M.dim → ℝ} (hx : ∀ a, |x a| ≤ R) (hy : ∀ a, |y a| ≤ R) (t : ℝ)
    (a : Fin M.dim) : |jc w t x y a| ≤ 6 * (w.B * R ^ 6 * (1 + |t|) ^ 6) := by
  have hR0 : 0 < R := by linarith
  have h1t : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  unfold jc
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _j ∈ Finset.range 6, w.B * R ^ 6 * (1 + |t|) ^ 6 := Finset.sum_le_sum fun j hj => by
        have hj' := Finset.mem_range.mp hj
        have h1 := (norm_fst_le _).trans ((w.tay a).ev_norm_le le_rfl (fun _ => zero_le_one) (j := j + 1) (by omega)
          (ζ := Sum.elim x y) (s := R) hR0.le fun l => by rw [mul_one]; exact elim_le hx hy l)
        rw [Real.norm_eq_abs] at h1
        rw [abs_mul, abs_pow]
        have h2 : |t| ^ j ≤ (1 + |t|) ^ 6 := (pow_le_pow_left₀ (abs_nonneg t) (by linarith) j).trans
          (pow_le_pow_right₀ h1t (by omega))
        have h3 : w.B * R ^ (j + 1) ≤ w.B * R ^ 6 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) w.B_nonneg
        calc _ ≤ (1 + |t|) ^ 6 * (w.B * R ^ 6) := mul_le_mul h2 (h1.trans h3) (abs_nonneg _) (by positivity)
          _ = _ := by ring
    _ = _ := by simp

lemma jc_diag (t : ℝ) (x : Fin M.dim → ℝ) (a : Fin M.dim) : jc w t x x a = 0 := by
  -- the function vanishes on the diagonal, so all Taylor polynomials vanish there
  set R : ℝ := ∑ a, |x a| + 1 with hR
  have hR1 : 1 ≤ R := by rw [hR]; linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => abs_nonneg (x a)]
  have hx : ∀ a, |x a| ≤ R := fun a => by
    have := Finset.single_le_sum (f := fun a => |x a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)
    rw [hR]; linarith
  have h1 := coeffs_zero_of_order (J := 5) (k := 6) (fun j => ((w.P a (j + 1)).ev (Sum.elim x x)).1)
    (t₀ := w.r / R) (C := w.B * R ^ 7) (div_pos w.r_pos (by linarith)) fun t ht htt => by
      have h2 := zc_sub_jc w hR1 hx hx ht ((le_div_iff₀ (by linarith)).mp htt) a
      have h3 : zc w t x x a = 0 := by unfold zc; rw [w.diag]; simp
      rw [h3, zero_sub, abs_neg] at h2
      exact h2
  unfold jc
  exact Finset.sum_eq_zero fun j hj => by
    have hj' := Finset.mem_range.mp hj
    have := h1 j (by omega) (by omega)
    rw [this, mul_zero]

/-- The translated spin. -/
lemma zc_exp {R : ℝ} {x y : Fin M.dim → ℝ} (hx : ∀ a, |x a| ≤ R) (hy : ∀ a, |y a| ≤ R) {t : ℝ} (ht : 0 < t)
    (htr : t * R ≤ w.r) : expMat T (fun a => t * zc w t x y a) =
      expMat T (fun a => t * x a) * (expMat T fun a => t * y a)ᴴ := by
  have h1 := w.exp (Sum.elim (fun b => t * x b) fun b => t * y b) fun l => by
    rw [elim_smul, abs_mul, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (elim_le hx hy l) ht.le).trans htr
  rw [show (fun a => t * zc w t x y a) = w.W (Sum.elim (fun b => t * x b) fun b => t * y b) from funext fun a => by
    unfold zc; rw [mul_inv_cancel_left₀ ht.ne'], h1]
  rfl

/-- The curve of fields on `ℤ²`. -/
noncomputable def Jc (U : CLeg M.dim → ℝ) (t : ℝ) (y : CLeg M.dim) : ℝ :=
  jc w t (fun a => U (y.1, a)) (fun a => U ((0, 0), a)) y.2

/-- The translated field on `ℤ²`. -/
noncomputable def Zc (U : CLeg M.dim → ℝ) (t : ℝ) (y : CLeg M.dim) : ℝ :=
  zc w t (fun a => U (y.1, a)) (fun a => U ((0, 0), a)) y.2

lemma Jc_anchor (U : CLeg M.dim → ℝ) (t : ℝ) (a : Fin M.dim) : Jc w U t ((0, 0), a) = 0 := jc_diag w t _ a

lemma Jc_powSpan (U : CLeg M.dim → ℝ) (y : CLeg M.dim) : (fun t => Jc w U t y) ∈ powSpan 0 5 := by
  have h1 : (fun t => Jc w U t y) = ∑ j ∈ Finset.range 6, fun t : ℝ =>
      t ^ j * ((w.P y.2 (j + 1)).ev (Sum.elim (fun a => U (y.1, a)) fun a => U ((0, 0), a))).1 := by
    funext t; rw [Finset.sum_apply]; rfl
  rw [h1]
  exact Submodule.sum_mem _ fun j hj => powSpan_pow (Nat.zero_le _) (by have := Finset.mem_range.mp hj; omega) _

/-- The curve and the translated field on a torus. -/
noncomputable def Jt {m : ℕ} (Y : TorusSite m → Fin M.dim → ℝ) (t : ℝ) (x : TorusSite m) (a : Fin M.dim) : ℝ :=
  jc w t (Y x) (Y 0) a

/-- The translated field on a torus. -/
noncomputable def Zt {m : ℕ} (Y : TorusSite m → Fin M.dim → ℝ) (t : ℝ) (x : TorusSite m) (a : Fin M.dim) : ℝ :=
  zc w t (Y x) (Y 0) a

lemma yFld_anchor {m : ℕ} (Y : TorusSite m → Fin M.dim → ℝ) (a : Fin M.dim) : yFld Y ((0, 0), a) = Y 0 a := by
  unfold yFld projTorus; simp; rfl

lemma yFld_Jt {m : ℕ} (Y : TorusSite m → Fin M.dim → ℝ) (t : ℝ) : yFld (Jt w Y t) = Jc w (yFld Y) t := by
  funext y
  change jc w t (Y (projTorus m y.1)) (Y 0) y.2 = jc w t (fun a => yFld Y (y.1, a)) (fun a => yFld Y ((0, 0), a)) y.2
  simp only [yFld_anchor]; rfl

lemma yFld_Zt {m : ℕ} (Y : TorusSite m → Fin M.dim → ℝ) (t : ℝ) : yFld (Zt w Y t) = Zc w (yFld Y) t := by
  funext y
  change zc w t (Y (projTorus m y.1)) (Y 0) y.2 = zc w t (fun a => yFld Y (y.1, a)) (fun a => yFld Y ((0, 0), a)) y.2
  simp only [yFld_anchor]; rfl

end Curve

/-! ### Right translation of the anchored logarithm -/

section Translate

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ}

lemma twoSided_translate (w : RelLog T) (hT : IsLieFrame M T) {m : ℕ} [NeZero m] {R : ℝ}
    {Y : TorusSite m → Fin M.dim → ℝ} (hY : ∀ x a, |Y x a| ≤ R) {t : ℝ} (ht : 0 < t) (htw : t * R ≤ w.r)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) (O : LatticeSite) :
    TwoSided T 1 (expG M T fun a => t * Y 0 a)⁻¹ (fun x => t * shFld L O (zFld (L := L) Y Z) x)
      (fun x => t * shFld L O (zFld (L := L) (Zt w Y t) Z) x) := by
  constructor
  · intro y
    have h1 := zc_exp w (x := Y (projTorus m (latAdd y O))) (y := Y 0) (hY _) (hY 0) ht htw
    have h2 : pV M T (fun x => t * shFld L O (zFld (L := L) (Zt w Y t) Z) x) y =
        expMat T fun a => t * zc w t (Y (projTorus m (latAdd y O))) (Y 0) a := rfl
    have h3 : pV M T (fun x => t * shFld L O (zFld (L := L) Y Z) x) y =
        expMat T fun a => t * Y (projTorus m (latAdd y O)) a := rfl
    rw [h2, h3, h1, map_one, Matrix.one_mul, rho_inv_oc, hT.rho_expG_eq]
  · intro x a
    rw [adAct_one _ hT]; rfl

set_option maxHeartbeats 800000 in
/-- Vertices of a translated field at one anchor. -/
lemma anchorAt_translate (w : RelLog T) (H : StepCtx M T L fam spec τ) (hσ : 0 ≤ σ) (h : ℕ) {l : CanonLists M σ}
    (hl : l.IsInvariant T) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (htube : ∀ ζ : Leg M.dim → ℝ, (∀ l, |ζ l| ≤ ρ₀) → ∀ Y,
      ∃ g : M.G, frobNormSq (pMean M spec (pQ M T fam spec h ζ) Y - M.ρ g) < spec.δ ^ 2) (m : ℕ) [NeZero m] {R : ℝ}
    {Y : TorusSite m → Fin M.dim → ℝ} (hY : ∀ x a, |Y x a| ≤ R) {t : ℝ} (ht : 0 < t) (htw : t * R ≤ w.r)
    (htρ : t * R ≤ ρ₀) {Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)} (hZ : ∀ p, |t * Z p| ≤ ρ₀)
    (O : TorusSite m) : anchorAt m (fullModel T fam spec h l) (t ^ 2)⁻¹ (cfgOf T fun x a => t * Zt w Y t x a) Z O =
      anchorAt m (fullModel T fam spec h l) (t ^ 2)⁻¹ (cfgOf T fun x a => t * Y x a) Z O := by
  rw [anchorAt_aFun H.frame H.six h l m ht, anchorAt_aFun H.frame H.six h l m ht]
  have hsm : ∀ x, |t * shFld L (cen O) (zFld (L := L) Y Z) x| ≤ ρ₀ := fun x => by
    rcases x with p | p
    · change |t * Y (projTorus m (shC (cen O) p).1) p.2| ≤ _
      rw [abs_mul, abs_of_pos ht]
      exact (mul_le_mul_of_nonneg_left (hY _ _) ht.le).trans htρ
    · exact hZ (projTorus (m * L) (shF L (cen O) p).1, p.2)
  obtain ⟨e1, e2, e3⟩ := parts_two_sided h H (twoSided_translate w H.frame hY ht htw Z (cen O)) ⟨ρ₀, hsm⟩
    (htube _ hsm) hσ hl
  unfold aFun
  rw [e1, e2, e3]

open StepModel in
/-- **The anchored logarithm does not change under right translations.** -/
theorem anchorLog_translate (w : RelLog T) (H : StepCtx M T L fam spec τ) (hσ : 0 ≤ σ) (h : ℕ) {l : CanonLists M σ}
    (hl : l.IsInvariant T) : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ r₁, 0 < r₁ → r₁ ≤ ρ₀ → ∀ (m : ℕ) [NeZero m] (R : ℝ), 1 ≤ R →
      ∀ Y : TorusSite m → Fin M.dim → ℝ, (∀ x a, |Y x a| ≤ R) → ∀ t, 0 < t → t * R ≤ w.r → t * R ≤ ρ₀ →
        (fullModel T fam spec h l).anchorLog m r₁ t (Zt w Y t) = (fullModel T fam spec h l).anchorLog m r₁ t Y := by
  obtain ⟨ρ₀, hρ₀, htube⟩ := exists_tube (fam := fam) (spec := spec) h H
  refine ⟨ρ₀, hρ₀, fun r₁ hr₁ hr₁ρ m _ R hR Y hY t ht htw htρ => ?_⟩
  set 𝒮 := fullModel T fam spec h l with h𝒮
  let small : Set (EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) := {Z | ∀ p, |t * Z p| ≤ r₁}
  have hsmall : MeasurableSet small := by
    have h1 : small = ⋂ p, {Z | |t * Z p| ≤ r₁} := by ext Z; simp [small]
    rw [h1]
    exact MeasurableSet.iInter fun p => measurableSet_le ((measurable_coord p).const_mul t).abs measurable_const
  -- the vertices agree at every anchor
  have hat : ∀ Z ∈ small, ∀ O : TorusSite m,
      anchorAt m 𝒮 (t ^ 2)⁻¹ (cfgOf T fun x a => t * Zt w Y t x a) Z O =
        anchorAt m 𝒮 (t ^ 2)⁻¹ (cfgOf T fun x a => t * Y x a) Z O := fun Z hZ O =>
    anchorAt_translate w H hσ h hl hρ₀ htube m hY ht htw htρ (fun p => (hZ p).trans hr₁ρ) O
  have hv : ∀ Z ∈ small, 𝒮.anchorVertex m (t ^ 2)⁻¹ (cfgOf T fun x a => t * Zt w Y t x a) Z =
      𝒮.anchorVertex m (t ^ 2)⁻¹ (cfgOf T fun x a => t * Y x a) Z := fun Z hZ => hat Z hZ 0
  have hw : ∀ Z ∈ small, 𝒮.totalVertex m (t ^ 2)⁻¹ (cfgOf T fun x a => t * Zt w Y t x a) Z =
      𝒮.totalVertex m (t ^ 2)⁻¹ (cfgOf T fun x a => t * Y x a) Z := fun Z hZ => by
    rw [totalVertex_eq, totalVertex_eq]; exact Finset.sum_congr rfl fun O _ => hat Z hZ O
  unfold StepModel.anchorLog
  refine intervalIntegral.integral_congr fun lam _ => ?_
  have h1 : (∫ Z in small, 𝒮.anchorVertex m (t ^ 2)⁻¹ (cfgOf T fun x a => t * Zt w Y t x a) Z *
      Real.exp (-lam * 𝒮.totalVertex m (t ^ 2)⁻¹ (cfgOf T fun x a => t * Zt w Y t x a) Z) ∂(𝒮.law m)) =
      ∫ Z in small, 𝒮.anchorVertex m (t ^ 2)⁻¹ (cfgOf T fun x a => t * Y x a) Z *
        Real.exp (-lam * 𝒮.totalVertex m (t ^ 2)⁻¹ (cfgOf T fun x a => t * Y x a) Z) ∂(𝒮.law m) :=
    setIntegral_congr_fun hsmall fun Z hZ => by simp only [hv Z hZ, hw Z hZ]
  have h2 : (∫ Z in small, Real.exp (-lam * 𝒮.totalVertex m (t ^ 2)⁻¹ (cfgOf T fun x a => t * Zt w Y t x a) Z)
      ∂(𝒮.law m)) = ∫ Z in small, Real.exp (-lam * 𝒮.totalVertex m (t ^ 2)⁻¹ (cfgOf T fun x a => t * Y x a) Z)
        ∂(𝒮.law m) := setIntegral_congr_fun hsmall fun Z hZ => by simp only [hw Z hZ]
  exact congrArg₂ (· / ·) h1 h2

end Translate

end PCMMassGap
