-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasOldInt30B
public import PCMMassGap.Proofs.SectionThreeGasOldLog30B
public import PCMMassGap.Proofs.SectionThreeExtractIso30B
import Mathlib

/-!
# Section 3, the gas of one step: a normalized old error in one exponential chart

* `oldDom`: a convex open set of scaled angles on which neighbors differ by a small multiple of `t`.
* `old_chart`: on this set the error, read in the chart at the identity, has eight bounded derivatives.
* `old_chart_one`: its first derivative at the identity vanishes, since a linear invariant form on a simple Lie
  algebra is zero.
* `old_chart_two`: its second derivative at the identity vanishes on the affine fields.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ContDiff Topology
open Classical Filter

/-- Scale of a direction at the site `z`. -/
noncomputable def oldScale (t : ℝ) (z : LatticeSite) : ℝ := t * (1 + latNorm z) ^ 8

/-- Scaled angles that are small and nearly equal at neighbors. -/
def oldDom (d : ℕ) (t ρ : ℝ) (X : Finset LatticeSite) : Set (SiteDir d X) :=
  {u | (∀ z, ‖oldScale t z.1 • u z‖ < ρ) ∧ ∀ z z' : {x // x ∈ X}, |z.1.1 - z'.1.1| + |z.1.2 - z'.1.2| ≤ 1 →
    ‖oldScale t z.1 • u z - oldScale t z'.1 • u z'‖ < ρ * t}

/-- The affine fields `z₁ A₁ + z₂ A₂` in scaled coordinates. -/
def oldAff (d : ℕ) (t : ℝ) (X : Finset LatticeSite) : Submodule ℝ (SiteDir d X) where
  carrier := {u | ∃ A₁ A₂ : EuclideanSpace ℝ (Fin d), ∀ z, oldScale t z.1 • u z = (z.1.1 : ℝ) • A₁ + (z.1.2 : ℝ) • A₂}
  add_mem' := by
    rintro u u' ⟨A₁, A₂, h⟩ ⟨A₁', A₂', h'⟩
    refine ⟨A₁ + A₁', A₂ + A₂', fun z => ?_⟩
    rw [Pi.add_apply, smul_add, h, h', smul_add, smul_add]; abel
  zero_mem' := ⟨0, 0, fun z => by simp⟩
  smul_mem' := by
    rintro c u ⟨A₁, A₂, h⟩
    refine ⟨c • A₁, c • A₂, fun z => ?_⟩
    rw [Pi.smul_apply, smul_comm, h, smul_add, smul_comm c, smul_comm c]

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

lemma old_dom_open (d : ℕ) (t ρ : ℝ) (X : Finset LatticeSite) : IsOpen (oldDom d t ρ X) := by
  have hc : ∀ z : {x // x ∈ X}, Continuous fun u : SiteDir d X => oldScale t z.1 • u z := fun z => by
    have h : Continuous fun u : SiteDir d X => u z := continuous_apply z
    exact h.const_smul (oldScale t z.1)
  have h1 : oldDom d t ρ X = (⋂ z : {x // x ∈ X}, {u | ‖oldScale t z.1 • u z‖ < ρ}) ∩
      ⋂ z : {x // x ∈ X}, ⋂ z' : {x // x ∈ X}, {u | |z.1.1 - z'.1.1| + |z.1.2 - z'.1.2| ≤ 1 →
        ‖oldScale t z.1 • u z - oldScale t z'.1 • u z'‖ < ρ * t} := by
    ext u
    simp only [oldDom, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [h1]
  refine (isOpen_iInter_of_finite fun z => isOpen_lt (hc z).norm continuous_const).inter
    (isOpen_iInter_of_finite fun z => isOpen_iInter_of_finite fun z' => ?_)
  by_cases h : |z.1.1 - z'.1.1| + |z.1.2 - z'.1.2| ≤ 1
  · simp only [h, forall_const]
    exact isOpen_lt ((hc z).sub (hc z')).norm continuous_const
  · simp only [h, false_implies, Set.ofPred_true, isOpen_univ]

lemma old_dom_convex (d : ℕ) (t ρ : ℝ) (X : Finset LatticeSite) : Convex ℝ (oldDom d t ρ X) := by
  have key : ∀ {c : ℝ} {x y : EuclideanSpace ℝ (Fin d)}, ‖x‖ < c → ‖y‖ < c → ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ‖a • x + b • y‖ < c := fun {c x y} hx hy {a b} ha hb hab => by
    have h := convex_ball (0 : EuclideanSpace ℝ (Fin d)) c (mem_ball_zero_iff.mpr hx) (mem_ball_zero_iff.mpr hy) ha hb hab
    exact mem_ball_zero_iff.mp h
  rintro u ⟨h1, h2⟩ u' ⟨h1', h2'⟩ a b ha hb hab
  refine ⟨fun z => ?_, fun z z' hz => ?_⟩
  · have h3 : oldScale t z.1 • (a • u + b • u') z = a • (oldScale t z.1 • u z) + b • (oldScale t z.1 • u' z) := by
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_add, smul_comm _ a, smul_comm _ b]
    rw [h3]; exact key (h1 z) (h1' z) ha hb hab
  · have h3 : oldScale t z.1 • (a • u + b • u') z - oldScale t z'.1 • (a • u + b • u') z' =
        a • (oldScale t z.1 • u z - oldScale t z'.1 • u z') + b • (oldScale t z.1 • u' z - oldScale t z'.1 • u' z') := by
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
      module
    rw [h3]; exact key (h2 z z' hz) (h2' z z' hz) ha hb hab

lemma old_dom_zero (d : ℕ) {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) (X : Finset LatticeSite) : 0 ∈ oldDom d t ρ X := by
  refine ⟨fun z => ?_, fun z z' _ => ?_⟩
  · rw [Pi.zero_apply, smul_zero, norm_zero]; exact hρ
  · rw [Pi.zero_apply, Pi.zero_apply, smul_zero, smul_zero, sub_zero, norm_zero]; positivity

lemma old_scale_pos {t : ℝ} (ht : 0 < t) (z : LatticeSite) : 0 < oldScale t z := by
  have h1 : 0 ≤ latNorm z := by unfold latNorm; positivity
  unfold oldScale; positivity

/-- The direction of `chartFun` at a site, as a linear map. -/
lemma old_dir_eq {d : ℕ} {t : ℝ} {X : Finset LatticeSite} (u : SiteDir d X) {x : LatticeSite} (hx : x ∈ X) :
    dirScale latNorm t u x = ((oldScale t x • u ⟨x, hx⟩ : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ) := by
  funext a
  simp [dirScale, hx, oldScale]

lemma old_one_mem {t : ℝ} (ht : 0 < t) (X : Finset LatticeSite) :
    (fun _ => (1 : M.G)) ∈ {q | SmallOn M (4 * t) X q} := by
  intro e _ _
  unfold latBondChord
  rw [chordDist_self']; positivity

/-- **Eight derivatives in one chart.** -/
theorem old_chart (hT : IsLieFrame M T) : ∃ ρ C : ℝ, 0 < ρ ∧ 1 ≤ C ∧ ∀ (t : ℝ) (X : Finset LatticeSite)
    (f : (LatticeSite → M.G) → ℝ) (N : ℝ), 0 < t → t ≤ 1 → (∀ z ∈ X, oldScale t z ≤ 1) →
    C8Bound M T latNorm t {q | SmallOn M (4 * t) X q} f N → DependsOnSites X f →
    ∀ u ∈ oldDom M.dim t ρ X, ContDiffAt ℝ 8 (chartFun T latNorm t X f fun _ => 1) u ∧
      ∀ i : ℕ, i ≤ 8 → ‖iteratedFDeriv ℝ i (chartFun T latNorm t X f fun _ => 1) u‖ ≤ C * N := by
  obtain ⟨r₁, C₁, hr₁, hC₁, hlog⟩ := LogCurve.exists_log_curve hT
  obtain ⟨CE, hCE, hexp⟩ := old_exp_lip hT
  refine ⟨min r₁ (min 1 CE⁻¹), (8 : ℕ).factorial * C₁ ^ 8, by positivity, ?_, fun t X f N ht ht1 hscale hf hX u hu => ?_⟩
  · have h1 : (1 : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 8)
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hC₁)
  obtain ⟨hu1, hu2⟩ := hu
  set q₀ : LatticeSite → M.G := fun x => expG M T (dirScale latNorm t u x) * 1 with hq₀
  have hsm : ∀ x (hx : x ∈ X), ‖oldScale t x • u ⟨x, hx⟩‖ ≤ 1 := fun x hx =>
    (hu1 ⟨x, hx⟩).le.trans ((min_le_right _ _).trans (min_le_left _ _))
  -- the base point lies in the domain
  have hdom : q₀ ∈ {q | SmallOn M (4 * t) X q} := by
    intro e h1 h2
    unfold latBondChord
    simp only [hq₀, mul_one]
    rw [old_dir_eq u h1, old_dir_eq u h2]
    have h3 : |(⟨e.1, h1⟩ : {x // x ∈ X}).1.1 - (⟨latBondTip e, h2⟩ : {x // x ∈ X}).1.1| +
        |(⟨e.1, h1⟩ : {x // x ∈ X}).1.2 - (⟨latBondTip e, h2⟩ : {x // x ∈ X}).1.2| ≤ 1 := by
      simp only [latBondTip]; split_ifs <;> simp
    have h4 := hu2 ⟨e.1, h1⟩ ⟨latBondTip e, h2⟩ h3
    calc _ ≤ CE * ‖oldScale t e.1 • u ⟨e.1, h1⟩ - oldScale t (latBondTip e) • u ⟨latBondTip e, h2⟩‖ :=
          hexp _ _ (hsm _ h1) (hsm _ h2)
      _ ≤ CE * (CE⁻¹ * t) := by
          refine mul_le_mul_of_nonneg_left (h4.le.trans ?_) (by linarith)
          exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) ht.le
      _ = t := by field_simp
      _ < 4 * t := by linarith
  have hdist : ∀ x ∈ X, 0 ≤ latNorm x := fun x _ => by unfold latNorm; positivity
  -- the curve at each site
  let J : ∀ x, x ∈ X → SiteDir M.dim X →L[ℝ] (Fin M.dim → ℝ) := fun x hx =>
    oldScale t x • (oldFlat M).comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : {x // x ∈ X} => EuclideanSpace ℝ (Fin M.dim)) ⟨x, hx⟩)
  have hJ : ∀ x (hx : x ∈ X) θ, J x hx θ = dirScale latNorm t θ x := fun x hx θ => by
    rw [old_dir_eq θ hx]; rfl
  have hflat : ∀ y : OldV M, ‖oldFlat M y‖ ≤ ‖y‖ := fun y =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => PiLp.norm_apply_le y a
  have hJn : ∀ x (hx : x ∈ X), ‖J x hx‖ ≤ 1 * oldScale t x := fun x hx => by
    rw [one_mul]
    have hs := (old_scale_pos ht x).le
    refine ContinuousLinearMap.opNorm_le_bound _ hs fun θ => ?_
    change ‖oldScale t x • oldFlat M (θ ⟨x, hx⟩)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left ((hflat _).trans (norm_le_pi_norm θ ⟨x, hx⟩)) hs
  have hex : ∀ x : LatticeSite, ∃ y : SiteDir M.dim X → EuclideanSpace ℝ (Fin M.dim), x ∈ X → ContDiffAt ℝ 8 y u ∧
      y u = 0 ∧ (∀ᶠ θ in 𝓝 u, expG M T (dirScale latNorm t θ x) * expG M T (0 : Fin M.dim → ℝ) =
        expG M T (y θ) * expG M T (dirScale latNorm t u x)) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i y u‖ ≤ (C₁ * 1) ^ i * oldScale t x := by
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨y, h1, h2, h3, h4⟩ := hlog u (fun θ => J x hx θ) (fun _ => 0) (J x hx).contDiff.contDiffAt
        contDiffAt_const (by
          rw [hJ, old_dir_eq u hx]
          exact (hflat _).trans ((hu1 ⟨x, hx⟩).le.trans (min_le_left _ _))) rfl 1 (oldScale t x) zero_le_one
        (old_scale_pos ht x) (hscale x hx)
        (fun i hi _ => old_clm_deriv (J x hx) u zero_le_one (old_scale_pos ht x).le (hJn x hx) hi)
        (fun i hi _ => by
          rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
          have := (old_scale_pos ht x).le
          positivity)
      simp only [hJ] at h3
      exact ⟨y, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose y hy using hex
  have hal := hf.along hX ht hdist hdom (θ₀ := u) (y := fun θ x => y x θ) (fun x hx => (hy x hx).1)
    (fun x hx => (hy x hx).2.1) (D := C₁ * 1) (by linarith) fun x hx i hi1 hi => (hy x hx).2.2.2 i hi1 hi
  have hev : chartFun T latNorm t X f (fun _ => 1) =ᶠ[𝓝 u] fun θ => f fun x => expG M T (y x θ) * q₀ x := by
    have h1 : ∀ᶠ θ in 𝓝 u, ∀ x ∈ X, expG M T (dirScale latNorm t θ x) * expG M T (0 : Fin M.dim → ℝ) =
        expG M T (y x θ) * expG M T (dirScale latNorm t u x) :=
      (Filter.eventually_all_finset X).mpr fun x hx => (hy x hx).2.2.1
    filter_upwards [h1] with θ hθ
    unfold chartFun
    refine hX _ _ fun x hx => ?_
    have h2 := hθ x hx
    rw [expG_zero] at h2
    simp only [hq₀, mul_one] at h2 ⊢
    exact h2
  have hN := hf.nonneg hdom
  refine ⟨hal.1.congr_of_eventuallyEq hev, fun i hi => ?_⟩
  rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
  refine (hal.2 i hi).trans ?_
  rw [mul_one]
  have h3 : (i.factorial : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.factorial_le hi
  have h4 : C₁ ^ i ≤ C₁ ^ 8 := pow_le_pow_right₀ hC₁ hi
  calc (i.factorial : ℝ) * N * C₁ ^ i ≤ (8 : ℕ).factorial * N * C₁ ^ 8 := by gcongr
    _ = _ := by ring

/-- **The first derivative at the identity vanishes.** -/
theorem old_chart_one (hT : IsLieFrame M T) {t : ℝ} (ht : 0 < t) (X : Finset LatticeSite)
    {f : (LatticeSite → M.G) → ℝ} {N : ℝ} (hf : C8Bound M T latNorm t {q | SmallOn M (4 * t) X q} f N)
    (hspin : ∀ (u v : M.G) q, f (fun x => u * q x * v) = f q) :
    fderiv ℝ (chartFun T latNorm t X f fun _ => 1) 0 = 0 := by
  set g := chartFun T latNorm t X f fun _ => (1 : M.G) with hg
  have hsm : ContDiffAt ℝ 8 g 0 := hf.contDiffAt_chartFun X (old_one_mem ht X)
  have hgd : HasFDerivAt g (fderiv ℝ g 0) 0 := (hsm.differentiableAt (by norm_num)).hasFDerivAt
  set L := fderiv ℝ g 0 with hL
  -- the adjoint action on scaled angles
  let R : M.G → SiteDir M.dim X →ₗ[ℝ] SiteDir M.dim X := fun h =>
    { toFun := fun u z => WithLp.toLp 2 (Extract.adVec T h (u z))
      map_add' := fun u u' => by
        funext z; ext a
        simp only [Extract.adVec, Pi.add_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        funext z; ext a
        simp only [Extract.adVec, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring }
  have hR : ∀ h u, g (R h u) = g u := by
    intro h u
    have h1 : ∀ x, dirScale latNorm t (R h u) x = Extract.adVec T h (dirScale latNorm t u x) := fun x => by
      funext a
      by_cases hx : x ∈ X
      · simp only [dirScale, hx, dite_true, R, LinearMap.coe_mk, AddHom.coe_mk, Extract.adVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      · simp [dirScale, hx, Extract.adVec]
    simp only [hg, chartFun, h1, Extract.expG_adVec hT, mul_one]
    exact hspin h h⁻¹ fun x => expG M T (dirScale latNorm t u x)
  have hinv : ∀ h u, L (R h u) = L u := by
    intro h u
    let R' : SiteDir M.dim X →L[ℝ] SiteDir M.dim X :=
      { toLinearMap := R h, cont := LinearMap.continuous_of_finiteDimensional (R h) }
    have h1 : HasFDerivAt (fun u => g (R' u)) (L.comp R') 0 := by
      refine HasFDerivAt.comp (g := g) (f := fun u => R' u) (0 : SiteDir M.dim X) ?_ R'.hasFDerivAt
      rw [map_zero]; exact hgd
    have h2 : (fun u => g (R' u)) = g := funext fun u => hR h u
    rw [h2] at h1
    exact congrFun (congrArg DFunLike.coe (h1.unique hgd)) u
  -- one site
  have hsite : ∀ (z : {x // x ∈ X}) (w : OldV M), L (Pi.single z w) = 0 := by
    intro z w
    let ℓ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun Y => L (Pi.single z (WithLp.toLp 2 fun a => frobInner (T a) Y))
        map_add' := fun Y Y' => by
          rw [← map_add, ← Pi.single_add]
          congr 2; ext a
          exact Extract.frobInner_add_right' _ _ _
        map_smul' := fun c Y => by
          rw [RingHom.id_apply, ← map_smul, ← Pi.single_smul]
          congr 2; ext a
          exact Extract.frobInner_smul_right' _ _ _ }
    have hℓ : ∀ Y, ℓ Y = L (Pi.single z (WithLp.toLp 2 fun a => frobInner (T a) Y)) := fun Y => rfl
    have hz := ad_invariant_linear_form_eq_zero M T hT.skew hT.orth hT.closed hT.simple hT.casimir ℓ ?_
      (Extract.lie T w) (Extract.lie_mem_span _)
    · rw [hℓ] at hz
      simp only [Extract.coord_lie hT] at hz
      exact hz
    · intro Y hY W hW
      set y := fun a => frobInner (T a) Y with hy
      have hY' : Extract.lie T y = Y := Extract.lie_coord hT hY
      let V : ℝ → OldV M := fun s => WithLp.toLp 2 (Extract.adVec T (expG M T (s • y)) fun b => frobInner (T b) W)
      have hV : HasDerivAt V (WithLp.toLp 2 fun a => frobInner (T a) (matAd Y W)) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => Extract.adVec T (expG M T (s • y)) fun b => frobInner (T b) W)
            (fun a => frobInner (T a) (matAd Y W)) 0 := by
          rw [hasDerivAt_pi]
          intro a
          have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun b (_ : b ∈ Finset.univ) =>
            (Extract.hasDerivAt_adCoord hT y a b).mul_const (frobInner (T b) W)
          refine h2.congr_deriv ?_
          conv_rhs => rw [← Extract.lie_coord hT hW, Extract.lie_eq]
          have h3 : matAd Y (∑ b, frobInner (T b) W • T b) = ∑ b, frobInner (T b) W • matAd Y (T b) := by
            unfold matAd
            rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
          rw [h3, Extract.frobInner_sum_right', hY']
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Extract.frobInner_smul_right', mul_comm]
        exact (oldLift M).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
      let S : OldV M →L[ℝ] SiteDir M.dim X := ContinuousLinearMap.single ℝ (fun _ => OldV M) z
      have h4 : HasDerivAt (fun s => L (S (V s))) (L (S (WithLp.toLp 2 fun a => frobInner (T a) (matAd Y W)))) 0 :=
        (L.comp S).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hV
      have h5 : ∀ s, L (S (V s)) = L (S (WithLp.toLp 2 fun b => frobInner (T b) W)) := fun s => by
        rw [← hinv (expG M T (s • y)) (S (WithLp.toLp 2 fun b => frobInner (T b) W))]
        congr 1
        funext z'
        by_cases hz' : z' = z
        · subst hz'
          simp only [S, ContinuousLinearMap.single_apply, Pi.single_eq_same, R, LinearMap.coe_mk, AddHom.coe_mk]
          rfl
        · simp only [S, ContinuousLinearMap.single_apply, Pi.single_eq_of_ne hz', R, LinearMap.coe_mk, AddHom.coe_mk]
          ext a
          simp [Extract.adVec]
      simp only [h5] at h4
      exact (h4.unique (hasDerivAt_const (0 : ℝ) _))
  ext u
  rw [← Finset.univ_sum_single u, map_sum, _root_.zero_apply]
  exact Finset.sum_eq_zero fun z _ => hsite z (u z)

/-- **The second derivative at the identity vanishes on affine fields.** -/
theorem old_chart_two (hT : IsLieFrame M T) {t : ℝ} (ht : 0 < t) (X : Finset LatticeSite)
    {f : (LatticeSite → M.G) → ℝ} {N : ℝ} (hf : C8Bound M T latNorm t {q | SmallOn M (4 * t) X q} f N)
    (hX : DependsOnSites X f) (haff : ∀ A₁ A₂ : Fin M.dim → ℝ, iteratedDeriv 2 (fun θ : ℝ => f
      (fun x => expG M T (fun a => θ * ((x.1 : ℝ) * A₁ a + (x.2 : ℝ) * A₂ a)))) 0 = 0) :
    ∀ b ∈ oldAff M.dim t X, fderiv ℝ (fderiv ℝ (chartFun T latNorm t X f fun _ => 1)) 0 b b = 0 := by
  rintro b ⟨A₁, A₂, hb⟩
  set g := chartFun T latNorm t X f fun _ => (1 : M.G) with hg
  have hsm : ContDiffAt ℝ 8 g 0 := hf.contDiffAt_chartFun X (old_one_mem ht X)
  have h1 : (fun θ : ℝ => g (θ • b)) = fun θ : ℝ => f
      (fun x => expG M T (fun a => θ * ((x.1 : ℝ) * A₁ a + (x.2 : ℝ) * A₂ a))) := by
    funext θ
    simp only [hg, chartFun, mul_one]
    refine hX _ _ fun x hx => ?_
    congr 1
    rw [old_dir_eq _ hx, Pi.smul_apply, smul_comm, hb ⟨x, hx⟩]
    funext a
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  have h2 := haff A₁ A₂
  rw [← h1] at h2
  -- the second derivative along a line
  have hline : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => θ • b) b θ := fun θ => by
    simpa using (hasDerivAt_id θ).smul_const b
  have h0 : (0 : ℝ) • b = 0 := zero_smul _ _
  have hev : ∀ᶠ a in 𝓝 (0 : SiteDir M.dim X), DifferentiableAt ℝ g a := by
    filter_upwards [hsm.eventually (by simp)] with a ha
    exact ha.differentiableAt (by norm_num)
  have ht0 : Tendsto (fun θ : ℝ => θ • b) (𝓝 0) (𝓝 0) := by
    have := (hline 0).continuousAt.tendsto
    rwa [h0] at this
  have h3 : deriv (fun θ : ℝ => g (θ • b)) =ᶠ[𝓝 0] fun θ => fderiv ℝ g (θ • b) b := by
    filter_upwards [ht0.eventually hev] with θ hθ
    exact (hθ.hasFDerivAt.comp_hasDerivAt θ (hline θ)).deriv
  have h4 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0) ((0 : ℝ) • b) := by
    rw [h0]
    exact ((hsm.fderiv_right (m := 7) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h5 : HasDerivAt (fun θ : ℝ => fderiv ℝ g (θ • b) b) (fderiv ℝ (fderiv ℝ g) 0 b b) 0 := by
    have h6 := h4.comp_hasDerivAt (0 : ℝ) (hline 0)
    have h7 := h6.clm_apply (hasDerivAt_const (0 : ℝ) b)
    simpa using h7
  rw [iteratedDeriv_succ, iteratedDeriv_one, h3.deriv_eq, h5.deriv] at h2
  exact h2

end PCMMassGap
