-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitInv30B
import Mathlib

/-!
# Section 3, the canonical orbit: invariance of the coefficients on `ℤ²`

`kFam_ad`, `kFam_turn`: the coefficients of the anchored logarithm do not change under the adjoint action and under the square group.
They are limits of the coefficients on tori (`kFam_tendsto`), where the law of the fluctuation is invariant.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Change of variables -/

section Change

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {θ : Ω → Ω}

lemma cexp_comp (hθ : Measurable θ) (hμ : μ.map θ = μ) {n : ℕ} {f f' : Fin (n + 1) → Ω → ℝ}
    (hf' : ∀ t, AEStronglyMeasurable (f' t) μ) (h : ∀ t ω, f' t (θ ω) = f t ω) : cexp μ f = cexp μ f' := by
  have key : ∀ F : Ω → ℝ, AEStronglyMeasurable F μ → ∫ ω, F (θ ω) ∂μ = ∫ ω, F ω ∂μ := fun F hF => by
    have hF' : AEStronglyMeasurable F (μ.map θ) := by rw [hμ]; exact hF
    rw [← integral_map hθ.aemeasurable hF', hμ]
  unfold cexp
  refine ursell_congr (fun S _ => ?_) fun S _ => ?_
  · refine Eq.trans ?_ (key (fun ω => f' 0 ω * ∏ t ∈ S, f' t.succ ω)
      ((hf' 0).mul (Finset.aestronglyMeasurable_fun_prod S fun t _ => hf' t.succ)))
    simp only [h]
  · refine Eq.trans ?_ (key (fun ω => ∏ t ∈ S, f' t.succ ω)
      (Finset.aestronglyMeasurable_fun_prod S fun t _ => hf' t.succ))
    simp only [h]

lemma expCoef_comp (hθ : Measurable θ) (hμ : μ.map θ = μ) {vc wc vc' wc' : Fin 4 → Ω → ℝ}
    (hv : ∀ j, AEStronglyMeasurable (vc' j) μ) (hw : ∀ j, AEStronglyMeasurable (wc' j) μ)
    (h1 : ∀ j ω, vc' j (θ ω) = vc j ω) (h2 : ∀ j ω, wc' j (θ ω) = wc j ω) (k : ℕ) :
    expCoef μ vc wc k = expCoef μ vc' wc' k := by
  unfold expCoef
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun js _ => ?_
  congr 1
  refine cexp_comp hθ hμ (fun t => ?_) fun t ω => ?_
  · refine Fin.cases ?_ (fun t => ?_) t
    · exact hv _
    · exact hw _
  · refine Fin.cases ?_ (fun t => ?_) t
    · exact h1 _ ω
    · exact h2 _ ω

end Change

/-! ### 2. The two symmetries on a torus -/

section Torus

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β : ℝ}
  {s : DI M L σ β} {B r : ℝ} {V : Fin 4 → Fam (Leg M.dim)}

/-- Turn of the fluctuation by the adjoint action. -/
noncomputable def thAd (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (u : M.G) (m : ℕ)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) :=
  WithLp.toLp 2 fun p => adAct T u (fun b => Z (p.1, b)) p.2

/-- Turn of the fluctuation by a symmetry of the square. -/
def thSq (g : Fin 8) (m : ℕ) (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) :
    EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) :=
  WithLp.toLp 2 fun p => Z (fineTurn m L g p.1, p.2)

lemma measurable_coord {m : ℕ} [NeZero m] (p : TorusSite (m * L) × Fin M.dim) :
    Measurable fun Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) => Z p :=
  (measurable_pi_apply p).comp (PiLp.continuous_ofLp 2 _).measurable

lemma measurable_toLp_oc {m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) → TorusSite (m * L) × Fin M.dim → ℝ}
    (hf : ∀ p, Measurable fun Z => f Z p) : Measurable fun Z =>
      (WithLp.toLp 2 (f Z) : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval hf)

lemma sum_sites {n d : ℕ} [NeZero n] (F : TorusSite n × Fin d → ℝ) : ∑ p, F p = ∑ x, ∑ a, F (x, a) :=
  Fintype.sum_prod_type F

lemma law_ad (H : TorCtx M T L fam spec τ) (u : M.G) (h m : ℕ) [NeZero m] :
    (multivariateGaussian 0 (covMat fam h m M.dim)).map (thAd T u m) =
      multivariateGaussian 0 (covMat fam h m M.dim) := by
  have hS : (covMat fam h m M.dim).PosSemidef := (isPrec_colorCov H.six fam H.hhist h m M.dim).posSemidef
  refine gaussian_map_eq (θ' := thAd T u⁻¹ m) hS (measurable_toLp_oc fun p => ?_) (fun x t => ?_) fun t => ?_
  · unfold adAct
    exact Finset.measurable_sum _ fun b _ => (measurable_coord _).const_mul _
  · rw [sum_sites, sum_sites]
    refine Finset.sum_congr rfl fun y _ => ?_
    change ∑ a : Fin M.dim, (∑ b, adCoord M T u a b * x (y, b)) * t (y, a) =
      ∑ b : Fin M.dim, x (y, b) * ∑ a, adCoord M T u⁻¹ b a * t (y, a)
    simp only [adCoord_inv, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  · rw [covMat_quad, covMat_quad]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    congr 1
    exact sum_adAct_mul H.frame u⁻¹ (fun b => t (x, b)) fun b => t (y, b)

omit [NeZero L] in
lemma fineTurn_inv (m : ℕ) (g : Fin 8) (x : TorusSite (m * L)) :
    fineTurn m L (gInv g) (fineTurn m L g x) = x := squareAct_inv _ g x

omit [NeZero L] in
lemma fineTurn_inv' (m : ℕ) (g : Fin 8) (x : TorusSite (m * L)) :
    fineTurn m L g (fineTurn m L (gInv g) x) = x := squareAct_inv' _ g x

/-- The turn of the torus as a permutation. -/
def fTurnE (m L : ℕ) (g : Fin 8) : TorusSite (m * L) ≃ TorusSite (m * L) where
  toFun := fineTurn m L g
  invFun := fineTurn m L (gInv g)
  left_inv := fineTurn_inv m g
  right_inv := fineTurn_inv' m g

/-- The turn of the coarse torus as a permutation. -/
def cTurnE (m : ℕ) (g : Fin 8) : TorusSite m ≃ TorusSite m where
  toFun := coarseTurn m g
  invFun := coarseTurn m (gInv g)
  left_inv x := squareAct_inv _ g x
  right_inv x := squareAct_inv' _ g x

lemma law_sq (H : TorCtx M T L fam spec τ) (g : Fin 8) (h m : ℕ) [NeZero m] :
    (multivariateGaussian 0 (covMat fam h m M.dim)).map (thSq g m) =
      multivariateGaussian 0 (covMat fam h m M.dim) := by
  have hS : (covMat fam h m M.dim).PosSemidef := (isPrec_colorCov H.six fam H.hhist h m M.dim).posSemidef
  refine gaussian_map_eq (θ' := thSq (gInv g) m) hS (measurable_toLp_oc fun p => measurable_coord _)
    (fun x t => ?_) fun t => ?_
  · rw [sum_sites, sum_sites]
    rw [← (fTurnE m L g).sum_comp fun y => ∑ a, x (y, a) * thSq (gInv g) m t (y, a)]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
    change x (fineTurn m L g y, a) * t (y, a) =
      x (fineTurn m L g y, a) * t (fineTurn m L (gInv g) (fineTurn m L g y), a)
    rw [fineTurn_inv]
  · rw [covMat_quad, covMat_quad]
    rw [← (fTurnE m L (gInv g)).sum_comp fun x => ∑ y, torusC fam h m x y * ∑ a, t (x, a) * t (y, a)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← (fTurnE m L (gInv g)).sum_comp fun y =>
      torusC fam h m ((fTurnE m L (gInv g)) x) y * ∑ a, t ((fTurnE m L (gInv g)) x, a) * t (y, a)]
    refine Finset.sum_congr rfl fun y _ => ?_
    change _ = torusC fam h m (fineTurn m L (gInv g) x) (fineTurn m L (gInv g) y) * _
    rw [torusC_turn H.six]
    rfl

/-- Lifts of the same torus site differ by a multiple of the period. -/
lemma exists_period {m : ℕ} {O O' : LatticeSite} (h : projTorus m O = projTorus m O') :
    ∃ k : LatticeSite, O' = latAdd O (latScale (m : ℤ) k) := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [projTorus] at h1 h2
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1 h2
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  refine ⟨(a, b), ?_⟩
  unfold latAdd latScale
  ext <;> simp only <;> linarith

lemma shFld_add {d : ℕ} (ζ : Leg d → ℝ) (O O' : LatticeSite) :
    shFld L (latAdd O O') ζ = shFld L O (shFld L O' ζ) := by
  funext x
  rcases x with p | p
  · change ζ (.inl (latAdd p.1 (latAdd O O'), p.2)) = ζ (.inl (latAdd (latAdd p.1 O) O', p.2))
    rw [latAdd_assoc_oc]
  · change ζ (.inr (latAdd p.1 (latScale L (latAdd O O')), p.2)) =
      ζ (.inr (latAdd (latAdd p.1 (latScale L O)) (latScale L O'), p.2))
    rw [latAdd_assoc_oc, latScale_add_oc]

/-- The shifted field depends only on the anchor on the torus. -/
lemma shFld_proj {m : ℕ} (Y : TorusSite m → Fin M.dim → ℝ)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) {O O' : LatticeSite}
    (h : projTorus m O = projTorus m O') : shFld L O (zFld (L := L) Y Z) = shFld L O' (zFld (L := L) Y Z) := by
  obtain ⟨k, rfl⟩ := exists_period h
  rw [shFld_add]
  congr 1
  exact (perF_period (L := L) Y (fun x a => Z (x, a)) k).symm

omit [NeZero L] in
lemma shFld_ad (u : M.G) (O : LatticeSite) (ζ : Leg M.dim → ℝ) :
    shFld L O (adFld T u ζ) = adFld T u (shFld L O ζ) := by
  funext x; rcases x with p | p <;> rfl

omit [NeZero L] in
lemma shFld_sq {d : ℕ} (g : Fin 8) (O : LatticeSite) (ζ : Leg d → ℝ) :
    shFld L O (sqFld L g ζ) = sqFld L g (shFld L (tC g O) ζ) := by
  funext x
  rcases x with p | p
  · change ζ (.inl (tC g (latAdd p.1 O), p.2)) = ζ (.inl (latAdd (tC g p.1) (tC g O), p.2))
    rw [tC_add]
  · change ζ (.inr (tF L g (latAdd p.1 (latScale L O)), p.2)) =
      ζ (.inr (latAdd (tF L g p.1) (latScale L (tC g O)), p.2))
    rw [tF_add]

lemma zFld_ad {m : ℕ} (u : M.G) (Y : TorusSite m → Fin M.dim → ℝ)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) :
    zFld (L := L) (fun x => adAct T u (Y x)) (thAd T u m Z) = adFld T u (zFld (L := L) Y Z) := by
  funext x; rcases x with p | p <;> rfl

lemma zFld_sq {m : ℕ} (g : Fin 8) (Y : TorusSite m → Fin M.dim → ℝ)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) :
    zFld (L := L) (fun x => Y (coarseTurn m g x)) (thSq g m Z) = sqFld L g (zFld (L := L) Y Z) := by
  funext x
  rcases x with p | p
  · change Y (coarseTurn m g (projTorus m p.1)) p.2 = Y (projTorus m (tC g p.1)) p.2
    rw [proj_tC]
  · change Z (fineTurn m L g (projTorus (m * L) p.1), p.2) = Z (projTorus (m * L) (tF L g p.1), p.2)
    rw [proj_tF]

variable (hB : 0 ≤ B) (hr : 0 < r)

include hr in
/-- The coefficients on the torus and the adjoint action. -/
lemma expCoef_ad (H : TorCtx M T L fam spec τ) (hσ : 0 ≤ σ) (hV : VertexOrders M T fam spec s τ B r V)
    (hl : s.l.IsInvariant T) (u : M.G) (m : ℕ) [NeZero m] {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {Y : TorusSite m → Fin M.dim → ℝ} (hY : ∀ x a, |Y x a| ≤ R₀) (k : ℕ) :
    expCoef ((fullModel T fam spec s.h s.l).law m) (vCo (L := L) V fun x => adAct T u (Y x))
        (wCo (L := L) V fun x => adAct T u (Y x)) k =
      expCoef ((fullModel T fam spec s.h s.l).law m) (vCo (L := L) V Y) (wCo (L := L) V Y) k := by
  obtain ⟨hVc, hc⟩ := hV.core H.τ_pos.le
  have hvco : ∀ Y, vCo (L := L) (m := m) V Y = vCo (L := L) (fun j => (V j).core) Y := fun Y => by
    funext j Z; unfold vCo; simp only [Fam.core_ev]
  have hwco : ∀ Y, wCo (L := L) (m := m) V Y = wCo (L := L) (fun j => (V j).core) Y := fun Y => by
    funext j Z; unfold wCo; simp only [Fam.core_ev]
  have hY' : ∀ x a, |adAct T u (Y x) a| ≤ M.dim * R₀ := fun x a => abs_adAct_le H.frame u (hY x) a
  have hR' : (0 : ℝ) ≤ M.dim * R₀ := by positivity
  rw [hvco, hvco, hwco, hwco, law_full]
  symm
  refine expCoef_comp (θ := thAd T u m) (measurable_toLp_oc fun p => ?_) (law_ad H u s.h m) (fun j => ?_)
    (fun j => ?_) (fun j Z => ?_) (fun j Z => ?_) k
  · unfold adAct; exact Finset.measurable_sum _ fun b _ => (measurable_coord _).const_mul _
  · have h1 := measurable_ev H.τ_pos.le hVc.bd hc hR' hY' j 0
    simp only [shFld_zero] at h1
    exact h1.aestronglyMeasurable
  · exact (Finset.measurable_sum _ fun O _ => measurable_ev H.τ_pos.le hVc.bd hc hR' hY' j (cen O)).aestronglyMeasurable
  · unfold vCo
    rw [zFld_ad]
    exact hVc.ev_ad H.toStepCtx hr hσ hl u ⟨_, fun x => by
      have := zFld_le hR₀ hY Z 0 x; rwa [shFld_zero] at this⟩ j
  · unfold wCo
    refine Finset.sum_congr rfl fun O _ => ?_
    rw [zFld_ad, shFld_ad]
    exact hVc.ev_ad H.toStepCtx hr hσ hl u ⟨_, fun x => zFld_le hR₀ hY Z (cen O) x⟩ j

include hr in
/-- The coefficients on the torus and the square group. -/
lemma expCoef_sq (H : TorCtx M T L fam spec τ) (hV : VertexOrders M T fam spec s τ B r V)
    (hl : s.l.IsInvariant T) (g : Fin 8) (m : ℕ) [NeZero m] {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {Y : TorusSite m → Fin M.dim → ℝ} (hY : ∀ x a, |Y x a| ≤ R₀) (k : ℕ) :
    expCoef ((fullModel T fam spec s.h s.l).law m) (vCo (L := L) V fun x => Y (coarseTurn m g x))
        (wCo (L := L) V fun x => Y (coarseTurn m g x)) k =
      expCoef ((fullModel T fam spec s.h s.l).law m) (vCo (L := L) V Y) (wCo (L := L) V Y) k := by
  obtain ⟨hVc, hc⟩ := hV.core H.τ_pos.le
  have hvco : ∀ Y, vCo (L := L) (m := m) V Y = vCo (L := L) (fun j => (V j).core) Y := fun Y => by
    funext j Z; unfold vCo; simp only [Fam.core_ev]
  have hwco : ∀ Y, wCo (L := L) (m := m) V Y = wCo (L := L) (fun j => (V j).core) Y := fun Y => by
    funext j Z; unfold wCo; simp only [Fam.core_ev]
  have hY' : ∀ x a, |Y (coarseTurn m g x) a| ≤ R₀ := fun x a => hY _ a
  rw [hvco, hvco, hwco, hwco, law_full]
  symm
  refine expCoef_comp (θ := thSq g m) (measurable_toLp_oc fun p => measurable_coord _) (law_sq H g s.h m)
    (fun j => ?_) (fun j => ?_) (fun j Z => ?_) (fun j Z => ?_) k
  · have h1 := measurable_ev H.τ_pos.le hVc.bd hc hR₀ hY' j 0
    simp only [shFld_zero] at h1
    exact h1.aestronglyMeasurable
  · exact (Finset.measurable_sum _ fun O _ => measurable_ev H.τ_pos.le hVc.bd hc hR₀ hY' j (cen O)).aestronglyMeasurable
  · unfold vCo
    rw [zFld_sq]
    exact hVc.ev_turn H.toStepCtx hr hl g ⟨_, fun x => by
      have := zFld_le hR₀ hY Z 0 x; rwa [shFld_zero] at this⟩ j
  · unfold wCo
    rw [← (cTurnE m g).sum_comp fun O => (((V j).core).ev (shFld L (cen O) (zFld (L := L) Y Z))).1]
    refine Finset.sum_congr rfl fun O _ => ?_
    rw [zFld_sq, shFld_sq]
    have h1 : shFld L (tC g (cen O)) (zFld (L := L) Y Z) = shFld L (cen ((cTurnE m g) O)) (zFld (L := L) Y Z) := by
      refine shFld_proj Y Z ?_
      rw [projTorus_cen, ← proj_tC, projTorus_cen]; rfl
    rw [h1]
    exact hVc.ev_turn H.toStepCtx hr hl g ⟨_, fun x => zFld_le hR₀ hY Z _ x⟩ j

/-! ### 3. Limit of large periods -/

/-- Restriction of a field to the centered box. -/
def restr (m : ℕ) (Y : CLeg M.dim → ℝ) (x : TorusSite m) (a : Fin M.dim) : ℝ := Y (cen x, a)

omit [NeZero L] in
lemma yFld_restr (Y : CLeg M.dim → ℝ) (y : LatticeSite) : ∀ᶠ n : ℕ in Filter.atTop, ∀ a,
    yFld (restr (n + 4) Y) (y, a) = Y (y, a) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * latDist y 0)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn a => ?_⟩
  have h1 : cen (projTorus (n + 4) y) = y := by
    by_contra hne
    have h2 := far_of_ne_cen hne
    have h3 : (N : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  change Y (cen (projTorus (n + 4) y), a) = _
  rw [h1]

/-- Values of the coefficients along converging bounded fields, for any pair covariance. -/
lemma kFam_tendsto_gen (hτ : 0 < τ) {A K : ℝ} (hK : 1 ≤ K) {C : FLeg M.dim → FLeg M.dim → RPair}
    (hC : ∀ x y, pairNorm A (C x y) ≤ K * Real.exp (-(τ / 2) * (latDist x.1 y.1 / L)))
    (hV : VBound L A τ B V) (k : ℕ) {R : ℝ}
    {Yn : ℕ → CLeg M.dim → ℝ} {Y : CLeg M.dim → ℝ} (hYn : ∀ n y, |Yn n y| ≤ R)
    (hlim : ∀ y, ∀ᶠ n in Filter.atTop, Yn n y = Y y) :
    Filter.Tendsto (fun n => ((kFam L C V k).ev (Yn n)).1) Filter.atTop (nhds ((kFam L C V k).ev Y).1) := by
  set P := kFam L C V k with hP
  obtain ⟨B', hB', hnorm⟩ := exists_kFam_norm_gen (L := L) hτ hK (B := B) (ρ := 0) le_rfl (by linarith)
  have h1 := (hnorm hV.hA C hC V hV.norm (fun j i => by have := (hV.len j i).1; omega) k).summable hV.hA
    fun y => (cwt_pos 0 y).le
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hYn 0 (0, ⟨0, M.dim_pos⟩))
  have hR1 : (1 : ℝ) ≤ R + 1 := by linarith
  have hbd : ∀ n i, ‖P.term (Yn n) i‖ ≤ (R + 1) ^ (k + 2) * (pairNorm A (P.a i) * mprod (cwt 0) (P.m i)) := fun n i => by
    unfold Fam.term
    rw [norm_smul, Real.norm_eq_abs]
    by_cases ha : P.a i = 0
    · rw [ha, norm_zero, mul_zero, pairNorm_zero, zero_mul, mul_zero]
    · have hlen := (kFam_length C hV.len k i ha).1
      have h2 : |mprod (Yn n) (P.m i)| ≤ (R + 1) ^ (k + 2) := by
        rw [abs_mprod]
        refine (mprod_le_mprod (fun _ => abs_nonneg _) (fun y => (hYn n y).trans (by linarith : R ≤ R + 1)) _).trans ?_
        rw [mprod_const]
        exact pow_le_pow_right₀ hR1 hlen
      have h3 : 1 ≤ mprod (cwt 0) (P.m i) := one_le_mprod (fun y => one_le_cwt le_rfl y) _
      have h4 := pairNorm_nonneg hV.hA (P.a i)
      exact mul_le_mul h2 ((norm_le_pairNorm hV.hA _).trans (le_mul_of_one_le_right h4 h3)) (norm_nonneg _) (by positivity)
  have h2 : Filter.Tendsto (fun n => P.ev (Yn n)) Filter.atTop (nhds (P.ev Y)) := by
    refine tendsto_tsum_of_dominated_convergence (h1.mul_left ((R + 1) ^ (k + 2))) (fun i => ?_)
      (Filter.Eventually.of_forall fun n i => hbd n i)
    -- a monomial has finitely many letters
    have h3 : ∀ᶠ n in Filter.atTop, ∀ y ∈ P.m i, Yn n y = Y y := by
      have h4 : ∀ l : List (CLeg M.dim), ∀ᶠ n in Filter.atTop, ∀ y ∈ l, Yn n y = Y y := fun l => by
        induction l with
        | nil => exact Filter.Eventually.of_forall fun n y hy => absurd hy List.not_mem_nil
        | cons x l ih =>
          filter_upwards [hlim x, ih] with n hx hl y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hx
          · exact hl y hy
      exact h4 _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h3] with n hn
    unfold Fam.term
    have h5 : ∀ l : List (CLeg M.dim), (∀ y ∈ l, Yn n y = Y y) → mprod (Yn n) l = mprod Y l := fun l => by
      induction l with
      | nil => intro _; rfl
      | cons x l ih =>
        intro hl
        rw [mprod_cons, mprod_cons, hl x List.mem_cons_self, ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
    rw [h5 _ hn]
  exact (continuous_fst.tendsto _).comp h2

/-- Values of the coefficients along converging bounded fields. -/
lemma kFam_tendsto (H : StepCtx M T L fam spec τ) (hV : VertexOrders M T fam spec s τ B r V) (k : ℕ) {R : ℝ}
    {Yn : ℕ → CLeg M.dim → ℝ} {Y : CLeg M.dim → ℝ} (hYn : ∀ n y, |Yn n y| ≤ R)
    (hlim : ∀ y, ∀ᶠ n in Filter.atTop, Yn n y = Y y) :
    Filter.Tendsto (fun n => ((kFam L (planeCov fam s.h) V k).ev (Yn n)).1) Filter.atTop
      (nhds ((kFam L (planeCov fam s.h) V k).ev Y).1) := by
  obtain ⟨K, hK, hC⟩ := planeCov_le H
  exact kFam_tendsto_gen H.τ_pos hK (hC s.h s.A s.hA s.hist) hV.bd k hYn hlim

include hB in
/-- Functions of the field that agree on tori agree on `ℤ²`. -/
lemma kFam_limit (H : TorCtx M T L fam spec τ) (hV : VertexOrders M T fam spec s τ B r V) (k : ℕ) {R : ℝ}
    (hR : 1 ≤ R) {Y Y' : CLeg M.dim → ℝ} {Yn Yn' : ∀ n : ℕ, TorusSite (n + 4) → Fin M.dim → ℝ}
    (hY : ∀ n x a, |Yn n x a| ≤ R) (hY' : ∀ n x a, |Yn' n x a| ≤ R)
    (hlim : ∀ y, ∀ᶠ n in Filter.atTop, yFld (Yn n) y = Y y)
    (hlim' : ∀ y, ∀ᶠ n in Filter.atTop, yFld (Yn' n) y = Y' y)
    (heq : ∀ n, expCoef ((fullModel T fam spec s.h s.l).law (n + 4)) (vCo (L := L) V (Yn' n)) (wCo (L := L) V (Yn' n)) k =
      expCoef ((fullModel T fam spec s.h s.l).law (n + 4)) (vCo (L := L) V (Yn n)) (wCo (L := L) V (Yn n)) k) :
    ((kFam L (planeCov fam s.h) V k).ev Y').1 = ((kFam L (planeCov fam s.h) V k).ev Y).1 := by
  obtain ⟨C, c, hC, hc, hcmp⟩ := exists_torus_coef (σ := σ) (β := β) H hB (r := r) hR
  set P := kFam L (planeCov fam s.h) V k with hP
  have h1 := kFam_tendsto H.toStepCtx hV k (Yn := fun n => yFld (Yn n)) (fun n y => hY n _ _) hlim
  have h2 := kFam_tendsto H.toStepCtx hV k (Yn := fun n => yFld (Yn' n)) (fun n y => hY' n _ _) hlim'
  have h3 := (h2.sub h1).norm
  have h4 : Filter.Tendsto (fun n : ℕ => 2 * (C * Real.exp (-c * ((n + 4 : ℕ) : ℝ)))) Filter.atTop (nhds 0) := by
    have h5 : Filter.Tendsto (fun n : ℕ => Real.exp (-c * ((n + 4 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have h6 : Filter.Tendsto (fun n : ℕ => ((n + 4 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 4)
      exact h6.const_mul_atTop_of_neg (by linarith)
    simpa using (h5.const_mul C).const_mul 2
  have h5 : ∀ n : ℕ, ‖(P.ev (yFld (Yn' n))).1 - (P.ev (yFld (Yn n))).1‖ ≤
      2 * (C * Real.exp (-c * ((n + 4 : ℕ) : ℝ))) := fun n => by
    have e1 := hcmp s V hV (n + 4) (Yn n) (hY n) k
    have e2 := hcmp s V hV (n + 4) (Yn' n) (hY' n) k
    rw [heq n] at e2
    rw [Real.norm_eq_abs]
    have e3 := abs_sub_le (P.ev (yFld (Yn' n))).1 (expCoef ((fullModel T fam spec s.h s.l).law (n + 4))
      (vCo (L := L) V (Yn n)) (wCo (L := L) V (Yn n)) k) (P.ev (yFld (Yn n))).1
    rw [abs_sub_comm] at e2
    linarith
  have h6 := le_of_tendsto_of_tendsto h3 h4 (Filter.Eventually.of_forall h5)
  have h7 := norm_le_zero_iff.mp h6
  exact sub_eq_zero.mp h7

/-- Coarse field turned by the adjoint action. -/
noncomputable def cAd (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (u : M.G) (Y : CLeg M.dim → ℝ)
    (y : CLeg M.dim) : ℝ := adAct T u (fun b => Y (y.1, b)) y.2

/-- Coarse field turned by a symmetry of the square. -/
def cSq (g : Fin 8) {d : ℕ} (Y : CLeg d → ℝ) (y : CLeg d) : ℝ := Y (tC g y.1, y.2)

set_option maxHeartbeats 800000 in
include hB hr in
/-- **Adjoint invariance of the coefficients.** -/
theorem kFam_ad (H : TorCtx M T L fam spec τ) (hσ : 0 ≤ σ) (hV : VertexOrders M T fam spec s τ B r V)
    (hl : s.l.IsInvariant T) (u : M.G) (k : ℕ) {Y : CLeg M.dim → ℝ} (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) :
    ((kFam L (planeCov fam s.h) V k).ev (cAd T u Y)).1 = ((kFam L (planeCov fam s.h) V k).ev Y).1 := by
  obtain ⟨R, hR⟩ := hY
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR (0, ⟨0, M.dim_pos⟩))
  have hd : (0 : ℝ) ≤ M.dim * R := by positivity
  set R' : ℝ := R + M.dim * R + 1 with hR'
  have hR1 : 1 ≤ R' := by rw [hR']; linarith
  let Yn : ∀ n : ℕ, TorusSite (n + 4) → Fin M.dim → ℝ := fun n => restr (n + 4) Y
  let Yn' : ∀ n : ℕ, TorusSite (n + 4) → Fin M.dim → ℝ := fun n x => adAct T u (Yn n x)
  have h0 : ∀ n x a, |Yn n x a| ≤ R := fun n x a => hR _
  have h1 : ∀ n x a, |Yn n x a| ≤ R' := fun n x a => (h0 n x a).trans (by rw [hR']; linarith)
  have h2 : ∀ n x a, |Yn' n x a| ≤ R' := fun n x a =>
    (abs_adAct_le H.frame u (h0 n x) a).trans (by rw [hR']; linarith)
  have h3 : ∀ y, ∀ᶠ n in Filter.atTop, yFld (Yn n) y = Y y := fun y =>
    (yFld_restr Y y.1).mono fun n hn => hn y.2
  have h4 : ∀ y, ∀ᶠ n in Filter.atTop, yFld (Yn' n) y = cAd T u Y y := fun y => by
    filter_upwards [yFld_restr Y y.1] with n hn
    change adAct T u (fun b => yFld (restr (n + 4) Y) (y.1, b)) y.2 = _
    simp only [hn]; rfl
  have h5 : ∀ n, expCoef ((fullModel T fam spec s.h s.l).law (n + 4)) (vCo (L := L) V (Yn' n)) (wCo (L := L) V (Yn' n)) k =
      expCoef ((fullModel T fam spec s.h s.l).law (n + 4)) (vCo (L := L) V (Yn n)) (wCo (L := L) V (Yn n)) k := fun n =>
    expCoef_ad hr H hσ hV hl u (n + 4) hR0 (h0 n) k
  exact kFam_limit hB H hV k hR1 h1 h2 h3 h4 h5

set_option maxHeartbeats 800000 in
include hB hr in
/-- **Square invariance of the coefficients.** -/
theorem kFam_turn (H : TorCtx M T L fam spec τ) (hV : VertexOrders M T fam spec s τ B r V)
    (hl : s.l.IsInvariant T) (g : Fin 8) (k : ℕ) {Y : CLeg M.dim → ℝ} (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) :
    ((kFam L (planeCov fam s.h) V k).ev (cSq g Y)).1 = ((kFam L (planeCov fam s.h) V k).ev Y).1 := by
  obtain ⟨R, hR⟩ := hY
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR (0, ⟨0, M.dim_pos⟩))
  let Yn : ∀ n : ℕ, TorusSite (n + 4) → Fin M.dim → ℝ := fun n => restr (n + 4) Y
  let Yn' : ∀ n : ℕ, TorusSite (n + 4) → Fin M.dim → ℝ := fun n x => Yn n (coarseTurn (n + 4) g x)
  have h0 : ∀ n x a, |Yn n x a| ≤ R := fun n x a => hR _
  have h1 : ∀ n x a, |Yn n x a| ≤ R + 1 := fun n x a => (h0 n x a).trans (by linarith)
  have h2 : ∀ n x a, |Yn' n x a| ≤ R + 1 := fun n x a => (h0 n _ a).trans (by linarith)
  have h3 : ∀ y, ∀ᶠ n in Filter.atTop, yFld (Yn n) y = Y y := fun y =>
    (yFld_restr Y y.1).mono fun n hn => hn y.2
  have h4 : ∀ y, ∀ᶠ n in Filter.atTop, yFld (Yn' n) y = cSq g Y y := fun y => by
    filter_upwards [yFld_restr Y (tC g y.1)] with n hn
    change restr (n + 4) Y (coarseTurn (n + 4) g (projTorus (n + 4) y.1)) y.2 = _
    rw [proj_tC]
    exact hn y.2
  have h5 : ∀ n, expCoef ((fullModel T fam spec s.h s.l).law (n + 4)) (vCo (L := L) V (Yn' n)) (wCo (L := L) V (Yn' n)) k =
      expCoef ((fullModel T fam spec s.h s.l).law (n + 4)) (vCo (L := L) V (Yn n)) (wCo (L := L) V (Yn n)) k := fun n =>
    expCoef_sq hr H hV hl g (n + 4) hR0 (h0 n) k
  exact kFam_limit hB H hV k (by linarith) h1 h2 h3 h4 h5

end Torus

end PCMMassGap
