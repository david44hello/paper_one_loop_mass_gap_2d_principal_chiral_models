-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitInvP30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaDLap30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, the sum over the anchors

The law of the fluctuation is invariant under shifts by blocks. So the anchored vertex at the shifted field is the vertex at
the other anchor, and the second orders of all anchors add up to the second cumulant of the total vertex.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β : ℝ}
  {s : DI M L σ β} {B r : ℝ} {V : Fin 4 → Fam (Leg M.dim)}

/-- The coarse site `O` on the fine torus. -/
def aldOrg (m L : ℕ) (O : TorusSite m) : TorusSite (m * L) := projTorus (m * L) (latScale L (cen O))

lemma ald_proj_add (n : ℕ) (z w : LatticeSite) : projTorus n (latAdd z w) = projTorus n z + projTorus n w := by
  unfold projTorus latAdd; ext <;> simp

/-- The covariance is invariant under shifts by blocks. -/
lemma ald_torusC_shift (hL : 6 ≤ L) (h m : ℕ) [NeZero m] (O : TorusSite m) (x y : TorusSite (m * L)) :
    torusC fam h m (x + aldOrg m L O) (y + aldOrg m L O) = torusC fam h m x y := by
  have e : ∀ z : TorusSite (m * L), z + aldOrg m L O = projTorus (m * L) (latAdd (cen z) (latScale L (cen O))) := fun z => by
    rw [ald_proj_add, projTorus_cen]; rfl
  rw [e, e, ← projTorus_cen x, ← projTorus_cen y, torusC_lift hL, torusC_lift hL]
  simp only [projTorus_cen]
  refine tsum_congr fun k => ?_
  have h1 : latAdd (latAdd (cen y) (latScale L (cen O))) (latScale ((m * L : ℕ) : ℤ) k) =
      latAdd (latAdd (cen y) (latScale ((m * L : ℕ) : ℤ) k)) (latScale L (cen O)) := by
    unfold latAdd; ext <;> simp only <;> ring
  rw [h1, C_shift fam hL]

/-- Shift of the fluctuation by the block `O`. -/
def thSh {m : ℕ} (O : TorusSite m) (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) :
    EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) :=
  WithLp.toLp 2 fun p => Z (p.1 + aldOrg m L O, p.2)

/-- The law of the fluctuation is invariant under shifts by blocks. -/
lemma ald_law_shift (H : TorCtx M T L fam spec τ) (h m : ℕ) [NeZero m] (O : TorusSite m) :
    (multivariateGaussian 0 (covMat fam h m M.dim)).map (thSh O) = multivariateGaussian 0 (covMat fam h m M.dim) := by
  have hS : (covMat fam h m M.dim).PosSemidef := (isPrec_colorCov H.six fam H.hhist h m M.dim).posSemidef
  refine gaussian_map_eq (θ' := fun t => WithLp.toLp 2 fun p => t (p.1 - aldOrg m L O, p.2)) hS
    (measurable_toLp_oc fun p => measurable_coord _) (fun x t => ?_) fun t => ?_
  · rw [sum_sites, sum_sites]
    rw [← Equiv.sum_comp (Equiv.addRight (aldOrg m L O)) (fun y => ∑ a, x (y, a) *
      (WithLp.toLp 2 fun p : TorusSite (m * L) × Fin M.dim => t (p.1 - aldOrg m L O, p.2)) (y, a))]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
    change x (y + aldOrg m L O, a) * t (y, a) = x (y + aldOrg m L O, a) * t (y + aldOrg m L O - aldOrg m L O, a)
    rw [add_sub_cancel_right]
  · rw [covMat_quad, covMat_quad]
    rw [← Equiv.sum_comp (Equiv.addRight (aldOrg m L O)) (fun x => ∑ y, torusC fam h m x y * ∑ a,
      t (x - aldOrg m L O, a) * t (y - aldOrg m L O, a))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight (aldOrg m L O)) (fun y =>
      torusC fam h m ((Equiv.addRight (aldOrg m L O)) x) y * ∑ a,
        t ((Equiv.addRight (aldOrg m L O)) x - aldOrg m L O, a) * t (y - aldOrg m L O, a))]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [ald_torusC_shift H.six]

omit [NeZero L] in
/-- The shifted fields on the torus are the unfolded fields seen from another anchor. -/
lemma ald_zFld_shift {m : ℕ} [NeZero m] (O : TorusSite m) (Y : TorusSite m → Fin M.dim → ℝ)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) :
    zFld (L := L) (fun x => Y (O + x)) (thSh O Z) = shFld L (cen O) (zFld (L := L) Y Z) := by
  funext x
  rcases x with p | p
  · change Y (O + projTorus m p.1) p.2 = Y (projTorus m (latAdd p.1 (cen O))) p.2
    rw [ald_proj_add, projTorus_cen, add_comm]
  · change Z (projTorus (m * L) p.1 + aldOrg m L O, p.2) = Z (projTorus (m * L) (latAdd p.1 (latScale L (cen O))), p.2)
    rw [ald_proj_add]; rfl

/-- **The second orders of all anchors** add up to the second cumulant of the total vertex. -/
theorem ald_anchor_sum (H : TorCtx M T L fam spec τ) (hB : 0 ≤ B) (hV : VertexOrders M T fam spec s τ B r V)
    (m : ℕ) [NeZero m] (Y : TorusSite m → Fin M.dim → ℝ) :
    ∑ O : TorusSite m, expCoef ((fullModel T fam spec s.h s.l).law m) (vCo (L := L) V fun x => Y (O + x))
      (wCo (L := L) V fun x => Y (O + x)) 2 =
      ∫ Z, wCo (L := L) V Y 1 Z ∂((fullModel T fam spec s.h s.l).law m) -
        1 / 2 * (∫ Z, wCo (L := L) V Y 0 Z ^ 2 ∂((fullModel T fam spec s.h s.l).law m) -
          (∫ Z, wCo (L := L) V Y 0 Z ∂((fullModel T fam spec s.h s.l).law m)) ^ 2) := by
  obtain ⟨hVc, hc⟩ := hV.core H.τ_pos.le
  have hvco : ∀ Y, vCo (L := L) (m := m) V Y = vCo (L := L) (fun j => (V j).core) Y := fun Y => by
    funext j Z; unfold vCo; simp only [Fam.core_ev]
  have hwco : ∀ Y, wCo (L := L) (m := m) V Y = wCo (L := L) (fun j => (V j).core) Y := fun Y => by
    funext j Z; unfold wCo; simp only [Fam.core_ev]
  obtain ⟨R₀, hR₀, hY⟩ : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ x a, |Y x a| ≤ R₀ := by
    refine ⟨∑ x, ∑ a, |Y x a|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun x a => ?_⟩
    exact (Finset.single_le_sum (f := fun a => |Y x a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun x => ∑ a, |Y x a|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ x))
  simp only [hvco, hwco]
  set W : Fin 4 → Fam (Leg M.dim) := fun j => (V j).core with hW
  set μ := (fullModel T fam spec s.h s.l).law m with hμ
  have hμ' : μ = multivariateGaussian 0 (covMat fam s.h m M.dim) := law_full (T := T) (fam := fam) (spec := spec) s.h s.l m
  have hprec := isPrec_colorCov H.six fam H.hhist s.h m M.dim
  have : IsProbabilityMeasure μ := by rw [hμ']; infer_instance
  -- the vertex at the anchor `O`
  let v : TorusSite m → Fin 4 → EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) → ℝ := fun O j Z =>
    ((W j).ev (shFld L (cen O) (zFld (L := L) Y Z))).1
  have hvm : ∀ O j, AEStronglyMeasurable (v O j) μ := fun O j =>
    (measurable_ev H.τ_pos.le hVc.bd hc hR₀ hY j (cen O)).aestronglyMeasurable
  have hwm : ∀ j, AEStronglyMeasurable (wCo (L := L) W Y j) μ := fun j =>
    (Finset.measurable_sum _ fun O _ => measurable_ev H.τ_pos.le hVc.bd hc hR₀ hY j (cen O)).aestronglyMeasurable
  have hshift : ∀ O : TorusSite m, expCoef μ (vCo (L := L) W fun x => Y (O + x)) (wCo (L := L) W fun x => Y (O + x)) 2 =
      expCoef μ (v O) (wCo (L := L) W Y) 2 := fun O => by
    have hYO : ∀ x a, |Y (O + x) a| ≤ R₀ := fun x a => hY _ a
    symm
    refine expCoef_comp (θ := thSh O) (measurable_toLp_oc fun p => measurable_coord _)
      (by rw [hμ']; exact ald_law_shift H s.h m O) (fun j => ?_) (fun j => ?_) (fun j Z => ?_) (fun j Z => ?_) 2
    · have h1 := measurable_ev H.τ_pos.le hVc.bd hc hR₀ hYO j 0
      simp only [shFld_zero] at h1
      exact h1.aestronglyMeasurable
    · exact (Finset.measurable_sum _ fun O' _ => measurable_ev H.τ_pos.le hVc.bd hc hR₀ hYO j (cen O')).aestronglyMeasurable
    · unfold vCo
      rw [ald_zFld_shift]
    · unfold wCo
      rw [← Equiv.sum_comp (Equiv.addRight O) (fun O' => ((W j).ev (shFld L (cen O') (zFld (L := L) Y Z))).1)]
      refine Finset.sum_congr rfl fun O' _ => ?_
      rw [ald_zFld_shift, ← shFld_add]
      have h1 : shFld L (latAdd (cen O') (cen O)) (zFld (L := L) Y Z) =
          shFld L (cen (Equiv.addRight O O')) (zFld (L := L) Y Z) := by
        refine shFld_proj Y Z ?_
        rw [ald_proj_add, projTorus_cen, projTorus_cen, projTorus_cen]; rfl
      rw [h1]
  rw [Finset.sum_congr rfl fun O _ => hshift O]
  -- integrability
  have hNi : ∀ k : ℕ, Integrable (fun Z => zN (L := L) (M := M) (m := m) R₀ Z ^ k) μ := fun k => by
    obtain ⟨C₁, hC₁⟩ := zN_pow_le (M := M) (L := L) (m := m) hR₀ (show 0 < holePrecLowerConst L / 4 by
      have := holePrecLowerConst_pos H.six; positivity) k
    have h1 := hprec.integrable_exp_sq (a := holePrecLowerConst L / 4) (by
      have := holePrecLowerConst_pos H.six; linarith)
    have h2 : Integrable (fun Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) =>
        Real.exp (holePrecLowerConst L / 4 * ∑ p, Z p ^ 2)) μ := by rw [hμ']; exact h1
    refine (h2.const_mul C₁).mono' ((measurable_zN R₀).pow_const k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (zero_le_one.trans (one_le_zN hR₀ Z)) k)]
    exact hC₁ Z
  have hvb : ∀ O j Z, |v O j Z| ≤ B * zN (L := L) R₀ Z ^ 7 := fun O j Z =>
    hVc.bd.coef_le hB H.τ_pos.le hR₀ hY Z (cen O) j
  have hvi : ∀ O j, Integrable (v O j) μ := fun O j =>
    ((hNi 7).const_mul B).mono' (hvm O j) (Filter.Eventually.of_forall (hvb O j))
  refine ald_sum_expCoef v (wCo (L := L) W Y) (fun j Z => rfl) (fun O => hvi O 0) (fun O => hvi O 1) fun O => ?_
  refine ((hNi 14).const_mul (B * (Fintype.card (TorusSite m) * B))).mono' ((hvm O 0).mul (hwm 0))
    (Filter.Eventually.of_forall fun Z => ?_)
  have hN := zero_le_one.trans (one_le_zN (L := L) hR₀ Z)
  have h1 : |wCo (L := L) W Y 0 Z| ≤ Fintype.card (TorusSite m) * (B * zN (L := L) R₀ Z ^ 7) := by
    unfold wCo
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun O' _ => hvb O' 0 Z).trans ?_)
    simp
  rw [Real.norm_eq_abs, abs_mul]
  calc _ ≤ (B * zN (L := L) R₀ Z ^ 7) * (Fintype.card (TorusSite m) * (B * zN (L := L) R₀ Z ^ 7)) :=
        mul_le_mul (hvb O 0 Z) h1 (abs_nonneg _) (by positivity)
    _ = _ := by ring

end PCMMassGap
