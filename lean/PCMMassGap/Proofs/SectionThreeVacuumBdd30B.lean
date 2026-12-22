-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumFacts30B
public import PCMMassGap.Proofs.SectionThreeVacuumFrame30B
public import PCMMassGap.Proofs.SectionThreeExtractList30B
public import PCMMassGap.Proofs.SectionThreeOrbitMeas30B
public import PCMMassGap.Proofs.SectionThreeOrbitTorus30B
import Mathlib

/-!
# Section 3, the vacuum part: a vertex with its cutoffs is bounded in the field

* `kerX_dist`, `torusQ_dist`: the rows read the angles near their cell only.
* `cutVertex_bdd`: a vertex times its cutoffs is bounded, because all angles that it reads are cut off, and all
  other terms are continuous functions on a compact space.
* `letter_bdd`: the same in the regime of the constants.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter

section Bound

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

lemma torusSiteDist_le_lat {n : ℕ} [NeZero n] (x y : LatticeSite) {r : ℕ} (h : latDist x y ≤ r) :
    torusSiteDist n (projTorus n x) (projTorus n y) ≤ r := by
  have h1 := (torusL1Dist_proj_le (n := n) x y).trans h
  unfold torusL1Dist at h1
  unfold torusSiteDist
  exact_mod_cast h1

/-- A row of the fine kernel reads sites within the cut only. -/
lemma kerX_dist {r : ℕ} (hcut : ∀ d, 𝒮.cut d → d ≤ r) {e : Fin 4 × TorusSite (m * L)} {y : TorusSite (m * L)}
    (h : 𝒮.kerX m e y ≠ 0) : torusSiteDist (m * L) e.2 y ≤ r := by
  unfold StepModel.kerX at h
  have h1 : ∃ k : LatticeSite, 𝒮.cut (latDist (liftSite e.2)
      (latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) k))) := by
    by_contra h2
    push Not at h2
    refine h ?_
    simp only [h2, ite_false]
    exact tsum_zero
  obtain ⟨k, hk⟩ := h1
  have h3 := torusSiteDist_le_lat (n := m * L) _ _ (hcut _ hk)
  rwa [projTorus_lift, proj_period, projTorus_lift] at h3

/-- The observation reads its own block only. -/
lemma torusQ_block (hL : 6 ≤ L) {Y : TorusSite m} {x : TorusSite (m * L)}
    (h : torusQ smoothL5Profile1D L m Y x ≠ 0) : blockOfFine m L x = Y := by
  by_contra hne
  refine h ?_
  have h1 := torusQ_apply_eq hL m Y fun y => if y = x then (1 : ℝ) else 0
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  rw [h1]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [ite_eq_right]
  intro h2
  exact hne (by rw [← h2]; exact vac_blockOf_pt Y p)

/-- A cutoff that does not vanish bounds the angle. -/
lemma abs_le_of_angleCut {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {ξ : Fin d → ℝ} (h : StepModel.angleCut ρ ξ ≠ 0) (a : Fin d) :
    |ξ a| ≤ 2 * ρ := by
  have h1 : 0 < 2 - (∑ a, ξ a ^ 2) / ρ ^ 2 := by
    by_contra h2
    exact h (Real.smoothTransition.zero_of_nonpos (not_lt.mp h2))
  have h3 : ∑ a, ξ a ^ 2 < 2 * ρ ^ 2 := by
    have h4 : (∑ a, ξ a ^ 2) / ρ ^ 2 < 2 := by linarith
    rwa [div_lt_iff₀ (by positivity)] at h4
  have h5 := Finset.single_le_sum (f := fun a => ξ a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  exact abs_le_of_sq_le_sq (by nlinarith) (by linarith)

/-- The sites whose angles are cut off at a vertex. -/
def reachS (R : ℕ) (i : StepModel.VacIdx m L) : Finset (TorusSite (m * L)) :=
  Finset.univ.filter fun x => ∃ z, blockOfFine m L z = StepModel.vacAnchor m i ∧ torusSiteDist (m * L) z x ≤ 2 * R

/-- A vertex with its cutoffs is bounded, if the vertex is bounded where the cutoffs do not vanish. -/
lemma cutVertex_bdd {R : ℕ} {t b : ℝ} (hRt : 0 < R * t) (V : TorusConfig M m) (i : StepModel.VacIdx m L)
    (h : ∃ B : ℝ, ∀ Z, (∀ x ∈ reachS (L := L) m R i, ∀ a, |𝒮.angle m b V Z x a| ≤ 2 * (R * t)) →
      |𝒮.vertex m b V Z i| ≤ B) : ∃ B : ℝ, ∀ Z, |𝒮.cutVertex m R t b V i Z| ≤ B := by
  obtain ⟨B, hB⟩ := h
  refine ⟨max B 0, fun Z => ?_⟩
  change |(∏ x ∈ reachS (L := L) m R i, StepModel.angleCut (R * t) (𝒮.angle m b V Z x)) * 𝒮.vertex m b V Z i| ≤ _
  by_cases h0 : ∏ x ∈ reachS (L := L) m R i, StepModel.angleCut (R * t) (𝒮.angle m b V Z x) = 0
  · rw [h0, zero_mul, abs_zero]; exact le_max_right _ _
  · have h1 := hB Z fun x hx a => abs_le_of_angleCut hRt (Finset.prod_ne_zero_iff.mp h0 x hx) a
    have h2 : |∏ x ∈ reachS (L := L) m R i, StepModel.angleCut (R * t) (𝒮.angle m b V Z x)| ≤ 1 := by
      rw [Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun x _ => ?_
      unfold StepModel.angleCut
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans (h1.trans (le_max_left _ _))

lemma continuous_rho_apply {S : Type*} (x : S) : Continuous fun q : S → M.G => M.ρ (q x) :=
  M.ρ_continuous.comp (continuous_apply x)

lemma continuous_blockMean (Y : TorusSite m) : Continuous fun q : TorusConfig M (m * L) => 𝒮.blockMean m q Y := by
  unfold StepModel.blockMean blockMatrixMean readTorusBlock
  exact continuous_finsetSum _ fun p _ => (continuous_const_smul _).comp (continuous_rho_apply _)

/-- A sum of squares of bounded affine rows is bounded. -/
lemma abs_sq_sum_le {d : ℕ} {c B : ℝ} {x y : Fin d → ℝ} (hx : ∀ a, |x a| ≤ B) (N : ℝ) (hN : |N| ≤ c) :
    |N - ∑ a, (x a + y a) ^ 2| ≤ c + ∑ a, (B + |y a|) ^ 2 := by
  refine (abs_sub _ _).trans (add_le_add hN ?_)
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 : |x a + y a| ≤ B + |y a| := (abs_add_le _ _).trans (add_le_add (hx a) le_rfl)
  exact sq_le_sq.mpr (by rwa [abs_of_nonneg ((abs_nonneg _).trans h1)])

/-- **A vertex is bounded where its cutoffs do not vanish.** -/
theorem vertex_bdd (hL : 6 ≤ L) {R : ℕ} (hcut : ∀ d, 𝒮.cut d → d ≤ (2 * R : ℕ)) {b : ℝ}
    (hlist : ∃ B : ℝ, ∀ q, |listsAt 𝒮.T 𝒮.lists b 𝒮.listCut q| ≤ B) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdet : ∃ B : ℝ, ∀ ξ : Fin M.dim → ℝ, (∀ a, |ξ a| ≤ ρ) →
      |Real.log (dexpBasisMat 𝒮.T (∑ a, (ξ a : ℂ) • 𝒮.T a) 1).det| ≤ B)
    (V : TorusConfig M m) (i : StepModel.VacIdx m L) :
    ∃ B : ℝ, ∀ Z, (∀ x ∈ reachS (L := L) m R i, ∀ a, |𝒮.angle m b V Z x a| ≤ ρ) → |𝒮.vertex m b V Z i| ≤ B := by
  have hfro : Continuous fun X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => frobNormSq X := continuous_frobNormSq_vac
  have hrw : 0 ≤ StepModel.rowWeight := Real.sqrt_nonneg _
  rcases i with ((f | o) | E | (f | o) | x | x)
  · -- fine rows
    have hc : Continuous fun q : TorusConfig M (m * L) => frobNormSq (𝒮.resF m V q f) := by
      refine hfro.comp ?_
      unfold StepModel.resF StepModel.fineStack
      refine Continuous.matrix_mul ?_ continuous_const
      exact ((continuous_const_smul _).comp (continuous_finsetSum _ fun y _ =>
        (continuous_const_smul _).comp (continuous_rho_apply _))).sub continuous_const
    obtain ⟨N, hN⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    set c : ℝ := StepModel.rowWeight * ∑ y : TorusSite (m * L), |𝒮.kerX m f.2 y| * ρ with hcdef
    refine ⟨|b / 2| * (N + ∑ a, (c + |𝒮.affF m V f a|) ^ 2), fun Z hZ => ?_⟩
    change |b / 2 * (_ - ∑ a, (𝒮.linF m (𝒮.angle m b V Z) f a + 𝒮.affF m V f a) ^ 2)| ≤ _
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_sq_sum_le (fun a => ?_) _ (hN _ (Set.mem_univ _))) (abs_nonneg _)
    unfold StepModel.linF
    rw [abs_mul, abs_of_nonneg hrw]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)) hrw
    rw [abs_mul]
    by_cases hy : 𝒮.kerX m f.2 y = 0
    · rw [hy, abs_zero, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left (hZ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fineTurn m L f.1 f.2.2, rfl, ?_⟩) a)
        (abs_nonneg _)
      exact (vac_torusSiteDist_turn _ f.1 _ _).le.trans (kerX_dist 𝒮 m hcut hy)
  · -- observation rows
    have hc : Continuous fun U : M.G => frobNormSq ((((StepModel.rowWeight : ℝ) : ℂ) •
        (M.ρ (V (coarseTurn m o.1 o.2)) - M.ρ U) - 𝒮.wOf m (𝒮.coarseStack m V) o) *
          (M.ρ (V (coarseTurn m o.1 o.2)))ᴴ) := by
      refine hfro.comp (Continuous.matrix_mul ?_ continuous_const)
      exact ((continuous_const_smul _).comp (continuous_const.sub M.ρ_continuous)).sub continuous_const
    obtain ⟨N, hN⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    set c : ℝ := StepModel.rowWeight * ∑ x : TorusSite (m * L),
      |torusQ smoothL5Profile1D L m (coarseTurn m o.1 o.2) x| * ρ with hcdef
    refine ⟨|b / 2| * (N + ∑ a, (c + |𝒮.affO m V o a|) ^ 2), fun Z hZ => ?_⟩
    change |b / 2 * (_ - ∑ a, (StepModel.linO (M := M) (L := L) m (𝒮.angle m b V Z) o a + 𝒮.affO m V o a) ^ 2)| ≤ _
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_sq_sum_le (fun a => ?_) _ (hN _ (Set.mem_univ _))) (abs_nonneg _)
    unfold StepModel.linO
    rw [abs_neg, abs_mul, abs_of_nonneg hrw]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)) hrw
    rw [abs_mul]
    by_cases hx : torusQ smoothL5Profile1D L m (coarseTurn m o.1 o.2) x = 0
    · rw [hx, abs_zero, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left (hZ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, ?_, ?_⟩) a) (abs_nonneg _)
      · rw [torusQ_block m hL hx]; exact (vac_blockOf_corner _).symm
      · rw [torusSiteDist_self]; exact Nat.zero_le _
  · -- coarse rows
    have hc : Continuous fun p : TorusConfig M (m * L) × (TorusSite m → M.G) => b * frobInner (𝒮.coarseStack m V E)
        (∑ Y : TorusSite m, (𝒮.kerMc m Y E.2 : ℂ) • (((StepModel.rowWeight : ℝ) : ℂ) •
          (𝒮.blockMean m p.1 (coarseTurn m E.1 Y) - M.ρ (p.2 (coarseTurn m E.1 Y))))) := by
      have h1 : Continuous fun X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => frobInner (𝒮.coarseStack m V E) X :=
        (Extract.pairL (𝒮.coarseStack m V E)).continuous_of_finiteDimensional
      refine continuous_const.mul (h1.comp (continuous_finsetSum _ fun Y _ => (continuous_const_smul _).comp
        ((continuous_const_smul _).comp ?_)))
      exact ((continuous_blockMean 𝒮 m _).comp continuous_fst).sub ((continuous_rho_apply _).comp continuous_snd)
    obtain ⟨N, hN⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨N, fun Z _ => ?_⟩
    exact hN (𝒮.spin m b V Z, fun Y => 𝒮.spec.proj (𝒮.blockMean m (𝒮.spin m b V Z) Y)) (Set.mem_univ _)
  · exact ⟨|𝒮.vertex m b V 0 (.inr (.inr (.inl (.inl f))))|, fun Z _ => le_rfl⟩
  · exact ⟨|𝒮.vertex m b V 0 (.inr (.inr (.inl (.inr o))))|, fun Z _ => le_rfl⟩
  · obtain ⟨B, hB⟩ := hlist
    exact ⟨B, fun Z _ => hB _⟩
  · obtain ⟨B, hB⟩ := hdet
    refine ⟨B, fun Z hZ => ?_⟩
    change |-Real.log _| ≤ B
    rw [abs_neg]
    refine hB _ fun a => hZ x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl, ?_⟩) a
    rw [torusSiteDist_self]; exact Nat.zero_le _

end Bound

/-- The logarithm of the Haar density is bounded near zero. -/
lemma exists_haar_bound (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    ∃ ρ B : ℝ, 0 < ρ ∧ ∀ ξ : Fin M.dim → ℝ, (∀ a, |ξ a| ≤ ρ) →
      |Real.log (dexpBasisMat T (∑ a, (ξ a : ℂ) • T a) 1).det| ≤ B := by
  have hc : Continuous fun ξ : Fin M.dim → ℝ => (dexpBasisMat T (∑ a, (ξ a : ℂ) • T a) 1).det :=
    continuous_logHaar_arg M T
  have h0 : (dexpBasisMat T (∑ a, ((0 : Fin M.dim → ℝ) a : ℂ) • T a) 1).det = 1 := by
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero]
    exact dexpBasisMat_zero_det T
  have h1 : ContinuousAt (fun ξ : Fin M.dim → ℝ => Real.log (dexpBasisMat T (∑ a, (ξ a : ℂ) • T a) 1).det) 0 :=
    ContinuousAt.log hc.continuousAt (by rw [h0]; exact one_ne_zero)
  have h2 := h1.eventually (Metric.ball_mem_nhds _ one_pos)
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff_ball.mp h2
  refine ⟨ρ / 2, 1, half_pos hρ, fun ξ hξ => ?_⟩
  have h4 : ξ ∈ Metric.ball (0 : Fin M.dim → ℝ) ρ := by
    rw [mem_ball_zero_iff]
    exact ((pi_norm_le_iff_of_nonneg (by positivity)).mpr hξ).trans_lt (by linarith)
  have h5 := h3 ξ h4
  change dist _ (Real.log (dexpBasisMat T (∑ a, ((0 : Fin M.dim → ℝ) a : ℂ) • T a) 1).det) < 1 at h5
  rw [h0, Real.log_one, Real.dist_eq, sub_zero] at h5
  exact h5.le

/-- The lists with a bound for the path length are bounded functions. -/
lemma exists_listsAt_bound {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hT : IsLieFrame M T) {σ : ℝ} (hσ : 0 < σ) (P : CanonLists M σ) (b : ℝ) {R : ℕ} (hR : 1 ≤ R) :
    ∃ B : ℝ, ∀ q, |listsAt T P b (fun u => u ≤ R) q| ≤ B := by
  have hm : Extract.GoodMask M R fun _ u => u ≤ (R : ℝ) := Extract.goodMask_const (M := M) R
  have hc : ∀ {n : ℕ} (c : ColorList M n σ), 3 ≤ n → ∃ B : ℝ, ∀ q, |evalColor T c (fun u => u ≤ R) q| ≤ B :=
    fun c hn => by
      obtain ⟨C, -, h⟩ := Extract.exists_color_bounds hT hn hσ
      exact ⟨_, fun q => (h c 1 one_pos le_rfl R).2 _ hm q⟩
  have hq : ∀ c : FullQuadCoeffSpace σ, ∃ B : ℝ, ∀ q, |evalQuad T c (fun u => u ≤ R) q| ≤ B := fun c => by
    obtain ⟨C, -, h⟩ := Extract.exists_quad_bounds hT hσ
    exact ⟨_, fun q => (h c 1 one_pos le_rfl R hR).2 _ hm q⟩
  obtain ⟨B₁, h1⟩ := hc P.P4 (by norm_num)
  obtain ⟨B₂, h2⟩ := hq P.I2
  obtain ⟨B₃, h3⟩ := hc P.P5 (by norm_num)
  obtain ⟨B₄, h4⟩ := hc P.I3 (by norm_num)
  obtain ⟨B₅, h5⟩ := hc P.P6 (by norm_num)
  obtain ⟨B₆, h6⟩ := hc P.I4 (by norm_num)
  obtain ⟨B₇, h7⟩ := hq P.J2
  refine ⟨|b| * B₁ + B₂ + |b| * B₃ + B₄ + |b| * B₅ + B₆ + |b⁻¹| * B₇, fun q => ?_⟩
  have k : ∀ {c x B : ℝ}, |x| ≤ B → |c * x| ≤ |c| * B := fun h => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  unfold listsAt
  refine (abs_add_le _ _).trans (add_le_add ?_ (k (h7 q)))
  refine (abs_add_le _ _).trans (add_le_add ?_ (h6 q))
  refine (abs_add_le _ _).trans (add_le_add ?_ (k (h5 q)))
  refine (abs_add_le _ _).trans (add_le_add ?_ (h4 q))
  refine (abs_add_le _ _).trans (add_le_add ?_ (k (h3 q)))
  exact (abs_add_le _ _).trans (add_le_add (k (h1 q)) (h2 q))

/-- The largest angle that passes the cutoffs tends to zero. -/
lemma eventually_cut_small (γ P : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ H' : ℝ in atTop, 2 * ((levelRad (H' + γ) : ℝ) * terminalCutoff P (H' + γ)) ≤ ρ := by
  have h1 := eventually_polylog_mul_le (2 / ρ) 1 P (show (-(1 / 2 : ℝ)) < 0 by norm_num)
  have h2 : Tendsto (fun H' : ℝ => H' + γ) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [h2.eventually h1] with H' h3
  rw [pow_one, pow_one, Real.rpow_zero] at h3
  unfold terminalCutoff
  have h4 : 2 / ρ * ((levelRad (H' + γ) : ℝ) * Real.log (H' + γ) ^ P) * (H' + γ) ^ (-(1 / 2 : ℝ)) =
      2 * ((levelRad (H' + γ) : ℝ) * ((H' + γ) ^ (-(1 / 2 : ℝ)) * Real.log (H' + γ) ^ P)) / ρ := by ring
  rw [h4, div_le_one hρ] at h3
  exact h3

/-- For each configuration the vertices with their cutoffs are bounded in the field: a vertex reads the angles in the
region of its cutoffs only. -/
theorem letter_bdd (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) : VacRegime M hM T K d0 σ fun 𝒟 _ =>
      ∀ (m : ℕ) [NeZero m] (V : TorusConfig M m) (i : StepModel.VacIdx m 𝒟.L), ∃ B : ℝ, ∀ Z, |𝒟.cutV m V i Z| ≤ B := by
  obtain ⟨ρ₀, B₀, hρ₀, hhaar⟩ := exists_haar_bound M T
  refine VacRegime.of_frame 0 fun fr hfr B hB => ⟨0, 0, fun Cadm P _ hP ε _ => ?_⟩
  filter_upwards [nums_of_frame (σ := σ) hfr hB Cadm hP, eventually_cut_small (blockGamma M fr.L) P hρ₀] with
    H' hnum hsmall h b lists lists' al ka hD
  have hN := hnum h b lists lists' al ka hD
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka
  intro m _ V i
  change ∃ B : ℝ, ∀ Z, |𝒟.model.cutVertex m 𝒟.R 𝒟.t 𝒟.b V i Z| ≤ B
  have hTe : 𝒟.T = T := hfr.T_eq
  have hTf : IsLieFrame M 𝒟.model.T := by
    change IsLieFrame M 𝒟.T
    rw [hTe]; exact hT
  have hR := hN.one_le_R'.trans hN.R'_le
  have hRt : 0 < 𝒟.R * 𝒟.t := mul_pos (by exact_mod_cast hR) hN.t_pos
  have hsmall' : 2 * (𝒟.R * 𝒟.t) ≤ ρ₀ := hsmall
  refine cutVertex_bdd 𝒟.model m hRt V i (vertex_bdd 𝒟.model m (by have := hfr.L_16; exact le_trans (by norm_num) this)
    (R := 𝒟.R) (fun d hd => ?_) (exists_listsAt_bound hTf hσ _ _ hR) (by positivity)
    ⟨B₀, fun ξ hξ => ?_⟩ V i)
  · have h1 : d ≤ (kernelRange 𝒟.R : ℝ) := hd
    refine h1.trans ?_
    have h2 : kernelRange 𝒟.R ≤ 2 * 𝒟.R := (Nat.div_le_self _ _).trans (by omega)
    exact_mod_cast h2
  · have h1 := hhaar ξ fun a => (hξ a).trans hsmall'
    rw [← hTe] at h1
    exact h1

end PCMMassGap
