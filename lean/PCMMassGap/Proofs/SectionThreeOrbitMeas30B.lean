-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitCoef30B
import Mathlib

/-!
# Section 3, the canonical orbit: measurability of the vertices

Every vertex of the block step is a measurable function of the fluctuation. The nearest-point projection of the block mean
is measurable by assumption. For the group observation this is `smoothL5GroupObsSpec_proj_meas`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- All entries are measurable. -/
def MMeas {Ω : Type} [MeasurableSpace Ω] {N : ℕ} (F : Ω → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ i j, Measurable fun ω => F ω i j

namespace MMeas

variable {Ω : Type} [MeasurableSpace Ω] {N : ℕ} {F G : Ω → Matrix (Fin N) (Fin N) ℂ}

lemma const (A : Matrix (Fin N) (Fin N) ℂ) : MMeas fun _ : Ω => A := fun _ _ => measurable_const

lemma add (hF : MMeas F) (hG : MMeas G) : MMeas fun ω => F ω + G ω := fun i j => (hF i j).add (hG i j)

lemma sub (hF : MMeas F) (hG : MMeas G) : MMeas fun ω => F ω - G ω := fun i j => (hF i j).sub (hG i j)

lemma smul (c : ℂ) (hF : MMeas F) : MMeas fun ω => c • F ω := fun i j => (hF i j).const_mul c

lemma conjTranspose (hF : MMeas F) : MMeas fun ω => (F ω)ᴴ := fun i j =>
  Complex.continuous_conj.measurable.comp (hF j i)

lemma mul (hF : MMeas F) (hG : MMeas G) : MMeas fun ω => F ω * G ω := fun i j => by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (hF i k).mul (hG k j)

lemma sum {κ : Type} (S : Finset κ) {F : κ → Ω → Matrix (Fin N) (Fin N) ℂ} (h : ∀ k ∈ S, MMeas (F k)) :
    MMeas fun ω => ∑ k ∈ S, F k ω := fun i j => by
  simp only [Matrix.sum_apply]
  exact Finset.measurable_sum _ fun k hk => h k hk i j

lemma frobInner (hF : MMeas F) (hG : MMeas G) : Measurable fun ω => PCMMassGap.frobInner (F ω) (G ω) := by
  simp only [frobInner_eq_sum]
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact ((Complex.measurable_re.comp (hF j i)).mul (Complex.measurable_re.comp (hG j i))).add
    ((Complex.measurable_im.comp (hF j i)).mul (Complex.measurable_im.comp (hG j i)))

end MMeas

/-- Sums of a summable family of measurable functions are measurable. -/
lemma measurable_tsum_oc {Ω κ : Type} [MeasurableSpace Ω] [Countable κ] {f : κ → Ω → ℝ}
    (hf : ∀ k, Measurable (f k)) (hs : ∀ ω, Summable fun k => f k ω) : Measurable fun ω => ∑' k, f k ω := by
  refine measurable_of_tendsto_metrizable' (Filter.atTop : Filter (Finset κ))
    (f := fun S ω => ∑ k ∈ S, f k ω) (fun S => Finset.measurable_sum S fun k _ => hf k) ?_
  exact tendsto_pi_nhds.mpr fun ω => (hs ω).hasSum

section Group

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- The exponential map to the group is continuous. -/
lemma continuous_expG (hT : IsLieFrame M T) : Continuous (expG M T) := by
  have hemb : Topology.IsClosedEmbedding M.ρ := M.ρ_continuous.isClosedEmbedding M.ρ_faithful
  refine hemb.isInducing.continuous_iff.mpr ?_
  have h1 : M.ρ ∘ expG M T = expMat T := funext fun y => hT.rho_expG_eq y
  rw [h1]
  let _ := Matrix.linftyOpNormedRing (n := Fin M.repDim) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin M.repDim) (R := ℝ) (α := ℂ)
  exact (contDiff_expMat T).continuous

lemma mmeas_rho {Ω : Type} [MeasurableSpace Ω] {q : Ω → M.G} (hq : Measurable q) :
    MMeas fun ω => M.ρ (q ω) := fun i j =>
  ((M.ρ_continuous.matrix_elem i j).measurable).comp hq

lemma continuous_logHaar_arg (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Continuous fun x : Fin M.dim → ℝ => (dexpBasisMat T (lieElt T x) 1).det := by
  let _ := Matrix.linftyOpNormedRing (n := Fin M.dim) (α := ℝ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin M.dim) (R := ℝ) (α := ℝ)
  exact (contDiff_det.comp ((contDiff_dexpSeries M.dim).comp (contDiff_adBasisMat M T))).continuous

/-- Relative coordinates are bounded by the size of the representation. -/
lemma relCoord_bdd (hT : IsLieFrame M T) (q : LatticeSite → M.G) (x : LatticeSite) (a : Fin M.dim) :
    |relCoord M T q x a| ≤ 2 * (M.repDim : ℝ) + 2 := by
  unfold relCoord
  set W := M.ρ (q x) * (M.ρ (q (0, 0)))ᴴ with hW
  have hWn : frobNormSq W = M.repDim := by
    have h1 : W = M.ρ (q x * (q (0, 0))⁻¹) := by
      rw [map_mul, hW]
      congr 1
      have h2 : (M.ρ (q (0, 0)))ᴴ * M.ρ (q (0, 0)) = 1 := M.ρ_unitary _
      have h3 : M.ρ (q (0, 0)) * M.ρ (q (0, 0))⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      calc (M.ρ (q (0, 0)))ᴴ = (M.ρ (q (0, 0)))ᴴ * (M.ρ (q (0, 0)) * M.ρ (q (0, 0))⁻¹) := by rw [h3, mul_one]
        _ = _ := by rw [← mul_assoc, h2, one_mul]
    rw [h1]; exact frobNormSq_rho_eq_repDim M _
  have hone : frobNormSq (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) = M.repDim := by
    rw [← map_one M.ρ]; exact frobNormSq_rho_eq_repDim M _
  have h2 : frobNormSq (W - 1) ≤ 4 * M.repDim := by
    have h3 := frobNormSq_add_le_oc W (-1)
    rw [frobNormSq_neg_oc, hWn, hone, ← sub_eq_add_neg] at h3
    linarith
  -- a coordinate is at most the norm
  have h4 : 0 ≤ frobNormSq ((W - 1) - ((frobInner (T a) (W - 1) : ℝ) : ℂ) • T a) := frobNormSq_nonneg_oc _
  rw [frobNormSq_sub_oc, frobInner_smul_left_oc] at h4
  have h5 : frobNormSq (((frobInner (T a) (W - 1) : ℝ) : ℂ) • T a) = frobInner (T a) (W - 1) ^ 2 := by
    change frobInner _ _ = _
    rw [frobInner_smul_left_oc, frobInner_smul_right_oc, hT.orth]; simp; ring
  rw [h5] at h4
  set c := frobInner (T a) (W - 1)
  have h6 : c ^ 2 ≤ 4 * M.repDim := by nlinarith
  have h7 : (0 : ℝ) ≤ M.repDim := Nat.cast_nonneg _
  exact abs_le_of_sq_le_sq (by nlinarith) (by linarith)

end Group

section Lists

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {Ω : Type} [MeasurableSpace Ω]
  {q : Ω → LatticeSite → M.G}

lemma measurable_relCoord (hq : ∀ x, Measurable fun ω => q ω x) (x : LatticeSite) (a : Fin M.dim) :
    Measurable fun ω => relCoord M T (q ω) x a := by
  unfold relCoord
  exact (MMeas.const (T a)).frobInner (((mmeas_rho (hq x)).mul (mmeas_rho (hq (0, 0))).conjTranspose).sub
    (MMeas.const 1))

lemma measurable_evalColor (hT : IsLieFrame M T) (hq : ∀ x, Measurable fun ω => q ω x) {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ}
    (c : ColorList M n σ) : Measurable fun ω => evalColor T c (fun _ => True) (q ω) := by
  unfold evalColor
  simp only [ite_true]
  have hs : Summable fun p => |c.coeff p| := summable_of_sum_le (fun _ => abs_nonneg _) (colorList_sum_le hσ c)
  refine measurable_tsum_oc (fun p => (Finset.measurable_prod _ fun i _ =>
    measurable_relCoord hq (p.2 i) (p.1 i)).const_mul _) fun ω => ?_
  refine Summable.of_norm_bounded (hs.mul_right ((2 * (M.repDim : ℝ) + 2) ^ n)) fun p => ?_
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc _ ≤ ∏ _i : Fin n, (2 * (M.repDim : ℝ) + 2) := by
        gcongr with i _
        exact relCoord_bdd hT _ _ _
    _ = _ := by simp

lemma measurable_quadPacket (hq : ∀ x, Measurable fun ω => q ω x) (p : LatticeSite × LatticeSite) :
    Measurable fun ω => quadPacket M T (q ω) p := by
  unfold quadPacket compS
  refine ((Finset.measurable_sum _ fun g _ => Finset.measurable_sum _ fun a _ =>
    (measurable_relCoord hq _ a).mul (measurable_relCoord hq _ a)).const_mul _).sub (Measurable.const_mul ?_ _)
  exact (Finset.measurable_sum _ fun e _ => Finset.measurable_sum _ fun a _ =>
    (measurable_relCoord hq e a).pow_const 2).const_mul _

lemma quadList_sum_le {σ : ℝ} (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) (S : Finset (LatticeSite × LatticeSite)) :
    ∑ p ∈ S, |c.coeff p| * (1 + |((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ)|) ≤ weightedL1Norm c := by
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) (wl1_sum_le (fun p => (quadPacketWeight_pos σ p).le) c S)
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  unfold quadPacketWeight
  have h1 : (0 : ℝ) ≤ ((|p.1.1| + |p.1.2| + |p.2.1| + |p.2.2| : ℤ) : ℝ) := by exact_mod_cast by positivity
  refine add_le_add (one_le_pathWeight hσ (by linarith)) ?_
  have e : |((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ)| = (|(p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ)| : ℝ) := by
    push_cast; rfl
  rw [e]
  exact le_mul_of_one_le_right (by exact_mod_cast abs_nonneg _) (one_le_pathWeight hσ (by norm_num))

/-- Packets are bounded, with the affine trace as a factor. -/
lemma quadPacket_bdd (hT : IsLieFrame M T) : ∃ B : ℝ, ∀ (q : LatticeSite → M.G) (p : LatticeSite × LatticeSite),
    |quadPacket M T q p| ≤ B * (1 + |((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ)|) := by
  set b : ℝ := 2 * (M.repDim : ℝ) + 2 with hb
  have hb0 : 0 ≤ b := by positivity
  have hr := fun q x a => relCoord_bdd hT q x a
  refine ⟨M.dim * b ^ 2 + unitSteps2D.card * (M.dim * b ^ 2), fun q p => ?_⟩
  set κ : ℝ := ((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ) with hκ
  have h1 : |(1 / 8 : ℝ) * ∑ g : Fin 8, ∑ a, relCoord M T q (squareSym g p.1) a *
      relCoord M T q (squareSym g p.2) a| ≤ M.dim * b ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    have h2 : |∑ g : Fin 8, ∑ a, relCoord M T q (squareSym g p.1) a * relCoord M T q (squareSym g p.2) a| ≤
        8 * (M.dim * b ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _g : Fin 8, (M.dim * b ^ 2 : ℝ) := Finset.sum_le_sum fun g _ => by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc _ ≤ ∑ _a : Fin M.dim, b ^ 2 := Finset.sum_le_sum fun a _ => by
                  rw [abs_mul, sq]; exact mul_le_mul (hr _ _ _) (hr _ _ _) (abs_nonneg _) hb0
              _ = _ := by simp
        _ = _ := by simp
    linarith
  have h2 : |compS M T q| ≤ unitSteps2D.card * (M.dim * b ^ 2) := by
    unfold compS
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have h3 : |∑ e ∈ unitSteps2D, ∑ a, relCoord M T q e a ^ 2| ≤ unitSteps2D.card * (M.dim * b ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _e ∈ unitSteps2D, (M.dim * b ^ 2 : ℝ) := Finset.sum_le_sum fun e _ => by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc _ ≤ ∑ _a : Fin M.dim, b ^ 2 := Finset.sum_le_sum fun a _ => by
                  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hr _ _ _) 2
              _ = _ := by simp
        _ = _ := by simp
    have := abs_nonneg (∑ e ∈ unitSteps2D, ∑ a, relCoord M T q e a ^ 2)
    linarith
  unfold quadPacket
  refine (abs_sub _ _).trans ?_
  refine (add_le_add h1 (le_of_eq (abs_mul _ _))).trans ?_
  have h3 : (0 : ℝ) ≤ M.dim * b ^ 2 := by positivity
  have h4 : (0 : ℝ) ≤ unitSteps2D.card * (M.dim * b ^ 2) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h2 (abs_nonneg κ)
  nlinarith [abs_nonneg κ, mul_nonneg h3 (abs_nonneg κ)]

lemma measurable_evalQuad (hT : IsLieFrame M T) (hq : ∀ x, Measurable fun ω => q ω x) {σ : ℝ} (hσ : 0 ≤ σ)
    (c : FullQuadCoeffSpace σ) : Measurable fun ω => evalQuad T c (fun _ => True) (q ω) := by
  unfold evalQuad
  simp only [ite_true]
  have hs : Summable fun p : LatticeSite × LatticeSite =>
      |c.coeff p| * (1 + |((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ)|) :=
    summable_of_sum_le (fun p => by positivity) (quadList_sum_le hσ c)
  obtain ⟨B, hB⟩ := quadPacket_bdd (M := M) (T := T) hT
  refine measurable_tsum_oc (fun p => (measurable_quadPacket hq p).const_mul _) fun ω => ?_
  refine Summable.of_norm_bounded (hs.mul_right B) fun p => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc _ ≤ |c.coeff p| * (B * (1 + |((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ)|)) :=
        mul_le_mul_of_nonneg_left (hB _ p) (abs_nonneg _)
    _ = _ := by ring

lemma measurable_listsAt (hT : IsLieFrame M T) (hq : ∀ x, Measurable fun ω => q ω x) {σ : ℝ} (hσ : 0 ≤ σ)
    (l : CanonLists M σ) (b : ℝ) : Measurable fun ω => listsAt T l b (fun _ => True) (q ω) := by
  unfold listsAt
  exact ((((((measurable_evalColor hT hq hσ l.P4).const_mul b).add (measurable_evalQuad hT hq hσ l.I2)).add
    ((measurable_evalColor hT hq hσ l.P5).const_mul b)).add (measurable_evalColor hT hq hσ l.I3)).add
    ((measurable_evalColor hT hq hσ l.P6).const_mul b)).add (measurable_evalColor hT hq hσ l.I4) |>.add
    ((measurable_evalQuad hT hq hσ l.J2).const_mul b⁻¹)

end Lists

section Vertices

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} (h : ℕ) {σ : ℝ}
  (l : CanonLists M σ) (m : ℕ) [NeZero m]

open StepModel in
/-- **Every vertex is measurable in the fluctuation.** -/
theorem measurable_vertex (hT : IsLieFrame M T) (hσ : 0 ≤ σ)
    (hproj : Measurable fun cfg : (Fin L × Fin L) → M.G => spec.proj (blockMatrixMean M spec cfg))
    (b : ℝ) (V : TorusConfig M m) (i : VacIdx m L) :
    Measurable fun Z => (fullModel T fam spec h l).vertex m b V Z i := by
  set 𝒮 := fullModel T fam spec h l with h𝒮
  have hTT : 𝒮.T = T := rfl
  have hang : ∀ (x : TorusSite (m * L)) (a : Fin M.dim), Measurable fun Z => 𝒮.angle m b V Z x a := fun x a => by
    unfold StepModel.angle
    refine measurable_const.add (Measurable.const_mul ?_ _)
    exact (measurable_pi_apply (x, a)).comp (PiLp.continuous_ofLp 2 _).measurable
  have hspin : ∀ x, Measurable fun Z => 𝒮.spin m b V Z x := fun x => by
    unfold StepModel.spin
    refine Measurable.mul_const ?_ _
    exact (continuous_expG hT).measurable.comp (Measurable.of_eval fun a => hang x a)
  have hρ : ∀ x, MMeas fun Z => M.ρ (𝒮.spin m b V Z x) := fun x => mmeas_rho (hspin x)
  have hfine : ∀ f, MMeas fun Z => 𝒮.fineStack m (𝒮.spin m b V Z) f := fun f => by
    unfold StepModel.fineStack
    exact (MMeas.sum _ fun y _ => (hρ _).smul _).smul _
  have hmean : ∀ Y, MMeas fun Z => 𝒮.blockMean m (𝒮.spin m b V Z) Y := fun Y => by
    unfold StepModel.blockMean blockMatrixMean readTorusBlock
    exact MMeas.sum _ fun p _ => (hρ _).smul _
  have hpr : ∀ Y, MMeas fun Z => M.ρ (𝒮.spec.proj (𝒮.blockMean m (𝒮.spin m b V Z) Y)) := fun Y => by
    refine mmeas_rho ?_
    exact hproj.comp (Measurable.of_eval fun p => hspin _)
  have hresF : ∀ f, MMeas fun Z => 𝒮.resF m V (𝒮.spin m b V Z) f := fun f => by
    unfold StepModel.resF
    exact ((hfine f).sub (MMeas.const _)).mul (MMeas.const _)
  have hresO : ∀ o, MMeas fun Z => 𝒮.resO m V (𝒮.spin m b V Z) o := fun o => by
    unfold StepModel.resO
    exact ((((MMeas.const _).sub (hpr _)).smul _).sub (MMeas.const _)).mul (MMeas.const _)
  have hlinF : ∀ f a, Measurable fun Z => 𝒮.linF m (𝒮.angle m b V Z) f a := fun f a => by
    unfold StepModel.linF
    exact (Finset.measurable_sum _ fun y _ => (hang _ a).const_mul _).const_mul _
  have hlinO : ∀ o a, Measurable fun Z => linO (M := M) (L := L) m (𝒮.angle m b V Z) o a := fun o a => by
    unfold StepModel.linO
    exact ((Finset.measurable_sum _ fun y _ => (hang _ a).const_mul _).const_mul _).neg
  match i with
  | .inl (.inl f) =>
    exact (((hresF f).frobInner (hresF f)).sub (Finset.measurable_sum _ fun a _ =>
      ((hlinF f a).add_const _).pow_const 2)).const_mul _
  | .inl (.inr o) =>
    exact (((hresO o).frobInner (hresO o)).sub (Finset.measurable_sum _ fun a _ =>
      ((hlinO o a).add_const _).pow_const 2)).const_mul _
  | .inr (.inl E) =>
    refine (MMeas.frobInner (MMeas.const _) (MMeas.sum _ fun Y _ => MMeas.smul _ (MMeas.smul _ ?_))).const_mul _
    unfold StepModel.projError
    exact (hmean _).sub (hpr _)
  | .inr (.inr (.inl (.inl f))) => exact measurable_const
  | .inr (.inr (.inl (.inr o))) => exact measurable_const
  | .inr (.inr (.inr (.inl x))) =>
    exact measurable_listsAt hT (fun y => hspin _) hσ l b
  | .inr (.inr (.inr (.inr x))) =>
    refine (Real.measurable_log.comp ?_).neg
    exact (continuous_logHaar_arg M T).measurable.comp (Measurable.of_eval fun a => hang x a)

lemma measurable_anchorAt (hT : IsLieFrame M T) (hσ : 0 ≤ σ)
    (hproj : Measurable fun cfg : (Fin L × Fin L) → M.G => spec.proj (blockMatrixMean M spec cfg))
    (b : ℝ) (V : TorusConfig M m) (O : TorusSite m) :
    Measurable fun Z => anchorAt m (fullModel T fam spec h l) b V Z O := by
  unfold anchorAt
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs
  · exact measurable_vertex h l m hT hσ hproj b V i
  · exact measurable_const

end Vertices

end PCMMassGap
