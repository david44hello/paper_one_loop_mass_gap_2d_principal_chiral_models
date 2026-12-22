-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactMeas30B
import Mathlib

/-!
# Section 3, the gas of one step: measurability of the letter values and of the core factor
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

section Vals

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m] {Ω : Type*} [MeasurableSpace Ω]
  {V : Ω → TorusConfig M m} (hV : ∀ Y, Measurable fun ω => V ω Y) {q : Ω → TorusConfig M (m * 𝒟.L)}
  (hq : ∀ x, Measurable fun ω => q ω x) (hM : exa_MeasHyp 𝒟 m)

/-! ### 1. Lattice functionals -/

section Lattice

variable {Q : Ω → LatticeSite → M.G} (hQ : ∀ z, Measurable fun ω => Q ω z)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
include hQ

lemma exa_m_relCoord (z : LatticeSite) (a : Fin M.dim) : Measurable fun ω => relCoord M T (Q ω) z a :=
  (exa_MM.const (T a)).frobInner
    (((exa_mm_rho (hQ z)).mul (exa_mm_rho (hQ (0, 0))).conjTranspose).sub (exa_MM.const 1))

lemma exa_m_compS : Measurable fun ω => compS M T (Q ω) :=
  (Finset.measurable_sum _ fun e _ => Finset.measurable_sum _ fun a _ =>
    (exa_m_relCoord hQ T e a).pow_const 2).const_mul _

lemma exa_m_goodOn (t : ℝ) (X : Finset LatticeSite) : MeasurableSet {ω | GoodOn M t X (Q ω)} :=
  (measurable_pi_iff.2 hQ) (measurableSet_goodOn t X)

lemma exa_m_latCut (t : ℝ) (X : Finset LatticeSite) : Measurable fun ω => latCut M t X (Q ω) := by
  unfold latCut chordCut latBondChord
  refine Finset.measurable_prod _ fun e _ => exa_smooth_meas.comp ?_
  exact (measurable_const.sub (((measurable_chordDist_cov M (hQ _) (hQ _)).pow_const 2).div_const _)).div_const _

lemma exa_m_evalColor {n : ℕ} {σ : ℝ} (c : ColorList M n σ) {mask : Ω → ℝ → Prop}
    (hm : ∀ r, MeasurableSet {ω | mask ω r}) : Measurable fun ω => evalColor T c (mask ω) (Q ω) := by
  unfold evalColor
  refine Measurable.tsum fun p => Measurable.const_mul ?_ _
  exact Measurable.ite (hm _) (Finset.measurable_prod _ fun i _ => exa_m_relCoord hQ T _ _) measurable_const

lemma exa_m_evalQuad {σ : ℝ} (c : FullQuadCoeffSpace σ) {mask : Ω → ℝ → Prop}
    (hm : ∀ r, MeasurableSet {ω | mask ω r}) : Measurable fun ω => evalQuad T c (mask ω) (Q ω) := by
  unfold evalQuad quadPacket
  refine Measurable.tsum fun p => Measurable.const_mul ?_ _
  refine Measurable.ite (hm _) ?_ measurable_const
  exact ((Finset.measurable_sum _ fun g _ => Finset.measurable_sum _ fun a _ =>
    (exa_m_relCoord hQ T _ _).mul (exa_m_relCoord hQ T _ _)).const_mul _).sub ((exa_m_compS hQ T).const_mul _)

lemma exa_m_listsAt {σ : ℝ} (P : CanonLists M σ) (b : ℝ) {mask : Ω → ℝ → Prop}
    (hm : ∀ r, MeasurableSet {ω | mask ω r}) : Measurable fun ω => listsAt T P b (mask ω) (Q ω) := by
  unfold listsAt
  exact ((((((((exa_m_evalColor hQ T _ hm).const_mul _).add (exa_m_evalQuad hQ T _ hm))).add
    ((exa_m_evalColor hQ T _ hm).const_mul _)).add (exa_m_evalColor hQ T _ hm)).add
    ((exa_m_evalColor hQ T _ hm).const_mul _)).add (exa_m_evalColor hQ T _ hm)).add
    ((exa_m_evalQuad hQ T _ hm).const_mul _)

lemma exa_m_ballMask (t : ℝ) (R : ℕ) (r : ℝ) : MeasurableSet {ω | ballMask M t R (Q ω) r} := by
  unfold ballMask
  by_cases hr : r ≤ R
  · simp only [hr, true_and]; exact exa_m_goodOn hQ t _
  · simp only [hr, false_and, Set.setOf_false]; exact MeasurableSet.empty

end Lattice

include hq in
lemma exa_m_anch (x : TorusSite (m * 𝒟.L)) (z : LatticeSite) : Measurable fun ω => anchoredCfg (q ω) x z := hq _

/-! ### 2. Vertices, tails, gates -/

section Vertex

variable {ξ μ : Ω → TorusSite (m * 𝒟.L) → Fin M.dim → ℝ} (hξ : ∀ x a, Measurable fun ω => ξ ω x a)
  (hμ : ∀ x a, Measurable fun ω => μ ω x a)

include hV hq hM in
lemma exa_m_uTerm (E : CoarseRow m) :
    Measurable fun ω => 𝒟.b * frobInner (𝒟.model.coarseStack m (V ω) E) (∑ Y : TorusSite m,
      (𝒟.model.kerMc m Y E.2 : ℂ) • (((StepModel.rowWeight : ℝ) : ℂ) • 𝒟.model.projError m (q ω) (coarseTurn m E.1 Y))) :=
  ((exa_m_coarseStack hV E).frobInner
    (exa_MM.sum _ fun Y _ => ((exa_m_projError hq hM _).smul _).smul _)).const_mul _

include hV hq hM hξ hμ in
lemma exa_m_vertexAt (i : StepModel.VacIdx m 𝒟.L) :
    Measurable fun ω => 𝒟.vertexAt m (V ω) (μ ω) (ξ ω) (q ω) i := by
  have hl : ∀ {ξ : Ω → TorusSite (m * 𝒟.L) → Fin M.dim → ℝ}, (∀ x a, Measurable fun ω => ξ ω x a) →
      ∀ (i : GasData.Row m 𝒟.L), Measurable fun ω => ∑ a, (𝒟.linRow m (ξ ω) i a + 𝒟.affRow m (V ω) i a) ^ 2 :=
    fun hξ i => Finset.measurable_sum _ fun a _ => ((exa_m_linRow hξ i a).add (exa_m_affRow hV hM i a)).pow_const 2
  rcases i with ((f | o) | E | (f | o) | x | x)
  · exact ((exa_m_resF hV hq f).frobNormSq.sub (hl hξ (.inl f))).const_mul _
  · exact ((exa_m_resO hV hq hM o).frobNormSq.sub (hl hξ (.inr o))).const_mul _
  · exact exa_m_uTerm hV hq hM E
  · exact (hl hμ (.inl f)).const_mul _
  · exact (hl hμ (.inr o)).const_mul _
  · exact exa_m_listsAt (fun z => exa_m_anch hq x z) _ _ _ (mask := fun _ => 𝒟.model.listCut)
      fun r => MeasurableSet.const _
  · refine (Real.measurable_log.comp (exa_det_meas (exa_dexp_meas fun i j => ?_))).neg
    unfold adBasisMat
    refine (exa_MM.const _).frobInner (F := fun _ => 𝒟.T i) ?_
    have hX : exa_MM fun ω => ∑ a, (ξ ω x a : ℂ) • 𝒟.T a :=
      exa_MM.sum _ fun a _ => (exa_MM.const (𝒟.T a)).smul' (hξ x a)
    unfold matAd
    exact (hX.mul (exa_MM.const _)).sub ((exa_MM.const _).mul hX)

include hV hq hM in
lemma exa_m_defectAt (τ : ℝ) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (E : CoarseRow m) :
    Measurable fun ω => 𝒟.defectAt m τ (V ω) (q ω) tag E :=
  ((((exa_m_rowC hV _ τ E).add (exa_m_rowU hV hq hM τ tag E)).add (exa_m_rowN hV τ E)).const_mul _).sub
    (exa_m_uTerm hV hq hM E)

lemma exa_m_pairPart {n n' : ℕ} [NeZero n] (k₁ k₂ : TorusSite n → ℝ) (site : TorusSite n → TorusSite n')
    {A : Ω → TorusSite n → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hA : ∀ y, exa_MM fun ω => A ω y)
    (J : Finset (TorusSite n')) : Measurable fun ω => GasData.pairPart k₁ k₂ site (A ω) J := by
  unfold GasData.pairPart
  refine Finset.measurable_sum _ fun y _ => Finset.measurable_sum _ fun z _ => ?_
  split_ifs
  · exact ((hA y).frobInner (hA z)).const_mul _
  · exact measurable_const

include hq in
lemma exa_m_inTailAt (Pt : Finset (Seed m 𝒟.L)) (f : FineRow m 𝒟.L) (J : Finset (TorusSite (m * 𝒟.L)))
    (far : Bool) : Measurable fun ω => 𝒟.inTailAt m Pt (q ω) f J far := by
  unfold GasData.inTailAt
  refine Measurable.ite ?_ ((exa_m_pairPart _ _ _ (fun y => exa_mm_rho (hq _)) J).const_mul _) measurable_const
  have h := exa_m_fineMask hq 𝒟.t f
  by_cases h1 : 2 ≤ (f.2.1 : ℕ)
  · by_cases h2 : ∃ e, 𝒟.inSeed m Pt e ∧ SeedWithin m 𝒟.L 𝒟.R {fineTurn m 𝒟.L f.1 f.2.2} (.inl e)
    · simp only [h1, h2, true_and, true_implies]; exact h
    · simp only [h1, h2, true_and, false_implies, Set.setOf_true]; exact MeasurableSet.univ
  · simp only [h1, false_and, Set.setOf_false]; exact MeasurableSet.empty

include hV in
lemma exa_m_outTailAt (τ : ℝ) (E : CoarseRow m) (J : Finset (TorusSite m)) (far : Bool) :
    Measurable fun ω => 𝒟.outTailAt m τ (V ω) E J far := by
  unfold GasData.outTailAt
  refine Measurable.ite ?_ ((exa_m_pairPart _ _ _ (fun y => exa_mm_rho (hV _)) J).const_mul _) measurable_const
  have h := exa_m_coarseMask (𝒟 := 𝒟) hV τ E
  by_cases h1 : 2 ≤ (E.2.1 : ℕ)
  · simp only [h1, true_and]; exact h
  · simp only [h1, false_and, Set.setOf_false]; exact MeasurableSet.empty

include hq in
lemma exa_m_latGate (Pt : Finset (Seed m 𝒟.L)) (x : TorusSite (m * 𝒟.L)) (X : Finset LatticeSite) :
    Measurable fun ω => 𝒟.latGate m Pt (q ω) x X := by
  unfold GasData.latGate
  split_ifs
  · exact Measurable.ite (exa_m_goodOn (fun z => exa_m_anch hq x z) _ _) measurable_const measurable_const
  · exact exa_m_latCut (fun z => exa_m_anch hq x z) _ _

include hq in
lemma exa_m_torGate (Pt : Finset (Seed m 𝒟.L)) (X : Finset (TorusSite (m * 𝒟.L))) :
    Measurable fun ω => 𝒟.torGate m Pt (q ω) X := by
  unfold GasData.torGate
  split_ifs
  · refine Measurable.ite ?_ measurable_const measurable_const
    unfold GoodOnTorus
    rw [show {ω | ∀ e : TorusBond (m * 𝒟.L), bondEnd1 e ∈ X → bondEnd2 e ∈ X →
        torusBondChord M (m * 𝒟.L) (q ω) e ≤ 𝒟.t} = ⋂ e : TorusBond (m * 𝒟.L), ⋂ (_ : bondEnd1 e ∈ X),
        ⋂ (_ : bondEnd2 e ∈ X), {ω | torusBondChord M (m * 𝒟.L) (q ω) e ≤ 𝒟.t} by ext; simp]
    exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (exa_m_chord hq e) measurable_const
  · unfold torCut chordCut
    refine Finset.measurable_prod _ fun e _ => exa_smooth_meas.comp ?_
    exact (measurable_const.sub (((exa_m_chord hq e).pow_const 2).div_const _)).div_const _

lemma exa_m_obsProf {r : Ω → ℝ} (hr : Measurable r) (W t : ℝ) : Measurable fun ω => obsProf W t (r ω) :=
  exa_smooth_meas.comp ((measurable_const.sub ((hr.pow_const 2).div_const _)).div_const _)

lemma exa_m_edgeProf {r : Ω → ℝ} (hr : Measurable r) (t : ℝ) : Measurable fun ω => edgeProf t (r ω) :=
  exa_smooth_meas.comp ((measurable_const.sub ((hr.pow_const 2).div_const _)).div_const _)

include hV hq hM in
lemma exa_m_freeNoise (Y : TorusSite m) : Measurable fun ω => 𝒟.freeNoise m (V ω) (q ω) Y := by
  unfold GasData.freeNoise
  refine Measurable.ite (exa_m_tube hq Y) ?_ measurable_const
  exact (exa_smooth_meas.comp ((measurable_const.sub
    ((exa_m_projError hq hM Y).frobNormSq.div_const _)).div_const _)).mul
    (exa_m_obsProf (measurable_chordDist_cov M (hV Y) (exa_m_proj hq hM Y)) _ _)

end Vertex

/-! ### 3. Letters and core -/

variable {u : Ω → TorusConfig M (m * 𝒟.L)} (hu : ∀ x, Measurable fun ω => u ω x)
  {Z : Ω → GasData.Field M m 𝒟.L} (hZ : ∀ p, Measurable fun ω => Z ω p) (Pt : Finset (Seed m 𝒟.L))

include hV hM hu hZ in
/-- **Letters are measurable.** -/
theorem exa_m_atomVal (τ : ℝ) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (α : Atom m 𝒟.L) :
    Measurable fun ω => 𝒟.atomVal m τ Pt (V ω) (u ω) tag (Z ω) α := by
  have hq := fun x => exa_m_spins hV hM hu hZ Pt x
  have hξ := fun x a => exa_m_ang hV hM hu hZ Pt x a
  have hμ := fun x a => exa_m_mean hV hM hu Pt x a
  have hs := fun i a => exa_m_statRow hV hM hu Pt i a
  have hanch := fun x z => exa_m_anch hq x z
  have hatt : ∀ B, Measurable fun ω => 𝒟.attach m Pt (𝒟.ang m Pt (V ω) (u ω) (Z ω)) B := fun B => exa_m_cutOn hξ _
  have hexp : ∀ {f : Ω → ℝ}, Measurable f → Measurable fun ω => Real.exp (f ω) - 1 := fun hf => hf.exp.sub_const 1
  cases α with
  | seed s => exact measurable_const
  | vac i => exact hexp ((exa_m_cutOn hξ _).mul (exa_m_vertexAt hV hq hM hξ hμ i)).neg
  | defect E => exact hexp ((exa_m_cutOn hξ _).mul (exa_m_defectAt hV hq hM τ tag E)).neg
  | inTail f J far => exact (hatt _).mul (hexp (exa_m_inTailAt hq Pt f J far).neg)
  | outTail E J far => exact hexp (exa_m_outTailAt hV τ E J far)
  | theta x =>
    exact (hatt _).mul (hexp ((exa_m_latGate hq Pt x _).mul ((exa_m_compS (hanch x) 𝒟.T).const_mul _)).neg)
  | oldB x X k =>
    refine (hatt _).mul (hexp (Measurable.neg ?_))
    split_ifs
    · exact (exa_m_latGate hq Pt x _).mul ((hM.err _ _).comp (measurable_pi_iff.2 (hanch x)))
    · exact measurable_const
  | oldW x X =>
    exact (hatt _).mul (hexp ((exa_m_torGate hq Pt X).mul
      (Measurable.tsum fun k => (hM.errW x X k).comp (measurable_pi_iff.2 hq))).neg)
  | lin x =>
    have h1 : ∀ a, Measurable fun ω => Z ω (x, a) *
        if x ∈ 𝒟.hole m Pt then 0 else 𝒟.gradRow m (𝒟.statRow m Pt (V ω) (u ω)) x a := by
      intro a
      split_ifs
      · exact (hZ _).mul measurable_const
      · exact (hZ _).mul (exa_m_gradRow hs x a)
    have h2 : Measurable fun ω => ∑ a, Z ω (x, a) *
        if x ∈ 𝒟.hole m Pt then 0 else 𝒟.gradRow m (𝒟.statRow m Pt (V ω) (u ω)) x a :=
      Finset.measurable_sum _ fun a _ => h1 a
    exact hexp (h2.const_mul (Real.sqrt 𝒟.b)).neg
  | quad J =>
    have h1 : ∀ x y, Measurable fun ω => ∑ a, Z ω (x, a) * Z ω (y, a) := fun x y =>
      Finset.measurable_sum _ fun a _ => (hZ (x, a)).mul (hZ (y, a))
    have h2 : Measurable fun ω => ∑ x, ∑ y, moeb (fun I => 𝒟.ratioMat m Pt I x y) J * ∑ a, Z ω (x, a) * Z ω (y, a) :=
      Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ => (h1 x y).const_mul _
    have h3 : Measurable fun ω => 𝒟.quadAt m Pt (Z ω) J := h2.const_mul (1 / 2)
    exact hexp h3
  | det J => exact measurable_const
  | edge e => exact (exa_m_edgeProf (exa_m_chord hq e) _).sub_const 1
  | noise Y => exact (exa_m_freeNoise hV hq hM Y).sub_const 1
  | chart x => exact (exa_m_angleCut (hξ x)).sub_const 1
  | covB x X D k g =>
    refine (hatt _).mul ?_
    split_ifs
    · exact ((hM.cov _ _ _).comp (measurable_pi_iff.2 (hanch x))).div_const _
    · exact measurable_const
  | covW X D =>
    exact (hatt _).mul (Measurable.tsum fun k => (hM.covW X D k).comp (measurable_pi_iff.2 hq))

include hV hM hu hZ in
/-- **The core factor is measurable.** -/
theorem exa_m_core (τ : ℝ) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Cp : Finset (Seed m 𝒟.L))
    (cb : Finset (TorusBond (m * 𝒟.L))) :
    Measurable fun ω => exa_core 𝒟 m τ Pt Cp cb (V ω) (u ω) tag (Z ω) := by
  have hq := fun x => exa_m_spins hV hM hu hZ Pt x
  have hξ := fun x a => exa_m_ang hV hM hu hZ Pt x a
  have hs := fun i a => exa_m_statRow hV hM hu Pt i a
  have hite : ∀ {p : Prop} {f : Ω → ℝ}, Measurable f → Measurable fun ω => if p then f ω else 0 := by
    intro p f hf
    by_cases hp : p
    · simpa only [hp, if_true] using hf
    · simp only [hp, if_false]; exact measurable_const
  unfold exa_core
  refine ((((Measurable.mul ?_ ?_).mul (exa_m_cutOn hξ _)).mul_const _).mul_const _).mul (Measurable.exp ?_)
  · refine Finset.measurable_prod _ fun e _ => ?_
    have h1 := exa_m_edgeProf (exa_m_chord hq e) 𝒟.t
    unfold exa_coreE
    split_ifs with h2 h3
    · refine (measurable_const.sub h1).mul (Measurable.ite ?_ measurable_const measurable_const)
      have h4 : MeasurableSet {ω | 𝒟.t < torusBondChord M (m * 𝒟.L) (𝒟.spins m Pt (V ω) (u ω) (Z ω)) e} :=
        measurableSet_lt measurable_const (exa_m_chord hq e)
      by_cases he : e ∈ cb
      · simp only [he, true_iff]; exact h4
      · simp only [he, false_iff]; exact h4.compl
    · exact h1
    · exact measurable_const
  · refine Finset.measurable_prod _ fun Y _ => ?_
    have h1 := exa_m_obsProf (measurable_chordDist_cov M (hV Y) (exa_m_obsCenter hq hM tag Y)) 𝒟.W 𝒟.t
    unfold exa_coreO
    split_ifs
    · exact measurable_const.sub h1
    · exact h1
    · exact measurable_const
  · refine Measurable.neg ?_
    unfold exa_coreX
    refine ((Measurable.sub ?_ ?_).const_mul _).add ?_ |>.add ?_
    · unfold StepModel.assignedRows
      refine ((Finset.measurable_sum _ fun f _ => ?_).add (Finset.measurable_sum _ fun o _ => ?_)).add
        (Finset.measurable_sum _ fun E _ => ?_)
      · split_ifs
        · exact exa_m_rowF hV hq _ _ τ f
        · exact measurable_const
      · split_ifs
        · exact exa_m_rowB hV hq hM τ tag o
        · exact measurable_const
      · split_ifs
        · exact ((exa_m_rowC hV _ τ E).add (exa_m_rowU hV hq hM τ tag E)).add (exa_m_rowN hV τ E)
        · exact measurable_const
    · have hl : ∀ (i : GasData.Row m 𝒟.L), Measurable fun ω =>
          (∑ a, (𝒟.linRow m (𝒟.ang m Pt (V ω) (u ω) (Z ω)) i a + 𝒟.affRow m (V ω) i a) ^ 2) / 2 := fun i =>
        (Finset.measurable_sum _ fun a _ => ((exa_m_linRow hξ i a).add (exa_m_affRow hV hM i a)).pow_const 2).div_const _
      unfold StepModel.selectedSquares
      refine (Finset.measurable_sum _ fun f _ => ?_).add (Finset.measurable_sum _ fun o _ => ?_)
      · split_ifs
        · exact hl (.inl f)
        · exact measurable_const
      · split_ifs
        · exact hl (.inr o)
        · exact measurable_const
    · exact (Finset.measurable_sum _ fun i _ => hite (Finset.measurable_sum _ fun a _ => (hs i a).pow_const 2)).const_mul _
    · exact Finset.measurable_sum _ fun x _ => hite (exa_m_listsAt (fun z => exa_m_anch hq x z) _ _ _
        (exa_m_ballMask (fun z => exa_m_anch hq x z) _ _))

end Vals

end PCMMassGap
