-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumSpinLaw30B
public import PCMMassGap.Proofs.SectionThreeBoundsLists30B
import Mathlib

/-!
# Section 3, the vacuum part: neighborhoods that are uniform in the field

* `vertex_reach`: a vertex reads the angles in the region of its cutoffs only.
* `uniform_c8`: joint smoothness gives a neighborhood and bounds that are uniform on compact sets of fields.
* `cutVertex_uniform`: the same for all fields, because the cutoffs vanish for large angles.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical Filter

variable {M : PCMGroupRep}

/-! ### 1. The lists read a ball of radius `R` -/

/-- Compensated packets of length at most `R` read the spins within `R` only. -/
lemma quadPacket_reach (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {R : ℝ} {q q' : LatticeSite → M.G}
    (hrel : ∀ z a, latNorm z ≤ R → relCoord M T q z a = relCoord M T q' z a) (hR : 1 ≤ R)
    {p : LatticeSite × LatticeSite} (h1 : latNorm p.1 ≤ R) (h2 : latNorm p.2 ≤ R) :
    quadPacket M T q p = quadPacket M T q' p := by
  have e1 : ∑ g : Fin 8, ∑ a, relCoord M T q (squareSym g p.1) a * relCoord M T q (squareSym g p.2) a =
      ∑ g : Fin 8, ∑ a, relCoord M T q' (squareSym g p.1) a * relCoord M T q' (squareSym g p.2) a :=
    Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => by
      rw [hrel (squareSym g p.1) a (by rw [Bd.latNorm_square]; exact h1),
        hrel (squareSym g p.2) a (by rw [Bd.latNorm_square]; exact h2)]
  have e2 : compS M T q = compS M T q' := by
    unfold compS
    refine congrArg (fun x => (1 / 4 : ℝ) * x) (Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun a _ => ?_)
    rw [hrel e a (by rw [Bd.unitSteps_norm he]; exact hR)]
  unfold quadPacket
  rw [e1, e2]

/-- A list of colors whose path length is at most `R` reads the spins within `R` only. -/
lemma evalColor_reach (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {σ : ℝ} {n : ℕ} (c : ColorList M n σ)
    {R : ℝ} {q q' : LatticeSite → M.G}
    (hrel : ∀ z a, latNorm z ≤ R → relCoord M T q z a = relCoord M T q' z a) :
    evalColor T c (fun u => u ≤ R) q = evalColor T c (fun u => u ≤ R) q' := by
  unfold evalColor
  refine tsum_congr fun p => congrArg (fun x => c.coeff p * x) ?_
  by_cases hp : pathParam p.2 ≤ R
  · rw [ite_eq_left hp, ite_eq_left hp]
    exact Finset.prod_congr rfl fun i _ => hrel _ _ (by linarith [Bd.le_pathParam_bd p.2 i])
  · rw [ite_eq_right hp, ite_eq_right hp]

/-- The same for packets. -/
lemma evalQuad_reach (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {σ : ℝ} (c : FullQuadCoeffSpace σ)
    {R : ℝ} {q q' : LatticeSite → M.G}
    (hrel : ∀ z a, latNorm z ≤ R → relCoord M T q z a = relCoord M T q' z a) :
    evalQuad T c (fun u => u ≤ R) q = evalQuad T c (fun u => u ≤ R) q' := by
  unfold evalQuad
  refine tsum_congr fun p => congrArg (fun x => c.coeff p * x) ?_
  by_cases hp : 1 + ((|p.1.1| + |p.1.2| + |p.2.1| + |p.2.2| : ℤ) : ℝ) ≤ R
  · rw [ite_eq_left hp, ite_eq_left hp]
    have h1 : Bd.pairU p ≤ R := hp
    rw [Bd.pairU_eq] at h1
    have n1 := Bd.latNorm_nn p.1
    have n2 := Bd.latNorm_nn p.2
    exact quadPacket_reach T hrel (by linarith) (by linarith) (by linarith)
  · rw [ite_eq_right hp, ite_eq_right hp]

/-- A list whose path length is at most `R` reads the spins within `R` only. -/
lemma listsAt_reach (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {σ : ℝ} (P : CanonLists M σ) (b : ℝ)
    {R : ℝ} {q q' : LatticeSite → M.G} (h : ∀ z, latNorm z ≤ R → q z = q' z) (hR : 0 ≤ R) :
    listsAt T P b (fun u => u ≤ R) q = listsAt T P b (fun u => u ≤ R) q' := by
  have h0 : q (0, 0) = q' (0, 0) := h _ (by simpa [latNorm] using hR)
  have hrel : ∀ z a, latNorm z ≤ R → relCoord M T q z a = relCoord M T q' z a := fun z a hz => by
    unfold relCoord; rw [h z hz, h0]
  unfold listsAt
  rw [evalColor_reach T P.P4 hrel, evalQuad_reach T P.I2 hrel, evalColor_reach T P.P5 hrel,
    evalColor_reach T P.I3 hrel, evalColor_reach T P.P6 hrel, evalColor_reach T P.I4 hrel, evalQuad_reach T P.J2 hrel]

section Reach

variable {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- Block means read the spins of their block. -/
lemma blockMean_congr {q q' : TorusConfig M (m * L)} {Y : TorusSite m}
    (h : ∀ x, blockOfFine m L x = Y → q x = q' x) : 𝒮.blockMean m q Y = 𝒮.blockMean m q' Y := by
  unfold StepModel.blockMean
  congr 1
  funext p
  exact h _ (vac_blockOf_pt Y p)

/-- **A vertex reads the angles in the region of its cutoffs only.** -/
theorem vertex_reach (hL : 6 ≤ L) {R : ℕ} (hcut : ∀ d, 𝒮.cut d → d ≤ (2 * R : ℕ))
    (hlist : 𝒮.listCut = fun u => u ≤ (R : ℝ)) (b : ℝ) (V : TorusConfig M m) (i : StepModel.VacIdx m L)
    {Z Z' : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)}
    (h : ∀ x ∈ reachS (L := L) m R i, 𝒮.angle m b V Z x = 𝒮.angle m b V Z' x) :
    𝒮.vertex m b V Z i = 𝒮.vertex m b V Z' i := by
  have hs : ∀ x ∈ reachS (L := L) m R i, 𝒮.spin m b V Z x = 𝒮.spin m b V Z' x := fun x hx => by
    unfold StepModel.spin; rw [h x hx]
  have hself : ∀ x : TorusSite (m * L), blockOfFine m L x = StepModel.vacAnchor m i → x ∈ reachS (L := L) m R i :=
    fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, by rw [torusSiteDist_self]; exact Nat.zero_le _⟩
  rcases i with ((f | o) | E | (f | o) | x | x)
  · have hy : ∀ y, 𝒮.kerX m f.2 y ≠ 0 → fineTurn m L f.1 y ∈ reachS (L := L) m R (.inl (.inl f)) := fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fineTurn m L f.1 f.2.2, rfl,
        (vac_torusSiteDist_turn _ f.1 _ _).le.trans (kerX_dist 𝒮 m hcut hy)⟩
    have h1 : 𝒮.fineStack m (𝒮.spin m b V Z) f = 𝒮.fineStack m (𝒮.spin m b V Z') f := by
      unfold StepModel.fineStack
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h0 : 𝒮.kerX m f.2 y = 0
      · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
      · rw [hs _ (hy y h0)]
    have h2 : 𝒮.linF m (𝒮.angle m b V Z) f = 𝒮.linF m (𝒮.angle m b V Z') f := by
      funext a
      unfold StepModel.linF
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h0 : 𝒮.kerX m f.2 y = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [h _ (hy y h0)]
    simp only [StepModel.vertex, StepModel.resF]
    rw [h1, h2]
  · have h1 : 𝒮.blockMean m (𝒮.spin m b V Z) (coarseTurn m o.1 o.2) =
        𝒮.blockMean m (𝒮.spin m b V Z') (coarseTurn m o.1 o.2) :=
      blockMean_congr 𝒮 m fun x hx => hs x (hself x (hx.trans (vac_blockOf_corner _).symm))
    have h2 : StepModel.linO (M := M) (L := L) m (𝒮.angle m b V Z) o =
        StepModel.linO (M := M) (L := L) m (𝒮.angle m b V Z') o := by
      funext a
      unfold StepModel.linO
      congr 2
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h0 : torusQ smoothL5Profile1D L m (coarseTurn m o.1 o.2) x = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [h x (hself x (by rw [torusQ_block m hL h0]; exact (vac_blockOf_corner _).symm))]
    simp only [StepModel.vertex, StepModel.resO]
    rw [h1, h2]
  · simp only [StepModel.vertex]
    congr 2
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases h0 : 𝒮.kerMc m Y E.2 = 0
    · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
    · have h1 : 𝒮.blockMean m (𝒮.spin m b V Z) (coarseTurn m E.1 Y) =
          𝒮.blockMean m (𝒮.spin m b V Z') (coarseTurn m E.1 Y) :=
        blockMean_congr 𝒮 m fun x hx => hs x (tube_of_reach 𝒮 m hcut (i := .inr (.inl E)) ⟨Y, h0, rfl⟩ hx)
      unfold StepModel.projError
      rw [h1]
  · rfl
  · rfl
  · simp only [StepModel.vertex]
    rw [hlist]
    refine listsAt_reach _ _ _ (fun z hz => ?_) (Nat.cast_nonneg _)
    refine hs _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl, ?_⟩)
    have h1 := torusSiteDist_proj_le x (0, 0) z
    have h2 : x + projTorus (m * L) (0, 0) = x := torMap_zero x
    rw [h2] at h1
    have h3 : ((latDistNat (0, 0) z : ℕ) : ℝ) ≤ R := by
      refine le_trans (le_of_eq ?_) hz
      unfold latDistNat latNorm
      push_cast
      simp
    have h4 : latDistNat (0, 0) z ≤ R := by exact_mod_cast h3
    omega
  · simp only [StepModel.vertex]
    rw [h x (hself x rfl)]

end Reach

/-! ### 2. Uniform neighborhoods -/

section Uniform

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Iterated derivatives of a composition with a linear map, at one point. -/
lemma vac_iteratedFDeriv_comp_right {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : G →L[ℝ] E) {f : E → ℝ}
    {x : G} {k : ℕ} (hf : ContDiffAt ℝ k f (g x)) :
    iteratedFDeriv ℝ k (f ∘ g) x = (iteratedFDeriv ℝ k f (g x)).compContinuousLinearMap fun _ => g := by
  obtain ⟨s, hs, hso, hxs⟩ := eventually_nhds_iff.mp (hf.eventually (by simp))
  have h1 : ContDiffOn ℝ k f s := fun y hy => (hs y hy).contDiffWithinAt
  have hso' : IsOpen (g ⁻¹' s) := hso.preimage g.continuous
  have h2 := g.iteratedFDerivWithin_comp_right h1 hso.uniqueDiffOn hso'.uniqueDiffOn (x := x) hxs (i := k) le_rfl
  rwa [iteratedFDerivWithin_of_isOpen k hso' (show x ∈ g ⁻¹' s from hxs), iteratedFDerivWithin_of_isOpen k hso hxs] at h2

/-- Derivatives in the first variable are at most the joint derivatives. -/
lemma norm_partial_le {G : E × W → ℝ} {k : ℕ} {θ : E} {w : W} (h : ContDiffAt ℝ 8 G (θ, w)) (hk : k ≤ 8) :
    ‖iteratedFDeriv ℝ k (fun θ => G (θ, w)) θ‖ ≤ ‖iteratedFDeriv ℝ k G (θ, w)‖ := by
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hk
  let G' : E × W → ℝ := fun p => G (p + (0, w))
  have h1 : (fun θ => G (θ, w)) = G' ∘ (ContinuousLinearMap.inl ℝ E W) := by
    funext θ; simp [G']
  have h2 : ContDiffAt ℝ k G' (ContinuousLinearMap.inl ℝ E W θ) := by
    have h3 : ContDiffAt ℝ k G ((ContinuousLinearMap.inl ℝ E W θ) + (0, w)) := by
      have : (ContinuousLinearMap.inl ℝ E W θ) + (0, w) = (θ, w) := by simp
      rw [this]; exact h.of_le hk'
    exact h3.comp (ContinuousLinearMap.inl ℝ E W θ) (contDiffAt_id.add contDiffAt_const)
  have h4 : iteratedFDeriv ℝ k G' (ContinuousLinearMap.inl ℝ E W θ) = iteratedFDeriv ℝ k G (θ, w) := by
    have h5 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := G) k ((0 : E), w) (ContinuousLinearMap.inl ℝ E W θ)
    refine h5.trans ?_
    congr 1
    simp
  rw [h1]
  have h5 : iteratedFDeriv ℝ k (G' ∘ ContinuousLinearMap.inl ℝ E W) θ =
      (iteratedFDeriv ℝ k G' (ContinuousLinearMap.inl ℝ E W θ)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inl ℝ E W :=
    vac_iteratedFDeriv_comp_right (ContinuousLinearMap.inl ℝ E W) h2
  rw [h5, ← h4]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  simp

/-- **Joint smoothness gives a neighborhood and bounds that are uniform on compact sets of parameters.** -/
theorem uniform_c8 {F : W → E → ℝ} {𝒦 : Set W} (h𝒦 : IsCompact 𝒦) (θ₀ : E)
    (hF : ∀ w ∈ 𝒦, ContDiffAt ℝ 8 (fun p : E × W => F p.2 p.1) (θ₀, w)) :
    ∃ U : Set E, IsOpen U ∧ θ₀ ∈ U ∧ ∃ K' : ℝ, 0 ≤ K' ∧ ∀ w ∈ 𝒦, ContDiffOn ℝ 8 (F w) U ∧
      ∀ θ ∈ U, ∀ k ≤ 8, ‖iteratedFDeriv ℝ k (F w) θ‖ ≤ K' := by
  refine h𝒦.induction_on (p := fun S => ∃ U : Set E, IsOpen U ∧ θ₀ ∈ U ∧ ∃ K' : ℝ, 0 ≤ K' ∧
    ∀ w ∈ S, ContDiffOn ℝ 8 (F w) U ∧ ∀ θ ∈ U, ∀ k ≤ 8, ‖iteratedFDeriv ℝ k (F w) θ‖ ≤ K') ?_ ?_ ?_ ?_
  · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, 0, le_rfl, fun w hw => absurd hw (Set.notMem_empty w)⟩
  · rintro S S' hSS ⟨U, h1, h2, K', h3, h4⟩
    exact ⟨U, h1, h2, K', h3, fun w hw => h4 w (hSS hw)⟩
  · rintro S S' ⟨U, h1, h2, K₁, h3, h4⟩ ⟨U', h1', h2', K₂, h3', h4'⟩
    refine ⟨U ∩ U', h1.inter h1', ⟨h2, h2'⟩, max K₁ K₂, h3.trans (le_max_left _ _), fun w hw => ?_⟩
    rcases hw with hw | hw
    · exact ⟨(h4 w hw).1.mono Set.inter_subset_left, fun θ hθ k hk => ((h4 w hw).2 θ hθ.1 k hk).trans (le_max_left _ _)⟩
    · exact ⟨(h4' w hw).1.mono Set.inter_subset_right, fun θ hθ k hk =>
        ((h4' w hw).2 θ hθ.2 k hk).trans (le_max_right _ _)⟩
  · intro w hw
    set G : E × W → ℝ := fun p => F p.2 p.1 with hG
    have h1 : ∀ᶠ p in 𝓝 (θ₀, w), ContDiffAt ℝ 8 G p := (hF w hw).eventually (by decide)
    have h2 : ∀ k : ℕ, k ≤ 8 → ∀ᶠ p in 𝓝 (θ₀, w), ‖iteratedFDeriv ℝ k G p‖ ≤ ‖iteratedFDeriv ℝ k G (θ₀, w)‖ + 1 := by
      intro k hk
      have hc : ContinuousAt (iteratedFDeriv ℝ k G) (θ₀, w) := by
        have h3 : ContDiffAt ℝ 0 (iteratedFDeriv ℝ k G) (θ₀, w) :=
          (hF w hw).iteratedFDeriv_right (i := k) (m := 0) (by rw [zero_add]; exact_mod_cast hk)
        exact h3.continuousAt
      exact hc.norm.eventually (ge_mem_nhds (lt_add_one _))
    have h3 : ∀ᶠ p in 𝓝 (θ₀, w), ∀ k ∈ Finset.range 9, ‖iteratedFDeriv ℝ k G p‖ ≤ ‖iteratedFDeriv ℝ k G (θ₀, w)‖ + 1 :=
      (Finset.eventually_all _).mpr fun k hk => h2 k (by have := Finset.mem_range.mp hk; omega)
    obtain ⟨U, O, hU, hθ, hO', hw', h5⟩ := mem_nhds_prod_iff'.mp (h1.and h3)
    refine ⟨O, mem_nhdsWithin_of_mem_nhds (hO'.mem_nhds hw'), U, hU, hθ,
      ∑ k ∈ Finset.range 9, (‖iteratedFDeriv ℝ k G (θ₀, w)‖ + 1), by positivity, fun w' hw'' => ⟨fun θ hθ' => ?_, fun θ hθ' k hk => ?_⟩⟩
    · have h6 := (h5 (Set.mk_mem_prod hθ' hw'')).1
      exact (h6.comp θ (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
    · obtain ⟨h6, h7⟩ := h5 (Set.mk_mem_prod hθ' hw'')
      have hk9 : k ∈ Finset.range 9 := Finset.mem_range.mpr (by omega)
      refine (norm_partial_le (G := G) h6 hk).trans ((h7 k hk9).trans ?_)
      exact Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k G (θ₀, w)‖ + 1) (fun k _ => by positivity) hk9

end Uniform

/-! ### 3. All fields -/

section Fields

variable {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- **Uniform neighborhoods for a vertex with its cutoffs.** Large angles are cut off, and only finitely many
components of the field enter. So fields from a compact set are enough. -/
theorem cutVertex_uniform (hL : 6 ≤ L) {R : ℕ} (hcut : ∀ d, 𝒮.cut d → d ≤ (2 * R : ℕ))
    (hlist : 𝒮.listCut = fun u => u ≤ (R : ℝ)) {b t : ℝ} (hb : 0 < b) (hRt : 0 < R * t) (i : StepModel.VacIdx m L)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : E → TorusConfig M m)
    (hW : ∀ x ∈ reachS (L := L) m R i, ContinuousAt (fun θ => 𝒮.predMean m (W θ) x) 0)
    (hjoint : ∀ Z₀, ContDiffAt ℝ 8 (fun p : E × EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) =>
      𝒮.cutVertex m R t b (W p.1) i p.2) (0, Z₀)) :
    ∃ U : Set E, IsOpen U ∧ (0 : E) ∈ U ∧ ∃ K' : ℝ, ∀ Z, ContDiffOn ℝ 8 (fun θ => 𝒮.cutVertex m R t b (W θ) i Z) U ∧
      ∀ θ ∈ U, ∀ k ≤ 8, ‖iteratedFDeriv ℝ k (fun θ => 𝒮.cutVertex m R t b (W θ) i Z) θ‖ ≤ K' := by
  set c := Real.sqrt b⁻¹ with hc
  have hc0 : 0 < c := Real.sqrt_pos.mpr (inv_pos.mpr hb)
  -- the prediction is bounded near zero
  set C : ℝ := ∑ x, ‖𝒮.predMean m (W 0) x‖ + 1 with hC
  have hC0 : 0 ≤ C := by positivity
  have h1 : ∀ᶠ θ in 𝓝 (0 : E), ∀ x ∈ reachS (L := L) m R i, ‖𝒮.predMean m (W θ) x‖ ≤ C := by
    refine (Finset.eventually_all _).mpr fun x hx => (hW x hx).norm.eventually (ge_mem_nhds ?_)
    have := Finset.single_le_sum (f := fun x => ‖𝒮.predMean m (W 0) x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ x)
    change ‖𝒮.predMean m (W 0) x‖ < _
    linarith
  obtain ⟨U₀, hU₀, hU₀o, h0U₀⟩ := eventually_nhds_iff.mp h1
  set C₁ : ℝ := (C + 2 * (R * t)) / c with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set C₂ : ℝ := Real.sqrt (Fintype.card (TorusSite (m * L) × Fin M.dim) * C₁ ^ 2) with hC₂
  obtain ⟨U₁, hU₁, h0U₁, K', hK', huni⟩ := uniform_c8 (F := fun Z (θ : E) => 𝒮.cutVertex m R t b (W θ) i Z)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) C₂) 0 fun Z₀ _ => hjoint Z₀
  refine ⟨U₀ ∩ U₁, hU₀o.inter hU₁, ⟨h0U₀, h0U₁⟩, K', fun Z => ?_⟩
  -- only the components in the region of the cutoffs enter
  let Z' : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) :=
    WithLp.toLp 2 fun p => if p.1 ∈ reachS (L := L) m R i then Z p else 0
  have hang : ∀ θ, ∀ x ∈ reachS (L := L) m R i, 𝒮.angle m b (W θ) Z x = 𝒮.angle m b (W θ) Z' x := by
    intro θ x hx
    funext a
    unfold StepModel.angle
    have : Z' (x, a) = Z (x, a) := by simp [Z', hx]
    rw [this]
  have hsame : (fun θ => 𝒮.cutVertex m R t b (W θ) i Z) = fun θ => 𝒮.cutVertex m R t b (W θ) i Z' := by
    funext θ
    change (∏ x ∈ reachS (L := L) m R i, StepModel.angleCut (R * t) _) * _ =
      (∏ x ∈ reachS (L := L) m R i, StepModel.angleCut (R * t) _) * _
    rw [vertex_reach 𝒮 m hL hcut hlist b (W θ) i (hang θ)]
    congr 1
    exact Finset.prod_congr rfl fun x hx => by rw [hang θ x hx]
  by_cases hall : ∀ x ∈ reachS (L := L) m R i, ∀ a, |Z (x, a)| ≤ C₁
  · have hZ' : Z' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) C₂ := by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      refine (Finset.sum_le_card_nsmul _ _ (C₁ ^ 2) fun p _ => ?_).trans (le_of_eq (by simp))
      rw [Real.norm_eq_abs, sq_abs]
      by_cases hp : p.1 ∈ reachS (L := L) m R i
      · have h2 : Z' p = Z p := by simp [Z', hp]
        rw [h2, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hall p.1 hp p.2) 2
      · have h2 : Z' p = 0 := by simp [Z', hp]
        rw [h2, zero_pow two_ne_zero]; positivity
    obtain ⟨h2, h3⟩ := huni Z' hZ'
    rw [hsame]
    exact ⟨h2.mono Set.inter_subset_right, fun θ hθ k hk => h3 θ hθ.2 k hk⟩
  · push Not at hall
    obtain ⟨x, hx, a, ha⟩ := hall
    have hzero : ∀ θ ∈ U₀, 𝒮.cutVertex m R t b (W θ) i Z = 0 := by
      intro θ hθ
      have h2 : StepModel.angleCut (R * t) (𝒮.angle m b (W θ) Z x) = 0 := by
        by_contra hne
        have h3 := abs_le_of_angleCut hRt hne a
        have h4 : |𝒮.predMean m (W θ) x a| ≤ C := (norm_le_pi_norm (𝒮.predMean m (W θ) x) a).trans (hU₀ θ hθ x hx)
        have h5 : c * |Z (x, a)| ≤ |𝒮.angle m b (W θ) Z x a| + |𝒮.predMean m (W θ) x a| := by
          have h6 : c * Z (x, a) = 𝒮.angle m b (W θ) Z x a - 𝒮.predMean m (W θ) x a := by
            unfold StepModel.angle; ring
          calc c * |Z (x, a)| = |c * Z (x, a)| := by rw [abs_mul, abs_of_pos hc0]
            _ ≤ _ := by rw [h6]; exact abs_sub _ _
        have h7 : c * C₁ = C + 2 * (R * t) := by rw [hC₁]; field_simp
        have h8 : c * C₁ < c * |Z (x, a)| := mul_lt_mul_of_pos_left ha hc0
        linarith
      change (∏ x ∈ reachS (L := L) m R i, StepModel.angleCut (R * t) _) * _ = 0
      rw [Finset.prod_eq_zero hx h2, zero_mul]
    refine ⟨(contDiffOn_const (c := (0 : ℝ))).congr fun θ hθ => hzero θ hθ.1, fun θ hθ k _ => ?_⟩
    have h2 : (fun θ => 𝒮.cutVertex m R t b (W θ) i Z) =ᶠ[𝓝 θ] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hU₀o.mem_nhds hθ.1) fun θ' hθ' => hzero θ' hθ'
    have h3 : iteratedFDeriv ℝ k (fun θ => 𝒮.cutVertex m R t b (W θ) i Z) θ = iteratedFDeriv ℝ k (fun _ : E => (0 : ℝ)) θ :=
      h2.iteratedFDeriv ℝ k |>.eq_of_nhds
    rw [h3]
    have h4 : iteratedFDeriv ℝ k (fun _ : E => (0 : ℝ)) θ = 0 := by
      rw [iteratedFDeriv_fun_zero]; rfl
    rw [h4, norm_zero]
    exact hK'

end Fields

end PCMMassGap
