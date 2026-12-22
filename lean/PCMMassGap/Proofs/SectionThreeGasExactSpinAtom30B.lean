-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactSpinGas30B
import Mathlib

/-!
# Section 3, the gas of one step: multiplication of all spins by fixed elements, the letters

The value of a free letter does not change, if all spins are multiplied by fixed elements (`exa_atomVal_two`). The
angle cutoffs keep the block means that a letter reads inside the tube of the projection. Old winding labels are left
out: their loads are never short.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical Extract

section Atoms

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-! ### 1. Blocks near a free letter -/

lemma exa_pt_shift (Y : TorusSite m) (a : LatticeSite) (p : Fin 𝒟.L × Fin 𝒟.L) :
    vac_pt m 𝒟.L (Y + projTorus m a) p = vac_pt m 𝒟.L Y p + projTorus (m * 𝒟.L) (latScale (𝒟.L : ℤ) a) := by
  have key : ∀ (y : ZMod m) (c : ℤ) (r : ℕ), (((y + (c : ZMod m)).val * 𝒟.L + r : ℕ) : ZMod (m * 𝒟.L)) =
      ((y.val * 𝒟.L + r : ℕ) : ZMod (m * 𝒟.L)) + (((𝒟.L : ℤ) * c : ℤ) : ZMod (m * 𝒟.L)) := fun y c r => by
    have h1 : (((y + (c : ZMod m)).val : ℤ) : ZMod m) = ((y.val + c : ℤ) : ZMod m) := by
      push_cast
      rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_id, ZMod.cast_id]
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp h1
    have h2 : (((y + (c : ZMod m)).val * 𝒟.L + r : ℕ) : ℤ) = ((y.val * 𝒟.L + r : ℕ) : ℤ) + (𝒟.L : ℤ) * c -
        ((m * 𝒟.L : ℕ) : ℤ) * k := by
      push_cast
      have : ((y + (c : ZMod m)).val : ℤ) = y.val + c - m * k := by linarith
      rw [this]; ring
    have h3 := congrArg (Int.cast : ℤ → ZMod (m * 𝒟.L)) h2
    push_cast at h3 ⊢
    rw [h3]
    have h4 : ((m : ZMod (m * 𝒟.L)) * (𝒟.L : ZMod (m * 𝒟.L))) = 0 := by
      have := ZMod.natCast_self (m * 𝒟.L)
      push_cast at this; exact this
    rw [h4]; ring
  exact Prod.ext (key Y.1 a.1 p.1) (key Y.2 a.2 p.2)

lemma exa_pt_dist (Y Y' : TorusSite m) (p : Fin 𝒟.L × Fin 𝒟.L) :
    torusSiteDist (m * 𝒟.L) (vac_pt m 𝒟.L Y p) (vac_pt m 𝒟.L Y' p) ≤ 𝒟.L * torusSiteDist m Y Y' := by
  obtain ⟨a, ha, hd⟩ := exists_torMap_eq Y Y'
  have ha' : Y + projTorus m a = Y' := ha
  rw [← ha', exa_pt_shift]
  have h1 := torusSiteDist_proj_le (vac_pt m 𝒟.L Y p) (0, 0) (latScale (𝒟.L : ℤ) a)
  have h2 : vac_pt m 𝒟.L Y p + projTorus (m * 𝒟.L) (0, 0) = vac_pt m 𝒟.L Y p := torMap_zero _
  rw [h2] at h1
  refine h1.trans (le_of_eq ?_)
  rw [ha', ← hd]
  unfold latDistNat latScale
  simp only [zero_sub, sub_zero, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
  ring

/-- The coarse part of the row matrix reads coarse sites within the kernel range. -/
lemma exa_kerMc_fine {j : Fin 4} {W Y : TorusSite m} (h : 𝒟.model.kerMc m W (j, Y) ≠ 0) :
    𝒟.L * torusSiteDist m W Y ≤ kernelRange 𝒟.R := by
  obtain ⟨k, hk⟩ := exa_tsum_ne h
  simp only [ne_eq, ite_eq_right_iff, not_forall] at hk
  obtain ⟨hc, -⟩ := hk
  have h1 : (𝒟.L : ℝ) * latDist (liftSite W) (latAdd (liftSite Y) (latScale (m : ℤ) k)) ≤ kernelRange 𝒟.R := hc
  rw [exa_latDist_nat] at h1
  have h2 := exa_dist_fold W Y k
  exact (Nat.mul_le_mul_left _ h2).trans (by exact_mod_cast h1)

/-- The sites of a block near a free block lie in its cutoff region, outside the holes. -/
lemma exa_free_block (hsc : exa_Scales 𝒟) {P : Finset (Seed m 𝒟.L)} {Y₀ Y : TorusSite m}
    (hf : ¬𝒟.near m P 5 (blockSites m 𝒟.L Y₀)) (hd : 𝒟.L * torusSiteDist m Y₀ Y ≤ kernelRange 𝒟.R)
    (x : TorusSite (m * 𝒟.L)) (hx : blockOfFine m 𝒟.L x = Y) : x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R) ∧ x ∉ 𝒟.hole m P := by
  obtain ⟨p, hp⟩ := vac_exists_pt x
  rw [hx] at hp
  have h1 : torusSiteDist (m * 𝒟.L) (vac_pt m 𝒟.L Y₀ p) x ≤ 𝒟.R := by
    rw [hp]; exact ((exa_pt_dist Y₀ Y p).trans hd).trans hsc.kr
  refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, _, vac_blockOf_pt Y₀ p, by omega⟩, fun hh => hf ?_⟩
  obtain ⟨s, hs, x', hx', z, hz, hzd⟩ := (Finset.mem_filter.1 hh).2
  rw [Finset.mem_singleton] at hx'
  subst hx'
  refine ⟨s, hs, _, exa_Sim.exa_mem_block.2 (vac_blockOf_pt Y₀ p), z, hz, ?_⟩
  rw [exa_L1] at hzd ⊢
  have h2 := torusSiteDist_triangle (m * 𝒟.L) (vac_pt m 𝒟.L Y₀ p) x' z
  have h3 : (torusSiteDist (m * 𝒟.L) (vac_pt m 𝒟.L Y₀ p) z : ℝ) ≤ torusSiteDist (m * 𝒟.L) (vac_pt m 𝒟.L Y₀ p) x' +
      torusSiteDist (m * 𝒟.L) x' z := by exact_mod_cast h2
  have h4 : (torusSiteDist (m * 𝒟.L) (vac_pt m 𝒟.L Y₀ p) x' : ℝ) ≤ 𝒟.R := by exact_mod_cast h1
  have h5 : (0 : ℝ) ≤ 𝒟.R := Nat.cast_nonneg _
  linarith

/-! ### 2. Gates and pair parts -/

variable (g h : M.G)

lemma exa_pairPart_two {n n' : ℕ} [NeZero n] (k₁ k₂ : TorusSite n → ℝ) (site : TorusSite n → TorusSite n')
    (W : TorusSite n → M.G) (J : Finset (TorusSite n')) :
    GasData.pairPart k₁ k₂ site (fun y => M.ρ (exa_two g h W y)) J = GasData.pairPart k₁ k₂ site (fun y => M.ρ (W y)) J := by
  unfold GasData.pairPart
  simp only [exa_rho_two, exa_inner_two _ _ _ _ (exa_uni g) (exa_uni' h)]

lemma exa_latChord_two (q : LatticeSite → M.G) (e : LatticeBond) :
    latBondChord M (exa_two g h q) e = latBondChord M q e := exa_chord_two g h _ _

lemma exa_latGate_two (P : Finset (Seed m 𝒟.L)) (q : TorusConfig M (m * 𝒟.L)) (x : TorusSite (m * 𝒟.L))
    (X : Finset LatticeSite) : 𝒟.latGate m P (exa_two g h q) x X = 𝒟.latGate m P q x X := by
  have h1 : anchoredCfg (exa_two g h q) x = exa_two g h (anchoredCfg q x) := rfl
  unfold GasData.latGate GoodOn latCut
  simp only [h1, exa_latChord_two]

lemma exa_edgeProf_two (q : TorusConfig M (m * 𝒟.L)) (e : TorusBond (m * 𝒟.L)) :
    edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) (exa_two g h q) e) = edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e) := by
  rw [exa_bondChord_two]

lemma exa_freeNoise_two (V : TorusConfig M m) (q : TorusConfig M (m * 𝒟.L)) (Y : TorusSite m) :
    𝒟.freeNoise m (exa_two g h V) (exa_two g h q) Y = 𝒟.freeNoise m V q Y := by
  have h1 : inObsTube M 𝒟.spec (readTorusBlock m 𝒟.L Y (exa_two g h q)) ↔
      inObsTube M 𝒟.spec (readTorusBlock m 𝒟.L Y q) := exa_inTube_two 𝒟.model m g h q Y
  unfold GasData.freeNoise
  by_cases ht : inObsTube M 𝒟.spec (readTorusBlock m 𝒟.L Y q)
  · rw [ite_eq_left (h1.2 ht), ite_eq_left ht, exa_projError_two 𝒟.model m g h ht,
      exa_norm_two _ _ _ (exa_uni g) (exa_uni' h)]
    have h2 : 𝒟.spec.proj (𝒟.model.blockMean m (exa_two g h q) Y) = g * 𝒟.spec.proj (𝒟.model.blockMean m q Y) * h :=
      exa_projMean_two 𝒟.model m g h ht
    rw [h2, show exa_two g h V Y = g * V Y * h from rfl, exa_chord_two]
  · rw [ite_eq_right (fun h => ht (h1.1 h)), ite_eq_right ht]

/-! ### 3. The letters -/

/-- A label that does not wind, or that has no values. -/
def exa_Bulk (𝒟 : GasData M σ) (m : ℕ) [NeZero m] : Atom m 𝒟.L → Prop
  | .oldW x X => ∀ k, 𝒟.S.err.wind (m * 𝒟.L) x X k = 0
  | .covW X D => ∀ k, 𝒟.S.cov.wind (m * 𝒟.L) X D k = 0
  | _ => True

/-- Old bulk labels are invariant. -/
structure exa_OldSpin (𝒟 : GasData M σ) : Prop where
  err : ∀ X s (u v : M.G) q, 𝒟.S.err.bulk X s (fun x => u * q x * v) = 𝒟.S.err.bulk X s q
  cov : ∀ X D s (u v : M.G) q, 𝒟.S.cov.bulk X D s (fun x => u * q x * v) = 𝒟.S.cov.bulk X D s q

variable (hsc : exa_Scales 𝒟) (hs : exa_Spin 𝒟) (hinv : 𝒟.lists.IsInvariant 𝒟.T) (hold : exa_OldSpin 𝒟)
  {P : Finset (Seed m 𝒟.L)} (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (Z : GasData.Field M m 𝒟.L)
  (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)

include hsc hs in
/-- The smooth vertex of the row `U`. -/
lemma exa_uVertex_two {E : CoarseRow m} (hf : ¬𝒟.near m P 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2)))
    (hB : 𝒟.cutOn m (𝒟.blockBall m (coarseTurn m E.1 E.2.2) (2 * 𝒟.R)) (𝒟.ang m P V u Z) ≠ 0) :
    frobInner (𝒟.model.coarseStack m (exa_two g h V) E) (∑ Y : TorusSite m, (𝒟.model.kerMc m Y E.2 : ℂ) •
        (((StepModel.rowWeight : ℝ) : ℂ) • 𝒟.model.projError m (exa_two g h (𝒟.spins m P V u Z)) (coarseTurn m E.1 Y))) =
      frobInner (𝒟.model.coarseStack m V E) (∑ Y : TorusSite m, (𝒟.model.kerMc m Y E.2 : ℂ) •
        (((StepModel.rowWeight : ℝ) : ℂ) • 𝒟.model.projError m (𝒟.spins m P V u Z) (coarseTurn m E.1 Y))) := by
  refine exa_uTerm_two 𝒟.model m g h V _ fun W hW => exa_tube_of_cut hs P V u Z hB fun x hx => ?_
  refine exa_free_block hsc hf ?_ x hx
  rw [torusSiteDist_symm, exa_Sim.exa_dist_turnC]
  exact exa_kerMc_fine hW

include hsc hs hinv in
lemma exa_vertex_two (i : StepModel.VacIdx m 𝒟.L) (hf : 𝒟.Free m P (.vac i))
    (hB : 𝒟.cutOn m (𝒟.blockBall m (StepModel.vacAnchor m i) (2 * 𝒟.R)) (𝒟.ang m P V u Z) ≠ 0) :
    𝒟.vertexAt m (exa_two g h V) (fun x => exa_ad 𝒟.T g (𝒟.mean m P V u x)) (fun x => exa_ad 𝒟.T g (𝒟.ang m P V u Z x))
        (exa_two g h (𝒟.spins m P V u Z)) i =
      𝒟.vertexAt m V (𝒟.mean m P V u) (𝒟.ang m P V u Z) (𝒟.spins m P V u Z) i := by
  have hsq : ∀ x y : Fin M.dim → ℝ, ∑ a, (exa_ad 𝒟.T g x a + exa_ad 𝒟.T g y a) ^ 2 = ∑ a, (x a + y a) ^ 2 := by
    intro x y
    have h1 := exa_ad_sq hs.frame g (x + y)
    rw [map_add] at h1
    exact h1
  have hF : ∀ (ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) f,
      ∑ a, (𝒟.model.linF m (fun x => exa_ad 𝒟.T g (ξ x)) f a + 𝒟.model.affF m (exa_two g h V) f a) ^ 2 =
        ∑ a, (𝒟.model.linF m ξ f a + 𝒟.model.affF m V f a) ^ 2 := fun ξ f => by
    have e1 := exa_affF_two 𝒟.model m g h V hs.frame f
    rw [exa_linF_ad, e1]
    exact hsq _ _
  have hO : ∀ (ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) o,
      ∑ a, (StepModel.linO (M := M) (L := 𝒟.L) m (fun x => exa_ad 𝒟.T g (ξ x)) o a +
        𝒟.model.affO m (exa_two g h V) o a) ^ 2 =
        ∑ a, (StepModel.linO (M := M) (L := 𝒟.L) m ξ o a + 𝒟.model.affO m V o a) ^ 2 := fun ξ o => by
    have e1 := exa_affO_two 𝒟.model m g h V hs.frame o
    rw [exa_linO_ad, e1]
    exact hsq _ _
  have hanc : ∀ Y : TorusSite m, blockOfFine m 𝒟.L (blockCorner m 𝒟.L Y) = Y := fun Y => vac_blockOf_corner Y
  rcases i with ((f | o) | E | (f | o) | x | x)
  · simp only [GasData.vertexAt]
    rw [exa_resF_two, exa_norm_two _ _ _ (exa_uni g) (exa_uniH g), hF]
  · simp only [GasData.vertexAt]
    have h1 : exa_InTube 𝒟.model m (𝒟.spins m P V u Z) (coarseTurn m o.1 o.2) := by
      refine exa_tube_of_cut hs P V u Z hB fun x hx => ?_
      have h2 : StepModel.vacAnchor m (.inl (.inr o) : StepModel.VacIdx m 𝒟.L) = coarseTurn m o.1 o.2 := hanc _
      rw [h2]
      exact exa_free_block hsc hf (by rw [torusSiteDist_self]; omega) x hx
    rw [exa_resO_two 𝒟.model m g h V h1, exa_norm_two _ _ _ (exa_uni g) (exa_uniH g), hO]
  · simp only [GasData.vertexAt]
    have h2 : StepModel.vacAnchor m (.inr (.inl E) : StepModel.VacIdx m 𝒟.L) = coarseTurn m E.1 E.2.2 := hanc _
    rw [h2] at hB
    rw [exa_uVertex_two g h hsc hs V u Z hf hB]
  · simp only [GasData.vertexAt]
    rw [hF]
  · simp only [GasData.vertexAt]
    rw [hO]
  · simp only [GasData.vertexAt]
    exact exa_listsAt_two g h hs.frame hinv 𝒟.b (goodMask_const 𝒟.R) (anchoredCfg (𝒟.spins m P V u Z) x)
  · simp only [GasData.vertexAt]
    rw [exa_det_ad hs.frame]

include hsc hs hinv hold in
/-- **The value of a free letter does not change.** -/
theorem exa_atomVal_two (τ : ℝ) (α : Atom m 𝒟.L) (hf : 𝒟.Free m P α) (hb : exa_Bulk 𝒟 m α) :
    𝒟.atomVal m τ P (exa_two g h V) (exa_two g h u) tag (exa_rot 𝒟.T g Z) α = 𝒟.atomVal m τ P V u tag Z α := by
  have hang : 𝒟.ang m P (exa_two g h V) (exa_two g h u) (exa_rot 𝒟.T g Z) =
      fun x => exa_ad 𝒟.T g (𝒟.ang m P V u Z x) := funext (exa_ang_two g h hs P V u Z)
  have hmean : 𝒟.mean m P (exa_two g h V) (exa_two g h u) = fun x => exa_ad 𝒟.T g (𝒟.mean m P V u x) :=
    funext (exa_mean_two g h hs P V u)
  have hspin := exa_spins_two g h hs P V u Z
  have hatt : ∀ B, 𝒟.attach m P (fun x => exa_ad 𝒟.T g (𝒟.ang m P V u Z x)) B = 𝒟.attach m P (𝒟.ang m P V u Z) B :=
    fun B => exa_cutOn_two g hs _ _
  cases α with
  | seed s => rfl
  | vac i =>
    simp only [GasData.atomVal]
    rw [hang, hmean, hspin, exa_cutOn_two g hs]
    by_cases hB : 𝒟.cutOn m (𝒟.blockBall m (StepModel.vacAnchor m i) (2 * 𝒟.R)) (𝒟.ang m P V u Z) = 0
    · rw [hB, zero_mul, zero_mul]
    · rw [exa_vertex_two g h hsc hs hinv V u Z i hf hB]
  | defect E =>
    simp only [GasData.atomVal]
    rw [hang, hspin, exa_cutOn_two g hs]
    by_cases hB : 𝒟.cutOn m (𝒟.blockBall m (coarseTurn m E.1 E.2.2) (2 * 𝒟.R)) (𝒟.ang m P V u Z) = 0
    · rw [hB, zero_mul, zero_mul]
    · have h1 : 𝒟.defectAt m τ (exa_two g h V) (exa_two g h (𝒟.spins m P V u Z)) tag E =
          𝒟.defectAt m τ V (𝒟.spins m P V u Z) tag E := by
        unfold GasData.defectAt
        rw [exa_uVertex_two g h hsc hs V u Z hf hB, exa_rowC_two, exa_rowU_two, exa_rowN_two]
      rw [h1]
  | inTail f J far =>
    simp only [GasData.atomVal]
    rw [hang, hspin, hatt]
    have h1 : 𝒟.inTailAt m P (exa_two g h (𝒟.spins m P V u Z)) f J far = 𝒟.inTailAt m P (𝒟.spins m P V u Z) f J far := by
      unfold GasData.inTailAt
      rw [exa_fineMask_two]
      refine if_congr Iff.rfl ?_ rfl
      rw [show (fun y => M.ρ (exa_two g h (𝒟.spins m P V u Z) (fineTurn m 𝒟.L f.1 y))) =
        fun y => M.ρ (exa_two g h (fun y => 𝒟.spins m P V u Z (fineTurn m 𝒟.L f.1 y)) y) from rfl, exa_pairPart_two]
    rw [h1]
  | outTail E J far =>
    simp only [GasData.atomVal]
    have h1 : 𝒟.outTailAt m τ (exa_two g h V) E J far = 𝒟.outTailAt m τ V E J far := by
      unfold GasData.outTailAt
      rw [exa_coarseMask_two]
      refine if_congr Iff.rfl ?_ rfl
      rw [show (fun y => M.ρ (exa_two g h V (coarseTurn m E.1 y))) =
        fun y => M.ρ (exa_two g h (fun y => V (coarseTurn m E.1 y)) y) from rfl, exa_pairPart_two]
    rw [h1]
  | theta x =>
    simp only [GasData.atomVal]
    rw [hang, hspin, hatt, exa_latGate_two]
    have h1 : compS M 𝒟.T (anchoredCfg (exa_two g h (𝒟.spins m P V u Z)) x) =
        compS M 𝒟.T (anchoredCfg (𝒟.spins m P V u Z) x) := compS_spin hs.frame g h _
    rw [h1]
  | oldB x X k =>
    simp only [GasData.atomVal]
    rw [hang, hspin, hatt, exa_latGate_two]
    have h1 : 𝒟.S.err.bulk X.1 k (anchoredCfg (exa_two g h (𝒟.spins m P V u Z)) x) =
        𝒟.S.err.bulk X.1 k (anchoredCfg (𝒟.spins m P V u Z) x) := hold.err _ _ g h _
    rw [h1]
  | oldW x X =>
    have h0 : ∀ k, 𝒟.S.err.wind (m * 𝒟.L) x X k = 0 := hb
    simp only [GasData.atomVal, h0, Pi.zero_apply, tsum_zero, mul_zero, neg_zero, Real.exp_zero, sub_self]
  | lin x =>
    simp only [GasData.atomVal]
    congr 4
    have hstat : 𝒟.statRow m P (exa_two g h V) (exa_two g h u) = fun i => exa_ad 𝒟.T g (𝒟.statRow m P V u i) :=
      funext (exa_statRow_two g h hs P V u)
    rw [hstat, exa_gradRow_ad]
    by_cases hx : x ∈ 𝒟.hole m P
    · simp only [ite_eq_left hx, mul_zero]
    · simp only [ite_eq_right hx]
      exact exa_ad_dot hs.frame g (fun a => Z (x, a)) _
  | quad J =>
    simp only [GasData.atomVal]
    have h1 : ∀ x y, ∑ a, exa_rot 𝒟.T g Z (x, a) * exa_rot 𝒟.T g Z (y, a) = ∑ a, Z (x, a) * Z (y, a) := fun x y =>
      exa_ad_dot hs.frame g (fun a => Z (x, a)) fun a => Z (y, a)
    unfold GasData.quadAt
    simp only [h1]
  | det J => rfl
  | edge e =>
    simp only [GasData.atomVal]
    rw [hspin, exa_bondChord_two]
  | noise Y =>
    simp only [GasData.atomVal]
    rw [hspin, exa_freeNoise_two]
  | chart x =>
    simp only [GasData.atomVal]
    rw [hang, exa_angleCut_ad g hs.frame]
  | covB x X D k j =>
    simp only [GasData.atomVal]
    rw [hang, hspin, hatt]
    have h1 : 𝒟.S.cov.bulk X.1 D.1 k (anchoredCfg (exa_two g h (𝒟.spins m P V u Z)) x) =
        𝒟.S.cov.bulk X.1 D.1 k (anchoredCfg (𝒟.spins m P V u Z) x) := hold.cov _ _ _ g h _
    rw [h1]
  | covW X D =>
    have h0 : ∀ k, 𝒟.S.cov.wind (m * 𝒟.L) X D k = 0 := hb
    simp only [GasData.atomVal, h0, Pi.zero_apply, tsum_zero, mul_zero]

end Atoms

end PCMMassGap
