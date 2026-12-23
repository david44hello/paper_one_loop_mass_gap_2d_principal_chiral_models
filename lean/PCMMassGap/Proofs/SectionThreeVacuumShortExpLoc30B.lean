-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExpCut30B
public import PCMMassGap.Proofs.SectionThreeVacuumLoc30B
import Mathlib

/-!
# Section 3, the vacuum part: scales and locality in the regime with coefficient families

* `VacData.FrameOK`: the elementary facts on the frame and on the scales that hold for all data of `CoefRegime`.
* `vacx_cutV_local`: a vertex with its cutoffs reads the fluctuation on `regTor` only.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter

variable {M : PCMGroupRep} {σ : ℝ}

/-- Facts on the frame and on the scales. -/
structure VacData.FrameOK (𝒟 : VacData M σ) (β : ℝ) : Prop where
  lie : IsLieFrame M 𝒟.T
  inv : 𝒟.lists.IsInvariant 𝒟.T
  cap : 𝒟.lists.CapLe β
  turn : ∀ (g : Fin 8) (p : Fin 𝒟.L × Fin 𝒟.L), 𝒟.spec.b_wt (vac_blk g p) = 𝒟.spec.b_wt p
  weights : ∀ p, 𝒟.spec.b_wt p = smoothL5BumpWeight 𝒟.L p
  proj : Measurable fun cfg : (Fin 𝒟.L × Fin 𝒟.L) → M.G => 𝒟.spec.proj (blockMatrixMean M 𝒟.spec cfg)
  nums : 𝒟.Nums
  scales : ∀ ch : LieChart M 𝒟.T, exa_Scales (𝒟.gas ch)

/-- The facts hold for large `H'`, for every frame with a large block. -/
theorem vacx_frame_ok {hM : IsSimpleNonAbelianModel M} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hT : IsLieFrame M T) {K : O4Consts} {d0 : ℝ} {fr : VacFrame M} (hfr : fr.Ok hM T K d0 9600) {β : ℝ} (hβ : 1 ≤ β)
    (Cadm : ℝ) {P : ℝ} (hP : 0 ≤ P) : ∀ᶠ H' : ℝ in atTop, ∀ (h : ℕ) (b : ℝ) (lists lists' : CanonLists M σ) (al ka : ℝ),
      (fr.data Cadm P H' h b lists lists' al ka).Depth β → (fr.data Cadm P H' h b lists lists' al ka).FrameOK β := by
  have hL : 9600 ≤ fr.L := hfr.L_le
  have hm := fr.fam.hm_op
  have hTe : fr.T = T := hfr.T_eq
  obtain ⟨hL6, δ, hδ, hδ_le, hspec⟩ := hfr.spec_eq
  have hshift : Tendsto (fun H' : ℝ => H' + blockGamma M fr.L) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have e1 := eventually_mask_le (2 * Real.sqrt M.repDim) (2 * (fr.fam.m_op / 8)) (fr.fam.m_op / 8 / 60) (by positivity) P hP
  have e2 := hshift.eventually
    (eventually_mask_le (2 * Real.sqrt M.repDim) 0 (fr.fam.m_op / 8) (by positivity) P hP)
  filter_upwards [nums_of_frame (σ := σ) hfr hβ Cadm hP, e1, e2, eventually_le_levelRad (4000 * fr.L + 4000)] with
    H' hnum e1 e2 e3 h b lists lists' al ka hD
  have hN := hnum h b lists lists' al ka hD
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka
  refine ⟨?_, hD.inv, hD.cap, fun g p => ?_, fun p => ?_, ?_, hN, fun ch => ?_⟩
  · change IsLieFrame M fr.T
    rw [hTe]; exact hT
  · change fr.spec.b_wt (vac_blk g p) = fr.spec.b_wt p
    rw [hspec]
    exact vac_weight_blk fr.L g p
  · change fr.spec.b_wt p = _
    rw [hspec]; rfl
  · change Measurable fun cfg : (Fin fr.L × Fin fr.L) → M.G => fr.spec.proj (blockMatrixMean M fr.spec cfg)
    rw [hspec]
    exact smoothL5GroupObsSpec_proj_meas M hM fr.L hL6 δ hδ _
  have h1 : 4000 * fr.L + 4000 ≤ levelRad H' := by exact_mod_cast e3
  have h2 : levelRad H' ≤ levelRad (H' + blockGamma M fr.L) := hN.R'_le
  have h3 : levelRad (H' + blockGamma M fr.L) ≤ 2 * levelRad H' := hN.R_le
  have hmask : ∀ k : ℕ, (k : ℝ) / maskLen fr.fam = fr.fam.m_op / 8 * k := fun k => by
    unfold maskLen; field_simp
  refine ⟨?_, ?_, ?_, ?_, fun k hk => ?_, fun k hk => ?_, hN.t_pos, hN.t'_pos⟩
  · change 6 ≤ fr.L
    omega
  · change 4 * fr.L ≤ kernelRange (levelRad (H' + blockGamma M fr.L))
    unfold kernelRange; omega
  · change 3 ≤ levelRad H' / 60
    omega
  · change 40 * levelRad (H' + blockGamma M fr.L) + 2 * fr.L ≤ levelRad H' / 60 * fr.L
    set r := levelRad H' with hr
    have h4 : r ≤ 60 * (r / 60) + 59 := by omega
    have h5 : 80 * r + 2 * fr.L ≤ r / 60 * fr.L := by
      have h6 : 9600 * (r / 60) ≤ r / 60 * fr.L := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hL
      have h7 : 66 ≤ r / 60 := by omega
      have h8 : 66 * fr.L ≤ r / 60 * fr.L := Nat.mul_le_mul_right _ h7
      generalize r / 60 * fr.L = x at h6 h8 ⊢
      omega
    omega
  · replace hk : levelRad H' / 60 ≤ k + 1 := hk
    change 2 * Real.sqrt M.repDim ≤ terminalCutoff P H' * Real.exp ((k : ℝ) / maskLen fr.fam)
    refine e1 _ ?_
    rw [hmask]
    have h4 : (levelRad H' : ℝ) ≤ 60 * k + 120 := by
      have : levelRad H' ≤ 60 * k + 120 := by omega
      exact_mod_cast this
    nlinarith
  · change 2 * Real.sqrt M.repDim ≤ terminalCutoff P (H' + blockGamma M fr.L) * Real.exp ((k : ℝ) / maskLen fr.fam)
    refine e2 _ ?_
    rw [hmask, sub_zero]
    have h4 : ((levelRad (H' + blockGamma M fr.L) : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- **Locality in the fluctuation.** -/
theorem vacx_cutV_local {𝒟 : VacData M σ} {β : ℝ} (hF : 𝒟.FrameOK β) {m : ℕ} [NeZero m]
    (hm : 2 ^ 12 * (𝒟.R' + 1) ≤ m) (V : TorusConfig M m) (i : StepModel.VacIdx m 𝒟.L)
    (Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)) :
    𝒟.cutV m V i Z = 𝒟.cutV m V i (𝒟.cutZ m (StepModel.vacAnchor m i) Z) := by
  obtain ⟨ch⟩ := exists_lieChart hF.lie
  have hsc := hF.scales ch
  have hR := hF.nums.R_le
  have hper : 64 * (𝒟.gas ch).R ≤ m := by
    have h1 : (𝒟.gas ch).R = 𝒟.R := rfl
    rw [h1]; omega
  have hreg : ∀ Y, exa_reg ((𝒟.gas ch).raw m (.vac i)) 𝒟.R' Y → torusSiteDist m (StepModel.vacAnchor m i) Y ≤ 𝒟.R' := by
    rintro Y ⟨b, hb, hd⟩
    have h1 : b = StepModel.vacAnchor m i := Finset.mem_singleton.mp hb
    rw [← h1]; exact hd
  have hsame : exa_Same (𝒟 := 𝒟.gas ch) (m := m) ((𝒟.gas ch).raw m (.vac i)) 𝒟.R' ∅ ∅ V V (fun _ => 1) (fun _ => 1)
      (fun _ => (⟨0, NeZero.pos _⟩, ⟨0, NeZero.pos _⟩)) (fun _ => (⟨0, NeZero.pos _⟩, ⟨0, NeZero.pos _⟩)) Z
      (𝒟.cutZ m (StepModel.vacAnchor m i) Z) :=
    ⟨fun _ _ _ _ => Iff.rfl, fun Y _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun x hx a => by
      exact VacData.cutZ_of_mem (𝒟 := 𝒟) (p := (x, a)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreg _ hx⟩) Z⟩
  have h1 := exa_atom_local (𝒟 := 𝒟.gas ch) hsc hper hF.turn (VacData.gas_inv hF.inv) (VacData.gas_wind m)
    (τ := 𝒟.t') (.vac i) (Rad := 𝒟.R') (by
      have h2 : exa_e (𝒟.gas ch) = 𝒟.R' / 60 := rfl
      rw [h2]; omega) (Finset.Subset.refl _) hsame
    (exa_Sim.exa_tauAg le_rfl (exa_same_ag hsc hper hF.turn hsame).V)
  exact (VacData.cutV_eq_of_letter
    ((VacData.gas_letter (ch := ch) m 𝒟.t' V _ _ _ i).symm.trans (h1.trans (VacData.gas_letter m 𝒟.t' V _ _ Z i)))).symm

end PCMMassGap
