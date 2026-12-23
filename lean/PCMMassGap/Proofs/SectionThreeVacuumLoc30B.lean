-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumFacts30B
public import PCMMassGap.Proofs.SectionThreeVacuumSets30B
public import PCMMassGap.Proofs.SectionThreeVacuumFrame30B
public import PCMMassGap.Proofs.SectionThreeVacuumKin30B
public import PCMMassGap.Proofs.SectionThreeGasExactId30B
public import PCMMassGap.Proofs.SectionThreeGasVac30B
public import PCMMassGap.Proofs.SectionThreeGasData30B
import Mathlib

/-!
# Section 3, the vacuum part: a vertex reads the output spins of its support only

The exact statements on the atoms of the integrated step hold for every state of the class. For the state without
errors and without seeds the letters are those of `StepModel`.

* `VacData.gas`: the data of the integrated step without errors.
* `VacData.gas_scales`: the inequalities between the scales hold in the regime.
* `letter_loc`: locality of the vertices with their cutoffs.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter

namespace VacData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : VacData M σ)

/-- The data of the integrated step for the state without errors. -/
noncomputable def gas (ch : LieChart M 𝒟.T) : GasData M σ :=
  { T := 𝒟.T, chart := ch, W := 1, D := 0, L := 𝒟.L, neL := 𝒟.neL, fam := 𝒟.fam, spec := 𝒟.spec, d0 := 𝒟.d0,
    Cadm := 𝒟.Cadm, P := 𝒟.P, H' := 𝒟.H', h := 𝒟.h, lists := 𝒟.lists, b := 𝒟.b, S := ClassState.zero M,
    N := ⟨fun _ => 0, fun _ _ _ => 0, fun _ => 0, fun _ _ => 0⟩ }

variable {𝒟} {ch : LieChart M 𝒟.T}

/-- The state without errors has all exact symmetries. -/
lemma gas_inv (h : 𝒟.lists.IsInvariant 𝒟.T) : exa_Inv (𝒟.gas ch) :=
  ⟨h, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

lemma gas_wind (m : ℕ) [NeZero m] : exa_WindLoc (𝒟.gas ch) m :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

/-- The letter of a vertex is an atom of the integrated step. -/
lemma gas_letter (m : ℕ) [NeZero m] (τ : ℝ) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim))
    (i : StepModel.VacIdx m 𝒟.L) :
    (𝒟.gas ch).atomVal m τ ∅ V u tag Z (.vac i) = Real.exp (-𝒟.cutV m V i Z) - 1 :=
  GasData.atomVal_vac_empty (𝒟.gas ch) m τ V u tag Z i

/-- Vertices with equal letters are equal. -/
lemma cutV_eq_of_letter {m m' : ℕ} [NeZero m] [NeZero m'] {V : TorusConfig M m} {V' : TorusConfig M m'}
    {i : StepModel.VacIdx m 𝒟.L} {i' : StepModel.VacIdx m' 𝒟.L} {Z Z'}
    (h : Real.exp (-𝒟.cutV m' V' i' Z') - 1 = Real.exp (-𝒟.cutV m V i Z) - 1) :
    𝒟.cutV m' V' i' Z' = 𝒟.cutV m V i Z := by
  have h1 : Real.exp (-𝒟.cutV m' V' i' Z') = Real.exp (-𝒟.cutV m V i Z) := by linarith
  exact neg_injective (Real.exp_injective h1)

end VacData

/-- An exponential of a length beats a power of the level, with a rate and a shift. -/
lemma eventually_mask_le (C a c : ℝ) (hc : 0 < c) (P : ℝ) (hP : 0 ≤ P) : ∀ᶠ H : ℝ in atTop, ∀ x : ℝ,
    c * levelRad H - a ≤ x → C ≤ terminalCutoff P H * Real.exp x := by
  filter_upwards [eventually_exp_rad_le (|C| * Real.exp a) hc (1 / 2), eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with H h1 hH hl x hx
  have h2 : H ^ (-(1 / 2 : ℝ)) ≤ terminalCutoff P H := by
    unfold terminalCutoff
    exact le_mul_of_one_le_right (Real.rpow_nonneg hH.le _) (Real.one_le_rpow hl hP)
  have h3 : Real.exp (c * levelRad H - a) ≤ Real.exp x := Real.exp_le_exp.mpr hx
  have h4 : |C| ≤ H ^ (-(1 / 2 : ℝ)) * Real.exp (c * levelRad H - a) := by
    have h5 : |C| = (|C| * Real.exp a * Real.exp (-(c * levelRad H))) * Real.exp (c * levelRad H - a) := by
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      rw [show a + (-(c * (levelRad H : ℝ)) + (c * levelRad H - a)) = 0 by ring, Real.exp_zero, mul_one]
    calc |C| = _ := h5
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  calc C ≤ |C| := le_abs_self C
    _ ≤ _ := h4
    _ ≤ _ := mul_le_mul h2 h3 (Real.exp_pos _).le ((Real.rpow_nonneg hH.le _).trans h2)

/-- **The inequalities between the scales of the exact statements hold in the regime.** -/
theorem VacData.gas_scales {M : PCMGroupRep} {hM : IsSimpleNonAbelianModel M}
    {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {K : O4Consts} {d0 σ : ℝ} :
    VacRegime M hM T K d0 σ fun 𝒟 _ => ∀ ch : LieChart M 𝒟.T, exa_Scales (𝒟.gas ch) := by
  refine VacRegime.of_frame 9600 fun fr hfr B hB => ⟨0, 0, fun Cadm P _ hP ε _ => ?_⟩
  have hL : 9600 ≤ fr.L := hfr.L_le
  have hm := fr.fam.hm_op
  have hshift : Tendsto (fun H' : ℝ => H' + blockGamma M fr.L) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have e1 := eventually_mask_le (2 * Real.sqrt M.repDim) (2 * (fr.fam.m_op / 8)) (fr.fam.m_op / 8 / 60) (by positivity) P hP
  have e2 := hshift.eventually
    (eventually_mask_le (2 * Real.sqrt M.repDim) 0 (fr.fam.m_op / 8) (by positivity) P hP)
  filter_upwards [nums_of_frame (σ := σ) hfr hB Cadm hP, e1, e2, eventually_le_levelRad (4000 * fr.L + 4000)] with
    H' hnum e1 e2 e3 h b lists lists' al ka hD
  have hN := hnum h b lists lists' al ka hD
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka
  intro ch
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
      -- one half of the product pays for the radius, the other half for the block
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

/-- Facts on the frame that the exact statements use. -/
theorem regime_loc (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts) (d0 : ℝ) {σ : ℝ} :
    VacRegime M hM T K d0 σ fun 𝒟 _ => IsLieFrame M 𝒟.T ∧ 𝒟.lists.IsInvariant 𝒟.T ∧
      (∀ (g : Fin 8) (p : Fin 𝒟.L × Fin 𝒟.L), 𝒟.spec.b_wt (vac_blk g p) = 𝒟.spec.b_wt p) ∧ 𝒟.R ≤ 2 * 𝒟.R' := by
  refine VacRegime.of_frame 0 fun fr hfr B hB => ⟨0, 0, fun Cadm P _ hP ε _ => ?_⟩
  filter_upwards [nums_of_frame (σ := σ) hfr hB Cadm hP] with H' hnum h b lists lists' al ka hD
  have hTe : fr.T = T := hfr.T_eq
  obtain ⟨hL, δ, hδ, hδ_le, hspec⟩ := hfr.spec_eq
  refine ⟨?_, hD.inv, fun g p => ?_, (hnum h b lists lists' al ka hD).R_le⟩
  · change IsLieFrame M fr.T
    rw [hTe]; exact hT
  · change fr.spec.b_wt (vac_blk g p) = fr.spec.b_wt p
    rw [hspec]
    exact vac_weight_blk fr.L g p

/-- The numerical kernels and the window covariance have finite range, so a vertex with its cutoffs reads the output
spins of its complete support only. -/
theorem letter_loc (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) : VacRegime M hM T K d0 σ fun 𝒟 _ =>
      ∀ (m : ℕ) [NeZero m], 2 ^ 12 * (𝒟.R' + 1) ≤ m → ∀ (i : StepModel.VacIdx m 𝒟.L) Z,
        DependsOnSites (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' i) fun V => 𝒟.cutV m V i Z := by
  refine ((VacData.gas_scales (hM := hM) (T := T) (K := K) (d0 := d0)).and (regime_loc M hM T hT K d0)).mono ?_
  rintro 𝒟 ε - ⟨hsc, hTe, hinv, hwt, hR⟩ m _ hm i Z V V' hVV
  obtain ⟨ch⟩ := exists_lieChart hTe
  have hper : 64 * (𝒟.gas ch).R ≤ m := by
    have h1 : (𝒟.gas ch).R = 𝒟.R := rfl
    rw [h1]; omega
  have hsupp : ∀ Y, exa_reg ((𝒟.gas ch).raw m (.vac i)) 𝒟.R' Y → Y ∈ StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' i := by
    rintro Y ⟨b, hb, hd⟩
    have h1 : b = StepModel.vacAnchor m i := Finset.mem_singleton.mp hb
    rw [mem_letterSupp, ← h1]; exact hd
  have hsame : exa_Same (𝒟 := 𝒟.gas ch) (m := m) ((𝒟.gas ch).raw m (.vac i)) 𝒟.R' ∅ ∅ V V' (fun _ => 1) (fun _ => 1)
      (fun _ => (⟨0, NeZero.pos _⟩, ⟨0, NeZero.pos _⟩)) (fun _ => (⟨0, NeZero.pos _⟩, ⟨0, NeZero.pos _⟩)) Z Z :=
    ⟨fun _ _ _ _ => Iff.rfl, fun Y hY => (hVV Y (hsupp Y hY)).symm, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have h1 := exa_atom_local (𝒟 := 𝒟.gas ch) (hsc ch) hper hwt (VacData.gas_inv hinv) (VacData.gas_wind m)
    (τ := 𝒟.t') (.vac i) (Rad := 𝒟.R') (by
      have h2 : exa_e (𝒟.gas ch) = 𝒟.R' / 60 := rfl
      rw [h2]; omega) (Finset.Subset.refl _) hsame
    (exa_Sim.exa_tauAg le_rfl (exa_same_ag (hsc ch) hper hwt hsame).V)
  exact (VacData.cutV_eq_of_letter
    ((VacData.gas_letter (ch := ch) m 𝒟.t' V' _ _ Z i).symm.trans (h1.trans (VacData.gas_letter m 𝒟.t' V _ _ Z i)))).symm

end PCMMassGap
