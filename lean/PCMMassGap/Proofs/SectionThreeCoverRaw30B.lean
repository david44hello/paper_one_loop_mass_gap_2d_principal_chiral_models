-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCoverReassembly30B
public import PCMMassGap.Proofs.SectionThreeCoverSizes30B
import Mathlib

/-!
# Section 3, the cover at a high level

`raw_step_of_large`: the constants of the exact reassembly. The support exponent is at least `2 ^ 15` for
the given families, `2 ^ 14` for the new errors before their supports are made invariant, and `2 ^ 10` at the
end. Only the inequality `2 ^ 15 ≤ gasExponent` is used.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Classical

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ}
  {Cadm P H : ℝ}

lemma ErrFamily.Reg.mono_cap {A cap cap' : ℝ} {F : ErrFamily M} (h : F.Reg T L Cadm P H A cap)
    (hc : cap ≤ cap') : F.Reg T L Cadm P H A cap' := by
  obtain ⟨N, h1, h2, h3⟩ := h.bulk_bound
  refine ⟨h.bulk_shape, h.bulk_local, h.bulk_meas, h.bulk_spin, h.bulk_square,
    ⟨N, h1, h2, fun S => (h3 S).trans hc⟩, h.wind_shape, h.wind_local, h.wind_meas, fun n _ hn o => ?_⟩
  obtain ⟨N', k1, k2, k3⟩ := h.wind_bound n hn o
  exact ⟨N', k1, k2, fun S => (k3 S).trans hc⟩

lemma CovFamily.Reg.mono_cap {A cap cap' : ℝ} {G : CovFamily M} (h : G.Reg L Cadm H A cap)
    (hc : cap ≤ cap') : G.Reg L Cadm H A cap' := by
  obtain ⟨N, h1, h2, h3⟩ := h.bulk_bound
  refine ⟨h.bulk_shape, h.bulk_local, h.bulk_meas, h.bulk_spin, h.bulk_square,
    ⟨N, h1, h2, fun S => (h3 S).trans hc⟩, h.wind_shape, h.wind_local, h.wind_meas, fun n _ hn => ?_⟩
  obtain ⟨N', k1, k2, k3⟩ := h.wind_bound n hn
  exact ⟨N', k1, k2, fun x S => (k3 x S).trans hc⟩

/-- The identity of the reassembly for all configurations of one torus. -/
theorem raw_identity {R : ℕ} (hRdef : R = levelRad H) {t A w η : ℝ} (hA : 0 ≤ A) (hw : 0 ≤ w) (hη : 0 ≤ η) (hR : 1 ≤ levelRad H)
    (hwK : 8 * siteConst (levelRad H) * (w + w) ≤ 1) (hηK : 8 * siteConst (levelRad H) * η ≤ 1)
    {A' : ℝ} (hAA : A + 1 ≤ A') {Gs : CovFamily M} (hGs : Gs.Reg L Cadm H A' w) {E : ActPair M}
    (hE : E.Reg (levelRad H) (LevelPeriod M L Cadm H) (A + 1) η) {m : ℕ} [NeZero m]
    (hm : LevelPeriod M L Cadm H m) (V : TorusConfig M m) (reg : Finset (TorusSite m) → ℝ) (K₀ : ℝ)
    (h : ∀ U : Finset (TorusSite m), (∀ X : Finset (TorusSite m), Disjoint X U → GoodOnTorus M m t X V) →
      gasZ (fun X => if Disjoint X U then reg X else 0) = K₀ *
        Real.exp (-∑ X ∈ (Finset.univ : Finset (Finset (TorusSite m))).filter (fun X => ¬Disjoint X U),
          ∑' s : ℕ, E.tor m ((X, ∅), s) V)) :
    gasSum reg (Gs.torusWeight R m V) (badBonds M m t V) = K₀ *
      mandatorySum (((joinAct (covAct R Gs) E).toCov R).torusWeight R m V) (badBonds M m t V) := by
  subst hRdef
  have hcov := covAct_reg hGs hAA hw
  obtain ⟨-, hid⟩ := joined_cover_identity hA (add_nonneg hw hw) hη hR hwK hηK hcov hE
  rw [← hid m hm V, gasSum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Γ hΓ => ?_
  have hΓ' := (Finset.mem_filter.mp hΓ).2
  have hprod : ∏ γ ∈ Γ, Gs.torusWeight (levelRad H) m V γ.1 γ.2 =
      ∏ γ ∈ Γ, ∑' s : ℕ, (covAct (levelRad H) Gs).tor m (γ, s) V :=
    Finset.prod_congr rfl fun γ _ => torusWeight_eq hGs (by linarith) hR m hm V γ.1 γ.2
  rw [hprod]
  by_cases h0 : ∏ γ ∈ Γ, ∑' s : ℕ, (covAct (levelRad H) Gs).tor m (γ, s) V = 0
  · rw [h0, zero_mul, zero_mul, mul_zero]
  · have hB : ∀ γ ∈ Γ, TorBondsIn γ.2 γ.1 := by
      intro γ hγ
      have h1 := Finset.prod_ne_zero_iff.mp h0 γ hγ
      obtain ⟨s, hs⟩ : ∃ s : ℕ, (covAct (levelRad H) Gs).tor m (γ, s) V ≠ 0 := by
        by_contra h; push Not at h
        exact h1 (by simp only [h, tsum_zero])
      exact (hcov.tor_shape m hm _ V hs).2.2.1
    rw [h (Γ.biUnion Prod.fst) fun X hX => good_of_disjoint_cover t V hΓ' hB hX]
    ring

/-- The size conditions in the form used below. -/
lemma raw_numbers {K u v f e₀ : ℝ} (hK : 1 ≤ K) (hu : 0 ≤ u) (hvu : v ≤ u)
    (hfu : f ≤ u) (he : e₀ ≤ 3 * f) (h : 20000 * K ^ 2 * u ≤ 1) :
    512 * K * (33 * K * v) ≤ 1 ∧ K * (K * v + 32 * K * v) ≤ 1 ∧
    K * ((K * v + 32 * K * v) + (K * f + 32 * K * f)) ≤ 1 ∧
    8 * K * (((K * v + 32 * K * v) + (K * f + 32 * K * f)) +
      ((K * u + 32 * K * u) + (K * e₀ + 32 * K * e₀) +
        ((K * v + 32 * K * v) + (K * f + 32 * K * f) + (K * v + 32 * K * v)))) ≤ 1 := by
  have hK2 : 0 ≤ K ^ 2 := by positivity
  have h1 : K ^ 2 * v ≤ K ^ 2 * u := mul_le_mul_of_nonneg_left hvu hK2
  have h2 : K ^ 2 * f ≤ K ^ 2 * u := mul_le_mul_of_nonneg_left hfu hK2
  have h3 : K ^ 2 * e₀ ≤ K ^ 2 * (3 * f) := mul_le_mul_of_nonneg_left he hK2
  have h4 : 0 ≤ K ^ 2 * u := mul_nonneg hK2 hu
  have h5 : 20000 * (K ^ 2 * u) ≤ 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- **The exact reassembly at a high level.** -/
theorem raw_step_of_large (G_kp : KoteckyPreissFacts) {ε₁ ε₂ : ℝ} (hε₂ : 0 < ε₂) (hε₂1 : ε₂ ≤ 1)
    (hε : 6 * ε₂ ≤ ε₁) (hP : 4 ≤ P) (hH1 : 1 < H) (hR : 1 ≤ levelRad H) (hH3 : Real.exp 3 ≤ H)
    (hs1 : 20000 * siteConst (levelRad H) ^ 2 * H ^ (-(1 / 4 : ℝ)) ≤ 1)
    (hs2 : anchorConst (levelRad H) * 2 ^ 18 * 1089 * siteConst (levelRad H) ^ 3 * H ^ (-(2 / 5 : ℝ)) ≤ 1)
    (hs3 : 16 * siteConst (levelRad H) * H ^ (-(1 : ℝ)) ≤ 1) {Kv Fr F C : ErrFamily M} {Gs : CovFamily M}
    (hKv : Kv.Reg T L Cadm P H gasExponent (H ^ (-(2 / 5 : ℝ))))
    (hFr : Fr.Reg T L Cadm P H gasExponent (ε₂ * errCap H))
    (hF : F.Reg T L Cadm P H gasExponent (ε₂ * errCap H))
    (hC : C.IsCorrection L Cadm P H gasExponent (H ^ (-(1 / 4 : ℝ))))
    (hGs : Gs.Reg L Cadm H gasExponent (seedCap P H)) :
    ∃ (F₂ : ErrFamily M) (G₂ : CovFamily M),
      F₂.Reg T L Cadm P H rawExponent (ε₁ * errCap H) ∧ F₂.SquareShape ∧
      G₂.Reg L Cadm H rawExponent (rawCovCap P H) ∧
      ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m →
      ∀ (act : TorusConfig M m → ℝ) (c0 : ℝ),
        (∀ V : TorusConfig M m, Real.log (gasSum (Bond := TorusBond m)
            (maskedReg M m (terminalCutoff P H) V (Kv.setWeight (levelRad H) m V)) (fun _ _ => 0) ∅) =
          c0 - (act V + F.torusSum (levelRad H) m (terminalCutoff P H) V +
            C.bareSum (levelRad H) m V)) →
        ∀ V : TorusConfig M m,
          gasSum (maskedReg M m (terminalCutoff P H) V fun X =>
              Kv.setWeight (levelRad H) m V X + Fr.setWeight (levelRad H) m V X)
              (Gs.torusWeight (levelRad H) m V) (badBonds M m (terminalCutoff P H) V) =
            Real.exp c0 * Real.exp (-act V - F₂.torusSum (levelRad H) m (terminalCutoff P H) V) *
              mandatorySum (G₂.torusWeight (levelRad H) m V) (badBonds M m (terminalCutoff P H) V) := by
  have hH0 : 0 < H := by linarith
  have ht := terminalCutoff_pos (P := P) hH1
  have hK := one_le_siteConst (levelRad H)
  -- the caps
  obtain ⟨capv, hcapv⟩ : ∃ x, x = H ^ (-(2 / 5 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ x, x = H ^ (-(1 / 4 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨capf, hcapf⟩ : ∃ x, x = ε₂ * errCap H := ⟨_, rfl⟩
  have hv0 : 0 < capv := by rw [hcapv]; exact Real.rpow_pos_of_pos hH0 _
  have hu0 : 0 < u := by rw [hu]; exact Real.rpow_pos_of_pos hH0 _
  have herr0 : 0 < errCap H := Real.rpow_pos_of_pos hH0 _
  have hf0 : 0 < capf := by rw [hcapf]; exact mul_pos hε₂ herr0
  have hvu : capv ≤ u := by
    rw [hcapv, hu]; exact Real.rpow_le_rpow_of_exponent_le hH1.le (by norm_num)
  have hfv : capf ≤ capv := by
    have h1 : errCap H ≤ H ^ (-(2 / 5 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hH1.le (by norm_num)
    rw [hcapf, hcapv]
    exact (mul_le_of_le_one_left herr0.le hε₂1).trans h1
  rw [← hcapv] at hKv hs2
  rw [← hcapf] at hFr hF
  rw [← hu] at hC hs1
  -- the connected sums with a new polymer
  have hD0 : 0 ≤ diffCap (levelRad H) capv capf := by
    unfold diffCap
    have := anchorConst_nonneg (levelRad H)
    positivity
  have hDf : diffCap (levelRad H) capv capf ≤ capf := by
    have h1 : diffCap (levelRad H) capv capf =
        (anchorConst (levelRad H) * 2 ^ 18 * 1089 * siteConst (levelRad H) ^ 3 * capv) * capf := by
      unfold diffCap; ring
    rw [h1]; exact mul_le_of_le_one_left hf0.le hs2
  obtain ⟨capE, hcapE⟩ : ∃ x, x = capf + capf + diffCap (levelRad H) capv capf := ⟨_, rfl⟩
  have hE0 : 0 ≤ capE := by rw [hcapE]; linarith
  have hE3 : capE ≤ 3 * capf := by rw [hcapE]; linarith
  obtain ⟨n1, n2, n3, n4⟩ := raw_numbers hK hu0.le hvu (hfv.trans hvu) hE3 hs1
  have hraw : rawExponent = 1024 := by unfold rawExponent; norm_num
  have hgas : (32768 : ℝ) ≤ gasExponent := by unfold gasExponent; norm_num
  obtain ⟨A₀, hA₀⟩ : ∃ x, x = gasExponent := ⟨_, rfl⟩
  rw [← hA₀] at hKv hFr hF hC hGs hgas
  have hD := diffErr_reg G_kp (B := 16384) hKv hFr hR ht hf0 hfv n1 (by linarith)
  have he : (rawErr (levelRad H) Kv Fr F).Reg T L Cadm P H 16384 capE := by
    rw [hcapE]
    exact (hF.sub (A := A₀) hFr le_rfl le_rfl).sub hD (by linarith) le_rfl
  -- invariant supports
  have hF₂ := orbitFam_reg he hE0 (A := 1024) (by norm_num) (by norm_num) ht
  have hO := orbitCorr_isCorrection he hE0 (A := 2048) (by norm_num) ht
  -- the letters
  have hv := errAct_reg (masked_bdd hKv ht) (A := 1026) (by linarith) hv0.le hR
  have hf := errAct_reg (masked_bdd hFr ht) (A := 1026) (by linarith) hf0.le hR
  have hw : (maskedPair (levelRad H) (terminalCutoff P H) Kv Fr).Reg (levelRad H)
      (LevelPeriod M L Cadm H) 1026 _ := hv.add hf
  have hνv : 0 ≤ siteConst (levelRad H) * capv + 32 * siteConst (levelRad H) * capv := by positivity
  have hνw : 0 ≤ (siteConst (levelRad H) * capv + 32 * siteConst (levelRad H) * capv) +
      (siteConst (levelRad H) * capf + 32 * siteConst (levelRad H) * capf) := by positivity
  have hv' := hv.mono (A := 1025 + 1) (by norm_num) le_rfl
  have hw' := hw.mono (A := 1025 + 1) (by norm_num) le_rfl
  have hcC := errAct_reg hC.bdd (A := 1025) (by linarith) hu0.le hR
  have hcO := errAct_reg hO.bdd (A := 1025) (by norm_num) hE0 hR
  have hbad := badAct_reg (fun m hm => levelPeriod_four_le hm) (terminalCutoff P H)
    ((clusAct_reg G_kp (j := 2) (by norm_num) hνw n3 hw').add
      (clusAct_reg G_kp (j := 2) (by norm_num) hνv n2 hv').neg)
  have hcorr : (rawCorr (levelRad H) (terminalCutoff P H) Kv Fr C (rawErr (levelRad H) Kv Fr F)).Reg
      (levelRad H) (LevelPeriod M L Cadm H) 1025 _ := (hcC.add hcO).add hbad.neg
  have hlet : (rawLetters (levelRad H) (terminalCutoff P H) Kv Fr C (rawErr (levelRad H) Kv Fr F)).Reg
      (levelRad H) (LevelPeriod M L Cadm H) 1025 _ :=
    (clusAct_reg G_kp (j := 1) le_rfl hνw n3 hw').add hcorr
  -- the seeds
  obtain ⟨hs4, hs5⟩ := seedCap_le hP hH3
  have hseed0 : 0 ≤ seedCap P H := (Real.exp_pos _).le
  have hwK : 8 * siteConst (levelRad H) * (seedCap P H + seedCap P H) ≤ 1 := by
    have h1 : siteConst (levelRad H) * seedCap P H ≤ siteConst (levelRad H) * H ^ (-(1 : ℝ)) :=
      mul_le_mul_of_nonneg_left hs4 (by linarith)
    linarith
  have hη0 : 0 ≤ ((siteConst (levelRad H) * capv + 32 * siteConst (levelRad H) * capv) +
      (siteConst (levelRad H) * capf + 32 * siteConst (levelRad H) * capf)) +
      ((siteConst (levelRad H) * u + 32 * siteConst (levelRad H) * u) +
        (siteConst (levelRad H) * capE + 32 * siteConst (levelRad H) * capE) +
        ((siteConst (levelRad H) * capv + 32 * siteConst (levelRad H) * capv) +
          (siteConst (levelRad H) * capf + 32 * siteConst (levelRad H) * capf) +
          (siteConst (levelRad H) * capv + 32 * siteConst (levelRad H) * capv))) := by positivity
  have hlet' := hlet.mono (A := 1024 + 1) (by norm_num) le_rfl
  have hGcov := (joined_cover_identity (A := 1024) (by norm_num) (add_nonneg hseed0 hseed0) hη0 hR hwK n4
    (covAct_reg hGs (A := 1024 + 1) (by linarith) hseed0) hlet').1
  refine ⟨orbitFam (levelRad H) (rawErr (levelRad H) Kv Fr F), (joinAct (covAct (levelRad H) Gs)
    (rawLetters (levelRad H) (terminalCutoff P H) Kv Fr C (rawErr (levelRad H) Kv Fr F))).toCov
      (levelRad H), ?_, orbitFam_square _ _, ?_, fun m _ hm act c0 h V => ?_⟩
  · rw [hraw]
    refine hF₂.mono_cap ?_
    have h1 : 6 * (ε₂ * errCap H) ≤ ε₁ * errCap H := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hε herr0.le
    rw [← hcapf] at h1
    linarith
  · rw [hraw]
    exact hGcov.mono_cap (by linarith)
  · refine raw_identity rfl (A := 1024) (by norm_num) hseed0 hη0 hR hwK n4 (A' := A₀) (by linarith)
      hGs hlet' hm V _ _ fun U hU => ?_
    exact raw_exponent G_kp hKv hFr hF hD he (by norm_num) (by linarith) hf0.le hf0.le hD0 ht hR hC hO
      (by norm_num) (A₁ := 1026) (by norm_num) hv hνv n2 hw hνw n3 (hcorr.mono (by norm_num) le_rfl) hm V
      (h V) hU

end PCMMassGap
