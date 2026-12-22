-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCoverFam30B
import Mathlib

/-!
# Section 3, the cover: a cover absorbs corrections

`joined_cover_identity` is the general form: the labels of `E` that meet the cover are joined to it.
`cover_absorb_of_large` applies it to corrections. A correction that does not meet the cover contains no bad
bond, so it is zero.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Classical

lemma mandatorySum_eq {Site Bond : Type*} [Fintype Site] [DecidableEq Site] [Fintype Bond]
    [DecidableEq Bond] (k : Finset Site → Finset Bond → ℝ) (Bad : Finset Bond) :
    mandatorySum k Bad = ∑ Γ ∈ (Finset.univ : Finset (Finset Site × Finset Bond)).powerset.filter
      (IsCoverFamily Bad), ∏ γ ∈ Γ, k γ.1 γ.2 := by
  unfold mandatorySum
  rw [Finset.powerset_univ]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext Γ; simp only [Finset.mem_filter, IsCoverFamily]

/-- The radius of a level is as large as we want. -/
lemma exists_levelRad_ge (k : ℕ) : ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ H : ℝ, H₀ ≤ H → k ≤ levelRad H := by
  refine ⟨Real.exp (k + 1), Real.one_lt_exp_iff.mpr (by positivity), fun H hH => ?_⟩
  have h0 : 0 < H := (Real.exp_pos _).trans_le hH
  have h1 : (k : ℝ) + 1 ≤ Real.log H := (Real.le_log_iff_exp_le h0).mpr hH
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : (k : ℝ) ≤ Real.log H ^ 2 := by nlinarith
  exact_mod_cast h2.trans (Nat.le_ceil _)

lemma siteConst_le {R : ℕ} (hR : 1 ≤ R) : siteConst R ≤ 289 * (R : ℝ) ^ 2 := by
  unfold siteConst
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  push_cast
  nlinarith

lemma levelPeriod_four_le {M : PCMGroupRep} {L : ℕ} {Cadm H : ℝ} {m : ℕ}
    (hm : LevelPeriod M L Cadm H m) : 4 ≤ m := by
  obtain ⟨⟨p, hp, rfl⟩, -⟩ := hm
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp

/-- **Joining letters to a cover.** The labels of `E` that meet the cover are joined to it. -/
theorem joined_cover_identity {M : PCMGroupRep} {L : ℕ} {Cadm H A w η : ℝ} {G E : ActPair M}
    (hA : 0 ≤ A) (hw : 0 ≤ w) (hη : 0 ≤ η) (hR : 1 ≤ levelRad H)
    (hwK : 8 * siteConst (levelRad H) * w ≤ 1) (hηK : 8 * siteConst (levelRad H) * η ≤ 1)
    (hG : G.Reg (levelRad H) (LevelPeriod M L Cadm H) (A + 1) w)
    (hE : E.Reg (levelRad H) (LevelPeriod M L Cadm H) (A + 1) η) :
    ((joinAct G E).toCov (levelRad H)).Reg L Cadm H A (2 * w) ∧
    ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m → ∀ (V : TorusConfig M m) (Bad : Finset (TorusBond m)),
      ∑ Γ ∈ (Finset.univ : Finset (Finset (TorusSite m) × Finset (TorusBond m))).powerset.filter
          (IsCoverFamily Bad),
        (∏ γ ∈ Γ, ∑' s : ℕ, G.tor m (γ, s) V) *
          Real.exp (-∑ X ∈ (Finset.univ : Finset (Finset (TorusSite m))).filter
            (fun X => ¬Disjoint X (Γ.biUnion Prod.fst)), ∑' s : ℕ, E.tor m ((X, ∅), s) V) =
        mandatorySum (((joinAct G E).toCov (levelRad H)).torusWeight (levelRad H) m V) Bad := by
  have hJ := joinAct_reg hA hw hη hwK hηK hG hE
  have hcov := toCov_reg hJ joinAct_cover.1 joinAct_cover.2
  refine ⟨hcov, fun m _ hm V Bad => ?_⟩
  rw [joinAct_identity hA hw hη hwK hηK hG hE m hm V Bad]
  congr 1
  funext S D
  rw [torusWeight_eq hcov hA hR m hm V S D]
  exact tsum_congr fun s => (covAct_toCov hJ hm (levelPeriod_four_le hm) ((S, D), s) V).symm

/-- Activities of corrections vanish on supports without bad bonds. -/
lemma errAct_eq_zero_of_good {M : PCMGroupRep} {L : ℕ} {Cadm P H A cap : ℝ} {C : ErrFamily M}
    (hC : C.IsCorrection L Cadm P H A cap) {m : ℕ} [NeZero m] (hm : LevelPeriod M L Cadm H m)
    {X : Finset (TorusSite m)} {V : TorusConfig M m} (h : GoodOnTorus M m (terminalCutoff P H) X V)
    (s : ℕ) : (errAct (levelRad H) C).tor m ((X, ∅), s) V = 0 := by
  simp only [errAct, anchoredAct]
  split_ifs with hs
  · refine Finset.sum_eq_zero fun o ho => ?_
    have hg := (Finset.mem_filter.mp ho).2
    split_ifs with hD
    · refine hC.bulk_bad _ _ _ fun e h1 h2 => ?_
      have h3 : ((liftLabel o ((X, (∅ : Finset (TorusBond m))), s)).1.1).image (torMap o) = X :=
        congrArg (fun l => l.1.1) hg
      rw [← torusBondChord_torBond]
      refine h _ ?_ ?_
      · rw [← h3]; exact Finset.mem_image_of_mem _ h1
      · rw [← torMap_tip, ← h3]; exact Finset.mem_image_of_mem _ h2
    · rfl
  · rw [errWind_eq, ite_eq_left rfl]
    exact Finset.sum_eq_zero fun o _ => hC.wind_bad m hm o X s V h

/-- A set that does not meet the supports of a cover of the bad bonds is good. -/
lemma good_of_disjoint_cover {M : PCMGroupRep} {m : ℕ} [NeZero m] (t : ℝ) (V : TorusConfig M m)
    {Γ : Finset (Finset (TorusSite m) × Finset (TorusBond m))} (hΓ : IsCoverFamily (badBonds M m t V) Γ)
    (hB : ∀ γ ∈ Γ, TorBondsIn γ.2 γ.1) {X : Finset (TorusSite m)}
    (hX : Disjoint X (Γ.biUnion Prod.fst)) : GoodOnTorus M m t X V := by
  refine goodOnTorus_of_no_bad t V fun e he heX => ?_
  rw [← hΓ.2.2.2] at he
  obtain ⟨γ, hγ, heγ⟩ := Finset.mem_biUnion.mp he
  exact Finset.disjoint_left.mp hX heX (Finset.mem_biUnion.mpr ⟨γ, hγ, (hB γ hγ e heγ).1⟩)

/-- **A cover absorbs corrections, at a level with large radius.** -/
theorem cover_absorb_of_large {M : PCMGroupRep} {L : ℕ} {Cadm P H A A' w η : ℝ} (hA : 0 ≤ A)
    (hAA : A + 2 ≤ A') (hR : 100 ≤ levelRad H) (hw : 0 ≤ w) (hwR : w * (levelRad H : ℝ) ^ 8 ≤ 1)
    (hη : 0 ≤ η) (hηR : η * (levelRad H : ℝ) ^ 8 ≤ 1) {G : CovFamily M} {C : ErrFamily M}
    (hG : G.Reg L Cadm H A' w) (hC : C.IsCorrection L Cadm P H A' η) :
    ∃ G' : CovFamily M, G'.Reg L Cadm H A (4 * w) ∧
      ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m → ∀ V : TorusConfig M m,
        mandatorySum (G.torusWeight (levelRad H) m V) (badBonds M m (terminalCutoff P H) V) *
            Real.exp (-C.bareSum (levelRad H) m V) =
          mandatorySum (G'.torusWeight (levelRad H) m V) (badBonds M m (terminalCutoff P H) V) := by
  have hR1 : 1 ≤ levelRad H := by omega
  have hRr : (100 : ℝ) ≤ (levelRad H : ℝ) := by exact_mod_cast hR
  have hK := siteConst_le hR1
  have hK1 := one_le_siteConst (levelRad H)
  set r : ℝ := (levelRad H : ℝ) with hr
  set K : ℝ := siteConst (levelRad H) with hKdef
  have hcovreg := covAct_reg hG (A := A + 1) (by linarith) hw
  have herrreg := errAct_reg hC.bdd (A := A + 1) (by linarith) hη hR1
  -- the two smallness conditions
  have h4 : (10 : ℝ) ^ 8 ≤ r ^ 4 := by
    calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
      _ ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hRr 4
  have hsmall : ∀ u : ℝ, 0 ≤ u → u * r ^ 8 ≤ 1 → 264 * K ^ 2 * u ≤ 1 := by
    intro u hu hur
    have h5 : K ^ 2 ≤ (289 * r ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hK 2
    have h6 : 264 * K ^ 2 * u ≤ 264 * (289 * r ^ 2) ^ 2 * u :=
      mul_le_mul_of_nonneg_right (by linarith) hu
    have h7 : (10 : ℝ) ^ 8 * (r ^ 4 * u) ≤ 1 := by
      calc (10 : ℝ) ^ 8 * (r ^ 4 * u) ≤ r ^ 4 * (r ^ 4 * u) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = u * r ^ 8 := by ring
        _ ≤ 1 := hur
    calc 264 * K ^ 2 * u ≤ 264 * (289 * r ^ 2) ^ 2 * u := h6
      _ = 22049544 * (r ^ 4 * u) := by ring
      _ ≤ 1 := by linarith
  have hwK : 8 * K * (w + w) ≤ 1 := by
    have h5 := hsmall w hw hwR
    have h6 : K * w ≤ K ^ 2 * w := mul_le_mul_of_nonneg_right (by nlinarith) hw
    nlinarith
  have hηK : 8 * K * (K * η + 32 * K * η) ≤ 1 := by
    have h5 := hsmall η hη hηR
    linarith [show 8 * K * (K * η + 32 * K * η) = 264 * K ^ 2 * η by ring]
  obtain ⟨hreg, hid⟩ := joined_cover_identity hA (by linarith) (by positivity) hR1 hwK hηK hcovreg herrreg
  refine ⟨_, by rwa [show 2 * (w + w) = 4 * w by ring] at hreg, fun m _ hm V => ?_⟩
  rw [← hid m hm V, mandatorySum_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Γ hΓ => ?_
  have hΓ' := (Finset.mem_filter.mp hΓ).2
  have hprod : ∏ γ ∈ Γ, G.torusWeight (levelRad H) m V γ.1 γ.2 =
      ∏ γ ∈ Γ, ∑' s : ℕ, (covAct (levelRad H) G).tor m (γ, s) V :=
    Finset.prod_congr rfl fun γ _ => torusWeight_eq hG (by linarith) hR1 m hm V γ.1 γ.2
  rw [hprod]
  by_cases h0 : ∏ γ ∈ Γ, ∑' s : ℕ, (covAct (levelRad H) G).tor m (γ, s) V = 0
  · rw [h0, zero_mul, zero_mul]
  · congr 2
    rw [bareSum_eq hC.bdd (by linarith) hR1 m hm V, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun X => ¬Disjoint X (Γ.biUnion Prod.fst))]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun X => ¬¬Disjoint X (Γ.biUnion Prod.fst)),
      add_zero]
    intro X hX
    have hX' := not_not.mp (Finset.mem_filter.mp hX).2
    have hB : ∀ γ ∈ Γ, TorBondsIn γ.2 γ.1 := by
      intro γ hγ
      have h1 := Finset.prod_ne_zero_iff.mp h0 γ hγ
      obtain ⟨s, hs⟩ : ∃ s : ℕ, (covAct (levelRad H) G).tor m (γ, s) V ≠ 0 := by
        by_contra h; push Not at h
        exact h1 (by simp only [h, tsum_zero])
      exact (hcovreg.tor_shape m hm _ V hs).2.2.1
    have hgood := good_of_disjoint_cover (terminalCutoff P H) V hΓ' hB hX'
    simp only [errAct_eq_zero_of_good hC hm hgood, tsum_zero]

end PCMMassGap
