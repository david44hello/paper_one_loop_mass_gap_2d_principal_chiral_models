-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCoverDiffReg30B
public import PCMMassGap.Proofs.SectionThreeCoverGas30B
import Mathlib

/-!
# Section 3, the cover: the exact identity

`v1.tex` lines 1132-1165, `[SharpO4, (5.30)]`. The gas of all polymers is written as a constant times
`exp(-act - F₂)` times a cover.

* `rawErr`: the new error family before its supports are made invariant: `F`, minus the first-order part of
  `Fr`, minus the connected sums with at least two polymers and at least one from `Fr`.
* `rawLetters`: the letters that are joined to the seeded polymers: the connected sums removed near the seeds,
  and all corrections.
* `raw_identity`: the identity on one torus.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Classical MeasureTheory

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ}
  {Cadm P H : ℝ}

/-! ### 1. Differences of error families -/

/-- Difference of two error families. -/
def subErr (F G : ErrFamily M) : ErrFamily M where
  bulk X s q := F.bulk X s q - G.bulk X s q
  wind n o X s V := F.wind n o X s V - G.wind n o X s V

lemma sum_exp_mono {ι : Type*} {A A' cap : ℝ} (hA : A ≤ A') {s : ι → ℕ} {N : ι → ℝ} (hN : ∀ i, 0 ≤ N i)
    (h : ∀ S : Finset ι, ∑ l ∈ S, Real.exp (A' * s l) * N l ≤ cap) (S : Finset ι) :
    ∑ l ∈ S, Real.exp (A * s l) * N l ≤ cap :=
  (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))) (hN l)).trans (h S)

lemma sum_exp_add {ι : Type*} {A cap cap' : ℝ} {s : ι → ℕ} {N N' : ι → ℝ}
    (h : ∀ S : Finset ι, ∑ l ∈ S, Real.exp (A * s l) * N l ≤ cap)
    (h' : ∀ S : Finset ι, ∑ l ∈ S, Real.exp (A * s l) * N' l ≤ cap') (S : Finset ι) :
    ∑ l ∈ S, Real.exp (A * s l) * (N l + N' l) ≤ cap + cap' := by
  have h1 : ∑ l ∈ S, Real.exp (A * s l) * (N l + N' l) =
      ∑ l ∈ S, Real.exp (A * s l) * N l + ∑ l ∈ S, Real.exp (A * s l) * N' l := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => mul_add _ _ _
  rw [h1]; exact add_le_add (h S) (h' S)

theorem ErrFamily.Reg.sub {A A₁ A₂ cap cap' : ℝ} {F G : ErrFamily M} (hF : F.Reg T L Cadm P H A₁ cap)
    (hG : G.Reg T L Cadm P H A₂ cap') (h1 : A ≤ A₁) (h2 : A ≤ A₂) :
    (subErr F G).Reg T L Cadm P H A (cap + cap') := by
  have key : ∀ {α : Type} {f g : α → ℝ}, (fun x => f x - g x) ≠ 0 → f ≠ 0 ∨ g ≠ 0 := by
    intro α f g h
    by_contra h0; push Not at h0
    exact h (by rw [h0.1, h0.2]; funext x; simp)
  constructor
  · exact fun X s h => (key h).elim (hF.bulk_shape X s) (hG.bulk_shape X s)
  · exact fun X s q q' h => congrArg₂ (· - ·) (hF.bulk_local X s q q' h) (hG.bulk_local X s q q' h)
  · exact fun X s => (hF.bulk_meas X s).sub (hG.bulk_meas X s)
  · exact fun X s u v q => congrArg₂ (· - ·) (hF.bulk_spin X s u v q) (hG.bulk_spin X s u v q)
  · exact fun X s g q => congrArg₂ (· - ·) (hF.bulk_square X s g q) (hG.bulk_square X s g q)
  · obtain ⟨N, a1, a2, a3⟩ := hF.bulk_bound
    obtain ⟨N', b1, b2, b3⟩ := hG.bulk_bound
    exact ⟨fun l => N l + N' l, fun l => add_nonneg (a1 l) (b1 l), fun X s => (a2 X s).sub (b2 X s),
      sum_exp_add (sum_exp_mono h1 a1 a3) (sum_exp_mono h2 b1 b3)⟩
  · exact fun n _ hn o X s h => (key h).elim (hF.wind_shape n hn o X s) (hG.wind_shape n hn o X s)
  · exact fun n _ hn o X s q q' h =>
      congrArg₂ (· - ·) (hF.wind_local n hn o X s q q' h) (hG.wind_local n hn o X s q q' h)
  · exact fun n _ hn o X s => (hF.wind_meas n hn o X s).sub (hG.wind_meas n hn o X s)
  · intro n _ hn o
    obtain ⟨N, a1, a2, a3⟩ := hF.wind_bound n hn o
    obtain ⟨N', b1, b2, b3⟩ := hG.wind_bound n hn o
    exact ⟨fun l => N l + N' l, fun l => add_nonneg (a1 l) (b1 l), fun X s => (a2 X s).sub (b2 X s),
      sum_exp_add (sum_exp_mono h1 a1 a3) (sum_exp_mono h2 b1 b3)⟩

lemma errAct_sub (R : ℕ) (F G : ErrFamily M) (m : ℕ) [NeZero m] (l : TLab m) (V : TorusConfig M m) :
    (errAct R (subErr F G)).tor m l V = (errAct R F).tor m l V - (errAct R G).tor m l V := by
  simp only [errAct, anchoredAct]
  split_ifs
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    split_ifs
    · rfl
    · rw [sub_zero]
  · rw [errWind_eq, errWind_eq, errWind_eq]
    split_ifs
    · rw [← Finset.sum_sub_distrib]; rfl
    · rw [sub_zero]

/-! ### 2. Summability over the loads -/

lemma ActPair.Reg.summable_tor {R : ℕ} {Per : ℕ → Prop} {A w : ℝ} {Q : ActPair M} (hQ : Q.Reg R Per A w)
    (hA : 0 ≤ A) {m : ℕ} [NeZero m] (hm : Per m) (V : TorusConfig M m)
    (γ : Finset (TorusSite m) × Finset (TorusBond m)) : Summable fun s : ℕ => Q.tor m (γ, s) V := by
  obtain ⟨N, h1, h2, h3, h4⟩ := hQ.tor_bound m hm
  exact (h4.summable hA h1 (fun l h => (h2 l h).2.1) γ).of_norm_bounded fun s => h3 _ V

/-- The masked activities of a regular family are summable over the loads. -/
lemma summable_masked {A cap : ℝ} {F : ErrFamily M} (hF : F.Reg T L Cadm P H A cap) (hA : 1 ≤ A)
    (hcap : 0 ≤ cap) (ht : 0 < terminalCutoff P H) (hR : 1 ≤ levelRad H) {m : ℕ} [NeZero m]
    (hm : LevelPeriod M L Cadm H m) (V : TorusConfig M m) (X : Finset (TorusSite m)) :
    Summable fun s : ℕ => if GoodOnTorus M m (terminalCutoff P H) X V then
      (errAct (levelRad H) F).tor m ((X, ∅), s) V else 0 := by
  have h1 := errAct_reg (masked_bdd hF ht) (A := A - 1) (by linarith) hcap hR
  refine (h1.summable_tor (by linarith) hm V (X, ∅)).congr fun s => ?_
  exact errAct_masked_tor hF.str _ m (levelPeriod_four_le hm) ((X, ∅), s) V

lemma torusSum_sub {A A₁ A₂ cap cap' : ℝ} {F G : ErrFamily M} (hF : F.Reg T L Cadm P H A₁ cap)
    (hG : G.Reg T L Cadm P H A₂ cap') (hA : 1 ≤ A) (h1 : A ≤ A₁) (h2 : A ≤ A₂) (hcap : 0 ≤ cap)
    (hcap' : 0 ≤ cap') (ht : 0 < terminalCutoff P H) (hR : 1 ≤ levelRad H) (m : ℕ) [NeZero m]
    (hm : LevelPeriod M L Cadm H m) (V : TorusConfig M m) :
    (subErr F G).torusSum (levelRad H) m (terminalCutoff P H) V =
      F.torusSum (levelRad H) m (terminalCutoff P H) V -
        G.torusSum (levelRad H) m (terminalCutoff P H) V := by
  rw [torusSum_eq (hF.sub hG h1 h2) (by linarith) ht hR m hm V, torusSum_eq hF (by linarith) ht hR m hm V,
    torusSum_eq hG (by linarith) ht hR m hm V, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← (summable_masked hF (hA.trans h1) hcap ht hR hm V X).tsum_sub
    (summable_masked hG (hA.trans h2) hcap' ht hR hm V X)]
  refine tsum_congr fun s => ?_
  rw [errAct_sub]
  split_ifs
  · rfl
  · rw [sub_zero]

/-! ### 3. The new families -/

/-- The new error family before its supports are made invariant. -/
noncomputable def rawErr (R : ℕ) (Kv Fr F : ErrFamily M) : ErrFamily M :=
  subErr (subErr F Fr) (diffErr R Kv Fr)

/-- The masked polymers of the first and of the second kind. -/
noncomputable def maskedPair (R : ℕ) (t : ℝ) (Kv Fr : ErrFamily M) : ActPair M :=
  addAct (errAct R (Kv.masked t)) (errAct R (Fr.masked t))

/-- All corrections, as one pair. -/
noncomputable def rawCorr (R : ℕ) (t : ℝ) (Kv Fr C e : ErrFamily M) : ActPair M :=
  addAct (addAct (errAct R C) (errAct R (orbitCorr t e)))
    (negAct (badAct t (diffAct (errAct R (Kv.masked t)) (errAct R (Fr.masked t)))))

/-- The letters that are joined to the seeded polymers. -/
noncomputable def rawLetters (R : ℕ) (t : ℝ) (Kv Fr C e : ErrFamily M) : ActPair M :=
  addAct (clusAct 1 (maskedPair R t Kv Fr)) (rawCorr R t Kv Fr C e)

/-- On a good support the masked difference is the unmasked one. -/
lemma diffAct_masked_tor {R : ℕ} {Per : ℕ → Prop} {Kv Fr : ErrFamily M} (hv : Kv.Str R Per)
    (hf : Fr.Str R Per) (t : ℝ) {m : ℕ} [NeZero m] (hm4 : 4 ≤ m) {X : Finset (TorusSite m)} (s : ℕ)
    {V : TorusConfig M m} (hX : GoodOnTorus M m t X V) :
    (diffAct (errAct R (Kv.masked t)) (errAct R (Fr.masked t))).tor m ((X, ∅), s) V =
      (diffAct (errAct R Kv) (errAct R Fr)).tor m ((X, ∅), s) V := by
  have hv' : ∀ X' ⊆ X, ∀ s' : ℕ,
      (errAct R (Kv.masked t)).tor m ((X', ∅), s') V = (errAct R Kv).tor m ((X', ∅), s') V :=
    fun X' hX' s' => (errAct_masked_tor hv t m hm4 ((X', ∅), s') V).trans (ite_eq_left (hX.mono hX'))
  have hf' : ∀ X' ⊆ X, ∀ s' : ℕ,
      (errAct R (Fr.masked t)).tor m ((X', ∅), s') V = (errAct R Fr).tor m ((X', ∅), s') V :=
    fun X' hX' s' => (errAct_masked_tor hf t m hm4 ((X', ∅), s') V).trans (ite_eq_left (hX.mono hX'))
  have h1 : clusG 2 logCoef (fun X s => (errAct R (Kv.masked t)).tor m ((X, ∅), s) V +
      (errAct R (Fr.masked t)).tor m ((X, ∅), s) V) X s =
      clusG 2 logCoef (fun X s => (errAct R Kv).tor m ((X, ∅), s) V +
        (errAct R Fr).tor m ((X, ∅), s) V) X s :=
    clusG_congr fun X' hX' s' _ => by beta_reduce; rw [hv' X' hX' s', hf' X' hX' s']
  have h2 : clusG 2 logCoef (fun X s => (errAct R (Kv.masked t)).tor m ((X, ∅), s) V) X s =
      clusG 2 logCoef (fun X s => (errAct R Kv).tor m ((X, ∅), s) V) X s :=
    clusG_congr fun X' hX' s' _ => by beta_reduce; rw [hv' X' hX' s']
  rw [diffAct_tor, diffAct_tor, h1, h2]

/-! ### 4. The identity on one torus -/

/-- The connected sums of all masked polymers, minus those of the first kind, are the first-order part, the
new regular part, and a part on bad supports. -/
lemma clus_split {R : ℕ} {Per : ℕ → Prop} {Kv Fr : ErrFamily M} (hv : Kv.Str R Per) (hf : Fr.Str R Per)
    (t : ℝ) {m : ℕ} [NeZero m] (hm : Per m) (hm4 : 4 ≤ m) (X : Finset (TorusSite m))
    (s : ℕ) (V : TorusConfig M m) (hv0 : ∀ X, (errAct R (Kv.masked t)).tor m ((X, ∅), 0) V = 0)
    (hf0 : ∀ X, (errAct R (Fr.masked t)).tor m ((X, ∅), 0) V = 0) :
    (clusAct 1 (maskedPair R t Kv Fr)).tor m ((X, ∅), s) V =
      (clusAct 1 (errAct R (Kv.masked t))).tor m ((X, ∅), s) V +
      ((if GoodOnTorus M m t X V then (errAct R Fr).tor m ((X, ∅), s) V else 0) +
      (if GoodOnTorus M m t X V then (errAct R (diffErr R Kv Fr)).tor m ((X, ∅), s) V else 0) +
      (badAct t (diffAct (errAct R (Kv.masked t)) (errAct R (Fr.masked t)))).tor m ((X, ∅), s) V) := by
  have h1 : (clusAct 1 (maskedPair R t Kv Fr)).tor m ((X, ∅), s) V =
      clusG 1 logCoef (fun X s => (errAct R (Kv.masked t)).tor m ((X, ∅), s) V +
        (errAct R (Fr.masked t)).tor m ((X, ∅), s) V) X s := by
    simp only [clusAct, maskedPair, addAct, ite_true]
  have h2 : (clusAct 1 (errAct R (Kv.masked t))).tor m ((X, ∅), s) V =
      clusG 1 logCoef (fun X s => (errAct R (Kv.masked t)).tor m ((X, ∅), s) V) X s := by
    simp only [clusAct, ite_true]
  have h3 := diffAct_tor (P := errAct R (Kv.masked t)) (Q := errAct R (Fr.masked t)) X s V
  have h4 : (diffAct (errAct R (Kv.masked t)) (errAct R (Fr.masked t))).tor m ((X, ∅), s) V =
      (if GoodOnTorus M m t X V then (errAct R (diffErr R Kv Fr)).tor m ((X, ∅), s) V else 0) +
      (badAct t (diffAct (errAct R (Kv.masked t)) (errAct R (Fr.masked t)))).tor m ((X, ∅), s) V := by
    rw [badAct_tor]
    by_cases hX : GoodOnTorus M m t X V
    · have h5 := errAct_toErr (diffAct_str (errAct_str hv) (errAct_str hf)) hm hm4 X s V
      rw [ite_eq_left hX, ite_eq_left (show GoodOnTorus M m t (((X, ∅), s) : TLab m).1.1 V from hX), add_zero,
        diffAct_masked_tor hv hf t hm4 s hX]
      exact h5.symm
    · rw [ite_eq_right hX, ite_eq_right (show ¬GoodOnTorus M m t (((X, ∅), s) : TLab m).1.1 V from hX),
        zero_add]
  rw [h1, h2, clusG_one_eq _ (fun X => by rw [hv0, hf0, add_zero]), clusG_one_eq _ hv0,
    ← errAct_masked_tor hf t m hm4 ((X, ∅), s) V]
  linarith

/-- The weight of the masked regular polymers as a sum over loads. -/
lemma maskedReg_eq {A cap : ℝ} {F : ErrFamily M} (hF : F.Reg T L Cadm P H A cap) (hA : 0 ≤ A)
    (ht : 0 < terminalCutoff P H) (hR : 1 ≤ levelRad H) {m : ℕ} [NeZero m]
    (hm : LevelPeriod M L Cadm H m) (V : TorusConfig M m) (X : Finset (TorusSite m)) :
    maskedReg M m (terminalCutoff P H) V (F.setWeight (levelRad H) m V) X =
      ∑' s : ℕ, (errAct (levelRad H) (F.masked (terminalCutoff P H))).tor m ((X, ∅), s) V := by
  rw [← masked_setWeight hF.str _ m (levelPeriod_four_le hm) V X]
  exact setWeight_eq (masked_bdd hF ht) hA hR m hm V X

lemma maskedReg_add {m : ℕ} [NeZero m] (t : ℝ) (V : TorusConfig M m) (k k' : Finset (TorusSite m) → ℝ)
    (X : Finset (TorusSite m)) :
    maskedReg M m t V (fun X => k X + k' X) X = maskedReg M m t V k X + maskedReg M m t V k' X := by
  unfold maskedReg; split_ifs <;> simp

/-- The logarithm of the gas of the letters of a regular pair. -/
lemma gasZ_letters (G_kp : KoteckyPreissFacts) {R : ℕ} {Per : ℕ → Prop} {A ν : ℝ} {Q : ActPair M}
    (hQ : Q.Reg R Per A ν) (hA : 1 ≤ A) (hν : 0 ≤ ν) (hKν : siteConst R * ν ≤ 1) {m : ℕ} [NeZero m]
    (hm : Per m) (V : TorusConfig M m) (U : Finset (TorusSite m)) :
    gasZ (fun X => if Disjoint X U then ∑' s : ℕ, Q.tor m ((X, ∅), s) V else 0) =
      Real.exp (∑ Y ∈ (Finset.univ : Finset (Finset (TorusSite m))).filter (fun Y => Disjoint Y U),
        ∑' s : ℕ, (clusAct 1 Q).tor m ((Y, ∅), s) V) := by
  obtain ⟨N, h1, h2, h3, h4⟩ := hQ.tor_bound m hm
  have h5 := gasZ_disjoint_eq_exp G_kp (k := fun X s => Q.tor m ((X, ∅), s) V)
    (N := fun X s => N ((X, ∅), s)) (by linarith [one_le_siteConst R] : 0 < siteConst R) hν hKν
    (fun X s => h3 _ V) (fun X s h => ⟨(h2 _ h).2.1, (h2 _ h).1, (h2 _ h).card_le⟩)
    (polyHit_of_hitLe (h4.mono h1 hA le_rfl)) U
  simp only [clusAct, ite_true]
  exact h5

lemma cap_nonneg_of_bdd {R : ℕ} {Per : ℕ → Prop} {A cap : ℝ} {F : ErrFamily M} (h : F.Bdd R Per A cap) :
    0 ≤ cap := by
  obtain ⟨N, -, -, h1⟩ := h.bulk_bound
  simpa using h1 ∅

/-- **The regular polymers that avoid the seeds.** Outside the set `U` every support is good. The gas of the
regular polymers that avoid `U` is a constant times the new regular exponential, times the exponential of the
letters that meet `U`. -/
theorem raw_exponent (G_kp : KoteckyPreissFacts) {A₀ B capv capf capF capD capE A₁ νv νw η : ℝ}
    {Kv Fr F C : ErrFamily M} (hKv : Kv.Reg T L Cadm P H A₀ capv) (hFr : Fr.Reg T L Cadm P H A₀ capf)
    (hF : F.Reg T L Cadm P H A₀ capF) (hD : (diffErr (levelRad H) Kv Fr).Reg T L Cadm P H B capD)
    (he : (rawErr (levelRad H) Kv Fr F).Reg T L Cadm P H B capE) (hB : 1 ≤ B) (hBA : B ≤ A₀)
    (hcapf : 0 ≤ capf) (hcapF : 0 ≤ capF) (hcapD : 0 ≤ capD) (ht : 0 < terminalCutoff P H)
    (hR : 1 ≤ levelRad H) {capC capO A₂ : ℝ} (hC : C.IsCorrection L Cadm P H A₀ capC)
    (hO : (orbitCorr (terminalCutoff P H) (rawErr (levelRad H) Kv Fr F)).IsCorrection L Cadm P H A₂ capO)
    (hA₂ : 1 ≤ A₂) (hA₁ : 1 ≤ A₁)
    (hv : (errAct (levelRad H) (Kv.masked (terminalCutoff P H))).Reg (levelRad H)
      (LevelPeriod M L Cadm H) A₁ νv) (hνv : 0 ≤ νv) (hKνv : siteConst (levelRad H) * νv ≤ 1)
    (hw : (maskedPair (levelRad H) (terminalCutoff P H) Kv Fr).Reg (levelRad H)
      (LevelPeriod M L Cadm H) A₁ νw) (hνw : 0 ≤ νw) (hKνw : siteConst (levelRad H) * νw ≤ 1)
    (hcorr : (rawCorr (levelRad H) (terminalCutoff P H) Kv Fr C (rawErr (levelRad H) Kv Fr F)).Reg
      (levelRad H) (LevelPeriod M L Cadm H) 0 η)
    {m : ℕ} [NeZero m] (hm : LevelPeriod M L Cadm H m) (V : TorusConfig M m) {c0 actV : ℝ}
    (hZ : Real.log (gasSum (Bond := TorusBond m) (maskedReg M m (terminalCutoff P H) V
      (Kv.setWeight (levelRad H) m V)) (fun _ _ => 0) ∅) =
        c0 - (actV + F.torusSum (levelRad H) m (terminalCutoff P H) V + C.bareSum (levelRad H) m V))
    {U : Finset (TorusSite m)}
    (hU : ∀ X : Finset (TorusSite m), Disjoint X U → GoodOnTorus M m (terminalCutoff P H) X V) :
    gasZ (fun X => if Disjoint X U then maskedReg M m (terminalCutoff P H) V
      (fun X => Kv.setWeight (levelRad H) m V X + Fr.setWeight (levelRad H) m V X) X else 0) =
      Real.exp c0 * Real.exp (-actV - (orbitFam (levelRad H) (rawErr (levelRad H) Kv Fr F)).torusSum
        (levelRad H) m (terminalCutoff P H) V) *
        Real.exp (-∑ X ∈ (Finset.univ : Finset (Finset (TorusSite m))).filter (fun X => ¬Disjoint X U),
          ∑' s : ℕ, (rawLetters (levelRad H) (terminalCutoff P H) Kv Fr C
            (rawErr (levelRad H) Kv Fr F)).tor m ((X, ∅), s) V) := by
  have hm4 := levelPeriod_four_le hm
  have hA0 : (0 : ℝ) ≤ A₀ := by linarith
  -- both gases as exponentials of connected sums
  have hcv := clusAct_reg G_kp (j := 1) le_rfl hνv hKνv (hv.mono (A := (A₁ - 1) + 1) (by linarith) le_rfl)
  have hcw := clusAct_reg G_kp (j := 1) le_rfl hνw hKνw (hw.mono (A := (A₁ - 1) + 1) (by linarith) le_rfl)
  have hA10 : 0 ≤ A₁ - 1 := by linarith
  let cV : Finset (TorusSite m) → ℝ := fun X => ∑' s : ℕ,
    (clusAct 1 (errAct (levelRad H) (Kv.masked (terminalCutoff P H)))).tor m ((X, ∅), s) V
  let cW : Finset (TorusSite m) → ℝ := fun X => ∑' s : ℕ,
    (clusAct 1 (maskedPair (levelRad H) (terminalCutoff P H) Kv Fr)).tor m ((X, ∅), s) V
  let fr : Finset (TorusSite m) → ℝ := fun X => ∑' s : ℕ, if GoodOnTorus M m (terminalCutoff P H) X V then
    (errAct (levelRad H) Fr).tor m ((X, ∅), s) V else 0
  let df : Finset (TorusSite m) → ℝ := fun X => ∑' s : ℕ, if GoodOnTorus M m (terminalCutoff P H) X V then
    (errAct (levelRad H) (diffErr (levelRad H) Kv Fr)).tor m ((X, ∅), s) V else 0
  let bd : Finset (TorusSite m) → ℝ := fun X => ∑' s : ℕ, (badAct (terminalCutoff P H)
    (diffAct (errAct (levelRad H) (Kv.masked (terminalCutoff P H)))
      (errAct (levelRad H) (Fr.masked (terminalCutoff P H))))).tor m ((X, ∅), s) V
  let co : Finset (TorusSite m) → ℝ := fun X => ∑' s : ℕ, (rawCorr (levelRad H) (terminalCutoff P H) Kv Fr C
    (rawErr (levelRad H) Kv Fr F)).tor m ((X, ∅), s) V
  have hgasv : Real.log (gasSum (Bond := TorusBond m) (maskedReg M m (terminalCutoff P H) V
      (Kv.setWeight (levelRad H) m V)) (fun _ _ => 0) ∅) = ∑ X, cV X := by
    have h1 := gasZ_letters G_kp hv hA₁ hνv hKνv hm V ∅
    simp only [Finset.disjoint_empty_right, ite_true, Finset.filter_true] at h1
    rw [gasSum_empty, show maskedReg M m (terminalCutoff P H) V (Kv.setWeight (levelRad H) m V) =
      fun X => ∑' s : ℕ, (errAct (levelRad H) (Kv.masked (terminalCutoff P H))).tor m ((X, ∅), s) V from
        funext fun X => maskedReg_eq hKv hA0 ht hR hm V X, h1, Real.log_exp]
  have hgasw : gasZ (fun X => if Disjoint X U then maskedReg M m (terminalCutoff P H) V
      (fun X => Kv.setWeight (levelRad H) m V X + Fr.setWeight (levelRad H) m V X) X else 0) =
      Real.exp (∑ X ∈ Finset.univ.filter (fun X => Disjoint X U), cW X) := by
    have h1 := gasZ_letters G_kp hw hA₁ hνw hKνw hm V U
    rw [← h1]
    congr 1
    funext X
    split_ifs
    · rw [maskedReg_add, maskedReg_eq hKv hA0 ht hR hm V X, maskedReg_eq hFr hA0 ht hR hm V X]
      have h2 := (errAct_reg (masked_bdd hKv ht) (A := A₀ - 1) (cap := capv) (by linarith)
        (cap_nonneg_of_bdd (masked_bdd hKv ht)) hR).summable_tor (by linarith) hm V (X, ∅)
      have h3 := (errAct_reg (masked_bdd hFr ht) (A := A₀ - 1) (by linarith) hcapf hR).summable_tor
        (by linarith) hm V (X, ∅)
      exact (h2.tsum_add h3).symm
    · rfl
  -- the difference of the two sums
  have hfreg := errAct_reg (masked_bdd hFr ht) (A := A₀ - 1) (by linarith) hcapf hR
  have hv0 : ∀ X, (errAct (levelRad H) (Kv.masked (terminalCutoff P H))).tor m ((X, ∅), 0) V = 0 :=
    fun X => by
      by_contra h; exact absurd (hv.tor_shape m hm _ V h).1 (by norm_num)
  have hf0 : ∀ X, (errAct (levelRad H) (Fr.masked (terminalCutoff P H))).tor m ((X, ∅), 0) V = 0 :=
    fun X => by
      by_contra h; exact absurd (hfreg.tor_shape m hm _ V h).1 (by norm_num)
  have hdreg := badAct_reg (fun m hm => levelPeriod_four_le hm) (terminalCutoff P H)
    ((clusAct_reg G_kp (j := 2) (by norm_num) hνw hKνw
      (hw.mono (A := (A₁ - 1) + 1) (by linarith) le_rfl)).add
      (clusAct_reg G_kp (j := 2) (by norm_num) hνv hKνv
        (hv.mono (A := (A₁ - 1) + 1) (by linarith) le_rfl)).neg)
  have hsplit : ∀ X, cW X = cV X + (fr X + df X + bd X) := by
    intro X
    have s1 := hcv.summable_tor hA10 hm V (X, ∅)
    have s2 := summable_masked hFr (by linarith) hcapf ht hR hm V X
    have s3 := summable_masked hD hB hcapD ht hR hm V X
    have s4 := hdreg.summable_tor hA10 hm V (X, ∅)
    refine (tsum_congr fun s => clus_split hKv.str hFr.str (terminalCutoff P H) hm hm4 X s V hv0 hf0).trans ?_
    refine (s1.tsum_add ((s2.add s3).add s4)).trans ?_
    refine congrArg (fun y => cV X + y) ?_
    refine ((s2.add s3).tsum_add s4).trans ?_
    exact congrArg (fun y => y + bd X) (s2.tsum_add s3)
  have hsum : ∑ X, cW X = ∑ X, cV X + (Fr.torusSum (levelRad H) m (terminalCutoff P H) V +
      (diffErr (levelRad H) Kv Fr).torusSum (levelRad H) m (terminalCutoff P H) V + ∑ X, bd X) := by
    rw [torusSum_eq hFr hA0 ht hR m hm V, torusSum_eq hD (by linarith) ht hR m hm V,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun X _ => hsplit X
  -- the new error family
  have hnew : (orbitFam (levelRad H) (rawErr (levelRad H) Kv Fr F)).torusSum (levelRad H) m
      (terminalCutoff P H) V +
      (orbitCorr (terminalCutoff P H) (rawErr (levelRad H) Kv Fr F)).bareSum (levelRad H) m V =
      F.torusSum (levelRad H) m (terminalCutoff P H) V - Fr.torusSum (levelRad H) m (terminalCutoff P H) V -
        (diffErr (levelRad H) Kv Fr).torusSum (levelRad H) m (terminalCutoff P H) V := by
    rw [← orbit_sum he (by linarith) ht hR m hm V]
    unfold rawErr
    rw [torusSum_sub (hF.sub hFr le_rfl le_rfl) hD hB hBA le_rfl (add_nonneg hcapF hcapf) hcapD ht hR m hm V,
      torusSum_sub hF hFr (by linarith : (1 : ℝ) ≤ A₀) le_rfl le_rfl hcapF hcapf ht hR m hm V]
  -- the corrections
  let cC : Finset (TorusSite m) → ℝ := fun X => ∑' s : ℕ, (errAct (levelRad H) C).tor m ((X, ∅), s) V
  let cO : Finset (TorusSite m) → ℝ := fun X => ∑' s : ℕ, (errAct (levelRad H)
    (orbitCorr (terminalCutoff P H) (rawErr (levelRad H) Kv Fr F))).tor m ((X, ∅), s) V
  have hCsum : C.bareSum (levelRad H) m V = ∑ X, cC X := bareSum_eq hC.bdd hA0 hR m hm V
  have hOsum : (orbitCorr (terminalCutoff P H) (rawErr (levelRad H) Kv Fr F)).bareSum (levelRad H) m V =
      ∑ X, cO X := bareSum_eq hO.bdd (by linarith) hR m hm V
  have hco : ∀ X, co X = cC X + cO X - bd X := by
    intro X
    have s1 := (errAct_reg hC.bdd (A := A₀ - 1) (by linarith) (cap_nonneg_of_bdd hC.bdd) hR).summable_tor
      (by linarith) hm V (X, ∅)
    have s2 := (errAct_reg hO.bdd (A := A₂ - 1) (by linarith) (cap_nonneg_of_bdd hO.bdd) hR).summable_tor
      (by linarith) hm V (X, ∅)
    have s4 := hdreg.summable_tor hA10 hm V (X, ∅)
    refine Eq.trans ?_ ((s1.add s2).tsum_sub s4 |>.trans (congrArg (fun y => y - bd X) (s1.tsum_add s2)))
    exact tsum_congr fun s => (sub_eq_add_neg _ _).symm
  have hco0 : ∀ X, Disjoint X U → co X = 0 := by
    intro X hX
    have hg := hU X hX
    have h1 : cC X = 0 := by
      simp only [cC, errAct_eq_zero_of_good hC hm hg, tsum_zero]
    have h2 : cO X = 0 := by
      simp only [cO, errAct_eq_zero_of_good hO hm hg, tsum_zero]
    have h3 : bd X = 0 := by
      have h4 : ∀ s : ℕ, (badAct (terminalCutoff P H)
          (diffAct (errAct (levelRad H) (Kv.masked (terminalCutoff P H)))
            (errAct (levelRad H) (Fr.masked (terminalCutoff P H))))).tor m ((X, ∅), s) V = 0 := fun s => by
        rw [badAct_tor]; exact ite_eq_left hg
      simp only [bd, h4, tsum_zero]
    rw [hco, h1, h2, h3]; ring
  have hcosum : ∑ X, co X = ∑ X ∈ Finset.univ.filter (fun X => ¬Disjoint X U), co X := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun X => Disjoint X U),
      Finset.sum_eq_zero fun X hX => hco0 X (Finset.mem_filter.mp hX).2, zero_add]
  have hcosum' : ∑ X, co X = ∑ X, cC X + ∑ X, cO X - ∑ X, bd X := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun X _ => hco X
  have hlet : ∑ X ∈ Finset.univ.filter (fun X => ¬Disjoint X U), ∑' s : ℕ,
      (rawLetters (levelRad H) (terminalCutoff P H) Kv Fr C (rawErr (levelRad H) Kv Fr F)).tor m
        ((X, ∅), s) V =
      ∑ X ∈ Finset.univ.filter (fun X => ¬Disjoint X U), cW X +
        ∑ X ∈ Finset.univ.filter (fun X => ¬Disjoint X U), co X := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    exact (hcw.summable_tor hA10 hm V (X, ∅)).tsum_add (hcorr.summable_tor le_rfl hm V (X, ∅))
  have hWsum := Finset.sum_filter_add_sum_filter_not Finset.univ (fun X => Disjoint X U) cW
  rw [hgasv] at hZ
  rw [hgasw, hlet, ← Real.exp_add, ← Real.exp_add]
  congr 1
  linarith

end PCMMassGap
