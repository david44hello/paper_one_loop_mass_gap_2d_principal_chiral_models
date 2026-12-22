-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCoverDiff30B
import Mathlib

/-!
# Section 3, the cover: regularity of the connected sums with a new polymer

`diffErr_reg`: the connected sums with at least two polymers of `Kv + Fr`, minus those of `Kv` alone, form a
regular error family. The norm is a power of `R` times the product of the norms of `Kv` and `Fr`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Classical MeasureTheory

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-! ### 1. Moving the anchor costs a power of the radius and of the load -/

lemma anchor_cost {R s : ℕ} (hR : 1 ≤ R) (hs : 1 ≤ s) :
    (((1 + 16 * R * s : ℝ)) ^ 8) ^ 8 ≤ (17 * (R : ℝ)) ^ 64 * Real.exp (64 * s) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : (s : ℝ) ≤ Real.exp s := by linarith [Real.add_one_le_exp (s : ℝ)]
  have h2 : (1 + 16 * R * s : ℝ) ≤ 17 * R * Real.exp s := by
    have h3 : (1 : ℝ) ≤ R * s := by nlinarith
    calc (1 + 16 * R * s : ℝ) ≤ 17 * R * s := by nlinarith
      _ ≤ 17 * R * Real.exp s := mul_le_mul_of_nonneg_left h1 (by positivity)
  calc (((1 + 16 * R * s : ℝ)) ^ 8) ^ 8 = (1 + 16 * R * s : ℝ) ^ 64 := by rw [← pow_mul]
    _ ≤ (17 * R * Real.exp s) ^ 64 := pow_le_pow_left₀ (by positivity) h2 64
    _ = (17 * (R : ℝ)) ^ 64 * Real.exp (64 * s) := by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num

/-- The constant of the change of anchor and of the eight derivatives. -/
noncomputable def anchorConst (R : ℕ) : ℝ := 8 ^ 8 * (17 * (R : ℝ)) ^ 64

lemma anchorConst_nonneg (R : ℕ) : 0 ≤ anchorConst R := by unfold anchorConst; positivity

lemma diff_norm_le {Site : Type} [DecidableEq Site] {R : ℕ} (hR : 1 ≤ R) {x : Site}
    {p : Finset Site × ℕ → Prop} [DecidablePred p] (hp : ∀ l, p l → x ∈ l.1 ∧ 1 ≤ l.2) {D : Finset Site → ℕ → ℝ}
    (hD : ∀ X s, 0 ≤ D X s) {A₂ B ν : ℝ} (h : PolyHit A₂ ν D) (hB : B + 64 ≤ A₂)
    (S : Finset (Finset Site × ℕ)) :
    ∑ l ∈ S, Real.exp (B * l.2) * (if p l then
      ((1 + 16 * R * l.2 : ℝ) ^ 8) ^ 8 * (8 ^ 8 * D l.1 l.2) else 0) ≤ anchorConst R * ν := by
  have h1 : ∀ l ∈ S, Real.exp (B * l.2) * (if p l then
      ((1 + 16 * R * l.2 : ℝ) ^ 8) ^ 8 * (8 ^ 8 * D l.1 l.2) else 0) ≤
      if x ∈ l.1 then anchorConst R * (Real.exp (A₂ * l.2) * D l.1 l.2) else 0 := by
    intro l _
    by_cases hl : p l
    · obtain ⟨hx, hs⟩ := hp l hl
      rw [ite_eq_left hl, ite_eq_left hx]
      have h2 := anchor_cost hR hs
      have h3 : Real.exp (B * l.2) * Real.exp (64 * l.2) ≤ Real.exp (A₂ * l.2) := by
        rw [← Real.exp_add, ← add_mul]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))
      calc Real.exp (B * l.2) * (((1 + 16 * R * l.2 : ℝ) ^ 8) ^ 8 * (8 ^ 8 * D l.1 l.2))
          ≤ Real.exp (B * l.2) * (((17 * (R : ℝ)) ^ 64 * Real.exp (64 * l.2)) * (8 ^ 8 * D l.1 l.2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2
              (mul_nonneg (by positivity) (hD _ _))) (Real.exp_pos _).le
        _ = anchorConst R * ((Real.exp (B * l.2) * Real.exp (64 * l.2)) * D l.1 l.2) := by
            unfold anchorConst; ring
        _ ≤ anchorConst R * (Real.exp (A₂ * l.2) * D l.1 l.2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (hD _ _)) (anchorConst_nonneg R)
    · rw [ite_eq_right hl, mul_zero]
      split_ifs
      · exact mul_nonneg (anchorConst_nonneg R) (mul_nonneg (Real.exp_pos _).le (hD _ _))
      · exact le_rfl
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h x S) (anchorConst_nonneg R)

/-! ### 2. Letters of the difference -/

lemma diffAct_lat {P Q : ActPair M} (X : Finset LatticeSite) (s : ℕ) (q : LatticeSite → M.G) :
    (diffAct P Q).lat ((X, ∅), s) q =
      clusG 2 logCoef (fun X s => P.lat ((X, ∅), s) q + Q.lat ((X, ∅), s) q) X s -
        clusG 2 logCoef (fun X s => P.lat ((X, ∅), s) q) X s := by
  simp only [diffAct, addAct, negAct, clusAct, ite_true, sub_eq_add_neg]

lemma diffAct_tor {P Q : ActPair M} {m : ℕ} (X : Finset (TorusSite m)) (s : ℕ) (V : TorusConfig M m) :
    (diffAct P Q).tor m ((X, ∅), s) V =
      clusG 2 logCoef (fun X s => P.tor m ((X, ∅), s) V + Q.tor m ((X, ∅), s) V) X s -
        clusG 2 logCoef (fun X s => P.tor m ((X, ∅), s) V) X s := by
  simp only [diffAct, addAct, negAct, clusAct, ite_true, sub_eq_add_neg]

lemma ne_zero_or_of_sub {a b : ℝ} (h : a - b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra h1; push Not at h1; exact h (by rw [h1.1, h1.2, sub_zero])

variable {L : ℕ} {Cadm P H A₀ B capv capf : ℝ} {Kv Fr : ErrFamily M}

/-- The error family of the connected sums with a new polymer. -/
noncomputable def diffErr (R : ℕ) (Kv Fr : ErrFamily M) : ErrFamily M :=
  (diffAct (errAct R Kv) (errAct R Fr)).toErr R

section Structure

variable {R : ℕ} {Per : ℕ → Prop} (hvs : Kv.Str R Per) (hfs : Fr.Str R Per)

include hvs hfs in
lemma diffErr_lat_shape {X : Finset LatticeSite} {s : ℕ} {q : LatticeSite → M.G}
    (h : (diffAct (errAct R Kv) (errAct R Fr)).lat ((X, ∅), s) q ≠ 0) (h0 : ((0, 0) : LatticeSite) ∈ X) :
    BulkShape R X s := by
  obtain ⟨h1, -, -, h4⟩ := (diffAct_str (errAct_str hvs) (errAct_str hfs)).lat_shape _ q h
  have hc : ConnIn latAdj X := by
    rw [diffAct_lat] at h
    rcases ne_zero_or_of_sub h with h1 | h1
    · refine clusG_conn (fun X s h2 => ?_) h1
      rcases ne_zero_or_of_add h2 with h3 | h3
      · exact errAct_lat_conn hvs h3
      · exact errAct_lat_conn hfs h3
    · exact clusG_conn (fun X s h2 => errAct_lat_conn hvs h2) h1
  exact ⟨h1, h0, fun x hx => hc _ h0 x hx, h4⟩

include hvs hfs in
lemma diffErr_tor_shape {m : ℕ} [NeZero m] (hm : Per m) (hm4 : 4 ≤ m) {X : Finset (TorusSite m)} {s : ℕ}
    {V : TorusConfig M m} {o : TorusSite m}
    (h : (diffAct (errAct R Kv) (errAct R Fr)).tor m ((X, ∅), s) V ≠ 0) (h0 : o ∈ X)
    (hs : ¬IsShort m R s) : WindShape R m o X s := by
  obtain ⟨h1, -, -, h4⟩ := (diffAct_str (errAct_str hvs) (errAct_str hfs)).tor_shape m hm _ V h
  have hc : ConnIn (torAdj m) X := by
    rw [diffAct_tor] at h
    rcases ne_zero_or_of_sub h with h1 | h1
    · refine clusG_conn (fun X s h2 => ?_) h1
      rcases ne_zero_or_of_add h2 with h3 | h3
      · exact errAct_tor_conn hvs hm hm4 h3
      · exact errAct_tor_conn hfs hm hm4 h3
    · exact clusG_conn (fun X s h2 => errAct_tor_conn hvs hm hm4 h2) h1
  exact ⟨h1, hs, h0, fun x hx => hc _ h0 x hx, h4⟩

include hvs hfs in
/-- Shape, locality and symmetry. -/
lemma diffErr_str (hPer : ∀ m, Per m → 4 ≤ m) : (diffErr R Kv Fr).Str R Per := by
  have hD := diffAct_str (errAct_str hvs) (errAct_str hfs)
  constructor
  · intro X s h
    obtain ⟨q, hq⟩ := Function.ne_iff.mp h
    simp only [diffErr, ActPair.toErr, Pi.zero_apply] at hq
    split_ifs at hq with h0
    · exact diffErr_lat_shape hvs hfs (right_ne_zero_of_mul hq) h0
    · exact absurd rfl hq
  · intro X s q q' h
    simp only [diffErr, ActPair.toErr]
    rw [hD.lat_local ((X, ∅), s) q q' h]
  · intro X s
    simp only [diffErr, ActPair.toErr]
    split_ifs
    · exact (hD.lat_meas _).const_mul _
    · exact measurable_const
  · intro X s u v q
    simp only [diffErr, ActPair.toErr, hD.lat_spin]
  · intro X s g q
    have h1 : ((0, 0) : LatticeSite) ∈ X.image (squareSym g) ↔ ((0, 0) : LatticeSite) ∈ X := by
      constructor
      · intro h
        obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp h
        rw [← squareSym_zero g] at hx'
        rwa [squareSym_injective g hx'] at hx
      · intro h
        rw [← squareSym_zero g]; exact Finset.mem_image_of_mem _ h
    have h2 := hD.lat_square ((X, ∅), s) g q
    simp only [mapLabel, Finset.image_empty] at h2
    simp only [diffErr, ActPair.toErr, h1, Finset.card_image_of_injective _ (squareSym_injective g), h2]
  · intro m _ hm o X s h
    obtain ⟨V, hV⟩ := Function.ne_iff.mp h
    simp only [diffErr, ActPair.toErr, Pi.zero_apply] at hV
    split_ifs at hV with h0
    · exact diffErr_tor_shape hvs hfs hm (hPer m hm) (right_ne_zero_of_mul hV) h0.1 h0.2
    · exact absurd rfl hV
  · intro m _ hm o X s V V' h
    simp only [diffErr, ActPair.toErr]
    rw [hD.tor_local m hm ((X, ∅), s) V V' h]
  · intro m _ hm o X s
    simp only [diffErr, ActPair.toErr]
    split_ifs
    · exact (hD.tor_meas m hm _).const_mul _
    · exact measurable_const

end Structure

/-! ### 3. Bounds -/

/-- The majorant of a letter on `ℤ²` as a function of support and load. -/
noncomputable def letLat (R : ℕ) (N : Finset LatticeSite × ℕ → ℝ) (X : Finset LatticeSite) (s : ℕ) : ℝ :=
  latMaj (errMaj R N) ((X, ∅), s)

/-- The majorant of a letter on the torus as a function of support and load. -/
noncomputable def letTor {m : ℕ} [NeZero m] (R : ℕ) (N : Finset LatticeSite × ℕ → ℝ)
    (N' : TorusSite m → Finset (TorusSite m) × ℕ → ℝ) (X : Finset (TorusSite m)) (s : ℕ) : ℝ :=
  torMaj (errMaj R N) ((X, ∅), s) + windMaj R N' ((X, ∅), s)

lemma letLat_nonneg {R : ℕ} {N : Finset LatticeSite × ℕ → ℝ} (hN : ∀ l, 0 ≤ N l) (X : Finset LatticeSite)
    (s : ℕ) : 0 ≤ letLat R N X s := Finset.sum_nonneg fun _ _ => errMaj_nonneg hN _

lemma letTor_nonneg {m : ℕ} [NeZero m] {R : ℕ} {N : Finset LatticeSite × ℕ → ℝ}
    {N' : TorusSite m → Finset (TorusSite m) × ℕ → ℝ} (hN : ∀ l, 0 ≤ N l) (hN' : ∀ o l, 0 ≤ N' o l)
    (X : Finset (TorusSite m)) (s : ℕ) : 0 ≤ letTor R N N' X s :=
  add_nonneg (Finset.sum_nonneg fun _ _ => errMaj_nonneg hN _) (windMaj_nonneg hN' _)

lemma letLat_ok {R : ℕ} {N : Finset LatticeSite × ℕ → ℝ} : PolyOk (siteConst R) (letLat R N) := by
  intro X s h
  obtain ⟨a, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h2 := latOk_of_unTr (errMaj_ok h1).1.1
  exact ⟨h2.2.1, h2.1, h2.card_le⟩

lemma letTor_ok {m : ℕ} [NeZero m] {R : ℕ} {N : Finset LatticeSite × ℕ → ℝ}
    {N' : TorusSite m → Finset (TorusSite m) × ℕ → ℝ} : PolyOk (siteConst R) (letTor R N N') := by
  intro X s h
  have h2 : TLab.Ok R (((X, ∅), s) : TLab m) := by
    rcases ne_zero_or_of_add h with h1 | h1
    · obtain ⟨o', ho', h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      exact torOk_of_lift (Finset.mem_filter.mp ho').2 (errMaj_ok h2).1.1
    · exact (windMaj_ok h1).1.1
  exact ⟨h2.2.1, h2.1, h2.card_le⟩

lemma letLat_hit {R : ℕ} {N : Finset LatticeSite × ℕ → ℝ} {cap : ℝ} (hcap : 0 ≤ cap) (hN : ∀ l, 0 ≤ N l)
    (h : ∀ S : Finset (Finset LatticeSite × ℕ), ∑ l ∈ S, Real.exp (A₀ * l.2) * N l ≤ cap) :
    PolyHit (A₀ - 2 + 1) (33 * siteConst R * cap) (letLat R N) := by
  have hK := one_le_siteConst R
  refine polyHit_of_hitLe ((latMaj_hit (errMaj_nonneg hN) (errMaj_anchorLe (A := A₀ - 1) (by linarith)
    hN h)).mono (fun l => Finset.sum_nonneg fun _ _ => errMaj_nonneg hN _) (by linarith) ?_)
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ siteConst R) hcap]

lemma letTor_hit {m : ℕ} [NeZero m] {R : ℕ} (hR : 1 ≤ R) {N : Finset LatticeSite × ℕ → ℝ}
    {N' : TorusSite m → Finset (TorusSite m) × ℕ → ℝ} {cap : ℝ} (hN : ∀ l, 0 ≤ N l)
    (hN' : ∀ o l, 0 ≤ N' o l)
    (h : ∀ S : Finset (Finset LatticeSite × ℕ), ∑ l ∈ S, Real.exp (A₀ * l.2) * N l ≤ cap)
    (h' : ∀ o, ∀ S : Finset (Finset (TorusSite m) × ℕ), ∑ l ∈ S, Real.exp (A₀ * l.2) * N' o l ≤ cap) :
    PolyHit (A₀ - 2 + 1) (33 * siteConst R * cap) (letTor R N N') := by
  have hA1 : (A₀ - 1) + 1 ≤ A₀ := by linarith
  have h5 := (torMaj_hit (m := m) (errMaj_nonneg (R := R) hN) (errMaj_anchorLe hA1 hN h)).add
    (windMaj_hit hR hA1 hN' h')
  refine polyHit_of_hitLe (h5.mono (fun l => add_nonneg
    (Finset.sum_nonneg fun _ _ => errMaj_nonneg hN _) (windMaj_nonneg hN' _)) (by linarith) ?_)
  linarith

/-- The size of the connected sums with a new polymer. -/
noncomputable def diffCap (R : ℕ) (capv capf : ℝ) : ℝ :=
  anchorConst R * (2 ^ 18 * siteConst R * (33 * siteConst R * capv) * (33 * siteConst R * capf))

lemma diffErr_bulk_bound (G_kp : KoteckyPreissFacts) (hKv : Kv.Reg T L Cadm P H A₀ capv)
    (hFr : Fr.Reg T L Cadm P H A₀ capf) (hR : 1 ≤ levelRad H) (ht : 0 < terminalCutoff P H)
    (hcf : 0 < capf) (hcfv : capf ≤ capv)
    (hsmall : 512 * siteConst (levelRad H) * (33 * siteConst (levelRad H) * capv) ≤ 1)
    (hB : B + 66 ≤ A₀) : ∃ N : Finset LatticeSite × ℕ → ℝ, (∀ l, 0 ≤ N l) ∧
    (∀ X s, C8Bound M T latNorm (terminalCutoff P H) {q | SmallOn M (4 * terminalCutoff P H) X q}
      ((diffErr (levelRad H) Kv Fr).bulk X s) (N (X, s))) ∧
    ∀ S : Finset (Finset LatticeSite × ℕ), ∑ l ∈ S, Real.exp (B * l.2) * N l ≤
      diffCap (levelRad H) capv capf := by
  have hvs := hKv.str
  have hfs := hFr.str
  obtain ⟨Nk, hNk1, hNk2, hNk3⟩ := hKv.bulk_bound
  obtain ⟨Nf, hNf1, hNf2, hNf3⟩ := hFr.bulk_bound
  revert hvs hfs hNk2 hNf2 hsmall hR ht
  generalize levelRad H = R
  generalize terminalCutoff P H = t
  intro hR ht hsmall hvs hfs hNk2 hNf2
  have hK : 0 < siteConst R := by linarith [one_le_siteConst R]
  have hcv : 0 < capv := lt_of_lt_of_le hcf hcfv
  have hdiff0 := diffMaj_nonneg (letLat_nonneg (R := R) hNk1) (letLat_nonneg (R := R) hNf1)
  have hmain := diffMaj_hit G_kp (B := A₀ - 2) hK (by positivity : 0 < 33 * siteConst R * capf)
    (mul_le_mul_of_nonneg_left hcfv (by positivity)) hsmall (letLat_nonneg (R := R) hNk1)
    (letLat_nonneg (R := R) hNf1) letLat_ok letLat_ok (letLat_hit hcv.le hNk1 hNk3)
    (letLat_hit hcf.le hNf1 hNf3)
  refine ⟨fun l => if ((0, 0) : LatticeSite) ∈ l.1 ∧ BulkShape R l.1 l.2 then
    ((1 + 16 * R * l.2 : ℝ) ^ 8) ^ 8 * (8 ^ 8 * diffMaj (letLat R Nk) (letLat R Nf) l.1 l.2) else 0,
    fun l => ?_, fun X s => ?_, fun S => diff_norm_le hR (x := ((0, 0) : LatticeSite))
      (p := fun l => ((0, 0) : LatticeSite) ∈ l.1 ∧ BulkShape R l.1 l.2)
      (fun l hl => ⟨hl.1, hl.2.1⟩) hdiff0 hmain (by linarith) S⟩
  · dsimp only; split_ifs
    · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hdiff0 _ _))
    · exact le_rfl
  · dsimp only
    by_cases hp : ((0, 0) : LatticeSite) ∈ X ∧ BulkShape R X s
    · rw [ite_eq_left hp]
      have hD0 : (0 : ℝ) ≤ 16 * R * s := by positivity
      have hXD : ∀ a ∈ X, latNorm a ≤ 16 * R * s := by
        intro a ha
        have h1 := (latDistNat_le_iff a (0, 0) _).mp (hp.2.2.2.2.dist_le ha hp.1)
        rw [latNorm_eq]; exact_mod_cast h1
      have hsub : ∀ X' ⊆ X, {q : LatticeSite → M.G | SmallOn M (4 * t) X q} ⊆
          {q | SmallOn M (4 * t) X' q} := fun X' hX' q hq e h1 h2 => hq e (hX' h1) (hX' h2)
      have h1 := clus_diff_C8 (T := T) (dist := latNorm) (t := t / (1 + 16 * R * s) ^ 8)
        (dom := {q | SmallOn M (4 * t) X q}) (kv := fun X s q => (errAct R Kv).lat ((X, ∅), s) q)
        (kf := fun X s q => (errAct R Fr).lat ((X, ∅), s) q) (letLat_nonneg (R := R) hNk1)
        (letLat_nonneg (R := R) hNf1) (Y := X) (s := s)
        (fun X' hX' s' _ => (errAct_lat_C8 hvs ht.le hNk1 hNk2 X' s' hD0
          fun a ha => hXD a (hX' ha)).weaken (hsub X' hX') le_rfl)
        (fun X' hX' s' _ => (errAct_lat_C8 hfs ht.le hNf1 hNf2 X' s' hD0
          fun a ha => hXD a (hX' ha)).weaken (hsub X' hX') le_rfl)
      have h2 := (h1.rescale (one_le_pow₀ (by linarith))).const_mul ((X.card : ℝ))⁻¹
      have hcard : (1 : ℝ) ≤ X.card := by exact_mod_cast Finset.card_pos.mpr ⟨_, hp.1⟩
      refine (h2.congr ?_).weaken subset_rfl ?_
      · funext q
        simp only [diffErr, ActPair.toErr]
        rw [ite_eq_left hp.1, diffAct_lat]
      · rw [abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (hdiff0 _ _))) (inv_le_one_of_one_le₀ hcard)
    · rw [ite_eq_right hp]
      refine (C8Bound.zero le_rfl).congr ?_
      funext q
      simp only [diffErr, ActPair.toErr]
      split_ifs with h0
      · by_contra h
        exact hp ⟨h0, diffErr_lat_shape hvs hfs (right_ne_zero_of_mul h) h0⟩
      · rfl

lemma diffErr_wind_bound (G_kp : KoteckyPreissFacts) (hKv : Kv.Reg T L Cadm P H A₀ capv)
    (hFr : Fr.Reg T L Cadm P H A₀ capf) (hR : 1 ≤ levelRad H) (ht : 0 < terminalCutoff P H)
    (hcf : 0 < capf) (hcfv : capf ≤ capv)
    (hsmall : 512 * siteConst (levelRad H) * (33 * siteConst (levelRad H) * capv) ≤ 1)
    (hB : B + 66 ≤ A₀) (m : ℕ) [NeZero m] (hm : LevelPeriod M L Cadm H m) (o : TorusSite m) :
    ∃ N : Finset (TorusSite m) × ℕ → ℝ, (∀ l, 0 ≤ N l) ∧
    (∀ X s, C8Bound M T (fun x => (torusSiteDist m o x : ℝ)) (terminalCutoff P H)
      {V | SmallOnTorus M m (4 * terminalCutoff P H) X V} ((diffErr (levelRad H) Kv Fr).wind m o X s)
      (N (X, s))) ∧
    ∀ S : Finset (Finset (TorusSite m) × ℕ), ∑ l ∈ S, Real.exp (B * l.2) * N l ≤
      diffCap (levelRad H) capv capf := by
  have hm4 := levelPeriod_four_le hm
  have hvs := hKv.str
  have hfs := hFr.str
  obtain ⟨Nk, hNk1, hNk2, hNk3⟩ := hKv.bulk_bound
  obtain ⟨Nf, hNf1, hNf2, hNf3⟩ := hFr.bulk_bound
  choose Mk hMk1 hMk2 hMk3 using hKv.wind_bound m hm
  choose Mf hMf1 hMf2 hMf3 using hFr.wind_bound m hm
  revert hvs hfs hNk2 hNf2 hMk2 hMf2 hsmall hR ht
  generalize levelRad H = R
  generalize terminalCutoff P H = t
  intro hR ht hsmall hvs hfs hNk2 hNf2 hMk2 hMf2
  have hK : 0 < siteConst R := by linarith [one_le_siteConst R]
  have hcv : 0 < capv := lt_of_lt_of_le hcf hcfv
  have hdiff0 := diffMaj_nonneg (letTor_nonneg (R := R) hNk1 hMk1) (letTor_nonneg (R := R) hNf1 hMf1)
  have hmain := diffMaj_hit G_kp (B := A₀ - 2) hK (by positivity : 0 < 33 * siteConst R * capf)
    (mul_le_mul_of_nonneg_left hcfv (by positivity)) hsmall (letTor_nonneg (R := R) hNk1 hMk1)
    (letTor_nonneg (R := R) hNf1 hMf1) letTor_ok letTor_ok (letTor_hit hR hNk1 hMk1 hNk3 hMk3)
    (letTor_hit hR hNf1 hMf1 hNf3 hMf3)
  refine ⟨fun l => if o ∈ l.1 ∧ WindShape R m o l.1 l.2 then
    ((1 + 16 * R * l.2 : ℝ) ^ 8) ^ 8 * (8 ^ 8 * diffMaj (letTor R Nk Mk) (letTor R Nf Mf) l.1 l.2)
      else 0,
    fun l => ?_, fun X s => ?_, fun S => diff_norm_le hR (x := o)
      (p := fun l => o ∈ l.1 ∧ WindShape R m o l.1 l.2)
      (fun l hl => ⟨hl.1, hl.2.1⟩) hdiff0 hmain (by linarith) S⟩
  · dsimp only; split_ifs
    · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hdiff0 _ _))
    · exact le_rfl
  · dsimp only
    by_cases hp : o ∈ X ∧ WindShape R m o X s
    · rw [ite_eq_left hp]
      have hD0 : (0 : ℝ) ≤ 16 * R * s := by positivity
      have hXD : ∀ a ∈ X, (torusSiteDist m o a : ℝ) ≤ 16 * R * s := by
        intro a ha
        have h1 := hp.2.2.2.2.2.dist_le hp.1 ha
        exact_mod_cast h1
      have hsub : ∀ X' ⊆ X, {V : TorusConfig M m | SmallOnTorus M m (4 * t) X V} ⊆
          {V | SmallOnTorus M m (4 * t) X' V} := fun X' hX' q hq e h1 h2 => hq e (hX' h1) (hX' h2)
      have h1 := clus_diff_C8 (T := T) (dist := fun x => (torusSiteDist m o x : ℝ))
        (t := t / (1 + 16 * R * s) ^ 8) (dom := {V | SmallOnTorus M m (4 * t) X V})
        (kv := fun X s V => (errAct R Kv).tor m ((X, ∅), s) V)
        (kf := fun X s V => (errAct R Fr).tor m ((X, ∅), s) V) (letTor_nonneg (R := R) hNk1 hMk1)
        (letTor_nonneg (R := R) hNf1 hMf1) (Y := X) (s := s)
        (fun X' hX' s' _ => (errAct_tor_C8 hvs hm ht.le hNk1 hNk2 hMk1 hMk2 X' s' o hD0
          fun a ha => hXD a (hX' ha)).weaken (hsub X' hX') le_rfl)
        (fun X' hX' s' _ => (errAct_tor_C8 hfs hm ht.le hNf1 hNf2 hMf1 hMf2 X' s' o hD0
          fun a ha => hXD a (hX' ha)).weaken (hsub X' hX') le_rfl)
      have h2 := (h1.rescale (one_le_pow₀ (by linarith))).const_mul ((X.card : ℝ))⁻¹
      have hcard : (1 : ℝ) ≤ X.card := by exact_mod_cast Finset.card_pos.mpr ⟨_, hp.1⟩
      refine (h2.congr ?_).weaken subset_rfl ?_
      · funext V
        simp only [diffErr, ActPair.toErr]
        rw [ite_eq_left ⟨hp.1, hp.2.2.1⟩, diffAct_tor]
      · rw [abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (hdiff0 _ _))) (inv_le_one_of_one_le₀ hcard)
    · rw [ite_eq_right hp]
      refine (C8Bound.zero le_rfl).congr ?_
      funext V
      simp only [diffErr, ActPair.toErr]
      split_ifs with h0
      · by_contra h
        exact hp ⟨h0.1, diffErr_tor_shape hvs hfs hm hm4 (right_ne_zero_of_mul h) h0.1 h0.2⟩
      · rfl

/-- **The connected sums with a new polymer form a regular family.** -/
theorem diffErr_reg (G_kp : KoteckyPreissFacts) (hKv : Kv.Reg T L Cadm P H A₀ capv)
    (hFr : Fr.Reg T L Cadm P H A₀ capf) (hR : 1 ≤ levelRad H) (ht : 0 < terminalCutoff P H)
    (hcf : 0 < capf) (hcfv : capf ≤ capv)
    (hsmall : 512 * siteConst (levelRad H) * (33 * siteConst (levelRad H) * capv) ≤ 1)
    (hB : B + 66 ≤ A₀) :
    (diffErr (levelRad H) Kv Fr).Reg T L Cadm P H B (diffCap (levelRad H) capv capf) := by
  have hS := diffErr_str hKv.str hFr.str fun m hm => levelPeriod_four_le hm
  exact ⟨hS.bulk_shape, hS.bulk_local, hS.bulk_meas, hS.bulk_spin, hS.bulk_square,
    diffErr_bulk_bound G_kp hKv hFr hR ht hcf hcfv hsmall hB, hS.wind_shape, hS.wind_local, hS.wind_meas,
    fun m _ hm o => diffErr_wind_bound G_kp hKv hFr hR ht hcf hcfv hsmall hB m hm o⟩

end PCMMassGap
