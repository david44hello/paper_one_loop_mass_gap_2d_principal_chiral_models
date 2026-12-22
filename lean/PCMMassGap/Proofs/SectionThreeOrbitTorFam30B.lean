-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitRelLog30B
import Mathlib

/-!
# Section 3, the canonical orbit: families along curves, coefficients on a torus as families

A family of bounded degree is Lipschitz on bounded fields and a polynomial along a polynomial curve of fields. The coefficients on a torus
of side `m` are families too (`exists_torus_fam`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Families along curves -/

lemma mprod_lipschitz {Λ : Type} {ζ ξ : Λ → ℝ} {R δ : ℝ} (hR : 1 ≤ R) (hζ : ∀ x, |ζ x| ≤ R) (hξ : ∀ x, |ξ x| ≤ R)
    (hd : ∀ x, |ζ x - ξ x| ≤ δ) (hδ : 0 ≤ δ) (l : List Λ) :
    |mprod ζ l - mprod ξ l| ≤ l.length * R ^ l.length * δ := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [mprod_cons, mprod_cons, List.length_cons]
    have h1 : ζ x * mprod ζ l - ξ x * mprod ξ l = ζ x * (mprod ζ l - mprod ξ l) + (ζ x - ξ x) * mprod ξ l := by ring
    have h2 : |mprod ξ l| ≤ R ^ l.length := by
      rw [abs_mprod]
      exact (mprod_le_mprod (fun _ => abs_nonneg _) hξ l).trans (le_of_eq (mprod_const R l))
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h3 := mul_le_mul (hζ x) ih (abs_nonneg _) hR0
    have h4 := mul_le_mul (hd x) h2 (abs_nonneg _) hδ
    have h5 : R ^ l.length ≤ R ^ (l.length + 1) := pow_le_pow_right₀ hR (Nat.le_succ _)
    calc _ ≤ R * (l.length * R ^ l.length * δ) + δ * R ^ l.length := add_le_add h3 h4
      _ ≤ R * (l.length * R ^ l.length * δ) + δ * R ^ (l.length + 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left h5 hδ)
      _ = _ := by push_cast; ring

namespace Fam

variable {Λ : Type} {A B : ℝ} {w : Λ → ℝ}

/-- Lipschitz bound on bounded fields. -/
lemma ev_lipschitz {P : Fam Λ} (hA : 0 ≤ A) (hw : ∀ x, 1 ≤ w x) (h : P.NormLe A w B) {N : ℕ}
    (hlen : ∀ i, P.a i ≠ 0 → (P.m i).length ≤ N) {R : ℝ} (hR : 1 ≤ R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ ξ : Λ → ℝ) (δ : ℝ),
      0 ≤ δ → (∀ x, |ζ x| ≤ R) → (∀ x, |ξ x| ≤ R) → (∀ x, |ζ x - ξ x| ≤ δ) → ‖P.ev ζ - P.ev ξ‖ ≤ C * δ := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hs := h.summable hA fun x => zero_le_one.trans (hw x)
  refine ⟨N * R ^ N * B, by have := h.nonneg; positivity, fun ζ ξ δ hδ hζ hξ hd => ?_⟩
  have s1 := summable_term_deg hA hw h hlen ⟨R, hζ⟩
  have s2 := summable_term_deg hA hw h hlen ⟨R, hξ⟩
  unfold ev
  rw [← s1.tsum_sub s2]
  have hbd : ∀ i, ‖P.term ζ i - P.term ξ i‖ ≤ (N * R ^ N * δ) * (pairNorm A (P.a i) * mprod w (P.m i)) := fun i => by
    unfold term
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    by_cases ha : P.a i = 0
    · rw [ha, norm_zero, mul_zero, pairNorm_zero, zero_mul, mul_zero]
    · have h1 := mprod_lipschitz hR hζ hξ hd hδ (P.m i)
      have h2 : ((P.m i).length : ℝ) * R ^ (P.m i).length * δ ≤ N * R ^ N * δ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast hlen i ha)
          (pow_le_pow_right₀ hR (hlen i ha)) (by positivity) (Nat.cast_nonneg _)) hδ
      exact mul_le_mul (h1.trans h2) ((norm_le_pairNorm hA _).trans (le_mul_of_one_le_right (pairNorm_nonneg hA _)
        (one_le_mprod hw _))) (norm_nonneg _) (by positivity)
  refine (tsum_of_norm_bounded (hs.mul_left _).hasSum hbd).trans ?_
  rw [tsum_mul_left]
  have h3 : ∑' i, pairNorm A (P.a i) * mprod w (P.m i) ≤ B := Real.tsum_le_of_sum_le
    (fun i => mul_nonneg (pairNorm_nonneg hA _) (mprod_nonneg (fun x => zero_le_one.trans (hw x)) _)) h
  calc _ ≤ (N * R ^ N * δ) * B := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

lemma mprod_powSpan {J : ℝ → Λ → ℝ} {q : ℕ} (hJ : ∀ x, (fun t => J t x) ∈ powSpan 0 q) (l : List Λ) :
    (fun t => mprod (J t) l) ∈ powSpan 0 (l.length * q) := by
  induction l with
  | nil =>
    simp only [mprod_nil]
    have h1 := powSpan_pow (a := 0) (N := 0) (i := 0) le_rfl le_rfl 1
    simp only [pow_zero, mul_one] at h1
    simpa using h1
  | cons x l ih =>
    simp only [mprod_cons, List.length_cons]
    have h1 := powSpan_mul (hJ x) ih
    have h2 : q + l.length * q = (l.length + 1) * q := by ring
    rw [h2, Nat.zero_add] at h1
    exact h1

/-- **Along a polynomial curve of bounded fields the value is a polynomial.** -/
lemma ev_powSpan {P : Fam Λ} (hA : 0 ≤ A) (hw : ∀ x, 1 ≤ w x) (h : P.NormLe A w B) {N q : ℕ}
    (hlen : ∀ i, P.a i ≠ 0 → (P.m i).length ≤ N) {J : ℝ → Λ → ℝ} (hJ : ∀ x, (fun t => J t x) ∈ powSpan 0 q)
    (hb : ∀ t, ∃ R : ℝ, ∀ x, |J t x| ≤ R) : (fun t => (P.ev (J t)).1) ∈ powSpan 0 (N * q) := by
  classical
  have hterm : ∀ i, (fun t => (P.term (J t) i).1) ∈ powSpan 0 (N * q) := fun i => by
    by_cases ha : P.a i = 0
    · have : (fun t => (P.term (J t) i).1) = 0 := by
        funext t; unfold term; rw [ha, smul_zero]; rfl
      rw [this]; exact Submodule.zero_mem _
    · have h1 := mprod_powSpan hJ (P.m i)
      have h2 := powSpan_mono (le_refl 0) (Nat.mul_le_mul_right q (hlen i ha)) h1
      have h3 := Submodule.smul_mem _ (P.a i).1 h2
      refine Eq.mp (congrArg (· ∈ powSpan 0 (N * q)) (funext fun t => ?_)) h3
      change (P.a i).1 * mprod (J t) (P.m i) = (mprod (J t) (P.m i) • P.a i).1
      rw [Prod.smul_fst, smul_eq_mul, mul_comm]
  refine powSpan_of_tendsto (F := (Filter.atTop : Filter (Finset P.ι)))
    (f := fun S t => ∑ i ∈ S, (P.term (J t) i).1) (fun S => ?_) fun t => ?_
  · have h1 := Submodule.sum_mem (powSpan 0 (N * q)) fun i (_ : i ∈ S) => hterm i
    refine Eq.mp (congrArg (· ∈ powSpan 0 (N * q)) (funext fun t => ?_)) h1
    rw [Finset.sum_apply]
  · have hs := summable_term_deg hA hw h hlen (hb t)
    exact hs.hasSum.map (AddMonoidHom.fst ℝ ℝ) continuous_fst

end Fam

/-! ### 2. Coefficients on a torus -/

section Torus

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ}

/-- Coefficients of the torus contraction as a family. -/
noncomputable def torKFam {d : ℕ} (L : ℕ) (C' : FLeg d → FLeg d → ℝ) (V : Fin 4 → Fam (Leg d)) (k m : ℕ) :
    Fam (CLeg d) where
  ι := Σ p : PickIdx, (Fin (p.1 : ℕ) → TorusSite m) × ∀ t, (V (p.2 t)).ι
  a i := (if pickOrd i.1.2 = k then pickWt i.1.1 * ((∏ t, ((V (i.1.2 t)).a (i.2.2 t)).1) *
    conn C' (fLists L (fun t => (V (i.1.2 t)).m (i.2.2 t)) fun t => cen (i.2.1 t))) else 0, 0)
  m i := cList (fun t => (V (i.1.2 t)).m (i.2.2 t)) fun t => cen (i.2.1 t)

/-- **The coefficients on a torus are values of a family.** -/
theorem exists_torus_fam (H : TorCtx M T L fam spec τ) {B : ℝ} (hB : 0 ≤ B) (h : ℕ) {V : Fin 4 → Fam (Leg M.dim)}
    (hV : VBound L 0 τ B V) (l : CanonLists M σ) (m : ℕ) [NeZero m] (k : ℕ) :
    ∃ (Q : Fam (CLeg M.dim)) (b : ℝ), Q.NormLe 0 (cwt 0) b ∧ (∀ i, (Q.m i).length ≤ 24) ∧
      ∀ Y : TorusSite m → Fin M.dim → ℝ, (∃ R : ℝ, ∀ x a, |Y x a| ≤ R) →
        expCoef ((fullModel T fam spec h l).law m) (vCo (L := L) V Y) (wCo (L := L) V Y) k = (Q.ev (yFld Y)).1 := by
  classical
  have hτ := H.τ_pos
  obtain ⟨hVc, hcount⟩ := hV.core hτ.le
  -- summability of the coefficients: the contraction at the field one
  have hone : ∀ (p : PickIdx) (z : Fin (p.1 : ℕ) → TorusSite m), Summable fun i : ∀ t, ((V (p.2 t)).core).ι =>
      (∏ t, (((V (p.2 t)).core).a (i t)).1) * conn (torCov fam h m)
        (fLists L (fun t => ((V (p.2 t)).core).m (i t)) fun t => cen (z t)) := fun p z => by
    have h1 := (hasSum_torTerm hτ.le hVc hcount H.six H.hhist hB h m (R₀ := 1) zero_le_one
      (Y := fun (_ : TorusSite m) (_ : Fin M.dim) => (1 : ℝ)) (fun _ _ => by simp) p.2 fun t => cen (z t)).summable
    refine h1.congr fun i => ?_
    unfold torTerm
    have h2 : ∀ l : List (CLeg M.dim), mprod (yFld fun (_ : TorusSite m) (_ : Fin M.dim) => (1 : ℝ)) l = 1 := fun l => by
      have := mprod_const (Λ := CLeg M.dim) 1 l
      rw [one_pow] at this; exact this
    rw [h2, mul_one]
  set Q : Fam (CLeg M.dim) := torKFam L (torCov fam h m) (fun j => (V j).core) k m with hQ
  have hlen : ∀ i, (Q.m i).length ≤ 24 := fun i => by
    change (cList _ _).length ≤ 24
    rw [length_cList]
    calc _ ≤ ∑ _t : Fin ((i.1.1 : ℕ) + 1), 6 := Finset.sum_le_sum fun t _ => by
          have h1 := length_cPart_add_fPart ((((V (i.1.2 t)).core).m (i.2.2 t)))
          have h2 := (hVc.len (i.1.2 t) (i.2.2 t)).1
          have h3 := (i.1.2 t).2
          change (cPart (((V (i.1.2 t)).core).m (i.2.2 t))).length ≤ 6
          change (((V (i.1.2 t)).core).m (i.2.2 t)).length ≤ _ at h2
          omega
      _ = ((i.1.1 : ℕ) + 1) * 6 := by simp
      _ ≤ 24 := by have := i.1.1.2; omega
  have hnorm0 : Summable fun i => ‖Q.a i‖ := by
    refine (summable_sigma_of_nonneg fun p => norm_nonneg _).mpr ⟨fun p => ?_, Summable.of_finite⟩
    refine (summable_prod_of_nonneg fun p => norm_nonneg _).mpr ⟨fun z => ?_, Summable.of_finite⟩
    by_cases hp : pickOrd p.2 = k
    · refine ((hone p z).abs.mul_left |pickWt p.1|).congr fun i => ?_
      change _ = ‖((if pickOrd p.2 = k then _ else 0, 0) : RPair)‖
      rw [ite_eq_left hp, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs]
      exact (abs_mul _ _).symm
    · refine summable_zero.congr fun i => ?_
      change 0 = ‖((if pickOrd p.2 = k then _ else 0, 0) : RPair)‖
      rw [ite_eq_right hp]; simp
  have hNorm : Q.NormLe 0 (cwt 0) (∑' i, ‖Q.a i‖) := fun S => by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hnorm0.sum_le_tsum S fun i _ => norm_nonneg _)
    have h1 : mprod (cwt 0) (Q.m i) = 1 := by
      have h2 : (cwt 0 : CLeg M.dim → ℝ) = fun _ => 1 := by funext y; unfold cwt; simp
      rw [h2, mprod_const, one_pow]
    rw [h1, mul_one]
    unfold pairNorm; simp
  refine ⟨Q, _, hNorm, hlen, fun Y hY => ?_⟩
  obtain ⟨R, hR⟩ := hY
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0 ⟨0, M.dim_pos⟩)
  have hvco : vCo (L := L) (m := m) V Y = vCo (L := L) (fun j => (V j).core) Y := by
    funext j Z; unfold vCo; simp only [Fam.core_ev]
  have hwco : wCo (L := L) (m := m) V Y = wCo (L := L) (fun j => (V j).core) Y := by
    funext j Z; unfold wCo; simp only [Fam.core_ev]
  have hs : Summable fun i => (Q.term (yFld Y) i).1 :=
    (Fam.summable_term_deg le_rfl (fun y => one_le_cwt le_rfl y) hNorm (fun i _ => hlen i)
      ⟨R, fun y => hR _ _⟩).map (AddMonoidHom.fst ℝ ℝ) continuous_fst
  have hev : (Q.ev (yFld Y)).1 = ∑' i, (Q.term (yFld Y) i).1 :=
    ((Fam.summable_term_deg le_rfl (fun y => one_le_cwt le_rfl y) hNorm (fun i _ => hlen i)
      ⟨R, fun y => hR _ _⟩).hasSum.map (AddMonoidHom.fst ℝ ℝ) continuous_fst).tsum_eq.symm
  have hterm : ∀ (p : PickIdx) (z : Fin (p.1 : ℕ) → TorusSite m) (i : ∀ t, ((V (p.2 t)).core).ι),
      (Q.term (yFld Y) ⟨p, z, i⟩).1 = (if pickOrd p.2 = k then pickWt p.1 else 0) *
        torTerm L (torCov fam h m) (fun t => (V (p.2 t)).core) (yFld Y) i fun t => cen (z t) := fun p z i => by
    unfold Fam.term torTerm
    change mprod (yFld Y) (cList _ _) * (if pickOrd p.2 = k then _ else 0) = _
    split_ifs <;> ring
  have hsig := Summable.tsum_sigma (f := fun q : Σ p : PickIdx, (Fin (p.1 : ℕ) → TorusSite m) ×
    ∀ t, ((V (p.2 t)).core).ι => (Q.term (yFld Y) q).1) hs
  rw [hev]
  refine Eq.trans ?_ hsig.symm
  rw [tsum_fintype]
  unfold expCoef
  rw [Fintype.sum_sigma, Finset.sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun js _ => ?_
  have hsp : Summable fun q : (Fin (n : ℕ) → TorusSite m) × ∀ t, ((V (js t)).core).ι =>
      (Q.term (yFld Y) ⟨⟨n, js⟩, q⟩).1 := hs.sigma_factor ⟨n, js⟩
  rw [hsp.tsum_prod, tsum_fintype]
  simp only [hterm ⟨n, js⟩, tsum_mul_left]
  rw [← Finset.mul_sum]
  by_cases hp : pickOrd js = k
  · rw [ite_eq_left hp, ite_eq_left hp]
    change (-1 : ℝ) ^ (n : ℕ) / _ * _ = pickWt n * _
    unfold pickWt
    congr 1
    rw [law_full, hvco, hwco, cexp_pick hτ.le hVc hcount H.six H.hhist hB h m hR0 hR js]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact (hasSum_torTerm hτ.le hVc hcount H.six H.hhist hB h m hR0 hR js fun t => cen (z t)).tsum_eq.symm
  · rw [ite_eq_right hp, ite_eq_right hp, mul_zero, zero_mul]

end Torus

end PCMMassGap
