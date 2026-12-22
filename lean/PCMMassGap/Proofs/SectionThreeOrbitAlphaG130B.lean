-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaF30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaD130B
public import PCMMassGap.Proofs.SectionThreeOrbitListsIso30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, the first order vanishes on every torus

The mean of the first order over the fluctuation is linear in the coarse field: terms with an odd number of fluctuations have mean zero,
and the cubic term without fluctuation vanishes. A linear function that is invariant under the adjoint action is zero.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Parts of a family -/

section Sub

variable {Λ : Type} {A B : ℝ} {w : Λ → ℝ} {P : Fam Λ}

/-- The monomials with a property. -/
def alpSub (p : List Λ → Prop) (P : Fam Λ) : Fam Λ := ⟨{i : P.ι // p (P.m i)}, fun i => P.a i.1, fun i => P.m i.1⟩

lemma alpSub_normLe (p : List Λ → Prop) (h : P.NormLe A w B) : (alpSub p P).NormLe A w B := fun S => by
  classical
  refine le_trans (le_of_eq ?_) (h (S.map ⟨fun i : {i : P.ι // p (P.m i)} => i.1, Subtype.val_injective⟩))
  exact (Finset.sum_map S ⟨fun i : {i : P.ι // p (P.m i)} => i.1, Subtype.val_injective⟩
    fun i => pairNorm A (P.a i) * mprod w (P.m i)).symm

lemma alp_sub_split (φ : List Λ → ℕ) {D : Finset ℕ} (hD : ∀ i, P.a i ≠ 0 → φ (P.m i) ∈ D) {ζ : Λ → ℝ}
    (hs : Summable (P.term ζ)) : P.ev ζ = ∑ n ∈ D, (alpSub (fun l => φ l = n) P).ev ζ := by
  classical
  have h1 : ∀ n, (alpSub (fun l => φ l = n) P).ev ζ = ∑' i, Set.indicator {i | φ (P.m i) = n} (P.term ζ) i := fun n =>
    tsum_subtype {i : P.ι | φ (P.m i) = n} (P.term ζ)
  simp only [h1]
  rw [← Summable.tsum_finsetSum fun n _ => hs.indicator _]
  refine tsum_congr fun i => ?_
  by_cases h0 : P.a i = 0
  · have h2 : P.term ζ i = 0 := by unfold Fam.term; rw [h0, smul_zero]
    rw [h2]
    exact (Finset.sum_eq_zero fun n _ => by simp [Set.indicator_apply, h2]).symm
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_ite_eq, ite_eq_left (hD i h0)]

end Sub

/-! ### 2. Letters of the coarse field and of the fluctuation -/

section Letters

variable {M : PCMGroupRep} {L : ℕ} {m : ℕ} (Y Y' : TorusSite m → Fin M.dim → ℝ)
  (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim))

lemma alp_mprod_neg (l : List (Leg M.dim)) :
    mprod (zFld (L := L) Y (-Z)) l = (-1) ^ (fPart l).length * mprod (zFld (L := L) Y Z) l := by
  induction l with
  | nil => simp [fPart]
  | cons x l ih =>
    rcases x with p | p
    · rw [mprod_cons, mprod_cons, ih, fPart_cons_inl]
      change Y (projTorus m p.1) p.2 * _ = _ * (Y (projTorus m p.1) p.2 * _)
      ring
    · rw [mprod_cons, mprod_cons, ih, fPart_cons_inr, List.length_cons, pow_succ]
      change -Z (projTorus (m * L) p.1, p.2) * _ = _ * (Z (projTorus (m * L) p.1, p.2) * _)
      ring

lemma alp_mprod_noF (l : List (Leg M.dim)) (hl : (fPart l).length = 0) :
    mprod (zFld (L := L) Y Z) l = mprod (zFld (L := L) Y 0) l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rcases x with p | p
    · rw [mprod_cons, mprod_cons, ih (by rwa [fPart_cons_inl] at hl)]; rfl
    · rw [fPart_cons_inr, List.length_cons] at hl; omega

lemma alp_mprod_hasF (l : List (Leg M.dim)) (hl : (fPart l).length ≠ 0) : mprod (zFld (L := L) Y 0) l = 0 := by
  induction l with
  | nil => simp [fPart] at hl
  | cons x l ih =>
    rcases x with p | p
    · rw [mprod_cons, ih (by rwa [fPart_cons_inl] at hl), mul_zero]
    · rw [mprod_cons]
      change (0 : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) (projTorus (m * L) p.1, p.2) * _ = 0
      simp

lemma alp_mprod_noC (l : List (Leg M.dim)) (hl : (cPart l).length = 0) :
    mprod (zFld (L := L) Y Z) l = mprod (zFld (L := L) Y' Z) l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rcases x with p | p
    · rw [cPart_cons_inl, List.length_cons] at hl; omega
    · rw [mprod_cons, mprod_cons, ih (by rwa [cPart_cons_inr] at hl)]; rfl

/-- A monomial with one coarse letter is linear in the coarse field. -/
lemma alp_mprod_oneC (s t : ℝ) (l : List (Leg M.dim)) (hl : (cPart l).length = 1) :
    mprod (zFld (L := L) (fun x a => s * Y x a + t * Y' x a) Z) l =
      s * mprod (zFld (L := L) Y Z) l + t * mprod (zFld (L := L) Y' Z) l := by
  induction l with
  | nil => simp [cPart] at hl
  | cons x l ih =>
    rcases x with p | p
    · rw [cPart_cons_inl, List.length_cons] at hl
      have h0 : (cPart l).length = 0 := by omega
      rw [mprod_cons, mprod_cons, mprod_cons, alp_mprod_noC (fun x a => s * Y x a + t * Y' x a) Y Z l h0,
        alp_mprod_noC Y' Y Z l h0]
      change (s * Y (projTorus m p.1) p.2 + t * Y' (projTorus m p.1) p.2) * _ =
        s * (Y (projTorus m p.1) p.2 * _) + t * (Y' (projTorus m p.1) p.2 * _)
      ring
    · rw [mprod_cons, mprod_cons, mprod_cons, ih (by rwa [cPart_cons_inr] at hl)]
      change Z (projTorus (m * L) p.1, p.2) * _ = s * (Z (projTorus (m * L) p.1, p.2) * _) + t * (Z (projTorus (m * L) p.1, p.2) * _)
      ring

end Letters

/-! ### 3. The first order -/

lemma alp_expCoef_one {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (v w : Fin 4 → Ω → ℝ) :
    expCoef μ v w 1 = ∫ ω, v 0 ω ∂μ := by
  have hord : ∀ {n : ℕ} (js : Fin (n + 1) → Fin 4), n + 1 ≤ pickOrd js := fun {n} js => by
    unfold pickOrd
    calc n + 1 = ∑ _t : Fin (n + 1), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun t _ => Nat.le_add_left _ _
  have h0 : ∑ js : Fin (0 + 1) → Fin 4, (if pickOrd js = 1 then cexp μ (pickVW v w js) else 0) = ∫ ω, v 0 ω ∂μ := by
    rw [Finset.sum_eq_single fun _ => 0]
    · rw [ite_eq_left (by unfold pickOrd; simp)]
      exact alp_cexp_one μ _
    · intro js _ hjs
      refine ite_eq_right fun h => hjs (funext fun t => ?_)
      have ht : t = 0 := Fin.ext (by have := t.2; omega)
      unfold pickOrd at h
      simp only [Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
      rw [ht]; exact Fin.ext (by simpa using h)
    · exact fun h => absurd (Finset.mem_univ _) h
  have h2 : ∀ n, 1 ≤ n → ∑ js : Fin (n + 1) → Fin 4, (if pickOrd js = 1 then cexp μ (pickVW v w js) else 0) = 0 := fun n hn =>
    Finset.sum_eq_zero fun js _ => ite_eq_right fun h => by have := hord js; omega
  unfold expCoef
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    h0, h2 1 le_rfl, h2 2 (by norm_num), h2 3 (by norm_num)]
  norm_num

section Model

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β B r : ℝ}

/-- The law of the fluctuation is symmetric. -/
lemma alp_law_neg (H : TorCtx M T L fam spec τ) (h n : ℕ) [NeZero n] :
    (multivariateGaussian 0 (covMat fam h n M.dim)).map (fun Z => -Z) = multivariateGaussian 0 (covMat fam h n M.dim) := by
  have hS : (covMat fam h n M.dim).PosSemidef := (isPrec_colorCov H.six fam H.hhist h n M.dim).posSemidef
  refine gaussian_map_eq (θ' := fun Z => -Z) hS measurable_neg (fun x t => ?_) fun t => ?_
  · exact Finset.sum_congr rfl fun p _ => by simp
  · simp [Matrix.mulVec_neg]

set_option maxHeartbeats 800000 in
/-- **The first order vanishes on every torus.** -/
theorem alp_first (H : TorCtx M T L fam spec τ) (hσ : 0 < σ) (hB : 0 ≤ B) (hr : 0 < r) {s : DI M L σ β}
    {V : Fin 4 → Fam (Leg M.dim)} (hV : VertexOrders M T fam spec s τ B r V) (hl : s.l.IsInvariant T) (n : ℕ) [NeZero n]
    (Y : TorusSite n → Fin M.dim → ℝ) :
    expCoef ((fullModel T fam spec s.h s.l).law n) (vCo (L := L) V Y) (wCo (L := L) V Y) 1 = 0 := by
  classical
  have hτ := H.τ_pos
  obtain ⟨hVc, hcount⟩ := hV.core hτ.le
  set μ := (fullModel T fam spec s.h s.l).law n with hμ
  have hlaw : μ = multivariateGaussian 0 (covMat fam s.h n M.dim) := law_full s.h s.l n
  have : IsProbabilityMeasure μ := by rw [hlaw]; infer_instance
  set U : Fam (Leg M.dim) := (V 0).core with hU
  have hUa : ∀ i, U.a i ≠ 0 := fun i => i.2
  have hUlen : ∀ i, (U.m i).length = 1 ∨ (U.m i).length = 3 := fun i => by
    have := hVc.len 0 i
    change (U.m i).length ≤ 0 + 3 ∧ (U.m i).length % 2 = (0 + 1) % 2 at this
    omega
  have hw : ∀ x, 1 ≤ lwt (d := M.dim) L τ 0 x := fun x => one_le_lwt L hτ.le 0 x
  -- bound of a field
  have hbd : ∀ Y : TorusSite n → Fin M.dim → ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ x a, |Y x a| ≤ R := fun Y => by
    refine ⟨∑ x, ∑ a, |Y x a|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun x a => ?_⟩
    exact (Finset.single_le_sum (f := fun a => |Y x a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun x => ∑ a, |Y x a|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ x))
  have hfld : ∀ (Y : TorusSite n → Fin M.dim → ℝ) (Z : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim)),
      ∃ R : ℝ, 1 ≤ R ∧ ∀ x, |zFld (L := L) Y Z x| ≤ R * lwt L τ 0 x := fun Y Z => by
    obtain ⟨R, hR, hYR⟩ := hbd Y
    refine ⟨zN (L := L) R Z, one_le_zN hR Z, fun x => ?_⟩
    have := zFld_le hR hYR Z 0 x
    rw [shFld_zero] at this
    exact this.trans (le_mul_of_one_le_right (zero_le_one.trans (one_le_zN hR Z)) (hw x))
  have hsum : ∀ (p : List (Leg M.dim) → Prop) (Y : TorusSite n → Fin M.dim → ℝ)
      (Z : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim)), Summable ((alpSub p U).term (zFld (L := L) Y Z)) := fun p Y Z => by
    obtain ⟨R, hR, h1⟩ := hfld Y Z
    exact alp_summable (k := 3) s.hA (fun x => zero_le_one.trans (hw x)) (alpSub_normLe p (hVc.norm 0))
      (fun i _ => by rcases hUlen i.1 with h | h <;> change (U.m i.1).length ≤ 3 <;> omega) hR h1
  have hsumU : ∀ (Y : TorusSite n → Fin M.dim → ℝ) (Z : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim)),
      Summable (U.term (zFld (L := L) Y Z)) := fun Y Z => by
    obtain ⟨R, hR, h1⟩ := hfld Y Z
    exact alp_summable (k := 3) s.hA (fun x => zero_le_one.trans (hw x)) (hVc.norm 0)
      (fun i _ => by rcases hUlen i with h | h <;> change (U.m i).length ≤ 3 <;> omega) hR h1
  -- parts of the family with their means
  let F : ℕ → (TorusSite n → Fin M.dim → ℝ) → EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim) → ℝ := fun j Y Z =>
    ((alpSub (fun l => (cPart l).length = j) U).ev (zFld (L := L) Y Z)).1
  have hFi : ∀ j Y, Integrable (F j Y) μ := fun j Y => by
    obtain ⟨R, hR, hYR⟩ := hbd Y
    let W : Fin 4 → Fam (Leg M.dim) := fun i => alpSub (fun l => (cPart l).length = j) (V i).core
    have hW : VBound L s.A τ B W := ⟨s.hA, fun i => alpSub_normLe _ (hVc.norm i), fun i k => hVc.len i k.1⟩
    have hWc : ∀ i, Countable (W i).ι := fun i => by
      have := hcount i
      exact inferInstanceAs (Countable {k : (V i).core.ι // (cPart ((V i).core.m k)).length = j})
    have h1 := measurable_ev hτ.le hW hWc hR hYR 0 0
    simp only [shFld_zero] at h1
    obtain ⟨C₁, hC₁⟩ := zN_pow_le (M := M) (L := L) (m := n) hR (show 0 < holePrecLowerConst L / 4 by
      have := holePrecLowerConst_pos H.six; positivity) 7
    have h2 : Integrable (fun Z : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim) =>
        Real.exp (holePrecLowerConst L / 4 * ∑ p, Z p ^ 2)) μ := by
      rw [hlaw]
      exact (isPrec_colorCov H.six fam H.hhist s.h n M.dim).integrable_exp_sq
        (by have := holePrecLowerConst_pos H.six; linarith)
    refine (h2.const_mul (B * C₁)).mono' h1.aestronglyMeasurable (Filter.Eventually.of_forall fun Z => ?_)
    have h3 := hW.coef_le hB hτ.le hR hYR Z 0 0
    rw [shFld_zero] at h3
    rw [Real.norm_eq_abs]
    calc _ ≤ B * zN (L := L) R Z ^ 7 := h3
      _ ≤ B * (C₁ * Real.exp (holePrecLowerConst L / 4 * ∑ p, Z p ^ 2)) := mul_le_mul_of_nonneg_left (hC₁ Z) hB
      _ = _ := by ring
  have hFs : ∀ Y Z, (vCo (L := L) V Y 0 Z) = F 0 Y Z + F 1 Y Z + F 2 Y Z + F 3 Y Z := fun Y Z => by
    have h1 : vCo (L := L) V Y 0 Z = (U.ev (zFld (L := L) Y Z)).1 := by unfold vCo; rw [hU, Fam.core_ev]
    have h2 := alp_sub_split (fun l => (cPart l).length) (D := Finset.range 4) (P := U) (fun i _ => by
      have h3 := length_cPart_add_fPart (U.m i)
      change (cPart (U.m i)).length ∈ Finset.range 4
      rw [Finset.mem_range]
      have h4 : (U.m i).length ≤ 3 := by rcases hUlen i with h | h <;> omega
      exact lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt (le_of_eq h3) (Nat.lt_succ_of_le h4))) (hsumU Y Z)
    rw [h1, h2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Prod.fst_add]
    rfl
  -- an odd number of fluctuations has mean zero
  have hodd : ∀ j, j % 2 = 0 → ∀ Y, ∫ Z, F j Y Z ∂μ = 0 := fun j hj Y => by
    have h1 : ∀ Z, F j Y (-Z) = -F j Y Z := fun Z => by
      change ((∑' i, (alpSub (fun l => (cPart l).length = j) U).term (zFld (L := L) Y (-Z)) i) : RPair).1 = _
      have h2 : ∀ i, (alpSub (fun l => (cPart l).length = j) U).term (zFld (L := L) Y (-Z)) i =
          -(alpSub (fun l => (cPart l).length = j) U).term (zFld (L := L) Y Z) i := fun i => by
        unfold Fam.term
        rw [alp_mprod_neg]
        have h3 := length_cPart_add_fPart (U.m i.1)
        have h4 : (cPart (U.m i.1)).length = j := i.2
        have h5 : Odd (fPart (U.m i.1)).length := by
          rw [Nat.odd_iff]; rcases hUlen i.1 with h | h <;> omega
        change ((-1) ^ (fPart (U.m i.1)).length * mprod _ (U.m i.1)) • _ = -(mprod _ (U.m i.1) • _)
        rw [h5.neg_one_pow, neg_one_mul, neg_smul]
      rw [tsum_congr h2, tsum_neg]; rfl
    have h6 : ∫ Z, F j Y Z ∂μ = ∫ Z, F j Y (-Z) ∂μ := by
      have hm : μ.map (fun Z => -Z) = μ := by rw [hlaw]; exact alp_law_neg H s.h n
      conv_lhs => rw [← hm]
      exact integral_map measurable_neg.aemeasurable (by rw [hm]; exact (hFi j Y).1)
    simp only [h1, integral_neg] at h6
    linarith
  -- the cubic term without fluctuation
  have hthree : ∀ Y Z, F 3 Y Z = 0 := fun Y Z => by
    have h1 : ∀ Z, F 3 Y Z = ((alpPart 3 U).ev (zFld (L := L) Y 0)).1 := fun Z => by
      have e1 : (alpSub (fun l => (cPart l).length = 3) U).ev (zFld (L := L) Y Z) =
          ∑' i, Set.indicator {i | (cPart (U.m i)).length = 3} (U.term (zFld (L := L) Y Z)) i :=
        tsum_subtype {i : U.ι | (cPart (U.m i)).length = 3} (U.term (zFld (L := L) Y Z))
      have e2 : (alpPart 3 U).ev (zFld (L := L) Y 0) =
          ∑' i, Set.indicator {i | (U.m i).length = 3} (U.term (zFld (L := L) Y 0)) i :=
        tsum_subtype {i : U.ι | (U.m i).length = 3} (U.term (zFld (L := L) Y 0))
      change ((alpSub (fun l => (cPart l).length = 3) U).ev (zFld (L := L) Y Z)).1 = _
      rw [e1, e2]
      congr 1
      refine tsum_congr fun i => ?_
      have h3 := length_cPart_add_fPart (U.m i)
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      by_cases hc : (cPart (U.m i)).length = 3
      · have hf : (fPart (U.m i)).length = 0 := by rcases hUlen i with h | h <;> omega
        rw [ite_eq_left hc, ite_eq_left (by omega)]
        unfold Fam.term
        rw [alp_mprod_noF Y Z _ hf]
      · rw [ite_eq_right hc]
        split_ifs with h4
        · unfold Fam.term
          rw [alp_mprod_hasF Y _ (by omega), zero_smul]
        · rfl
    rw [h1]
    -- the value without fluctuation is homogeneous of degree one
    have h2 : ∀ t : ℝ, U.ev (fun x => t * zFld (L := L) Y (0 : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim)) x) =
        t • U.ev (zFld (L := L) Y 0) := fun t => by
      rw [hU, Fam.core_ev, Fam.core_ev]
      obtain ⟨R, -, hR⟩ := hfld Y 0
      obtain ⟨R', hR', hYR⟩ := hbd Y
      refine hV.first _ ⟨zN (L := L) R' 0, fun x => by
        have := zFld_le hR' hYR (0 : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim)) 0 x
        rwa [shFld_zero] at this⟩ (fun p => ?_) t
      change (0 : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim)) (projTorus (n * L) p.1, p.2) = 0
      simp
    have h3 : ∀ t : ℝ, U.ev (fun x => t * zFld (L := L) Y (0 : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim)) x) =
        t ^ 1 • (alpPart 1 U).ev (zFld (L := L) Y 0) + t ^ 3 • (alpPart 3 U).ev (zFld (L := L) Y 0) := fun t => by
      have e : (fun x => t * zFld (L := L) Y (0 : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim)) x) =
          zFld (L := L) (fun x a => t * Y x a) 0 := by
        funext x; rcases x with p | p
        · rfl
        · change t * (0 : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim)) (projTorus (n * L) p.1, p.2) =
            (0 : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim)) (projTorus (n * L) p.1, p.2)
          simp
      have h4 : Summable (U.term fun x => t * zFld (L := L) Y (0 : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim)) x) := by
        rw [e]; exact hsumU _ _
      rw [alp_split (D := {1, 3}) (fun i _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hUlen i) h4]
      rw [Finset.sum_insert (by decide), Finset.sum_singleton, Fam.ev_smul_field (alpPart_homog 1 U),
        Fam.ev_smul_field (alpPart_homog 3 U)]
    have h5 := (h3 1).symm.trans (h2 1)
    have h6 := (h3 2).symm.trans (h2 2)
    have h7 := congrArg Prod.fst h5
    have h8 := congrArg Prod.fst h6
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h7 h8
    linarith
  -- the mean is the part with one coarse letter
  let f : (TorusSite n → Fin M.dim → ℝ) → ℝ := fun Y => ∫ Z, vCo (L := L) V Y 0 Z ∂μ
  have hf : ∀ Y, f Y = ∫ Z, F 1 Y Z ∂μ := fun Y => by
    change ∫ Z, vCo (L := L) V Y 0 Z ∂μ = _
    simp only [hFs, hthree, add_zero]
    have e1 : ∫ Z, (F 0 Y Z + F 1 Y Z + F 2 Y Z) ∂μ = ∫ Z, (F 0 Y Z + F 1 Y Z) ∂μ + ∫ Z, F 2 Y Z ∂μ :=
      integral_add ((hFi 0 Y).add (hFi 1 Y)) (hFi 2 Y)
    have e2 : ∫ Z, (F 0 Y Z + F 1 Y Z) ∂μ = ∫ Z, F 0 Y Z ∂μ + ∫ Z, F 1 Y Z ∂μ := integral_add (hFi 0 Y) (hFi 1 Y)
    rw [e1, e2, hodd 0 rfl, hodd 2 rfl]; ring
  have hlin : ∀ (s t : ℝ) (Y Y' : TorusSite n → Fin M.dim → ℝ), f (fun x a => s * Y x a + t * Y' x a) = s * f Y + t * f Y' := by
    intro s' t Y Y'
    rw [hf, hf, hf, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hFi 1 Y).const_mul s') ((hFi 1 Y').const_mul t)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
    change ((∑' i, (alpSub (fun l => (cPart l).length = 1) U).term (zFld (L := L) (fun x a => s' * Y x a + t * Y' x a) Z) i) : RPair).1 =
      s' * ((alpSub (fun l => (cPart l).length = 1) U).ev (zFld (L := L) Y Z)).1 +
        t * ((alpSub (fun l => (cPart l).length = 1) U).ev (zFld (L := L) Y' Z)).1
    have h2 : ∀ i, (alpSub (fun l => (cPart l).length = 1) U).term (zFld (L := L) (fun x a => s' * Y x a + t * Y' x a) Z) i =
        s' • (alpSub (fun l => (cPart l).length = 1) U).term (zFld (L := L) Y Z) i +
          t • (alpSub (fun l => (cPart l).length = 1) U).term (zFld (L := L) Y' Z) i := fun i => by
      unfold Fam.term
      change mprod _ (U.m i.1) • _ = s' • mprod _ (U.m i.1) • _ + t • mprod _ (U.m i.1) • _
      rw [alp_mprod_oneC Y Y' Z s' t _ i.2, add_smul, smul_smul, smul_smul]
    rw [tsum_congr h2, ((hsum _ Y Z).const_smul s').tsum_add ((hsum _ Y' Z).const_smul t), tsum_const_smul'', tsum_const_smul'']
    rfl
  -- invariance
  have hinv : ∀ (u : M.G) (Y : TorusSite n → Fin M.dim → ℝ), f (fun x => adAct T u (Y x)) = f Y := fun u Y => by
    obtain ⟨R, hR, hYR⟩ := hbd Y
    have h1 := expCoef_ad hr H hσ.le hV hl u n hR hYR 1
    rwa [alp_expCoef_one, alp_expCoef_one] at h1
  -- fields at one site
  let e : TorusSite n → (Fin M.dim → ℝ) → TorusSite n → Fin M.dim → ℝ := fun x v y a => if y = x then v a else 0
  have hzero : f (fun _ _ => 0) = 0 := by
    have := hlin 0 0 (fun _ _ => 0) fun _ _ => 0
    simpa using this
  have hsumlin : ∀ {κ : Type} (S : Finset κ) (c : κ → ℝ) (Y : κ → TorusSite n → Fin M.dim → ℝ),
      f (fun x a => ∑ k ∈ S, c k * Y k x a) = ∑ k ∈ S, c k * f (Y k) := by
    intro κ S c Y
    induction S using Finset.induction_on with
    | empty => simpa using hzero
    | insert k S hk ih =>
      rw [Finset.sum_insert hk, ← ih]
      have := hlin (c k) 1 (Y k) fun x a => ∑ k ∈ S, c k * Y k x a
      rw [one_mul] at this
      rw [← this]
      congr 1; funext x a; rw [Finset.sum_insert hk, one_mul]
  have hsite : ∀ x v, f (e x v) = 0 := fun x v => by
    have h1 : ∀ v : Fin M.dim → ℝ, f (e x v) = ∑ a, v a * f (e x (Pi.single a 1)) := fun v => by
      rw [← hsumlin Finset.univ v fun a => e x (Pi.single a 1)]
      congr 1; funext y b
      simp only [e]
      split_ifs
      · simp [Pi.single_apply]
      · simp
    have h2 := lst_iso_one H.frame (fun a => f (e x (Pi.single a 1))) fun u v => by
      have h3 := hinv u (e x v)
      have h4 : (fun y => adAct T u (e x v y)) = e x (adAct T u v) := by
        funext y b
        simp only [e]
        split_ifs with hy
        · rfl
        · unfold adAct; simp
      rw [h4, h1, h1] at h3
      simpa only [mul_comm] using h3
    rw [h1]
    exact Finset.sum_eq_zero fun a _ => by rw [congrFun h2 a]; simp
  rw [alp_expCoef_one]
  change f Y = 0
  have h1 : Y = fun y a => ∑ x : TorusSite n, 1 * e x (Y x) y a := by
    funext y a; simp [e]
  rw [h1, hsumlin Finset.univ (fun _ => 1) fun x => e x (Y x)]
  exact Finset.sum_eq_zero fun x _ => by rw [hsite, mul_zero]

end Model

end PCMMassGap
