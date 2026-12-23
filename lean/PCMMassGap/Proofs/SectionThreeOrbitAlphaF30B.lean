-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaD30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaE30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, from the torus to the plane

* `alp_split`: a family as the sum of its homogeneous parts.
* `alp_sum_copies`: a field of period `n` on the torus of side `k n` gives `k²` copies of a sum over anchors.
* `alp_parts`: the parts of degree two and four of the second order, summed over a torus, against `alp_mean`.
* `alp_quart_sum`: the part of degree four is the next quartic list of Section 4.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Homogeneous parts -/

section Parts

variable {Λ : Type} {A B : ℝ} {w : Λ → ℝ} {P : Fam Λ}

lemma alpPart_homog (n : ℕ) (P : Fam Λ) : (alpPart n P).Homog n := fun i => i.2

lemma alpPart_normLe (n : ℕ) (h : P.NormLe A w B) : (alpPart n P).NormLe A w B := fun S => by
  refine le_trans (le_of_eq ?_) (h (S.map ⟨fun i : {i : P.ι // (P.m i).length = n} => i.1, Subtype.val_injective⟩))
  exact (Finset.sum_map S ⟨fun i : {i : P.ι // (P.m i).length = n} => i.1, Subtype.val_injective⟩
    fun i => pairNorm A (P.a i) * mprod w (P.m i)).symm

/-- The terms are summable at fields below the weight, if the degrees are bounded. -/
lemma alp_summable (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x) (h : P.NormLe A w B) {k : ℕ}
    (hlen : ∀ i, P.a i ≠ 0 → (P.m i).length ≤ k) {ζ : Λ → ℝ} {S : ℝ} (hS : 1 ≤ S) (hζ : ∀ x, |ζ x| ≤ S * w x) :
    Summable (P.term ζ) := by
  refine summable_of_pairNorm hA (Summable.of_nonneg_of_le (fun i => pairNorm_nonneg hA _) (fun i => ?_)
    ((h.summable hA hw).mul_left (S ^ k)))
  by_cases h0 : P.a i = 0
  · have h1 : P.term ζ i = 0 := by unfold Fam.term; rw [h0, smul_zero]
    rw [h1, h0, pairNorm_zero, zero_mul, mul_zero]
  · refine (Fam.pairNorm_term_le hA hζ i).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hS (hlen i h0))
      (mul_nonneg (pairNorm_nonneg hA _) (mprod_nonneg hw _))

/-- A family is the sum of its homogeneous parts. -/
lemma alp_split {D : Finset ℕ} (hD : ∀ i, P.a i ≠ 0 → (P.m i).length ∈ D) {ζ : Λ → ℝ} (hs : Summable (P.term ζ)) :
    P.ev ζ = ∑ n ∈ D, (alpPart n P).ev ζ := by
  classical
  have h1 : ∀ n, (alpPart n P).ev ζ = ∑' i, Set.indicator {i | (P.m i).length = n} (P.term ζ) i := fun n =>
    tsum_subtype {i : P.ι | (P.m i).length = n} (P.term ζ)
  simp only [h1]
  rw [← Summable.tsum_finsetSum fun n _ => hs.indicator _]
  refine tsum_congr fun i => ?_
  by_cases h0 : P.a i = 0
  · have h2 : P.term ζ i = 0 := by unfold Fam.term; rw [h0, smul_zero]
    rw [h2]
    exact (Finset.sum_eq_zero fun n _ => by simp [Set.indicator_apply, h2]).symm
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_ite_eq, ite_eq_left (hD i h0)]

end Parts

/-! ### 2. Copies of a field on a larger torus -/

/-- The torus of side `k n` as `k²` copies of the torus of side `n`. -/
lemma alp_sum_copies (k n : ℕ) [NeZero k] [NeZero n] (F : TorusSite n → ℝ) :
    ∑ x : TorusSite (k * n), F ((x.1.val : ZMod n), (x.2.val : ZMod n)) = (k : ℝ) ^ 2 * ∑ y, F y := by
  have h1 : ∀ G : ZMod n → ℝ, ∑ x : ZMod (k * n), G (x.val : ZMod n) = k * ∑ y, G y := fun G => by
    have e1 : ∀ (N : ℕ) [NeZero N] (g : ZMod N → ℝ), ∑ x : ZMod N, g x = ∑ i ∈ Finset.range N, g (i : ZMod N) := by
      intro N _ g
      refine (Finset.sum_bij (fun (i : ℕ) _ => (i : ZMod N)) (fun _ _ => Finset.mem_univ _) ?_ ?_ fun _ _ => rfl).symm
      · intro a ha b hb hab
        have h2 := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha), ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at h2
      · exact fun b _ => ⟨b.val, Finset.mem_range.mpr b.val_lt, ZMod.natCast_zmod_val b⟩
    rw [e1 (k * n), e1 n]
    have e2 : ∀ i ∈ Finset.range (k * n), G (((i : ZMod (k * n)).val : ℕ) : ZMod n) = G (i : ZMod n) := fun i hi => by
      rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)]
    rw [Finset.sum_congr rfl e2]
    clear e2
    have e3 : ∀ k : ℕ, ∑ i ∈ Finset.range (k * n), G (i : ZMod n) = k * ∑ i ∈ Finset.range n, G (i : ZMod n) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih]
        have : ∀ i, G ((k * n + i : ℕ) : ZMod n) = G (i : ZMod n) := fun i => by simp
        simp only [this]
        push_cast; ring
    exact e3 k
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h2 : ∀ x : ZMod (k * n), ∑ y : ZMod (k * n), F ((x.val : ZMod n), (y.val : ZMod n)) =
      k * ∑ y, F ((x.val : ZMod n), y) := fun x => h1 fun y => F ((x.val : ZMod n), y)
  simp only [h2]
  rw [← Finset.mul_sum, h1 fun x => ∑ y, F (x, y)]
  ring

/-- The field of period `n` on the torus of side `k n`. -/
def alpLift {d : ℕ} (k : ℕ) {n : ℕ} (Y : TorusSite n → Fin d → ℝ) (x : TorusSite (k * n)) : Fin d → ℝ :=
  Y ((x.1.val : ZMod n), (x.2.val : ZMod n))

lemma alpSee_lift {d : ℕ} (k n : ℕ) [NeZero k] [NeZero n] (Y : TorusSite n → Fin d → ℝ) (x : TorusSite (k * n)) :
    alpSee (alpLift k Y) x = alpSee Y ((x.1.val : ZMod n), (x.2.val : ZMod n)) := by
  have h1 : ∀ (u : ZMod (k * n)) (j : ℤ), (((u + (j : ZMod (k * n))).val : ℕ) : ZMod n) = (u.val : ZMod n) + (j : ZMod n) := by
    intro u j
    have hdvd : n ∣ k * n := Dvd.intro_left k rfl
    have e : ∀ v : ZMod (k * n), ((v.val : ℕ) : ZMod n) = ZMod.castHom hdvd (ZMod n) v := fun v => by
      rw [ZMod.castHom_apply, ZMod.natCast_val]
    rw [e, e, map_add, map_intCast]
  funext y
  unfold alpSee alpLift projTorus
  simp only [Prod.fst_add, Prod.snd_add, h1]
  rfl

/-- A sum over the anchors of a function of the field seen from the anchor. -/
lemma alp_see_copies {d : ℕ} (k n : ℕ) [NeZero k] [NeZero n] (Y : TorusSite n → Fin d → ℝ) (G : (CLeg d → ℝ) → ℝ) :
    ∑ O : TorusSite (k * n), G (alpSee (alpLift k Y) O) = (k : ℝ) ^ 2 * ∑ O : TorusSite n, G (alpSee Y O) := by
  simp only [alpSee_lift]
  exact alp_sum_copies k n fun O => G (alpSee Y O)

lemma alpSee_zero_site {d n : ℕ} (Y : TorusSite n → Fin d → ℝ) (O : TorusSite n) (a : Fin d) :
    alpSee Y O (0, a) = Y O a := by
  exact congrFun (congrArg Y (Prod.ext (by simp [projTorus]) (by simp [projTorus]))) a

lemma evalTorusQuart_see {σ : ℝ} {d : ℕ} (n : ℕ) [NeZero n] (c4 : (Fin 4 → Fin d) → FullPathCoeffSpace 4 σ)
    (f : TorusSite n → Fin d → ℝ) : evalTorusQuart n c4 f = ∑ O : TorusSite n, (fun Z : CLeg d → ℝ =>
      ∑ a : Fin 4 → Fin d, ∑' r : Fin 4 → LatticeSite, (c4 a).coeff r * ∏ k, (Z (r k, a k) - Z (0, a k))) (alpSee f O) := by
  unfold evalTorusQuart
  simp only [alpSee_zero_site]
  rfl

lemma evalTorusQuart_lift {σ : ℝ} {d : ℕ} (k n : ℕ) [NeZero k] [NeZero n] (c4 : (Fin 4 → Fin d) → FullPathCoeffSpace 4 σ)
    (f : TorusSite n → Fin d → ℝ) : evalTorusQuart (k * n) c4 (alpLift k f) = (k : ℝ) ^ 2 * evalTorusQuart n c4 f := by
  rw [evalTorusQuart_see, evalTorusQuart_see]
  exact alp_see_copies k n f fun Z : CLeg d → ℝ =>
    ∑ a : Fin 4 → Fin d, ∑' r : Fin 4 → LatticeSite, (c4 a).coeff r * ∏ k, (Z (r k, a k) - Z (0, a k))

lemma evalTorusQuart_smul_field {σ : ℝ} {d : ℕ} (n : ℕ) [NeZero n] (c4 : (Fin 4 → Fin d) → FullPathCoeffSpace 4 σ)
    (f : TorusSite n → Fin d → ℝ) (t : ℝ) :
    evalTorusQuart n c4 (fun x a => t * f x a) = t ^ 4 * evalTorusQuart n c4 f := by
  unfold evalTorusQuart
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun O _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun r => ?_
  simp only [Fin.prod_univ_four]
  ring

/-! ### 3. The parts of the second order on a torus -/

section Model

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β B r : ℝ}
  {s : DI M L σ β} {V : Fin 4 → Fam (Leg M.dim)}

/-- Norm and degrees of the second order. -/
lemma alp_kFam_facts (H : TorCtx M T L fam spec τ) (hV : VertexOrders M T fam spec s τ B r V) :
    (∃ B' : ℝ, (kFam L (planeCov fam s.h) V 2).NormLe s.A (cwt (τ / 200)) B') ∧
      ∀ i, (kFam L (planeCov fam s.h) V 2).a i ≠ 0 → ((kFam L (planeCov fam s.h) V 2).m i).length ∈ ({0, 2, 4} : Finset ℕ) := by
  constructor
  · obtain ⟨B', -, h⟩ := exists_kFam_norm (σ := σ) (β := β) H.toStepCtx (B := B) (ρ := τ / 200)
      (by have := H.τ_pos; positivity) (by have := H.τ_pos; linarith)
    exact ⟨B', h s V hV.norm (fun j i => by have := (hV.len j i).1; omega) 2⟩
  · intro i hi
    obtain ⟨h1, h2⟩ := kFam_length (planeCov fam s.h) hV.len 2 i hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

/-- The second order at multiples of a field that grows at most like the weight. -/
lemma alp_kFam_split (H : TorCtx M T L fam spec τ) (hV : VertexOrders M T fam spec s τ B r V) {ζ : CLeg M.dim → ℝ} {S : ℝ}
    (hζ : ∀ y, |ζ y| ≤ S * cwt (τ / 200) y) (t : ℝ) :
    ((kFam L (planeCov fam s.h) V 2).ev fun y => t * ζ y).1 =
      ((alpPart 0 (kFam L (planeCov fam s.h) V 2)).ev ζ).1 + t ^ 2 * ((alpPart 2 (kFam L (planeCov fam s.h) V 2)).ev ζ).1 +
        t ^ 4 * ((alpPart 4 (kFam L (planeCov fam s.h) V 2)).ev ζ).1 := by
  obtain ⟨⟨B', hB'⟩, hlen⟩ := alp_kFam_facts H hV
  set P := kFam L (planeCov fam s.h) V 2 with hP
  have hτ : 0 ≤ τ / 200 := by have := H.τ_pos; positivity
  have hs : Summable (P.term fun y => t * ζ y) := by
    refine alp_summable (k := 4) s.hA (fun y => (cwt_pos _ y).le) hB' (fun i hi => ?_) (S := |t| * |S| + 1)
      (by have := mul_nonneg (abs_nonneg t) (abs_nonneg S); linarith) fun y => ?_
    · have := hlen i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      omega
    · rw [abs_mul]
      have h1 := (cwt_pos (τ / 200) y).le
      calc |t| * |ζ y| ≤ |t| * (|S| * cwt (τ / 200) y) := mul_le_mul_of_nonneg_left
            ((hζ y).trans (mul_le_mul_of_nonneg_right (le_abs_self S) h1)) (abs_nonneg t)
        _ ≤ _ := by nlinarith
  rw [alp_split hlen hs]
  have e : ∀ n, (alpPart n P).ev (fun y => t * ζ y) = t ^ n • (alpPart n P).ev ζ := fun n =>
    Fam.ev_smul_field (alpPart_homog n P) t ζ
  simp only [e]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, pow_zero, one_mul]
  ring

/-- **The parts of the second order on a torus**, against the mean of the step. -/
theorem alp_parts (H : TorCtx M T L fam spec τ) (hrates : SectionFourRates fam) (hσ : 0 < σ) (hB : 0 ≤ B) (hr : 0 < r)
    (hV : VertexOrders M T fam spec s τ B r V) (hP : AlpSame T H.six fam s.h s.l.P4) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (n : ℕ) [NeZero n], ∃ Q : (TorusSite n → Fin M.dim → ℝ) → ℝ,
      (∀ (t : ℝ) Y, Q (fun x a => t * Y x a) = t ^ 2 * Q Y) ∧
      (∀ Y : TorusSite n → Fin M.dim → ℝ, (∀ x a, |Y x a| ≤ 1) →
        |evalTorusQuart n (liftColorQuart T (V4_bulk H.six fam (s.h + 1))) Y -
            ∑ O, ((alpPart 4 (kFam L (planeCov fam s.h) V 2)).ev (alpSee Y O)).1| ≤ C * ((n : ℝ) ^ 2 * Real.exp (-c * n)) ∧
        |Q Y - ∑ O, ((alpPart 2 (kFam L (planeCov fam s.h) V 2)).ev (alpSee Y O)).1| ≤
            C * ((n : ℝ) ^ 2 * Real.exp (-c * n))) ∧
      ∀ (f : TorusSite n → ℝ) (F : ℝ), (∀ x, |f x| ≤ F) →
        |∑ a, Q (fun x b => if b = a then f x else 0) - M.dim * (evalTorusQuadRaw n (sectionFourSource M T H.six fam s.h) f +
          evalTorusQuadComp (n * L) s.l.I2 fun x => ∑ y, torusP fam s.h n x y * f y)| ≤
            C * ((n : ℝ) ^ 4 * F ^ 2 * Real.exp (-c * n)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hmean⟩ := alp_mean H hrates hσ s.h s.l hP
  obtain ⟨C₂, c₂, hC₂, hc₂, htor⟩ := exists_torus_coef (σ := σ) (β := β) H hB (r := r) (R₀ := 2) (by norm_num)
  refine ⟨C₁ + 3 * C₂, min c₁ c₂, by positivity, lt_min hc₁ hc₂, fun n _ => ?_⟩
  obtain ⟨c₀, Q, hQ, hval, htr⟩ := hmean n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have he1 : Real.exp (-c₁ * n) ≤ Real.exp (-min c₁ c₂ * n) := Real.exp_le_exp.mpr (by
    have := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hn0; linarith)
  have he2 : Real.exp (-c₂ * n) ≤ Real.exp (-min c₁ c₂ * n) := Real.exp_le_exp.mpr (by
    have := mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hn0; linarith)
  refine ⟨Q, hQ, fun Y hY => ?_, fun f F hF => (htr f F hF).trans ?_⟩
  · set P := kFam L (planeCov fam s.h) V 2 with hPdef
    set q4 := evalTorusQuart n (liftColorQuart T (V4_bulk H.six fam (s.h + 1))) Y with hq4
    let S : ℕ → ℝ := fun j => ∑ O : TorusSite n, ((alpPart j P).ev (alpSee Y O)).1
    set e : ℝ := (n : ℝ) ^ 2 * (C₂ * Real.exp (-c₂ * n)) with he
    -- the comparison at the field `t Y`
    have key : ∀ t : ℝ, |t| ≤ 2 → |c₀ + t ^ 2 * Q Y + t ^ 4 * q4 - (S 0 + t ^ 2 * S 2 + t ^ 4 * S 4)| ≤ e := fun t ht => by
      have h1 : alpMean T fam spec s.h s.l n (fun x a => t * Y x a) = c₀ + t ^ 2 * Q Y + t ^ 4 * q4 := by
        rw [hval, hQ, evalTorusQuart_smul_field]
      have h2 := alp_total H hσ hB hr hV n fun x a => t * Y x a
      have h3 : ∀ O : TorusSite n, ((P.ev fun y => t * alpSee Y O y)).1 =
          ((alpPart 0 P).ev (alpSee Y O)).1 + t ^ 2 * ((alpPart 2 P).ev (alpSee Y O)).1 +
            t ^ 4 * ((alpPart 4 P).ev (alpSee Y O)).1 := fun O =>
        alp_kFam_split H hV (S := 1) (fun y => by
          rw [one_mul]
          exact (hY _ _).trans (one_le_cwt (by have := H.τ_pos; positivity) y)) t
      have h4 : S 0 + t ^ 2 * S 2 + t ^ 4 * S 4 = ∑ O : TorusSite n, (P.ev fun y => t * alpSee Y O y).1 := by
        simp only [h3, S, Finset.sum_add_distrib, Finset.mul_sum]
      rw [← h1, ← h2, h4, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _O : TorusSite n, C₂ * Real.exp (-c₂ * n) := Finset.sum_le_sum fun O _ => by
            refine htor s V hV n (fun x a => t * Y (O + x) a) (fun x a => ?_) 2
            rw [abs_mul]
            calc _ ≤ 2 * 1 := mul_le_mul ht (hY _ _) (abs_nonneg _) (by norm_num)
              _ = 2 := by norm_num
        _ = e := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, he]
            congr 1
            simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
    have k0 := abs_le.mp (key 0 (by norm_num))
    have k1 := abs_le.mp (key 1 (by norm_num))
    have k2 := abs_le.mp (key 2 (by norm_num))
    norm_num at k0 k1 k2
    have hbd : 3 * e ≤ (C₁ + 3 * C₂) * ((n : ℝ) ^ 2 * Real.exp (-min c₁ c₂ * n)) := by
      have h5 : C₂ * ((n : ℝ) ^ 2 * Real.exp (-c₂ * n)) ≤ C₂ * ((n : ℝ) ^ 2 * Real.exp (-min c₁ c₂ * n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he2 (by positivity)) hC₂
      have h6 : 0 ≤ C₁ * ((n : ℝ) ^ 2 * Real.exp (-min c₁ c₂ * n)) := by positivity
      rw [he]; nlinarith
    constructor
    · refine le_trans ?_ hbd
      change |q4 - S 4| ≤ _
      rw [abs_le]; constructor <;> linarith [k0.1, k0.2, k1.1, k1.2, k2.1, k2.2]
    · refine le_trans ?_ hbd
      change |Q Y - S 2| ≤ _
      rw [abs_le]; constructor <;> linarith [k0.1, k0.2, k1.1, k1.2, k2.1, k2.2]
  · refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left he1 (by positivity)) (by positivity) (by positivity)

/-- **The part of degree four**, exactly, on every torus. -/
theorem alp_quart_sum (H : TorCtx M T L fam spec τ) (hrates : SectionFourRates fam) (hσ : 0 < σ) (hB : 0 ≤ B) (hr : 0 < r)
    (hV : VertexOrders M T fam spec s τ B r V) (hP : AlpSame T H.six fam s.h s.l.P4) (n : ℕ) [NeZero n]
    (Y : TorusSite n → Fin M.dim → ℝ) :
    ∑ O : TorusSite n, ((alpPart 4 (kFam L (planeCov fam s.h) V 2)).ev (alpSee Y O)).1 =
      evalTorusQuart n (liftColorQuart T (V4_bulk H.six fam (s.h + 1))) Y := by
  obtain ⟨C, c, hC, hc, hpar⟩ := alp_parts H hrates hσ hB hr hV hP
  set P := kFam L (planeCov fam s.h) V 2 with hPdef
  -- fields of size at most one
  have hsmall : ∀ Y : TorusSite n → Fin M.dim → ℝ, (∀ x a, |Y x a| ≤ 1) →
      ∑ O : TorusSite n, ((alpPart 4 P).ev (alpSee Y O)).1 =
        evalTorusQuart n (liftColorQuart T (V4_bulk H.six fam (s.h + 1))) Y := fun Y hY => by
    set X := evalTorusQuart n (liftColorQuart T (V4_bulk H.six fam (s.h + 1))) Y -
      ∑ O : TorusSite n, ((alpPart 4 P).ev (alpSee Y O)).1 with hX
    have h1 : ∀ k : ℕ, |X| ≤ C * ((n : ℝ) ^ 2 * Real.exp (-(c * n)  * (k + 1 : ℕ))) := fun k => by
      obtain ⟨Q, -, h2, -⟩ := hpar ((k + 1) * n)
      have h3 := (h2 (alpLift (k + 1) Y) fun x a => hY _ a).1
      rw [evalTorusQuart_lift, alp_see_copies (k + 1) n Y fun Z => ((alpPart 4 P).ev Z).1, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity)] at h3
      have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
      refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) hk
      push_cast
      rw [show -c * ((↑k + 1) * (n : ℝ)) = -(c * n) * (↑k + 1) by ring]
      ring
    have hcn : 0 < c * n := mul_pos hc (Nat.cast_pos.mpr (NeZero.pos n))
    have h4 : Filter.Tendsto (fun k : ℕ => C * ((n : ℝ) ^ 2 * Real.exp (-(c * n) * (k + 1 : ℕ)))) Filter.atTop
        (nhds (C * ((n : ℝ) ^ 2 * 0))) := by
      refine (Filter.Tendsto.const_mul _ ?_).const_mul _
      refine Real.tendsto_exp_atBot.comp ?_
      refine Filter.Tendsto.const_mul_atTop_of_neg (by linarith) ?_
      exact tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
    have h5 : |X| ≤ C * ((n : ℝ) ^ 2 * 0) := ge_of_tendsto' h4 h1
    rw [mul_zero, mul_zero] at h5
    have h6 : X = 0 := abs_nonpos_iff.mp h5
    linarith
  -- all fields, by homogeneity
  set R : ℝ := 1 + ∑ x, ∑ a, |Y x a| with hR
  have hR0 : 0 < R := by
    have : 0 ≤ ∑ x, ∑ a, |Y x a| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hYR : ∀ x a, |R⁻¹ * Y x a| ≤ 1 := fun x a => by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hR0), inv_mul_le_iff₀ hR0, mul_one]
    have h1 := Finset.single_le_sum (f := fun a => |Y x a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    have h2 := Finset.single_le_sum (f := fun x => ∑ a, |Y x a|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ x)
    linarith
  have h1 := hsmall _ hYR
  rw [evalTorusQuart_smul_field] at h1
  have h2 : ∀ O : TorusSite n, ((alpPart 4 P).ev (alpSee (fun x a => R⁻¹ * Y x a) O)).1 =
      R⁻¹ ^ 4 * ((alpPart 4 P).ev (alpSee Y O)).1 := fun O => by
    have := Fam.ev_smul_field (alpPart_homog 4 P) R⁻¹ (alpSee Y O)
    exact congrArg Prod.fst this
  simp only [h2] at h1
  rw [← Finset.mul_sum] at h1
  exact mul_left_cancel₀ (pow_ne_zero 4 (inv_ne_zero hR0.ne')) h1

end Model

end PCMMassGap
