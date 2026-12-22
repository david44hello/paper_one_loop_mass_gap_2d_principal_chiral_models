-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionFourBase30B
import Mathlib

/-!
# Section 4: torus evaluations are linear in the list, and the terminal quadratic

Linearity of the raw quadratic and the quartic torus evaluations in the coefficient list, and a bound for
the compensated quadratic evaluation in terms of the sum of the squares of the field (`v1.tex` lines
1506-1535).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

lemma one_le_quadPacketWeight_sfq {σ : ℝ} (hσ : 0 ≤ σ) (rs : LatticeSite × LatticeSite) :
    1 ≤ quadPacketWeight σ rs := by
  have h0 : (0 : ℝ) ≤ ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) := by
    exact_mod_cast add_nonneg (add_nonneg (add_nonneg (abs_nonneg rs.1.1) (abs_nonneg rs.1.2))
      (abs_nonneg rs.2.1)) (abs_nonneg rs.2.2)
  have hp1 : 1 ≤ pathWeight σ (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) := by
    unfold pathWeight
    have he := Real.one_le_exp (mul_nonneg hσ (by linarith :
      (0 : ℝ) ≤ 1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)))
    have hsq : 1 ≤ (1 + (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ))) ^ 2 := by nlinarith
    nlinarith
  have hp3 : 0 ≤ (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * pathWeight σ 3 :=
    mul_nonneg (by positivity) (by unfold pathWeight; positivity)
  unfold quadPacketWeight
  linarith

lemma fullQuad_abs_summable_sfq {σ : ℝ} (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) :
    Summable (fun rs : LatticeSite × LatticeSite => |c.coeff rs|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun rs => le_mul_of_one_le_right (abs_nonneg _) (one_le_quadPacketWeight_sfq hσ rs)) c.summable

lemma fullPath4_abs_summable_sfq {σ : ℝ} (hσ : 0 ≤ σ) (c : FullPathCoeffSpace 4 σ) :
    Summable (fun r : Fin 4 → LatticeSite => |c.coeff r|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun r => ?_) c.summable
  have hu : 0 ≤ pathParam r := by
    unfold pathParam
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => by
      exact_mod_cast add_nonneg (abs_nonneg (r i).1) (abs_nonneg (r i).2))
  refine le_mul_of_one_le_right (abs_nonneg _) ?_
  unfold pathWeight
  have he : 1 ≤ Real.exp (σ * pathParam r) := Real.one_le_exp (mul_nonneg hσ hu)
  have hsq : 1 ≤ (1 + pathParam r) ^ 2 := by nlinarith
  nlinarith

/-- Differences of a torus field are bounded by twice its sum of absolute values. -/
lemma torus_diff_le_sfq {n : ℕ} [NeZero n] (v : TorusSite n → ℝ) (x y : TorusSite n) :
    |v x - v y| ≤ 2 * ∑ o : TorusSite n, |v o| := by
  have hle : ∀ o : TorusSite n, |v o| ≤ ∑ o : TorusSite n, |v o| := fun o =>
    Finset.single_le_sum (f := fun x : TorusSite n => |v x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ o)
  exact (abs_sub _ _).trans (by linarith [hle x, hle y])

/-- The raw quadratic evaluation is additive in the list. The two lists may carry different weights. -/
lemma evalTorusQuadRaw_add_sfq {σ τ ρ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (n : ℕ) [NeZero n]
    (c : FullQuadCoeffSpace ρ) (c₁ : FullQuadCoeffSpace σ) (c₂ : FullQuadCoeffSpace τ)
    (hc : ∀ rs, c.coeff rs = c₁.coeff rs + c₂.coeff rs) (v : TorusSite n → ℝ) :
    evalTorusQuadRaw n c v = evalTorusQuadRaw n c₁ v + evalTorusQuadRaw n c₂ v := by
  unfold evalTorusQuadRaw
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun O _ => ?_
  have hs : ∀ {κ : ℝ} (_ : 0 ≤ κ) (c' : FullQuadCoeffSpace κ), Summable (fun rs : LatticeSite × LatticeSite =>
      c'.coeff rs * ((v (O + projTorus n rs.1) - v O) * (v (O + projTorus n rs.2) - v O))) := fun hκ c' => by
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun rs => ?_)
      ((fullQuad_abs_summable_sfq hκ c').mul_right
        ((2 * ∑ o : TorusSite n, |v o|) * (2 * ∑ o : TorusSite n, |v o|))))
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (torus_diff_le_sfq v _ _) (torus_diff_le_sfq v _ _)
      (abs_nonneg _) (by positivity)) (abs_nonneg _)
  rw [← (hs hσ c₁).tsum_add (hs hτ c₂)]
  exact tsum_congr fun rs => by rw [hc rs]; ring

/-- The lifted quartic evaluation is additive in the list. -/
lemma evalTorusQuart_lift_add_sfq {M : PCMGroupRep} {σ : ℝ} (hσ : 0 ≤ σ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (n : ℕ) [NeZero n]
    (c c₁ c₂ : FullPathCoeffSpace 4 σ) (hc : ∀ r, c.coeff r = c₁.coeff r + c₂.coeff r)
    (f : TorusSite n → Fin M.dim → ℝ) :
    evalTorusQuart n (liftColorQuart T c) f =
      evalTorusQuart n (liftColorQuart T c₁) f + evalTorusQuart n (liftColorQuart T c₂) f := by
  unfold evalTorusQuart
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun O _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hB : ∀ (r : Fin 4 → LatticeSite),
      |∏ k : Fin 4, (f (O + projTorus n (r k)) (a k) - f O (a k))| ≤
        ∏ k : Fin 4, (2 * ∑ o : TorusSite n, |f o (a k)|) := fun r => by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun k _ => torus_diff_le_sfq (fun x => f x (a k)) _ _)
  have hs : ∀ c' : FullPathCoeffSpace 4 σ, Summable (fun r : Fin 4 → LatticeSite =>
      (liftColorQuart T c' a).coeff r * ∏ k : Fin 4, (f (O + projTorus n (r k)) (a k) - f O (a k))) := fun c' => by
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun r => ?_)
      ((fullPath4_abs_summable_sfq hσ (liftColorQuart T c' a)).mul_right
        (∏ k : Fin 4, (2 * ∑ o : TorusSite n, |f o (a k)|))))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB r) (abs_nonneg _)
  rw [← (hs c₁).tsum_add (hs c₂)]
  refine tsum_congr fun r => ?_
  have h1 : (liftColorQuart T c a).coeff r = (liftColorQuart T c₁ a).coeff r + (liftColorQuart T c₂ a).coeff r := by
    change symQuarticTensor (T (a 0)) (T (a 1)) (T (a 2)) (T (a 3)) * c.coeff r =
      symQuarticTensor (T (a 0)) (T (a 1)) (T (a 2)) (T (a 3)) * c₁.coeff r +
      symQuarticTensor (T (a 0)) (T (a 1)) (T (a 2)) (T (a 3)) * c₂.coeff r
    rw [hc r]; ring
  rw [h1]; ring

/-- One compensated packet is bounded by the square of the field times the weight of the packet. -/
lemma torusSquareAvgQuadPacket_abs_le_sfq {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) [NeZero n] (v : TorusSite n → ℝ)
    (O : TorusSite n) (rs : LatticeSite × LatticeSite) :
    |torusSquareAvgQuadPacket n v O rs.1 rs.2| ≤
      (4 * (1 + (pathWeight σ 3)⁻¹)) * (∑ o : TorusSite n, |v o|) ^ 2 * quadPacketWeight σ rs := by
  set B : ℝ := ∑ o : TorusSite n, |v o| with hB
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdiff : ∀ x y : TorusSite n, |v x - v y| ≤ 2 * B := torus_diff_le_sfq v
  unfold torusSquareAvgQuadPacket
  have h1 : |(1 / 8 : ℝ) * ∑ g : Fin 8,
      (v (O + projTorus n (squareSym g rs.1)) - v O) *
      (v (O + projTorus n (squareSym g rs.2)) - v O)| ≤ 4 * B ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    calc (1 / 8 : ℝ) * |∑ g : Fin 8, _|
        ≤ (1 / 8 : ℝ) * ∑ _g : Fin 8, (2 * B) * (2 * B) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun g _ => by
              rw [abs_mul]; exact mul_le_mul (hdiff _ _) (hdiff _ _) (abs_nonneg _) (by positivity)))
            (by positivity)
      _ = 4 * B ^ 2 := by simp [Finset.sum_const, Finset.card_univ]; ring
  have h2 : |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
      ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2)| ≤
      (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * (4 * B ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hint : |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)| =
        (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) := by simp
    rw [hint]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcard4 : unitSteps2D.card = 4 := by decide
    calc (1 / 4 : ℝ) * |∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2|
        ≤ (1 / 4 : ℝ) * ∑ _e ∈ unitSteps2D, (2 * B) ^ 2 :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun e _ => by
              rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hdiff _ _) 2)) (by positivity)
      _ = 4 * B ^ 2 := by rw [Finset.sum_const, hcard4, nsmul_eq_mul]; norm_num; ring
  have hp3_pos : 0 < pathWeight σ 3 := by unfold pathWeight; positivity
  have hw1 := one_le_quadPacketWeight_sfq hσ rs
  have hw2 : (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) ≤ (pathWeight σ 3)⁻¹ * quadPacketWeight σ rs := by
    rw [inv_mul_eq_div, le_div_iff₀ hp3_pos]
    unfold quadPacketWeight
    linarith [show 0 ≤ pathWeight σ (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) by
      unfold pathWeight; positivity]
  have htri := (abs_sub ((1 / 8 : ℝ) * ∑ g : Fin 8,
      (v (O + projTorus n (squareSym g rs.1)) - v O) * (v (O + projTorus n (squareSym g rs.2)) - v O))
    (((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
      ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2))).trans (add_le_add h1 h2)
  have h4B : 4 * B ^ 2 ≤ 4 * B ^ 2 * quadPacketWeight σ rs := le_mul_of_one_le_right (by positivity) hw1
  have h4B2 := mul_le_mul_of_nonneg_right hw2 (show 0 ≤ 4 * B ^ 2 by positivity)
  linarith

/-- The compensated evaluation is bounded by the sum of the squares of the field times the norm. -/
lemma evalTorusQuadComp_abs_le_sfq {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) [NeZero n] (c : FullQuadCoeffSpace σ)
    (v : TorusSite n → ℝ) :
    |evalTorusQuadComp n c v| ≤
      (4 * (1 + (pathWeight σ 3)⁻¹) * (n : ℝ) ^ 4) * (∑ o : TorusSite n, v o ^ 2) * weightedL1Norm c := by
  have hp3_pos : 0 < pathWeight σ 3 := by unfold pathWeight; positivity
  have hcard : (Fintype.card (TorusSite n) : ℝ) = (n : ℝ) ^ 2 := by
    simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
  have hB2 : (∑ o : TorusSite n, |v o|) ^ 2 ≤ (n : ℝ) ^ 2 * ∑ o : TorusSite n, v o ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (TorusSite n))) (f := fun o => |v o|)
    simpa only [Finset.card_univ, hcard, sq_abs] using h
  set K : ℝ := (4 * (1 + (pathWeight σ 3)⁻¹)) * (∑ o : TorusSite n, |v o|) ^ 2 with hK
  have hK_nn : 0 ≤ K := by positivity
  have hterm : ∀ O : TorusSite n,
      |∑' rs : LatticeSite × LatticeSite, c.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2| ≤
        K * weightedL1Norm c := fun O => by
    have hb : ∀ rs : LatticeSite × LatticeSite, ‖c.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2‖ ≤
        K * (|c.coeff rs| * quadPacketWeight σ rs) := fun rs => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (torusSquareAvgQuadPacket_abs_le_sfq hσ n v O rs)
        (abs_nonneg _)).trans_eq (by ring)
    have h := tsum_of_norm_bounded (c.summable.mul_left K).hasSum hb
    rw [tsum_mul_left] at h
    rw [← Real.norm_eq_abs]
    exact h
  have hN : 0 ≤ weightedL1Norm c := weightedL1Norm_nonneg (fun rs => (quadPacketWeight_pos σ rs).le) c
  unfold evalTorusQuadComp
  calc |∑ O : TorusSite n, ∑' rs : LatticeSite × LatticeSite,
          c.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2|
      ≤ ∑ _O : TorusSite n, K * weightedL1Norm c :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun O _ => hterm O)
    _ = (n : ℝ) ^ 2 * (K * weightedL1Norm c) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    _ ≤ (n : ℝ) ^ 2 * (((4 * (1 + (pathWeight σ 3)⁻¹)) * ((n : ℝ) ^ 2 * ∑ o : TorusSite n, v o ^ 2)) *
          weightedL1Norm c) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hN) (by positivity)
        exact mul_le_mul_of_nonneg_left hB2 (by positivity)
    _ = _ := by ring

/-- The compensated evaluation of a measurable field is measurable. -/
lemma evalTorusQuadComp_aestronglyMeasurable_sfq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) [NeZero n] (c : FullQuadCoeffSpace σ) (f : Ω → TorusSite n → ℝ)
    (hf : ∀ x, Measurable (fun ω => f ω x)) :
    AEStronglyMeasurable (fun ω => evalTorusQuadComp n c (f ω)) μ := by
  unfold evalTorusQuadComp
  refine Finset.aestronglyMeasurable_fun_sum _ fun O _ => ?_
  have hs : ∀ ω, Summable (fun rs : LatticeSite × LatticeSite =>
      c.coeff rs * torusSquareAvgQuadPacket n (f ω) O rs.1 rs.2) := fun ω =>
    Summable.of_norm_bounded
      (c.summable.mul_left ((4 * (1 + (pathWeight σ 3)⁻¹)) * (∑ o : TorusSite n, |f ω o|) ^ 2)) fun rs => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (torusSquareAvgQuadPacket_abs_le_sfq hσ n (f ω) O rs)
          (abs_nonneg _)).trans_eq (by ring)
  have hmeas : ∀ S : Finset (LatticeSite × LatticeSite), AEStronglyMeasurable
      (fun ω => ∑ rs ∈ S, c.coeff rs * torusSquareAvgQuadPacket n (f ω) O rs.1 rs.2) μ := fun S => by
    refine (Finset.measurable_fun_sum S fun rs _ => Measurable.const_mul ?_ _).aestronglyMeasurable
    unfold torusSquareAvgQuadPacket
    exact ((Finset.measurable_fun_sum _ fun g _ =>
      ((hf _).sub (hf _)).mul ((hf _).sub (hf _))).const_mul _).sub
      (((Finset.measurable_fun_sum _ fun e _ => ((hf _).sub (hf _)).pow_const 2).const_mul _).const_mul _)
  exact aestronglyMeasurable_of_tendsto_ae Filter.atTop hmeas
    (Filter.Eventually.of_forall fun ω => (hs ω).hasSum)

end PCMMassGap
