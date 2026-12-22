-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaWave30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, quadratic lists at slowly varying fields

* `alp_raw_wave`: a raw quadratic list at a wave in one direction.
* `alp_comp_wave`, `alp_comp_tendsto`: compensated packets at the interpolated field tend to zero per site.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Filter Topology

/-- Sums against the kernel of the slowly varying fields. -/
lemma alp_kap_summable {ι : Type*} {a : ι → ℝ} {u v : ι → ℝ} (hs : Summable fun k => |a k| * (|u k| * |v k|)) (n : ℕ)
    [NeZero n] : Summable fun k => a k * alpKap n (u k) (v k) :=
  Summable.of_norm_bounded (hs.mul_left 2) fun k => by
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ |a k| * (2 * (|u k| * |v k|)) := mul_le_mul_of_nonneg_left (alpKap_le n _ _) (abs_nonneg _)
      _ = _ := by ring

lemma alp_kap_tsum_le {ι : Type*} {a : ι → ℝ} {u v : ι → ℝ} (hs : Summable fun k => |a k| * (|u k| * |v k|)) (n : ℕ)
    [NeZero n] : |∑' k, a k * alpKap n (u k) (v k)| ≤ 2 * ∑' k, |a k| * (|u k| * |v k|) := by
  rw [← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm (alp_kap_summable hs n).norm).trans
    ((alp_kap_summable hs n).norm.tsum_le_tsum (fun k => ?_) (hs.mul_left 2))
  rw [Real.norm_eq_abs, abs_mul]
  calc _ ≤ |a k| * (2 * (|u k| * |v k|)) := mul_le_mul_of_nonneg_left (alpKap_le n _ _) (abs_nonneg _)
    _ = _ := by ring

lemma alp_kap_tendsto {ι : Type*} {a : ι → ℝ} {u v : ι → ℝ} (hs : Summable fun k => |a k| * (|u k| * |v k|)) :
    Tendsto (fun n : ℕ => ∑' k, a k * alpKap (n + 1) (u k) (v k)) atTop (𝓝 (∑' k, a k * (u k * v k))) := by
  refine tendsto_tsum_of_dominated_convergence (hs.mul_left 2) (fun k => (alpKap_tendsto _ _).const_mul _)
    (Eventually.of_forall fun n k => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc _ ≤ |a k| * (2 * (|u k| * |v k|)) := mul_le_mul_of_nonneg_left (alpKap_le (n + 1) _ _) (abs_nonneg _)
    _ = _ := by ring

/-! ### 1. Raw lists -/

/-- Length of a displacement. -/
def alpLen (u : LatticeSite) : ℝ := ((|u.1| + |u.2| : ℤ) : ℝ)

lemma alpLen_nonneg (u : LatticeSite) : 0 ≤ alpLen u := by unfold alpLen; positivity

lemma alpCo_le (i : Bool) (u : LatticeSite) : |(alpCo i u : ℝ)| ≤ alpLen u := by
  unfold alpCo alpLen
  have h1 : (0 : ℝ) ≤ |(u.1 : ℝ)| := abs_nonneg _
  have h2 : (0 : ℝ) ≤ |(u.2 : ℝ)| := abs_nonneg _
  cases i <;> push_cast <;> simp

/-- The weight of a quadratic list dominates the squares of the displacements. -/
lemma alp_weight {σ : ℝ} (hσ : 0 ≤ σ) (rs : LatticeSite × LatticeSite) :
    (1 + alpLen rs.1) * (1 + alpLen rs.2) ≤ quadPacketWeight σ rs := by
  have h1 := alpLen_nonneg rs.1
  have h2 := alpLen_nonneg rs.2
  have e : ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) = alpLen rs.1 + alpLen rs.2 := by
    unfold alpLen; push_cast; ring
  have hp3 : 0 ≤ (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * pathWeight σ 3 :=
    mul_nonneg (by positivity) (by unfold pathWeight; positivity)
  unfold quadPacketWeight
  rw [e]
  refine le_trans ?_ (le_add_of_nonneg_right hp3)
  unfold pathWeight
  have he := Real.one_le_exp (mul_nonneg hσ (by linarith : (0 : ℝ) ≤ 1 + (alpLen rs.1 + alpLen rs.2)))
  have h3 : (1 + alpLen rs.1) * (1 + alpLen rs.2) ≤ (1 + (1 + (alpLen rs.1 + alpLen rs.2))) ^ 2 := by nlinarith
  calc _ ≤ 1 * (1 + (1 + (alpLen rs.1 + alpLen rs.2))) ^ 2 := by rw [one_mul]; exact h3
    _ ≤ _ := mul_le_mul_of_nonneg_right he (sq_nonneg _)

lemma alp_raw_dom {σ : ℝ} (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) (i : Bool) :
    Summable fun rs : LatticeSite × LatticeSite =>
      |c.coeff rs| * (|(alpCo i rs.1 : ℝ)| * |(alpCo i rs.2 : ℝ)|) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun rs => ?_) c.summable
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (alp_weight hσ rs)) (abs_nonneg _)
  have h1 := alpLen_nonneg rs.1
  have h2 := alpLen_nonneg rs.2
  exact mul_le_mul ((alpCo_le i _).trans (by linarith)) ((alpCo_le i _).trans (by linarith)) (abs_nonneg _) (by linarith)

/-- A bounded field gives summable terms. -/
lemma alp_raw_summable {σ : ℝ} (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) {n : ℕ} [NeZero n] (v : TorusSite n → ℝ) (O : TorusSite n) :
    Summable fun rs : LatticeSite × LatticeSite =>
      c.coeff rs * ((v (O + projTorus n rs.1) - v O) * (v (O + projTorus n rs.2) - v O)) := by
  set B : ℝ := ∑ x, |v x|
  have hB : ∀ x y, |v x - v y| ≤ 2 * B := fun x y => by
    have h1 := Finset.single_le_sum (f := fun x => |v x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    have h2 := Finset.single_le_sum (f := fun x => |v x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
    exact (abs_sub _ _).trans (by simp only [B] at *; linarith)
  refine Summable.of_norm_bounded ((fullQuad_abs_summable_sfq hσ c).mul_right ((2 * B) * (2 * B))) fun rs => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hB _ _) (hB _ _) (abs_nonneg _) ((abs_nonneg _).trans (hB O O))) (abs_nonneg _)

/-- A raw list at the two slowly varying fields. -/
lemma alp_raw_wave {σ : ℝ} (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) (n : ℕ) [NeZero n] (i : Bool) :
    ∑ j : Bool, evalTorusQuadRaw n c (alpWave n i j) =
      (n : ℝ) ^ 2 * ∑' rs : LatticeSite × LatticeSite, c.coeff rs * alpKap n (alpCo i rs.1) (alpCo i rs.2) := by
  unfold evalTorusQuadRaw
  rw [Finset.sum_comm]
  have h1 : ∀ O : TorusSite n, ∑ j : Bool, ∑' rs : LatticeSite × LatticeSite, c.coeff rs *
      ((alpWave n i j (O + projTorus n rs.1) - alpWave n i j O) * (alpWave n i j (O + projTorus n rs.2) - alpWave n i j O)) =
      ∑' rs : LatticeSite × LatticeSite, c.coeff rs * alpKap n (alpCo i rs.1) (alpCo i rs.2) := fun O => by
    rw [← Summable.tsum_finsetSum fun j _ => alp_raw_summable hσ c (alpWave n i j) O]
    refine tsum_congr fun rs => ?_
    rw [← Finset.mul_sum, alp_wave_pair]
  rw [Finset.sum_congr rfl fun O _ => h1 O, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  simp [TorusSite, Fintype.card_prod, ZMod.card, sq]

/-- The affine coefficient as the sum over the two directions. -/
lemma alp_affine_split {σ : ℝ} (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) : fullQuadRawAffineCoeff c =
    ∑ i : Bool, ∑' rs : LatticeSite × LatticeSite, c.coeff rs * ((alpCo i rs.1 : ℝ) * (alpCo i rs.2 : ℝ)) := by
  have hs : ∀ i, Summable fun rs : LatticeSite × LatticeSite => c.coeff rs * ((alpCo i rs.1 : ℝ) * (alpCo i rs.2 : ℝ)) := fun i =>
    Summable.of_norm_bounded (alp_raw_dom hσ c i) fun rs => by rw [Real.norm_eq_abs, abs_mul, abs_mul]
  rw [← Summable.tsum_finsetSum fun i _ => hs i]
  unfold fullQuadRawAffineCoeff
  refine tsum_congr fun rs => ?_
  rw [Fintype.sum_bool]
  unfold alpCo
  push_cast
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

/-! ### 2. Packets at the interpolated field -/

section Packets

variable {L : ℕ} [NeZero L] (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)

/-- First absolute moments of the rows of `P_h` increments. -/
noncomputable def alpBeta (i : Bool) (o r : LatticeSite) : ℝ :=
  ∑' u : LatticeSite, |substKerDiff (fam.P h) o r u| * |(alpCo i u : ℝ)|

/-- Sum over the two fields of the products of the increments of the interpolated field in the block over a coarse site. -/
noncomputable def alpInc (n : ℕ) (i : Bool) (o r s : LatticeSite) : ℝ :=
  ∑' uv : LatticeSite × LatticeSite, (substKerDiff (fam.P h) o r uv.1 * substKerDiff (fam.P h) o s uv.2) *
    alpKap n (alpCo i uv.1) (alpCo i uv.2)

omit [NeZero L] in
include hL in
/-- Sums of a row of increments. -/
lemma alp_D_facts (i : Bool) (o r : LatticeSite) :
    (Summable fun u : LatticeSite => |substKerDiff (fam.P h) o r u|) ∧
    (Summable fun u : LatticeSite => |substKerDiff (fam.P h) o r u| * |(alpCo i u : ℝ)|) ∧
    ∑' u : LatticeSite, substKerDiff (fam.P h) o r u = 0 ∧
    ∑' u : LatticeSite, substKerDiff (fam.P h) o r u * (alpCo i u : ℝ) = (alpCo i r : ℝ) / L := by
  have h0 : ∀ u : LatticeSite, latAdd 0 u = u := fun u => by simp [latAdd]
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := substKerDiff_first_moment hL fam h o r 0
  simp only [h0] at h1 h2 h3 h4 h5 h6
  refine ⟨h1, ?_, h4, ?_⟩
  · cases i
    · exact h2.congr fun u => by simp [alpCo, abs_mul]
    · exact h3.congr fun u => by simp [alpCo, abs_mul]
  · cases i
    · simpa [alpCo] using h5
    · simpa [alpCo] using h6

omit [NeZero L] in
include hL in
lemma alp_inc_dom (i : Bool) (o r s : LatticeSite) : Summable fun uv : LatticeSite × LatticeSite =>
    |substKerDiff (fam.P h) o r uv.1 * substKerDiff (fam.P h) o s uv.2| * (|(alpCo i uv.1 : ℝ)| * |(alpCo i uv.2 : ℝ)|) := by
  have h1 := (alp_D_facts hL fam h i o r).2.1.mul_of_nonneg (alp_D_facts hL fam h i o s).2.1
    (fun _ => by positivity) fun _ => by positivity
  exact h1.congr fun uv => by rw [abs_mul]; ring

omit [NeZero L] in
include hL in
lemma alp_inc_le (n : ℕ) [NeZero n] (i : Bool) (o r s : LatticeSite) :
    |alpInc fam h n i o r s| ≤ 2 * (alpBeta fam h i o r * alpBeta fam h i o s) := by
  refine (alp_kap_tsum_le (alp_inc_dom hL fam h i o r s) n).trans (le_of_eq ?_)
  unfold alpBeta
  have e : ∀ x, Summable fun u : LatticeSite => ‖|substKerDiff (fam.P h) o x u| * |(alpCo i u : ℝ)|‖ := fun x =>
    (alp_D_facts hL fam h i o x).2.1.congr fun u => by rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
  rw [tsum_mul_tsum_of_summable_norm (e r) (e s)]
  congr 1
  exact tsum_congr fun uv => by rw [abs_mul]; ring

omit [NeZero L] in
include hL in
lemma alp_inc_tendsto (i : Bool) (o r s : LatticeSite) :
    Tendsto (fun n : ℕ => alpInc fam h (n + 1) i o r s) atTop (𝓝 ((alpCo i r : ℝ) / L * ((alpCo i s : ℝ) / L))) := by
  have h1 := alp_kap_tendsto (alp_inc_dom hL fam h i o r s)
  have h2 : ∑' uv : LatticeSite × LatticeSite, (substKerDiff (fam.P h) o r uv.1 * substKerDiff (fam.P h) o s uv.2) *
      ((alpCo i uv.1 : ℝ) * (alpCo i uv.2 : ℝ)) = (alpCo i r : ℝ) / L * ((alpCo i s : ℝ) / L) := by
    rw [← (alp_D_facts hL fam h i o r).2.2.2, ← (alp_D_facts hL fam h i o s).2.2.2]
    have e : ∀ x, Summable fun u : LatticeSite => ‖substKerDiff (fam.P h) o x u * (alpCo i u : ℝ)‖ := fun x =>
      (alp_D_facts hL fam h i o x).2.1.congr fun u => by rw [Real.norm_eq_abs, abs_mul]
    rw [tsum_mul_tsum_of_summable_norm (e r) (e s)]
    exact tsum_congr fun uv => by ring
  rw [h2] at h1
  exact h1

omit [NeZero L] in
lemma alpBeta_nonneg (i : Bool) (o r : LatticeSite) : 0 ≤ alpBeta fam h i o r := tsum_nonneg fun _ => by positivity

include hL in
/-- The first absolute moments grow at most linearly. -/
lemma alp_beta_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : Bool) (o r : LatticeSite),
    alpBeta fam h i o r ≤ K * ((1 + alpLen o) * (1 + alpLen r)) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hm := fam.hm_op
  have hC0 := fam.hC0
  set b : ℝ := |blockCenterOffset L| with hb
  have hb0 : 0 ≤ b := abs_nonneg _
  have hPs : ∀ x : LatticeSite, Summable fun u : LatticeSite =>
      |fam.P h x u| * Real.exp (fam.m_op * siteDistToCoarse L x u) := fun x =>
    summable_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 x)
  have hPt : ∀ x : LatticeSite, ∑' u : LatticeSite, |fam.P h x u| * Real.exp (fam.m_op * siteDistToCoarse L x u) ≤ fam.C0 :=
    fun x => Real.tsum_le_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 x)
  -- one letter
  have h1 : ∀ (i : Bool) (x u : LatticeSite), |(alpCo i u : ℝ)| ≤
      (1 / fam.m_op + (alpLen x + b)) * Real.exp (fam.m_op * siteDistToCoarse L x u) := fun i x u => by
    set d := siteDistToCoarse L x u with hd
    have hd0 : 0 ≤ d := siteDistToCoarse_nonneg_sfb L x u
    have h2 : |(alpCo i u : ℝ)| ≤ d + (alpLen x + b) := by
      have key : ∀ p q : ℝ, |p| ≤ alpLen x → |(p - blockCenterOffset L) / L - q| ≤ d → |q| ≤ d + (alpLen x + b) := by
        intro p q hp hq
        have h3 : |(p - blockCenterOffset L) / L| ≤ alpLen x + b := by
          rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < L)]
          exact (div_le_self (abs_nonneg _) hL1).trans ((abs_sub _ _).trans (by linarith))
        have h4 : q = (p - blockCenterOffset L) / L - ((p - blockCenterOffset L) / L - q) := by ring
        rw [h4]
        exact (abs_sub _ _).trans (by linarith)
      have e1 : |(x.1 : ℝ)| ≤ alpLen x := by unfold alpLen; push_cast; linarith [abs_nonneg (x.2 : ℝ)]
      have e2 : |(x.2 : ℝ)| ≤ alpLen x := by unfold alpLen; push_cast; linarith [abs_nonneg (x.1 : ℝ)]
      cases i
      · refine key x.1 _ e1 ?_
        rw [hd]; unfold siteDistToCoarse alpCo; simp
      · refine key x.2 _ e2 ?_
        rw [hd]; unfold siteDistToCoarse alpCo; simp
    have h5 : d ≤ 1 / fam.m_op * Real.exp (fam.m_op * d) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hm]
      linarith [Real.add_one_le_exp (fam.m_op * d)]
    have h6 : 1 ≤ Real.exp (fam.m_op * d) := Real.one_le_exp (by positivity)
    have h7 : 0 ≤ alpLen x + b := add_nonneg (alpLen_nonneg x) hb0
    nlinarith [mul_le_mul_of_nonneg_left h6 h7]
  set K₀ : ℝ := fam.C0 * (1 / fam.m_op + b + 1) with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  -- one row
  have h2 : ∀ (i : Bool) (x : LatticeSite), (Summable fun u : LatticeSite => |fam.P h x u| * |(alpCo i u : ℝ)|) ∧
      ∑' u : LatticeSite, |fam.P h x u| * |(alpCo i u : ℝ)| ≤ K₀ * (1 + alpLen x) := fun i x => by
    have hx := alpLen_nonneg x
    have h3 : ∀ u : LatticeSite, |fam.P h x u| * |(alpCo i u : ℝ)| ≤
        (1 / fam.m_op + (alpLen x + b)) * (|fam.P h x u| * Real.exp (fam.m_op * siteDistToCoarse L x u)) := fun u => by
      calc _ ≤ |fam.P h x u| * _ := mul_le_mul_of_nonneg_left (h1 i x u) (abs_nonneg _)
        _ = _ := by ring
    have h4 : Summable fun u : LatticeSite => |fam.P h x u| * |(alpCo i u : ℝ)| :=
      Summable.of_nonneg_of_le (fun _ => by positivity) h3 ((hPs x).mul_left _)
    refine ⟨h4, (h4.tsum_le_tsum h3 ((hPs x).mul_left _)).trans ?_⟩
    rw [tsum_mul_left]
    have hm1 : 0 ≤ 1 / fam.m_op := by positivity
    calc _ ≤ (1 / fam.m_op + (alpLen x + b)) * fam.C0 := mul_le_mul_of_nonneg_left (hPt x) (by positivity)
      _ ≤ _ := by
          rw [hK₀, mul_comm, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hC0
          nlinarith [mul_nonneg hm1 hx, mul_nonneg hb0 hx]
  refine ⟨2 * K₀, by positivity, fun i o r => ?_⟩
  have ho := alpLen_nonneg o
  have hr := alpLen_nonneg r
  set x : LatticeSite := (o.1 + r.1, o.2 + r.2) with hx
  have hxl : alpLen x ≤ alpLen o + alpLen r := by
    unfold alpLen; push_cast
    have := abs_add_le (o.1 : ℝ) r.1
    have := abs_add_le (o.2 : ℝ) r.2
    rw [hx]; push_cast; linarith
  have h3 : alpBeta fam h i o r ≤ (∑' u : LatticeSite, |fam.P h x u| * |(alpCo i u : ℝ)|) +
      ∑' u : LatticeSite, |fam.P h o u| * |(alpCo i u : ℝ)| := by
    rw [← (h2 i x).1.tsum_add (h2 i o).1]
    refine (alp_D_facts hL fam h i o r).2.1.tsum_le_tsum (fun u => ?_) ((h2 i x).1.add (h2 i o).1)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (abs_nonneg _)
  refine h3.trans ((add_le_add (h2 i x).2 (h2 i o).2).trans ?_)
  nlinarith [mul_nonneg ho hr, mul_nonneg hK₀0 (mul_nonneg ho hr), mul_nonneg hK₀0 hr, mul_nonneg hK₀0 ho,
    mul_le_mul_of_nonneg_left hxl hK₀0]

/-- The interpolated slowly varying field. -/
noncomputable def alpWaveP (n : ℕ) [NeZero n] (i j : Bool) (x : TorusSite (n * L)) : ℝ :=
  ∑ y, torusP fam h n x y * alpWave n i j y

include hL in
/-- Its increments in the block over `O`. -/
lemma alp_inc_eq (n : ℕ) [NeZero n] (i : Bool) (O : TorusSite n) (o r s : LatticeSite) :
    ∑ j : Bool, (alpWaveP fam h n i j (blkSite L n O o + projTorus (n * L) r) - alpWaveP fam h n i j (blkSite L n O o)) *
      (alpWaveP fam h n i j (blkSite L n O o + projTorus (n * L) s) - alpWaveP fam h n i j (blkSite L n O o)) =
      alpInc fam h n i o r s := by
  have hD := fun x => alp_D_facts hL fam h i o x
  -- one increment
  have h1 : ∀ (j : Bool) (x : LatticeSite), alpWaveP fam h n i j (blkSite L n O o + projTorus (n * L) x) -
      alpWaveP fam h n i j (blkSite L n O o) = ∑' u : LatticeSite, substKerDiff (fam.P h) o x u *
        (alpWave n i j (O + projTorus n u) - alpWave n i j O) := fun j x => by
    have e0 : blkSite L n O o + projTorus (n * L) x = blkSite L n O (o.1 + x.1, o.2 + x.2) := by
      unfold blkSite
      rw [← projTorus_add_sff]
      congr 1
      unfold latAdd; ext <;> simp [add_assoc]
    have e1 := (hasSum_P_sff hL fam h n O (o.1 + x.1, o.2 + x.2) (alpWave n i j)).sub
      (hasSum_P_sff hL fam h n O o (alpWave n i j))
    have e2 : HasSum (fun u : LatticeSite => substKerDiff (fam.P h) o x u * alpWave n i j O) 0 := by
      have := (Summable.of_abs (hD x).1).hasSum.mul_right (alpWave n i j O)
      rwa [(hD x).2.2.1, zero_mul] at this
    have e3 := e1.sub e2
    rw [sub_zero] at e3
    rw [e0]
    refine (Eq.trans ?_ e3.tsum_eq.symm).trans (tsum_congr fun u => ?_)
    · unfold alpWaveP; simp only [smul_eq_mul]
    · unfold substKerDiff; simp only [smul_eq_mul]; ring
  have hb : ∀ (j : Bool) (u : LatticeSite), |alpWave n i j (O + projTorus n u) - alpWave n i j O| ≤ 2 * n := fun j u =>
    (abs_sub _ _).trans (by linarith [alpWave_le n i j (O + projTorus n u), alpWave_le n i j O])
  have hs : ∀ (j : Bool) (x : LatticeSite), Summable fun u : LatticeSite => ‖substKerDiff (fam.P h) o x u *
      (alpWave n i j (O + projTorus n u) - alpWave n i j O)‖ := fun j x =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb j u) (abs_nonneg _)) ((hD x).1.mul_right (2 * (n : ℝ)))
  simp only [h1]
  have h2 : ∀ j : Bool, (∑' u : LatticeSite, substKerDiff (fam.P h) o r u * (alpWave n i j (O + projTorus n u) - alpWave n i j O)) *
      (∑' u : LatticeSite, substKerDiff (fam.P h) o s u * (alpWave n i j (O + projTorus n u) - alpWave n i j O)) =
      ∑' uv : LatticeSite × LatticeSite, (substKerDiff (fam.P h) o r uv.1 * (alpWave n i j (O + projTorus n uv.1) - alpWave n i j O)) *
        (substKerDiff (fam.P h) o s uv.2 * (alpWave n i j (O + projTorus n uv.2) - alpWave n i j O)) := fun j =>
    tsum_mul_tsum_of_summable_norm (hs j r) (hs j s)
  simp only [h2]
  rw [← Summable.tsum_finsetSum fun j _ => (Summable.mul_norm (hs j r) (hs j s)).of_norm]
  refine tsum_congr fun uv => ?_
  rw [← alp_wave_pair n i O uv.1 uv.2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- One packet, summed over the two fields. -/
noncomputable def alpPk (n : ℕ) (i : Bool) (o : LatticeSite) (rs : LatticeSite × LatticeSite) : ℝ :=
  (1 / 8 : ℝ) * ∑ g : Fin 8, alpInc fam h n i o (squareSym g rs.1) (squareSym g rs.2) -
    ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) * ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, alpInc fam h n i o e e)

include hL in
/-- **A list of packets at the interpolated field**, summed over the two fields and the torus. -/
lemma alp_comp_wave {σ : ℝ} (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) (n : ℕ) [NeZero n] (i : Bool) :
    ∑ j : Bool, evalTorusQuadComp (n * L) c (alpWaveP fam h n i j) = (n : ℝ) ^ 2 *
      ∑' rs : LatticeSite × LatticeSite, c.coeff rs * ∑ o ∈ blockAnchorSites L (0, 0), alpPk fam h n i o rs := by
  have hs : ∀ (v : TorusSite (n * L) → ℝ) (x : TorusSite (n * L)), Summable fun rs : LatticeSite × LatticeSite =>
      c.coeff rs * torusSquareAvgQuadPacket (n * L) v x rs.1 rs.2 := fun v x => by
    refine Summable.of_norm_bounded ((c.summable).mul_right
      ((4 * (1 + (pathWeight σ 3)⁻¹)) * (∑ y, |v y|) ^ 2)) fun rs => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ |c.coeff rs| * _ := mul_le_mul_of_nonneg_left (torusSquareAvgQuadPacket_abs_le_sfq hσ (n * L) v x rs) (abs_nonneg _)
      _ = _ := by ring
  have h1 : ∀ (O : TorusSite n) (o : LatticeSite) (rs : LatticeSite × LatticeSite),
      ∑ j : Bool, torusSquareAvgQuadPacket (n * L) (alpWaveP fam h n i j) (blkSite L n O o) rs.1 rs.2 = alpPk fam h n i o rs := by
    intro O o rs
    unfold torusSquareAvgQuadPacket alpPk
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun g _ => alp_inc_eq hL fam h n i O o _ _
    · congr 2
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← alp_inc_eq hL fam h n i O o e e]
      exact Finset.sum_congr rfl fun j _ => sq _
  unfold evalTorusQuadComp
  rw [Finset.sum_comm, sum_fine_eq_sff]
  have h2 : ∀ (O : TorusSite n), ∑ o ∈ blockAnchorSites L (0, 0), ∑ j : Bool, ∑' rs : LatticeSite × LatticeSite, c.coeff rs *
      torusSquareAvgQuadPacket (n * L) (alpWaveP fam h n i j) (blkSite L n O o) rs.1 rs.2 =
      ∑' rs : LatticeSite × LatticeSite, c.coeff rs * ∑ o ∈ blockAnchorSites L (0, 0), alpPk fam h n i o rs := fun O => by
    have h3 : ∀ o, ∑ j : Bool, ∑' rs : LatticeSite × LatticeSite, c.coeff rs *
        torusSquareAvgQuadPacket (n * L) (alpWaveP fam h n i j) (blkSite L n O o) rs.1 rs.2 =
        ∑' rs : LatticeSite × LatticeSite, c.coeff rs * alpPk fam h n i o rs := fun o => by
      rw [← Summable.tsum_finsetSum fun j _ => hs _ _]
      exact tsum_congr fun rs => by rw [← Finset.mul_sum, h1]
    have h4 : ∀ o, Summable fun rs : LatticeSite × LatticeSite => c.coeff rs * alpPk fam h n i o rs := fun o => by
      refine (summable_sum (s := (Finset.univ : Finset Bool)) fun j _ => hs (alpWaveP fam h n i j) (blkSite L n O o)).congr fun rs => ?_
      rw [← Finset.mul_sum, h1]
    rw [Finset.sum_congr rfl fun o _ => h3 o, ← Summable.tsum_finsetSum fun o _ => h4 o]
    exact tsum_congr fun rs => by rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun O _ => h2 O, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  simp [TorusSite, Fintype.card_prod, ZMod.card, sq]

lemma alpLen_sq (g : Fin 8) (r : LatticeSite) : alpLen (squareSym g r) = alpLen r := by
  unfold alpLen
  fin_cases g <;> simp [squareSym, add_comm]

lemma alp_sq_sum (i : Bool) (r s : LatticeSite) :
    ∑ g : Fin 8, (alpCo i (squareSym g r) : ℝ) * (alpCo i (squareSym g s) : ℝ) = 4 * ((r.1 * s.1 + r.2 * s.2 : ℤ) : ℝ) := by
  rw [Fin.sum_univ_eight]
  cases i <;> simp [squareSym, alpCo] <;> ring

lemma alp_unit_sum (i : Bool) : ∑ e ∈ unitSteps2D, (alpCo i e : ℝ) * (alpCo i e : ℝ) = 2 := by
  unfold unitSteps2D alpCo
  cases i <;> norm_num [Finset.sum_insert, Finset.sum_singleton]

include hL in
/-- **The packets disappear in the limit.** -/
lemma alp_comp_tendsto {σ : ℝ} (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) (i : Bool) :
    Tendsto (fun n : ℕ => ∑' rs : LatticeSite × LatticeSite,
      c.coeff rs * ∑ o ∈ blockAnchorSites L (0, 0), alpPk fam h (n + 1) i o rs) atTop (𝓝 0) := by
  obtain ⟨K, hK, hbeta⟩ := alp_beta_le hL fam h
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  -- the limit of one packet
  have h1 : ∀ o rs, Tendsto (fun n : ℕ => alpPk fam h (n + 1) i o rs) atTop (𝓝 0) := fun o rs => by
    have h2 := ((tendsto_finsetSum Finset.univ fun g _ =>
      alp_inc_tendsto hL fam h i o (squareSym g rs.1) (squareSym g rs.2)).const_mul (1 / 8 : ℝ)).sub
      (((tendsto_finsetSum unitSteps2D fun e _ => alp_inc_tendsto hL fam h i o e e).const_mul (1 / 4 : ℝ)).const_mul
        ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ))
    refine Tendsto.congr (fun n => rfl) (h2.trans (le_of_eq ?_))
    congr 1
    have e : ∀ a b : ℝ, a / L * (b / L) = a * b / (L : ℝ) ^ 2 := fun a b => by field_simp
    simp only [e]
    rw [← Finset.sum_div, ← Finset.sum_div, alp_sq_sum, alp_unit_sum]
    ring
  -- the bound
  have h2 : ∀ (n : ℕ) o rs, |alpPk fam h (n + 1) i o rs| ≤
      (10 * K ^ 2 * (1 + alpLen o) ^ 2) * ((1 + alpLen rs.1) * (1 + alpLen rs.2)) := fun n o rs => by
    have ho := alpLen_nonneg o
    have hr := alpLen_nonneg rs.1
    have hs := alpLen_nonneg rs.2
    have h3 : ∀ x y, |alpInc fam h (n + 1) i o x y| ≤
        2 * K ^ 2 * (1 + alpLen o) ^ 2 * ((1 + alpLen x) * (1 + alpLen y)) := fun x y => by
      have hx := alpLen_nonneg x
      have hy := alpLen_nonneg y
      refine (alp_inc_le hL fam h (n + 1) i o x y).trans ?_
      calc _ ≤ 2 * ((K * ((1 + alpLen o) * (1 + alpLen x))) * (K * ((1 + alpLen o) * (1 + alpLen y)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hbeta i o x) (hbeta i o y) (alpBeta_nonneg fam h i o y) (by positivity))
              (by norm_num)
        _ = _ := by ring
    set X : ℝ := 2 * K ^ 2 * (1 + alpLen o) ^ 2 with hX
    have hX0 : 0 ≤ X := by positivity
    have h4 : |∑ g : Fin 8, alpInc fam h (n + 1) i o (squareSym g rs.1) (squareSym g rs.2)| ≤
        8 * (X * ((1 + alpLen rs.1) * (1 + alpLen rs.2))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun g _ => h3 _ _).trans (le_of_eq ?_))
      simp [alpLen_sq]
    have h5 : |∑ e ∈ unitSteps2D, alpInc fam h (n + 1) i o e e| ≤ 16 * X := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => 4 * X) fun e he => (h3 e e).trans ?_).trans (le_of_eq ?_))
      · have : alpLen e = 1 := by
          simp only [unitSteps2D, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl <;> norm_num [alpLen]
        rw [this]; linarith
      · rw [Finset.sum_const, show unitSteps2D.card = 4 by decide]; simp; ring
    have h6 : |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)| ≤ (1 + alpLen rs.1) * (1 + alpLen rs.2) := by
      push_cast
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      unfold alpLen; push_cast
      nlinarith [abs_nonneg (rs.1.1 : ℝ), abs_nonneg (rs.1.2 : ℝ), abs_nonneg (rs.2.1 : ℝ), abs_nonneg (rs.2.2 : ℝ),
        mul_nonneg (abs_nonneg (rs.1.1 : ℝ)) (abs_nonneg (rs.2.2 : ℝ)), mul_nonneg (abs_nonneg (rs.1.2 : ℝ)) (abs_nonneg (rs.2.1 : ℝ))]
    set Y : ℝ := (1 + alpLen rs.1) * (1 + alpLen rs.2) with hY
    have hY0 : 0 ≤ Y := by positivity
    unfold alpPk
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have h7 := mul_le_mul h6 (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 1 / 4)) (by positivity) hY0
    calc _ ≤ 1 / 8 * (8 * (X * Y)) + Y * (1 / 4 * (16 * X)) := add_le_add (mul_le_mul_of_nonneg_left h4 (by norm_num)) h7
      _ = _ := by rw [hX]; ring
  set K' : ℝ := ∑ o ∈ blockAnchorSites L (0, 0), 10 * K ^ 2 * (1 + alpLen o) ^ 2 with hK'
  have hzero : (∑' rs : LatticeSite × LatticeSite, c.coeff rs * ∑ _o ∈ blockAnchorSites L (0, 0), (0 : ℝ)) = 0 := by simp
  rw [← hzero]
  refine tendsto_tsum_of_dominated_convergence (bound := fun rs => K' * (|c.coeff rs| * quadPacketWeight σ rs))
    (c.summable.mul_left K') (fun rs => (tendsto_finsetSum _ fun o _ => h1 o rs).const_mul _)
    (Eventually.of_forall fun n rs => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h8 : |∑ o ∈ blockAnchorSites L (0, 0), alpPk fam h (n + 1) i o rs| ≤ K' * quadPacketWeight σ rs := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun o _ => h2 n o rs).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (alp_weight hσ rs) (Finset.sum_nonneg fun o _ => by positivity)
  calc _ ≤ |c.coeff rs| * (K' * quadPacketWeight σ rs) := mul_le_mul_of_nonneg_left h8 (abs_nonneg _)
    _ = _ := by ring

end Packets

end PCMMassGap
