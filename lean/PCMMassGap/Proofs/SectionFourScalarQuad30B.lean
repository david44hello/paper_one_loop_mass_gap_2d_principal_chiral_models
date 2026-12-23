-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionFourScalarWinding30B
import Mathlib

/-!
# Section 4: the scalar of an incoming compensated quadratic list

* The compensated quadratic evaluation is a linear function of the matrix of products of the field, so
  its expectation is the same linear function of the covariance.
* Across one step the covariance of the fine field is the covariance of its prediction plus the
  conditional covariance. The scalar of the step is therefore the evaluation of the list at the
  conditional covariance, which is the coarse volume times one lattice number, up to a winding error
  (`v1.tex` lines 1506-1530).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### Compensated packets as linear functions of a covariance -/

/-- The covariance of two increments from the anchor `O`, for a covariance `G` on the torus. -/
def covDiff_sfs (n : ℕ) (G : TorusSite n × TorusSite n → ℝ) (O : TorusSite n)
    (u v : LatticeSite) : ℝ :=
  G (O + projTorus n u, O + projTorus n v) - G (O, O + projTorus n v) -
    G (O + projTorus n u, O) + G (O, O)

/-- The compensated square average of a function `D` of two offsets. -/
noncomputable def avgPacket_sfs (D : LatticeSite → LatticeSite → ℝ)
    (rs : LatticeSite × LatticeSite) : ℝ :=
  (1 / 8 : ℝ) * ∑ g : Fin 8, D (squareSym g rs.1) (squareSym g rs.2) -
    ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) * ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, D e e)

lemma avgPacket_add_sfs (D D' : LatticeSite → LatticeSite → ℝ) (rs : LatticeSite × LatticeSite) :
    avgPacket_sfs (fun u v => D u v + D' u v) rs = avgPacket_sfs D rs + avgPacket_sfs D' rs := by
  unfold avgPacket_sfs
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring

lemma avgPacket_smul_sfs (a : ℝ) (D : LatticeSite → LatticeSite → ℝ)
    (rs : LatticeSite × LatticeSite) :
    avgPacket_sfs (fun u v => a * D u v) rs = a * avgPacket_sfs D rs := by
  unfold avgPacket_sfs
  rw [← Finset.mul_sum, ← Finset.mul_sum]; ring

lemma avgPacket_sub_sfs (D D' : LatticeSite → LatticeSite → ℝ) (rs : LatticeSite × LatticeSite) :
    avgPacket_sfs (fun u v => D u v - D' u v) rs = avgPacket_sfs D rs - avgPacket_sfs D' rs := by
  unfold avgPacket_sfs
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring

lemma torusSquareAvgQuadPacket_eq_sfs (n : ℕ) [NeZero n] (v : TorusSite n → ℝ) (O : TorusSite n)
    (rs : LatticeSite × LatticeSite) :
    torusSquareAvgQuadPacket n v O rs.1 rs.2 =
      avgPacket_sfs (covDiff_sfs n (fun p => v p.1 * v p.2) O) rs := by
  unfold torusSquareAvgQuadPacket avgPacket_sfs covDiff_sfs
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun g _ => by ring
  · congr 2; exact Finset.sum_congr rfl fun e _ => by ring

/-- The `ℓ¹` length of an offset. -/
def siteNorm_sfs (u : LatticeSite) : ℝ := ((|u.1| + |u.2| : ℤ) : ℝ)

lemma siteNorm_nonneg_sfs (u : LatticeSite) : 0 ≤ siteNorm_sfs u := by
  unfold siteNorm_sfs; positivity

lemma siteNorm_squareSym_sfs (g : Fin 8) (u : LatticeSite) :
    siteNorm_sfs (squareSym g u) = siteNorm_sfs u := by
  unfold siteNorm_sfs
  fin_cases g <;> simp [squareSym, add_comm]

lemma siteNorm_unit_sfs {e : LatticeSite} (he : e ∈ unitSteps2D) : siteNorm_sfs e = 1 := by
  unfold unitSteps2D at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [siteNorm_sfs]

/-- A function of two offsets with exponential growth at a rate below `σ` gives a compensated packet
bounded by the packet weight. -/
lemma avgPacket_abs_le_sfs {σ lam B : ℝ} (hlam : 0 ≤ lam) (hle : lam ≤ σ) (hB : 0 ≤ B)
    (D : LatticeSite → LatticeSite → ℝ)
    (hD : ∀ u v, |D u v| ≤ B * Real.exp (lam * (siteNorm_sfs u + siteNorm_sfs v)))
    (rs : LatticeSite × LatticeSite) :
    |avgPacket_sfs D rs| ≤ B * quadPacketWeight σ rs := by
  have hσ : 0 ≤ σ := hlam.trans hle
  have hexp_le : ∀ {t u : ℝ}, 0 ≤ u → lam * t ≤ σ * u → Real.exp (lam * t) ≤ pathWeight σ u := by
    intro t u hu htu
    unfold pathWeight
    calc Real.exp (lam * t) ≤ Real.exp (σ * u) := Real.exp_le_exp.mpr htu
      _ ≤ Real.exp (σ * u) * (1 + u) ^ 2 :=
          le_mul_of_one_le_right (Real.exp_pos _).le (by nlinarith)
  have hlen : siteNorm_sfs rs.1 + siteNorm_sfs rs.2 =
      ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) := by
    unfold siteNorm_sfs; push_cast; ring
  have hnn : 0 ≤ siteNorm_sfs rs.1 + siteNorm_sfs rs.2 :=
    add_nonneg (siteNorm_nonneg_sfs _) (siteNorm_nonneg_sfs _)
  have h1 : |(1 / 8 : ℝ) * ∑ g : Fin 8, D (squareSym g rs.1) (squareSym g rs.2)| ≤
      B * pathWeight σ (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) := by
    rw [← hlen]
    have hg : ∀ g : Fin 8, |D (squareSym g rs.1) (squareSym g rs.2)| ≤
        B * pathWeight σ (1 + (siteNorm_sfs rs.1 + siteNorm_sfs rs.2)) := fun g => by
      refine (hD _ _).trans (mul_le_mul_of_nonneg_left ?_ hB)
      rw [siteNorm_squareSym_sfs, siteNorm_squareSym_sfs]
      refine hexp_le (by linarith) ?_
      nlinarith [mul_le_mul_of_nonneg_right hle hnn]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have hs := (Finset.abs_sum_le_sum_abs
      (fun g : Fin 8 => D (squareSym g rs.1) (squareSym g rs.2)) Finset.univ).trans
      (Finset.sum_le_sum fun g _ => hg g)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    push_cast at hs
    linarith
  have h2 : |(1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, D e e| ≤ B * pathWeight σ 3 := by
    have he : ∀ e ∈ unitSteps2D, |D e e| ≤ B * pathWeight σ 3 := fun e he => by
      refine (hD _ _).trans (mul_le_mul_of_nonneg_left ?_ hB)
      rw [siteNorm_unit_sfs he]
      exact hexp_le (by norm_num) (by linarith)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hs := (Finset.abs_sum_le_sum_abs (fun e : LatticeSite => D e e) unitSteps2D).trans
      (Finset.sum_le_sum he)
    have hcard : unitSteps2D.card = 4 := by decide
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hs
    push_cast at hs
    linarith
  unfold avgPacket_sfs quadPacketWeight
  refine (abs_sub _ _).trans ?_
  rw [mul_add, abs_mul ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)]
  refine add_le_add h1 ?_
  have hint : |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)| =
      (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) := by simp
  rw [hint]
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)

/-- Pairing a quadratic list with packets bounded by the packet weight. -/
lemma quadList_pairing_sfs {σ B : ℝ} (c : FullQuadCoeffSpace σ)
    (F : LatticeSite × LatticeSite → ℝ) (hF : ∀ rs, |F rs| ≤ B * quadPacketWeight σ rs) :
    Summable (fun rs => c.coeff rs * F rs) ∧
      |∑' rs, c.coeff rs * F rs| ≤ B * weightedL1Norm c := by
  have hpt : ∀ rs, |c.coeff rs * F rs| ≤ B * (|c.coeff rs| * quadPacketWeight σ rs) := fun rs => by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hF rs) (abs_nonneg _)).trans_eq (by ring)
  have hsa : Summable (fun rs => |c.coeff rs * F rs|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt (c.summable.mul_left B)
  refine ⟨Summable.of_abs hsa, ?_⟩
  have h1 : |∑' rs, c.coeff rs * F rs| ≤ ∑' rs, |c.coeff rs * F rs| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (f := fun rs => c.coeff rs * F rs) (by simpa only [Real.norm_eq_abs] using hsa)
  refine h1.trans ((hsa.tsum_le_tsum hpt (c.summable.mul_left B)).trans_eq ?_)
  rw [tsum_mul_left]; rfl

lemma covDiff_packet_summable_sfs {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) [NeZero n]
    (c : FullQuadCoeffSpace σ) (G : TorusSite n × TorusSite n → ℝ) (O : TorusSite n) :
    Summable (fun rs => c.coeff rs * avgPacket_sfs (covDiff_sfs n G O) rs) := by
  have hG : ∀ p, |G p| ≤ ∑ p', |G p'| := fun p =>
    Finset.single_le_sum (f := fun p' => |G p'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)
  have hB : 0 ≤ ∑ p', |G p'| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (quadList_pairing_sfs (B := 4 * ∑ p', |G p'|) c _
    (avgPacket_abs_le_sfs (lam := 0) le_rfl hσ (by positivity) _ fun u v => ?_)).1
  rw [zero_mul, Real.exp_zero, mul_one]
  unfold covDiff_sfs
  have a1 := abs_le.mp (hG (O + projTorus n u, O + projTorus n v))
  have a2 := abs_le.mp (hG (O, O + projTorus n v))
  have a3 := abs_le.mp (hG (O + projTorus n u, O))
  have a4 := abs_le.mp (hG (O, O))
  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-- The compensated quadratic evaluation as a linear function of the matrix of products. -/
noncomputable def quadCovForm_sfs {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) [NeZero n]
    (c : FullQuadCoeffSpace σ) : (TorusSite n × TorusSite n → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun G => ∑ O : TorusSite n, ∑' rs : LatticeSite × LatticeSite,
    c.coeff rs * avgPacket_sfs (covDiff_sfs n G O) rs
  map_add' := fun G G' => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun O _ => ?_
    rw [← (covDiff_packet_summable_sfs hσ n c G O).tsum_add (covDiff_packet_summable_sfs hσ n c G' O)]
    refine tsum_congr fun rs => ?_
    have hD : covDiff_sfs n (G + G') O =
        fun u v => covDiff_sfs n G O u v + covDiff_sfs n G' O u v := by
      funext u v; simp only [covDiff_sfs, Pi.add_apply]; ring
    rw [hD, avgPacket_add_sfs, mul_add]
  map_smul' := fun a G => by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun O _ => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun rs => ?_
    have hD : covDiff_sfs n (a • G) O = fun u v => a * covDiff_sfs n G O u v := by
      funext u v; simp only [covDiff_sfs, Pi.smul_apply, smul_eq_mul]; ring
    rw [hD, avgPacket_smul_sfs]; ring

lemma quadCovForm_apply_sfs {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) [NeZero n]
    (c : FullQuadCoeffSpace σ) (G : TorusSite n × TorusSite n → ℝ) :
    quadCovForm_sfs hσ n c G = ∑ O : TorusSite n, ∑' rs : LatticeSite × LatticeSite,
      c.coeff rs * avgPacket_sfs (covDiff_sfs n G O) rs := rfl

lemma evalTorusQuadComp_eq_form_sfs {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) [NeZero n]
    (c : FullQuadCoeffSpace σ) (v : TorusSite n → ℝ) :
    evalTorusQuadComp n c v = quadCovForm_sfs hσ n c (fun p => v p.1 * v p.2) := by
  rw [quadCovForm_apply_sfs]
  unfold evalTorusQuadComp
  exact Finset.sum_congr rfl fun O _ => tsum_congr fun rs => by
    rw [torusSquareAvgQuadPacket_eq_sfs]

/-- A linear function of finitely many integrable quantities commutes with the expectation. -/
lemma linearForm_expect_sfs {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype ι]
    (Φ : (ι → ℝ) →ₗ[ℝ] ℝ) (g : Ω → ι → ℝ) (hg : ∀ i, Integrable (fun z => g z i) μ) :
    Integrable (fun z => Φ (g z)) μ ∧ ∫ z, Φ (g z) ∂μ = Φ (fun i => ∫ z, g z i ∂μ) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : ι → ℝ, ∀ x : ι → ℝ, Φ x = ∑ i, x i * a i :=
    ⟨fun i => Φ (fun j => if i = j then 1 else 0), fun x => by
      simpa only [smul_eq_mul] using Φ.pi_apply_eq_sum_univ x⟩
  simp_rw [ha]
  refine ⟨integrable_finsetSum _ fun i _ => (hg i).mul_const _, ?_⟩
  rw [integral_finsetSum _ fun i _ => (hg i).mul_const _]
  exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _

lemma integral_add_four_sfs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f₁ f₂ f₃ f₄ : Ω → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ z, (f₁ z + f₂ z + f₃ z + f₄ z) ∂μ =
      (∫ z, f₁ z ∂μ) + (∫ z, f₂ z ∂μ) + (∫ z, f₃ z ∂μ) + ∫ z, f₄ z ∂μ := by
  have h12 : Integrable (fun z => f₁ z + f₂ z) μ := h₁.add h₂
  have h123 : Integrable (fun z => f₁ z + f₂ z + f₃ z) μ := h12.add h₃
  rw [integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

/-! ### The lattice number of a quadratic list -/

/-- The conditional covariance of two increments from the lattice anchor `o`. -/
def bulkCovDiff_sfs {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (o u v : LatticeSite) : ℝ :=
  fam.C_ker h (latAdd o u) (latAdd o v) - fam.C_ker h o (latAdd o v) -
    fam.C_ker h (latAdd o u) o + fam.C_ker h o o

/-- The contraction of a quadratic list with the lattice conditional covariance, per coarse site. -/
noncomputable def bulkQuadScalar_sfs {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    {σ : ℝ} (h : ℕ) (c : FullQuadCoeffSpace σ) : ℝ :=
  ∑ p : Fin L × Fin L, ∑' rs : LatticeSite × LatticeSite,
    c.coeff rs * avgPacket_sfs (bulkCovDiff_sfs fam h (blockOffset_sfs p)) rs

lemma projTorus_add_shift_sfs (n : ℕ) (o b u : LatticeSite) :
    projTorus n (latAdd o b) + projTorus n u = projTorus n (latAdd (latAdd o u) b) := by
  refine Prod.ext ?_ ?_
  · change ((o.1 + b.1 : ℤ) : ZMod n) + ((u.1 : ℤ) : ZMod n) = ((o.1 + u.1 + b.1 : ℤ) : ZMod n)
    push_cast; ring
  · change ((o.2 + b.2 : ℤ) : ZMod n) + ((u.2 : ℤ) : ZMod n) = ((o.2 + u.2 + b.2 : ℤ) : ZMod n)
    push_cast; ring

lemma latDist_offsets_sfs (o u v : LatticeSite) :
    latDist (latAdd o u) (latAdd o v) ≤ siteNorm_sfs u + siteNorm_sfs v ∧
    latDist o (latAdd o v) ≤ siteNorm_sfs u + siteNorm_sfs v ∧
    latDist (latAdd o u) o ≤ siteNorm_sfs u + siteNorm_sfs v ∧
    latDist o o ≤ siteNorm_sfs u + siteNorm_sfs v := by
  have hcast : siteNorm_sfs u + siteNorm_sfs v = ((|u.1| + |u.2| + (|v.1| + |v.2|) : ℤ) : ℝ) := by
    unfold siteNorm_sfs; push_cast; ring
  rw [hcast]
  unfold latDist latAdd
  dsimp only
  have b1 := abs_nonneg u.1; have b2 := abs_nonneg u.2
  have b3 := abs_nonneg v.1; have b4 := abs_nonneg v.2
  have t1 : |o.1 + u.1 - (o.1 + v.1)| ≤ |u.1| + |v.1| := by
    rw [show o.1 + u.1 - (o.1 + v.1) = u.1 - v.1 by ring]; exact abs_sub _ _
  have t2 : |o.2 + u.2 - (o.2 + v.2)| ≤ |u.2| + |v.2| := by
    rw [show o.2 + u.2 - (o.2 + v.2) = u.2 - v.2 by ring]; exact abs_sub _ _
  have t3 : |o.1 - (o.1 + v.1)| = |v.1| := by
    rw [show o.1 - (o.1 + v.1) = -v.1 by ring, abs_neg]
  have t4 : |o.2 - (o.2 + v.2)| = |v.2| := by
    rw [show o.2 - (o.2 + v.2) = -v.2 by ring, abs_neg]
  have t5 : |o.1 + u.1 - o.1| = |u.1| := by rw [show o.1 + u.1 - o.1 = u.1 by ring]
  have t6 : |o.2 + u.2 - o.2| = |u.2| := by rw [show o.2 + u.2 - o.2 = u.2 by ring]
  have t7 : |o.1 - o.1| = 0 := by simp
  have t8 : |o.2 - o.2| = 0 := by simp
  refine ⟨Int.cast_le.mpr ?_, Int.cast_le.mpr ?_, Int.cast_le.mpr ?_, Int.cast_le.mpr ?_⟩ <;> omega

/-- The torus and lattice conditional covariances of two increments differ by a winding error. -/
lemma covDiff_sub_bulk_le_sfs {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_C : lam ≤ fam.m_C / 2) (Y : TorusSite m)
    (o u v : LatticeSite) :
    |covDiff_sfs (m * L) (fun p => torusC fam h m p.1 p.2)
        (projTorus (m * L) (latAdd o (blockCorner_sfs L Y))) u v - bulkCovDiff_sfs fam h o u v| ≤
      4 * (covEnvConst fam * Real.exp (-lam * ((m * L : ℕ) : ℝ))) *
        Real.exp (lam * (siteNorm_sfs u + siteNorm_sfs v)) := by
  set A := covEnvConst fam * Real.exp (-lam * ((m * L : ℕ) : ℝ)) with hA
  have hA0 : 0 ≤ A := mul_nonneg (covEnvConst_nonneg fam) (Real.exp_pos _).le
  obtain ⟨d1, d2, d3, d4⟩ := latDist_offsets_sfs o u v
  have hcmp : ∀ x y : LatticeSite, latDist x y ≤ siteNorm_sfs u + siteNorm_sfs v →
      |torusC fam h m (projTorus (m * L) (latAdd x (blockCorner_sfs L Y)))
        (projTorus (m * L) (latAdd y (blockCorner_sfs L Y))) - fam.C_ker h x y| ≤
        A * Real.exp (lam * (siteNorm_sfs u + siteNorm_sfs v)) := fun x y hxy =>
    (torusC_shift_sub_le_sfs hL fam h m hlam_pos hlam_C Y x y).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hlam_pos.le)) hA0)
  have e1 := abs_le.mp (hcmp _ _ d1)
  have e2 := abs_le.mp (hcmp _ _ d2)
  have e3 := abs_le.mp (hcmp _ _ d3)
  have e4 := abs_le.mp (hcmp _ _ d4)
  unfold covDiff_sfs bulkCovDiff_sfs
  simp only [projTorus_add_shift_sfs]
  rw [abs_le]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]

/-- The evaluation of a quadratic list at the torus conditional covariance is the coarse volume times
the lattice number of the list, up to a winding error. -/
lemma quadCovForm_torusC_sub_le_sfs {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    {σ lam : ℝ} (hσ : 0 ≤ σ) (hlam_pos : 0 < lam) (hlam_C : lam ≤ fam.m_C / 2) (hle : lam ≤ σ)
    (c : FullQuadCoeffSpace σ) :
    |quadCovForm_sfs hσ (m * L) c (fun p => torusC fam h m p.1 p.2) -
        (m : ℝ) ^ 2 * bulkQuadScalar_sfs fam h c| ≤
      4 * (L : ℝ) ^ 2 * covEnvConst fam * weightedL1Norm c * (m : ℝ) ^ 2 *
        Real.exp (-lam * (m : ℝ)) := by
  have hH : 0 ≤ covEnvConst fam := covEnvConst_nonneg fam
  have hcn : 0 ≤ weightedL1Norm c := weightedL1Norm_nonneg (fun rs => (quadPacketWeight_pos σ rs).le) c
  have hcard : (Fintype.card (TorusSite m) : ℝ) = (m : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  have hcardL : (Fintype.card (Fin L × Fin L) : ℝ) = (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hLpos : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hexpN : Real.exp (-lam * ((m * L : ℕ) : ℝ)) ≤ Real.exp (-lam * (m : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hLpos (mul_nonneg hlam_pos.le hm0)]
  have hbulk : (m : ℝ) ^ 2 * bulkQuadScalar_sfs fam h c =
      ∑ _Y : TorusSite m, bulkQuadScalar_sfs fam h c := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hbulk_s : ∀ o : LatticeSite,
      Summable (fun rs => c.coeff rs * avgPacket_sfs (bulkCovDiff_sfs fam h o) rs) := fun o => by
    obtain ⟨hC, _, _⟩ := fam_C_uniform_H_bounds fam h 1 hlam_pos hlam_C
    refine (quadList_pairing_sfs (B := 4 * covEnvConst fam) c _
      (avgPacket_abs_le_sfs (lam := 0) le_rfl hσ (by positivity) _ fun u v => ?_)).1
    rw [zero_mul, Real.exp_zero, mul_one]
    unfold bulkCovDiff_sfs
    have a1 := abs_le.mp (hC (latAdd o u) (latAdd o v))
    have a2 := abs_le.mp (hC o (latAdd o v))
    have a3 := abs_le.mp (hC (latAdd o u) o)
    have a4 := abs_le.mp (hC o o)
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  have hone : ∀ (Y : TorusSite m) (p : Fin L × Fin L),
      |(∑' rs, c.coeff rs * avgPacket_sfs (covDiff_sfs (m * L) (fun q => torusC fam h m q.1 q.2)
          (projTorus (m * L) (latAdd (blockOffset_sfs p) (blockCorner_sfs L Y)))) rs) -
        ∑' rs, c.coeff rs * avgPacket_sfs (bulkCovDiff_sfs fam h (blockOffset_sfs p)) rs| ≤
      4 * (covEnvConst fam * Real.exp (-lam * (m : ℝ))) * weightedL1Norm c := fun Y p => by
    rw [← (covDiff_packet_summable_sfs hσ (m * L) c _ _).tsum_sub (hbulk_s _)]
    simp_rw [← mul_sub, ← avgPacket_sub_sfs]
    refine ((quadList_pairing_sfs c _ (avgPacket_abs_le_sfs hlam_pos.le hle (by positivity) _
      (covDiff_sub_bulk_le_sfs hL fam h m hlam_pos hlam_C Y (blockOffset_sfs p)))).2).trans ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hexpN hH]) hcn
  rw [quadCovForm_apply_sfs, sum_fine_eq_sfs m L, hbulk, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _Y : TorusSite m, (L : ℝ) ^ 2 *
        (4 * (covEnvConst fam * Real.exp (-lam * (m : ℝ))) * weightedL1Norm c) :=
        Finset.sum_le_sum fun Y _ => by
          unfold bulkQuadScalar_sfs
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun p _ => hone Y p).trans_eq ?_)
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardL]
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring

/-! ### The covariance of one layer and of its prediction -/

section Layers

variable (M : PCMGroupRep) {L : ℕ} [NeZero L] (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
  {D : ℕ} (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) (a : Fin M.dim)

/-- The value of layer `r` at the site `x`, in the color `a`. -/
noncomputable def layerVal_sfs (r : Fin (s + 1)) (x : TorusSite (torusDim m L r.val))
    (z : Fin D → ℝ) : ℝ :=
  extendPinnedScalar (fun p => z (eIdx (p, a))) r x

/-- The prediction of the layer `r + 1` from the layer `r`. -/
noncomputable def predVal_sfs (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (r : Fin s)
    (x : TorusSite (torusDim m L r.castSucc.val * L)) (z : Fin D → ℝ) : ℝ :=
  ∑ Y : TorusSite (torusDim m L r.castSucc.val),
    torusP fam (s - 1 - r.val) (torusDim m L r.castSucc.val) x Y *
      layerVal_sfs M m s eIdx a r.castSucc Y z

/-- The residual of the layer `r + 1`. -/
noncomputable def resVal_sfs (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (r : Fin s)
    (x : TorusSite (torusDim m L r.castSucc.val * L)) (z : Fin D → ℝ) : ℝ :=
  layerVal_sfs M m s eIdx a r.succ x z - predVal_sfs M m s eIdx a fam r x z

include spec in
lemma layerVal_mul_integrable_sfs (r₁ r₂ : Fin (s + 1)) (x : TorusSite (torusDim m L r₁.val))
    (y : TorusSite (torusDim m L r₂.val)) :
    Integrable (fun z => layerVal_sfs M m s eIdx a r₁ x z * layerVal_sfs M m s eIdx a r₂ y z)
      (centeredGaussProb (multiLayerFullMatrix spec m s eIdx)) := by
  obtain ⟨cQ, hcQ, hQ_lo⟩ := multiLayerFullMatrix_posDef spec m s eIdx
  have hQ_herm := multiLayerFullMatrix_isHermitian spec m s eIdx
  have hQ_det := (gaussZ_exact_formula _ hQ_herm cQ hcQ hQ_lo).1
  have hm2 := (centeredGaussProb_wick_moments _ _ hQ_herm cQ hcQ hQ_lo
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ_det.ne'))).2.1
  unfold layerVal_sfs extendPinnedScalar
  split_ifs <;> simp [(hm2 _ _).1]

include spec in
/-- A quantity that is integrable against every site of layer `r` is integrable against the
prediction, and its expectation against the prediction is the predicted expectation. -/
lemma mul_predVal_expect_sfs (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (r : Fin s)
    (x : TorusSite (torusDim m L r.castSucc.val * L)) (g : (Fin D → ℝ) → ℝ)
    (hg : ∀ Y, Integrable (fun z => g z * layerVal_sfs M m s eIdx a r.castSucc Y z)
      (centeredGaussProb (multiLayerFullMatrix spec m s eIdx))) :
    Integrable (fun z => g z * predVal_sfs M m s eIdx a fam r x z)
      (centeredGaussProb (multiLayerFullMatrix spec m s eIdx)) ∧
    ∫ z, g z * predVal_sfs M m s eIdx a fam r x z
        ∂(centeredGaussProb (multiLayerFullMatrix spec m s eIdx)) =
      ∑ Y : TorusSite (torusDim m L r.castSucc.val),
        torusP fam (s - 1 - r.val) (torusDim m L r.castSucc.val) x Y *
          ∫ z, g z * layerVal_sfs M m s eIdx a r.castSucc Y z
            ∂(centeredGaussProb (multiLayerFullMatrix spec m s eIdx)) := by
  have heq : (fun z => g z * predVal_sfs M m s eIdx a fam r x z) = fun z =>
      ∑ Y : TorusSite (torusDim m L r.castSucc.val),
        torusP fam (s - 1 - r.val) (torusDim m L r.castSucc.val) x Y *
          (g z * layerVal_sfs M m s eIdx a r.castSucc Y z) := by
    funext z; unfold predVal_sfs; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun Y _ => by ring
  rw [heq]
  refine ⟨integrable_finsetSum _ fun Y _ => (hg Y).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun Y _ => (hg Y).const_mul _]
  exact Finset.sum_congr rfl fun Y _ => integral_const_mul _ _

include spec in
lemma layerVal_mul_resVal_integrable_sfs (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (r : Fin s) (r₁ : Fin (s + 1)) (y : TorusSite (torusDim m L r₁.val))
    (x : TorusSite (torusDim m L r.castSucc.val * L)) :
    Integrable (fun z => layerVal_sfs M m s eIdx a r₁ y z * resVal_sfs M m s eIdx a fam r x z)
      (centeredGaussProb (multiLayerFullMatrix spec m s eIdx)) := by
  have heq : (fun z => layerVal_sfs M m s eIdx a r₁ y z * resVal_sfs M m s eIdx a fam r x z) =
      fun z => layerVal_sfs M m s eIdx a r₁ y z * layerVal_sfs M m s eIdx a r.succ x z -
        layerVal_sfs M m s eIdx a r₁ y z * predVal_sfs M m s eIdx a fam r x z := by
    funext z; unfold resVal_sfs; ring
  rw [heq]
  exact (layerVal_mul_integrable_sfs M spec m s eIdx a r₁ r.succ y x).sub
    (mul_predVal_expect_sfs M spec m s eIdx a fam r x _ fun Y =>
      layerVal_mul_integrable_sfs M spec m s eIdx a r₁ r.castSucc y Y).1

/-- The residual of the layer `r + 1` is uncorrelated with every layer up to `r`. -/
lemma layerVal_resVal_expect_zero_sfs (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p) (r : Fin s) :
    ∀ (k : ℕ) (hk : k ≤ r.val) (Y : TorusSite (torusDim m L k))
      (x : TorusSite (torusDim m L r.castSucc.val * L)),
      ∫ z, layerVal_sfs M m s eIdx a ⟨k, by omega⟩ Y z * resVal_sfs M m s eIdx a fam r x z
        ∂(centeredGaussProb (multiLayerFullMatrix spec m s eIdx)) = 0 := by
  have hschur := multiLayerGauss_schur_block_cov M hL fam spec hbwt m s eIdx
  intro k
  induction k with
  | zero =>
    intro _ Y x
    by_cases hY : Y = 0
    · subst hY
      have h0 : ∀ z : Fin D → ℝ, layerVal_sfs M m s eIdx a ⟨0, by omega⟩
          (0 : TorusSite (torusDim m L 0)) z = 0 := fun _ => by
        change extendPinnedScalar _ 0 (0 : TorusSite m) = 0
        unfold extendPinnedScalar; split_ifs with hc
        · rfl
        · exact absurd ⟨rfl, rfl⟩ hc
      simp_rw [h0, zero_mul, integral_zero]
    · exact hschur.2 ⟨Y, hY⟩ r x a a
  | succ k ih =>
    intro hk Y x
    let rk : Fin s := ⟨k, by omega⟩
    have hdecomp : (fun z => layerVal_sfs M m s eIdx a rk.succ Y z * resVal_sfs M m s eIdx a fam r x z) =
        fun z => resVal_sfs M m s eIdx a fam rk Y z * resVal_sfs M m s eIdx a fam r x z +
          resVal_sfs M m s eIdx a fam r x z * predVal_sfs M m s eIdx a fam rk Y z := by
      funext z; simp only [resVal_sfs]; ring
    have hcomm : ∀ W : TorusSite (torusDim m L rk.castSucc.val),
        (fun z => resVal_sfs M m s eIdx a fam r x z * layerVal_sfs M m s eIdx a rk.castSucc W z) =
        fun z => layerVal_sfs M m s eIdx a rk.castSucc W z * resVal_sfs M m s eIdx a fam r x z :=
      fun W => funext fun z => mul_comm _ _
    have hpred := mul_predVal_expect_sfs M spec m s eIdx a fam rk Y (resVal_sfs M m s eIdx a fam r x)
      (fun W => by
        rw [hcomm W]; exact layerVal_mul_resVal_integrable_sfs M spec m s eIdx a fam r rk.castSucc W x)
    have hpred0 : ∫ z, resVal_sfs M m s eIdx a fam r x z * predVal_sfs M m s eIdx a fam rk Y z
        ∂(centeredGaussProb (multiLayerFullMatrix spec m s eIdx)) = 0 := by
      rw [hpred.2]
      refine Finset.sum_eq_zero fun W _ => ?_
      rw [hcomm W]
      have h0 : ∫ z, layerVal_sfs M m s eIdx a rk.castSucc W z * resVal_sfs M m s eIdx a fam r x z
          ∂(centeredGaussProb (multiLayerFullMatrix spec m s eIdx)) = 0 := ih (by omega) W x
      rw [h0, mul_zero]
    have hrr_int : Integrable (fun z =>
        resVal_sfs M m s eIdx a fam rk Y z * resVal_sfs M m s eIdx a fam r x z)
        (centeredGaussProb (multiLayerFullMatrix spec m s eIdx)) := by
      have heq : (fun z => resVal_sfs M m s eIdx a fam rk Y z * resVal_sfs M m s eIdx a fam r x z) =
          fun z => layerVal_sfs M m s eIdx a rk.succ Y z * resVal_sfs M m s eIdx a fam r x z -
            resVal_sfs M m s eIdx a fam r x z * predVal_sfs M m s eIdx a fam rk Y z := by
        funext z; simp only [resVal_sfs]; ring
      rw [heq]
      exact (layerVal_mul_resVal_integrable_sfs M spec m s eIdx a fam r rk.succ Y x).sub hpred.1
    have hrr0 : ∫ z, resVal_sfs M m s eIdx a fam rk Y z * resVal_sfs M m s eIdx a fam r x z
        ∂(centeredGaussProb (multiLayerFullMatrix spec m s eIdx)) = 0 := by
      have hne : rk ≠ r := fun heq => absurd (congrArg Fin.val heq) (by dsimp only [rk]; omega)
      have h1 := hschur.1 rk r Y x a a
      simp only [hne, ↓reduceIte, ↓reduceDIte] at h1
      exact h1
    change ∫ z, layerVal_sfs M m s eIdx a rk.succ Y z * resVal_sfs M m s eIdx a fam r x z
      ∂(centeredGaussProb (multiLayerFullMatrix spec m s eIdx)) = 0
    rw [hdecomp, integral_add hrr_int hpred.1, hrr0, hpred0, add_zero]

/-- The covariance of the layer `r + 1` is the covariance of its prediction plus the conditional
covariance. -/
lemma layer_cov_split_sfs (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p) (r : Fin s)
    (x y : TorusSite (torusDim m L r.castSucc.val * L)) :
    Integrable (fun z => predVal_sfs M m s eIdx a fam r x z * predVal_sfs M m s eIdx a fam r y z)
      (centeredGaussProb (multiLayerFullMatrix spec m s eIdx)) ∧
    ∫ z, layerVal_sfs M m s eIdx a r.succ x z * layerVal_sfs M m s eIdx a r.succ y z
        ∂(centeredGaussProb (multiLayerFullMatrix spec m s eIdx)) =
      (∫ z, predVal_sfs M m s eIdx a fam r x z * predVal_sfs M m s eIdx a fam r y z
        ∂(centeredGaussProb (multiLayerFullMatrix spec m s eIdx))) +
      torusC fam (s - 1 - r.val) (torusDim m L r.castSucc.val) x y := by
  set μ := centeredGaussProb (multiLayerFullMatrix spec m s eIdx) with hμ
  have hschur := multiLayerGauss_schur_block_cov M hL fam spec hbwt m s eIdx
  have hzero := layerVal_resVal_expect_zero_sfs M spec m s eIdx a hL fam hbwt r r.val le_rfl
  have hpl : ∀ (u : TorusSite (torusDim m L r.castSucc.val * L))
      (Y : TorusSite (torusDim m L r.castSucc.val)),
      Integrable (fun z => predVal_sfs M m s eIdx a fam r u z *
        layerVal_sfs M m s eIdx a r.castSucc Y z) μ := fun u Y => by
    have h1 := (mul_predVal_expect_sfs M spec m s eIdx a fam r u
      (layerVal_sfs M m s eIdx a r.castSucc Y) fun W =>
        layerVal_mul_integrable_sfs M spec m s eIdx a r.castSucc r.castSucc Y W).1
    exact h1.congr (Filter.Eventually.of_forall fun z => mul_comm _ _)
  have hpp : ∀ u v : TorusSite (torusDim m L r.castSucc.val * L),
      Integrable (fun z => predVal_sfs M m s eIdx a fam r u z * predVal_sfs M m s eIdx a fam r v z) μ :=
    fun u v => (mul_predVal_expect_sfs M spec m s eIdx a fam r v
      (predVal_sfs M m s eIdx a fam r u) (hpl u)).1
  have hRX : ∀ (v : TorusSite (torusDim m L r.castSucc.val * L))
      (Y : TorusSite (torusDim m L r.castSucc.val)),
      Integrable (fun z => resVal_sfs M m s eIdx a fam r v z *
        layerVal_sfs M m s eIdx a r.castSucc Y z) μ ∧
      ∫ z, resVal_sfs M m s eIdx a fam r v z * layerVal_sfs M m s eIdx a r.castSucc Y z ∂μ = 0 :=
    fun v Y => by
      have hc : (fun z => resVal_sfs M m s eIdx a fam r v z * layerVal_sfs M m s eIdx a r.castSucc Y z) =
          fun z => layerVal_sfs M m s eIdx a r.castSucc Y z * resVal_sfs M m s eIdx a fam r v z :=
        funext fun z => mul_comm _ _
      rw [hc]
      exact ⟨layerVal_mul_resVal_integrable_sfs M spec m s eIdx a fam r r.castSucc Y v, hzero Y v⟩
  have hRp : ∀ u v : TorusSite (torusDim m L r.castSucc.val * L),
      Integrable (fun z => resVal_sfs M m s eIdx a fam r v z * predVal_sfs M m s eIdx a fam r u z) μ ∧
      ∫ z, resVal_sfs M m s eIdx a fam r v z * predVal_sfs M m s eIdx a fam r u z ∂μ = 0 :=
    fun u v => by
      have h1 := mul_predVal_expect_sfs M spec m s eIdx a fam r u
        (resVal_sfs M m s eIdx a fam r v) fun Y => (hRX v Y).1
      refine ⟨h1.1, h1.2.trans (Finset.sum_eq_zero fun Y _ => ?_)⟩
      rw [(hRX v Y).2, mul_zero]
  have hff := layerVal_mul_integrable_sfs M spec m s eIdx a r.succ r.succ x y
  have hRR : Integrable (fun z => resVal_sfs M m s eIdx a fam r x z *
      resVal_sfs M m s eIdx a fam r y z) μ := by
    have heq : (fun z => resVal_sfs M m s eIdx a fam r x z * resVal_sfs M m s eIdx a fam r y z) =
        fun z => layerVal_sfs M m s eIdx a r.succ x z * layerVal_sfs M m s eIdx a r.succ y z -
          (predVal_sfs M m s eIdx a fam r x z * predVal_sfs M m s eIdx a fam r y z +
            resVal_sfs M m s eIdx a fam r y z * predVal_sfs M m s eIdx a fam r x z +
            resVal_sfs M m s eIdx a fam r x z * predVal_sfs M m s eIdx a fam r y z) := by
      funext z; simp only [resVal_sfs]; ring
    rw [heq]
    exact hff.sub (((hpp x y).add (hRp x y).1).add (hRp y x).1)
  have hRRv : ∫ z, resVal_sfs M m s eIdx a fam r x z * resVal_sfs M m s eIdx a fam r y z ∂μ =
      torusC fam (s - 1 - r.val) (torusDim m L r.castSucc.val) x y := by
    have h1 := hschur.1 r r x y a a
    simp only [↓reduceIte, ↓reduceDIte] at h1
    exact h1
  refine ⟨hpp x y, ?_⟩
  have heq : (fun z => layerVal_sfs M m s eIdx a r.succ x z * layerVal_sfs M m s eIdx a r.succ y z) =
      fun z => (predVal_sfs M m s eIdx a fam r x z * predVal_sfs M m s eIdx a fam r y z +
          resVal_sfs M m s eIdx a fam r y z * predVal_sfs M m s eIdx a fam r x z +
          resVal_sfs M m s eIdx a fam r x z * predVal_sfs M m s eIdx a fam r y z) +
        resVal_sfs M m s eIdx a fam r x z * resVal_sfs M m s eIdx a fam r y z := by
    funext z; simp only [resVal_sfs]; ring
  rw [heq, integral_add_four_sfs (hpp x y) (hRp x y).1 (hRp y x).1 hRR,
    (hRp x y).2, (hRp y x).2, hRRv, add_zero, add_zero]

end Layers

end PCMMassGap
