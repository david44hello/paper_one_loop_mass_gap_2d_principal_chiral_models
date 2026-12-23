-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.FullCoeffSpace30B
import Mathlib

/-!
# Section 3, the canonical orbit: the substitution of packets as a function of the kernel

`v1.tex` lines 1190-1225, `[SharpO4, Lemma B.1]`.

* `slq_B5`: the kernel `P + t E` satisfies `(B.5)` for small `t`.
* `slq_kernel_poly`: the substitution is a quadratic polynomial in `t`.
* `slq_hist`: so its change between `t = 0` and `t = 1` follows from its bound on `[-t₀, t₀]`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. The kernel `P + t E` -/

section Kernel

variable {L : ℕ}

lemma slq_poly_aux (a b c a' b' c' k l t : ℝ) :
    k * (a + t * b + t ^ 2 * c) - l * (a' + t * b' + t ^ 2 * c') =
      k * a - l * a' + t * (k * b - l * b') + t ^ 2 * (k * c - l * c') := by ring

lemma slq_dist_shift (hL : 1 ≤ L) (x y δ : LatticeSite) (hδ : δ ∈ ({(1, 0), (0, 1)} : Finset LatticeSite)) :
    siteDistToCoarse L x y ≤ siteDistToCoarse L (x.1 + δ.1, x.2 + δ.2) y + 1 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : (0 : ℝ) ≤ 1 / L := by positivity
  have h2 : (1 : ℝ) / L ≤ 1 := by rw [div_le_one hL0]; exact hL1
  have key : ∀ (u v : ℝ) (e : ℝ), 0 ≤ e → |(u - blockCenterOffset L) / L - v| ≤ |(u + e - blockCenterOffset L) / L - v| + e / L := by
    intro u v e he
    have h3 : (u - blockCenterOffset L) / L - v = ((u + e - blockCenterOffset L) / L - v) - e / L := by ring
    rw [h3]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg he hL0.le)]
  unfold siteDistToCoarse
  simp only [Finset.mem_insert, Finset.mem_singleton] at hδ
  rcases hδ with rfl | rfl
  · have := key x.1 y.1 1 zero_le_one
    push_cast
    simp only [add_zero]
    linarith
  · have := key x.2 y.2 1 zero_le_one
    push_cast
    simp only [add_zero]
    linarith

lemma slq_exp_shift (hL : 1 ≤ L) {m : ℝ} (hm : 0 ≤ m) (x y δ : LatticeSite)
    (hδ : δ ∈ ({(1, 0), (0, 1)} : Finset LatticeSite)) :
    Real.exp (m * siteDistToCoarse L x y) ≤ Real.exp m * Real.exp (m * siteDistToCoarse L (x.1 + δ.1, x.2 + δ.2) y) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have := mul_le_mul_of_nonneg_left (slq_dist_shift hL x y δ hδ) hm
  linarith

/-- The kernel `P + t E`. -/
def slq_ker (P E : LatticeSite → LatticeSite → ℝ) (t : ℝ) (x y : LatticeSite) : ℝ := P x y + t * E x y

variable {P E : LatticeSite → LatticeSite → ℝ} {m η K1 K2 : ℝ}

lemma slq_row_shift (hL : 1 ≤ L) (hm : 0 ≤ m)
    (hE : ∀ (x : LatticeSite) (S : Finset LatticeSite), ∑ y ∈ S, |E x y| * Real.exp (m * siteDistToCoarse L x y) ≤ η)
    (x δ : LatticeSite) (hδ : δ ∈ ({(1, 0), (0, 1)} : Finset LatticeSite)) (S : Finset LatticeSite) :
    ∑ y ∈ S, |E (x.1 + δ.1, x.2 + δ.2) y| * Real.exp (m * siteDistToCoarse L x y) ≤ Real.exp m * η := by
  calc _ ≤ ∑ y ∈ S, Real.exp m * (|E (x.1 + δ.1, x.2 + δ.2) y| *
          Real.exp (m * siteDistToCoarse L (x.1 + δ.1, x.2 + δ.2) y)) := Finset.sum_le_sum fun y _ => by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (slq_exp_shift hL hm x y δ hδ) (abs_nonneg _)
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hE _ S) (Real.exp_pos m).le

lemma slq_row_shift2 (hL : 1 ≤ L) (hm : 0 ≤ m)
    (hE : ∀ (x : LatticeSite) (S : Finset LatticeSite), ∑ y ∈ S, |E x y| * Real.exp (m * siteDistToCoarse L x y) ≤ η)
    (x δ₁ δ₂ : LatticeSite) (h₁ : δ₁ ∈ ({(1, 0), (0, 1)} : Finset LatticeSite))
    (h₂ : δ₂ ∈ ({(1, 0), (0, 1)} : Finset LatticeSite)) (S : Finset LatticeSite) :
    ∑ y ∈ S, |E (x.1 + δ₁.1 + δ₂.1, x.2 + δ₁.2 + δ₂.2) y| * Real.exp (m * siteDistToCoarse L x y) ≤
      Real.exp m * (Real.exp m * η) := by
  calc _ ≤ ∑ y ∈ S, Real.exp m * (|E (x.1 + δ₁.1 + δ₂.1, x.2 + δ₁.2 + δ₂.2) y| *
          Real.exp (m * siteDistToCoarse L (x.1 + δ₁.1, x.2 + δ₁.2) y)) := Finset.sum_le_sum fun y _ => by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (slq_exp_shift hL hm x y δ₁ h₁) (abs_nonneg _)
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (slq_row_shift hL hm hE (x.1 + δ₁.1, x.2 + δ₁.2) δ₂ h₂ S) (Real.exp_pos m).le

/-- **The kernel `P + t E` satisfies `(B.5)`** for small `t`. -/
lemma slq_B5 (hL : 1 ≤ L) (hm : 0 ≤ m) (hη : 0 ≤ η) (hP : SatisfiesAppB5 L m K1 K2 P)
    (hE : ∀ (x : LatticeSite) (S : Finset LatticeSite), ∑ y ∈ S, |E x y| * Real.exp (m * siteDistToCoarse L x y) ≤ η)
    {t : ℝ} (ht : |t| * (4 * (Real.exp m * Real.exp m) * η) ≤ 1 / (L : ℝ) ^ 2) :
    SatisfiesAppB5 L m (K1 + 1) (K2 + 1) (slq_ker P E t) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have he : 1 ≤ Real.exp m := Real.one_le_exp hm
  have hee : Real.exp m ≤ Real.exp m * Real.exp m := le_mul_of_one_le_left (Real.exp_pos m).le he
  have ha := abs_nonneg t
  have h1 : η ≤ Real.exp m * Real.exp m * η := le_mul_of_one_le_left hη (he.trans hee)
  have h2 : Real.exp m * η ≤ Real.exp m * Real.exp m * η := mul_le_mul_of_nonneg_right hee hη
  have hLL : 1 / (L : ℝ) ^ 2 ≤ 1 / L := one_div_le_one_div_of_le hL0 (by nlinarith)
  refine ⟨fun x δ hδ S => ?_, fun x δ₁ h₁ δ₂ h₂ S => ?_⟩
  · calc _ ≤ ∑ y ∈ S, (|P (x.1 + δ.1, x.2 + δ.2) y - P x y| * Real.exp (m * siteDistToCoarse L x y) +
            |t| * (|E (x.1 + δ.1, x.2 + δ.2) y| * Real.exp (m * siteDistToCoarse L x y) +
              |E x y| * Real.exp (m * siteDistToCoarse L x y))) := Finset.sum_le_sum fun y _ => by
          have h3 : slq_ker P E t (x.1 + δ.1, x.2 + δ.2) y - slq_ker P E t x y =
              (P (x.1 + δ.1, x.2 + δ.2) y - P x y) + t * (E (x.1 + δ.1, x.2 + δ.2) y - E x y) := by
            unfold slq_ker; ring
          rw [h3, ← add_mul, ← mul_assoc, ← add_mul]
          refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (Real.exp_pos _).le
          rw [abs_mul]
          exact add_le_add_right (mul_le_mul_of_nonneg_left (abs_sub _ _) ha) _
      _ ≤ K1 / L + |t| * (Real.exp m * η + η) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
          exact add_le_add (hP.1 x δ hδ S)
            (mul_le_mul_of_nonneg_left (add_le_add (slq_row_shift hL hm hE x δ hδ S) (hE x S)) ha)
      _ ≤ K1 / L + 1 / L := by
          refine add_le_add_right (le_trans ?_ (ht.trans hLL)) _
          refine mul_le_mul_of_nonneg_left ?_ ha
          nlinarith
      _ = _ := by ring
  · calc _ ≤ ∑ y ∈ S, (|(P (x.1 + δ₁.1 + δ₂.1, x.2 + δ₁.2 + δ₂.2) y - P (x.1 + δ₁.1, x.2 + δ₁.2) y) -
              (P (x.1 + δ₂.1, x.2 + δ₂.2) y - P x y)| * Real.exp (m * siteDistToCoarse L x y) +
            |t| * ((|E (x.1 + δ₁.1 + δ₂.1, x.2 + δ₁.2 + δ₂.2) y| * Real.exp (m * siteDistToCoarse L x y) +
              |E (x.1 + δ₁.1, x.2 + δ₁.2) y| * Real.exp (m * siteDistToCoarse L x y)) +
              (|E (x.1 + δ₂.1, x.2 + δ₂.2) y| * Real.exp (m * siteDistToCoarse L x y) +
              |E x y| * Real.exp (m * siteDistToCoarse L x y)))) := Finset.sum_le_sum fun y _ => by
          have h3 : (slq_ker P E t (x.1 + δ₁.1 + δ₂.1, x.2 + δ₁.2 + δ₂.2) y - slq_ker P E t (x.1 + δ₁.1, x.2 + δ₁.2) y) -
              (slq_ker P E t (x.1 + δ₂.1, x.2 + δ₂.2) y - slq_ker P E t x y) =
              ((P (x.1 + δ₁.1 + δ₂.1, x.2 + δ₁.2 + δ₂.2) y - P (x.1 + δ₁.1, x.2 + δ₁.2) y) -
                (P (x.1 + δ₂.1, x.2 + δ₂.2) y - P x y)) +
              t * ((E (x.1 + δ₁.1 + δ₂.1, x.2 + δ₁.2 + δ₂.2) y - E (x.1 + δ₁.1, x.2 + δ₁.2) y) -
                (E (x.1 + δ₂.1, x.2 + δ₂.2) y - E x y)) := by
            unfold slq_ker; ring
          rw [h3, ← add_mul, ← add_mul, ← add_mul, ← mul_assoc, ← add_mul]
          refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (Real.exp_pos _).le
          rw [abs_mul]
          exact add_le_add_right (mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))) ha) _
      _ ≤ K2 / (L : ℝ) ^ 2 + |t| * ((Real.exp m * (Real.exp m * η) + Real.exp m * η) + (Real.exp m * η + η)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib]
          exact add_le_add (hP.2 x δ₁ h₁ δ₂ h₂ S) (mul_le_mul_of_nonneg_left (add_le_add
            (add_le_add (slq_row_shift2 hL hm hE x δ₁ δ₂ h₁ h₂ S) (slq_row_shift hL hm hE x δ₁ h₁ S))
            (add_le_add (slq_row_shift hL hm hE x δ₂ h₂ S) (hE x S))) ha)
      _ ≤ K2 / (L : ℝ) ^ 2 + 1 / (L : ℝ) ^ 2 := by
          refine add_le_add_right (le_trans ?_ ht) _
          refine mul_le_mul_of_nonneg_left ?_ ha
          have h4 : Real.exp m * (Real.exp m * η) = Real.exp m * Real.exp m * η := by ring
          linarith
      _ = _ := by ring

lemma slq_B5_mono {K1' K2' : ℝ} (hP : SatisfiesAppB5 L m K1 K2 P) (h1 : K1 ≤ K1') (h2 : K2 ≤ K2') :
    SatisfiesAppB5 L m K1' K2' P :=
  ⟨fun x δ hδ S => (hP.1 x δ hδ S).trans (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg L)),
    fun x δ₁ h₁ δ₂ h₂ S => (hP.2 x δ₁ h₁ δ₂ h₂ S).trans (div_le_div_of_nonneg_right h2 (sq_nonneg _))⟩

/-- The kernel of the packets is a quadratic polynomial in `t`. -/
lemma slq_kernel_poly (P E : LatticeSite → LatticeSite → ℝ) (O o : LatticeSite) (rs uu : LatticeSite × LatticeSite) :
    ∃ b e : ℝ, ∀ t : ℝ, quadSubstKernel (slq_ker P E t) O o rs uu = quadSubstKernel P O o rs uu + t * b + t ^ 2 * e := by
  have hd : ∀ (t : ℝ) (r z : LatticeSite), substKerDiff (slq_ker P E t) o r z =
      substKerDiff P o r z + t * substKerDiff E o r z := fun t r z => by
    unfold substKerDiff slq_ker; ring
  have hs : ∀ {κ : Type} (S : Finset κ) (r s : κ → LatticeSite) (z z' : LatticeSite) (t : ℝ),
      ∑ g ∈ S, substKerDiff (slq_ker P E t) o (r g) z * substKerDiff (slq_ker P E t) o (s g) z' =
        ∑ g ∈ S, substKerDiff P o (r g) z * substKerDiff P o (s g) z' +
        t * ∑ g ∈ S, (substKerDiff P o (r g) z * substKerDiff E o (s g) z' + substKerDiff E o (r g) z * substKerDiff P o (s g) z') +
        t ^ 2 * ∑ g ∈ S, substKerDiff E o (r g) z * substKerDiff E o (s g) z' := fun S r s z z' t => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by rw [hd, hd]; ring
  refine ⟨(1 / 8 : ℝ) * ∑ g : Fin 8, (substKerDiff P o (squareSym g rs.1) (O.1 + uu.1.1, O.2 + uu.1.2) *
        substKerDiff E o (squareSym g rs.2) (O.1 + uu.2.1, O.2 + uu.2.2) +
        substKerDiff E o (squareSym g rs.1) (O.1 + uu.1.1, O.2 + uu.1.2) *
        substKerDiff P o (squareSym g rs.2) (O.1 + uu.2.1, O.2 + uu.2.2)) -
      ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) * (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D,
        (substKerDiff P o e (O.1 + uu.1.1, O.2 + uu.1.2) * substKerDiff E o e (O.1 + uu.2.1, O.2 + uu.2.2) +
        substKerDiff E o e (O.1 + uu.1.1, O.2 + uu.1.2) * substKerDiff P o e (O.1 + uu.2.1, O.2 + uu.2.2)),
    quadSubstKernel E O o rs uu, fun t => ?_⟩
  unfold quadSubstKernel
  rw [hs Finset.univ (fun g => squareSym g rs.1) (fun g => squareSym g rs.2), hs unitSteps2D (fun e => e) fun e => e]
  exact slq_poly_aux _ _ _ _ _ _ _ _ t

end Kernel

/-! ### 2. The change of the kernel -/

section Hist

variable {L : ℕ} {σ m K1 K2 κ : ℝ}

/-- **Bound of the substitution** of a list of packets with the constant `κ`, for all kernels with `(B.5)`, at the anchor `0`. -/
def slq_Ctr (L : ℕ) (σ m K1 K2 κ : ℝ) : Prop :=
  ∀ P : LatticeSite → LatticeSite → ℝ, SatisfiesAppB5 L m K1 K2 P → ∀ (c : FullQuadCoeffSpace σ) (ν : ℝ), weightedL1Norm c ≤ ν →
    (∀ o ∈ blockAnchorSites L (0, 0), ∀ uu, Summable fun rs => c.coeff rs * quadSubstKernel P (0, 0) o rs uu) ∧
    (Summable fun uu => |fullQuadSubstCoeff L P (0, 0) (fun _ => c) uu| * quadPacketWeight σ uu) ∧
    ∀ S : Finset (LatticeSite × LatticeSite),
      ∑ uu ∈ S, |fullQuadSubstCoeff L P (0, 0) (fun _ => c) uu| * quadPacketWeight σ uu ≤ κ * ν

/-- Interpolation of a quadratic polynomial. -/
lemma slq_interp {a b e : ℝ} {t₀ : ℝ} (ht : t₀ ≠ 0) :
    (a + 1 * b + 1 ^ 2 * e) - a = (1 / (2 * t₀) + 1 / (2 * t₀ ^ 2)) * (a + t₀ * b + t₀ ^ 2 * e) +
      (-(1 / (2 * t₀)) + 1 / (2 * t₀ ^ 2)) * (a + -t₀ * b + (-t₀) ^ 2 * e) + -(1 / t₀ ^ 2) * a := by
  field_simp
  ring

/-- **The change of the substitution** between the kernels `P` and `P'`. -/
lemma slq_hist (hK : slq_Ctr L σ m K1 K2 κ) {P P' : LatticeSite → LatticeSite → ℝ} {t₀ : ℝ} (ht : 0 < t₀)
    (h0 : SatisfiesAppB5 L m K1 K2 P) (h1 : SatisfiesAppB5 L m K1 K2 P')
    (hp : SatisfiesAppB5 L m K1 K2 (slq_ker P (fun x y => P' x y - P x y) t₀))
    (hn : SatisfiesAppB5 L m K1 K2 (slq_ker P (fun x y => P' x y - P x y) (-t₀)))
    (c : FullQuadCoeffSpace σ) {ν : ℝ} (hc : weightedL1Norm c ≤ ν) (S : Finset (LatticeSite × LatticeSite)) :
    ∑ uu ∈ S, |fullQuadSubstCoeff L P' (0, 0) (fun _ => c) uu - fullQuadSubstCoeff L P (0, 0) (fun _ => c) uu| *
      quadPacketWeight σ uu ≤ (1 / t₀ + 2 / t₀ ^ 2) * (κ * ν) := by
  set E : LatticeSite → LatticeSite → ℝ := fun x y => P' x y - P x y with hE
  have hP' : P' = slq_ker P E 1 := by funext x y; simp only [slq_ker, hE]; ring
  obtain ⟨s0, -, b0⟩ := hK P h0 c ν hc
  obtain ⟨s1, -, -⟩ := hK P' h1 c ν hc
  obtain ⟨sp, -, bp⟩ := hK _ hp c ν hc
  obtain ⟨sn, -, bn⟩ := hK _ hn c ν hc
  set x₁ : ℝ := 1 / (2 * t₀) + 1 / (2 * t₀ ^ 2) with hx₁
  set x₂ : ℝ := -(1 / (2 * t₀)) + 1 / (2 * t₀ ^ 2) with hx₂
  set x₃ : ℝ := -(1 / t₀ ^ 2) with hx₃
  have hu : (0 : ℝ) < 1 / (2 * t₀) := by positivity
  have hv : (0 : ℝ) < 1 / (2 * t₀ ^ 2) := by positivity
  have hw : (0 : ℝ) < 1 / t₀ ^ 2 := by positivity
  have hker : ∀ o rs uu, quadSubstKernel P' (0, 0) o rs uu - quadSubstKernel P (0, 0) o rs uu =
      x₁ * quadSubstKernel (slq_ker P E t₀) (0, 0) o rs uu + x₂ * quadSubstKernel (slq_ker P E (-t₀)) (0, 0) o rs uu +
        x₃ * quadSubstKernel P (0, 0) o rs uu := fun o rs uu => by
    obtain ⟨b, e, hbe⟩ := slq_kernel_poly P E (0, 0) o rs uu
    rw [hP', hbe, hbe, hbe]
    exact slq_interp ht.ne'
  have hcf : ∀ uu, fullQuadSubstCoeff L P' (0, 0) (fun _ => c) uu - fullQuadSubstCoeff L P (0, 0) (fun _ => c) uu =
      x₁ * fullQuadSubstCoeff L (slq_ker P E t₀) (0, 0) (fun _ => c) uu +
        x₂ * fullQuadSubstCoeff L (slq_ker P E (-t₀)) (0, 0) (fun _ => c) uu +
        x₃ * fullQuadSubstCoeff L P (0, 0) (fun _ => c) uu := fun uu => by
    unfold fullQuadSubstCoeff
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o ho => ?_
    rw [← (s1 o ho uu).tsum_sub (s0 o ho uu), ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← ((sp o ho uu).mul_left x₁).tsum_add ((sn o ho uu).mul_left x₂),
      ← (((sp o ho uu).mul_left x₁).add ((sn o ho uu).mul_left x₂)).tsum_add ((s0 o ho uu).mul_left x₃)]
    refine tsum_congr fun rs => ?_
    rw [← mul_sub, hker]; ring
  have hκ : 0 ≤ κ * ν := by simpa using b0 ∅
  have a1 : |x₁| = 1 / (2 * t₀) + 1 / (2 * t₀ ^ 2) := abs_of_pos (add_pos hu hv)
  have a2 : |x₂| ≤ 1 / (2 * t₀) + 1 / (2 * t₀ ^ 2) := by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_neg, abs_of_pos hu, abs_of_pos hv]
  have a3 : |x₃| = 1 / t₀ ^ 2 := by rw [hx₃, abs_neg, abs_of_pos hw]
  calc _ ≤ ∑ uu ∈ S, (|x₁| * (|fullQuadSubstCoeff L (slq_ker P E t₀) (0, 0) (fun _ => c) uu| * quadPacketWeight σ uu) +
          |x₂| * (|fullQuadSubstCoeff L (slq_ker P E (-t₀)) (0, 0) (fun _ => c) uu| * quadPacketWeight σ uu) +
          |x₃| * (|fullQuadSubstCoeff L P (0, 0) (fun _ => c) uu| * quadPacketWeight σ uu)) :=
        Finset.sum_le_sum fun uu _ => by
          rw [hcf, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul, ← abs_mul, ← abs_mul, ← abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_add_three _ _ _) (quadPacketWeight_pos σ uu).le
    _ ≤ |x₁| * (κ * ν) + |x₂| * (κ * ν) + |x₃| * (κ * ν) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (bp S) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (bn S) (abs_nonneg _))) (mul_le_mul_of_nonneg_left (b0 S) (abs_nonneg _))
    _ = (|x₁| + |x₂| + |x₃|) * (κ * ν) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hκ
        have e1 : 1 / t₀ + 2 / t₀ ^ 2 = (1 / (2 * t₀) + 1 / (2 * t₀ ^ 2)) + (1 / (2 * t₀) + 1 / (2 * t₀ ^ 2)) + 1 / t₀ ^ 2 := by
          field_simp; ring
        rw [e1, a1, a3]
        exact add_le_add_left (add_le_add_right a2 _) _

/-- Linearity of the substitution. -/
lemma slq_coeff_sub (hK : slq_Ctr L σ m K1 K2 κ) {P : LatticeSite → LatticeSite → ℝ} (h0 : SatisfiesAppB5 L m K1 K2 P)
    (c c' : FullQuadCoeffSpace σ) (uu : LatticeSite × LatticeSite) :
    fullQuadSubstCoeff L P (0, 0) (fun _ => c' - c) uu =
      fullQuadSubstCoeff L P (0, 0) (fun _ => c') uu - fullQuadSubstCoeff L P (0, 0) (fun _ => c) uu := by
  unfold fullQuadSubstCoeff
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun o ho => ?_
  rw [← ((hK P h0 c' _ le_rfl).1 o ho uu).tsum_sub ((hK P h0 c _ le_rfl).1 o ho uu)]
  refine tsum_congr fun rs => ?_
  change (c'.coeff rs + -(c.coeff rs)) * _ = _
  ring

end Hist

/-- **The bound with the constant `C / L`.** -/
lemma slq_ctr_exists (S4 : SharpO4ClusterBlockInputs) {m K1 K2 σ : ℝ} (hm : 0 < m) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hσ : 0 < σ) (hσm : σ ≤ m / 2) :
    ∃ (L₀ : ℕ) (C : ℝ), 16 ≤ L₀ ∧ 0 < C ∧ ∀ L : ℕ, L₀ ≤ L → slq_Ctr L σ m K1 K2 (C / L) := by
  obtain ⟨L₀, C, hL₀, hC, h⟩ := fullQuadSubst_summable_and_bound S4 hm hK1 hK2 hσ hσm
  refine ⟨L₀, C, hL₀, hC, fun L hL P hP c ν hc => ?_⟩
  have hw : ∀ uu, 0 ≤ quadPacketWeight σ uu := fun uu => (quadPacketWeight_pos σ uu).le
  obtain ⟨h1, h2, h3⟩ := h L hL P hP (0, 0) (fun _ => c) ν ((weightedL1Norm_nonneg hw c).trans hc) fun _ _ => hc
  exact ⟨fun o ho uu => (h1 o ho uu).of_abs, h2, fun S => (h2.sum_le_tsum S fun uu _ => mul_nonneg (abs_nonneg _) (hw uu)).trans h3⟩

end PCMMassGap
