-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasOldGuard30B
import Mathlib

/-!
# Section 3, the gas of one step: direct composition of an old error with the fine spins

`old_direct`: on the Gaussian guard the value and eight derivatives of an old error at the fine spins are at most a
constant times its norm, with a constant that does not depend on `L`, and without a power of `R`. Every fine site has its own
frame around its block, so no path inside the support is needed. The first derivative is the bounded row of `P_h`, higher
derivatives have a factor `t` more. Directions that are large far from the anchor are scaled by `β`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) (d0 σ : ℝ)

include hT

/-- **The motion of one fine spin on the guard.** The exponent has the scale `t` times the eighth power of the distance to
the anchor. -/
theorem old_motion : ∃ c₁ C : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 1 ≤ C ∧
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (x : TorusSite (m * 𝒟.L)) (O : TorusSite m) (d : ℝ), 0 ≤ d →
      (torusSiteDist m O (blockOfFine m 𝒟.L x) : ℝ) ≤ d + 1 →
      ∀ V : TorusConfig M m, 𝒟.OldBall m V (blockOfFine m 𝒟.L x) → ∀ r : ℕ, r ≤ 8 →
      ∀ v : Fin r → TorusSite m → Fin M.dim → ℝ,
        (∀ i, DirectionLe (fun Y => (torusSiteDist m O Y : ℝ)) 𝒟.t' (v i)) →
        (∀ i Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' →
          ‖(WithLp.toLp 2 (v i Y) : OldV M)‖ ≤ (𝒟.R : ℝ) ^ 9 * 𝒟.t') →
      ∀ u (Z : GasData.Field M m 𝒟.L), ‖oldZ Z x‖ ≤ c₁ * 𝒟.p →
        ∃ y : (Fin r → ℝ) → OldV M, ContDiffAt ℝ 8 y 0 ∧ y 0 = 0 ∧
          (∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), 𝒟.spins m ∅ (moveCfg M 𝒟.T v θ V) u Z x =
            expG M 𝒟.T (y θ) * 𝒟.spins m ∅ V u Z x) ∧
          ∀ i : ℕ, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i y 0‖ ≤ C ^ i * (𝒟.t * (1 + d) ^ 8) := by
  obtain ⟨Cg, hCg, hspins⟩ := old_spins M hM T hT ch K d0 σ
  obtain ⟨CP, hCP, hPb⟩ := old_P_bounds K
  obtain ⟨r4, C4, hr4, hr41, hC4, hfour⟩ := old_exp_four hT
  refine ⟨1, 2 ^ 13 * CP, one_pos, le_rfl, by linarith, ?_⟩
  set A₀ : ℝ := 100 + 8 / r4 + 4 * C4 with hA₀
  have hF0 := old_facts M hM T ch K d0 σ 50 (fun _ _ => A₀) (fun _ _ => 1) (fun _ _ _ => one_pos) (fun _ => 0)
  refine (hF0.and (hspins 1)).mono ?_
  rintro 𝒟 ⟨hF, hsp⟩ m _ hm x O d hd hOx V hV r hr8 v hv hv' u Z hZ
  obtain rfl : 𝒟.T = T := hF.nums.T_eq
  have hL := hF.nums.six_le
  set A : ℝ := max 1 A₀ with hAdef
  have hA0A : A₀ ≤ A := le_max_right _ _
  set R : ℝ := (𝒟.R : ℝ) with hRdef
  have hAR : A ≤ R := hF.nums.A_le_R
  have q2 : 0 ≤ 8 / r4 := by positivity
  have hA100 : 100 ≤ A := by linarith
  have hR1 : 1 ≤ R := by linarith
  have ht := hF.nums.t_pos
  have ht' := hF.nums.t'_pos
  have ht'2 := hF.nums.t'_le
  set c := blockOfFine m 𝒟.L x with hc
  obtain ⟨w₀, a, b, hw0, hwL, hx⟩ := hsp m hm c V hV r hr8 v hv' u
  have hcx : torusSiteDist m c (blockOfFine m 𝒟.L x) ≤ 𝒟.R' / 4 := by
    rw [← hc, torusSiteDist_self]; exact Nat.zero_le _
  obtain ⟨h1, h2, h3, h4, -⟩ := hx x hcx
  set g : ℝ := Real.sqrt 𝒟.b⁻¹ with hg
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have hgZ : ‖g • oldZ Z x‖ ≤ 2 * 𝒟.t := by
    rw [norm_smul, Real.norm_of_nonneg hg0]
    rw [one_mul] at hZ
    exact (mul_le_mul_of_nonneg_left hZ hg0).trans hF.nums.noise
  have hAS : ∀ k : ℕ, k ≤ 50 → A * (R ^ k * 𝒟.t) ≤ 1 := fun k hk => by
    refine le_trans ?_ hF.nums.small
    have := pow_le_pow_right₀ hR1 hk
    gcongr
  set S : ℝ := R ^ 21 * 𝒟.t with hSdef
  have hS0 : 0 < S := by positivity
  have hRS : R ^ 20 * 𝒟.t' + 2 * 𝒟.t ≤ S := by
    have h5 : (1 : ℝ) ≤ R ^ 20 := one_le_pow₀ hR1
    calc R ^ 20 * 𝒟.t' + 2 * 𝒟.t ≤ R ^ 20 * (2 * 𝒟.t) + 2 * 𝒟.t := by gcongr
      _ ≤ 4 * (R ^ 20 * 𝒟.t) := by nlinarith
      _ ≤ R * (R ^ 20 * 𝒟.t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = S := by rw [hSdef]; ring
  have hS4 : S ≤ r4 := by
    have h5 := hAS 21 (by norm_num)
    have h6 : 8 / r4 ≤ A := by linarith
    rw [div_le_iff₀ hr4] at h6
    by_contra hcon
    push Not at hcon
    have h7 : A * r4 < A * S := mul_lt_mul_of_pos_left hcon (by linarith)
    linarith
  have hR20 : 0 ≤ R ^ 20 * 𝒟.t' := by positivity
  have ha : OldSm (fun θ => a x θ + g • oldZ Z x) 0 S :=
    (h1.add (old_sm_const (g • oldZ Z x))).mono ((add_le_add_right hgZ _).trans hRS)
  have hb : OldSm (b x) 0 S := h2.mono (by linarith)
  obtain ⟨y, hy1, hy0, hy2⟩ := hfour (0 : Fin r → ℝ) (fun θ => a x θ + g • oldZ Z x) (b x) (fun _ => b x 0)
    (fun _ => a x 0 + g • oldZ Z x) S hS0 hS4 ha hb ((old_sm_const (b x 0)).mono hb.norm_le)
    ((old_sm_const (a x 0 + g • oldZ Z x)).mono ha.norm_le)
  have h3₀ := (h3.self_of_nhds Z).2
  rw [moveCfg_zero] at h3₀
  -- the linear part in the parameters
  let ℓ : Fin r → OldV M := fun i => ∑ Y, torusP 𝒟.fam 𝒟.h m x Y •
    (if torusSiteDist m c Y ≤ 𝒟.R' / 2 then (WithLp.toLp 2 (v i Y) : OldV M) else 0)
  have hD8 : ∀ Y : TorusSite m, 1 + (torusSiteDist m O Y : ℝ) ≤ (2 + d) * (1 + (torusSiteDist m c Y : ℝ)) := fun Y => by
    have h5 := torusSiteDist_triangle m O c Y
    have h6 : (torusSiteDist m O Y : ℝ) ≤ torusSiteDist m O c + torusSiteDist m c Y := by exact_mod_cast h5
    have h7 : (0 : ℝ) ≤ torusSiteDist m c Y := Nat.cast_nonneg _
    nlinarith
  have hvn : ∀ i Y, ‖(WithLp.toLp 2 (v i Y) : OldV M)‖ ≤ 𝒟.t' * (1 + (torusSiteDist m O Y : ℝ)) ^ 8 := fun i Y => by
    have h5 := hv i Y
    have h6 : ‖(WithLp.toLp 2 (v i Y) : OldV M)‖ ^ 2 ≤ (𝒟.t' * (1 + (torusSiteDist m O Y : ℝ)) ^ 8) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; exact h5
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h6
  have hℓ : ∀ i, ‖ℓ i‖ ≤ CP * (𝒟.t' * (2 + d) ^ 8) := fun i => by
    refine (hPb hL 𝒟.fam hF.nums.fam_for 𝒟.h m _ x (𝒟.t' * (2 + d) ^ 8) (by positivity) fun Y => ?_).1
    simp only
    split_ifs
    · refine (hvn i Y).trans ?_
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hD8 Y) 8) ht'.le
    · rw [norm_zero]; positivity
  set k₀ : OldV M := ∑ Y, torusP 𝒟.fam 𝒟.h m x Y • (if torusSiteDist m c Y ≤ 𝒟.R' / 2 then w₀ Y else 0 : OldV M)
    with hk₀
  have hfield : ∀ θ, ∑ Y, torusP 𝒟.fam 𝒟.h m x Y • 𝒟.oldField m c w₀ v θ Y = k₀ + ∑ i, θ i • ℓ i := fun θ => by
    simp only [hk₀, ℓ, Finset.smul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Y _ => ?_
    unfold GasData.oldField
    split_ifs
    · rw [smul_add, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    · simp
  have hlin := old_sm_affine hr8 (0 : OldV M) ℓ (u := CP * (𝒟.t' * (2 + d) ^ 8)) (by rw [norm_zero]; positivity) hℓ
  have hsum := (hy1.add h4).add hlin
  have hy : OldSm (fun θ => y θ - (k₀ - (b x 0 + a x 0))) 0 (2 ^ 13 * CP * (𝒟.t * (1 + d) ^ 8)) := by
    refine (hsum.congr (Eventually.of_forall fun θ => ?_)).mono ?_
    · simp only
      rw [hfield θ]
      abel
    · have h5 : C4 * S ^ 2 ≤ 𝒟.t := by
        have h6 := hAS 42 (by norm_num)
        have h7 : C4 ≤ A := by linarith
        calc C4 * S ^ 2 = C4 * (R ^ 42 * 𝒟.t) * 𝒟.t := by rw [hSdef]; ring
          _ ≤ 1 * 𝒟.t := by
              refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h7 (by positivity)).trans h6) ht.le
          _ = 𝒟.t := one_mul _
      have h8 : (R ^ 1)⁻¹ * 𝒟.t' ≤ 2 * 𝒟.t :=
        (mul_le_of_le_one_left ht'.le (inv_le_one_of_one_le₀ (one_le_pow₀ hR1))).trans ht'2
      have h9 : (1 : ℝ) ≤ (1 + d) ^ 8 := one_le_pow₀ (by linarith)
      have h10 : (2 + d) ^ 8 ≤ 2 ^ 8 * (1 + d) ^ 8 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) 8
      set X := 𝒟.t * (1 + d) ^ 8 with hX
      have hX1 : 𝒟.t ≤ X := le_mul_of_one_le_right ht.le h9
      have h11 : 9 * (CP * (𝒟.t' * (2 + d) ^ 8)) ≤ 9 * (CP * (2 * 𝒟.t * (2 ^ 8 * (1 + d) ^ 8))) := by gcongr
      have h12 : 9 * (CP * (2 * 𝒟.t * (2 ^ 8 * (1 + d) ^ 8))) = 4608 * CP * X := by rw [hX]; ring
      have h13 : X ≤ CP * X := le_mul_of_one_le_left (by positivity) hCP
      nlinarith
  refine ⟨y, old_contDiff_sub_const hy, hy0 rfl rfl, ?_, fun i hi1 hi8 => ?_⟩
  · filter_upwards [hy2, h3] with θ h5 h6
    rw [(h6 Z).2, h3₀, h5]; exact old_grp _ _ _ _ _
  · refine (old_deriv_sub_const hy hi1 hi8).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact le_self_pow₀ (by linarith) (by omega)

/-- **Direct composition.** -/
theorem old_direct : ∃ c₁ C : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 1 ≤ C ∧
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ {S : Type} (dist : S → ℝ) (sg : S → TorusSite (m * 𝒟.L)) (X : Finset S) (O : TorusSite m) (β : ℝ), 1 ≤ β →
      (∀ z ∈ X, 0 ≤ dist z ∧ (torusSiteDist m O (blockOfFine m 𝒟.L (sg z)) : ℝ) ≤ dist z + 1 ∧
        (2 + dist z + 𝒟.R') ^ 8 ≤ (𝒟.R : ℝ) ^ 9 * β) →
      ∀ (dom : Set (S → M.G)) (f : (S → M.G) → ℝ) (N : ℝ),
      (∀ q : S → M.G, (∀ z ∈ X, ∀ z' ∈ X, torusSiteDist (m * 𝒟.L) (sg z) (sg z') ≤ 1 →
        M.chordDist (q z) (q z') < 4 * 𝒟.t) → q ∈ dom) →
      C8Bound M 𝒟.T dist 𝒟.t dom f N → DependsOnSites X f →
      ∀ V : TorusConfig M m, (∀ z ∈ X, 𝒟.OldBall m V (blockOfFine m 𝒟.L (sg z))) → ∀ r : ℕ, r ≤ 8 →
      ∀ v : Fin r → TorusSite m → Fin M.dim → ℝ,
        (∀ i, DirectionLe (fun Y => (torusSiteDist m O Y : ℝ)) 𝒟.t' (v i)) →
      ∀ u (Z : GasData.Field M m 𝒟.L), (∀ z ∈ X, ‖oldZ Z (sg z)‖ ≤ c₁ * 𝒟.p) →
        OldSm (fun θ : Fin r → ℝ => f fun z => 𝒟.spins m ∅ (moveCfg M 𝒟.T v θ V) u Z (sg z)) 0
          (β ^ 8 * (C * N)) := by
  obtain ⟨c₁, C, hc0, hc1, hC, hmot⟩ := old_motion M hM T hT ch K d0 σ
  obtain ⟨c₂, hc2, hc21, hch⟩ := old_chord M hM T hT ch K d0 σ (κ := 1) one_pos
  refine ⟨min c₁ c₂, (8 : ℕ).factorial * C ^ 8, lt_min hc0 hc2, (min_le_left _ _).trans hc1, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 8)
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hC)
  refine ((gas_nums M hM T ch K d0 σ 1 fun _ _ => 1).and (hmot.and hch)).mono ?_
  rintro 𝒟 ⟨hN, hmot, hch⟩ m _ hm S dist sg X O β hβ hX dom f N hdom hf hloc V hV r hr8 v hv u Z hZ
  have ht := hN.t_pos
  have ht' := hN.t'_pos
  have hp := hN.p_pos
  have hβ0 : 0 < β := by linarith
  -- scaled directions
  let v' : Fin r → TorusSite m → Fin M.dim → ℝ := fun i Y a => β⁻¹ * v i Y a
  have hβi : β⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hβ
  have hsq : ∀ i Y, ∑ a, v' i Y a ^ 2 = β⁻¹ ^ 2 * ∑ a, v i Y a ^ 2 := fun i Y => by
    simp only [v', mul_pow, Finset.mul_sum]
  have hv'1 : ∀ i, DirectionLe (fun Y => (torusSiteDist m O Y : ℝ)) 𝒟.t' (v' i) := fun i Y => by
    rw [hsq]
    refine le_trans ?_ (hv i Y)
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun a _ => sq_nonneg _) (pow_le_one₀ (by positivity) hβi)
  have hv'2 : ∀ z ∈ X, ∀ i Y, torusSiteDist m (blockOfFine m 𝒟.L (sg z)) Y ≤ 𝒟.R' →
      ‖(WithLp.toLp 2 (v' i Y) : OldV M)‖ ≤ (𝒟.R : ℝ) ^ 9 * 𝒟.t' := fun z hz i Y hY => by
    obtain ⟨h1, h2, h3⟩ := hX z hz
    have h4 : 1 + (torusSiteDist m O Y : ℝ) ≤ 2 + dist z + 𝒟.R' := by
      have h5 := torusSiteDist_triangle m O (blockOfFine m 𝒟.L (sg z)) Y
      have h6 : (torusSiteDist m O Y : ℝ) ≤ torusSiteDist m O (blockOfFine m 𝒟.L (sg z)) + 𝒟.R' := by
        exact_mod_cast h5.trans (Nat.add_le_add_left hY _)
      linarith
    have h7 : ‖(WithLp.toLp 2 (v' i Y) : OldV M)‖ ^ 2 ≤ ((𝒟.R : ℝ) ^ 9 * 𝒟.t') ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      change ∑ a, v' i Y a ^ 2 ≤ _
      rw [hsq]
      calc β⁻¹ ^ 2 * ∑ a, v i Y a ^ 2 ≤ β⁻¹ ^ 2 * (𝒟.t' * (1 + (torusSiteDist m O Y : ℝ)) ^ 8) ^ 2 :=
            mul_le_mul_of_nonneg_left (hv i Y) (by positivity)
        _ = (β⁻¹ * (1 + (torusSiteDist m O Y : ℝ)) ^ 8 * 𝒟.t') ^ 2 := by ring
        _ ≤ _ := by
            refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ ht'.le) 2
            rw [inv_mul_le_iff₀ hβ0, mul_comm β]
            exact (pow_le_pow_left₀ (by positivity) h4 8).trans h3
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h7
  -- the motion at each site
  have hex : ∀ z, ∃ y : (Fin r → ℝ) → OldV M, z ∈ X → ContDiffAt ℝ 8 y 0 ∧ y 0 = 0 ∧
      (∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), 𝒟.spins m ∅ (moveCfg M 𝒟.T v' θ V) u Z (sg z) =
        expG M 𝒟.T (y θ) * 𝒟.spins m ∅ V u Z (sg z)) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i y 0‖ ≤ C ^ i * (𝒟.t * (1 + dist z) ^ 8) := fun z => by
    by_cases hz : z ∈ X
    · obtain ⟨h1, h2, -⟩ := hX z hz
      obtain ⟨y, hy⟩ := hmot m hm (sg z) O (dist z) h1 h2 V (hV z hz) r hr8 v' hv'1 (hv'2 z hz) u Z
        ((hZ z hz).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le))
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose y hy using hex
  have hq : (fun z => 𝒟.spins m ∅ V u Z (sg z)) ∈ dom := hdom _ fun z hz z' hz' hd => by
    have h1 := (hch m hm V (sg z) (hV z hz) u Z ((hZ z hz).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le))).2
      (sg z') hd ((hZ z' hz').trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le))
    linarith
  have hal := hf.along hloc ht (fun z hz => (hX z hz).1) hq (θ₀ := (0 : Fin r → ℝ)) (y := fun θ z => y z θ)
    (fun z hz => (hy z hz).1) (fun z hz => (hy z hz).2.1) (D := C) (by linarith) fun z hz i hi1 hi =>
      (hy z hz).2.2.2 i hi1 hi
  have hNn := hf.nonneg hq
  have hbase : OldSm (fun θ : Fin r → ℝ => f fun z => 𝒟.spins m ∅ (moveCfg M 𝒟.T v' θ V) u Z (sg z)) 0
      ((8 : ℕ).factorial * C ^ 8 * N) := by
    have h1 : OldSm (fun θ : Fin r → ℝ => f fun z => expG M 𝒟.T (y z θ) * 𝒟.spins m ∅ V u Z (sg z)) 0
        ((8 : ℕ).factorial * C ^ 8 * N) := by
      refine ⟨hal.1, fun i hi => (hal.2 i hi).trans ?_⟩
      have h3 : (i.factorial : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.factorial_le hi
      have h4 : C ^ i ≤ C ^ 8 := pow_le_pow_right₀ hC hi
      calc (i.factorial : ℝ) * N * C ^ i ≤ (8 : ℕ).factorial * N * C ^ 8 := by gcongr
        _ = _ := by ring
    refine h1.congr ?_
    have h2 : ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), ∀ z ∈ X, 𝒟.spins m ∅ (moveCfg M 𝒟.T v' θ V) u Z (sg z) =
        expG M 𝒟.T (y z θ) * 𝒟.spins m ∅ V u Z (sg z) :=
      (Filter.eventually_all_finset X).mpr fun z hz => (hy z hz).2.2.1
    filter_upwards [h2] with θ hθ
    exact hloc _ _ fun z hz => hθ z hz
  have hfin := old_sm_scale hbase hβ
  refine hfin.congr (Eventually.of_forall fun θ => ?_)
  simp only
  rw [old_moveCfg_smul M 𝒟.T v hβ0.ne' θ V]

end PCMMassGap
