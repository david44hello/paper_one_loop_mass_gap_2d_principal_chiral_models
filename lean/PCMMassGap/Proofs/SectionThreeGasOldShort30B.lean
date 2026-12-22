-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasOldGuard30B
public import PCMMassGap.Proofs.SectionThreeGasOldChart30B
public import PCMMassGap.Proofs.SectionThreeGasOldTaylor30B
import Mathlib

/-!
# Section 3, the gas of one step: short labels gain `L⁻³`

`old_short`: for a normalized bulk error whose load is small compared with `L`, the value and eight derivatives at the fine
spins are at most `C / L³` times its norm, up to the size `ζ` of the fluctuation over `p`. The whole support lies in one frame.
The scaled angles relative to the anchor are of size `C / L`, and within `C / L²` of an affine field. Then `old_taylor` applies.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) (d0 σ : ℝ)

lemma old_short_num {Cu q ζ : ℝ} (hCu : 2 ≤ Cu) (hq : 0 ≤ q) (hζ : 0 ≤ ζ) :
    (Cu ^ 3 + Cu ^ 2) * q + (q + 4 * ζ) ≤ (2 * Cu ^ 3 + 5) * (q + ζ) := by
  have h1 : Cu ^ 2 ≤ Cu ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right h1 hq
  have h3 : 0 ≤ Cu ^ 3 * ζ := by positivity
  linarith

/-- A function read in the chart at the scaled angles of a configuration. -/
lemma old_chart_read {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {t : ℝ} (ht : 0 < t)
    {X : Finset LatticeSite} {f : (LatticeSite → M.G) → ℝ} (hX : DependsOnSites X f) (A : {x // x ∈ X} → OldV M)
    {q : LatticeSite → M.G} (hq : ∀ x (hx : x ∈ X), q x = expG M T (A ⟨x, hx⟩)) :
    chartFun T latNorm t X f (fun _ => 1) (fun z => (oldScale t z.1)⁻¹ • A z) = f q := by
  unfold chartFun
  refine hX _ _ fun x hx => ?_
  rw [mul_one, hq x hx, old_dir_eq _ hx, smul_smul, mul_inv_cancel₀ (old_scale_pos ht x).ne', one_smul]

include hT

set_option maxHeartbeats 800000 in
/-- **Short labels.** -/
theorem old_short : ∃ c₁ C : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 1 ≤ C ∧
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (x : TorusSite (m * 𝒟.L)) (X : Finset LatticeSite) (s : ℕ), BulkShape 𝒟.R X s → 200 * s ≤ 𝒟.L →
      ∀ (f : (LatticeSite → M.G) → ℝ) (N : ℝ), C8Bound M 𝒟.T latNorm 𝒟.t {q | SmallOn M (4 * 𝒟.t) X q} f N →
      DependsOnSites X f → (∀ (u v : M.G) q, f (fun x => u * q x * v) = f q) → f (fun _ => 1) = 0 →
      (∀ A₁ A₂ : Fin M.dim → ℝ, iteratedDeriv 2 (fun θ : ℝ => f
        (fun x => expG M 𝒟.T (fun a => θ * ((x.1 : ℝ) * A₁ a + (x.2 : ℝ) * A₂ a)))) 0 = 0) →
      ∀ V : TorusConfig M m, 𝒟.OldBall m V (blockOfFine m 𝒟.L x) → ∀ r : ℕ, r ≤ 8 →
      ∀ v : Fin r → TorusSite m → Fin M.dim → ℝ,
        (∀ i, DirectionLe (fun Y => (torusSiteDist m (blockOfFine m 𝒟.L x) Y : ℝ)) 𝒟.t' (v i)) →
      ∀ u (Z : GasData.Field M m 𝒟.L) (ζ : ℝ), ζ ≤ c₁ →
        (∀ z ∈ X, ‖oldZ Z (x + projTorus (m * 𝒟.L) z)‖ ≤ ζ * 𝒟.p) →
        OldSm (fun θ : Fin r → ℝ => f (anchoredCfg (𝒟.spins m ∅ (moveCfg M 𝒟.T v θ V) u Z) x)) 0
          (C * N * (((𝒟.L : ℝ) ^ 3)⁻¹ + ζ)) := by
  obtain ⟨Cg, hCg, hspins⟩ := old_spins M hM T hT ch K d0 σ
  obtain ⟨CP, hCP, hPb⟩ := old_P_bounds K
  obtain ⟨r4, C4, hr4, hr41, hC4, hfour⟩ := old_exp_four hT
  obtain ⟨ρ, Cc, hρ, hCc, hchart⟩ := old_chart hT
  set Cu : ℝ := 2 * CP * Cg with hCu
  have hCu2 : 2 ≤ Cu := by rw [hCu]; nlinarith [mul_le_mul hCP hCg zero_le_one (by linarith : 0 ≤ CP)]
  set c₁ : ℝ := min (1 / 16) (ρ / 32) with hc₁
  have hc0 : 0 < c₁ := by positivity
  have hc16 : c₁ ≤ 1 / 16 := min_le_left _ _
  have hcρ : c₁ ≤ ρ / 32 := min_le_right _ _
  refine ⟨c₁, oldTaylorC * (Cc * (2 * Cu ^ 3 + 5)), hc0, by linarith, ?_, ?_⟩
  · have h1 : 1 ≤ 2 * Cu ^ 3 + 5 := by nlinarith [pow_pos (by linarith : 0 < Cu) 3]
    exact one_le_mul_of_one_le_of_one_le one_le_oldTaylorC (one_le_mul_of_one_le_of_one_le hCc h1)
  set L₀ : ℕ := ⌈Cu + 2 ^ 12 * CP * Cg / ρ⌉₊ with hL₀
  let A₀ : ∀ L : ℕ, ScalarBlockOperatorFamily smoothL5Profile1D L → ℝ := fun L _ =>
    1000 + 8 / r4 + 16 * (C4 + 2) * (L : ℝ) ^ 3 + 16 * (L : ℝ) ^ 8 / ρ + 128 * (C4 + 2) / ρ + 16 * (L : ℝ) ^ 8
  have hF0 := old_facts M hM T ch K d0 σ 50 A₀ (fun _ _ => 1) (fun _ _ _ => one_pos) (fun _ => L₀)
  refine (hF0.and (hspins 1)).mono ?_
  rintro 𝒟 ⟨hF, hsp⟩ m _ hm x X s hshape hsL f N hf hloc hspin hf1 haff V hV r hr8 v hv u Z ζ hζ hZ
  obtain rfl : 𝒟.T = T := hF.nums.T_eq
  have hL := hF.nums.six_le
  have hL1 : (1 : ℝ) ≤ 𝒟.L := by exact_mod_cast (by omega : 1 ≤ 𝒟.L)
  have hL0 : (0 : ℝ) < 𝒟.L := by linarith
  set A : ℝ := max 1 (A₀ 𝒟.L 𝒟.fam) with hAdef
  have hA0A : 1000 + 8 / r4 + 16 * (C4 + 2) * (𝒟.L : ℝ) ^ 3 + 16 * (𝒟.L : ℝ) ^ 8 / ρ + 128 * (C4 + 2) / ρ +
      16 * (𝒟.L : ℝ) ^ 8 ≤ A := le_max_right _ _
  set R : ℝ := (𝒟.R : ℝ) with hRdef
  have hAR : A ≤ R := hF.nums.A_le_R
  have hAR' : A ≤ (𝒟.R' : ℝ) := hF.nums.A_le_R'
  have q2 : 0 ≤ 8 / r4 := by positivity
  have q3 : 0 ≤ 16 * (C4 + 2) * (𝒟.L : ℝ) ^ 3 := by positivity
  have q4 : 0 ≤ 16 * (𝒟.L : ℝ) ^ 8 / ρ := by positivity
  have q5 : 0 ≤ 128 * (C4 + 2) / ρ := by positivity
  have q6 : 0 ≤ 16 * (𝒟.L : ℝ) ^ 8 := by positivity
  have hA1000 : 1000 ≤ A := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hR1000 : 1000 ≤ 𝒟.R' := by exact_mod_cast hA1000.trans hAR'
  have hR2 := hF.nums.R_le
  have hRR' := hF.nums.R'_le
  have ht := hF.nums.t_pos
  have ht' := hF.nums.t'_pos
  have ht'2 := hF.nums.t'_le
  have hp := hF.nums.p_pos
  have hAS : ∀ k : ℕ, k ≤ 50 → A * (R ^ k * 𝒟.t) ≤ 1 := fun k hk => by
    refine le_trans ?_ hF.nums.small
    have := pow_le_pow_right₀ hR1 hk
    gcongr
  have ht1 : 𝒟.t ≤ 1 := by
    have h1 := hAS 0 (by norm_num)
    rw [pow_zero, one_mul] at h1
    nlinarith
  obtain ⟨hs1, hX0, -, hrec⟩ := hshape
  have hx00 : x + projTorus (m * 𝒟.L) (0, 0) = x := by ext <;> simp [projTorus]
  have hζ0 : 0 ≤ ζ := by
    have h1 := (norm_nonneg _).trans (hZ (0, 0) hX0)
    exact nonneg_of_mul_nonneg_left h1 hp
  set c := blockOfFine m 𝒟.L x with hc
  -- geometry of the support
  have hlen : ∀ z ∈ X, |z.1| + |z.2| ≤ ((16 * 𝒟.R * s : ℕ) : ℤ) := fun z hz => by
    have := hrec.dist_le hz hX0
    simpa using this
  have hlenR : ∀ z ∈ X, 1 + latNorm z ≤ R * 𝒟.L := fun z hz => by
    have h1 : latNorm z ≤ ((16 * 𝒟.R * s : ℕ) : ℝ) := by
      unfold latNorm; exact_mod_cast hlen z hz
    have h2 : (200 : ℝ) * s ≤ 𝒟.L := by exact_mod_cast hsL
    push_cast at h1
    have h3 : 16 * R * s ≤ 16 * R * (𝒟.L / 200) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : 1 ≤ R * 𝒟.L := one_le_mul_of_one_le_of_one_le hR1 hL1
    have h5 : 1000 ≤ R * 𝒟.L := by nlinarith
    calc 1 + latNorm z ≤ 1 + 16 * R * (𝒟.L / 200) := by linarith
      _ = 1 + 0.08 * (R * 𝒟.L) := by ring
      _ ≤ R * 𝒟.L := by linarith
  have hsite : ∀ z ∈ X, torusSiteDist m c (blockOfFine m 𝒟.L (x + projTorus (m * 𝒟.L) z)) ≤ 𝒟.R' / 4 := fun z hz => by
    have h1 := hit_block_dist (m := m) (L := 𝒟.L) x (x + projTorus (m * 𝒟.L) z)
    rw [← hc] at h1
    have h2 := torusSiteDist_proj_le (n := m * 𝒟.L) x (0, 0) z
    rw [hx00] at h2
    have h3 : latDistNat (0, 0) z ≤ 16 * 𝒟.R * s := by
      rw [latDistNat_symm, ← latDistNat_le_iff]
      simpa using hlen z hz
    have h4 : torusSiteDist (m * 𝒟.L) x (x + projTorus (m * 𝒟.L) z) / 𝒟.L ≤ 𝒟.R / 12 := by
      refine Nat.div_le_of_le_mul ?_
      have h5 : 16 * 𝒟.R * s * 200 ≤ 16 * 𝒟.R * 𝒟.L := by
        calc 16 * 𝒟.R * s * 200 = 16 * 𝒟.R * (200 * s) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hsL
      have h7 : 16 * 𝒟.R * 𝒟.L ≤ 200 * (𝒟.L * (𝒟.R / 12)) := by
        calc 16 * 𝒟.R * 𝒟.L ≤ 16 * 𝒟.L * (12 * (𝒟.R / 12) + 12) := by
              have : 𝒟.R ≤ 12 * (𝒟.R / 12) + 12 := by omega
              calc 16 * 𝒟.R * 𝒟.L = 16 * 𝒟.L * 𝒟.R := by ring
                _ ≤ _ := Nat.mul_le_mul_left _ this
          _ ≤ 200 * (𝒟.L * (𝒟.R / 12)) := by
              have h8 : 192 ≤ 8 * (𝒟.R / 12) := by omega
              calc 16 * 𝒟.L * (12 * (𝒟.R / 12) + 12) = 192 * (𝒟.L * (𝒟.R / 12)) + 𝒟.L * 192 := by ring
                _ ≤ 192 * (𝒟.L * (𝒟.R / 12)) + 𝒟.L * (8 * (𝒟.R / 12)) :=
                    Nat.add_le_add_left (Nat.mul_le_mul_left _ h8) _
                _ = _ := by ring
      refine Nat.le_of_mul_le_mul_right ?_ (by norm_num : 0 < 200)
      calc torusSiteDist (m * 𝒟.L) x (x + projTorus (m * 𝒟.L) z) * 200 ≤ 16 * 𝒟.R * s * 200 :=
            Nat.mul_le_mul_right _ (h2.trans h3)
        _ ≤ 16 * 𝒟.R * 𝒟.L := h5
        _ ≤ 200 * (𝒟.L * (𝒟.R / 12)) := h7
        _ = _ := mul_comm _ _
    omega
  -- the frame
  have hv' : ∀ i Y, torusSiteDist m c Y ≤ 𝒟.R' → ‖(WithLp.toLp 2 (v i Y) : OldV M)‖ ≤ R ^ 9 * 𝒟.t' := fun i Y hY => by
    have h5 := hv i Y
    have hRR : (𝒟.R' : ℝ) ≤ R := Nat.cast_le.mpr hF.nums.R'_le
    have h6 : ‖(WithLp.toLp 2 (v i Y) : OldV M)‖ ^ 2 ≤ (R ^ 9 * 𝒟.t') ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine h5.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      have h7 : 1 + (torusSiteDist m c Y : ℝ) ≤ 2 * R := by
        have : (torusSiteDist m c Y : ℝ) ≤ 𝒟.R' := by exact_mod_cast hY
        linarith
      have h8 : (1 + (torusSiteDist m c Y : ℝ)) ^ 8 ≤ R ^ 9 := by
        calc _ ≤ (2 * R) ^ 8 := pow_le_pow_left₀ (by positivity) h7 8
          _ = 256 * R ^ 8 := by ring
          _ ≤ R * R ^ 8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by ring
      calc 𝒟.t' * (1 + (torusSiteDist m c Y : ℝ)) ^ 8 ≤ 𝒟.t' * R ^ 9 := mul_le_mul_of_nonneg_left h8 ht'.le
        _ = _ := mul_comm _ _
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h6
  obtain ⟨w₀, a, b, hw0, hwL, hx⟩ := hsp m hm c V hV r hr8 v hv' u
  set g : ℝ := Real.sqrt 𝒟.b⁻¹ with hg
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have hζ1 : ζ ≤ 1 / 16 := hζ.trans hc16
  have hgZ : ∀ z ∈ X, ‖g • oldZ Z (x + projTorus (m * 𝒟.L) z)‖ ≤ 2 * ζ * 𝒟.t := fun z hz => by
    rw [norm_smul, Real.norm_of_nonneg hg0]
    calc _ ≤ g * (ζ * 𝒟.p) := mul_le_mul_of_nonneg_left (hZ z hz) hg0
      _ = ζ * (g * 𝒟.p) := by ring
      _ ≤ ζ * (2 * 𝒟.t) := mul_le_mul_of_nonneg_left hF.nums.noise hζ0
      _ = _ := by ring
  set S : ℝ := R ^ 21 * 𝒟.t with hSdef
  have hS0 : 0 < S := by positivity
  have hRS : R ^ 20 * 𝒟.t' + 2 * ζ * 𝒟.t ≤ S := by
    have h5 : (1 : ℝ) ≤ R ^ 20 := one_le_pow₀ hR1
    calc R ^ 20 * 𝒟.t' + 2 * ζ * 𝒟.t ≤ R ^ 20 * (2 * 𝒟.t) + 2 * 1 * 𝒟.t := by gcongr; linarith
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
  have hζt : 0 ≤ 2 * ζ * 𝒟.t := by positivity
  have hsm : ∀ z ∈ X, OldSm (fun θ => a (x + projTorus (m * 𝒟.L) z) θ + g • oldZ Z (x + projTorus (m * 𝒟.L) z)) 0 S ∧
      OldSm (b (x + projTorus (m * 𝒟.L) z)) 0 S := fun z hz => by
    obtain ⟨h1, h2, -, -, -⟩ := hx _ (hsite z hz)
    exact ⟨(h1.add (old_sm_const _)).mono ((add_le_add_right (hgZ z hz) _).trans hRS), h2.mono (by linarith)⟩
  -- the angles relative to the anchor
  have hsm0 := hsm (0, 0) hX0
  rw [hx00] at hsm0
  have hex : ∀ z : {z // z ∈ X}, ∃ y : (Fin r → ℝ) → OldV M,
      OldSm (fun θ => y θ - (a (x + projTorus (m * 𝒟.L) z.1) θ + g • oldZ Z (x + projTorus (m * 𝒟.L) z.1) +
        b (x + projTorus (m * 𝒟.L) z.1) θ - (b x θ + (a x θ + g • oldZ Z x)))) 0 (C4 * S ^ 2) ∧
      ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), expG M 𝒟.T (y θ) =
        𝒟.spins m ∅ (moveCfg M 𝒟.T v θ V) u Z (x + projTorus (m * 𝒟.L) z.1) *
          (𝒟.spins m ∅ (moveCfg M 𝒟.T v θ V) u Z x)⁻¹ := by
    intro z
    obtain ⟨h1, h2⟩ := hsm z.1 z.2
    obtain ⟨y, h3, -, h4⟩ := hfour (0 : Fin r → ℝ) _ _ _ _ S hS0 hS4 h1 h2 hsm0.2 hsm0.1
    refine ⟨y, h3, ?_⟩
    have h5 := (hx _ (hsite z.1 z.2)).2.2.1
    have h6 := (hx x (by have := hsite (0, 0) hX0; rwa [hx00] at this)).2.2.1
    filter_upwards [h4, h5, h6] with θ e4 e5 e6
    rw [e4, (e5 Z).2, (e6 Z).2]; exact old_grp' _ _ _ _ _
  choose y hy1 hy2 using hex
  let h : (Fin r → ℝ) → SiteDir M.dim X := fun θ z => (oldScale 𝒟.t z.1)⁻¹ • y z θ
  let gf := chartFun 𝒟.T latNorm 𝒟.t X f fun _ => (1 : M.G)
  have hread : ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), f (anchoredCfg (𝒟.spins m ∅ (moveCfg M 𝒟.T v θ V) u Z) x) = gf (h θ) := by
    filter_upwards [Filter.eventually_all.mpr hy2] with θ hθ
    set q := 𝒟.spins m ∅ (moveCfg M 𝒟.T v θ V) u Z with hq
    have h1 := hspin 1 (q x)⁻¹ (anchoredCfg q x)
    rw [← h1]
    symm
    refine old_chart_read ht hloc (fun z => y z θ) fun z hz => ?_
    rw [one_mul]
    exact (hθ ⟨z, hz⟩).symm
  -- the affine family and its remainder
  let u₀ : TorusSite m → OldV M := fun Y => if torusSiteDist m c Y ≤ 𝒟.R' / 2 then w₀ Y else 0
  let u₁ : Fin r → TorusSite m → OldV M := fun i Y =>
    if torusSiteDist m c Y ≤ 𝒟.R' / 2 then (WithLp.toLp 2 (v i Y) : OldV M) else 0
  have hfield : ∀ θ Y, 𝒟.oldField m c w₀ v θ Y = u₀ Y + ∑ i, θ i • u₁ i Y := fun θ Y => by
    simp only [GasData.oldField, u₀, u₁]
    split_ifs
    · rfl
    · simp
  have hgrow₀ : ∀ Y, ‖u₀ Y‖ ≤ Cg * 𝒟.t' * (1 + (torusSiteDist m c Y : ℝ)) ^ 8 :=
    𝒟.old_field_growth m (by linarith) ht'.le hw0 hwL
  have hgrow₁ : ∀ i Y, ‖u₁ i Y‖ ≤ Cg * 𝒟.t' * (1 + (torusSiteDist m c Y : ℝ)) ^ 8 := fun i Y => by
    simp only [u₁]
    have hP8 : 0 ≤ 𝒟.t' * (1 + (torusSiteDist m c Y : ℝ)) ^ 8 := by positivity
    split_ifs
    · have h6 : ‖(WithLp.toLp 2 (v i Y) : OldV M)‖ ^ 2 ≤ (𝒟.t' * (1 + (torusSiteDist m c Y : ℝ)) ^ 8) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; exact hv i Y
      have h7 := (sq_le_sq₀ (norm_nonneg _) hP8).mp h6
      rw [mul_assoc]
      exact h7.trans (le_mul_of_one_le_left hP8 hCg)
    · rw [norm_zero]; positivity
  let Δ : (TorusSite m → OldV M) → LatticeSite → OldV M := fun w z =>
    ∑ Y, (torusP 𝒟.fam 𝒟.h m (x + projTorus (m * 𝒟.L) z) Y - torusP 𝒟.fam 𝒟.h m x Y) • w Y
  have hΔ : ∀ w : TorusSite m → OldV M, (∀ Y, ‖w Y‖ ≤ Cg * 𝒟.t' * (1 + (torusSiteDist m c Y : ℝ)) ^ 8) →
      ∃ A₁ A₂ : OldV M, ∀ z, ‖(oldScale 𝒟.t z)⁻¹ • Δ w z‖ ≤ Cu / 𝒟.L ∧
        ‖(oldScale 𝒟.t z)⁻¹ • Δ w z - (oldScale 𝒟.t z)⁻¹ • ((z.1 : ℝ) • A₁ + (z.2 : ℝ) • A₂)‖ ≤ Cu / (𝒟.L : ℝ) ^ 2 := by
    intro w hw
    obtain ⟨-, A₁, A₂, h1⟩ := hPb hL 𝒟.fam hF.nums.fam_for 𝒟.h m w x (Cg * 𝒟.t') (by positivity) hw
    refine ⟨A₁, A₂, fun z => ?_⟩
    obtain ⟨h2, h3⟩ := h1 z
    have hsc := old_scale_pos ht z
    have hln : 0 ≤ latNorm z := by unfold latNorm; positivity
    have key : ∀ {e : OldV M} {q : ℝ}, 0 ≤ q → ‖e‖ ≤ CP / q * (Cg * 𝒟.t' * (1 + latNorm z) ^ 8) →
        ‖(oldScale 𝒟.t z)⁻¹ • e‖ ≤ Cu / q := fun {e q} hq he => by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hsc.le, inv_mul_le_iff₀ hsc]
      refine he.trans ?_
      calc CP / q * (Cg * 𝒟.t' * (1 + latNorm z) ^ 8) ≤ CP / q * (Cg * (2 * 𝒟.t) * (1 + latNorm z) ^ 8) := by gcongr
        _ = _ := by rw [hCu]; unfold oldScale; ring
    exact ⟨key hL0.le h2, by rw [← smul_sub]; exact key (by positivity) h3⟩
  obtain ⟨B₁, B₂, hB⟩ := hΔ u₀ hgrow₀
  have hB' := fun i => hΔ (u₁ i) (hgrow₁ i)
  choose D₁ D₂ hD using hB'
  let ℓ₀ : SiteDir M.dim X := fun z => (oldScale 𝒟.t z.1)⁻¹ • Δ u₀ z.1
  let ℓ : Fin r → SiteDir M.dim X := fun i z => (oldScale 𝒟.t z.1)⁻¹ • Δ (u₁ i) z.1
  let b₀ : SiteDir M.dim X := fun z => (oldScale 𝒟.t z.1)⁻¹ • ((z.1.1 : ℝ) • B₁ + (z.1.2 : ℝ) • B₂)
  let b₁ : Fin r → SiteDir M.dim X := fun i z => (oldScale 𝒟.t z.1)⁻¹ • ((z.1.1 : ℝ) • D₁ i + (z.1.2 : ℝ) • D₂ i)
  have hsc1 : ∀ z : LatticeSite, oldScale 𝒟.t z * (oldScale 𝒟.t z)⁻¹ = 1 := fun z =>
    mul_inv_cancel₀ (old_scale_pos ht z).ne'
  have hb₀ : b₀ ∈ oldAff M.dim 𝒟.t X := ⟨B₁, B₂, fun z => by simp only [b₀]; rw [smul_smul, hsc1, one_smul]⟩
  have hb₁ : ∀ i, b₁ i ∈ oldAff M.dim 𝒟.t X := fun i =>
    ⟨D₁ i, D₂ i, fun z => by simp only [b₁]; rw [smul_smul, hsc1, one_smul]⟩
  have hCuL : 0 ≤ Cu / 𝒟.L := by positivity
  have hCuL2 : 0 ≤ Cu / (𝒟.L : ℝ) ^ 2 := by positivity
  let e : (Fin r → ℝ) → SiteDir M.dim X := fun θ => h θ - (ℓ₀ + ∑ i, θ i • ℓ i)
  -- the remainder at one site
  set η₀ : ℝ := C4 * S ^ 2 + 2 * ((R ^ 1)⁻¹ * 𝒟.t') with hη₀
  have hrem : ∀ z : {z // z ∈ X}, OldSm (fun θ => y z θ - (Δ u₀ z.1 + ∑ i, θ i • Δ (u₁ i) z.1)) 0
      (η₀ + 4 * ζ * 𝒟.t) := fun z => by
    have h1 := (hx _ (hsite z.1 z.2)).2.2.2.1
    have h2 := (hx x (by have := hsite (0, 0) hX0; rwa [hx00] at this)).2.2.2.1
    have h3 := old_sm_const (E := Fin r → ℝ) (x := 0)
      (g • oldZ Z (x + projTorus (m * 𝒟.L) z.1) - g • oldZ Z x)
    refine ((((hy1 z).add (h1.sub h2)).add h3).congr (Eventually.of_forall fun θ => ?_)).mono ?_
    · simp only
      have h4 : Δ u₀ z.1 + ∑ i, θ i • Δ (u₁ i) z.1 =
          ∑ Y, torusP 𝒟.fam 𝒟.h m (x + projTorus (m * 𝒟.L) z.1) Y • 𝒟.oldField m c w₀ v θ Y -
            ∑ Y, torusP 𝒟.fam 𝒟.h m x Y • 𝒟.oldField m c w₀ v θ Y := by
        rw [← Finset.sum_sub_distrib]
        simp only [Δ, Finset.smul_sum]
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [hfield, ← sub_smul, smul_add, Finset.smul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
      rw [h4]; abel
    · have h5 := hgZ z.1 z.2
      have h6 := hgZ (0, 0) hX0
      rw [hx00] at h6
      have h7 := norm_sub_le (g • oldZ Z (x + projTorus (m * 𝒟.L) z.1)) (g • oldZ Z x)
      rw [hη₀]; linarith
  have hη₀le : ∀ {q : ℝ}, 0 < q → 16 * (C4 + 2) / q ≤ A → η₀ ≤ q * 𝒟.t := fun {q} hq hqA => by
    rw [div_le_iff₀ hq] at hqA
    have hA0 : 0 < A := by linarith
    have h1 : S ^ 2 ≤ A⁻¹ * 𝒟.t := by
      have h6 := hAS 42 (by norm_num)
      have h7 : S ^ 2 = R ^ 42 * 𝒟.t * 𝒟.t := by rw [hSdef]; ring
      rw [h7]
      refine mul_le_mul_of_nonneg_right ?_ ht.le
      rw [← one_div, le_div_iff₀ hA0]; linarith
    have h2 : (R ^ 1)⁻¹ * 𝒟.t' ≤ A⁻¹ * (2 * 𝒟.t) := by
      rw [pow_one]
      exact mul_le_mul (inv_anti₀ hA0 hAR) ht'2 ht'.le (by positivity)
    calc η₀ ≤ C4 * (A⁻¹ * 𝒟.t) + 2 * (A⁻¹ * (2 * 𝒟.t)) := by rw [hη₀]; gcongr
      _ = A⁻¹ * (C4 + 4) * 𝒟.t := by ring
      _ ≤ q * 𝒟.t := by
          refine mul_le_mul_of_nonneg_right ?_ ht.le
          rw [inv_mul_le_iff₀ hA0]; linarith
  have hη₀L : η₀ ≤ ((𝒟.L : ℝ) ^ 3)⁻¹ * 𝒟.t := hη₀le (by positivity) (by
    rw [div_inv_eq_mul]; linarith)
  set η : ℝ := ((𝒟.L : ℝ) ^ 3)⁻¹ + 4 * ζ with hη
  have hη0 : 0 < η := by positivity
  have hL3 : ((𝒟.L : ℝ) ^ 3)⁻¹ ≤ 1 / 216 := by
    rw [← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : (6 : ℝ) ≤ 𝒟.L := by exact_mod_cast hL
    calc (216 : ℝ) = 6 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) this 3
  have hη1 : η ≤ 1 := by rw [hη]; linarith
  have he : OldSm e 0 η := by
    refine old_sm_pi hη0.le fun z => ?_
    have hsc := old_scale_pos ht z.1
    have hln : 0 ≤ latNorm z.1 := by unfold latNorm; positivity
    have hsct : 𝒟.t ≤ oldScale 𝒟.t z.1 := by
      unfold oldScale; exact le_mul_of_one_le_right ht.le (one_le_pow₀ (by linarith))
    refine (((hrem z).smul (oldScale 𝒟.t z.1)⁻¹).congr (Eventually.of_forall fun θ => ?_)).mono ?_
    · simp only [e, h, ℓ₀, ℓ, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      have hsum : (oldScale 𝒟.t z.1)⁻¹ • ∑ i, θ i • Δ (u₁ i) z.1 =
          ∑ i, θ i • (oldScale 𝒟.t z.1)⁻¹ • Δ (u₁ i) z.1 := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
      rw [smul_sub, smul_add, hsum]
    · rw [abs_of_pos (inv_pos.mpr hsc), inv_mul_le_iff₀ hsc]
      calc η₀ + 4 * ζ * 𝒟.t ≤ η * 𝒟.t := by rw [hη, add_mul]; exact add_le_add hη₀L le_rfl
        _ ≤ η * oldScale 𝒟.t z.1 := mul_le_mul_of_nonneg_left hsct hη0.le
        _ = _ := mul_comm _ _
  -- the base point lies in the domain of the chart
  have hscale : ∀ z ∈ X, oldScale 𝒟.t z ≤ (𝒟.L : ℝ) ^ 8 * (R ^ 8 * 𝒟.t) := fun z hz => by
    have hln : 0 ≤ latNorm z := by unfold latNorm; positivity
    unfold oldScale
    calc 𝒟.t * (1 + latNorm z) ^ 8 ≤ 𝒟.t * (R * 𝒟.L) ^ 8 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (hlenR z hz) 8) ht.le
      _ = _ := by ring
  have h8 := hAS 8 (by norm_num)
  have hRt8 : 0 ≤ R ^ 8 * 𝒟.t := by positivity
  have hscale1 : ∀ z ∈ X, oldScale 𝒟.t z ≤ 1 := fun z hz => by
    refine (hscale z hz).trans ?_
    have h1 : (𝒟.L : ℝ) ^ 8 ≤ A := by linarith [pow_pos hL0 8]
    exact (mul_le_mul_of_nonneg_right h1 hRt8).trans h8
  have hscaleρ : ∀ z ∈ X, 16 * oldScale 𝒟.t z ≤ ρ := fun z hz => by
    have h1 : 16 * (𝒟.L : ℝ) ^ 8 / ρ ≤ A := by linarith
    rw [div_le_iff₀ hρ] at h1
    calc 16 * oldScale 𝒟.t z ≤ 16 * ((𝒟.L : ℝ) ^ 8 * (R ^ 8 * 𝒟.t)) := mul_le_mul_of_nonneg_left (hscale z hz) (by norm_num)
      _ = 16 * (𝒟.L : ℝ) ^ 8 * (R ^ 8 * 𝒟.t) := by ring
      _ ≤ A * ρ * (R ^ 8 * 𝒟.t) := mul_le_mul_of_nonneg_right h1 hRt8
      _ = ρ * (A * (R ^ 8 * 𝒟.t)) := by ring
      _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left h8 hρ.le
      _ = ρ := mul_one ρ
  have hLbig : Cu + 2 ^ 12 * CP * Cg / ρ ≤ 𝒟.L := (Nat.le_ceil _).trans (Nat.cast_le.mpr hF.L_ge)
  have hqL : 0 ≤ 2 ^ 12 * CP * Cg / ρ := by positivity
  have hu1 : Cu / 𝒟.L ≤ 1 := by rw [div_le_one hL0]; linarith
  have hvu : Cu / (𝒟.L : ℝ) ^ 2 ≤ Cu / 𝒟.L :=
    div_le_div_of_nonneg_left (by linarith) hL0 (by nlinarith)
  have hℓ₀n : ‖ℓ₀‖ ≤ Cu / 𝒟.L := (pi_norm_le_iff_of_nonneg hCuL).mpr fun z => (hB z.1).1
  have hh0 : ℓ₀ + e 0 = h 0 := by simp [e]
  have hbase : ℓ₀ + e 0 ∈ oldDom M.dim 𝒟.t ρ X := by
    have hsz : ∀ z : {z // z ∈ X}, oldScale 𝒟.t z.1 • (ℓ₀ + e 0) z = y z 0 := fun z => by
      rw [hh0]; simp only [h]; rw [smul_smul, hsc1, one_smul]
    refine ⟨fun z => ?_, fun z z' hzz => ?_⟩
    · have h1 : ‖(ℓ₀ + e 0) z‖ ≤ 2 := by
        refine (norm_le_pi_norm _ z).trans ((norm_add_le _ _).trans ?_)
        have := he.norm_le
        linarith
      have hsc := old_scale_pos ht z.1
      rw [norm_smul, Real.norm_of_nonneg hsc.le]
      have h2 := hscaleρ z.1 z.2
      nlinarith
    · rw [hsz, hsz]
      have h1 := (hrem z).norm_le
      have h2 := (hrem z').norm_le
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h1 h2
      have h3 : ‖Δ u₀ z'.1 - Δ u₀ z.1‖ ≤ 2 ^ 8 * CP * Cg / 𝒟.L * 𝒟.t' := by
        have h4 := 𝒟.old_neighbor m (K := K) (CP := CP) (Cg := Cg) (by linarith) ht'.le
          (fun u x s hs hu z => by
            obtain ⟨-, A₁, A₂, h⟩ := hPb hL 𝒟.fam hF.nums.fam_for 𝒟.h m u x s hs hu
            exact (h z).1) (by linarith) hw0 hwL (hsite z.1 z.2) (x' := x + projTorus (m * 𝒟.L) z'.1) (by
              refine (torusSiteDist_proj_le x z.1 z'.1).trans ?_
              rw [← latDistNat_le_iff]; exact_mod_cast hzz)
        have h5 : Δ u₀ z'.1 - Δ u₀ z.1 = ∑ Y, (torusP 𝒟.fam 𝒟.h m (x + projTorus (m * 𝒟.L) z'.1) Y -
            torusP 𝒟.fam 𝒟.h m (x + projTorus (m * 𝒟.L) z.1) Y) • u₀ Y := by
          simp only [Δ]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [← sub_smul]; congr 1; ring
        rw [h5]; exact h4
      have h6 : y z 0 - y z' 0 = (y z 0 - Δ u₀ z.1) - (y z' 0 - Δ u₀ z'.1) - (Δ u₀ z'.1 - Δ u₀ z.1) := by abel
      rw [h6]
      have h7 : η₀ ≤ ρ / 8 * 𝒟.t := hη₀le (by positivity) (by
        rw [show 16 * (C4 + 2) / (ρ / 8) = 128 * (C4 + 2) / ρ by field_simp; ring]
        linarith)
      have h9 : 4 * ζ * 𝒟.t ≤ ρ / 8 * 𝒟.t := mul_le_mul_of_nonneg_right (by linarith) ht.le
      have h10 : 2 ^ 8 * CP * Cg / 𝒟.L * 𝒟.t' ≤ ρ / 8 * 𝒟.t := by
        have h11 : 2 ^ 12 * CP * Cg / ρ ≤ 𝒟.L := by linarith
        rw [div_le_iff₀ hρ] at h11
        have h12 : 2 ^ 8 * CP * Cg / 𝒟.L * 2 ≤ ρ / 8 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hL0 (by norm_num)]; linarith
        calc _ ≤ 2 ^ 8 * CP * Cg / 𝒟.L * (2 * 𝒟.t) := by gcongr
          _ = 2 ^ 8 * CP * Cg / 𝒟.L * 2 * 𝒟.t := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h12 ht.le
      have hρt : 0 < ρ * 𝒟.t := by positivity
      refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)).trans_lt ?_
      linarith
  -- Taylor
  have hN0 : 0 ≤ N := by
    have h1 := hf.nonneg (old_one_mem ht X)
    exact h1
  have hU := fun a ha => hchart 𝒟.t X f N ht ht1 hscale1 hf hloc a ha
  have htay := old_taylor (old_dom_open M.dim 𝒟.t ρ X) (old_dom_convex M.dim 𝒟.t ρ X) (old_dom_zero M.dim ht hρ X)
    (fun a ha => (hU a ha).1) (fun a ha => (hU a ha).2)
    (by
      have h1 := old_chart_read ht hloc (fun _ : {x // x ∈ X} => (0 : OldV M)) (T := 𝒟.T) (q := fun _ => 1)
        fun x hx => by rw [old_expG_zero]
      simp only [smul_zero] at h1
      exact h1.trans hf1)
    (old_chart_one hT ht X hf hspin) (oldAff M.dim 𝒟.t X) (old_chart_two hT ht X hf hloc haff) hr8 hu1 hvu hη0 hη1
    hℓ₀n (fun i => (pi_norm_le_iff_of_nonneg hCuL).mpr fun z => (hD i z.1).1) hb₀ hb₁
    ((pi_norm_le_iff_of_nonneg hCuL2).mpr fun z => (hB z.1).2)
    (fun i => (pi_norm_le_iff_of_nonneg hCuL2).mpr fun z => (hD i z.1).2) he hbase
  refine (htay.congr ?_).mono ?_
  · filter_upwards [hread] with θ hθ
    rw [hθ]
    congr 1
    simp only [e]; abel
  · have hLinv0 : 0 ≤ ((𝒟.L : ℝ) ^ 3)⁻¹ := by positivity
    have h1 : (Cu / 𝒟.L) ^ 3 + Cu / 𝒟.L * (Cu / (𝒟.L : ℝ) ^ 2) + η ≤
        (2 * Cu ^ 3 + 5) * (((𝒟.L : ℝ) ^ 3)⁻¹ + ζ) := by
      have h2 : (Cu / 𝒟.L) ^ 3 + Cu / 𝒟.L * (Cu / (𝒟.L : ℝ) ^ 2) = (Cu ^ 3 + Cu ^ 2) * ((𝒟.L : ℝ) ^ 3)⁻¹ := by field_simp
      rw [h2, hη]
      exact old_short_num hCu2 hLinv0 hζ0
    have hT0 := one_le_oldTaylorC
    calc oldTaylorC * (Cc * N * _) ≤ oldTaylorC * (Cc * N * ((2 * Cu ^ 3 + 5) * (((𝒟.L : ℝ) ^ 3)⁻¹ + ζ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith) hN0)) (by linarith)
      _ = _ := by ring

end PCMMassGap
