-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasOldCore30B
public import PCMMassGap.Proofs.SectionThreeGasOldDirect30B
public import PCMMassGap.Proofs.SectionThreeGasOldShort30B
public import PCMMassGap.Proofs.SectionThreeGasEnvOld30B
import Mathlib

/-!
# Section 3, the gas of one step: the integrated old error of one label

On the Gaussian guard all cutoffs are one, and `old_direct` or `old_short` apply. Outside the guard the envelope of
`env_old` holds, with a power of `R`. Its share is at most a power of `R` over `p`, by the second moment of the field.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

/-- Price of an old label of load `s`: `C / L³` for a short label, `C` for a long one, times a polynomial. -/
noncomputable def GasData.oldCost {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (C : ℝ) (k s : ℕ) : ℝ :=
  (1 + (s : ℝ)) ^ (𝒟.D + k) * (C * if 200 * s ≤ 𝒟.L then ((𝒟.L : ℝ) ^ 3)⁻¹ else 1)

/-! ### 1. Numbers -/

/-- The norm of one label against a power of its load. -/
lemma old_load_pow {N c : ℝ} (s : ℕ) (hN : 0 ≤ N) (h : Real.exp (classExponent * (s : ℝ)) * N ≤ c) :
    (1 + (s : ℝ)) ^ 64 * N ≤ (Nat.factorial 64 : ℝ) * Real.exp 1 * c := by
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have h1 := Real.pow_div_factorial_le_exp (1 + (s : ℝ)) (by linarith) 64
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : Real.exp (1 + (s : ℝ)) ≤ Real.exp 1 * Real.exp (classExponent * (s : ℝ)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    unfold classExponent; linarith
  calc (1 + (s : ℝ)) ^ 64 * N ≤ Real.exp 1 * Real.exp (classExponent * (s : ℝ)) * (Nat.factorial 64 : ℝ) * N :=
        mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))) hN
    _ = (Nat.factorial 64 : ℝ) * Real.exp 1 * (Real.exp (classExponent * (s : ℝ)) * N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

lemma old_errCap_le {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (hf : 𝒟.HitFacts) {A : ℝ} (hA : 0 < A)
    (hAR : A ≤ (𝒟.R' : ℝ)) : errCap 𝒟.H ≤ A⁻¹ := by
  have h1 := hf.f_old
  have hR1 : (1 : ℝ) ≤ 𝒟.R := by exact_mod_cast (by have := hf.R'_ge; have := hf.R'_le; omega : 1 ≤ 𝒟.R)
  have hR'1 : (1 : ℝ) ≤ 𝒟.R' := by exact_mod_cast (by have := hf.R'_ge; omega : 1 ≤ 𝒟.R')
  have hL1 : (1 : ℝ) ≤ 𝒟.L := by exact_mod_cast NeZero.one_le
  have hcap : 0 ≤ errCap 𝒟.H := by unfold errCap; exact Real.rpow_nonneg (by linarith [hf.one_le_H]) _
  have h2 : (1 : ℝ) ≤ 𝒟.H ^ (19 / 10 : ℝ) := Real.one_le_rpow hf.one_le_H (by norm_num)
  have h3 : (1 : ℝ) ≤ (𝒟.R : ℝ) ^ 𝒟.D := one_le_pow₀ hR1
  have h4 : (1 : ℝ) ≤ (𝒟.D.factorial : ℝ) * Real.exp (32 * hitA + 10) := by
    have h5 : (1 : ℝ) ≤ (𝒟.D.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    refine one_le_mul_of_one_le_of_one_le h5 (Real.one_le_exp ?_)
    rw [hit_A_eq]; norm_num
  have h5 : errCap 𝒟.H ≤ 𝒟.hitEps := by
    refine le_trans (le_mul_of_one_le_left hcap ?_) h1
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 h3) h4
  refine h5.trans ?_
  unfold GasData.hitEps
  refine inv_anti₀ hA (hAR.trans ?_)
  have h6 : (𝒟.R' : ℝ) ≤ (𝒟.R' : ℝ) ^ 4 := le_self_pow₀ hR'1 (by norm_num)
  have h7 : (1 : ℝ) ≤ 10 ^ 8 * (𝒟.L : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL1)
  exact h6.trans (le_mul_of_one_le_left (by positivity) h7)

lemma old_supp_num {d R' R s : ℝ} (hs : 0 ≤ s) (hR : 1 ≤ R) (hR' : R' ≤ R) (hd : d ≤ R' * (s + 2)) :
    1 + d ≤ 3 * R * (1 + s) := by
  have h1 : R' * (s + 2) ≤ R * (s + 2) := mul_le_mul_of_nonneg_right hR' (by linarith)
  have h2 : 0 ≤ R * s := mul_nonneg (by linarith) hs
  linarith

lemma old_dist_num {d R' R s : ℝ} (hs : 0 ≤ s) (hR : 1 ≤ R) (hR' : R' ≤ R) (hd : d ≤ 16 * R * s) :
    2 + d + R' ≤ 18 * R * (1 + s) := by
  have h2 : 0 ≤ R * s := mul_nonneg (by linarith) hs
  linarith

/-- The share of the envelope outside the guard. -/
lemma old_final_num {p R A Kv d L Q s E Y W : ℝ} {D : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L) (hs : 0 ≤ s) (hKv : 0 ≤ Kv)
    (hd : 0 ≤ d) (hQ : 0 ≤ Q) (hW : 0 ≤ W) (hp : A * R ^ (67 + D) ≤ p) (hA : Q * (1 + 289 * (d * Kv)) * L ^ 3 ≤ A)
    (hA0 : 0 < A) (hY0 : 0 ≤ Y) (hY : Y ≤ (1 + s) * (289 * R ^ 2)) (hE : E ≤ Q * (R ^ (D + 65) * W))
    (hE0 : 0 ≤ E) : E * ((1 + Y * (d * Kv)) / p) ≤ (L ^ 3)⁻¹ * ((1 + s) * W) := by
  have hR0 : 0 < R := by linarith
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hdK : 0 ≤ d * Kv := mul_nonneg hd hKv
  have h1 : 1 + Y * (d * Kv) ≤ (1 + s) * R ^ 2 * (1 + 289 * (d * Kv)) := by
    have h2 : 1 ≤ (1 + s) * R ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hR)
    have h3 := mul_le_mul_of_nonneg_right hY hdK
    linarith
  rw [← mul_div_assoc, div_le_iff₀ hp0]
  have h4 : E * (1 + Y * (d * Kv)) ≤ Q * (R ^ (D + 65) * W) * ((1 + s) * R ^ 2 * (1 + 289 * (d * Kv))) :=
    mul_le_mul hE h1 (by positivity) (hE0.trans hE)
  refine h4.trans ?_
  have hM : 0 ≤ (1 + s) * W := by positivity
  calc _ = Q * (1 + 289 * (d * Kv)) * L ^ 3 * R ^ (67 + D) * ((L ^ 3)⁻¹ * ((1 + s) * W)) := by
        field_simp; ring
    _ ≤ A * R ^ (67 + D) * ((L ^ 3)⁻¹ * ((1 + s) * W)) := by gcongr
    _ ≤ p * ((L ^ 3)⁻¹ * ((1 + s) * W)) := by gcongr
    _ = _ := mul_comm _ _

/-! ### 2. Old letters without their cutoffs -/

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

lemma old_attach_one (hRt : 0 < (𝒟.R : ℝ) * 𝒟.t) {ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ}
    {B : Finset (TorusSite (m * 𝒟.L))} (h : ∀ y ∈ B, ∑ a, ξ y a ^ 2 ≤ (𝒟.R * 𝒟.t) ^ 2) : 𝒟.attach m ∅ ξ B = 1 := by
  unfold attach cutOn
  exact Finset.prod_eq_one fun y hy => old_angleCut_one hRt (h y (Finset.sdiff_subset hy))

/-- A bulk letter on the guard. -/
lemma old_letter_B (ht : 0 < 𝒟.t) (hRt : 0 < (𝒟.R : ℝ) * 𝒟.t) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : Field M m 𝒟.L) (x : TorusSite (m * 𝒟.L)) (X : LatSub (m * 𝒟.L))
    (s : Fin (m * 𝒟.L)) (hs : IsShort (m * 𝒟.L) 𝒟.R s)
    (hang : ∀ y ∈ X.1.image fun z => x + projTorus (m * 𝒟.L) z, ∑ a, 𝒟.ang m ∅ V u Z y a ^ 2 ≤ (𝒟.R * 𝒟.t) ^ 2)
    (hch : ∀ e : LatticeBond, e.1 ∈ X.1 → latBondTip e ∈ X.1 →
      latBondChord M (anchoredCfg (𝒟.spins m ∅ V u Z) x) e ≤ 𝒟.t / 2) :
    𝒟.atomVal m (4 * 𝒟.t') ∅ V u tag Z (.oldB x X s) =
      Real.exp (-𝒟.S.err.bulk X.1 s (anchoredCfg (𝒟.spins m ∅ V u Z) x)) - 1 := by
  have h1 : 𝒟.latGate m ∅ (𝒟.spins m ∅ V u Z) x X.1 = 1 := by
    unfold latGate
    rw [ite_eq_right (by rintro ⟨e, -, -, h⟩; exact Finset.notMem_empty _ h)]
    unfold latCut
    refine Finset.prod_eq_one fun e he => ?_
    obtain ⟨h2, h3⟩ := Finset.mem_filter.mp he
    exact old_chordCut_one ht (chordDist_nonneg_def M _ _) (hch e (Finset.mem_product.mp h2).1 h3)
  simp only [atomVal]
  rw [𝒟.old_attach_one m hRt hang, one_mul, ite_eq_left hs, h1, one_mul]

/-- A winding letter on the guard. -/
lemma old_letter_W (ht : 0 < 𝒟.t) (hRt : 0 < (𝒟.R : ℝ) * 𝒟.t) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : Field M m 𝒟.L) (x : TorusSite (m * 𝒟.L))
    (X : Finset (TorusSite (m * 𝒟.L)))
    (hang : ∀ y ∈ X, ∑ a, 𝒟.ang m ∅ V u Z y a ^ 2 ≤ (𝒟.R * 𝒟.t) ^ 2)
    (hch : ∀ e : TorusBond (m * 𝒟.L), bondEnd1 e ∈ X → bondEnd2 e ∈ X →
      torusBondChord M (m * 𝒟.L) (𝒟.spins m ∅ V u Z) e ≤ 𝒟.t / 2) :
    𝒟.atomVal m (4 * 𝒟.t') ∅ V u tag Z (.oldW x X) =
      Real.exp (-∑' s : ℕ, 𝒟.S.err.wind (m * 𝒟.L) x X s (𝒟.spins m ∅ V u Z)) - 1 := by
  have h1 : 𝒟.torGate m ∅ (𝒟.spins m ∅ V u Z) X = 1 := by
    unfold torGate
    rw [ite_eq_right (by rintro ⟨e, -, -, h⟩; exact Finset.notMem_empty _ h)]
    unfold torCut
    refine Finset.prod_eq_one fun e he => ?_
    obtain ⟨-, h2, h3⟩ := Finset.mem_filter.mp he
    exact old_chordCut_one ht (chordDist_nonneg_def M _ _) (hch e h2 h3)
  simp only [atomVal]
  rw [𝒟.old_attach_one m hRt hang, one_mul, h1, one_mul]

lemma old_supp_ball {α : Atom m 𝒟.L} {y : TorusSite m} (hy : y ∈ 𝒟.raw m α) {V : TorusConfig M m}
    (hV : SmallOnTorus M m (4 * 𝒟.t') (𝒟.supp m α) V) : 𝒟.OldBall m V y := fun e h1 h2 =>
  (hV e ((hit_mem_supp m).2 ⟨y, hy, h1⟩) ((hit_mem_supp m).2 ⟨y, hy, h2⟩)).le

lemma old_norm_sq {B : Finset (TorusSite (m * 𝒟.L))} (Z : Field M m 𝒟.L) {y : TorusSite (m * 𝒟.L)} (hy : y ∈ B) :
    ‖oldZ Z y‖ ≤ 1 + oldSq B Z := by
  have h1 : ‖oldZ Z y‖ ^ 2 ≤ oldSq B Z :=
    Finset.single_le_sum (f := fun y => ‖oldZ Z y‖ ^ 2) (fun _ _ => sq_nonneg _) hy
  nlinarith [sq_nonneg (‖oldZ Z y‖ - 1), norm_nonneg (oldZ Z y)]

end GasData

/-- Numbers of the label bounds. -/
noncomputable def oldLabelA (d : ℕ) (Cd Cs Ce ρe c₁ : ℝ) (L : ℕ) : ℝ :=
  (4 : ℝ) ^ 64 + 18 ^ 8 + (2 * Cs + Cd * ((Nat.factorial 64 : ℝ) * Real.exp 1)) / ρe +
    (Ce * (Cs + Cd) + 1 / c₁) * (1 + 289 * ((d : ℝ) * (holePrecLowerConst L / 2)⁻¹)) * (L : ℝ) ^ 3

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ)

include hT hd0 hd0_lt hσ

/-! ### 3. The labels -/

set_option maxHeartbeats 800000 in
/-- **Bulk labels.** -/
theorem old_label_B : ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (x : TorusSite (m * 𝒟.L)) (X : LatSub (m * 𝒟.L)) (s : Fin (m * 𝒟.L)), BulkShape 𝒟.R X.1 s →
      IsShort (m * 𝒟.L) 𝒟.R s →
      C8Bound M 𝒟.T (fun Y => (torusSiteDist m (blockOfFine m 𝒟.L x) Y : ℝ)) 𝒟.t'
        {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.supp m (.oldB x X s)) V} (𝒟.phi m (4 * 𝒟.t') {.oldB x X s})
        (𝒟.oldCost C k s * 𝒟.N.errB (X.1, (s : ℕ))) := by
  obtain ⟨c₂, hc2, hc21, hch⟩ := old_chord M hM T hT ch K d0 σ (κ := 1 / 2) (by norm_num)
  obtain ⟨c₃, Cd, hc3, hc31, hCd, hdir⟩ := old_direct M hM T hT ch K d0 σ
  obtain ⟨c₄, Cs, hc4, hc41, hCs, hsh⟩ := old_short M hM T hT ch K d0 σ
  obtain ⟨Ce, ρe, hCe, hρe, hexp⟩ := old_exp_sm
  set c₁ : ℝ := min c₂ (min c₃ c₄) with hc₁
  have hc10 : 0 < c₁ := lt_min hc2 (lt_min hc3 hc4)
  have hc12 : c₁ ≤ c₂ := min_le_left _ _
  have hc13 : c₁ ≤ c₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hc14 : c₁ ≤ c₄ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨Ce * (Cs + Cd) + 1, 65, le_add_of_nonneg_left (by positivity), ?_⟩
  have hF0 := old_facts M hM T ch K d0 σ 67 (fun L _ => oldLabelA M.dim Cd Cs Ce ρe c₁ L) (fun _ _ => 1)
    (fun _ _ _ => one_pos) (fun _ => 0)
  refine ((hF0.and (env_old M hM T hT ch K hd0 hd0_lt hσ)).and (hch.and (hdir.and hsh))).mono ?_
  rintro 𝒟 ⟨⟨hF, henv⟩, hch, hdir, hsh⟩ m _ hm x X s hshape hshort
  obtain ⟨-, -, -, hLB, -⟩ := henv m hm
  have hTeq : 𝒟.T = T := hF.nums.T_eq
  have hL := hF.nums.six_le
  have hL1 : (1 : ℝ) ≤ 𝒟.L := by exact_mod_cast (by omega : 1 ≤ 𝒟.L)
  set A : ℝ := max 1 (oldLabelA M.dim Cd Cs Ce ρe c₁ 𝒟.L) with hAdef
  have hKv : 0 ≤ (holePrecLowerConst 𝒟.L / 2)⁻¹ := inv_nonneg.mpr (half_pos (holePrecLowerConst_pos hL)).le
  have hAle : oldLabelA M.dim Cd Cs Ce ρe c₁ 𝒟.L ≤ A := le_max_right _ _
  unfold oldLabelA at hAle
  set Kv : ℝ := (holePrecLowerConst 𝒟.L / 2)⁻¹ with hKvdef
  have p1 : (0 : ℝ) ≤ 4 ^ 64 := by positivity
  have p2 : (0 : ℝ) ≤ 18 ^ 8 := by positivity
  have p3 : 0 ≤ (2 * Cs + Cd * ((Nat.factorial 64 : ℝ) * Real.exp 1)) / ρe := by positivity
  have p4 : 0 ≤ (Ce * (Cs + Cd) + 1 / c₁) * (1 + 289 * ((M.dim : ℝ) * Kv)) * (𝒟.L : ℝ) ^ 3 := by positivity
  set R : ℝ := (𝒟.R : ℝ) with hRdef
  have hAR : A ≤ R := hF.nums.A_le_R
  have hAR' : A ≤ (𝒟.R' : ℝ) := hF.nums.A_le_R'
  have hA1 : 1 ≤ A := le_max_left _ _
  have hR1 : 1 ≤ R := by linarith
  have ht := hF.nums.t_pos
  have ht' := hF.nums.t'_pos
  have hp := hF.nums.p_pos
  have hRt : 0 < (𝒟.R : ℝ) * 𝒟.t := by positivity
  have hs0 : (0 : ℝ) ≤ ((s : ℕ) : ℝ) := Nat.cast_nonneg _
  set N : ℝ := 𝒟.N.errB (X.1, (s : ℕ)) with hN
  have hN0 : 0 ≤ N := hF.norms.errB_nonneg _
  have hreg := hF.inClass.err_reg
  have hf : C8Bound M 𝒟.T latNorm 𝒟.t {q | SmallOn M (4 * 𝒟.t) X.1 q} (𝒟.S.err.bulk X.1 s) N :=
    hF.norms.errB_bound X.1 s
  have hloc := hreg.bulk_local X.1 s
  have hNcap : Real.exp (classExponent * ((s : ℕ) : ℝ)) * N ≤ errCap 𝒟.H := by
    have := hF.norms.errB_sum {(X.1, (s : ℕ))}
    simpa using this
  have hcapA := old_errCap_le hF.hits (by linarith : 0 < A) hAR'
  have hN64 := old_load_pow (s : ℕ) hN0 hNcap
  obtain ⟨hs1, hX0, hconn, hrec⟩ := hshape
  set U : Finset (TorusSite (m * 𝒟.L)) := X.1.image fun z => x + projTorus (m * 𝒟.L) z with hU
  have hUrec : TorusRecord (m * 𝒟.L) 𝒟.R U s := hrec.image_torus x
  have hxU : x ∈ U := GasData.hit_origin_mem x hX0
  have hraw : ∀ z ∈ X.1, blockOfFine m 𝒟.L (x + projTorus (m * 𝒟.L) z) ∈ 𝒟.raw m (.oldB x X s) := fun z hz =>
    Finset.mem_image.2 ⟨z, hz, rfl⟩
  have hrawU : 𝒟.raw m (.oldB x X s) = U.image (blockOfFine m 𝒟.L) := by rw [hU, Finset.image_image]; rfl
  have hcover := hit_record_cover (m := m) (by have := hF.hits.L_ge; omega) hF.hits.R'_ge hF.hits.R'_le hF.hits.R_le hUrec
  have hR'R : (𝒟.R' : ℝ) ≤ R := Nat.cast_le.mpr hF.nums.R'_le
  have hbd : ∀ Y ∈ 𝒟.supp m (.oldB x X s), (1 + (torusSiteDist m (blockOfFine m 𝒟.L x) Y : ℝ)) ^ 8 ≤
      (3 * R * (1 + ((s : ℕ) : ℝ))) ^ 8 := fun Y hY => by
    have h1 := (GasData.hit_mem_supp m).1 hY
    rw [hrawU] at h1
    have h2 := (hcover.2 x hxU Y h1).2
    have h3 : (torusSiteDist m (blockOfFine m 𝒟.L x) Y : ℝ) ≤ 𝒟.R' * (((s : ℕ) : ℝ) + 2) := by exact_mod_cast h2
    exact pow_le_pow_left₀ (by positivity) (old_supp_num hs0 hR1 hR'R h3) 8
  have hUcard : ((U.card : ℕ) : ℝ) ≤ (1 + ((s : ℕ) : ℝ)) * (289 * R ^ 2) := by
    have h1 := hUrec.card_le
    have h2 : ((U.card : ℕ) : ℝ) ≤ ((s : ℕ) : ℝ) * (16 * R + 1) ^ 2 := by
      rw [hRdef]; exact_mod_cast h1
    have h3 : (16 * R + 1) ^ 2 ≤ 289 * R ^ 2 := by
      calc (16 * R + 1) ^ 2 ≤ (17 * R) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = _ := by ring
    calc _ ≤ ((s : ℕ) : ℝ) * (289 * R ^ 2) := h2.trans (mul_le_mul_of_nonneg_left h3 hs0)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  set lead : ℝ := if 200 * (s : ℕ) ≤ 𝒟.L then ((𝒟.L : ℝ) ^ 3)⁻¹ else 1 with hlead
  have hL3 : 0 < ((𝒟.L : ℝ) ^ 3)⁻¹ := by positivity
  have hL3le : ((𝒟.L : ℝ) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have hlead0 : ((𝒟.L : ℝ) ^ 3)⁻¹ ≤ lead := by rw [hlead]; split_ifs; exacts [le_rfl, hL3le]
  have h1s : (1 : ℝ) ≤ 1 + ((s : ℕ) : ℝ) := by linarith
  set Kg : ℝ := Ce * ((Cs + Cd) * (lead * ((1 + ((s : ℕ) : ℝ)) ^ 64 * N))) with hKg
  set Kz : ℝ := Ce * (Cs * N) with hKz
  set Kc : ℝ := R ^ (𝒟.D + 65) * ((1 + ((s : ℕ) : ℝ)) ^ (𝒟.D + 64) * N) with hKc
  have hlead00 : 0 ≤ lead := hL3.le.trans hlead0
  have hM64 : N ≤ (1 + ((s : ℕ) : ℝ)) ^ 64 * N := le_mul_of_one_le_left hN0 (one_le_pow₀ h1s)
  -- size of the exponent
  have hsmallE : 2 * (Cs * N) ≤ ρe ∧ Cd * ((1 + ((s : ℕ) : ℝ)) ^ 64 * N) ≤ ρe := by
    have h1 : (2 * Cs + Cd * ((Nat.factorial 64 : ℝ) * Real.exp 1)) / ρe ≤ A := by linarith
    rw [div_le_iff₀ hρe] at h1
    have h2 : (2 * Cs + Cd * ((Nat.factorial 64 : ℝ) * Real.exp 1)) * A⁻¹ ≤ ρe := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
    have h3 : N ≤ A⁻¹ := by
      have h4 : 1 ≤ Real.exp (classExponent * ((s : ℕ) : ℝ)) :=
        Real.one_le_exp (mul_nonneg (by unfold classExponent; norm_num) hs0)
      exact (le_mul_of_one_le_left hN0 h4).trans (hNcap.trans hcapA)
    have h5 : 0 ≤ Cd * ((Nat.factorial 64 : ℝ) * Real.exp 1) * A⁻¹ := by positivity
    have h6 : 0 ≤ 2 * Cs * A⁻¹ := by positivity
    constructor
    · calc 2 * (Cs * N) ≤ 2 * (Cs * A⁻¹) := by gcongr
        _ ≤ ρe := by linarith
    · calc Cd * ((1 + ((s : ℕ) : ℝ)) ^ 64 * N) ≤ Cd * ((Nat.factorial 64 : ℝ) * Real.exp 1 * A⁻¹) := by
            refine mul_le_mul_of_nonneg_left (hN64.trans ?_) (by linarith)
            exact mul_le_mul_of_nonneg_left hcapA (by positivity)
        _ ≤ ρe := by linarith
  have hcore := GasData.old_core (𝒟 := 𝒟) (m := m) (by rw [hTeq]; exact hT) ht' hp (α := .oldB x X s) trivial (hLB x X s)
    (blockOfFine m 𝒟.L x) U (c₁ := c₁) (b := (3 * R * (1 + ((s : ℕ) : ℝ))) ^ 8) (Kc := Kc) (Kg := Kg) (Kz := Kz)
    (Kv := Kv) hc10 (by positivity) (by positivity) (by positivity) hKv
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) h1s)) hbd ?_
    (fun y => (le_abs_self _).trans (𝒟.abs_winCov_le m hL hF.nums.hist hF.nums.prec ∅ y y)) ?_
  · refine hcore.weaken (fun _ h => h) ?_
    have hE : Kz + Kc / c₁ ≤ (Ce * (Cs + Cd) + 1 / c₁) * Kc := by
      have h1 : N ≤ Kc := by
        rw [hKc]
        have h2 : (1 : ℝ) ≤ R ^ (𝒟.D + 65) := one_le_pow₀ hR1
        have h3 : (1 : ℝ) ≤ (1 + ((s : ℕ) : ℝ)) ^ (𝒟.D + 64) := one_le_pow₀ h1s
        calc N ≤ (1 + ((s : ℕ) : ℝ)) ^ (𝒟.D + 64) * N := le_mul_of_one_le_left hN0 h3
          _ ≤ _ := le_mul_of_one_le_left (by positivity) h2
      have hKc0 : 0 ≤ Kc := hN0.trans h1
      rw [add_mul, one_div, hKz, div_eq_inv_mul]
      refine add_le_add ?_ le_rfl
      calc Ce * (Cs * N) ≤ Ce * ((Cs + Cd) * Kc) := by gcongr; linarith
        _ = _ := by ring
    have hnum := old_final_num (p := 𝒟.p) (R := R) (A := A) (Kv := Kv) (d := M.dim) (L := 𝒟.L)
      (Q := Ce * (Cs + Cd) + 1 / c₁) (s := ((s : ℕ) : ℝ)) (E := Kz + Kc / c₁) (Y := U.card)
      (W := (1 + ((s : ℕ) : ℝ)) ^ (𝒟.D + 64) * N) (D := 𝒟.D) hR1 hL1 hs0 hKv (Nat.cast_nonneg _) (by positivity)
      (by positivity) hF.p_ge (by linarith) (by linarith) (Nat.cast_nonneg _) hUcard hE (by positivity)
    rw [show (1 + ((s : ℕ) : ℝ)) * ((1 + ((s : ℕ) : ℝ)) ^ (𝒟.D + 64) * N) =
      (1 + ((s : ℕ) : ℝ)) ^ (𝒟.D + 65) * N by ring] at hnum
    have hpow : (1 + ((s : ℕ) : ℝ)) ^ 64 * N ≤ (1 + ((s : ℕ) : ℝ)) ^ (𝒟.D + 65) * N :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1s (by omega)) hN0
    unfold GasData.oldCost
    rw [← hlead]
    set P : ℝ := (1 + ((s : ℕ) : ℝ)) ^ (𝒟.D + 65) * N with hP
    have hP0 : 0 ≤ P := by positivity
    calc _ ≤ Ce * ((Cs + Cd) * (lead * P)) + ((𝒟.L : ℝ) ^ 3)⁻¹ * P := by
          refine add_le_add ?_ hnum
          rw [hKg]; gcongr
      _ ≤ Ce * ((Cs + Cd) * (lead * P)) + lead * P := by gcongr
      _ = _ := by rw [hP]; ring
  · -- the envelope
    change ((3 * R * (1 + ((s : ℕ) : ℝ))) ^ 8) ^ 8 * (R ^ 𝒟.D * (1 + ((s : ℕ) : ℝ)) ^ 𝒟.D * N / 2) ≤ Kc
    have h3 : (3 : ℝ) ^ 64 ≤ R := by
      have : (3 : ℝ) ^ 64 ≤ 4 ^ 64 := pow_le_pow_left₀ (by norm_num) (by norm_num) 64
      linarith
    calc _ = 3 ^ 64 * (R ^ 64 * R ^ 𝒟.D * ((1 + ((s : ℕ) : ℝ)) ^ (𝒟.D + 64) * N)) / 2 := by ring
      _ ≤ R * (R ^ 64 * R ^ 𝒟.D * ((1 + ((s : ℕ) : ℝ)) ^ (𝒟.D + 64) * N)) / 1 := by
          refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h3 (by positivity)) one_pos (by norm_num)
      _ = Kc := by rw [hKc]; ring
  · -- the guard
    intro V hV r hr v hv u tag Z hZ
    set ζ : ℝ := (1 + oldSq U Z) / 𝒟.p with hζ
    have hζp : ζ * 𝒟.p = 1 + oldSq U Z := by rw [hζ]; field_simp
    have hζc : ζ ≤ c₁ := by rw [hζ, div_le_iff₀ hp]; exact hZ
    have hsq0 : 0 ≤ oldSq U Z := Finset.sum_nonneg fun y _ => sq_nonneg _
    have hζ0 : 0 ≤ ζ := by rw [hζ]; positivity
    have hZy : ∀ y ∈ U, ‖oldZ Z y‖ ≤ ζ * 𝒟.p := fun y hy => by rw [hζp]; exact 𝒟.old_norm_sq m Z hy
    have hZz : ∀ z ∈ X.1, ‖oldZ Z (x + projTorus (m * 𝒟.L) z)‖ ≤ ζ * 𝒟.p := fun z hz =>
      hZy _ (Finset.mem_image_of_mem _ hz)
    have hZc : ∀ {c : ℝ}, c₁ ≤ c → ∀ y ∈ U, ‖oldZ Z y‖ ≤ c * 𝒟.p := fun {c} hc y hy =>
      (hZy y hy).trans (mul_le_mul_of_nonneg_right (hζc.trans hc) hp.le)
    have hball : ∀ {V'}, V' ∈ {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.supp m (.oldB x X s)) V} → ∀ y ∈ U,
        𝒟.OldBall m V' (blockOfFine m 𝒟.L y) := fun {V'} hV' y hy =>
      𝒟.old_supp_ball m (α := .oldB x X s) (by rw [hrawU]; exact Finset.mem_image_of_mem _ hy) hV'
    -- the letter without cutoffs, near the base point
    have hev : (fun θ : Fin r → ℝ => 𝒟.atomVal m (4 * 𝒟.t') ∅ (moveCfg M 𝒟.T v θ V) u tag Z (.oldB x X s)) =ᶠ[𝓝 0]
        fun θ => Real.exp (-𝒟.S.err.bulk X.1 s (anchoredCfg (𝒟.spins m ∅ (moveCfg M 𝒟.T v θ V) u Z) x)) - 1 := by
      filter_upwards [GasData.hit_dom_open (𝒟.supp m (.oldB x X s)) r v V hV] with θ hθ
      refine 𝒟.old_letter_B m ht hRt _ u tag Z x X s hshort (fun y hy => ?_) fun e h1 h2 => ?_
      · refine ((hch m hm _ y (hball hθ y hy) u Z (hZc hc12 y hy)).1).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
        linarith
      · have h3 := (hch m hm _ _ (hball hθ _ (Finset.mem_image_of_mem _ h1)) u Z
          (hZc hc12 _ (Finset.mem_image_of_mem _ h1))).2 (x + projTorus (m * 𝒟.L) (latBondTip e)) (by
            refine (torusSiteDist_proj_le x _ _).trans ?_
            rw [← latDistNat_le_iff]
            unfold latBondTip; split_ifs <;> simp) (hZc hc12 _ (Finset.mem_image_of_mem _ h2))
        unfold latBondChord anchoredCfg
        linarith
    refine OldSm.congr ?_ hev
    by_cases hcase : 200 * (s : ℕ) ≤ 𝒟.L
    · have h1 := hsh m hm x X.1 s ⟨hs1, hX0, hconn, hrec⟩ hcase (𝒟.S.err.bulk X.1 s) N hf hloc (hreg.bulk_spin X.1 s)
        (hF.inClass.err_normalized X.1 s).1 (hF.inClass.err_normalized X.1 s).2 V (hball hV x hxU) r hr v hv u Z ζ
        (hζc.trans hc14) hZz
      have hle : lead = ((𝒟.L : ℝ) ^ 3)⁻¹ := by rw [hlead, ite_eq_left hcase]
      have h2 : Cs * N * (((𝒟.L : ℝ) ^ 3)⁻¹ + ζ) ≤ ρe := by
        refine le_trans ?_ hsmallE.1
        have : ((𝒟.L : ℝ) ^ 3)⁻¹ + ζ ≤ 2 := by linarith
        calc Cs * N * (((𝒟.L : ℝ) ^ 3)⁻¹ + ζ) ≤ Cs * N * 2 := by gcongr
          _ = _ := by ring
      refine (hexp _ 0 _ (by positivity) h2 h1).mono ?_
      rw [hKg, hKz, hle]
      calc Ce * (Cs * N * (((𝒟.L : ℝ) ^ 3)⁻¹ + ζ)) = Ce * (Cs * (((𝒟.L : ℝ) ^ 3)⁻¹ * N)) + Ce * (Cs * N) * ζ := by ring
        _ ≤ Ce * ((Cs + Cd) * (((𝒟.L : ℝ) ^ 3)⁻¹ * ((1 + ((s : ℕ) : ℝ)) ^ 64 * N))) + Ce * (Cs * N) * ζ := by
            gcongr; linarith
    · have h1 := hdir m hm latNorm (fun z => x + projTorus (m * 𝒟.L) z) X.1 (blockOfFine m 𝒟.L x)
        ((1 + ((s : ℕ) : ℝ)) ^ 8) (one_le_pow₀ h1s) (fun z hz => ?_)
        {q | SmallOn M (4 * 𝒟.t) X.1 q} (𝒟.S.err.bulk X.1 s) N (fun q hq e h1 h2 => ?_) hf hloc V
        (fun z hz => hball hV _ (Finset.mem_image_of_mem _ hz)) r hr v hv u Z
        fun z hz => hZc hc13 _ (Finset.mem_image_of_mem _ hz)
      · have hle : lead = 1 := by rw [hlead, ite_eq_right hcase]
        have h2 : ((1 + ((s : ℕ) : ℝ)) ^ 8) ^ 8 * (Cd * N) = Cd * ((1 + ((s : ℕ) : ℝ)) ^ 64 * N) := by ring
        rw [h2] at h1
        refine (hexp _ 0 _ (by positivity) hsmallE.2 h1).mono ?_
        rw [hKg, hle, one_mul]
        have h3 : 0 ≤ Kz * ζ := by positivity
        have h4 : Ce * (Cd * ((1 + ((s : ℕ) : ℝ)) ^ 64 * N)) ≤ Ce * ((Cs + Cd) * ((1 + ((s : ℕ) : ℝ)) ^ 64 * N)) := by
          gcongr; linarith
        linarith
      · have hln : 0 ≤ latNorm z := by unfold latNorm; positivity
        have h2 := hrec.dist_le hz hX0
        have h3 : latNorm z ≤ 16 * R * ((s : ℕ) : ℝ) := by
          have h4 : ((|z.1| + |z.2| : ℤ) : ℝ) ≤ ((16 * 𝒟.R * (s : ℕ) : ℕ) : ℝ) := by
            have h5 : |z.1| + |z.2| ≤ ((16 * 𝒟.R * (s : ℕ) : ℕ) : ℤ) := by simpa using h2
            exact_mod_cast h5
          push_cast at h4
          unfold latNorm; push_cast; exact h4
        refine ⟨hln, ?_, ?_⟩
        · have h4 := torusSiteDist_proj_le (n := m * 𝒟.L) x (0, 0) z
          have hx00 : x + projTorus (m * 𝒟.L) (0, 0) = x := by ext <;> simp [projTorus]
          rw [hx00] at h4
          have h5 := spin_block_dist (m := m) (L := 𝒟.L) _ _ _ h4
          have h6 : ((latDistNat (0, 0) z : ℕ) : ℝ) = latNorm z := by
            have h7 := latDistNat_cast (0, 0) z
            have h8 : (((latDistNat (0, 0) z : ℕ) : ℤ) : ℝ) = ((|(0 : ℤ) - z.1| + |(0 : ℤ) - z.2| : ℤ) : ℝ) := by rw [h7]
            rw [zero_sub, zero_sub, abs_neg, abs_neg] at h8
            unfold latNorm; exact_mod_cast h8
          have h9 : (torusSiteDist m (blockOfFine m 𝒟.L x) (blockOfFine m 𝒟.L (x + projTorus (m * 𝒟.L) z)) : ℝ) ≤
              ((latDistNat (0, 0) z : ℕ) : ℝ) := by exact_mod_cast h5
          linarith
        · have h4 : 2 + latNorm z + 𝒟.R' ≤ 18 * R * (1 + ((s : ℕ) : ℝ)) := old_dist_num hs0 hR1 hR'R h3
          have h5 : (18 : ℝ) ^ 8 ≤ R := by linarith
          calc (2 + latNorm z + (𝒟.R' : ℝ)) ^ 8 ≤ (18 * R * (1 + ((s : ℕ) : ℝ))) ^ 8 :=
                pow_le_pow_left₀ (by positivity) h4 8
            _ = 18 ^ 8 * (R ^ 8 * (1 + ((s : ℕ) : ℝ)) ^ 8) := by ring
            _ ≤ R * (R ^ 8 * (1 + ((s : ℕ) : ℝ)) ^ 8) := mul_le_mul_of_nonneg_right h5 (by positivity)
            _ = _ := by ring
      · refine hq e.1 h1 (latBondTip e) h2 ((torusSiteDist_proj_le x _ _).trans ?_)
        rw [← latDistNat_le_iff]
        unfold latBondTip; split_ifs <;> simp

end PCMMassGap
