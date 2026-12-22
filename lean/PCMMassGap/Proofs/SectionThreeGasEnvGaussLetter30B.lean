-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvGaussDet30B
public import PCMMassGap.Proofs.SectionThreeGasEnvGaussGrad30B
import Mathlib

/-!
# Section 3, the gas of one step: the three nonlocal Gaussian letters at fixed scales

`v1.tex` lines 1099-1110. `envqNum` collects the inequalities between the scales. Under them each of the letters
`quad`, `det` and `lin` satisfies `GasData.LetterBound`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- Inequalities between the scales for the three letters: `ε = exp (-c R)` against the powers of `tiny`. -/
structure envqNum (K ε : ℝ) : Prop where
  one_le_K : 1 ≤ K
  eps_pos : 0 < ε
  one_le_p : 1 ≤ 𝒟.p
  one_le_R : 1 ≤ 𝒟.R
  tiny_le : 𝒟.tiny 1 ≤ 1 / 4
  small : envqK * (8 * (M.dim + 1)) * (20 * 𝒟.p * 𝒟.R) ^ 8 * (1 + Real.sqrt 𝒟.b) * 𝒟.R ^ 6 * K * ε ≤ 𝒟.tiny 1 ^ 44

/-! ### 1. Supports and scales -/

lemma envq_tiny_pos (s : ℕ) : 0 < 𝒟.tiny s := Real.exp_pos _

lemma envq_tiny_pow (n : ℕ) : 𝒟.tiny n = 𝒟.tiny 1 ^ n := by
  unfold tiny
  rw [← Real.exp_nat_mul]
  congr 1; push_cast; ring

lemma envq_raw_supp {α : Atom m 𝒟.L} {Y : TorusSite m} (h : Y ∈ 𝒟.raw m α) : Y ∈ 𝒟.supp m α :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Y, h, by rw [torusSiteDist_self]; exact Nat.zero_le _⟩

lemma envq_field_nonneg (α : Atom m 𝒟.L) (Z : Field M m 𝒟.L) : 0 ≤ 𝒟.fieldSq m α Z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The field on sites above the support. -/
lemma envq_field_ge {α : Atom m 𝒟.L} {J : Finset (TorusSite (m * 𝒟.L))}
    (hJ : ∀ x ∈ J, blockOfFine m 𝒟.L x ∈ 𝒟.supp m α) (Z : Field M m 𝒟.L) :
    ∑ x ∈ J, ∑ a, Z (x, a) ^ 2 ≤ 𝒟.fieldSq m α Z :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ x hx⟩)
    fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Coefficients that are allowed in front of `K ε`. -/
lemma envq_num_use {K ε : ℝ} (hn : 𝒟.envqNum K ε) {Q c₀ : ℝ} (hQ0 : 0 ≤ Q) (hQ : Q ≤ 20 * 𝒟.p * 𝒟.R) (hc0 : 0 ≤ c₀)
    (hc : c₀ ≤ 8 * (M.dim + 1) * ((1 + Real.sqrt 𝒟.b) * 𝒟.R ^ 6)) :
    envqK * Q ^ 8 * (c₀ * K * ε) ≤ 𝒟.tiny 1 ^ 44 := by
  have hK := hn.one_le_K
  have hε := hn.eps_pos
  have hKK : 0 ≤ envqK := by linarith [envq_K_ge]
  have hQ8 : Q ^ 8 ≤ (20 * 𝒟.p * 𝒟.R) ^ 8 := pow_le_pow_left₀ hQ0 hQ 8
  refine le_trans ?_ hn.small
  calc envqK * Q ^ 8 * (c₀ * K * ε)
      ≤ envqK * (20 * 𝒟.p * 𝒟.R) ^ 8 * ((8 * (M.dim + 1) * ((1 + Real.sqrt 𝒟.b) * 𝒟.R ^ 6)) * K * ε) := by gcongr
    _ = _ := by ring

/-- The two closing estimates of a letter with envelope and growth `T`. -/
lemma envq_close_size {α : Atom m 𝒟.L} {η T s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hmaj : 𝒟.maj m α = T)
    (hgr : 𝒟.growth m α = T) (hη : envqK * η ≤ T ^ 10) (Z : Field M m 𝒟.L)
    (hs : |s| ≤ η * (1 + 𝒟.fieldSq m α Z)) :
    |Real.exp s - 1| ≤ 𝒟.maj m α / 2 * Real.exp (𝒟.growth m α * 𝒟.fieldSq m α Z) := by
  rw [hmaj, hgr]
  exact envq_letter_size hT hT1 (𝒟.envq_field_nonneg m α Z) hs hη

lemma envq_close_jet {α : Atom m 𝒟.L} {η T Q B : ℝ} (hη0 : 0 < η) (hT : 0 < T) (hT1 : T ≤ 1)
    (hmaj : 𝒟.maj m α = T) (hgr : 𝒟.growth m α = T) (hQ : 1 ≤ Q) (hB : 1 ≤ B)
    (hη : envqK * Q ^ 8 * η ≤ T ^ 10) (Z : Field M m 𝒟.L) {r : ℕ} {h : (Fin r → ℝ) → ℝ}
    (hh : envqJet h (η * (1 + 𝒟.fieldSq m α Z)) (Q * B)) :
    ContDiffAt ℝ 8 (fun θ => Real.exp (h θ) - 1) 0 ∧ (r ≤ 8 →
      |iteratedFDeriv ℝ r (fun θ => Real.exp (h θ) - 1) 0 (fun i => Pi.single i 1)| ≤
        B ^ 8 * (𝒟.maj m α / 2) * Real.exp (𝒟.growth m α * 𝒟.fieldSq m α Z)) := by
  have hF := 𝒟.envq_field_nonneg m α Z
  have hη1 : η ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Q ^ 8 := one_le_pow₀ hQ
    have h2 : 1 ≤ envqK * Q ^ 8 := by nlinarith [envq_K_ge]
    exact (le_mul_of_one_le_left hη0.le h2).trans (hη.trans (pow_le_one₀ hT.le hT1))
  obtain ⟨h1, h2⟩ := envq_jet_letter hh hη0 hη1 (by linarith) (one_le_mul_of_one_le_of_one_le hQ hB)
  refine ⟨h1, fun hr => (h2 hr).trans ?_⟩
  rw [hmaj, hgr]
  exact envq_letter_close hη0.le hT hT1 hF hQ hB hη hr

omit [NeZero m] in
/-- A coordinate of the moved field. -/
lemma envq_field_jet (hp : 1 ≤ 𝒟.p) {B : ℝ} (hB : 1 ≤ B) {r : ℕ} (z : Fin r → Field M m 𝒟.L) (Z : Field M m 𝒟.L)
    (x : TorusSite (m * 𝒟.L)) (a : Fin M.dim) (hz : ∀ i, ∑ a, z i (x, a) ^ 2 ≤ (𝒟.p * B) ^ 2) :
    envqJet (fun θ : Fin r → ℝ => (Z + ∑ i, θ i • z i) (x, a)) (1 + |Z (x, a)|) (8 * 𝒟.p * B) := by
  have h1 : 1 ≤ 𝒟.p * B := one_le_mul_of_one_le_of_one_le hp hB
  refine envq_jet_congr (envq_jet_affine (Z (x, a)) (fun k => z k (x, a)) (s := 𝒟.p * B) (fun k => ?_)
    (by linarith) (by linarith)) (funext fun θ => ?_)
  · exact abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun a => z k (x, a) ^ 2) (fun a _ => sq_nonneg _)
      (Finset.mem_univ a)).trans (hz k)) (by linarith)
  · simp

/-! ### 2. The quadratic letter -/

/-- The weight per site: `w = tiny ^ (-11)`. -/
lemma envq_weight {K ε : ℝ} (hn : 𝒟.envqNum K ε) :
    1 ≤ (𝒟.tiny 1 ^ 11)⁻¹ ∧ ((𝒟.tiny 1 ^ 11)⁻¹) ^ 2 * ε ≤ 1 / 2 := by
  have hτ := 𝒟.envq_tiny_pos 1
  have hτ1 : 𝒟.tiny 1 ≤ 1 := hn.tiny_le.trans (by norm_num)
  refine ⟨(one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hτ.le hτ1), ?_⟩
  have h1 := 𝒟.envq_num_use hn (Q := 1) (c₀ := 1) zero_le_one (by
      have h2 : (1 : ℝ) ≤ 𝒟.R := by exact_mod_cast hn.one_le_R
      nlinarith [hn.one_le_p, one_le_mul_of_one_le_of_one_le hn.one_le_p h2]) zero_le_one (by
      have h2 : (1 : ℝ) ≤ (𝒟.R : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hn.one_le_R)
      have h3 : (1 : ℝ) ≤ (1 + Real.sqrt 𝒟.b) * 𝒟.R ^ 6 :=
        one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg 𝒟.b]) h2
      have h4 : (0 : ℝ) ≤ M.dim := Nat.cast_nonneg _
      nlinarith)
  rw [one_pow, mul_one, one_mul] at h1
  have h2 : 20 * ε ≤ 𝒟.tiny 1 ^ 44 := by
    refine le_trans ?_ h1
    exact mul_le_mul envq_K_ge (le_mul_of_one_le_left hn.eps_pos.le hn.one_le_K) hn.eps_pos.le
      (by linarith [envq_K_ge])
  have h3 : 𝒟.tiny 1 ^ 44 ≤ 𝒟.tiny 1 ^ 22 := pow_le_pow_of_le_one hτ.le hτ1 (by norm_num)
  rw [← inv_pow, ← pow_mul, inv_pow, inv_mul_le_iff₀ (by positivity)]
  have h4 : 0 < 𝒟.tiny 1 ^ 22 := by positivity
  norm_num
  linarith

/-- Size of the pieces with `n` sites, before the volume factors. -/
noncomputable def envqEta (K ε : ℝ) (n : ℕ) : ℝ :=
  2 * ((𝒟.tiny 1 ^ 11)⁻¹) ^ 4 * ε * K * (((𝒟.tiny 1 ^ 11)⁻¹) ^ n)⁻¹

lemma envq_eta_pos {K ε : ℝ} (hn : 𝒟.envqNum K ε) (n : ℕ) : 0 < 𝒟.envqEta K ε n := by
  have hτ := 𝒟.envq_tiny_pos 1
  have hK : 0 < K := by linarith [hn.one_le_K]
  have hε := hn.eps_pos
  unfold envqEta; positivity

/-- The volume factors are paid. -/
lemma envq_eta_le {K ε : ℝ} (hn : 𝒟.envqNum K ε) {Q : ℝ} (hQ0 : 0 ≤ Q) (hQ : Q ≤ 20 * 𝒟.p * 𝒟.R) (n : ℕ) :
    envqK * Q ^ 8 * (𝒟.envqEta K ε n * ((n : ℝ) ^ 2 * (M.dim + 1))) ≤ 𝒟.tiny n ^ 10 := by
  have hτ := 𝒟.envq_tiny_pos 1
  set τ := 𝒟.tiny 1 with hτd
  have hd : (0 : ℝ) ≤ M.dim := Nat.cast_nonneg _
  have hR : (1 : ℝ) ≤ (𝒟.R : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hn.one_le_R)
  have h1 := 𝒟.envq_num_use hn (Q := Q) (c₀ := 2 * (M.dim + 1)) hQ0 hQ (by positivity) (by
    have h3 : (1 : ℝ) ≤ (1 + Real.sqrt 𝒟.b) * 𝒟.R ^ 6 :=
      one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg 𝒟.b]) hR
    nlinarith)
  have hpoly : (n : ℝ) ^ 2 * τ ^ n ≤ 1 := by
    have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have h3 : τ ^ n ≤ (1 / 4) ^ n := pow_le_pow_left₀ hτ.le hn.tiny_le n
    calc (n : ℝ) ^ 2 * τ ^ n ≤ (2 ^ n) ^ 2 * (1 / 4) ^ n := by gcongr
      _ = 1 := by rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]; norm_num
  have hK : 0 < envqK := by linarith [envq_K_ge]
  have hn1 := hn.one_le_K
  have hε := hn.eps_pos
  have e1 : ((τ ^ 11)⁻¹) ^ 4 = (τ ^ 44)⁻¹ := by rw [inv_pow, ← pow_mul]
  have e2 : (((τ ^ 11)⁻¹) ^ n)⁻¹ = τ ^ n * (τ ^ n) ^ 10 := by
    rw [inv_pow, inv_inv, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  rw [𝒟.envq_tiny_pow n]
  unfold envqEta
  rw [← hτd, e1, e2]
  calc envqK * Q ^ 8 * (2 * (τ ^ 44)⁻¹ * ε * K * (τ ^ n * (τ ^ n) ^ 10) * ((n : ℝ) ^ 2 * (M.dim + 1)))
      = (envqK * Q ^ 8 * (2 * (M.dim + 1) * K * ε)) * (τ ^ 44)⁻¹ * ((n : ℝ) ^ 2 * τ ^ n) * (τ ^ n) ^ 10 := by ring
    _ ≤ τ ^ 44 * (τ ^ 44)⁻¹ * 1 * (τ ^ n) ^ 10 := by gcongr
    _ = _ := by rw [mul_inv_cancel₀ (by positivity)]; ring

/-- The matrix of the quadratic letter. -/
lemma envq_quad_piece {K ε : ℝ} (hn : 𝒟.envqNum K ε) {Pt : Finset (Seed m 𝒟.L)} (h : 𝒟.envqMat m Pt K ε)
    (J : Finset (TorusSite (m * 𝒟.L))) (x y : TorusSite (m * 𝒟.L)) :
    |moeb (fun I => 𝒟.ratioMat m Pt I x y) J| ≤ 𝒟.envqEta K ε J.card ∧
      (moeb (fun I => 𝒟.ratioMat m Pt I x y) J ≠ 0 → x ∈ J ∧ y ∈ J ∧ 𝒟.hopConn m J) := by
  have hrsym : ∀ {x y : TorusSite (m * 𝒟.L)}, torusSiteDist (m * 𝒟.L) x y ≤ 2 * 𝒟.R →
      torusSiteDist (m * 𝒟.L) x y ≤ 2 * 𝒟.R ∧ torusSiteDist (m * 𝒟.L) y x ≤ 2 * 𝒟.R := fun hxy =>
    ⟨hxy, by rwa [torusSiteDist_symm]⟩
  obtain ⟨hw, hwε⟩ := 𝒟.envq_weight hn
  obtain ⟨h1, h2⟩ := envq_ratio_piece (fun x y => torusSiteDist (m * 𝒟.L) x y ≤ 2 * 𝒟.R) (𝒟.envqE m Pt)
    (𝒟.quadMat m Pt) hw (by linarith [hn.one_le_K]) h.E_row h.A_row (fun x y hxy => hrsym (h.E_rng x y hxy))
    (fun x y hxy => hrsym (h.A_rng x y hxy)) hwε J x y
  exact ⟨h1, fun hne => ⟨(h2 hne).1, (h2 hne).2.1, ⟨x, (h2 hne).1⟩, (h2 hne).2.2⟩⟩

/-- The quadratic letter reads the sites of `J` only. -/
lemma envq_quadAt_eq {K ε : ℝ} (hn : 𝒟.envqNum K ε) {Pt : Finset (Seed m 𝒟.L)} (h : 𝒟.envqMat m Pt K ε)
    (J : Finset (TorusSite (m * 𝒟.L))) (Z : Field M m 𝒟.L) :
    𝒟.quadAt m Pt Z J = ∑ x ∈ J, ∑ y ∈ J, ∑ a,
      1 / 2 * moeb (fun I => 𝒟.ratioMat m Pt I x y) J * (Z (x, a) * Z (y, a)) := by
  have hx : ∀ x y, moeb (fun I => 𝒟.ratioMat m Pt I x y) J ≠ 0 → x ∈ J ∧ y ∈ J := fun x y hne =>
    ⟨((𝒟.envq_quad_piece m hn h J x y).2 hne).1, ((𝒟.envq_quad_piece m hn h J x y).2 hne).2.1⟩
  unfold quadAt
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ J) (fun x hxJ => ?_) fun x _ => ?_
  · rw [Finset.sum_eq_zero fun y _ => ?_, mul_zero]
    rw [by_contra fun hne => (Finset.mem_sdiff.mp hxJ).2 (hx x y hne).1, zero_mul]
  · rw [Finset.mul_sum]
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ J) (fun y hyJ => ?_) fun y _ => ?_
    · rw [by_contra fun hne => (Finset.mem_sdiff.mp hyJ).2 (hx x y hne).2, zero_mul, mul_zero]
    · rw [← mul_assoc, Finset.mul_sum]

/-- Size and derivatives of the quadratic exponent along a moved field, for every pattern. -/
lemma envq_quad_jet {K ε : ℝ} (hn : 𝒟.envqNum K ε) {Pt : Finset (Seed m 𝒟.L)} (h : 𝒟.envqMat m Pt K ε)
    {J : Finset (TorusSite (m * 𝒟.L))} (hJ : J.Nonempty) {B : ℝ} (hB : 1 ≤ B) {r : ℕ}
    (z : Fin r → Field M m 𝒟.L) (hz : ∀ i, ∀ x ∈ J, ∑ a, z i (x, a) ^ 2 ≤ (𝒟.p * B) ^ 2) (Z : Field M m 𝒟.L) {F : ℝ}
    (hF : ∑ x ∈ J, ∑ a, Z (x, a) ^ 2 ≤ F) :
    envqJet (fun θ : Fin r → ℝ => 𝒟.quadAt m Pt (Z + ∑ i, θ i • z i) J)
      (𝒟.envqEta K ε J.card * ((J.card : ℝ) ^ 2 * (M.dim + 1)) * (1 + F)) (16 * 𝒟.p * B) := by
  have hp := hn.one_le_p
  have hη := 𝒟.envq_eta_pos hn J.card
  set η := 𝒟.envqEta K ε J.card
  have hn1 : (1 : ℝ) ≤ J.card := by exact_mod_cast hJ.card_pos
  have hF0 : 0 ≤ F := (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hF
  have hd : (0 : ℝ) ≤ M.dim := Nat.cast_nonneg _
  have hterm : ∀ x ∈ J, ∀ y ∈ J, ∀ a ∈ (Finset.univ : Finset (Fin M.dim)),
      envqJet (fun θ : Fin r → ℝ => 1 / 2 * moeb (fun I => 𝒟.ratioMat m Pt I x y) J *
        ((Z + ∑ i, θ i • z i) (x, a) * (Z + ∑ i, θ i • z i) (y, a)))
        (1 / 2 * η * (2 + Z (x, a) ^ 2 + Z (y, a) ^ 2)) (16 * 𝒟.p * B) := by
    intro x hx y hy a _
    have h1 := 𝒟.envq_field_jet m hp hB z Z x a fun i => hz i x hx
    have h2 := 𝒟.envq_field_jet m hp hB z Z y a fun i => hz i y hy
    have h3 := envq_jet_const_mul (envq_jet_mul h1 h2 (by positivity) (by positivity))
      (1 / 2 * moeb (fun I => 𝒟.ratioMat m Pt I x y) J)
    refine envq_jet_mono h3 (by positivity) ?_ (by positivity) (le_of_eq (by ring))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h4 : (1 + |Z (x, a)|) * (1 + |Z (y, a)|) ≤ 2 + Z (x, a) ^ 2 + Z (y, a) ^ 2 := by
      nlinarith [sq_nonneg (|Z (x, a)| - |Z (y, a)|), sq_nonneg (|Z (x, a)| - 1), sq_nonneg (|Z (y, a)| - 1),
        sq_abs (Z (x, a)), sq_abs (Z (y, a))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (𝒟.envq_quad_piece m hn h J x y).1 (by norm_num)) h4
      (by positivity) (by positivity)
  have hsum := envq_jet_sum J fun x hx => envq_jet_sum J fun y hy => envq_jet_sum Finset.univ (hterm x hx y hy)
  refine envq_jet_mono (envq_jet_congr hsum (funext fun θ => 𝒟.envq_quadAt_eq m hn h J _))
    (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun a _ => by positivity) ?_
    (by positivity) le_rfl
  have hval : ∑ x ∈ J, ∑ y ∈ J, ∑ a, 1 / 2 * η * (2 + Z (x, a) ^ 2 + Z (y, a) ^ 2) =
      η * ((J.card : ℝ) ^ 2 * M.dim + J.card * ∑ x ∈ J, ∑ a, Z (x, a) ^ 2) := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hval, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hη.le
  have h5 : (J.card : ℝ) ≤ (J.card : ℝ) ^ 2 := by nlinarith
  calc (J.card : ℝ) ^ 2 * M.dim + J.card * ∑ x ∈ J, ∑ a, Z (x, a) ^ 2
      ≤ (J.card : ℝ) ^ 2 * M.dim + (J.card : ℝ) ^ 2 * F := by gcongr
    _ ≤ (J.card : ℝ) ^ 2 * (M.dim + 1) * (1 + F) := by
        have h6 := mul_nonneg (sq_nonneg (J.card : ℝ)) (mul_nonneg hd hF0)
        nlinarith [sq_nonneg (J.card : ℝ)]

lemma envq_block_supp_quad {J : Finset (TorusSite (m * 𝒟.L))} :
    ∀ x ∈ J, blockOfFine m 𝒟.L x ∈ 𝒟.supp m (.quad J) := fun _ hx =>
  𝒟.envq_raw_supp m (Finset.mem_image_of_mem _ hx)

/-- **The quadratic letter.** -/
theorem envq_quad_letter {K ε : ℝ} (hn : 𝒟.envqNum K ε) (h : ∀ Pt, 𝒟.envqMat m Pt K ε)
    (J : Finset (TorusSite (m * 𝒟.L))) : 𝒟.LetterBound m (.quad J) := by
  have hp := hn.one_le_p
  have hR : (1 : ℝ) ≤ 𝒟.R := by exact_mod_cast hn.one_le_R
  by_cases hJ : 𝒟.hopConn m J
  swap
  · have hzero : ∀ Pt Z, 𝒟.quadAt m Pt Z J = 0 := fun Pt Z => by
      rw [𝒟.envq_quadAt_eq m hn (h Pt)]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_
      rw [by_contra fun hne => hJ ((𝒟.envq_quad_piece m hn (h Pt) J x y).2 hne).2.2]; ring
    have hmaj : 𝒟.maj m (.quad J) = 0 := by simp [maj, hJ]
    have hval : ∀ τ Pt V u tag Z, 𝒟.atomVal m τ Pt V u tag Z (.quad J) = 0 := fun τ Pt V u tag Z => by
      change Real.exp (𝒟.quadAt m Pt Z J) - 1 = 0
      rw [hzero, Real.exp_zero, sub_self]
    refine ⟨fun τ _ Pt _ V _ u tag Z => ?_, fun B hB r v z _ _ V _ u tag Z => ?_⟩
    · rw [hval, hmaj]; simp
    · simp only [hval, hmaj]
      refine ⟨contDiffAt_const, fun _ => ?_⟩
      have h0 : iteratedFDeriv ℝ r (fun _ : Fin r → ℝ => (0 : ℝ)) 0 (fun i => Pi.single i 1) = 0 := by
        rcases r with _ | r
        · simp
        · rw [iteratedFDeriv_succ_const]; rfl
      rw [h0]; simp
  have hcard : 1 ≤ J.card := hJ.1.card_pos
  have hτ := 𝒟.envq_tiny_pos J.card
  have hτ1 : 𝒟.tiny J.card ≤ 1 := by
    rw [𝒟.envq_tiny_pow]; exact pow_le_one₀ (𝒟.envq_tiny_pos 1).le (hn.tiny_le.trans (by norm_num))
  have hmaj : 𝒟.maj m (.quad J) = 𝒟.tiny J.card := by simp [maj, hJ]
  have hgr : 𝒟.growth m (.quad J) = 𝒟.tiny J.card := by
    change 𝒟.tiny (max 1 J.card) = _
    rw [max_eq_right hcard]
  set η := 𝒟.envqEta K ε J.card * ((J.card : ℝ) ^ 2 * (M.dim + 1)) with hηd
  have hη0 : 0 < η := by
    have h1 := 𝒟.envq_eta_pos hn J.card
    have h2 : (0 : ℝ) < J.card := by exact_mod_cast hcard
    positivity
  have hnum : ∀ Q : ℝ, 0 ≤ Q → Q ≤ 20 * 𝒟.p * 𝒟.R → envqK * Q ^ 8 * η ≤ 𝒟.tiny J.card ^ 10 := fun Q h1 h2 =>
    𝒟.envq_eta_le hn h1 h2 J.card
  have hQ : 16 * 𝒟.p ≤ 20 * 𝒟.p * 𝒟.R := by nlinarith
  refine ⟨fun τ _ Pt _ V _ u tag Z => ?_, fun B hB r v z _ hz V _ u tag Z => ?_⟩
  · have h1 := (𝒟.envq_quad_jet m hn (h Pt) hJ.1 le_rfl (fun i : Fin 0 => i.elim0) (fun i => i.elim0) Z
      (𝒟.envq_field_ge m (𝒟.envq_block_supp_quad m) Z)).2 (Nat.zero_le _) 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_eq_abs] at h1
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1
    refine 𝒟.envq_close_size m hτ hτ1 hmaj hgr ?_ Z h1
    have h2 := hnum 1 zero_le_one (by nlinarith)
    rwa [one_pow, mul_one] at h2
  · exact 𝒟.envq_close_jet m hη0 hτ hτ1 hmaj hgr (by linarith) hB (hnum _ (by positivity) hQ) Z
      (𝒟.envq_quad_jet m hn (h ∅) hJ.1 hB z (fun i x hx => hz i x (𝒟.envq_block_supp_quad m x hx)) Z
        (𝒟.envq_field_ge m (𝒟.envq_block_supp_quad m) Z))

/-! ### 3. The determinant letter -/

/-- **The determinant letter.** -/
theorem envq_det_letter {K ε : ℝ} (hn : 𝒟.envqNum K ε) (h : ∀ Pt, 𝒟.envqMat m Pt K ε)
    (J : Finset (TorusSite (m * 𝒟.L))) : 𝒟.LetterBound m (.det J) := by
  have hp := hn.one_le_p
  have hR : (1 : ℝ) ≤ 𝒟.R := by exact_mod_cast hn.one_le_R
  obtain ⟨hw, hwε⟩ := 𝒟.envq_weight hn
  have key := fun Pt => 𝒟.envq_det_piece m (h Pt) hn.eps_pos.le hw hwε J
  have hmaj0 : 0 ≤ 𝒟.maj m (.det J) := by
    change 0 ≤ if 𝒟.hopConn m J then 𝒟.tiny J.card else 0
    split_ifs
    · exact (𝒟.envq_tiny_pos _).le
    · exact le_rfl
  refine ⟨fun τ _ Pt _ V _ u tag Z => ?_, fun B hB r v z _ _ V _ u tag Z => ?_⟩
  · change |Real.exp (𝒟.detAt m Pt J) - 1| ≤ 𝒟.maj m (.det J) / 2 * Real.exp (0 * 𝒟.fieldSq m (.det J) Z)
    rw [zero_mul, Real.exp_zero, mul_one]
    by_cases hJ : 𝒟.hopConn m J
    swap
    · have h1 : 𝒟.detAt m Pt J = 0 := by
        unfold detAt
        rw [by_contra fun hne => hJ ((key Pt).2 hne), by_contra fun hne => hJ ((key ∅).2 hne)]; ring
      rw [h1, Real.exp_zero, sub_self, abs_zero]; linarith
    have hcard : (1 : ℝ) ≤ J.card := by exact_mod_cast hJ.1.card_pos
    have hτ := 𝒟.envq_tiny_pos J.card
    have hτ1 : 𝒟.tiny J.card ≤ 1 := by
      rw [𝒟.envq_tiny_pow]; exact pow_le_one₀ (𝒟.envq_tiny_pos 1).le (hn.tiny_le.trans (by norm_num))
    have hmaj : 𝒟.maj m (.det J) = 𝒟.tiny J.card := by simp [maj, hJ]
    have hη := 𝒟.envq_eta_pos hn J.card
    have hd : (0 : ℝ) ≤ M.dim := Nat.cast_nonneg _
    have h1 : |𝒟.detAt m Pt J| ≤ 𝒟.envqEta K ε J.card * ((J.card : ℝ) ^ 2 * (M.dim + 1)) * (1 + 0) := by
      have h2 : |moeb (𝒟.detRest m Pt) J| ≤ J.card * 𝒟.envqEta K ε J.card := (key Pt).1
      have h3 : |moeb (𝒟.detRest m ∅) J| ≤ J.card * 𝒟.envqEta K ε J.card := (key ∅).1
      unfold detAt
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ M.dim / 2)]
      calc (M.dim : ℝ) / 2 * |moeb (𝒟.detRest m Pt) J - moeb (𝒟.detRest m ∅) J|
          ≤ M.dim / 2 * (J.card * 𝒟.envqEta K ε J.card + J.card * 𝒟.envqEta K ε J.card) := by
            gcongr; exact (abs_sub _ _).trans (add_le_add h2 h3)
        _ = 𝒟.envqEta K ε J.card * (J.card * M.dim) := by ring
        _ ≤ 𝒟.envqEta K ε J.card * ((J.card : ℝ) ^ 2 * (M.dim + 1)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (by linarith) hd (by positivity)) hη.le
            nlinarith
        _ = _ := by ring
    have h2 := 𝒟.envq_eta_le hn (Q := 1) zero_le_one (by nlinarith) J.card
    rw [one_pow, mul_one] at h2
    have h3 := envq_letter_size hτ hτ1 le_rfl h1 h2
    rwa [mul_zero, Real.exp_zero, mul_one, ← hmaj] at h3
  · have hval : (fun θ : Fin r → ℝ => 𝒟.atomVal m (4 * 𝒟.t') ∅ (moveCfg M 𝒟.T v θ V) u tag
        (Z + ∑ i, θ i • z i) (.det J)) = fun _ => 0 := by
      funext θ
      change Real.exp (𝒟.detAt m ∅ J) - 1 = 0
      unfold detAt
      rw [sub_self, mul_zero, Real.exp_zero, sub_self]
    rw [hval]
    refine ⟨contDiffAt_const, fun _ => ?_⟩
    have h0 : iteratedFDeriv ℝ r (fun _ : Fin r → ℝ => (0 : ℝ)) 0 (fun i => Pi.single i 1) = 0 := by
      rcases r with _ | r
      · simp
      · rw [iteratedFDeriv_succ_const]; rfl
    rw [h0, abs_zero]
    positivity

/-! ### 4. The linear letter -/

/-- **The linear letter.** The hypotheses are `envq_grad_size` and `envq_grad_along` at this period. -/
theorem envq_lin_letter {K ε : ℝ} (hn : 𝒟.envqNum K ε) (h : ∀ Pt, 𝒟.envqMat m Pt K ε) (hL : 6 ≤ 𝒟.L)
    (hR : 𝒟.R ≤ 2 * 𝒟.R') (hR' : 1000 ≤ 𝒟.R') (ht : 0 < 𝒟.t) (ht1 : 𝒟.t ≤ 1) (ht' : 0 < 𝒟.t')
    (h1 : ∀ (Pt : Finset (Seed m 𝒟.L)) (z : TorusSite (m * 𝒟.L)) (X : Finset (TorusSite m)),
      (∀ Y, torusSiteDist m (blockOfFine m 𝒟.L z) Y ≤ 𝒟.R' / 8 → Y ∈ X) →
      ∀ V : TorusConfig M m, (∀ e : TorusBond m, bondEnd1 e ∈ X → bondEnd2 e ∈ X →
        (.inr (.inr e) : Seed m 𝒟.L) ∉ Pt → torusBondChord M m V e ≤ 4 * 𝒟.t') →
      ∀ u a, |𝒟.envqGrad m Pt V u z a| ≤ 𝒟.R ^ 6 * 𝒟.t)
    (h2 : ∀ (z : TorusSite (m * 𝒟.L)) (X : Finset (TorusSite m)),
      (∀ Y, torusSiteDist m (blockOfFine m 𝒟.L z) Y ≤ 𝒟.R' / 4 → Y ∈ X) →
      ∀ B : ℝ, 1 ≤ B → ∀ (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ),
        (∀ k, ∀ Y ∈ X, ∑ a, v k Y a ^ 2 ≤ (𝒟.t' * B) ^ 2) →
        ∀ V : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.t') X V → ∀ u a,
          envqJet (fun θ : Fin r → ℝ => 𝒟.envqGrad m ∅ (moveCfg M 𝒟.T v θ V) u z a)
            (𝒟.R ^ 6 * 𝒟.t) (𝒟.R * B))
    (x : TorusSite (m * 𝒟.L)) : 𝒟.LetterBound m (.lin x) := by
  have hp := hn.one_le_p
  have hR1 : (1 : ℝ) ≤ 𝒟.R := by exact_mod_cast hn.one_le_R
  have hK := hn.one_le_K
  have hε := hn.eps_pos
  have hd : (0 : ℝ) ≤ M.dim := Nat.cast_nonneg _
  have hsq := Real.sqrt_nonneg 𝒟.b
  have hτ := 𝒟.envq_tiny_pos 1
  have hτ1 : 𝒟.tiny 1 ≤ 1 := hn.tiny_le.trans (by norm_num)
  have hx : blockOfFine m 𝒟.L x ∈ 𝒟.supp m (.lin x) := 𝒟.envq_raw_supp m (Finset.mem_singleton_self _)
  -- the region around a site that the residual matrix reaches
  have hreg : ∀ {Pt : Finset (Seed m 𝒟.L)} {z : TorusSite (m * 𝒟.L)}, 𝒟.envqE m Pt x z ≠ 0 →
      ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L z) Y ≤ 𝒟.R' / 4 → Y ∈ 𝒟.supp m (.lin x) := by
    intro Pt z hz Y hY
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, blockOfFine m 𝒟.L x, Finset.mem_singleton_self _, ?_⟩
    have h3 := (h Pt).E_rng x z hz
    have h4 := spin_block_dist_div (m := m) (L := 𝒟.L) x z
    have h5 := torusSiteDist_triangle m (blockOfFine m 𝒟.L x) (blockOfFine m 𝒟.L z) Y
    have h6 : torusSiteDist (m * 𝒟.L) x z / 𝒟.L ≤ 2 * 𝒟.R / 6 := Nat.div_le_div h3 hL (by norm_num)
    omega
  -- one component of the gradient of the rows at the prediction
  have hcomp : ∀ (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) u a, x ∉ 𝒟.hole m Pt →
      𝒟.gradRow m (𝒟.statRow m Pt V u) x a = ∑ z ∈ Finset.univ.filter (fun z => 𝒟.envqE m Pt x z ≠ 0),
        -𝒟.envqE m Pt x z * 𝒟.envqGrad m Pt V u z a := fun Pt V u a hxh => by
    rw [𝒟.envq_normal_eq m Pt V u hxh, Finset.sum_filter_of_ne (p := fun z => 𝒟.envqE m Pt x z ≠ 0)
      (fun z _ hne h0 => hne (by rw [h0]; ring)), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  have hrow : ∀ Pt, ∑ z ∈ Finset.univ.filter (fun z => 𝒟.envqE m Pt x z ≠ 0),
      |-𝒟.envqE m Pt x z| * (𝒟.R ^ 6 * 𝒟.t) ≤ ε * 𝒟.R ^ 6 := fun Pt => by
    rw [← Finset.sum_mul]
    have h3 : ∑ z ∈ Finset.univ.filter (fun z => 𝒟.envqE m Pt x z ≠ 0), |-𝒟.envqE m Pt x z| ≤ ε := by
      simp only [abs_neg]
      exact (Finset.sum_le_univ_sum_of_nonneg fun z => abs_nonneg _).trans ((h Pt).E_row x)
    calc _ ≤ ε * (𝒟.R ^ 6 * 1) := by gcongr
      _ = _ := by ring
  set η := 2 * (M.dim + 1) * ((1 + Real.sqrt 𝒟.b) * 𝒟.R ^ 6) * 1 * ε with hηd
  have hη0 : 0 < η := by positivity
  have hnum : ∀ Q : ℝ, 0 ≤ Q → Q ≤ 20 * 𝒟.p * 𝒟.R → envqK * Q ^ 8 * η ≤ 𝒟.tiny 1 ^ 10 := fun Q hQ0 hQ => by
    have h3 := 𝒟.envq_num_use hn (c₀ := 2 * (M.dim + 1) * ((1 + Real.sqrt 𝒟.b) * 𝒟.R ^ 6)) hQ0 hQ (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hKK : 0 ≤ envqK := by linarith [envq_K_ge]
    refine le_trans ?_ (h3.trans (pow_le_pow_of_le_one hτ.le hτ1 (by norm_num)))
    rw [hηd]
    gcongr
  -- the field at the site
  have hfield : ∀ Z : Field M m 𝒟.L, ∑ a, (1 + |Z (x, a)|) ≤ 2 * (M.dim + 1) * (1 + 𝒟.fieldSq m (.lin x) Z) := by
    intro Z
    have h3 := 𝒟.envq_field_ge m (J := {x}) (α := .lin x) (fun y hy => by rwa [Finset.mem_singleton.mp hy]) Z
    rw [Finset.sum_singleton] at h3
    have hF := 𝒟.envq_field_nonneg m (.lin x) Z
    calc ∑ a, (1 + |Z (x, a)|) ≤ ∑ a, (2 + Z (x, a) ^ 2) := Finset.sum_le_sum fun a _ => by
          nlinarith [sq_nonneg (|Z (x, a)| - 1), sq_abs (Z (x, a))]
      _ = M.dim * 2 + ∑ a, Z (x, a) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := by nlinarith [mul_nonneg hd hF]
  have hC : ∀ Z : Field M m 𝒟.L, Real.sqrt 𝒟.b * ∑ a, (1 + |Z (x, a)|) * (ε * 𝒟.R ^ 6) ≤
      η * (1 + 𝒟.fieldSq m (.lin x) Z) := fun Z => by
    have hF := 𝒟.envq_field_nonneg m (.lin x) Z
    rw [← Finset.sum_mul]
    calc _ ≤ (1 + Real.sqrt 𝒟.b) * ((2 * (M.dim + 1) * (1 + 𝒟.fieldSq m (.lin x) Z)) * (ε * 𝒟.R ^ 6)) := by
          have := hfield Z
          gcongr
          linarith
      _ = _ := by rw [hηd]; ring
  refine ⟨fun τ hτt Pt _ V hV u tag Z => ?_, fun B hB r v z hv hz V hV u tag Z => ?_⟩
  · have hgoal : |-(Real.sqrt 𝒟.b * ∑ a, Z (x, a) *
        if x ∈ 𝒟.hole m Pt then 0 else 𝒟.gradRow m (𝒟.statRow m Pt V u) x a)| ≤
        η * (1 + 𝒟.fieldSq m (.lin x) Z) := by
      refine le_trans ?_ (hC Z)
      rw [abs_neg, abs_mul, abs_of_nonneg hsq]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)) hsq
      rw [abs_mul]
      refine mul_le_mul (by linarith [abs_nonneg (Z (x, a))]) ?_ (abs_nonneg _) (by positivity)
      split_ifs with hxh
      · rw [abs_zero]; positivity
      rw [hcomp Pt V u a hxh]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun z hz => ?_).trans (hrow Pt))
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left (h1 Pt z (𝒟.supp m (.lin x)) (fun Y hY =>
        hreg (Finset.mem_filter.mp hz).2 Y (by omega)) V (fun e he1 he2 he => (hV e he1 he2 he).trans ?_) u a)
        (abs_nonneg _)
      rcases hτt with rfl | rfl <;> linarith
    refine 𝒟.envq_close_size m hτ hτ1 rfl rfl ?_ Z hgoal
    have h3 := hnum 1 zero_le_one (by nlinarith)
    rwa [one_pow, mul_one] at h3
  · have hQ : 8 * 𝒟.p + 𝒟.R ≤ 20 * 𝒟.p * 𝒟.R := by nlinarith
    refine 𝒟.envq_close_jet m hη0 hτ hτ1 rfl rfl (by linarith) hB (hnum _ (by positivity) hQ) Z ?_
    have hxh : x ∉ 𝒟.hole m ∅ := by rw [𝒟.hole_empty m]; exact Finset.notMem_empty x
    have hterm : ∀ a ∈ (Finset.univ : Finset (Fin M.dim)), envqJet (fun θ : Fin r → ℝ =>
        (Z + ∑ i, θ i • z i) (x, a) * 𝒟.gradRow m (𝒟.statRow m ∅ (moveCfg M 𝒟.T v θ V) u) x a)
        ((1 + |Z (x, a)|) * (ε * 𝒟.R ^ 6)) (8 * 𝒟.p * B + 𝒟.R * B) := by
      intro a _
      have hg : envqJet (fun θ : Fin r → ℝ => 𝒟.gradRow m (𝒟.statRow m ∅ (moveCfg M 𝒟.T v θ V) u) x a)
          (ε * 𝒟.R ^ 6) (𝒟.R * B) := by
        have h3 := envq_jet_sum (Finset.univ.filter fun z => 𝒟.envqE m ∅ x z ≠ 0) fun y hy =>
          envq_jet_const_mul (h2 y (𝒟.supp m (.lin x)) (hreg (Finset.mem_filter.mp hy).2) B hB r v hv V hV u a)
            (-𝒟.envqE m ∅ x y)
        refine envq_jet_mono (envq_jet_congr h3 (funext fun θ => hcomp ∅ _ u a hxh))
          (Finset.sum_nonneg fun y _ => by positivity) (hrow ∅) (by positivity) le_rfl
      exact envq_jet_mul (𝒟.envq_field_jet m hp hB z Z x a fun i => hz i x hx) hg (by positivity) (by positivity)
    have hjet := envq_jet_neg (envq_jet_const_mul (envq_jet_sum Finset.univ hterm) (Real.sqrt 𝒟.b))
    refine envq_jet_mono (envq_jet_congr hjet (funext fun θ => ?_)) (by positivity) ?_ (by positivity)
      (le_of_eq (by ring))
    · simp only [hxh, ite_false]
    · rw [abs_of_nonneg hsq]; exact hC Z

end GasData

end PCMMassGap
