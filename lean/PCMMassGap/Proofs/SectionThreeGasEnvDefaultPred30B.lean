-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvDefaultNums30B
public import PCMMassGap.Proofs.SectionThreeGasEnvDefaultRows30B
public import PCMMassGap.Proofs.SectionThreeGasStat30B
import Mathlib

/-!
# Section 3, the gas of one step: predicted chords and block means in the regime of the constants

`v1.tex` lines 1023-1066, `[SharpO4, Lemma 4.1, (5.16)]`. Here the pattern of seeds is arbitrary, and the cell of the default
is farther than `14 R` from the seeds.

* `envd_good_near`: the output bonds near the cell are good.
* `envd_pred_edge`: the predicted chord of a free input bond is at most `t / 8`.
* `envd_pred_mean`: the predicted block mean of a free block is at most `C t` away from the block spin, with `C` fixed
  before `W` and `L`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] {Pt : Finset (Seed m 𝒟.L)}

/-- If a set is far from the seeds, so are its sites, at every smaller distance. -/
lemma envd_far_mono {r r' : ℝ} (hr : r' ≤ r) {B B' : Finset (TorusSite (m * 𝒟.L))} (hB : B' ⊆ B)
    (h : ¬𝒟.near m Pt r B) : ¬𝒟.near m Pt r' B' := by
  rintro ⟨s, hs, x, hx, z, hz, hd⟩
  exact h ⟨s, hs, x, hB hx, z, hz, hd.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))⟩

lemma envd_not_hole {B : Finset (TorusSite (m * 𝒟.L))} (h : ¬𝒟.near m Pt 14 B) {x : TorusSite (m * 𝒟.L)} (hx : x ∈ B) :
    x ∉ 𝒟.hole m Pt := by
  unfold hole
  rw [Finset.mem_filter, not_and]
  exact fun _ => 𝒟.envd_far_mono m (by norm_num) (Finset.singleton_subset_iff.mpr hx) h

/-- **Good output bonds.** Output bonds near a cell that is far from all seeds are not seeds, so they are good. -/
lemma envd_good_near (hR : 1000 ≤ 𝒟.R) (hRR : 𝒟.R ≤ 2 * 𝒟.R') {B : Finset (TorusSite (m * 𝒟.L))}
    (h : ¬𝒟.near m Pt 14 B) {x : TorusSite (m * 𝒟.L)} (hx : x ∈ B) {X : Finset (TorusSite m)}
    (hX : ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 4 → Y ∈ X) {V : TorusConfig M m} {τ : ℝ}
    (hV : ∀ e : TorusBond m, bondEnd1 e ∈ X → bondEnd2 e ∈ X → (.inr (.inr e) : Seed m 𝒟.L) ∉ Pt →
      torusBondChord M m V e ≤ τ) : EnvdGood M V τ x ((𝒟.R : ℝ) / 100) := by
  intro e he
  have h1 : 100 * torusSiteDist (m * 𝒟.L) x (blockCorner m 𝒟.L e.1) ≤ 𝒟.R := by
    rw [torusL1Dist_eq_cast, le_div_iff₀ (by norm_num)] at he
    have h2 : ((torusSiteDist (m * 𝒟.L) x (blockCorner m 𝒟.L e.1) * 100 : ℕ) : ℝ) ≤ 𝒟.R := by push_cast; exact he
    have h3 : torusSiteDist (m * 𝒟.L) x (blockCorner m 𝒟.L e.1) * 100 ≤ 𝒟.R := by exact_mod_cast h2
    omega
  have h2 := spin_block_dist _ _ _ (le_refl (torusSiteDist (m * 𝒟.L) x (blockCorner m 𝒟.L e.1)))
  rw [blockOf_corner] at h2
  have h3 := torusSiteDist_bondEnds_le_one m e
  have h4 := torusSiteDist_triangle m (blockOfFine m 𝒟.L x) (bondEnd1 e) (bondEnd2 e)
  have h5 : torusSiteDist m (blockOfFine m 𝒟.L x) (bondEnd1 e) =
      torusSiteDist m (blockOfFine m 𝒟.L x) e.1 := rfl
  refine hV e (hX _ (by omega)) (hX _ (by omega)) fun hs => h ?_
  refine ⟨_, hs, x, hx, blockCorner m 𝒟.L e.1, ?_, he.trans ?_⟩
  · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    rw [blockOf_corner]; rfl
  · have : (0 : ℝ) ≤ 𝒟.R := Nat.cast_nonneg _
    linarith

/-- The rows at the prediction, for angles without the field. -/
lemma envd_statRow_eq {V : TorusConfig M m} {u : TorusConfig M (m * 𝒟.L)} {i : Row m 𝒟.L} (hi : 𝒟.selRow m Pt i)
    (a : Fin M.dim) : 𝒟.statRow m Pt V u i a =
      𝒟.linRow m (fun x a => 𝒟.holeAngle m Pt V u x a + 𝒟.mean m Pt V u x a) i a + 𝒟.affRow m V i a := by
  have h1 : 𝒟.linRow m (fun x a => 𝒟.holeAngle m Pt V u x a + 𝒟.mean m Pt V u x a) i a =
      𝒟.linRow m (𝒟.holeAngle m Pt V u) i a + 𝒟.linRow m (𝒟.mean m Pt V u) i a := by
    rcases i with f | o
    · simp only [linRow, StepModel.linF, mul_add, Finset.sum_add_distrib]
    · simp only [linRow, StepModel.linO, mul_add, Finset.sum_add_distrib, neg_add]
  unfold statRow
  rw [ite_eq_left hi, h1]; ring

lemma envd_holeAngle_zero {V : TorusConfig M m} {u : TorusConfig M (m * 𝒟.L)} {x : TorusSite (m * 𝒟.L)}
    (hx : x ∉ 𝒟.hole m Pt) (a : Fin M.dim) : 𝒟.holeAngle m Pt V u x a + 𝒟.mean m Pt V u x a = 𝒟.mean m Pt V u x a := by
  unfold holeAngle; rw [ite_eq_right hx, zero_add]

end GasData

/-- Squares of a vector with small entries. -/
lemma envd_sq_sum_le {d : ℕ} (hd : 0 < d) {μ : Fin d → ℝ} {c : ℝ} (h : ‖μ‖ ≤ c) : ∑ a, μ a ^ 2 ≤ (d * c) ^ 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 ≤ c := (norm_nonneg _).trans h
  calc ∑ a, μ a ^ 2 ≤ ∑ _a : Fin d, c ^ 2 := Finset.sum_le_sum fun a _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm μ a).trans h) 2
    _ = d * c ^ 2 := by simp
    _ ≤ (d * c) ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg c)

/-- The constant `opC` in terms of the constants fixed before `L`. -/
noncomputable def envdOp (K : O4Consts) : ℝ := 8 * (Real.exp K.m_op + 1) * (K.C_M + 1)

lemma envd_opC {K : O4Consts} {L : ℕ} {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} (h : K.For fam) :
    opC fam = envdOp K := by
  obtain ⟨h1, -, -, -, h5, -, -⟩ := h
  unfold opC envdOp; rw [h1, h5]

lemma envd_one_le_op (K : O4Consts) : 1 ≤ envdOp K := by
  unfold envdOp
  have h1 := Real.exp_pos K.m_op
  have h2 := K.C_M_nonneg
  nlinarith [mul_nonneg h1.le h2]

/-- Inverse of the coefficient `√(c₀ / 8)` of a direct row. -/
noncomputable def envdRow (K : O4Consts) : ℝ := (StepModel.rowWeight * Real.sqrt K.c0)⁻¹

lemma envdRow_pos (K : O4Consts) : 0 < envdRow K :=
  inv_pos.mpr (mul_pos StepModel.rowWeight_pos (Real.sqrt_pos.mpr K.c0_pos))

/-- What a prediction needs from the scales. The number `A` depends on `L` and the operators, `Λ` is below `L`. -/
structure GasData.EnvdPred {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (K : O4Consts) (Λ A : ℝ) : Prop where
  T_eq : 𝒟.T = T
  fam_for : K.For 𝒟.fam
  six_le : 6 ≤ 𝒟.L
  weights : ∀ p, 𝒟.spec.b_wt p = smoothL5BumpWeight 𝒟.L p
  Λ_le : Λ ≤ 𝒟.L
  R_ge : 1000 * 𝒟.L ≤ 𝒟.R
  R_le : 𝒟.R ≤ 2 * 𝒟.R'
  t_pos : 0 < 𝒟.t
  t'_pos : 0 < 𝒟.t'
  t'_le : 𝒟.t' ≤ 2 * 𝒟.t
  t_le_one : 𝒟.t ≤ 1
  small : A * ((𝒟.R : ℝ) ^ 20 * 𝒟.t) ≤ 1
  tail : 𝒟.model.tailB (kernelRange 𝒟.R) ≤ 𝒟.t'
  diam : 2 * Real.sqrt M.repDim ≤ 4 * 𝒟.t' * Real.exp ((𝒟.R : ℝ) / (1000 * 𝒟.L) / maskLen 𝒟.fam)

/-- The scales of the predictions hold in the regime of the constants. -/
theorem envd_pred_nums (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts) (d0 σ : ℝ)
    (Λ A : ℝ) : GasRegime M hM T ch K d0 σ fun 𝒟 => 𝒟.EnvdPred T K Λ A := by
  let F : ∀ (L : ℕ), ScalarBlockOperatorFamily smoothL5Profile1D L → ℝ := fun L fam =>
    |A| + 2 * Real.sqrt M.repDim + 1000 * L + 1000 * L * maskLen fam
  refine ((gas_nums M hM T ch K d0 σ 20 F).and (envd_nums M hM T ch K d0 σ Λ fun _ _ L fam => F L fam)).mono ?_
  rintro 𝒟 ⟨h1, h2⟩
  set F₀ := max 1 (F 𝒟.L 𝒟.fam) with hF₀
  have hF : F 𝒟.L 𝒟.fam ≤ F₀ := le_max_right _ _
  have hℓ : 0 < maskLen 𝒟.fam := by unfold maskLen; have := 𝒟.fam.hm_op; positivity
  have hL0 : (0 : ℝ) < 𝒟.L := by exact_mod_cast (by have := h1.six_le; omega : 0 < 𝒟.L)
  have hsN : 0 ≤ Real.sqrt (M.repDim : ℝ) := Real.sqrt_nonneg _
  have hLℓ : 0 < 1000 * (𝒟.L : ℝ) * maskLen 𝒟.fam := by positivity
  have hF' : |A| + 2 * Real.sqrt M.repDim + 1000 * 𝒟.L + 1000 * 𝒟.L * maskLen 𝒟.fam ≤ F₀ := hF
  have hA0 := abs_nonneg A
  have ht := h1.t_pos
  have ht' := h1.t'_pos
  obtain ⟨δ, hL, hδ, hδ_le, hspec, -⟩ := h2.spec_eq
  refine
    { T_eq := h1.T_eq, fam_for := h1.fam_for, six_le := h1.six_le, weights := fun p => by rw [hspec]; rfl
      Λ_le := h2.A₀_le_L, R_ge := ?_, R_le := h1.R_le, t_pos := ht, t'_pos := ht'
      t'_le := h1.t'_le, t_le_one := h2.t_le_one, small := ?_, tail := ?_, diam := ?_ }
  · have h3 : (1000 * 𝒟.L : ℝ) ≤ 𝒟.R := le_trans (by linarith) h1.A_le_R
    exact_mod_cast h3
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h1.small
    exact (le_abs_self A).trans (by linarith)
  · refine le_trans ?_ h1.tail
    change cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L * Real.sqrt M.repDim ≤ _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (cutTail_pos _ _ _).le
  · have h3 := h2.far
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h3
    have h4 : (𝒟.R : ℝ) / F₀ ≤ (𝒟.R : ℝ) / (1000 * 𝒟.L) / maskLen 𝒟.fam := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hLℓ (by linarith)
    have h5 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h4) ht'.le
    have h6 : 0 < 𝒟.t' * Real.exp ((𝒟.R : ℝ) / (1000 * 𝒟.L) / maskLen 𝒟.fam) := by positivity
    linarith

namespace GasData.EnvdPred

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
  {K : O4Consts} {Λ A : ℝ} (N : 𝒟.EnvdPred T K Λ A) (m : ℕ) [NeZero m] {V : TorusConfig M m}

include N

set_option linter.unusedSectionVars false in
lemma cut_iff (d : ℝ) : 𝒟.model.cut d ↔ d ≤ (kernelRange 𝒟.R : ℝ) := Iff.rfl

lemma R_thousand : 1000 ≤ 𝒟.R := by have := N.six_le; have := N.R_ge; omega

lemma L_le_range : (𝒟.L : ℝ) ≤ (kernelRange 𝒟.R : ℝ) := by
  have h : 𝒟.L ≤ kernelRange 𝒟.R := by unfold kernelRange; have := N.R_ge; omega
  exact_mod_cast h

/-- The radius that the row of `M_h X_{h+1} V` reads is a small part of `R`. -/
lemma radius_le : (kernelRange 𝒟.R : ℝ) + 𝒟.L + 𝒟.L * ((𝒟.R : ℝ) / (1000 * 𝒟.L) + 1) ≤ (𝒟.R : ℝ) / 100 := by
  have hL0 : (0 : ℝ) < 𝒟.L := by exact_mod_cast (by have := N.six_le; omega : 0 < 𝒟.L)
  have h1 : (kernelRange 𝒟.R : ℝ) ≤ (𝒟.R : ℝ) / 1000 := by unfold kernelRange; exact Nat.cast_div_le
  have h2 : (1000 * 𝒟.L : ℝ) ≤ 𝒟.R := by exact_mod_cast N.R_ge
  have h3 : (𝒟.L : ℝ) * ((𝒟.R : ℝ) / (1000 * 𝒟.L) + 1) = (𝒟.R : ℝ) / 1000 + 𝒟.L := by field_simp
  rw [h3]; linarith

/-- The row of `M_h X_{h+1} V` near good output bonds. -/
lemma nu_le (f : Fin 4 × TorusSite (m * 𝒟.L)) (hgood : EnvdGood M V (4 * 𝒟.t') f.2 ((𝒟.R : ℝ) / 100)) :
    fnorm (𝒟.model.nuOf m (𝒟.model.coarseStack m V) (0, f)) ≤ 10 * envdOp K ^ 2 / 𝒟.L * 𝒟.t := by
  have hL0 : (0 : ℝ) < 𝒟.L := by exact_mod_cast (by have := N.six_le; omega : 0 < 𝒟.L)
  have ht' := N.t'_pos
  have h1 := 𝒟.model.envd_nu_le m N.cut_iff N.L_le_range (τ := 4 * 𝒟.t') (ρ := (𝒟.R : ℝ) / (1000 * 𝒟.L)) (by linarith)
    (by positivity) N.diam f (hgood.mono N.radius_le)
  have h2 : opC 𝒟.model.fam = envdOp K := envd_opC N.fam_for
  rw [h2] at h1
  have hK := envd_one_le_op K
  refine h1.trans ?_
  have h3 : 4 * 𝒟.t' + 𝒟.model.tailB (kernelRange 𝒟.R) ≤ 10 * 𝒟.t := by linarith [N.tail, N.t'_le]
  calc envdOp K / 𝒟.L * (envdOp K * (4 * 𝒟.t' + 𝒟.model.tailB (kernelRange 𝒟.R)))
      ≤ envdOp K / 𝒟.L * (envdOp K * (10 * 𝒟.t)) := by gcongr
    _ = _ := by ring

/-- The observation row of `M_h X_{h+1} V` near good output bonds. -/
lemma w_le (Y : TorusSite m) (hgood : EnvdGood M V (4 * 𝒟.t') (blockCorner m 𝒟.L Y) ((𝒟.R : ℝ) / 100)) :
    fnorm (𝒟.model.wOf m (𝒟.model.coarseStack m V) (0, Y)) ≤ 10 * envdOp K ^ 2 * 𝒟.t := by
  have hL0 : (0 : ℝ) < 𝒟.L := by exact_mod_cast (by have := N.six_le; omega : 0 < 𝒟.L)
  have ht' := N.t'_pos
  have h1 := 𝒟.model.envd_w_le m N.cut_iff N.L_le_range (τ := 4 * 𝒟.t') (ρ := (𝒟.R : ℝ) / (1000 * 𝒟.L)) (by linarith)
    (by positivity) N.diam Y (hgood.mono (by linarith [N.radius_le]))
  have h2 : opC 𝒟.model.fam = envdOp K := envd_opC N.fam_for
  rw [h2] at h1
  have hK := envd_one_le_op K
  refine h1.trans ?_
  have h3 : 4 * 𝒟.t' + 𝒟.model.tailB (kernelRange 𝒟.R) ≤ 10 * 𝒟.t := by linarith [N.tail, N.t'_le]
  calc envdOp K * (envdOp K * (4 * 𝒟.t' + 𝒟.model.tailB (kernelRange 𝒟.R)))
      ≤ envdOp K * (envdOp K * (10 * 𝒟.t)) := by gcongr
    _ = _ := by ring

end GasData.EnvdPred

/-- **Predicted chords.** For a free input bond the chord of the predicted spins is at most `t / 8`. -/
theorem envd_pred_edge (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (Pt : Finset (Seed m 𝒟.L)) (e : TorusBond (m * 𝒟.L)), ¬𝒟.near m Pt 14 (seedSites m 𝒟.L (.inl e)) →
      ∀ V : TorusConfig M m, (∀ e' : TorusBond m, bondEnd1 e' ∈ 𝒟.supp m (.edge e) → bondEnd2 e' ∈ 𝒟.supp m (.edge e) →
        (.inr (.inr e') : Seed m 𝒟.L) ∉ Pt → torusBondChord M m V e' ≤ 4 * 𝒟.t') →
      ∀ u, M.chordDist (expG M 𝒟.T (𝒟.mean m Pt V u (bondEnd2 e)) * V (blockOfFine m 𝒟.L (bondEnd2 e)))
        (expG M 𝒟.T (𝒟.mean m Pt V u (bondEnd1 e)) * V (blockOfFine m 𝒟.L (bondEnd1 e))) ≤ 𝒟.t / 8 := by
  obtain ⟨C, hC, habs⟩ := envd_edge_abs hT
  set d : ℝ := (M.dim : ℝ) with hd
  have hd1 : 1 ≤ d := by rw [hd]; exact_mod_cast M.dim_pos
  have hK := envdRow_pos K
  refine (((mean_size M hM T hT ch K hd0 hd0_lt hσ).and (stat_size M hM T hT ch K hd0 hd0_lt hσ)).and
    (envd_pred_nums M hM T ch K d0 σ (320 * envdRow K * envdOp K ^ 2) (32 * envdRow K * d + 32 * C * d ^ 2 + d))).mono ?_
  rintro 𝒟 ⟨⟨hmean, hstat⟩, N⟩ m _ hm Pt e hfar V hV u
  have ht := N.t_pos
  have ht' := N.t'_pos
  have hR1 := N.R_thousand
  have hRr : (1000 : ℝ) ≤ 𝒟.R := by exact_mod_cast hR1
  have hR9 : (𝒟.R : ℝ) ≤ (𝒟.R : ℝ) ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
  obtain ⟨x, b⟩ := e
  set y := bondEnd2 ((x, b) : TorusBond (m * 𝒟.L)) with hy
  have hx1 : bondEnd1 ((x, b) : TorusBond (m * 𝒟.L)) = x := rfl
  rw [hx1]
  have hxB : x ∈ seedSites m 𝒟.L (.inl ((x, b) : TorusBond (m * 𝒟.L))) := Finset.mem_insert_self _ _
  have hyB : y ∈ seedSites m 𝒟.L (.inl ((x, b) : TorusBond (m * 𝒟.L))) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  -- the support contains the balls around both blocks
  have hX : ∀ z ∈ seedSites m 𝒟.L (.inl ((x, b) : TorusBond (m * 𝒟.L))), ∀ Y,
      torusSiteDist m (blockOfFine m 𝒟.L z) Y ≤ 𝒟.R' / 4 → Y ∈ 𝒟.supp m (.edge (x, b)) := fun z hz Y hY =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, Finset.mem_image_of_mem _ hz, hY.trans (Nat.div_le_self _ _)⟩
  have hgood := 𝒟.envd_good_near m hR1 N.R_le hfar hxB (hX x hxB) hV
  have hhx := 𝒟.envd_not_hole m hfar hxB
  have hhy := 𝒟.envd_not_hole m hfar hyB
  -- the sizes
  set κ : ℝ := d * ((𝒟.R : ℝ) ^ 9 * 𝒟.t) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hsmall : (32 * envdRow K * d + 32 * C * d ^ 2 + d) * ((𝒟.R : ℝ) ^ 20 * 𝒟.t) ≤ 1 := N.small
  have hRt : 0 < (𝒟.R : ℝ) ^ 20 * 𝒟.t := by positivity
  have hR920 : (𝒟.R : ℝ) ^ 9 * 𝒟.t ≤ (𝒟.R : ℝ) ^ 20 * 𝒟.t :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) ht.le
  have hκ1 : κ ≤ 1 := by
    have h1 : d * ((𝒟.R : ℝ) ^ 9 * 𝒟.t) ≤ d * ((𝒟.R : ℝ) ^ 20 * 𝒟.t) := mul_le_mul_of_nonneg_left hR920 (by linarith)
    have h2 : 0 ≤ (32 * envdRow K * d + 32 * C * d ^ 2) * ((𝒟.R : ℝ) ^ 20 * 𝒟.t) := by positivity
    linarith
  have hκt : 4 * 𝒟.t' ≤ κ := by
    have h1 : 8 * 𝒟.t ≤ (𝒟.R : ℝ) ^ 9 * 𝒟.t := mul_le_mul_of_nonneg_right (by linarith) ht.le
    have h2 : (𝒟.R : ℝ) ^ 9 * 𝒟.t ≤ κ := le_mul_of_one_le_left (by positivity) hd1
    linarith [N.t'_le]
  -- the angles
  set μ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ := fun z a => 𝒟.holeAngle m Pt V u z a + 𝒟.mean m Pt V u z a with hμ
  have hμx : μ x = 𝒟.mean m Pt V u x := funext fun a => 𝒟.envd_holeAngle_zero m hhx a
  have hμy : μ y = 𝒟.mean m Pt V u y := funext fun a => 𝒟.envd_holeAngle_zero m hhy a
  have hj : axisStep (m * 𝒟.L) (dirFin b) = bondStep (m * 𝒟.L) b := by
    rw [axisStep_eq]; cases b <;> rfl
  have hyj : x + axisStep (m * 𝒟.L) (dirFin b) = y := by rw [hj]; rfl
  have hchord : M.chordDist (V (blockOfFine m 𝒟.L y)) (V (blockOfFine m 𝒟.L x)) ≤ κ := by
    rcases spin_block_step (m := m) (L := 𝒟.L) x b with h1 | h1
    · rw [show y = x + bondStep (m * 𝒟.L) b from rfl, h1, chordDist_self']; exact hκ0
    · rw [show y = x + bondStep (m * 𝒟.L) b from rfl, h1, chordDist_symm_def]
      refine (hgood (blockOfFine m 𝒟.L x, b) ((torusL1Dist_corner x).trans ?_)).trans hκt
      have h2 : (1000 * 𝒟.L : ℝ) ≤ 𝒟.R := by exact_mod_cast N.R_ge
      linarith
  -- the row at the prediction
  have hrow : ∀ a, |𝒟.model.linF m μ (0, ⟨(dirFin b).1, by omega⟩, x) a +
      𝒟.model.affF m V (0, ⟨(dirFin b).1, by omega⟩, x) a| ≤ (𝒟.R : ℝ) ^ 20 * 𝒟.t ^ 2 := by
    intro a
    have hcell : GasData.rowCell (.inl (0, ⟨(dirFin b).1, by omega⟩, x) : GasData.Row m 𝒟.L) = {x} := rfl
    have hsel : 𝒟.selRow m Pt (.inl (0, ⟨(dirFin b).1, by omega⟩, x)) := fun s hs hw =>
      𝒟.envd_far_mono m (r' := 5 / 2) (by norm_num) (Finset.singleton_subset_iff.mpr hxB) hfar ⟨s, hs, hw⟩
    have h1 := hstat m hm Pt (.inl (0, ⟨(dirFin b).1, by omega⟩, x)) (𝒟.supp m (.edge (x, b)))
      (𝒟.envd_far_mono m (by norm_num) (Finset.singleton_subset_iff.mpr hxB) hfar)
      (fun z hz Y hY => hX x hxB Y (by
        rw [hcell, Finset.mem_singleton] at hz
        rw [← hz]; exact hY)) V hV u
    have h2 := (norm_le_pi_norm _ a).trans h1
    rw [𝒟.envd_statRow_eq m hsel, Real.norm_eq_abs] at h2
    exact h2
  have hν := N.nu_le m (V := V) (⟨(dirFin b).1, by omega⟩, x) hgood
  have hsqx := envd_sq_sum_le M.dim_pos (hmean m hm Pt x _ (hX x hxB) V hV u)
  have hsqy := envd_sq_sum_le M.dim_pos (hmean m hm Pt y _ (hX y hyB) V hV u)
  have hmain := habs 𝒟.model N.T_eq (fun r hr => (N.cut_iff r).mpr (hr.trans (le_trans (by
      exact_mod_cast (by have := N.six_le; omega : 1 ≤ 𝒟.L)) N.L_le_range))) V μ x (dirFin b) κ
    ((𝒟.R : ℝ) ^ 20 * 𝒟.t ^ 2) _ hκ0 hκ1 (by positivity) (by rw [hμx]; exact hsqx)
    (by rw [hyj, hμy]; exact hsqy) (by rw [hyj]; exact hchord) hrow hν
  rw [hyj, hμx, hμy] at hmain
  rw [N.T_eq]
  refine hmain.trans ?_
  have hc0 : 𝒟.model.fam.c0 = K.c0 := N.fam_for.2.2.2.2.2.2
  rw [hc0]
  change envdRow K * (d * ((𝒟.R : ℝ) ^ 20 * 𝒟.t ^ 2) + 10 * envdOp K ^ 2 / 𝒟.L * 𝒟.t) + C * κ ^ 2 ≤ 𝒟.t / 8
  -- three small terms
  have hL0 : (0 : ℝ) < 𝒟.L := by exact_mod_cast (by have := N.six_le; omega : 0 < 𝒟.L)
  have e1 : envdRow K * (d * ((𝒟.R : ℝ) ^ 20 * 𝒟.t ^ 2)) ≤ 𝒟.t / 32 := by
    have h1 : 32 * envdRow K * d * ((𝒟.R : ℝ) ^ 20 * 𝒟.t) ≤ 1 := by
      have : 0 ≤ (32 * C * d ^ 2 + d) * ((𝒟.R : ℝ) ^ 20 * 𝒟.t) := by positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 ht.le
    linarith
  have e2 : envdRow K * (10 * envdOp K ^ 2 / 𝒟.L * 𝒟.t) ≤ 𝒟.t / 32 := by
    have h1 : 320 * envdRow K * envdOp K ^ 2 / 𝒟.L ≤ 1 := (div_le_one hL0).mpr N.Λ_le
    have h2 := mul_le_mul_of_nonneg_right h1 ht.le
    have h3 : envdRow K * (10 * envdOp K ^ 2 / 𝒟.L * 𝒟.t) = 320 * envdRow K * envdOp K ^ 2 / 𝒟.L * 𝒟.t / 32 := by ring
    linarith
  have e3 : C * κ ^ 2 ≤ 𝒟.t / 32 := by
    have h1 : 32 * C * d ^ 2 * ((𝒟.R : ℝ) ^ 20 * 𝒟.t) ≤ 1 := by
      have : 0 ≤ (32 * envdRow K * d + d) * ((𝒟.R : ℝ) ^ 20 * 𝒟.t) := by positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 ht.le
    have h3 : (𝒟.R : ℝ) ^ 18 ≤ (𝒟.R : ℝ) ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h4 : C * d ^ 2 * 𝒟.t ^ 2 * (𝒟.R : ℝ) ^ 18 ≤ C * d ^ 2 * 𝒟.t ^ 2 * (𝒟.R : ℝ) ^ 20 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : C * κ ^ 2 = C * d ^ 2 * 𝒟.t ^ 2 * (𝒟.R : ℝ) ^ 18 := by rw [hκ]; ring
    rw [h5]; linarith
  rw [mul_add]; linarith

/-- **Predicted block means.** For a free block the predicted mean is at most `C t` away from the block spin. The
constant `C` is fixed before the noise threshold and before `L`. -/
theorem envd_pred_mean (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (Pt : Finset (Seed m 𝒟.L)) (Y : TorusSite m), ¬𝒟.near m Pt 14 (blockSites m 𝒟.L Y) →
      ∀ V : TorusConfig M m, (∀ e : TorusBond m, bondEnd1 e ∈ 𝒟.supp m (.noise Y) → bondEnd2 e ∈ 𝒟.supp m (.noise Y) →
        (.inr (.inr e) : Seed m 𝒟.L) ∉ Pt → torusBondChord M m V e ≤ 4 * 𝒟.t') →
      ∀ u, fnorm (∑ p, (𝒟.spec.b_wt p : ℂ) • M.ρ (expG M 𝒟.T (𝒟.mean m Pt V u (blockPt m 𝒟.L Y p)) * V Y) - M.ρ (V Y)) ≤
        C₁ * 𝒟.t := by
  obtain ⟨C, hC, habs⟩ := envd_mean_abs hT
  set d : ℝ := (M.dim : ℝ) with hd
  have hd1 : 1 ≤ d := by rw [hd]; exact_mod_cast M.dim_pos
  have hw := inv_pos.mpr StepModel.rowWeight_pos
  refine ⟨StepModel.rowWeight⁻¹ * (1 + 10 * envdOp K ^ 2) + 1, by linarith [mul_nonneg hw.le (by positivity :
    (0 : ℝ) ≤ 1 + 10 * envdOp K ^ 2)], ?_⟩
  refine (((mean_size M hM T hT ch K hd0 hd0_lt hσ).and (stat_size M hM T hT ch K hd0 hd0_lt hσ)).and
    (envd_pred_nums M hM T ch K d0 σ 0 (d + C * d ^ 2))).mono ?_
  rintro 𝒟 ⟨⟨hmean, hstat⟩, N⟩ m _ hm Pt Y hfar V hV u
  have ht := N.t_pos
  have hR1 := N.R_thousand
  have hRr : (1000 : ℝ) ≤ 𝒟.R := by exact_mod_cast hR1
  have hX : ∀ Y', torusSiteDist m Y Y' ≤ 𝒟.R' / 4 → Y' ∈ 𝒟.supp m (.noise Y) := fun Y' hY' =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Y, Finset.mem_singleton_self _, hY'.trans (Nat.div_le_self _ _)⟩
  have hmemB : ∀ x ∈ blockSites m 𝒟.L Y, blockOfFine m 𝒟.L x = Y := fun x hx => (Finset.mem_filter.mp hx).2
  have hpB : ∀ p, blockPt m 𝒟.L Y p ∈ blockSites m 𝒟.L Y := fun p =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, blockOf_blockPt Y p⟩
  have hcB : blockCorner m 𝒟.L Y ∈ blockSites m 𝒟.L Y :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, blockOf_corner Y⟩
  have hgood := 𝒟.envd_good_near m hR1 N.R_le hfar hcB (fun Y' hY' => hX Y' (by rwa [blockOf_corner] at hY')) hV
  set κ : ℝ := d * ((𝒟.R : ℝ) ^ 9 * 𝒟.t) with hκ
  set μ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ := fun z a => 𝒟.holeAngle m Pt V u z a + 𝒟.mean m Pt V u z a with hμ
  have hμp : ∀ p, μ (blockPt m 𝒟.L Y p) = 𝒟.mean m Pt V u (blockPt m 𝒟.L Y p) := fun p =>
    funext fun a => 𝒟.envd_holeAngle_zero m (𝒟.envd_not_hole m hfar (hpB p)) a
  have hrow : ∀ a, |StepModel.linO (M := M) (L := 𝒟.L) m μ (0, Y) a + 𝒟.model.affO m V (0, Y) a| ≤
      (𝒟.R : ℝ) ^ 20 * 𝒟.t ^ 2 := by
    intro a
    have hcell : GasData.rowCell (.inr (0, Y) : GasData.Row m 𝒟.L) = blockSites m 𝒟.L Y := rfl
    have hsel : 𝒟.selRow m Pt (.inr (0, Y)) := fun s hs hw =>
      𝒟.envd_far_mono m (r' := 5 / 2) (by norm_num) (Finset.Subset.refl _) hfar ⟨s, hs, hw⟩
    have h1 := hstat m hm Pt (.inr (0, Y)) (𝒟.supp m (.noise Y))
      (𝒟.envd_far_mono m (by norm_num) (Finset.Subset.refl _) hfar)
      (fun z hz Y' hY' => hX Y' (by rwa [hmemB z hz] at hY')) V hV u
    have h2 := (norm_le_pi_norm _ a).trans h1
    rw [𝒟.envd_statRow_eq m hsel, Real.norm_eq_abs] at h2
    exact h2
  have hmain := habs 𝒟.model N.T_eq N.six_le V μ Y κ ((𝒟.R : ℝ) ^ 20 * 𝒟.t ^ 2) _ (by positivity)
    (fun p => by
      rw [hμp]
      exact envd_sq_sum_le M.dim_pos (hmean m hm Pt _ _ (fun Y' hY' => hX Y' (by rwa [blockOf_blockPt] at hY')) V hV u))
    hrow (N.w_le m Y hgood)
  simp_rw [hμp] at hmain
  simp_rw [N.weights, N.T_eq]
  refine hmain.trans ?_
  have hsmall : (d + C * d ^ 2) * ((𝒟.R : ℝ) ^ 20 * 𝒟.t) ≤ 1 := N.small
  have hRt : 0 < (𝒟.R : ℝ) ^ 20 * 𝒟.t := by positivity
  have e1 : d * ((𝒟.R : ℝ) ^ 20 * 𝒟.t ^ 2) ≤ 𝒟.t := by
    have h1 : d * ((𝒟.R : ℝ) ^ 20 * 𝒟.t) ≤ 1 := by
      have : 0 ≤ C * d ^ 2 * ((𝒟.R : ℝ) ^ 20 * 𝒟.t) := by positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 ht.le
    linarith
  have e3 : C * κ ^ 2 ≤ 𝒟.t := by
    have h1 : C * d ^ 2 * ((𝒟.R : ℝ) ^ 20 * 𝒟.t) ≤ 1 := by
      have : 0 ≤ d * ((𝒟.R : ℝ) ^ 20 * 𝒟.t) := by positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 ht.le
    have h3 : (𝒟.R : ℝ) ^ 18 ≤ (𝒟.R : ℝ) ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h4 : C * d ^ 2 * 𝒟.t ^ 2 * (𝒟.R : ℝ) ^ 18 ≤ C * d ^ 2 * 𝒟.t ^ 2 * (𝒟.R : ℝ) ^ 20 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : C * κ ^ 2 = C * d ^ 2 * 𝒟.t ^ 2 * (𝒟.R : ℝ) ^ 18 := by rw [hκ]; ring
    rw [h5]; linarith
  have h6 := mul_le_mul_of_nonneg_left (add_le_add e1 (le_refl (10 * envdOp K ^ 2 * 𝒟.t))) hw.le
  calc _ ≤ StepModel.rowWeight⁻¹ * (𝒟.t + 10 * envdOp K ^ 2 * 𝒟.t) + 𝒟.t := add_le_add h6 e3
    _ = _ := by ring

end PCMMassGap
