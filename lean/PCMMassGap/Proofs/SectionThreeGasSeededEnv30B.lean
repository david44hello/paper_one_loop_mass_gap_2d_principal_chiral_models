-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededReduce30B
public import PCMMassGap.Proofs.SectionThreeGasSeededCurve30B
public import PCMMassGap.Proofs.SectionThreeGasSeededAtt30B
import Mathlib

/-!
# Section 3, families with seeds: derivatives of vertices, defects, input and observation defaults

With the spins on `A` held fixed, the letter is the letter of the empty pattern at the field `seeCrv`, which gives the same
angles on the sites that the letter reads. This field moves along a smooth curve, so the second half of `letter_envelope` applies.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

section Geometry

variable {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (m : ℕ) [NeZero m]

/-- The sites whose angles are read lie well inside the support of the letter. -/
lemma see_ang_interior (h𝒟 : exa_Scales 𝒟) {α : Atom m 𝒟.L} {x : TorusSite (m * 𝒟.L)} (hx : x ∈ 𝒟.seeAng m α)
    {Y : TorusSite m} (hY : torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 4) : Y ∈ 𝒟.supp m α := by
  have hbud := h𝒟.budget
  have hmem : ∀ y ∈ 𝒟.raw m α, torusSiteDist m y (blockOfFine m 𝒟.L x) ≤ exa_e 𝒟 → Y ∈ 𝒟.supp m α :=
    fun y hy hd => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, by
      have := torusSiteDist_triangle m y (blockOfFine m 𝒟.L x) Y
      omega⟩
  have hball : ∀ {W : TorusSite m}, x ∈ 𝒟.blockBall m W (2 * 𝒟.R) →
      torusSiteDist m W (blockOfFine m 𝒟.L x) ≤ exa_e 𝒟 := fun {W} hW => by
    obtain ⟨z, hz, hd⟩ := (Finset.mem_filter.mp hW).2
    rw [← hz]; exact h𝒟.fine (by omega)
  cases α with
  | vac i => exact hmem _ (Finset.mem_singleton_self _) (hball hx)
  | defect E => exact hmem _ (Finset.mem_singleton_self _) (hball hx)
  | edge e => exact hmem _ (Finset.mem_image_of_mem _ hx) (by rw [torusSiteDist_self]; exact Nat.zero_le _)
  | noise W =>
    refine hmem W (Finset.mem_singleton_self _) ?_
    rw [(Finset.mem_filter.mp hx).2, torusSiteDist_self]; exact Nat.zero_le _
  | _ => exact absurd hx (Finset.notMem_empty x)

/-- Number of the fine sites above a complete support. -/
lemma see_above_card (h : SeeReg K 𝒟) (Γ : Finset (Atom m 𝒟.L)) :
    ((Finset.univ.filter fun x : TorusSite (m * 𝒟.L) => blockOfFine m 𝒟.L x ∈ 𝒟.hull m Γ).card : ℝ) ≤
      𝒟.ell ^ 12 * (1 + 𝒟.loadOf m Γ) := by
  obtain ⟨hl, -, -, hR1, hR3, -, -, -, -⟩ := see_nums h
  have h1 : Finset.univ.filter (fun x : TorusSite (m * 𝒟.L) => blockOfFine m 𝒟.L x ∈ 𝒟.hull m Γ) ⊆
      (𝒟.hull m Γ ×ˢ (Finset.univ : Finset (Fin 𝒟.L × Fin 𝒟.L))).image fun p => blockPt m 𝒟.L p.1 p.2 := by
    intro x hx
    obtain ⟨p, hp⟩ := exists_blockPt x
    exact Finset.mem_image.mpr ⟨(blockOfFine m 𝒟.L x, p),
      Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hx).2, Finset.mem_univ _⟩, hp.symm⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h2
  have h3 := GasData.see_hull_card 𝒟 m Γ
  have h4 : ((Finset.univ.filter fun x : TorusSite (m * 𝒟.L) => blockOfFine m 𝒟.L x ∈ 𝒟.hull m Γ).card : ℝ) ≤
      (16 * (𝒟.R' : ℝ) + 1) ^ 2 * 𝒟.loadOf m Γ * (𝒟.L * 𝒟.L) := by
    exact_mod_cast h2.trans (Nat.mul_le_mul_right _ h3)
  refine h4.trans ?_
  have h5 : (16 * (𝒟.R' : ℝ) + 1) ≤ 𝒟.ell ^ 4 := by
    have h6 : (𝒟.R' : ℝ) ≤ 𝒟.R := by exact_mod_cast h.R'_hi
    calc (16 * (𝒟.R' : ℝ) + 1) ≤ 17 * 𝒟.ell ^ 3 := by linarith
      _ ≤ 𝒟.ell * 𝒟.ell ^ 3 := by gcongr; linarith
      _ = _ := by ring
  have h7 : (𝒟.L : ℝ) * 𝒟.L ≤ 𝒟.ell ^ 2 := by
    rw [sq]; exact mul_le_mul h.L_le h.L_le (Nat.cast_nonneg _) (by linarith)
  have h8 := Nat.cast_nonneg (α := ℝ) (𝒟.loadOf m Γ)
  calc (16 * (𝒟.R' : ℝ) + 1) ^ 2 * 𝒟.loadOf m Γ * (𝒟.L * 𝒟.L) ≤ (𝒟.ell ^ 4) ^ 2 * 𝒟.loadOf m Γ * 𝒟.ell ^ 2 := by gcongr
    _ = 𝒟.ell ^ 10 * 𝒟.loadOf m Γ := by ring
    _ ≤ 𝒟.ell ^ 12 * (1 + 𝒟.loadOf m Γ) := by
        have : 𝒟.ell ^ 10 ≤ 𝒟.ell ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
        gcongr; linarith

end Geometry

section Vector

variable {ι : Type*} [Fintype ι] {r : ℕ}

/-- A field built from finitely many moving coordinates. -/
lemma see_jet_field {S : Finset ι} {f : ι → (Fin r → ℝ) → ℝ} {a D : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D)
    (h : ∀ i ∈ S, SeeJet (f i) a D) : SeeJet (fun θ => (WithLp.toLp 2 fun i => if i ∈ S then f i θ else 0 :
      EuclideanSpace ℝ ι)) (S.card * a) D := by
  have h1 : (fun θ => (WithLp.toLp 2 fun i => if i ∈ S then f i θ else 0 : EuclideanSpace ℝ ι)) =
      fun θ => ∑ i ∈ S, f i θ • (EuclideanSpace.single i (1 : ℝ)) := by
    funext θ
    ext j
    have h0 : ∀ c, (EuclideanSpace.single c (1 : ℝ) : EuclideanSpace ℝ ι) j = if j = c then 1 else 0 := fun c => by
      by_cases hc : j = c
      · subst hc; simp
      · simp [hc]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, h0, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  rw [h1]
  have h2 : ∀ i ∈ S, SeeJet (fun θ => f i θ • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ ι)) a D :=
    fun i hi => by
      have h3 := (h i hi).smul (SeeJet.const (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ ι) le_rfl
        (a := 1) (by simp)) ha hD
      simpa using h3
  have h4 := SeeJet.sum S h2
  simpa using h4

/-- Subtracting the value at the start. -/
lemma SeeJet.sub_start {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (Fin r → ℝ) → F} {a D : ℝ}
    (h : SeeJet f a D) (hD : 0 ≤ D) : SeeJet (fun θ => f θ - f 0) (2 * a) D := by
  by_cases hr : r ≤ 8
  · rw [two_mul]; exact h.sub (SeeJet.const (f 0) hD (h.norm_le hr))
  · exact ⟨h.1.sub contDiffAt_const, fun h1 => absurd h1 hr⟩

end Vector

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ)

/-- The field of the empty pattern with the angles of a pattern on the sites `S`. -/
noncomputable def GasData.seeCrv {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]
    (Pt : Finset (Seed m 𝒟.L)) (S : Finset (TorusSite (m * 𝒟.L))) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (Z : GasData.Field M m 𝒟.L) : GasData.Field M m 𝒟.L :=
  WithLp.toLp 2 fun xa => if xa ∈ S ×ˢ (Finset.univ : Finset (Fin M.dim)) then
    Real.sqrt 𝒟.b * (𝒟.ang m Pt V u Z xa.1 xa.2 - 𝒟.mean m ∅ V u xa.1 xa.2) else 0

lemma see_crv_ang {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (m : ℕ) [NeZero m] (hb : 0 < 𝒟.b)
    (Pt : Finset (Seed m 𝒟.L)) (S : Finset (TorusSite (m * 𝒟.L))) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (Z : GasData.Field M m 𝒟.L) {x : TorusSite (m * 𝒟.L)} (hx : x ∈ S) :
    𝒟.ang m ∅ V u (𝒟.seeCrv m Pt S V u Z) x = 𝒟.ang m Pt V u Z x := by
  funext a
  have h1 : 𝒟.seeCrv m Pt S V u Z (x, a) =
      Real.sqrt 𝒟.b * (𝒟.ang m Pt V u Z x a - 𝒟.mean m ∅ V u x a) := by
    show (if (x, a) ∈ S ×ˢ (Finset.univ : Finset (Fin M.dim)) then _ else (0 : ℝ)) = _
    rw [ite_eq_left (Finset.mem_product.mpr ⟨hx, Finset.mem_univ a⟩)]
  show (if x ∈ 𝒟.hole m ∅ then _ else _) = _
  rw [ite_eq_right (see_not_hole_empty m x), h1, Real.sqrt_inv, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hb).ne']
  ring

/-- The rate of a letter along the curve. -/
lemma see_env_arith {E B s N d : ℝ} (hE : 10 ^ 18 ≤ E) (hB : 1 ≤ B) (hs : 1 ≤ s) (hN : N * d ≤ E * s) : 40320 * (8 * B) ^ 8 * (1 + N * d * (2 * E) * (E * B)) ≤ (E * B * s) ^ 9 := by
  have hE1 : 1 ≤ E := by linarith
  have h1 : 1 + N * d * (2 * E) * (E * B) ≤ 3 * (E ^ 3 * B * s) := by
    have h2 : N * d * (2 * E) * (E * B) ≤ E * s * (2 * E) * (E * B) := by gcongr
    have h3 : 1 ≤ E ^ 3 * B * s := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE1) hB) hs
    nlinarith
  calc 40320 * (8 * B) ^ 8 * (1 + N * d * (2 * E) * (E * B)) ≤ 40320 * (8 * B) ^ 8 * (3 * (E ^ 3 * B * s)) := by gcongr
    _ = (40320 * 8 ^ 8 * 3) * (E ^ 3 * B ^ 9 * s) := by ring
    _ ≤ E * (E ^ 3 * B ^ 9 * s) := by gcongr; exact le_trans (by norm_num) hE
    _ = E ^ 4 * B ^ 9 * s ^ 1 := by ring
    _ ≤ E ^ 9 * B ^ 9 * s ^ 9 := by gcongr <;> norm_num
    _ = _ := by ring

include hM hT hd0 hd0_lt hσ in
/-- **Vertices, defects, input and observation defaults.** -/
theorem see_env_jet : GasRegime M hM T ch K d0 σ fun 𝒟 => 𝒟.SeeAtomJet 9 fun m _ => 𝒟.SeeIsEnv m := by
  refine ((((see_exc_jet M hM T hT ch K).and (ang_along M hM T hT ch K hd0 hd0_lt hσ)).and
    ((mean_along M hM T hT ch K hd0 hd0_lt hσ).and (letter_envelope M hM T hT ch K hd0 hd0_lt hσ))).and
    (((see_reg hT).and (see_exa_scales M hM T hT ch K)).and
      (see_const (fun _ => (M.dim : ℝ)) fun _ _ _ _ _ _ _ => rfl))).mono ?_
  rintro 𝒟 ⟨⟨⟨h1, h2⟩, h3, hlet⟩, ⟨hreg, h𝒟⟩, hdim⟩ m _ hm Γ hAdm hout V B r v hv u Z tag hon α hα hlive henv
  obtain ⟨hl, -, hp1, hR1, hR3, ht0, ht'0, hpe, -⟩ := see_nums hreg
  obtain ⟨hb, hbt, -⟩ := see_sqrt_b hreg
  have hl1 : (1 : ℝ) ≤ 𝒟.ell := by linarith
  have hB1 := hv.one_le
  have hEB : 0 ≤ Real.exp 𝒟.p * B := by positivity
  set Pt := patOf Γ with hPt
  set A := 𝒟.seeRd m Γ with hA
  set S := 𝒟.seeAng m α with hS
  have hfree : 𝒟.Free m Pt α := hAdm.1 α hα
  have hsub : 𝒟.supp m α ⊆ 𝒟.hull m Γ := Finset.subset_biUnion_of_mem _ hα
  have hSX : ∀ x ∈ S, ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 4 → Y ∈ 𝒟.hull m Γ := fun x hx Y hY =>
    hsub (see_ang_interior m h𝒟 hx hY)
  have hRe : (𝒟.R : ℝ) ≤ Real.exp 𝒟.p := by
    have h4 := see_ell_pow hreg (n := 3) (by norm_num)
    have h5 : 𝒟.ell ^ 3 ≤ 𝒟.ell * 𝒟.ell ^ 3 := le_mul_of_one_le_left (by positivity) hl1
    linarith
  have hRB : (𝒟.R : ℝ) * B ≤ Real.exp 𝒟.p * B := mul_le_mul_of_nonneg_right hRe (by linarith)
  have hmv0 : moveCfg M 𝒟.T v 0 V = V := moveCfg_zero v V
  -- the curve of fields
  let ζ : (Fin r → ℝ) → GasData.Field M m 𝒟.L := fun θ =>
    𝒟.seeCrv m Pt S (moveCfg M 𝒟.T v θ V) u (𝒟.seeFld m Pt A (moveCfg M 𝒟.T v θ V) u Z)
  have hform : (fun θ : Fin r → ℝ => 𝒟.atomVal m (4 * 𝒟.t') Pt (moveCfg M 𝒟.T v θ V) u tag
      (𝒟.seeFld m Pt A (moveCfg M 𝒟.T v θ V) u Z) α) = fun θ =>
      𝒟.atomVal m (4 * 𝒟.t') ∅ (moveCfg M 𝒟.T v θ V) u tag (ζ θ) α := funext fun θ =>
    see_reduce m h𝒟 _ tag henv hfree fun x hx => see_crv_ang m hb Pt S _ u _ hx
  -- angles of the pattern along the move
  have jang : ∀ x ∈ S, ∀ a, SeeJet (fun θ : Fin r → ℝ => 𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u
      (𝒟.seeFld m Pt A (moveCfg M 𝒟.T v θ V) u Z) x a -
        𝒟.ang m Pt (moveCfg M 𝒟.T v 0 V) u (𝒟.seeFld m Pt A (moveCfg M 𝒟.T v 0 V) u Z) x a)
      (2 * (4 * 𝒟.R ^ 9 * 𝒟.t)) (Real.exp 𝒟.p * B) := by
    intro x hx a
    have hR9 : (𝒟.R : ℝ) ≤ (𝒟.R : ℝ) ^ 9 := le_self_pow₀ hR1 (by norm_num)
    have j0 : SeeJet (fun θ : Fin r → ℝ => 𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u 0 x a) (4 * 𝒟.R ^ 9 * 𝒟.t)
        (Real.exp 𝒟.p * B) :=
      ((see_jet_of (h2 m hm Pt x _ (hSX x hx) B hB1 r v hv.dir V hv.small u)).apply a).mono (by positivity)
        (by nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) 𝒟.R) 9]) (by positivity) hRB
    by_cases hxh : x ∈ 𝒟.hole m Pt
    · have h6 : ∀ V' Z', 𝒟.ang m Pt V' u Z' x a = 𝒟.ang m Pt V' u 0 x a := fun V' Z' => by
        unfold GasData.ang; rw [ite_eq_left hxh, ite_eq_left hxh]
      simp only [h6]
      exact j0.sub_start hEB
    · by_cases hxA : x ∈ A
      · have j1 := (h1 m hm _ V B r v hv u x (hSX x hx _ (by rw [torusSiteDist_self]; exact Nat.zero_le _))
          fun y hy => by rw [Finset.mem_singleton.mp hy]; exact hon x hxA).2.apply a
        have h7 : ∀ θ : Fin r → ℝ, 𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u
            (𝒟.seeFld m Pt A (moveCfg M 𝒟.T v θ V) u Z) x a =
            𝒟.chart.psi (𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x) a := fun θ => by
          rw [see_ang_fld m hb hxA hxh]
        simp only [h7]
        exact (j1.mono (by positivity) (by gcongr) hEB le_rfl).sub_start hEB
      · have h8 : ∀ θ : Fin r → ℝ, 𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u
            (𝒟.seeFld m Pt A (moveCfg M 𝒟.T v θ V) u Z) x a =
            𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u 0 x a + Real.sqrt 𝒟.b⁻¹ * Z (x, a) := fun θ => by
          have h9 : 𝒟.seeFld m Pt A (moveCfg M 𝒟.T v θ V) u Z (x, a) = Z (x, a) := by
            show (if x ∈ 𝒟.hole m Pt then (0 : ℝ) else if x ∈ A then _ else Z (x, a)) = _
            simp only [hxh, hxA, ite_false]
          unfold GasData.ang
          rw [ite_eq_right hxh, ite_eq_right hxh, h9]
          simp
        simp only [h8, add_sub_add_right_eq_sub]
        exact j0.sub_start hEB
  have jmean : ∀ x ∈ S, ∀ a, SeeJet (fun θ : Fin r → ℝ => 𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x a -
      𝒟.mean m ∅ (moveCfg M 𝒟.T v 0 V) u x a) (2 * (𝒟.R ^ 9 * 𝒟.t)) (Real.exp 𝒟.p * B) := fun x hx a =>
    (((see_jet_of (h3 m hm x _ (hSX x hx) B hB1 r v hv.dir V hv.small u)).apply a).mono (by positivity) le_rfl
      (by positivity) hRB).sub_start hEB
  -- the curve minus its start
  have hsize : Real.sqrt 𝒟.b * (2 * (4 * 𝒟.R ^ 9 * 𝒟.t) + 2 * (𝒟.R ^ 9 * 𝒟.t)) ≤ 2 * Real.exp 𝒟.p := by
    have hR9 : (𝒟.R : ℝ) ^ 9 ≤ 𝒟.ell ^ 27 := by
      calc (𝒟.R : ℝ) ^ 9 ≤ (𝒟.ell ^ 3) ^ 9 := pow_le_pow_left₀ (by linarith) hR3 9
        _ = _ := by ring
    have h6 := see_ell_pow hreg (n := 27) (by norm_num)
    calc Real.sqrt 𝒟.b * (2 * (4 * 𝒟.R ^ 9 * 𝒟.t) + 2 * (𝒟.R ^ 9 * 𝒟.t)) = Real.sqrt 𝒟.b * 𝒟.t * (10 * 𝒟.R ^ 9) := by ring
      _ ≤ 2 * 𝒟.p * (10 * 𝒟.ell ^ 27) := mul_le_mul hbt (by linarith) (by positivity) (by linarith)
      _ ≤ 𝒟.p ^ 2 := by
          have h7 : 20 * 𝒟.ell ^ 27 ≤ 𝒟.p := le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h6
          nlinarith
      _ ≤ 2 * Real.exp 𝒟.p := by linarith [Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ 𝒟.p)]
  let N : ℝ := ((S ×ˢ (Finset.univ : Finset (Fin M.dim))).card : ℝ)
  have jdiff : SeeJet (fun θ => ζ θ - ζ 0) (N * (2 * Real.exp 𝒟.p)) (Real.exp 𝒟.p * B) := by
    have h10 := see_jet_field (S := S ×ˢ (Finset.univ : Finset (Fin M.dim)))
      (f := fun xa θ => Real.sqrt 𝒟.b * ((𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u
        (𝒟.seeFld m Pt A (moveCfg M 𝒟.T v θ V) u Z) xa.1 xa.2 -
        𝒟.ang m Pt (moveCfg M 𝒟.T v 0 V) u (𝒟.seeFld m Pt A (moveCfg M 𝒟.T v 0 V) u Z) xa.1 xa.2) -
        (𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u xa.1 xa.2 - 𝒟.mean m ∅ (moveCfg M 𝒟.T v 0 V) u xa.1 xa.2)))
      (a := 2 * Real.exp 𝒟.p) (D := Real.exp 𝒟.p * B) (by positivity) hEB fun xa hxa => by
        have hx := (Finset.mem_product.mp hxa).1
        refine (((jang xa.1 hx xa.2).sub (jmean xa.1 hx xa.2)).const_mul (Real.sqrt 𝒟.b)).mono (by positivity) ?_
          hEB le_rfl
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hsize
    refine h10.congr (Filter.Eventually.of_forall fun θ => ?_)
    ext xa
    have hζv : ∀ θ, ζ θ xa = if xa ∈ S ×ˢ (Finset.univ : Finset (Fin M.dim)) then
        Real.sqrt 𝒟.b * (𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u (𝒟.seeFld m Pt A (moveCfg M 𝒟.T v θ V) u Z) xa.1 xa.2 -
          𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u xa.1 xa.2) else 0 := fun _ => rfl
    change ζ θ xa - ζ 0 xa = _
    by_cases hxa : xa ∈ S ×ˢ (Finset.univ : Finset (Fin M.dim))
    · rw [hζv, hζv, ite_eq_left hxa, ite_eq_left hxa]
      refine Eq.trans ?_ (ite_eq_left hxa).symm
      ring
    · rw [hζv, hζv, ite_eq_right hxa, ite_eq_right hxa, sub_zero]
      exact (ite_eq_right hxa).symm
  have hζs : ContDiffAt ℝ 8 ζ 0 := by
    have h11 := jdiff.1.add (contDiffAt_const (c := ζ 0))
    simpa using h11
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set D : ℝ := 1 + N * (2 * Real.exp 𝒟.p) * (Real.exp 𝒟.p * B) with hDdef
  have hD0 : 0 ≤ N * (2 * Real.exp 𝒟.p) * (Real.exp 𝒟.p * B) := by positivity
  have hE1 : 1 ≤ Real.exp 𝒟.p := by linarith
  have hEB1 : 1 ≤ Real.exp 𝒟.p * B := one_le_mul_of_one_le_of_one_le hE1 hB1
  have hζD : r ≤ 8 → ∀ j, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j ζ 0‖ ≤ D ^ j := by
    intro hr j hj1 hj
    have h12 : iteratedFDeriv ℝ j (fun θ => ζ θ - ζ 0) 0 = iteratedFDeriv ℝ j ζ 0 := by
      have h5 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := j) (f := ζ) (g := fun _ => ζ 0) (x := 0)
        (hζs.of_le (by exact_mod_cast hj)) contDiffAt_const
      rw [show (fun θ => ζ θ - ζ 0) = ζ - fun _ => ζ 0 from rfl, h5, iteratedFDeriv_const_of_ne (by omega)]
      simp
    rw [← h12]
    refine (jdiff.2 hr j hj).trans ?_
    by_cases hN1 : N = 0
    · rw [hN1, zero_mul, zero_mul]; positivity
    have hN2 : 1 ≤ N := by
      have : 1 ≤ (S ×ˢ (Finset.univ : Finset (Fin M.dim))).card :=
        Nat.one_le_iff_ne_zero.mpr fun h0 => hN1 (by simp only [N, h0, Nat.cast_zero])
      show (1 : ℝ) ≤ ((S ×ˢ (Finset.univ : Finset (Fin M.dim))).card : ℝ)
      exact_mod_cast this
    have hN3 : 1 ≤ N * (2 * Real.exp 𝒟.p) := one_le_mul_of_one_le_of_one_le hN2 (by linarith)
    calc N * (2 * Real.exp 𝒟.p) * (Real.exp 𝒟.p * B) ^ j
        ≤ (N * (2 * Real.exp 𝒟.p)) ^ j * (Real.exp 𝒟.p * B) ^ j := by
          gcongr; exact le_self_pow₀ hN3 (by omega)
      _ = (N * (2 * Real.exp 𝒟.p) * (Real.exp 𝒟.p * B)) ^ j := (mul_pow _ _ j).symm
      _ ≤ D ^ j := pow_le_pow_left₀ hD0 (by linarith) j
  -- the second half of the envelope
  have hcov : ¬α.IsCov := by cases α <;> first | exact absurd henv not_false | exact not_false
  have hseed : ∀ s, α ≠ .seed s := by rintro s rfl; exact henv
  have hE : SeeEnv 𝒟 m (𝒟.supp m α) (fun V Z => 𝒟.atomVal m (4 * 𝒟.t') ∅ V u tag Z α)
      (fun Z => 𝒟.maj m α / 2 * Real.exp (𝒟.growth m α * 𝒟.fieldSq m α Z)) := by
    intro B' hB' r' v' z' hv' hz' V' hV' Z'
    obtain ⟨h13, h14⟩ := (hlet m hm α hcov hseed).2 B' hB' r' v' z' hv' hz' V' hV' u tag Z'
    exact ⟨h13, fun hr => (h14 hr).trans (le_of_eq (by ring))⟩
  have hmaj : 0 ≤ 𝒟.maj m α := see_maj_nonneg hreg m α
  have hsmall : SmallOnTorus M m (4 * 𝒟.t') (𝒟.supp m α) V := fun e he1 he2 => hv.small e (hsub he1) (hsub he2)
  have jcurve := see_env_curve m hE ht'0 hp1 hB1 (fun k Y hY => hv.dir k Y (hsub hY)) hsmall hζs
    (by linarith : (1 : ℝ) ≤ D) hζD (by positivity)
  rw [hform]
  -- the growth at the start of the curve
  have hgrow : 𝒟.growth m α * 𝒟.fieldSq m α (ζ 0) ≤ 𝒟.growth m α * 𝒟.fieldSq m α (𝒟.seeFld m Pt A V u Z) := by
    have hfar : (∀ x ∈ S, ¬𝒟.near m Pt 14 {x}) →
        𝒟.fieldSq m α (ζ 0) ≤ 𝒟.fieldSq m α (𝒟.seeFld m Pt A V u Z) := by
      intro hno
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun a _ => ?_
      by_cases hx : x ∈ S
      · have hxh : x ∉ 𝒟.hole m Pt := see_not_hole m (r' := 14) (s := 0) (Finset.mem_singleton_self x)
          (by rw [torusSiteDist_self]) (by omega) (by exact_mod_cast hno x hx)
        have hx4 : ¬𝒟.near m Pt 4 {x} := fun h15 => hno x hx (by
          have := see_near_step m (r := 4) (r' := 14) (s := 0) (Finset.mem_singleton_self x)
            (by rw [torusSiteDist_self]) (by omega) (by exact_mod_cast h15)
          exact_mod_cast this)
        have h16 : ζ 0 (x, a) = 𝒟.seeFld m Pt A V u Z (x, a) := by
          show (if (x, a) ∈ S ×ˢ (Finset.univ : Finset (Fin M.dim)) then _ else (0 : ℝ)) = _
          rw [ite_eq_left (Finset.mem_product.mpr ⟨hx, Finset.mem_univ a⟩)]
          simp only [hmv0]
          unfold GasData.ang
          rw [ite_eq_right hxh, see_mean_far m h𝒟 hx4, add_sub_cancel_left, Real.sqrt_inv,
            mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hb).ne']
        rw [h16]
      · have h16 : ζ 0 (x, a) = 0 := by
          show (if (x, a) ∈ S ×ˢ (Finset.univ : Finset (Fin M.dim)) then _ else (0 : ℝ)) = _
          exact ite_eq_right fun h17 => hx (Finset.mem_product.mp h17).1
        rw [h16, zero_pow two_ne_zero]; exact sq_nonneg _
    have hone : ∀ {B : Finset (TorusSite (m * 𝒟.L))}, S = B → ¬𝒟.near m Pt 14 B → ∀ x ∈ S, ¬𝒟.near m Pt 14 {x} :=
      fun {B} hSB hn x hx h15 => hn (by
        have := see_near_step m (r := 14) (r' := 14) (s := 0) (B := B) (by rw [← hSB]; exact hx)
          (by rw [torusSiteDist_self]) (by omega) (by exact_mod_cast h15)
        exact_mod_cast this)
    cases α with
    | edge e => exact mul_le_mul_of_nonneg_left (hfar (hone rfl hfree)) (by simp only [GasData.growth]; positivity)
    | noise Y => exact mul_le_mul_of_nonneg_left (hfar (hone rfl hfree)) (by simp only [GasData.growth]; positivity)
    | vac i => simp only [GasData.growth, zero_mul, le_refl]
    | defect E => simp only [GasData.growth, zero_mul, le_refl]
    | outTail E J far => simp only [GasData.growth, zero_mul, le_refl]
    | _ => exact absurd henv not_false
  have hsz : 𝒟.seeSize m α = 𝒟.maj m α / 2 := by
    unfold GasData.seeSize
    rw [ite_eq_right hcov, ite_eq_right fun ⟨s, hs⟩ => hseed s hs]
  refine jcurve.mono (by positivity) ?_ (by positivity) ?_
  · rw [hsz]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have := see_grow_nonneg 𝒟 m α (𝒟.seeFld m Pt A V u Z)
    linarith
  -- the rate
  set s : ℝ := 1 + (𝒟.loadOf m Γ : ℝ) with hs
  have hs1 : 1 ≤ s := by have := Nat.cast_nonneg (α := ℝ) (𝒟.loadOf m Γ); linarith
  have hNle : (S.card : ℝ) * M.dim ≤ Real.exp 𝒟.p * s := by
    have h18 : (S.card : ℝ) ≤ 𝒟.ell ^ 12 * s := by
      refine le_trans ?_ (see_above_card m hreg Γ)
      exact_mod_cast Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hSX x hx _ (by rw [torusSiteDist_self]; exact Nat.zero_le _)⟩
    have h19 := see_ell_pow hreg (n := 12) (by norm_num)
    calc (S.card : ℝ) * M.dim ≤ 𝒟.ell ^ 12 * s * 𝒟.ell := by gcongr
      _ = 𝒟.ell * 𝒟.ell ^ 12 * s := by ring
      _ ≤ Real.exp 𝒟.p * s := by gcongr; linarith
  have hNeq : N = S.card * M.dim := by
    simp only [N, Finset.card_product, Finset.card_univ, Fintype.card_fin]; push_cast; ring
  have hE18 : (10 : ℝ) ^ 18 ≤ Real.exp 𝒟.p := by
    have h20 := see_ell_pow hreg (n := 2) (by norm_num)
    have h21 : (10 : ℝ) ^ 18 ≤ 𝒟.ell * 𝒟.ell ^ 2 := by
      calc (10 : ℝ) ^ 18 = 10 ^ 6 * (10 ^ 6) ^ 2 := by norm_num
        _ ≤ _ := by gcongr
    linarith
  have hrate := see_env_arith (B := B) (s := s) hE18 hB1 hs1 hNle
  have hf : 1 ≤ 1 + 𝒟.seeFldOn m (𝒟.hull m Γ) (𝒟.seeFld m Pt A V u Z) := by
    linarith [see_fldOn_nonneg 𝒟 m (𝒟.hull m Γ) (𝒟.seeFld m Pt A V u Z)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hf)
  rw [hDdef, hNeq]
  exact hrate

end

end PCMMassGap
