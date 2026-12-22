-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededExc30B
import Mathlib

/-!
# Section 3, families with seeds: a letter of the empty pattern along a curve of fields

The second half of `letter_envelope` bounds the derivatives of a letter along straight directions of the output spins and of the
field. Here the field moves along a smooth curve.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (m : ℕ) [NeZero m]

/-- The second half of `letter_envelope` for one letter, for functions of the output spins and the field. -/
def SeeEnv {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (X : Finset (TorusSite m))
    (F : TorusConfig M m → GasData.Field M m 𝒟.L → ℝ) (A : GasData.Field M m 𝒟.L → ℝ) : Prop :=
  ∀ (B : ℝ), 1 ≤ B → ∀ (r : ℕ)
    (v : Fin r → TorusSite m → Fin M.dim → ℝ) (z : Fin r → GasData.Field M m 𝒟.L),
    (∀ i, ∀ Y ∈ X, ∑ a, v i Y a ^ 2 ≤ (𝒟.t' * B) ^ 2) →
    (∀ i x, blockOfFine m 𝒟.L x ∈ X → ∑ a, z i (x, a) ^ 2 ≤ (𝒟.p * B) ^ 2) →
    ∀ V : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.t') X V → ∀ Z,
      ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => F (moveCfg M 𝒟.T v θ V) (Z + ∑ i, θ i • z i)) 0 ∧
      (r ≤ 8 → |iteratedFDeriv ℝ r (fun θ : Fin r → ℝ =>
        F (moveCfg M 𝒟.T v θ V) (Z + ∑ i, θ i • z i)) 0 (fun i => Pi.single i 1)| ≤ B ^ 8 * A Z)

section Joint

variable {X : Finset (TorusSite m)} {F : TorusConfig M m → GasData.Field M m 𝒟.L → ℝ}
  {A : GasData.Field M m 𝒟.L → ℝ} {V : TorusConfig M m} {r : ℕ}

/-- The letter as a function of the parameters and of the field. -/
noncomputable def seeJoint (𝒟 : GasData M σ) (F : TorusConfig M m → GasData.Field M m 𝒟.L → ℝ)
    (v : Fin r → TorusSite m → Fin M.dim → ℝ) (V : TorusConfig M m) (Z : GasData.Field M m 𝒟.L)
    (w : (Fin r → ℝ) × GasData.Field M m 𝒟.L) : ℝ := F (moveCfg M 𝒟.T v w.1 V) (Z + w.2)

omit [NeZero m] in
/-- On finitely many directions this is the function of `SeeEnv`. -/
lemma seeJoint_sum (v : Fin r → TorusSite m → Fin M.dim → ℝ) (V : TorusConfig M m) (Z : GasData.Field M m 𝒟.L)
    {n : ℕ} (w : Fin n → (Fin r → ℝ) × GasData.Field M m 𝒟.L) (θ : Fin n → ℝ) :
    seeJoint m 𝒟 F v V Z (∑ k, θ k • w k) =
      F (moveCfg M 𝒟.T (fun k Y a => ∑ j, (w k).1 j * v j Y a) θ V) (Z + ∑ k, θ k • (w k).2) := by
  unfold seeJoint
  have h1 : (∑ k, θ k • w k).1 = fun j => ∑ k, θ k * (w k).1 j := by
    funext j; simp [Prod.fst_sum, Finset.sum_apply]
  have h2 : (∑ k, θ k • w k).2 = ∑ k, θ k • (w k).2 := by simp [Prod.snd_sum]
  rw [h1, h2, moveCfg_linear v (fun k => (w k).1) θ V]

omit [NeZero m] in
/-- Mixed directions of the output spins. -/
lemma see_mix_dir {v : Fin r → TorusSite m → Fin M.dim → ℝ} {s : ℝ}
    (hv : ∀ k, ∀ Y ∈ X, ∑ a, v k Y a ^ 2 ≤ s ^ 2) (c : Fin r → ℝ) {Y : TorusSite m} (hY : Y ∈ X) :
    ∑ a, (∑ j, c j * v j Y a) ^ 2 ≤ (‖c‖ * (r * s)) ^ 2 := by
  have h1 : ∀ a, (∑ j, c j * v j Y a) ^ 2 ≤ (∑ j, c j ^ 2) * ∑ j, v j Y a ^ 2 := fun a =>
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h2 : ∑ j, c j ^ 2 ≤ r * ‖c‖ ^ 2 := by
    calc ∑ j, c j ^ 2 ≤ ∑ _j : Fin r, ‖c‖ ^ 2 := Finset.sum_le_sum fun j _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm c j) 2
      _ = _ := by simp
  have h3 : ∑ a, ∑ j, v j Y a ^ 2 ≤ r * s ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ j, ∑ a, v j Y a ^ 2 ≤ ∑ _j : Fin r, s ^ 2 := Finset.sum_le_sum fun j _ => hv j Y hY
      _ = _ := by simp
  calc ∑ a, (∑ j, c j * v j Y a) ^ 2 ≤ ∑ a, (∑ j, c j ^ 2) * ∑ j, v j Y a ^ 2 := Finset.sum_le_sum fun a _ => h1 a
    _ = (∑ j, c j ^ 2) * ∑ a, ∑ j, v j Y a ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (r * ‖c‖ ^ 2) * (r * s ^ 2) := mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        sq_nonneg _) (by positivity)
    _ = _ := by ring

lemma see_field_dir (z : GasData.Field M m 𝒟.L) (x : TorusSite (m * 𝒟.L)) : ∑ a, z (x, a) ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun x => ∑ a, z (x, a) ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ x)

/-- Joint smoothness. -/
lemma see_joint_smooth (hE : SeeEnv 𝒟 m X F A) (ht : 0 < 𝒟.t') (hp : 0 < 𝒟.p) {v : Fin r → TorusSite m → Fin M.dim → ℝ}
    {s : ℝ} (hs : 0 ≤ s) (hv : ∀ k, ∀ Y ∈ X, ∑ a, v k Y a ^ 2 ≤ s ^ 2) (hV : SmallOnTorus M m (4 * 𝒟.t') X V)
    (Z : GasData.Field M m 𝒟.L) : ContDiffAt ℝ 8 (seeJoint m 𝒟 F v V Z) 0 := by
  let E := (Fin r → ℝ) × GasData.Field M m 𝒟.L
  let b := Module.finBasis ℝ E
  set n := Module.finrank ℝ E
  -- one bound for all basis vectors
  set B : ℝ := 1 + ∑ k, ‖(b k).1‖ * (r * s) / 𝒟.t' + ∑ k, ‖(b k).2‖ / 𝒟.p with hB
  have h1 : ∀ k, 0 ≤ ‖(b k).1‖ * (r * s) / 𝒟.t' := fun k => by positivity
  have h2 : ∀ k, 0 ≤ ‖(b k).2‖ / 𝒟.p := fun k => by positivity
  have hB1 : 1 ≤ B := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => h1 k
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => h2 k
    linarith
  have hB2 : ∀ k, ‖(b k).1‖ * (r * s) ≤ 𝒟.t' * B := fun k => by
    have h3 := Finset.single_le_sum (fun k _ => h1 k) (Finset.mem_univ k)
    have h4 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => h2 k
    rw [← div_le_iff₀' ht]; linarith
  have hB3 : ∀ k, ‖(b k).2‖ ≤ 𝒟.p * B := fun k => by
    have h3 := Finset.single_le_sum (fun k _ => h2 k) (Finset.mem_univ k)
    have h4 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => h1 k
    rw [← div_le_iff₀' hp]; linarith
  have h5 := (hE B hB1 n (fun k Y a => ∑ j, (b k).1 j * v j Y a) (fun k => (b k).2)
    (fun k Y hY => (see_mix_dir m hv _ hY).trans (pow_le_pow_left₀ (by positivity) (hB2 k) 2))
    (fun k x _ => (see_field_dir m _ x).trans (pow_le_pow_left₀ (norm_nonneg _) (hB3 k) 2)) V hV Z).1
  let P : E →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (b.equivFun : E →ₗ[ℝ] (Fin n → ℝ))
  have h6 : seeJoint m 𝒟 F v V Z = (fun θ : Fin n → ℝ => F (moveCfg M 𝒟.T
      (fun k Y a => ∑ j, (b k).1 j * v j Y a) θ V) (Z + ∑ k, θ k • (b k).2)) ∘ P := by
    funext w
    have h7 : w = ∑ k, (P w) k • b k := (b.sum_equivFun w).symm
    conv_lhs => rw [h7]
    exact seeJoint_sum m v V Z b (P w)
  rw [h6]
  refine ContDiffAt.comp (0 : E) ?_ P.contDiff.contDiffAt
  rw [map_zero]; exact h5

/-- Joint bounds of the derivatives. -/
lemma see_joint_bound (hE : SeeEnv 𝒟 m X F A) (ht : 0 < 𝒟.t') (hp : 1 ≤ 𝒟.p) {v : Fin r → TorusSite m → Fin M.dim → ℝ}
    {B : ℝ} (hB : 1 ≤ B) (hr : r ≤ 8) (hv : ∀ k, ∀ Y ∈ X, ∑ a, v k Y a ^ 2 ≤ (𝒟.t' * B) ^ 2)
    (hV : SmallOnTorus M m (4 * 𝒟.t') X V) (Z : GasData.Field M m 𝒟.L) (hA : 0 ≤ A Z) {n : ℕ} (hn : n ≤ 8) :
    ‖iteratedFDeriv ℝ n (seeJoint m 𝒟 F v V Z) 0‖ ≤ (8 * B) ^ 8 * A Z := by
  have hsm := see_joint_smooth m hE ht (by linarith) (by positivity) hv hV Z
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w => ?_
  let w' : Fin n → (Fin r → ℝ) × GasData.Field M m 𝒟.L := fun k => ‖w k‖⁻¹ • w k
  have hw' : ∀ k, ‖w' k‖ ≤ 1 := fun k => by
    simp only [w', norm_smul, norm_inv, norm_norm]; exact inv_mul_le_one
  have hw : w = fun k => ‖w k‖ • w' k := by
    funext k
    by_cases h0 : w k = 0
    · simp [w', h0]
    · simp only [w', smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]
  let g : (Fin n → ℝ) →L[ℝ] (Fin r → ℝ) × GasData.Field M m 𝒟.L :=
    ∑ k : Fin n, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).smulRight (w' k)
  have hg : ∀ θ, g θ = ∑ k, θ k • w' k := fun θ => by simp [g]
  have hg0 : g 0 = 0 := map_zero g
  have hsingle : ∀ k : Fin n, g (Pi.single k 1) = w' k := fun k => by
    rw [hg, Finset.sum_eq_single k (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
      (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same, one_smul]
  have hcomp : seeJoint m 𝒟 F v V Z ∘ g = fun θ : Fin n → ℝ => F (moveCfg M 𝒟.T
      (fun k Y a => ∑ j, (w' k).1 j * v j Y a) θ V) (Z + ∑ k, θ k • (w' k).2) := by
    funext θ
    simp only [Function.comp, hg]
    exact seeJoint_sum m v V Z w' θ
  have hB0 : 0 ≤ B := by linarith
  have h1 := (hE (8 * B) (by linarith) n (fun k Y a => ∑ j, (w' k).1 j * v j Y a) (fun k => (w' k).2)
    (fun k Y hY => (see_mix_dir m hv _ hY).trans (pow_le_pow_left₀ (by positivity) (by
      have h2 : ‖(w' k).1‖ ≤ 1 := (norm_fst_le _).trans (hw' k)
      have h3 : (r : ℝ) ≤ 8 := by exact_mod_cast hr
      calc ‖(w' k).1‖ * (r * (𝒟.t' * B)) ≤ 1 * (8 * (𝒟.t' * B)) := by gcongr
        _ = _ := by ring) 2))
    (fun k x _ => (see_field_dir m _ x).trans (pow_le_pow_left₀ (norm_nonneg _) (by
      have h2 : ‖(w' k).2‖ ≤ 1 := (norm_snd_le _).trans (hw' k)
      nlinarith) 2)) V hV Z).2 hn
  rw [← hcomp, iteratedFDeriv_comp_linear_at g (by rw [hg0]; exact hsm) hn, hg0,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] at h1
  simp only [hsingle] at h1
  conv_lhs => rw [hw]
  rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm,
    abs_of_nonneg (Finset.prod_nonneg fun k _ => norm_nonneg (w k))]
  exact mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun k _ => norm_nonneg (w k))

end Joint

/-- **A letter along a curve of fields.** The output spins move along straight directions of size `t' B`, the field along a curve
`ζ` with rates `D`. -/
theorem see_env_curve {X : Finset (TorusSite m)} {F : TorusConfig M m → GasData.Field M m 𝒟.L → ℝ}
    {A : GasData.Field M m 𝒟.L → ℝ} (hE : SeeEnv 𝒟 m X F A) (ht : 0 < 𝒟.t') (hp : 1 ≤ 𝒟.p) {V : TorusConfig M m}
    {r : ℕ} {v : Fin r → TorusSite m → Fin M.dim → ℝ} {B : ℝ} (hB : 1 ≤ B)
    (hv : ∀ k, ∀ Y ∈ X, ∑ a, v k Y a ^ 2 ≤ (𝒟.t' * B) ^ 2) (hV : SmallOnTorus M m (4 * 𝒟.t') X V)
    {ζ : (Fin r → ℝ) → GasData.Field M m 𝒟.L} (hζ : ContDiffAt ℝ 8 ζ 0) {D : ℝ} (hD : 1 ≤ D)
    (hζD : r ≤ 8 → ∀ j, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j ζ 0‖ ≤ D ^ j) (hA : 0 ≤ A (ζ 0)) :
    SeeJet (fun θ => F (moveCfg M 𝒟.T v θ V) (ζ θ)) (A (ζ 0)) (40320 * (8 * B) ^ 8 * D) := by
  let c : (Fin r → ℝ) → (Fin r → ℝ) × GasData.Field M m 𝒟.L := fun θ => (θ, ζ θ - ζ 0)
  have hc0 : c 0 = 0 := by simp [c]
  have hcs : ContDiffAt ℝ 8 c 0 := contDiffAt_id.prodMk (hζ.sub contDiffAt_const)
  have hform : (fun θ => F (moveCfg M 𝒟.T v θ V) (ζ θ)) = seeJoint m 𝒟 F v V (ζ 0) ∘ c := by
    funext θ
    simp [seeJoint, c]
  have hsm := see_joint_smooth m hE ht (by linarith) (by positivity) hv hV (ζ 0)
  rw [hform]
  refine ⟨ContDiffAt.comp 0 (by rw [hc0]; exact hsm) hcs, fun hr j hj => ?_⟩
  have hB8 : 1 ≤ (8 * B) ^ 8 := one_le_pow₀ (by linarith)
  -- the derivatives of the curve
  have hcD : ∀ i, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i c 0‖ ≤ D ^ i := by
    intro i hi1 hi
    have h1 : iteratedFDeriv ℝ i c 0 = (iteratedFDeriv ℝ i (fun θ : Fin r → ℝ => θ) 0).prod
        (iteratedFDeriv ℝ i (fun θ => ζ θ - ζ 0) 0) :=
      iteratedFDeriv_prodMk ((contDiffAt_id (𝕜 := ℝ) (n := 8)).of_le (by exact_mod_cast hi))
        ((hζ.sub contDiffAt_const).of_le (by exact_mod_cast hi)) le_rfl
    rw [h1, ContinuousMultilinearMap.opNorm_prod]
    refine max_le ?_ ?_
    · have h2 := SeeJet.linear (f := ContinuousLinearMap.id ℝ (Fin r → ℝ)) (a := 1) (D := 1)
        ContinuousLinearMap.norm_id_le zero_le_one zero_le_one (by norm_num)
      have h3 := h2.2 hr i hi
      rw [one_pow, mul_one] at h3
      exact h3.trans (one_le_pow₀ hD)
    · have h4 : iteratedFDeriv ℝ i (fun θ => ζ θ - ζ 0) 0 = iteratedFDeriv ℝ i ζ 0 := by
        have h5 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := i) (f := ζ) (g := fun _ => ζ 0) (x := 0)
          (hζ.of_le (by exact_mod_cast hi)) contDiffAt_const
        rw [show (fun θ => ζ θ - ζ 0) = ζ - fun _ => ζ 0 from rfl, h5, iteratedFDeriv_const_of_ne (by omega)]
        simp
      rw [h4]; exact hζD hr i hi1 hi
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · -- the value
    have h5 := (hE 1 le_rfl 0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) V hV
      (ζ 0)).2 (Nat.zero_le _)
    rw [iteratedFDeriv_zero_apply, one_pow, one_mul] at h5
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_eq_abs]
    simp only [Function.comp, hc0, seeJoint, Prod.fst_zero, Prod.snd_zero, add_zero]
    rw [moveCfg_zero]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h5
    rwa [show moveCfg M 𝒟.T (fun i : Fin 0 => i.elim0) 0 V = V from moveCfg_zero _ V] at h5
  · have h6 := norm_iteratedFDeriv_comp_le_at (g := seeJoint m 𝒟 F v V (ζ 0)) (u := c) (x := 0)
      (by rw [hc0]; exact hsm) hcs hj (C := (8 * B) ^ 8 * A (ζ 0)) (D := D)
      (fun i hi => by rw [hc0]; exact see_joint_bound m hE ht hp hB hr hv hV (ζ 0) hA (hi.trans hj))
      fun i hi1 hi => hcD i hi1 (hi.trans hj)
    refine h6.trans ?_
    have h7 : (j.factorial : ℝ) ≤ 40320 := by exact_mod_cast (Nat.factorial_le hj : j.factorial ≤ Nat.factorial 8)
    have h8 : 40320 * (8 * B) ^ 8 ≤ (40320 * (8 * B) ^ 8) ^ j :=
      le_self_pow₀ (by linarith) (by omega)
    calc (j.factorial : ℝ) * ((8 * B) ^ 8 * A (ζ 0)) * D ^ j ≤ 40320 * ((8 * B) ^ 8 * A (ζ 0)) * D ^ j := by gcongr
      _ = A (ζ 0) * (40320 * (8 * B) ^ 8 * D ^ j) := by ring
      _ ≤ A (ζ 0) * ((40320 * (8 * B) ^ 8) ^ j * D ^ j) := by gcongr
      _ = _ := by rw [← mul_pow]

end PCMMassGap
