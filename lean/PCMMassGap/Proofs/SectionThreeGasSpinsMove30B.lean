-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSpinsAng30B
import Mathlib

/-!
# Section 3, the gas of one step: regions, regime and the fine spins of the empty pattern

* `spin_regime`: the relations between the scales and the chart, in the order of `GasRegime`.
* `spin_bond_free`: the bonds that a selected row reads are no seeds.
* `spin_move`: a fine spin of the empty pattern along moved output spins and a moved field.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ContDiff Topology
open Classical Filter

variable {M : PCMGroupRep}

/-- The relations between the scales, together with the chart of the data. -/
theorem spin_regime (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts) (d0 σ : ℝ)
    (A : ∀ L : ℕ, ScalarBlockOperatorFamily smoothL5Profile1D L → ℝ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => 𝒟.Nums T K (max 1 (A 𝒟.L 𝒟.fam)) 1 ∧ 𝒟.SpinChartEq ch := by
  refine (gas_nums M hM T ch K d0 σ 1 A).and ?_
  exact ⟨1, 0, one_pos, fun W D _ _ δ hδ hδ_le => ⟨16, le_rfl, fun L hL neL _ _ fam _ _ B =>
    ⟨0, 0, fun Cadm P _ _ => ⟨0, fun H' _ h lists _ _ b _ _ S _ N _ ρ g => rfl⟩⟩⟩⟩

/-- Derivatives of an affine map. -/
lemma spin_affine_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (J : E →L[ℝ] F) (c : F) (x : E) {D s : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s) (hJ : ‖J‖ ≤ D * s)
    {j : ℕ} (hj : 1 ≤ j) : ‖iteratedFDeriv ℝ j (fun θ => c + J θ) x‖ ≤ D ^ j * s := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hfd : fderiv ℝ (fun θ => c + J θ) = fun _ => J := funext fun x => (J.hasFDerivAt.const_add c).fderiv
  rw [← norm_iteratedFDeriv_fderiv, hfd]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [norm_iteratedFDeriv_zero, zero_add, pow_one]; exact hJ
  · rw [iteratedFDeriv_const_of_ne hn.ne', Pi.zero_apply, norm_zero]; positivity

namespace GasData

variable {σ : ℝ} {𝒟 : GasData M σ} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {K : O4Consts} {A : ℝ}
  {n : ℕ} {m : ℕ} [NeZero m]

/-! ### 1. Regions -/

lemma spin_aff_region (hD : 𝒟.Nums T K A n) (hA : 100 ≤ A) : 𝒟.spinAffRange + 1 ≤ 𝒟.R' / 8 := by
  have h1 : 100 ≤ 𝒟.R' := by exact_mod_cast hA.trans hD.A_le_R'
  have h2 := hD.R_le
  have h3 : kernelRange 𝒟.R / 𝒟.L ≤ 𝒟.R / 1000 := Nat.div_le_self _ _
  unfold spinAffRange
  omega

lemma spin_mean_region (hD : 𝒟.Nums T K A n) (hA : 100 ≤ A) : 4 * kernelRange 𝒟.R + 5 ≤ 𝒟.R' / 4 := by
  have h1 : 100 ≤ 𝒟.R' := by exact_mod_cast hA.trans hD.A_le_R'
  have h2 := hD.R_le
  unfold kernelRange
  omega

/-- The bonds that a selected row reads are no seeds. -/
lemma spin_bond_free (hD : 𝒟.Nums T K A n) (hA : 5 * (𝒟.L : ℝ) ≤ A) {Pt : Finset (Seed m 𝒟.L)} {i : Row m 𝒟.L}
    (hsel : 𝒟.selRow m Pt i) {z : TorusSite m} (hz : torusSiteDist m z (refRow i) ≤ 𝒟.spinAffRange) (d : Bool) :
    (.inr (.inr (z, d)) : Seed m 𝒟.L) ∉ Pt := by
  intro hmem
  obtain ⟨x, hx⟩ := 𝒟.exists_rowCell m i
  refine hsel _ hmem ⟨x, hx, blockCorner m 𝒟.L z, ?_, ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, blockOf_corner (m := m) (L := 𝒟.L) z⟩)
  · have h1 := torusL1Dist_corner (m := m) (L := 𝒟.L) x
    rw [𝒟.block_rowCell m hx] at h1
    have h2 := torusL1Dist_corner_corner (m := m) (L := 𝒟.L) (refRow i) z
    have h3 := torusL1Dist_triangle (m * 𝒟.L) x (blockCorner m 𝒟.L (refRow i)) (blockCorner m 𝒟.L z)
    have h4 : torusL1Dist m (refRow i) z ≤ (𝒟.spinAffRange : ℝ) := by
      rw [torusL1Dist_symm, torusL1Dist_eq_cast]; exact_mod_cast hz
    have h5 : 𝒟.L * 𝒟.spinAffRange ≤ 2 * kernelRange 𝒟.R + 3 * 𝒟.L := by
      have h6 := Nat.mul_div_le (kernelRange 𝒟.R) 𝒟.L
      unfold spinAffRange
      nlinarith
    have h5' : (𝒟.L : ℝ) * 𝒟.spinAffRange ≤ 2 * kernelRange 𝒟.R + 3 * 𝒟.L := by exact_mod_cast h5
    have h6 : (𝒟.L : ℝ) * torusL1Dist m (refRow i) z ≤ 𝒟.L * 𝒟.spinAffRange :=
      mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    have h7 : 5 * (𝒟.L : ℝ) ≤ 𝒟.R := hA.trans hD.A_le_R
    have h8 : 2 * (kernelRange 𝒟.R : ℝ) ≤ 𝒟.R := by
      have : 2 * kernelRange 𝒟.R ≤ 𝒟.R := by unfold kernelRange; omega
      exact_mod_cast this
    have h9 : (0 : ℝ) ≤ 𝒟.R := Nat.cast_nonneg _
    linarith

/-! ### 2. The fine spins of the empty pattern -/

lemma spin_ang_zero_hole (𝒟 : GasData M σ) (m : ℕ) [NeZero m] {Pt : Finset (Seed m 𝒟.L)} (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) {x : TorusSite (m * 𝒟.L)} (hx : x ∈ 𝒟.hole m Pt) :
    𝒟.ang m Pt V u 0 x = 𝒟.holeAngle m Pt V u x := by
  funext a; unfold ang; rw [ite_eq_left hx]

lemma spin_ang_zero_ext (𝒟 : GasData M σ) (m : ℕ) [NeZero m] {Pt : Finset (Seed m 𝒟.L)} (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) {x : TorusSite (m * 𝒟.L)} (hx : x ∉ 𝒟.hole m Pt) :
    𝒟.ang m Pt V u 0 x = 𝒟.mean m Pt V u x := by
  funext a; unfold ang; rw [ite_eq_right hx, PiLp.zero_apply, mul_zero, add_zero]

lemma spin_ang_empty_eq (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (Z : Field M m 𝒟.L) (x : TorusSite (m * 𝒟.L)) :
    𝒟.ang m ∅ V u Z x = 𝒟.mean m ∅ V u x + Real.sqrt 𝒟.b⁻¹ • fun a => Z (x, a) := by
  funext a; unfold ang; rw [hole_empty, ite_eq_right (Finset.notMem_empty x)]; rfl

lemma spin_spins_empty_eq (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (Z : Field M m 𝒟.L) (x : TorusSite (m * 𝒟.L)) :
    𝒟.spins m ∅ V u Z x = expG M 𝒟.T (𝒟.ang m ∅ V u Z x) * V (blockOfFine m 𝒟.L x) := by
  unfold spins; rw [hole_empty, ite_eq_right (Finset.notMem_empty x)]

/-- **A fine spin along moved output spins and a moved field**, from the derivatives of its prediction. -/
theorem spin_move (hT : IsLieFrame M T) (ch : LieChart M T) (K : O4Consts) (σ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ 𝒟 : GasData M σ, 𝒟.Nums T K C 1 → ∀ (m : ℕ) [NeZero m] (x : TorusSite (m * 𝒟.L)) (B : ℝ), 1 ≤ B →
      ∀ (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ) (z : Fin r → Field M m 𝒟.L),
        (∀ k, ∑ a, v k (blockOfFine m 𝒟.L x) a ^ 2 ≤ (𝒟.t' * B) ^ 2) →
        (∀ k, ∑ a, z k (x, a) ^ 2 ≤ (𝒟.p * B) ^ 2) →
        ∀ (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (Z : Field M m 𝒟.L),
          (ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => 𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x) 0 ∧
            (r ≤ 8 → ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun θ : Fin r → ℝ =>
              𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x) 0‖ ≤ (𝒟.R * B) ^ j * (𝒟.R ^ 9 * 𝒟.t))) →
          ∃ y : (Fin r → ℝ) → EuclideanSpace ℝ (Fin M.dim), ContDiffAt ℝ 8 y 0 ∧ y 0 = 0 ∧
            (∀ᶠ θ in 𝓝 0, 𝒟.spins m ∅ (moveCfg M 𝒟.T v θ V) u (Z + ∑ k, θ k • z k) x =
              expG M 𝒟.T (y θ) * 𝒟.spins m ∅ V u Z x) ∧
            (r ≤ 8 → ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j y 0‖ ≤
              (𝒟.R ^ 12 * B * Real.exp (𝒟.R * ‖𝒟.ang m ∅ V u Z x‖)) ^ j * 𝒟.t) := by
  obtain ⟨C, hC1, hlog⟩ := LogCurve.spin_log_curve hT ch
  refine ⟨C + 16, by linarith, fun 𝒟 hD m _ x B hB r v z hv hz V u Z ⟨hμ, hμD⟩ => ?_⟩
  have hAR := hD.A_le_R
  have hR16 : (16 : ℝ) ≤ 𝒟.R := by linarith
  have hR1 : (1 : ℝ) ≤ 𝒟.R := by linarith
  have ht0 := hD.t_pos
  have ht'0 := hD.t'_pos
  have ht1 : 𝒟.t ≤ 1 := by
    have h1 := hD.spin_t_small.2
    have h2 : 1 * 𝒟.t ≤ (C + 16) * 𝒟.t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
    linarith
  set Y := blockOfFine m 𝒟.L x with hY
  let J₁ : (Fin r → ℝ) →L[ℝ] (Fin M.dim → ℝ) := spinMv fun k => v k Y
  let J₂ : (Fin r → ℝ) →L[ℝ] (Fin M.dim → ℝ) := Real.sqrt 𝒟.b⁻¹ • spinMv fun k a => z k (x, a)
  let c₀ : Fin M.dim → ℝ := Real.sqrt 𝒟.b⁻¹ • fun a => Z (x, a)
  let μ : (Fin r → ℝ) → Fin M.dim → ℝ := fun θ => 𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x
  let ν : (Fin r → ℝ) → Fin M.dim → ℝ := fun θ => c₀ + J₂ θ
  have hν : ContDiffAt ℝ 8 ν 0 := (contDiff_const.add J₂.contDiff).contDiffAt
  let ξ : (Fin r → ℝ) → Fin M.dim → ℝ := μ + ν
  have hξ : ContDiffAt ℝ 8 ξ 0 := hμ.add hν
  have hw : ContDiffAt ℝ 8 (fun θ => J₁ θ) 0 := J₁.contDiff.contDiffAt
  have hw0 : J₁ 0 = 0 := map_zero _
  have hang : ∀ θ, 𝒟.ang m ∅ (moveCfg M 𝒟.T v θ V) u (Z + ∑ k, θ k • z k) x = ξ θ := fun θ => by
    rw [spin_ang_empty_eq]
    change _ = 𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x + (c₀ + J₂ θ)
    congr 1
    have h1 : (fun a => (Z + ∑ k, θ k • z k) (x, a)) = (fun a => Z (x, a)) + spinMv (fun k a => z k (x, a)) θ := by
      funext a
      rw [Pi.add_apply, spin_mv_apply]
      simp [WithLp.ofLp_sum, Finset.sum_apply]
    rw [h1, smul_add]
    rfl
  have hξ0 : ξ 0 = 𝒟.ang m ∅ V u Z x := by
    rw [← hang 0, moveCfg_zero]
    congr 1
    simp
  have hspin : ∀ θ, 𝒟.spins m ∅ (moveCfg M 𝒟.T v θ V) u (Z + ∑ k, θ k • z k) x =
      expG M T (ξ θ) * expG M T (J₁ θ) * V Y := fun θ => by
    rw [spin_spins_empty_eq, hang, spin_moveCfg_apply, ← mul_assoc, hD.T_eq]
  have hspin0 : 𝒟.spins m ∅ V u Z x = expG M T (ξ 0) * V Y := by
    rw [spin_spins_empty_eq, ← hξ0, hD.T_eq]
  -- the logarithm, once bounds of the derivatives are known
  have main : ∀ D s : ℝ, 0 ≤ D → 0 < s → s ≤ 1 →
      (∀ i : ℕ, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i ξ 0‖ ≤ D ^ i * s) →
      (∀ i : ℕ, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i (fun θ => J₁ θ) 0‖ ≤ D ^ i * s) →
      ∃ y : (Fin r → ℝ) → EuclideanSpace ℝ (Fin M.dim), ContDiffAt ℝ 8 y 0 ∧ y 0 = 0 ∧
        (∀ᶠ θ in 𝓝 0, 𝒟.spins m ∅ (moveCfg M 𝒟.T v θ V) u (Z + ∑ k, θ k • z k) x =
          expG M 𝒟.T (y θ) * 𝒟.spins m ∅ V u Z x) ∧ ∀ i : ℕ, 1 ≤ i → i ≤ 8 →
          ‖iteratedFDeriv ℝ i y 0‖ ≤ C * Real.exp (C * ‖ξ 0‖) * D ^ i * s := by
    intro D s hD0 hs hs1 h1 h2
    obtain ⟨y, hy, hy0, hye, hyD⟩ := hlog 0 ξ (fun θ => J₁ θ) hξ hw hw0 D s hD0 hs hs1 h1 h2
    refine ⟨y, hy, hy0, ?_, hyD⟩
    filter_upwards [hye] with θ hθ
    rw [hspin, hspin0, hθ, hD.T_eq, mul_assoc]
  by_cases hr : r ≤ 8
  · have hr' : (r : ℝ) ≤ 8 := by exact_mod_cast hr
    have hs0 : 0 ≤ 𝒟.t' * B := by positivity
    have hp0 : 0 ≤ 𝒟.p * B := mul_nonneg hD.p_pos.le (by linarith)
    have hJ₁ : ‖J₁‖ ≤ 16 * B * 𝒟.t := by
      refine (spin_mv_norm _ hs0 fun k a => spin_abs_le hs0 (hv k) a).trans ?_
      calc (r : ℝ) * (𝒟.t' * B) ≤ 8 * (2 * 𝒟.t * B) := by
            have := hD.t'_le
            gcongr
        _ = _ := by ring
    have hJ₂ : ‖J₂‖ ≤ 16 * B * 𝒟.t := by
      refine (norm_smul_le (Real.sqrt 𝒟.b⁻¹) (spinMv fun k a => z k (x, a))).trans ?_
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h1 := spin_mv_norm (fun k a => z k (x, a)) hp0 fun k a => spin_abs_le hp0 (hz k) a
      calc Real.sqrt 𝒟.b⁻¹ * ‖spinMv fun k a => z k (x, a)‖ ≤ Real.sqrt 𝒟.b⁻¹ * (8 * (𝒟.p * B)) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) (Real.sqrt_nonneg _)
            exact mul_le_mul_of_nonneg_right hr' hp0
        _ = 8 * B * (Real.sqrt 𝒟.b⁻¹ * 𝒟.p) := by ring
        _ ≤ 8 * B * (2 * 𝒟.t) := mul_le_mul_of_nonneg_left hD.noise (by positivity)
        _ = _ := by ring
    have hR10 : (𝒟.R : ℝ) ≤ 𝒟.R ^ 10 := le_self_pow₀ hR1 (by norm_num)
    have hR11 : 2 * (𝒟.R : ℝ) ^ 10 ≤ 𝒟.R ^ 11 := by
      calc 2 * (𝒟.R : ℝ) ^ 10 ≤ 𝒟.R * 𝒟.R ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    have hlin : ∀ i : ℕ, 1 ≤ i → (16 * B) ^ i ≤ (𝒟.R ^ 10 * B) ^ i := fun i _ =>
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hR16.trans hR10) (by linarith)) i
    have h11 : (𝒟.R : ℝ) ^ 10 * B ≤ 𝒟.R ^ 11 * B :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR1 (by norm_num)) (by linarith)
    obtain ⟨y, hy, hy0, hye, hyD⟩ := main (𝒟.R ^ 11 * B) 𝒟.t (by positivity) ht0 ht1 (fun i hi1 hi => by
        have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hi
        change ‖iteratedFDeriv ℝ i (μ + ν) 0‖ ≤ _
        rw [iteratedFDeriv_add_apply (hμ.of_le hi') (hν.of_le hi')]
        have h1 : ‖iteratedFDeriv ℝ i μ 0‖ ≤ (𝒟.R ^ 10 * B) ^ i * 𝒟.t := by
          refine (hμD hr i hi).trans ?_
          have h2 : (𝒟.R : ℝ) ^ 9 ≤ (𝒟.R ^ 9) ^ i := le_self_pow₀ (one_le_pow₀ hR1) (by omega)
          calc (𝒟.R * B) ^ i * (𝒟.R ^ 9 * 𝒟.t) ≤ (𝒟.R * B) ^ i * ((𝒟.R ^ 9) ^ i * 𝒟.t) := by gcongr
            _ = _ := by rw [← mul_assoc, ← mul_pow]; congr 2; ring
        have h3 : ‖iteratedFDeriv ℝ i ν 0‖ ≤ (𝒟.R ^ 10 * B) ^ i * 𝒟.t :=
          (spin_affine_deriv J₂ c₀ 0 (by positivity) ht0.le hJ₂ hi1).trans
            (mul_le_mul_of_nonneg_right (hlin i hi1) ht0.le)
        refine (norm_add_le _ _).trans ((add_le_add h1 h3).trans ?_)
        have h4 : 2 * (𝒟.R ^ 10 * B) ^ i ≤ (𝒟.R ^ 11 * B) ^ i := by
          calc 2 * (𝒟.R ^ 10 * B) ^ i ≤ 2 ^ i * (𝒟.R ^ 10 * B) ^ i :=
                mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two (by omega)) (by positivity)
            _ = (2 * 𝒟.R ^ 10 * B) ^ i := by rw [← mul_pow]; congr 1; ring
            _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hR11 (by linarith)) i
        calc _ = 2 * (𝒟.R ^ 10 * B) ^ i * 𝒟.t := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h4 ht0.le)
      (fun i hi1 _ => by
        have h1 := spin_affine_deriv J₁ 0 0 (by positivity) ht0.le hJ₁ hi1
        simp only [zero_add] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right ((hlin i hi1).trans
          (pow_le_pow_left₀ (by positivity) h11 i)) ht0.le))
    refine ⟨y, hy, hy0, hye, fun _ j hj1 hj => (hyD j hj1 hj).trans ?_⟩
    rw [hξ0]
    set a := ‖𝒟.ang m ∅ V u Z x‖ with ha
    have ha0 : 0 ≤ a := norm_nonneg _
    have h1 : C * Real.exp (C * a) ≤ 𝒟.R * Real.exp (𝒟.R * a) := by
      have hCR : C ≤ 𝒟.R := by linarith
      gcongr
    have h2 : 1 ≤ 𝒟.R * Real.exp (𝒟.R * a) := by
      have := Real.one_le_exp (by positivity : 0 ≤ 𝒟.R * a)
      nlinarith
    calc C * Real.exp (C * a) * (𝒟.R ^ 11 * B) ^ j * 𝒟.t
        ≤ (𝒟.R * Real.exp (𝒟.R * a)) ^ j * (𝒟.R ^ 11 * B) ^ j * 𝒟.t := by
          have h3 := h1.trans (le_self_pow₀ h2 (by omega : j ≠ 0))
          gcongr
      _ = _ := by rw [← mul_pow]; congr 2; ring
  · -- more than eight parameters: smoothness only
    obtain ⟨D, hD1, hDb⟩ := LogCurve.spin_common fun k =>
      max ‖iteratedFDeriv ℝ k ξ 0‖ ‖iteratedFDeriv ℝ k (fun θ => J₁ θ) 0‖
    obtain ⟨y, hy, hy0, hye, -⟩ := main D 1 (by linarith) one_pos le_rfl
      (fun i hi1 hi => by
        rw [mul_one]
        exact ((le_max_left _ _).trans (hDb i hi)).trans (le_self_pow₀ hD1 (by omega)))
      (fun i hi1 hi => by
        rw [mul_one]
        exact ((le_max_right _ _).trans (hDb i hi)).trans (le_self_pow₀ hD1 (by omega)))
    exact ⟨y, hy, hy0, hye, fun h => absurd h hr⟩

end GasData

end PCMMassGap
