-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvOldCalc30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsAlong30B
public import PCMMassGap.Proofs.SectionThreeGasDefs30B
public import PCMMassGap.Proofs.SectionThreeExtractSplit30B
public import PCMMassGap.Proofs.SectionThreeLogCurve30B
import Mathlib

/-!
# Section 3, the gas of one step: functions of two spins along curves

`EnvoY`: a curve `exp(y θ)` of spins of the scale `t`. Along two such curves the pairing of the ratio of two spins with
a fixed matrix, the squared chord and the smooth cutoff of a chord have eight derivatives, each at the cost of a
constant of the group.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ContDiff Topology
open Classical Filter

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- A curve of coordinates that starts at zero: the derivatives of order `j ≥ 1` are at most `D ^ j * t`. -/
def EnvoY {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ} (y : E → EuclideanSpace ℝ (Fin d)) (θ₀ : E)
    (D t : ℝ) : Prop :=
  ContDiffAt ℝ 8 y θ₀ ∧ y θ₀ = 0 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j y θ₀‖ ≤ D ^ j * t

open Extract (sandwich Two unitMat coordMat) in
/-- The derivatives of `(ξ, ζ) ↦ ⟨B, exp(ξ) ρ(u) exp(-ζ)⟩` at zero are bounded uniformly in `u`. -/
lemma envo_sandwich_deriv (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ u : M.G, ∀ j ≤ 8,
      ‖iteratedFDeriv ℝ j (sandwich T B (M.ρ u)) 0‖ ≤ C := by
  let D : ℕ → ℝ := fun r => ∑ k, ‖iteratedFDeriv ℝ r (sandwich T B (unitMat _ k)) 0‖
  have hD : ∀ r, 0 ≤ D r := fun r => Finset.sum_nonneg fun k _ => norm_nonneg _
  refine ⟨1 + ∑ r ∈ Finset.range 9, D r, le_add_of_nonneg_right (Finset.sum_nonneg fun r _ => hD r),
    fun u j hj => ?_⟩
  have h9 : D j ≤ ∑ r ∈ Finset.range 9, D r :=
    Finset.single_le_sum (f := D) (fun r _ => hD r) (Finset.mem_range.mpr (by omega))
  have e1 : sandwich T B (M.ρ u) = fun p => ∑ k, coordMat (M.ρ u) k * sandwich T B (unitMat _ k) p :=
    funext fun p => Extract.sandwich_sum B (M.ρ u) p
  have hk : ∀ k, ContDiffAt ℝ j (sandwich T B (unitMat _ k)) 0 := fun k =>
    ((Extract.contDiff_sandwich T B _).of_le le_top).contDiffAt
  refine le_trans ?_ (h9.trans (le_add_of_nonneg_left zero_le_one))
  rw [e1, iteratedFDeriv_fun_sum_apply fun k _ => contDiffAt_const.mul (hk k)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have h5 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := j) (a := coordMat (M.ρ u) k) (hk k)
  have h6 : (fun p => coordMat (M.ρ u) k * sandwich T B (unitMat _ k) p) =
      coordMat (M.ρ u) k • sandwich T B (unitMat _ k) := rfl
  rw [h6, h5, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Extract.abs_coordMat_le _ k)

/-- Derivatives of positive order do not see a constant. -/
lemma envo_deriv_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x₀ : E}
    (hf : ContDiffAt ℝ 8 f x₀) (c : ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 8) :
    iteratedFDeriv ℝ j (fun x => f x - c) x₀ = iteratedFDeriv ℝ j f x₀ := by
  have h3 := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := j) (x := x₀) (f := f) (g := fun _ : E => -c)
    (hf.of_le (by exact_mod_cast hj)) contDiffAt_const
  rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero] at h3
  exact h3

/-- Two curves of coordinates as one curve of pairs, with derivatives in units of `t`. -/
lemma envo_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ} {θ₀ : E}
    {y₁ y₂ : E → EuclideanSpace ℝ (Fin d)} {D t : ℝ} (hD : 0 ≤ D) (ht : 0 < t) (h₁ : EnvoY y₁ θ₀ D t)
    (h₂ : EnvoY y₂ θ₀ D t) :
    ContDiffAt ℝ 8 (fun θ => t⁻¹ • ((WithLp.ofLp (y₁ θ), WithLp.ofLp (y₂ θ)) : (Fin d → ℝ) × (Fin d → ℝ))) θ₀ ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j
        (fun θ => t⁻¹ • ((WithLp.ofLp (y₁ θ), WithLp.ofLp (y₂ θ)) : (Fin d → ℝ) × (Fin d → ℝ))) θ₀‖ ≤ (2 * D) ^ j := by
  let P : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))
  have hP : ∀ w, ‖P w‖ ≤ ‖w‖ := fun w => by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => ?_
    exact PiLp.norm_apply_le w a
  let ι₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) × (Fin d → ℝ) := (ContinuousLinearMap.inl ℝ _ _).comp P
  let ι₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) × (Fin d → ℝ) := (ContinuousLinearMap.inr ℝ _ _).comp P
  have hι₁ : ‖ι₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul]
    change ‖((P w, 0) : (Fin d → ℝ) × (Fin d → ℝ))‖ ≤ _
    rw [Prod.norm_def, norm_zero]; exact max_le (hP w) (norm_nonneg _)
  have hι₂ : ‖ι₂‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul]
    change ‖((0, P w) : (Fin d → ℝ) × (Fin d → ℝ))‖ ≤ _
    rw [Prod.norm_def, norm_zero]; exact max_le (norm_nonneg _) (hP w)
  have hform : (fun θ => t⁻¹ • ((WithLp.ofLp (y₁ θ), WithLp.ofLp (y₂ θ)) : (Fin d → ℝ) × (Fin d → ℝ))) =
      t⁻¹ • (ι₁ ∘ y₁ + ι₂ ∘ y₂) := by
    funext θ
    simp only [Pi.smul_apply, Pi.add_apply, Function.comp]
    congr 1
    change _ = ((P (y₁ θ), 0) : (Fin d → ℝ) × (Fin d → ℝ)) + (0, P (y₂ θ))
    rw [Prod.mk_add_mk, add_zero, zero_add]; rfl
  have c₁ : ContDiffAt ℝ 8 (ι₁ ∘ y₁) θ₀ := ι₁.contDiff.contDiffAt.comp θ₀ h₁.1
  have c₂ : ContDiffAt ℝ 8 (ι₂ ∘ y₂) θ₀ := ι₂.contDiff.contDiffAt.comp θ₀ h₂.1
  rw [hform]
  have c₁₂ : ContDiffAt ℝ 8 (ι₁ ∘ y₁ + ι₂ ∘ y₂) θ₀ := c₁.add c₂
  refine ⟨contDiffAt_const.smul c₁₂, fun j hj1 hj => ?_⟩
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj
  rw [iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := j) (a := t⁻¹) (f := ι₁ ∘ y₁ + ι₂ ∘ y₂) (c₁₂.of_le hj'),
    iteratedFDeriv_add_apply (c₁.of_le hj') (c₂.of_le hj'), norm_smul, norm_inv, Real.norm_of_nonneg ht.le,
    inv_mul_le_iff₀ ht]
  have b₁ := ι₁.norm_iteratedFDeriv_comp_left h₁.1 hj'
  have b₂ := ι₂.norm_iteratedFDeriv_comp_left h₂.1 hj'
  have e₁ := h₁.2.2 j hj1 hj
  have e₂ := h₂.2.2 j hj1 hj
  have h2 : (2 : ℝ) ≤ 2 ^ j := le_self_pow₀ one_le_two (by omega)
  have hDj : 0 ≤ D ^ j * t := mul_nonneg (pow_nonneg hD j) ht.le
  calc _ ≤ ‖iteratedFDeriv ℝ j (ι₁ ∘ y₁) θ₀‖ + ‖iteratedFDeriv ℝ j (ι₂ ∘ y₂) θ₀‖ := norm_add_le _ _
    _ ≤ D ^ j * t + D ^ j * t := add_le_add
        (b₁.trans ((mul_le_of_le_one_left (norm_nonneg _) hι₁).trans e₁))
        (b₂.trans ((mul_le_of_le_one_left (norm_nonneg _) hι₂).trans e₂))
    _ = 2 * (D ^ j * t) := by ring
    _ ≤ 2 ^ j * (D ^ j * t) := mul_le_mul_of_nonneg_right h2 hDj
    _ = t * (2 * D) ^ j := by rw [mul_pow]; ring

open Extract (sandwich Two) in
/-- **The pairing of a fixed matrix with the ratio of two moved spins.** The derivatives of positive order have the
scale `t`. -/
lemma envo_pair (hT : IsLieFrame M T) (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ₀ : E) (y₁ y₂ : E → EuclideanSpace ℝ (Fin M.dim))
      (D t : ℝ), 0 ≤ D → 0 < t → t ≤ 1 → EnvoY y₁ θ₀ D t → EnvoY y₂ θ₀ D t → ∀ u v : M.G,
      ContDiffAt ℝ 8 (fun θ => frobInner B (M.ρ (expG M T (y₁ θ) * u) * (M.ρ (expG M T (y₂ θ) * v))ᴴ)) θ₀ ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j
        (fun θ => frobInner B (M.ρ (expG M T (y₁ θ) * u) * (M.ρ (expG M T (y₂ θ) * v))ᴴ)) θ₀‖ ≤ C * t * D ^ j := by
  obtain ⟨C, hC1, hC⟩ := envo_sandwich_deriv (M := M) T B
  have h81 : (1 : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 8)
  refine ⟨2 ^ 8 * ((8 : ℕ).factorial * C), ?_, ?_⟩
  · have : (1 : ℝ) ≤ (8 : ℕ).factorial * C := by nlinarith
    nlinarith
  intro E _ _ θ₀ y₁ y₂ D t hD ht ht1 h₁ h₂ u v
  set G : Two M → ℝ := sandwich T B (M.ρ (u * v⁻¹)) with hGdef
  have hG : ContDiff ℝ 8 G := (Extract.contDiff_sandwich T B _).of_le le_top
  let c : E → Two M := fun θ => t⁻¹ • ((WithLp.ofLp (y₁ θ), WithLp.ofLp (y₂ θ)) : Two M)
  obtain ⟨hc, hcD⟩ := envo_two hD ht h₁ h₂
  change ContDiffAt ℝ 8 c θ₀ at hc
  have hc0 : c θ₀ = 0 := by
    change t⁻¹ • ((WithLp.ofLp (y₁ θ₀), WithLp.ofLp (y₂ θ₀)) : Two M) = 0
    rw [h₁.2.1, h₂.2.1]
    simp
  let S : Two M →L[ℝ] Two M := t • ContinuousLinearMap.id ℝ _
  have hS : ‖S‖ ≤ t := ContinuousLinearMap.opNorm_le_bound _ ht.le fun w => by
    change ‖t • w‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg ht.le]
  let H : Two M → ℝ := fun w => (G ∘ S) w - G 0
  have hGS : ContDiff ℝ 8 (G ∘ S) := hG.comp S.contDiff
  have hH : ContDiffAt ℝ 8 H (c θ₀) := (hGS.sub contDiff_const).contDiffAt
  have hform : (fun θ => frobInner B (M.ρ (expG M T (y₁ θ) * u) * (M.ρ (expG M T (y₂ θ) * v))ᴴ)) =
      fun θ => (H ∘ c) θ - (-G 0) := by
    funext θ
    have e1 : S (c θ) = ((WithLp.ofLp (y₁ θ), WithLp.ofLp (y₂ θ)) : Two M) := by
      change t • (t⁻¹ • ((WithLp.ofLp (y₁ θ), WithLp.ofLp (y₂ θ)) : Two M)) = _
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    simp only [Function.comp, H, e1]
    rw [Extract.rho_rel, mul_inv_rev, show expG M T (y₁ θ) * u * (v⁻¹ * (expG M T (y₂ θ))⁻¹) =
      expG M T (y₁ θ) * (u * v⁻¹) * (expG M T (y₂ θ))⁻¹ by group, ← Extract.expG_neg hT, map_mul, map_mul,
      hT.rho_expG, hT.rho_expG, sub_neg_eq_add, sub_add_cancel]
    rfl
  have hHD : ∀ k ≤ 8, ‖iteratedFDeriv ℝ k H (c θ₀)‖ ≤ C * t := by
    intro k hk
    rw [hc0]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [norm_iteratedFDeriv_zero]
      have : H 0 = 0 := by simp [H, S]
      rw [this, norm_zero]; positivity
    · rw [envo_deriv_sub_const hGS.contDiffAt (G 0) hk0 hk]
      have h3 := spin_comp_linear S (x := (0 : Two M)) (g := G) hG.contDiffAt hk
      rw [map_zero] at h3
      refine h3.trans (mul_le_mul (hC _ k hk) ?_ (by positivity) (by linarith))
      calc ‖S‖ ^ k ≤ t ^ k := pow_le_pow_left₀ (norm_nonneg _) hS k
        _ ≤ t ^ 1 := pow_le_pow_of_le_one ht.le ht1 hk0
        _ = t := pow_one t
  have hHc : ContDiffAt ℝ 8 (H ∘ c) θ₀ := hH.comp θ₀ hc
  rw [hform]
  refine ⟨hHc.sub contDiffAt_const, fun j hj1 hj => ?_⟩
  rw [envo_deriv_sub_const hHc (-G 0) hj1 hj]
  refine (norm_iteratedFDeriv_comp_le_at hH hc hj (C := C * t) (D := 2 * D) (fun k hk => hHD k (hk.trans hj))
    fun k hk1 hk => hcD k hk1 (hk.trans hj)).trans ?_
  have h8 : (j.factorial : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.factorial_le hj
  have h28 : (2 : ℝ) ^ j ≤ 2 ^ 8 := pow_le_pow_right₀ one_le_two hj
  have hCt : 0 ≤ C * t := by positivity
  calc (j.factorial : ℝ) * (C * t) * (2 * D) ^ j = (j.factorial : ℝ) * (C * t) * (2 ^ j * D ^ j) := by rw [mul_pow]
    _ ≤ (8 : ℕ).factorial * (C * t) * (2 ^ 8 * D ^ j) := by gcongr
    _ = _ := by ring

/-- The coordinates of the ratio of two close spins have the scale `t`. -/
lemma envo_rel (hT : IsLieFrame M T) (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ₀ : E) (y₁ y₂ : E → EuclideanSpace ℝ (Fin M.dim))
      (D t : ℝ), 0 ≤ D → 0 < t → t ≤ 1 → EnvoY y₁ θ₀ D t → EnvoY y₂ θ₀ D t → ∀ u v : M.G, M.chordDist u v ≤ 4 * t →
      EnvoD (fun θ => frobInner B (M.ρ (expG M T (y₁ θ) * u) * (M.ρ (expG M T (y₂ θ) * v))ᴴ - 1)) θ₀ (C * t) D := by
  obtain ⟨C, hC1, h⟩ := envo_pair hT B
  have hB : 0 ≤ fnorm B := fnorm_nonneg B
  refine ⟨C + fnorm B * 4, by linarith, fun θ₀ y₁ y₂ D t hD ht ht1 h₁ h₂ u v huv => ?_⟩
  obtain ⟨hc, hd⟩ := h θ₀ y₁ y₂ D t hD ht ht1 h₁ h₂ u v
  have hform : (fun θ => frobInner B (M.ρ (expG M T (y₁ θ) * u) * (M.ρ (expG M T (y₂ θ) * v))ᴴ - 1)) =
      fun θ => frobInner B (M.ρ (expG M T (y₁ θ) * u) * (M.ρ (expG M T (y₂ θ) * v))ᴴ) - frobInner B 1 :=
    funext fun θ => spin_inner_sub _ _ _
  refine ⟨by rw [hform]; exact hc.sub contDiffAt_const, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, h₁.2.1, h₂.2.1]
    change ‖frobInner B (M.ρ (expG M T 0 * u) * (M.ρ (expG M T 0 * v))ᴴ - 1)‖ ≤ _
    rw [expG_zero, one_mul, one_mul, Real.norm_eq_abs]
    have h1 := Extract.abs_rel_le_chord (M := M) B (1, 0) (fun z => if z = (0, 0) then v else u)
    unfold Extract.rel at h1
    have h2 : |frobInner B (M.ρ u * (M.ρ v)ᴴ - 1)| ≤ fnorm B * M.chordDist u v := by
      unfold fnorm; simpa using h1
    calc _ ≤ fnorm B * (4 * t) := h2.trans (mul_le_mul_of_nonneg_left huv hB)
      _ ≤ (C + fnorm B * 4) * t := by nlinarith
  · rw [hform, envo_deriv_sub_const hc _ hj0 hj]
    refine (hd j hj0 hj).trans ?_
    have : 0 ≤ D ^ j := pow_nonneg hD j
    gcongr
    linarith

/-- The pairing of two moved spins. -/
lemma envo_trace (hT : IsLieFrame M T) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ₀ : E) (y₁ y₂ : E → EuclideanSpace ℝ (Fin M.dim))
      (D t : ℝ), 0 ≤ D → 0 < t → t ≤ 1 → EnvoY y₁ θ₀ D t → EnvoY y₂ θ₀ D t → ∀ u v : M.G,
      EnvoD (fun θ => frobInner (M.ρ (expG M T (y₁ θ) * u)) (M.ρ (expG M T (y₂ θ) * v))) θ₀ C D := by
  obtain ⟨C, hC1, h⟩ := envo_pair hT 1
  refine ⟨C + M.repDim, by linarith [(Nat.cast_nonneg M.repDim : (0 : ℝ) ≤ _)],
    fun θ₀ y₁ y₂ D t hD ht ht1 h₁ h₂ u v => ?_⟩
  obtain ⟨hc, hd⟩ := h θ₀ y₂ y₁ D t hD ht ht1 h₂ h₁ v u
  have hform : (fun θ => frobInner (M.ρ (expG M T (y₁ θ) * u)) (M.ρ (expG M T (y₂ θ) * v))) =
      fun θ => frobInner 1 (M.ρ (expG M T (y₂ θ) * v) * (M.ρ (expG M T (y₁ θ) * u))ᴴ) := by
    funext θ
    unfold frobInner
    rw [Matrix.conjTranspose_one, one_mul, Matrix.trace_mul_comm]
  have hN : (0 : ℝ) ≤ M.repDim := Nat.cast_nonneg _
  refine ⟨by rw [hform]; exact hc, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_eq_abs]
    refine (abs_frobInner_le _ _).trans ?_
    rw [fnorm_rho, fnorm_rho, Real.mul_self_sqrt hN]
    linarith
  · rw [hform]
    refine (hd j hj0 hj).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hD j))
    nlinarith

/-- The squared chord as a sum over the real coordinates of the ratio. -/
lemma envo_chord_sq (u v : M.G) : M.chordDist u v ^ 2 = ∑ k, frobInner (Extract.unitMat M.repDim k)
    (M.ρ u * (M.ρ v)ᴴ - 1) * frobInner (Extract.unitMat M.repDim k) (M.ρ u * (M.ρ v)ᴴ - 1) := by
  have h3 := chordDist_mul_right M u v v⁻¹
  rw [mul_inv_cancel] at h3
  rw [← h3, Extract.rho_rel]
  set X := M.ρ (u * v⁻¹) - 1 with hX
  have h4 : M.chordDist (u * v⁻¹) 1 ^ 2 = frobNormSq X := by
    rw [chordDist_sq_def, map_one]
  rw [h4, frobNormSq_eq_sum_normSq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h5 : ∀ c : ℂ, frobInner (Matrix.single i j c) X = (starRingEnd ℂ c * X i j).re := fun c => by
    unfold frobInner
    rw [Matrix.conjTranspose_single, Matrix.trace_single_mul]
    rfl
  rw [Fintype.sum_bool]
  simp only [Extract.unitMat, ite_true, Bool.false_eq_true, ite_false, h5]
  rw [Complex.normSq_apply]
  simp
  ring

/-- The squared chord of two moved spins, in units of `t`. -/
lemma envo_chord (hT : IsLieFrame M T) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ₀ : E) (y₁ y₂ : E → EuclideanSpace ℝ (Fin M.dim))
      (D t : ℝ), 0 ≤ D → 0 < t → t ≤ 1 → EnvoY y₁ θ₀ D t → EnvoY y₂ θ₀ D t → ∀ u v : M.G, M.chordDist u v ≤ 4 * t →
      EnvoD (fun θ => M.chordDist (expG M T (y₁ θ) * u) (expG M T (y₂ θ) * v) ^ 2 / t ^ 2) θ₀ C (2 * D) := by
  choose C hC1 h using fun k => envo_rel (M := M) hT (Extract.unitMat M.repDim k)
  refine ⟨1 + ∑ k, C k ^ 2, le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => sq_nonneg _),
    fun θ₀ y₁ y₂ D t hD ht ht1 h₁ h₂ u v huv => ?_⟩
  have h1 := fun k => h k θ₀ y₁ y₂ D t hD ht ht1 h₁ h₂ u v huv
  have h2 := (envo_D_sum Finset.univ (by positivity : 0 ≤ D + D) fun k _ => (h1 k).mul (h1 k) hD hD).const_mul
    (t ^ 2)⁻¹
  have hform : (fun θ => M.chordDist (expG M T (y₁ θ) * u) (expG M T (y₂ θ) * v) ^ 2 / t ^ 2) =
      fun θ => (t ^ 2)⁻¹ * ∑ k, frobInner (Extract.unitMat M.repDim k)
        (M.ρ (expG M T (y₁ θ) * u) * (M.ρ (expG M T (y₂ θ) * v))ᴴ - 1) *
        frobInner (Extract.unitMat M.repDim k)
        (M.ρ (expG M T (y₁ θ) * u) * (M.ρ (expG M T (y₂ θ) * v))ᴴ - 1) := by
    funext θ
    rw [envo_chord_sq, div_eq_inv_mul]
  rw [hform]
  refine h2.mono (by positivity) ?_ (le_of_eq (by ring))
  rw [abs_of_pos (by positivity)]
  have h3 : ∑ k, C k * t * (C k * t) = t ^ 2 * ∑ k, C k ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [h3, inv_mul_cancel_left₀ (by positivity)]
  linarith

/-- Derivatives of a smooth function of one variable on a bounded interval. -/
lemma envo_bdd_derivs {φ : ℝ → ℝ} (hφ : ContDiff ℝ 8 φ) (R : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : ℝ, |w| ≤ R → ∀ j ≤ 8, ‖iteratedFDeriv ℝ j φ w‖ ≤ C := by
  have h1 : ∀ j : ℕ, j ≤ 8 → ∃ B : ℝ, ∀ w ∈ Set.Icc (-R) R, ‖iteratedFDeriv ℝ j φ w‖ ≤ B := fun j hj =>
    isCompact_Icc.exists_bound_of_continuousOn
      (hφ.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn
  choose! B hB using h1
  refine ⟨1 + ∑ j ∈ Finset.range 9, |B j|, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    fun w hw j hj => ?_⟩
  have h2 := Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (by omega : j < 9))
  have h3 := hB j hj w (Set.mem_Icc.mpr (abs_le.mp hw))
  have h4 := le_abs_self (B j)
  linarith

lemma envo_smoothTransition_le (w : ℝ) : |Real.smoothTransition w| ≤ 1 := by
  rw [abs_of_nonneg (Real.smoothTransition.nonneg w)]; exact Real.smoothTransition.le_one w

/-- The smooth cutoff of the chord of two moved spins. -/
lemma envo_cut (hT : IsLieFrame M T) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ₀ : E) (y₁ y₂ : E → EuclideanSpace ℝ (Fin M.dim))
      (D t : ℝ), 0 ≤ D → 0 < t → t ≤ 1 → EnvoY y₁ θ₀ D t → EnvoY y₂ θ₀ D t → ∀ u v : M.G, M.chordDist u v ≤ 4 * t →
      EnvoD (fun θ => chordCut t (M.chordDist (expG M T (y₁ θ) * u) (expG M T (y₂ θ) * v))) θ₀ 1 (C * D) := by
  obtain ⟨C, hC1, h⟩ := envo_chord hT
  let φ : ℝ → ℝ := fun w => Real.smoothTransition ((4 - w) / (15 / 4))
  have hφ : ContDiff ℝ 8 φ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  obtain ⟨C', hC1', h'⟩ := envo_bdd_derivs hφ C
  have h81 : (1 : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 8)
  have hF : (1 : ℝ) ≤ (8 : ℕ).factorial * C' := by nlinarith
  refine ⟨(8 : ℕ).factorial * C' * ((1 + C) * 2), by nlinarith, fun θ₀ y₁ y₂ D t hD ht ht1 h₁ h₂ u v huv => ?_⟩
  have h1 := h θ₀ y₁ y₂ D t hD ht ht1 h₁ h₂ u v huv
  have h2 := envo_D_comp' (φ := φ)
    (f := fun θ => M.chordDist (expG M T (y₁ θ) * u) (expG M T (y₂ θ) * v) ^ 2 / t ^ 2)
    hφ.contDiffAt (h' _ h1.abs_le) h1 (by positivity)
  refine (h2.to_one (envo_smoothTransition_le _) hF (by positivity)).mono (by positivity) le_rfl (le_of_eq (by ring))

/-- A cutoff vanishes near a configuration with a long chord. -/
lemma envo_cut_zero (ch : LieChart M T) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ₀ : E}
    {y₁ y₂ : E → EuclideanSpace ℝ (Fin M.dim)} {D t : ℝ} (ht : 0 < t) (h₁ : EnvoY y₁ θ₀ D t) (h₂ : EnvoY y₂ θ₀ D t)
    {u v : M.G} (huv : 2 * t < M.chordDist u v) :
    (fun θ => chordCut t (M.chordDist (expG M T (y₁ θ) * u) (expG M T (y₂ θ) * v))) =ᶠ[𝓝 θ₀] fun _ => 0 := by
  have hc : ∀ {y : E → EuclideanSpace ℝ (Fin M.dim)}, EnvoY y θ₀ D t → ContinuousAt (fun θ => expG M T (y θ)) θ₀ :=
    fun {y} hy => by
      have h1 : Continuous fun w : EuclideanSpace ℝ (Fin M.dim) => expG M T w :=
        ch.exp_cont.comp (EuclideanSpace.equiv (Fin M.dim) ℝ).continuous
      exact ContinuousAt.comp (f := y) (x := θ₀) h1.continuousAt hy.1.continuousAt
  have h1 : ContinuousAt (fun θ => M.chordDist (expG M T (y₁ θ) * u) (expG M T (y₂ θ) * v)) θ₀ :=
    ContinuousAt.comp (x := θ₀) (f := fun θ => (expG M T (y₁ θ) * u, expG M T (y₂ θ) * v))
      (Extract.continuous_chord M).continuousAt
      (((hc h₁).mul continuousAt_const).prodMk ((hc h₂).mul continuousAt_const))
  have h2 : 2 * t < M.chordDist (expG M T (y₁ θ₀) * u) (expG M T (y₂ θ₀) * v) := by
    rw [h₁.2.1, h₂.2.1]
    change 2 * t < M.chordDist (expG M T 0 * u) (expG M T 0 * v)
    rwa [expG_zero, one_mul, one_mul]
  filter_upwards [h1.eventually (lt_mem_nhds h2)] with θ hθ
  refine Real.smoothTransition.zero_of_nonpos ?_
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num)
  rw [sub_nonpos, le_div_iff₀ (by positivity)]
  nlinarith

/-- The smooth cutoff of an angle. -/
lemma envo_angle (d : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ₀ : E)
    (ξ : E → Fin d → ℝ) (D ρ : ℝ), 0 ≤ D → 0 < ρ → ContDiffAt ℝ 8 ξ θ₀ →
    (∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j ξ θ₀‖ ≤ D ^ j * ρ) → ∑ a, ξ θ₀ a ^ 2 ≤ 2 * ρ ^ 2 →
    EnvoD (fun θ => StepModel.angleCut ρ (ξ θ)) θ₀ 1 (C * D) := by
  let φ : ℝ → ℝ := fun w => Real.smoothTransition (2 - w)
  have hφ : ContDiff ℝ 8 φ := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  obtain ⟨C', hC1', h'⟩ := envo_bdd_derivs hφ (4 * d)
  have h81 : (1 : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 8)
  have hF : (1 : ℝ) ≤ (8 : ℕ).factorial * C' := by nlinarith
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨(8 : ℕ).factorial * C' * ((1 + 4 * d) * 2), by nlinarith, fun θ₀ ξ D ρ hD hρ hξ hξD hξ0 => ?_⟩
  -- the coordinates in units of `ρ`
  have h1 : ∀ a, EnvoD (fun θ => ρ⁻¹ * ξ θ a) θ₀ 2 D := fun a => by
    have hc : ContDiffAt ℝ 8 (fun θ => ξ θ a) θ₀ := contDiffAt_pi.mp hξ a
    refine ⟨contDiffAt_const.mul hc, fun j hj => ?_⟩
    have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj
    change ‖iteratedFDeriv ℝ j (ρ⁻¹ • fun θ => ξ θ a) θ₀‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply (hc.of_le hj'), norm_smul, norm_inv, Real.norm_of_nonneg hρ.le,
      inv_mul_le_iff₀ hρ]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have h3 := Finset.single_le_sum (f := fun a => ξ θ₀ a ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a)
      nlinarith [sq_nonneg ρ]
    · have h3 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a).norm_iteratedFDeriv_comp_left hξ hj'
      have h4 : ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by rw [one_mul]; exact norm_le_pi_norm w a
      refine (h3.trans ((mul_le_of_le_one_left (norm_nonneg _) h4).trans (hξD j hj0 hj))).trans ?_
      have : 0 ≤ D ^ j * ρ := mul_nonneg (pow_nonneg hD j) hρ.le
      linarith
  have h2 := envo_D_sum Finset.univ (by positivity : 0 ≤ D + D) fun a _ => (h1 a).mul (h1 a) hD hD
  have h3 : EnvoD (fun θ => (∑ a, ξ θ a ^ 2) / ρ ^ 2) θ₀ (4 * d) (D + D) := by
    have h4 : (fun θ => (∑ a, ξ θ a ^ 2) / ρ ^ 2) = fun θ => ∑ a, ρ⁻¹ * ξ θ a * (ρ⁻¹ * ξ θ a) := by
      funext θ
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by field_simp
    rw [h4]
    refine h2.mono (by positivity) (le_of_eq ?_) le_rfl
    simp; ring
  have h5 := envo_D_comp' (φ := φ) (f := fun θ => (∑ a, ξ θ a ^ 2) / ρ ^ 2) hφ.contDiffAt (h' _ h3.abs_le) h3
    (by positivity)
  refine (h5.to_one (envo_smoothTransition_le _) hF (by positivity)).mono (by positivity) le_rfl (le_of_eq (by ring))

/-- The cutoff vanishes near a large angle. -/
lemma envo_angle_zero {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ₀ : E} {ξ : E → Fin d → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) (hξ : ContinuousAt ξ θ₀) (h : 2 * ρ ^ 2 < ∑ a, ξ θ₀ a ^ 2) :
    (fun θ => StepModel.angleCut ρ (ξ θ)) =ᶠ[𝓝 θ₀] fun _ => 0 := by
  have h1 : Continuous fun w : Fin d → ℝ => ∑ a, w a ^ 2 := by fun_prop
  have h2 : ContinuousAt (fun θ => ∑ a, ξ θ a ^ 2) θ₀ :=
    ContinuousAt.comp (f := ξ) (x := θ₀) h1.continuousAt hξ
  filter_upwards [h2.eventually (lt_mem_nhds h)] with θ hθ
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [sub_nonpos, le_div_iff₀ (by positivity)]
  exact hθ.le

/-- **The letter of a regular function of the spins with its smooth mask and an attached profile.** The curve `Q` of
spins agrees near `θ₀` with `exp(y θ) q` at the ends of the bonds. The function `F` along the curve is known only if no
bond is long. -/
lemma envo_letter (hT : IsLieFrame M T) (ch : LieChart M T) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S β : Type} (θ₀ : E) (bonds : Finset β) (e₁ e₂ : β → S)
      (q : S → M.G) (Q : E → S → M.G) (y : E → S → EuclideanSpace ℝ (Fin M.dim)) (D t : ℝ), 0 ≤ D → 0 < t → t ≤ 1 →
      (∀ b ∈ bonds, EnvoY (fun θ => y θ (e₁ b)) θ₀ D t ∧ EnvoY (fun θ => y θ (e₂ b)) θ₀ D t) →
      (∀ b ∈ bonds, ∀ᶠ θ in 𝓝 θ₀, Q θ (e₁ b) = expG M T (y θ (e₁ b)) * q (e₁ b) ∧
        Q θ (e₂ b) = expG M T (y θ (e₂ b)) * q (e₂ b)) →
      ∀ (att F : E → ℝ) (A A' K : ℝ), 0 ≤ A → 0 ≤ A' → 0 ≤ K → K ≤ 1 → EnvoD att θ₀ 1 A →
      ((∀ b ∈ bonds, M.chordDist (q (e₁ b)) (q (e₂ b)) ≤ 2 * t) → EnvoD F θ₀ K A') →
      EnvoD (fun θ => att θ * (Real.exp (-((∏ b ∈ bonds, chordCut t (M.chordDist (Q θ (e₁ b)) (Q θ (e₂ b)))) *
        F θ)) - 1)) θ₀ (envoE * K) (A + (bonds.card * (C * D) + A')) := by
  obtain ⟨C, hC1, hC⟩ := envo_cut hT
  refine ⟨C, hC1, ?_⟩
  intro E _ _ S β θ₀ bonds e₁ e₂ q Q y D t hD ht ht1 hy hQ att F A A' K hA hA' hK0 hK1 hatt hF
  have hE := zero_le_one.trans envo_one_le_E
  have hQc : ∀ b ∈ bonds, (fun θ => chordCut t (M.chordDist (Q θ (e₁ b)) (Q θ (e₂ b)))) =ᶠ[𝓝 θ₀]
      fun θ => chordCut t (M.chordDist (expG M T (y θ (e₁ b)) * q (e₁ b)) (expG M T (y θ (e₂ b)) * q (e₂ b))) :=
    fun b hb => by
      filter_upwards [hQ b hb] with θ hθ
      rw [hθ.1, hθ.2]
  by_cases hg : ∀ b ∈ bonds, M.chordDist (q (e₁ b)) (q (e₂ b)) ≤ 2 * t
  · have h1 : EnvoD (fun θ => ∏ b ∈ bonds, chordCut t (M.chordDist (Q θ (e₁ b)) (Q θ (e₂ b)))) θ₀ 1
        (bonds.card * (C * D)) := envo_D_prod bonds (by positivity) fun b hb =>
      (hC θ₀ _ _ D t hD ht ht1 (hy b hb).1 (hy b hb).2 _ _ ((hg b hb).trans (by linarith))).congr (hQc b hb)
    have h2 := h1.mul (hF hg) (by positivity) hA'
    rw [one_mul] at h2
    have h3 := hatt.mul (envo_D_exp h2 hK1 (by positivity)) hA (by positivity)
    rwa [one_mul] at h3
  · push Not at hg
    obtain ⟨b, hb, hlong⟩ := hg
    refine envo_D_zero ?_ (by positivity) (by positivity)
    filter_upwards [hQc b hb, envo_cut_zero ch ht (hy b hb).1 (hy b hb).2 hlong] with θ h1 h2
    rw [Finset.prod_eq_zero hb (h1.trans h2), zero_mul, neg_zero, Real.exp_zero, sub_self, mul_zero]

/-- Derivatives of positive order of a linear map. -/
lemma envo_linear_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : E →L[ℝ] F) (x : E) {j : ℕ} (hj : 1 ≤ j) : ‖iteratedFDeriv ℝ j J x‖ ≤ ‖J‖ := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hfd : fderiv ℝ J = fun _ => J := by funext x; exact J.fderiv
  rw [← norm_iteratedFDeriv_fderiv, hfd]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne hn.ne']
    simp

/-- The coordinates `∑ θ_i v_i` as a linear map of the parameters. -/
noncomputable def envoDir {d r : ℕ} (v : Fin r → Fin d → ℝ) : (Fin r → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => fun a => ∑ i, θ i * v i a
      map_add' := fun θ θ' => by
        ext a; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c θ => by
        ext a; simp [Finset.mul_sum, mul_assoc] }

lemma envoDir_apply {d r : ℕ} (v : Fin r → Fin d → ℝ) (θ : Fin r → ℝ) :
    envoDir v θ = fun a => ∑ i, θ i * v i a := rfl

lemma envoDir_norm {d r : ℕ} {v : Fin r → Fin d → ℝ} {s : ℝ} (hs : 0 ≤ s) (hv : ∀ i, ∑ a, v i a ^ 2 ≤ s ^ 2) :
    ‖envoDir v‖ ≤ r * s := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun θ => ?_
  rw [envoDir_apply]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
  rw [Real.norm_eq_abs]
  calc |∑ i, θ i * v i a| ≤ ∑ i, |θ i * v i a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin r, ‖θ‖ * s := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        have h1 := (Finset.single_le_sum (f := fun a => v i a ^ 2) (fun a _ => sq_nonneg _)
          (Finset.mem_univ a)).trans (hv i)
        exact mul_le_mul (norm_le_pi_norm θ i) (abs_le_of_sq_le_sq h1 hs) (abs_nonneg _) (norm_nonneg _)
    _ = r * s * ‖θ‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Convergent sums.** The terms depend on the spins of a finite set, and the domain is open along every finite
number of directions. Then `C8Bound` at the points near a base point gives the local bounds that are needed for the
differentiation term by term. -/
lemma envo_tsum (hT : IsLieFrame M T) {S : Type} {X : Finset S} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {dom : Set (S → M.G)} (hopen : ∀ (r : ℕ) (v : Fin r → S → Fin M.dim → ℝ), ∀ q ∈ dom,
      ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), moveCfg M T v θ q ∈ dom)
    {f : ℕ → (S → M.G) → ℝ} {k : ℕ → ℝ} (hf : ∀ i, C8Bound M T (fun _ => 0) t dom (f i) (k i))
    (hX : ∀ i, DependsOnSites X (f i)) (hk0 : ∀ i, 0 ≤ k i) (hk : Summable k) :
    C8Bound M T (fun _ => 0) t dom (fun q => ∑' i, f i q) (∑' i, k i) := by
  obtain ⟨r₁, C, hr₁, hC1, hlog⟩ := LogCurve.exists_log_curve hT
  refine C8Bound.tsum hf hk fun r v hv q hq => ?_
  have hv' : ∀ x i, ∑ a, v i x a ^ 2 ≤ t ^ 2 := fun x i => by simpa using hv i x
  set D : ℝ := r + 1 with hDdef
  have hD1 : 1 ≤ D := by rw [hDdef]; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hJ : ∀ x, ‖envoDir fun i => v i x‖ ≤ D * t := fun x =>
    (envoDir_norm ht.le (hv' x)).trans (mul_le_mul_of_nonneg_right (by rw [hDdef]; linarith) ht.le)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hopen r v q hq)
  refine ⟨min ρ (r₁ / D), lt_min hρ (by positivity), fun i => (8 : ℕ).factorial * k i * (C * D) ^ 8,
    (hk.mul_left _).mul_right _, fun i => ?_⟩
  have hCD : 1 ≤ C * D := by nlinarith
  -- the terms near a point of the ball
  have key : ∀ θ₁ ∈ Metric.ball (0 : Fin r → ℝ) (min ρ (r₁ / D)),
      ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => f i (moveCfg M T v θ q)) θ₁ ∧ ∀ n : ℕ, n ≤ 8 →
        ‖iteratedFDeriv ℝ n (fun θ : Fin r → ℝ => f i (moveCfg M T v θ q)) θ₁‖ ≤
          (8 : ℕ).factorial * k i * (C * D) ^ 8 := by
    intro θ₁ hθ₁
    rw [mem_ball_zero_iff, lt_min_iff] at hθ₁
    have hq₁ := hball θ₁ (mem_ball_zero_iff.mpr hθ₁.1)
    have hcurve : ∀ x, ∃ y : (Fin r → ℝ) → EuclideanSpace ℝ (Fin M.dim), ContDiffAt ℝ 8 y θ₁ ∧ y θ₁ = 0 ∧
        (∀ᶠ θ in 𝓝 θ₁, moveCfg M T v θ q x = expG M T (y θ) * moveCfg M T v θ₁ q x) ∧
        ∀ n : ℕ, 1 ≤ n → n ≤ 8 → ‖iteratedFDeriv ℝ n y θ₁‖ ≤ (C * D) ^ n * t := by
      intro x
      have hx0 : ‖envoDir (fun i => v i x) θ₁‖ ≤ r₁ := by
        refine ((envoDir fun i => v i x).le_opNorm θ₁).trans ?_
        have h1 := hθ₁.2
        rw [lt_div_iff₀ (by positivity)] at h1
        calc _ ≤ D * t * ‖θ₁‖ := mul_le_mul_of_nonneg_right (hJ x) (norm_nonneg _)
          _ ≤ D * 1 * ‖θ₁‖ := by gcongr
          _ ≤ r₁ := by linarith
      obtain ⟨y, h1, h2, h3, h4⟩ := hlog θ₁ (fun θ => envoDir (fun i => v i x) θ) (fun _ => 0)
        (envoDir fun i => v i x).contDiff.contDiffAt contDiffAt_const hx0 rfl D t (by positivity) ht ht1
        (fun n hn _ => (envo_linear_deriv _ θ₁ hn).trans ((hJ x).trans
          (mul_le_mul_of_nonneg_right (le_self_pow₀ hD1 (by omega)) ht.le)))
        (fun n hn _ => by
          rw [iteratedFDeriv_const_of_ne (by omega : n ≠ 0)]
          simp only [Pi.zero_apply, norm_zero]; positivity)
      refine ⟨y, h1, h2, ?_, h4⟩
      filter_upwards [h3] with θ hθ
      rw [expG_zero, mul_one] at hθ
      change expG M T (envoDir (fun i => v i x) θ) * q x = _ * (expG M T (envoDir (fun i => v i x) θ₁) * q x)
      rw [hθ, mul_assoc]
    choose y hy1 hy2 hy3 hy4 using hcurve
    obtain ⟨h1, h2⟩ := (hf i).along (hX i) ht (fun _ _ => le_rfl) hq₁ (y := fun θ x => y x θ) (θ₀ := θ₁)
      (fun x _ => hy1 x) (fun x _ => hy2 x) (D := C * D) (by positivity)
      (fun x _ n hn1 hn => by simpa using hy4 x n hn1 hn)
    have hev : (fun θ : Fin r → ℝ => f i (moveCfg M T v θ q)) =ᶠ[𝓝 θ₁]
        fun θ => f i fun x => expG M T (y x θ) * moveCfg M T v θ₁ q x := by
      have h3 : ∀ᶠ θ in 𝓝 θ₁, ∀ x ∈ X, moveCfg M T v θ q x = expG M T (y x θ) * moveCfg M T v θ₁ q x :=
        (Filter.eventually_all_finset X).mpr fun x _ => hy3 x
      filter_upwards [h3] with θ hθ
      exact hX i _ _ hθ
    refine ⟨h1.congr_of_eventuallyEq hev, fun n hn => ?_⟩
    rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]
    refine (h2 n hn).trans ?_
    have h8 : (n.factorial : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.factorial_le hn
    have h9 : (C * D) ^ n ≤ (C * D) ^ 8 := pow_le_pow_right₀ hCD hn
    have := hk0 i
    gcongr
  exact ⟨fun θ₁ hθ₁ => (key θ₁ hθ₁).1.contDiffWithinAt, fun n hn θ₁ hθ₁ => (key θ₁ hθ₁).2 n hn⟩

end PCMMassGap
