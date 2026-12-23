-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvOldLetter30B
import Mathlib

/-!
# Section 3, the gas of one step: derivatives of an old error with its mask and its profile

`envo_old_D`: the letter of a function with `C8Bound`, with its smooth mask and its attached profile, along moved output
spins and a moved field.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

/-- The letter of a function with `C8Bound` along any curve of spins, with any profile. -/
lemma envo_old_abs {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T)
    (ch : LieChart M T) : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S β : Type}
      (θ₀ : E) (X : Finset S) (bonds : Finset β) (e₁ e₂ : β → S), (∀ b ∈ bonds, e₁ b ∈ X ∧ e₂ b ∈ X) →
      ∀ (q : S → M.G) (Q : E → S → M.G) (y : S → E → EuclideanSpace ℝ (Fin M.dim)) (D t : ℝ), 0 ≤ D → 0 < t → t ≤ 1 →
      (∀ x ∈ X, EnvoY (y x) θ₀ D t ∧ ∀ᶠ θ in 𝓝 θ₀, Q θ x = expG M T (y x θ) * q x) →
      ∀ (f : (S → M.G) → ℝ) (K : ℝ) (dom : Set (S → M.G)), 0 ≤ K → (8 : ℕ).factorial * K ≤ 1 →
      C8Bound M T (fun _ => 0) t dom f K → DependsOnSites X f →
      ((∀ b ∈ bonds, M.chordDist (q (e₁ b)) (q (e₂ b)) ≤ 2 * t) → q ∈ dom) →
      ∀ (att : E → ℝ) (A : ℝ), 0 ≤ A → EnvoD att θ₀ 1 A →
      EnvoD (fun θ => att θ * (Real.exp (-((∏ b ∈ bonds, chordCut t (M.chordDist (Q θ (e₁ b)) (Q θ (e₂ b)))) *
        f (Q θ))) - 1)) θ₀ (envoE * ((8 : ℕ).factorial * K)) (A + (bonds.card * (C₁ * D) + D)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := envo_letter hT ch
  refine ⟨C₁, hC₁, ?_⟩
  intro E _ _ S β θ₀ X bonds e₁ e₂ hbX q Q y D t hD ht ht1 hy f K dom hK hK1 hf hX hdom att A hA hatt
  have hF : 0 ≤ ((8 : ℕ).factorial : ℝ) * K := mul_nonneg (Nat.cast_nonneg _) hK
  exact h₁ θ₀ bonds e₁ e₂ q Q (fun θ w => y w θ) D t hD ht ht1
    (fun b hb => ⟨(hy _ (hbX b hb).1).1, (hy _ (hbX b hb).2).1⟩)
    (fun b hb => (hy _ (hbX b hb).1).2.and (hy _ (hbX b hb).2).2) att (fun θ => f (Q θ)) A D _ hA hD hF hK1 hatt
    fun hg => envo_along_D hf hX ht hD (hdom hg) hy

/-- **An old error with its smooth mask and its attached profile**, along moved output spins and a moved field. The map `φ`
sends the sites on which `f` lives to the fine torus, the profile lives on a set `Y` that contains the images. -/
lemma envo_old_D {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T)
    (ch : LieChart M T) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {σ : ℝ} (𝒟 : GasData M σ), 𝒟.T = T → 0 < 𝒟.t → 𝒟.t ≤ 1 →
      0 < (𝒟.R : ℝ) * 𝒟.t → ∀ (m : ℕ) [NeZero m] {r : ℕ} (v : Fin r → TorusSite m → Fin M.dim → ℝ)
      (z : Fin r → GasData.Field M m 𝒟.L) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
      (Z : GasData.Field M m 𝒟.L) {S β : Type} (φ : S → TorusSite (m * 𝒟.L)) (Y : Finset (TorusSite (m * 𝒟.L)))
      (X : Finset S) (bonds : Finset β) (e₁ e₂ : β → S), (∀ w ∈ X, φ w ∈ Y) → (∀ b ∈ bonds, e₁ b ∈ X ∧ e₂ b ∈ X) →
      ∀ (f : (S → M.G) → ℝ) (K : ℝ) (dom : Set (S → M.G)),
      0 ≤ K → (8 : ℕ).factorial * K ≤ 1 → C8Bound M T (fun _ => 0) 𝒟.t dom f K → DependsOnSites X f →
      (∀ q : S → M.G, (∀ b ∈ bonds, M.chordDist (q (e₁ b)) (q (e₂ b)) ≤ 2 * 𝒟.t) → q ∈ dom) →
      ∀ D : ℝ, 0 ≤ D → (∀ x ∈ Y, 𝒟.EnvoCurve m v z V u Z x D) →
      EnvoD (fun θ => 𝒟.attach m ∅ (𝒟.envoAng m v z V u Z θ) Y *
        (Real.exp (-((∏ b ∈ bonds, chordCut 𝒟.t (M.chordDist (𝒟.envoSpin m v z V u Z θ (φ (e₁ b)))
          (𝒟.envoSpin m v z V u Z θ (φ (e₂ b))))) * f fun w => 𝒟.envoSpin m v z V u Z θ (φ w))) - 1)) 0
        (envoE * ((8 : ℕ).factorial * K)) ((Y.card + bonds.card + 1 : ℝ) * (C₀ * D)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := envo_old_abs hT ch
  obtain ⟨C₂, hC₂, h₂⟩ := envo_att M
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  intro σ 𝒟 hTe ht ht1 hRt m _ r v z V u Z S β φ Y X bonds e₁ e₂ hφ hbX f K dom hK hK1 hf hX hdom D hD hcurve
  have hC₂D : 0 ≤ C₂ * D := mul_nonneg (by linarith) hD
  have hC₁D : 0 ≤ C₁ * D := mul_nonneg (by linarith) hD
  have hA : 0 ≤ (Y.card : ℝ) * (C₂ * D) := mul_nonneg (Nat.cast_nonneg _) hC₂D
  have hcost := envo_cost_le (a := Y.card) (x := Y.card) (b := bonds.card) le_rfl (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hC₁ hC₂ hD
  have hsum : 0 ≤ (Y.card : ℝ) * (C₂ * D) + (bonds.card * (C₁ * D) + D) :=
    add_nonneg hA (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₁D) hD)
  have hP : 0 ≤ envoE * ((8 : ℕ).factorial * K) :=
    mul_nonneg (zero_le_one.trans envo_one_le_E) (mul_nonneg (Nat.cast_nonneg _) hK)
  have hmain : EnvoD (fun θ => 𝒟.attach m ∅ (𝒟.envoAng m v z V u Z θ) Y *
        (Real.exp (-((∏ b ∈ bonds, chordCut 𝒟.t (M.chordDist (𝒟.envoSpin m v z V u Z θ (φ (e₁ b)))
          (𝒟.envoSpin m v z V u Z θ (φ (e₂ b))))) * f fun w => 𝒟.envoSpin m v z V u Z θ (φ w))) - 1)) 0
        (envoE * ((8 : ℕ).factorial * K)) ((Y.card : ℝ) * (C₂ * D) + (bonds.card * (C₁ * D) + D)) := by
    rcases h₂ 𝒟 m v z V u Z Y D hD hRt hcurve with h0 | ⟨hsmall, hatt⟩
    · refine envo_D_zero ?_ hP hsum
      filter_upwards [h0] with θ hθ
      rw [hθ, zero_mul]
    · obtain ⟨y, hy⟩ := envo_choose_curve 𝒟 hTe m v z V u Z φ X D (fun w hw => hcurve _ (hφ w hw))
        fun w hw => hsmall _ (hφ w hw)
      have hq := hdom fun w => 𝒟.envoSpin m v z V u Z 0 (φ w)
      exact h₁ 0 X bonds e₁ e₂ hbX (fun w => 𝒟.envoSpin m v z V u Z 0 (φ w))
        (fun θ w => 𝒟.envoSpin m v z V u Z θ (φ w)) y D 𝒟.t hD ht ht1 hy f K dom hK hK1 hf hX hq
        (fun θ => 𝒟.attach m ∅ (𝒟.envoAng m v z V u Z θ) Y) _ hA hatt
  exact hmain.mono hsum le_rfl hcost

end PCMMassGap
