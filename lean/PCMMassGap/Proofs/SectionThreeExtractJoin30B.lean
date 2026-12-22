-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCommon30B
public import PCMMassGap.Proofs.SectionThreeExtractPair30B
public import PCMMassGap.Proofs.SectionThreeExtractScale30B
import Mathlib

/-!
# Section 3, extraction: the numerical bounds and the identity of the exponents

* `coupling_bounds`, `capE_le`, `capC_le`: the size of the change of the coupling, of the new regular part and
  of the corrections.
* `exponent_identity`: the exponent with the old coupling is the exponent of the new state, up to a constant and
  the corrections.
-/

@[expose] public section

namespace PCMMassGap

namespace Extract

open scoped BigOperators Matrix
open MeasureTheory Classical

/-! ### 1. Monotonicity of the norms -/

lemma err_cap {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    {L : ℕ} {Cadm P H A cap cap' : ℝ} {F : ErrFamily M} (hF : F.Reg T L Cadm P H A cap) (h : cap ≤ cap') :
    F.Reg T L Cadm P H A cap' :=
  { hF with
    bulk_bound := by
      obtain ⟨N, h1, h2, h3⟩ := hF.bulk_bound
      exact ⟨N, h1, h2, fun S => (h3 S).trans h⟩
    wind_bound := fun n _ hn o => by
      obtain ⟨N, h1, h2, h3⟩ := hF.wind_bound n hn o
      exact ⟨N, h1, h2, fun S => (h3 S).trans h⟩ }

lemma corr_cap {M : PCMGroupRep} {L : ℕ} {Cadm P H A cap cap' : ℝ} {F : ErrFamily M}
    (hF : F.IsCorrection L Cadm P H A cap) (h : cap ≤ cap') : F.IsCorrection L Cadm P H A cap' :=
  { hF with
    bulk_bound := by
      obtain ⟨N, h1, h2, h3⟩ := hF.bulk_bound
      exact ⟨N, h1, h2, fun S => (h3 S).trans h⟩
    wind_bound := fun n _ hn o => by
      obtain ⟨N, h1, h2, h3⟩ := hF.wind_bound n hn o
      exact ⟨N, h1, h2, fun S => (h3 S).trans h⟩ }

lemma cov_mono {M : PCMGroupRep} {L : ℕ} {Cadm H A A' cap cap' : ℝ} {F : CovFamily M}
    (hF : F.Reg L Cadm H A cap) (hA : A' ≤ A) (h : cap ≤ cap') : F.Reg L Cadm H A' cap' := by
  have he : ∀ s : ℕ, Real.exp (A' * s) ≤ Real.exp (A * s) := fun s =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))
  exact { hF with
    bulk_bound := by
      obtain ⟨N, h1, h2, h3⟩ := hF.bulk_bound
      refine ⟨N, h1, h2, fun S => le_trans (Finset.sum_le_sum fun l _ => ?_) ((h3 S).trans h)⟩
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he l.2) (Nat.cast_nonneg _)) (h1 l)
    wind_bound := fun n _ hn => by
      obtain ⟨N, h1, h2, h3⟩ := hF.wind_bound n hn
      refine ⟨N, h1, h2, fun x S => le_trans (Finset.sum_le_sum fun l _ => ?_) ((h3 x S).trans h)⟩
      exact mul_le_mul_of_nonneg_right (he l.2) (h1 l) }

/-! ### 2. Numerical bounds -/

/-- Bounds for the change `Δ + η` of the coupling. -/
lemma coupling_bounds {P H Δ η bm c : ℝ} (hP : 0 ≤ P) (hH : 8 ≤ H) (hy : 1 ≤ Real.log H)
    (ht : 0 < terminalCutoff P H) (hc : 4 * c ≤ 1)
    (hΔ : |Δ| ≤ 4 * (terminalCutoff P H ^ 2)⁻¹ * (c * errCap H)) (hη : |η| ≤ H ^ (-(2 : ℝ)))
    (hbm : H / 4 ≤ bm) (heta : H ^ (-(2 : ℝ)) * terminalCutoff P H ^ 2 ≤ errCap H) :
    |Δ| ≤ H ^ (-(1.05 : ℝ)) ∧
    |Δ + η| * terminalCutoff P H ^ 2 ≤ 4 * (c * errCap H) + H ^ (-(2 : ℝ)) * terminalCutoff P H ^ 2 ∧
    |Δ + η| * terminalCutoff P H ^ 2 ≤ 2 * errCap H ∧ |Δ + η| ≤ 2 * H ^ (-(1.05 : ℝ)) ∧
    |bm⁻¹ - (bm + Δ + η)⁻¹| ≤ |Δ + η| * (4 / H) := by
  have hH0 : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have ht2 : 0 < terminalCutoff P H ^ 2 := by positivity
  have h1 : terminalCutoff P H ^ 2 = H ^ (-(1 : ℝ)) * Real.log H ^ (2 * P) := cutoff_sq hH0 (by linarith)
  set t2 := terminalCutoff P H ^ 2
  have hδ0 : 0 < errCap H := Real.rpow_pos_of_pos hH0 _
  have hδX : errCap H = H ^ (-(1.05 : ℝ)) * H ^ (-(1 : ℝ)) := by
    unfold errCap; rw [← Real.rpow_add hH0]; norm_num
  set δ := errCap H
  set X := H ^ (-(1.05 : ℝ)) with hX
  have hX0 : 0 ≤ X := Real.rpow_nonneg hH0.le _
  have hΔt : |Δ| * t2 ≤ 4 * (c * δ) := by
    calc |Δ| * t2 ≤ (4 * t2⁻¹ * (c * δ)) * t2 := by gcongr
      _ = 4 * (c * δ) := by field_simp
  have h4δ : 4 * (c * δ) ≤ δ := by nlinarith
  have hΔ' : |Δ| ≤ X := by
    have h2 : H ^ (-(1 : ℝ)) ≤ t2 := by
      rw [h1]
      exact le_mul_of_one_le_right (Real.rpow_nonneg hH0.le _) (Real.one_le_rpow hy (by linarith))
    refine le_of_mul_le_mul_right ((hΔt.trans h4δ).trans ?_) ht2
    rw [hδX]; gcongr
  have h205 : H ^ (-(2 : ℝ)) ≤ X := Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
  have hlam1 : |Δ + η| ≤ 2 * X := by linarith [abs_add_le Δ η]
  have hlamt : |Δ + η| * t2 ≤ 4 * (c * δ) + H ^ (-(2 : ℝ)) * t2 := by
    calc |Δ + η| * t2 ≤ (|Δ| + |η|) * t2 := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by rw [add_mul]; gcongr
  refine ⟨hΔ', hlamt, by linarith, hlam1, ?_⟩
  have hinvH : X ≤ 1 / 8 := by
    calc X ≤ H ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
      _ = 1 / H := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hH
  have hb1 : 1 ≤ bm + Δ + η := by linarith [neg_abs_le (Δ + η)]
  have e1 : bm⁻¹ - (bm + Δ + η)⁻¹ = (Δ + η) * (bm⁻¹ * (bm + Δ + η)⁻¹) := by
    have : bm ≠ 0 := by linarith
    have : bm + Δ + η ≠ 0 := by linarith
    field_simp; ring
  have e2 : bm⁻¹ ≤ 4 / H := by
    rw [show 4 / H = (H / 4)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by linarith) hbm
  have e3 : (bm + Δ + η)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
  have e4 : 0 ≤ bm⁻¹ := inv_nonneg.mpr (by linarith)
  have e5 : 0 ≤ (bm + Δ + η)⁻¹ := inv_nonneg.mpr (by linarith)
  rw [e1, abs_mul, abs_of_nonneg (mul_nonneg e4 e5)]
  gcongr
  calc bm⁻¹ * (bm + Δ + η)⁻¹ ≤ bm⁻¹ * 1 := by gcongr
    _ ≤ 4 / H := by rw [mul_one]; exact e2

/-- The norm of the new regular part is at most the cap. -/
lemma capE_le {CS CE Cs ε δ t lam δ' H X : ℝ} (hCE : 0 ≤ CE) (hCs : 0 ≤ Cs) (hδ : 0 < δ) (ht : 0 < t) (hH : 0 < H)
    (hε : (3 + 4 * CS + 4 * CE) * ε = 1 / 2)
    (h1 : |lam| * t ^ 2 ≤ 4 * (ε * δ) + X * t ^ 2) (h2 : |lam| * t ^ 2 ≤ 2 * δ) (h3 : δ' ≤ |lam| * (4 / H))
    (h4 : CE * (X * t ^ 2) ≤ δ / 8) (h5 : 6 * Cs * t ≤ 1 / 8) (h6 : 6 * Cs ≤ H / 8) :
    (2 + 4 * CS) * (ε * δ) + CE * |lam| * t ^ 2 + Cs * (3 * |lam| * t ^ 3 + δ' * t ^ 2) + ε * δ ≤ δ := by
  have e1 : CE * |lam| * t ^ 2 ≤ 4 * CE * (ε * δ) + δ / 8 := by
    calc CE * |lam| * t ^ 2 = CE * (|lam| * t ^ 2) := by ring
      _ ≤ CE * (4 * (ε * δ) + X * t ^ 2) := by gcongr
      _ = 4 * CE * (ε * δ) + CE * (X * t ^ 2) := by ring
      _ ≤ _ := by linarith
  have e2 : Cs * (3 * |lam| * t ^ 3) ≤ δ / 8 := by
    calc Cs * (3 * |lam| * t ^ 3) = Cs * 3 * (|lam| * t ^ 2) * t := by ring
      _ ≤ Cs * 3 * (2 * δ) * t := by gcongr
      _ = (6 * Cs * t) * δ := by ring
      _ ≤ 1 / 8 * δ := by gcongr
      _ = δ / 8 := by ring
  have e3 : Cs * (δ' * t ^ 2) ≤ δ / 6 := by
    have h7 : Cs ≤ H / 48 := by linarith
    have h8 : δ' * t ^ 2 ≤ |lam| * (4 / H) * t ^ 2 := by gcongr
    calc Cs * (δ' * t ^ 2) ≤ Cs * (|lam| * (4 / H) * t ^ 2) := by gcongr
      _ ≤ H / 48 * (|lam| * (4 / H) * t ^ 2) := by gcongr
      _ = |lam| * t ^ 2 / 12 := by field_simp; ring
      _ ≤ δ / 6 := by linarith
  have e5 : (2 + 4 * CS) * (ε * δ) + 4 * CE * (ε * δ) + ε * δ = δ / 2 := by
    calc _ = (3 + 4 * CS + 4 * CE) * ε * δ := by ring
      _ = δ / 2 := by rw [hε]; ring
  rw [mul_add]
  linarith

/-- The norm of the corrections. -/
lemma capC_le {CS CE Cs ε δ lam δ' H X Y : ℝ} (hCS : 0 ≤ CS) (hCE : 0 ≤ CE) (hCs : 0 ≤ Cs) (hH : 8 ≤ H)
    (hε : ε ≤ 1) (hδ : 0 < δ) (hX : δ ≤ X) (h1 : |lam| ≤ 2 * X) (h2 : δ' ≤ |lam| * (4 / H))
    (h3 : (2 * (2 + 4 * CS) + 2 * CE + 8 * Cs) * X ≤ Y) :
    2 * (2 + 4 * CS) * (ε * δ) + CE * |lam| + Cs * (3 * |lam| + δ') ≤ Y := by
  have hX0 : 0 ≤ X := hδ.le.trans hX
  have e1 : ε * δ ≤ X := by nlinarith
  have e2 : δ' ≤ X := by
    have h4 : 4 / H ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    calc δ' ≤ |lam| * (4 / H) := h2
      _ ≤ (2 * X) * (1 / 2) := by gcongr
      _ = X := by ring
  refine le_trans ?_ h3
  calc _ ≤ 2 * (2 + 4 * CS) * X + CE * (2 * X) + Cs * (8 * X) := by
        gcongr
        linarith
    _ = _ := by ring

/-! ### 3. The exponents -/

/-- Two exponents that differ by a constant and by the corrections give the same density. -/
lemma exponent_identity {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    {L L' : ℕ} {Cadm P H A A' B cap₁ cap₁' cap₂ cap₂' cap₃ cap₃' cap₄ σ : ℝ} {I J : Type}
    (hA : 0 ≤ A) (hA' : 0 ≤ A') (hB : 0 ≤ B) (ht : 0 < terminalCutoff P H)
    (𝒜 : Terms M T (terminalCutoff P H) (levelRad H) A cap₁ A' cap₁' I)
    (ℬ : Terms M T (terminalCutoff P H) (levelRad H) A cap₂ A' cap₂' J)
    (𝒞 : Terms M T (terminalCutoff P H) (levelRad H) A cap₃ A' cap₃' Unit)
    {F : ErrFamily M} (hF : F.Reg T L Cadm P H B cap₄) {G' : CovFamily M}
    {fam : ScalarBlockOperatorFamily smoothL5Profile1D L'} {d0 : ℝ} {h : ℕ} {lists : CanonLists M σ}
    {bm Δ η : ℝ} {v : ℕ → ℝ}
    (hsumA : ∀ (n : ℕ) (q : LatticeSite → M.G), ∑' i, 𝒜.g (some n) i q =
        (∑' l : Finset LatticeSite × ℕ, if IsShort n (levelRad H) l.2 ∧ GoodOn M (terminalCutoff P H) l.1 q
          then F.bulk l.1 l.2 q else 0) - v n - Δ * maskS M T (terminalCutoff P H) q)
    (hsumB : ∀ (n : ℕ) [NeZero n] (V : TorusConfig M n), ∑ o, ∑' p, ℬ.g (some n) p (anchoredCfg V o) =
          -(Δ + η) * (kinEnergy fam d0 h n (terminalCutoff P H) V -
            ∑ o, maskS M T (terminalCutoff P H) (anchoredCfg V o)))
    (hsumC : ∀ k q, ∑' i, 𝒞.g k i q =
      listsAt T lists bm (ballMask M (terminalCutoff P H) (levelRad H) q) q -
        listsAt T lists (bm + Δ + η) (ballMask M (terminalCutoff P H) (levelRad H) q) q)
    (m : ℕ) [NeZero m] (hm : LevelPeriod M L Cadm H m) (V : TorusConfig M m) :
    -bm * kinEnergy fam d0 h m (terminalCutoff P H) V - listsSum T lists P H bm m V -
        F.torusSum (levelRad H) m (terminalCutoff P H) V =
      -∑ _o : TorusSite m, v m + ((-(bm + Δ + η) * kinEnergy fam d0 h m (terminalCutoff P H) V -
        (⟨-η, addWind ((𝒜.add ℬ).add 𝒞).err F, G'⟩ : ClassState M).regularPart T lists P H (bm + Δ + η) m V) +
        -((𝒜.add ℬ).add 𝒞).corr.bareSum (levelRad H) m V) := by
  set 𝒯 := (𝒜.add ℬ).add 𝒞 with h𝒯
  have hreg := 𝒯.err_reg ht L Cadm
  have id1 := 𝒯.sum_split ht hA hA' m V
  have id2 : ∀ o : TorusSite m, ∑' i, 𝒯.g (some m) i (anchoredCfg V o) =
      ∑' i, 𝒜.g (some m) i (anchoredCfg V o) + ∑' p, ℬ.g (some m) p (anchoredCfg V o) +
      ∑' i, 𝒞.g (some m) i (anchoredCfg V o) := fun o => by
    rw [h𝒯, Terms.tsum_add hA', Terms.tsum_add hA']
  have id3 := hsumB m V
  have id4 := addWind_torusSum hA hB ht hreg hF m hm (levelRad H) V
  have id5 : F.torusSum (levelRad H) m (terminalCutoff P H) V =
      (∑ o : TorusSite m, ∑' l : Finset LatticeSite × ℕ,
        if IsShort m (levelRad H) l.2 ∧ GoodOn M (terminalCutoff P H) l.1 (anchoredCfg V o)
          then F.bulk l.1 l.2 (anchoredCfg V o) else 0) +
      ∑ o : TorusSite m, ∑' l : Finset (TorusSite m) × ℕ,
        if GoodOnTorus M m (terminalCutoff P H) l.1 V then F.wind m o l.1 l.2 V else 0 := Finset.sum_add_distrib
  have id6 : (⟨-η, addWind 𝒯.err F, G'⟩ : ClassState M).regularPart T lists P H (bm + Δ + η) m V =
      listsSum T lists P H (bm + Δ + η) m V +
        -η * ∑ o : TorusSite m, maskS M T (terminalCutoff P H) (anchoredCfg V o) +
        (addWind 𝒯.err F).torusSum (levelRad H) m (terminalCutoff P H) V := by
    unfold ClassState.regularPart listsSum ErrFamily.torusSum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    unfold maskS
    simp only [mul_ite, mul_zero]
  have id7 : ∀ b : ℝ, listsSum T lists P H b m V = ∑ o : TorusSite m, listsAt T lists b
      (ballMask M (terminalCutoff P H) (levelRad H) (anchoredCfg V o)) (anchoredCfg V o) := fun b => rfl
  rw [Finset.sum_congr rfl fun o _ => id2 o, Finset.sum_add_distrib, Finset.sum_add_distrib, id3,
    Finset.sum_congr rfl fun o _ => hsumA m (anchoredCfg V o),
    Finset.sum_congr rfl fun o _ => hsumC (some m) (anchoredCfg V o), Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← id7, ← id7] at id1
  rw [id6, id4, id5]
  linear_combination -id1

end Extract

end PCMMassGap
