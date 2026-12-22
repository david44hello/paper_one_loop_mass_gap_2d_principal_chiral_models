-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsData
public import PCMMassGap.Proofs.BlockOpsDivEngine
public import PCMMassGap.Proofs.BlockOpsDivCoarse

/-!
# Block operators, tool 4: divisions by differences

The divisions of `[SharpO4, Lemma A.2]`, done on the kernels as one-sided sums along a lattice direction. No analytic continuation is needed, and
the constants do not see the block size.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

/-- A summable kernel that is invariant under a translation vanishes. -/
lemma eq_zero_of_mul_sh_sub_one {f : BKer} {v : LatticeSite} (hv : v ≠ 0) (h : f * (sh v - 1) = 0) : f = 0 :=
  ob_eq_zero hv h

/-- Coarse syzygy: `V₀ d₀ + V₁ d₁ = 0` implies `V = ξ c`. -/
theorem exists_syzygy {V0 V1 : ℕ → ℕ → BKer} (h0 : UB V0) (h1 : UB V1) (h : ∀ᶠ L in atTop, ∀ h, V0 L h * dd 0 + V1 L h * dd 1 = 0) :
    ∃ ξ, UB ξ ∧ ∀ᶠ L in atTop, ∀ h, V0 L h = -(ξ L h * dd 1) ∧ V1 L h = ξ L h * dd 0 := by
  obtain ⟨a, ha, C, h1'⟩ := id h1
  have hd : ∀ k, dd k = sh ((1 : ℤ) • unitAxisStep k) - 1 := fun k => by rw [one_smul, dd]
  obtain ⟨ξ, hξ⟩ := ob_choose (P := fun L n ξ => V0 L n = -(ξ * dd 1) ∧ V1 L n = ξ * dd 0) (by
    filter_upwards [h1', h] with L h2 h3 n
    simp only [hd] at h3 ⊢
    exact ob_syzygy ha (h2.1 n).toPt one_ne_zero (h3 n))
  exact ⟨ξ, ob_ub_div h1 0 one_ne_zero (hξ.mono fun L h2 n => by rw [← hd]; exact (h2 n).2.symm), hξ⟩

/-- The same for operators from the coarse to the fine lattice, with differences on the coarse lattice. -/
theorem exists_syzygy_up {Y0 Y1 : ℕ → ℕ → BKer} {s : ℕ} (h0 : US 0 s Y0) (h1 : US 0 s Y1)
    (h : ∀ᶠ L in atTop, ∀ h, Y0 L h * up L (dd 0) + Y1 L h * up L (dd 1) = 0) :
    ∃ z, US 0 s z ∧ ∀ᶠ L in atTop, ∀ h, Y0 L h = -(z L h * up L (dd 1)) ∧ Y1 L h = z L h * up L (dd 0) := by
  obtain ⟨m, hm, C, h1'⟩ := id h1
  obtain ⟨z, hz⟩ := ob_choose (P := fun L n z => Y0 L n = -(z * up L (dd 1)) ∧ Y1 L n = z * up L (dd 0)) (by
    filter_upwards [h1', h, eventually_ne_zero] with L h2 h3 hL n
    have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
    simp only [ob_up_dd hL] at h3 ⊢
    exact ob_syzygy (div_pos hm hL0) (h2.1 n).pt (by exact_mod_cast hL) (h3 n))
  exact ⟨z, ob_us_div_up h1 0 (hz.mono fun L h2 n => (h2 n).2.symm), hz⟩

/-- First division of `[SharpO4, Lemma A.2]`: a field without divergence on the fine lattice is a curl. The sum costs a factor `L`. -/
theorem exists_fine_curl {R0 R1 : ℕ → ℕ → BKer} (h0 : US 2 1 R0) (h1 : US 2 1 R1)
    (h : ∀ᶠ L in atTop, ∀ h, star (dd 0) * R0 L h + star (dd 1) * R1 L h = 0) :
    ∃ γ, US 3 0 γ ∧ ∀ᶠ L in atTop, ∀ h, R0 L h = -(star (dd 1) * γ L h) ∧ R1 L h = star (dd 0) * γ L h := by
  obtain ⟨m, hm, C, h1'⟩ := id h1
  obtain ⟨γ, hγ⟩ := ob_choose (P := fun L n γ => R0 L n = -(star (dd 1) * γ) ∧ R1 L n = star (dd 0) * γ) (by
    filter_upwards [h1', h, eventually_ne_zero] with L h2 h3 hL n
    have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
    have h4 := h3 n
    rw [mul_comm (star (dd 0)), mul_comm (star (dd 1)), ob_star_dd, ob_star_dd] at h4
    obtain ⟨ξ, h5, h6⟩ := ob_syzygy (div_pos hm hL0) (h2.1 n).pt (by norm_num) h4
    exact ⟨ξ, by rw [h5, ob_star_dd, mul_comm ξ], by rw [h6, ob_star_dd, mul_comm ξ]⟩)
  exact ⟨γ, ob_us_div_star h1 h0.neg (hγ.mono fun L h2 n => (h2 n).2.symm)
    (hγ.mono fun L h2 n => by rw [(h2 n).1, neg_neg]), hγ⟩

/-- Second division of `[SharpO4, Lemma A.2]`: if all sums over the coarse lattice vanish, then `γ = H₀ d'₀ + H₁ d'₁` with smooth `H`. -/
theorem exists_coarse_division {γ : ℕ → ℕ → BKer} (h0 : US 3 0 γ) (h : ∀ᶠ L in atTop, ∀ h x, ∑' y, γ L h (pos L y - x) = 0) :
    ∃ H0 H1, US 3 0 H0 ∧ US 3 0 H1 ∧ ∀ᶠ L in atTop, ∀ h, γ L h = H0 L h * up L (dd 0) + H1 L h * up L (dd 1) :=
  oc_coarse_division le_rfl h0 h

/-- An even kernel whose sums in the direction `k` vanish is a second difference in this direction. -/
theorem exists_second_sum {F : ℕ → ℕ → BKer} (h0 : UB F) (k : Fin 2)
    (he0 : ∀ᶠ L in atTop, ∀ h (x : LatticeSite), F L h (-x.1, x.2) = F L h x)
    (he1 : ∀ᶠ L in atTop, ∀ h (x : LatticeSite), F L h (x.1, -x.2) = F L h x)
    (hs : ∀ᶠ L in atTop, ∀ h x, ∑' j : ℤ, F L h (x + j • unitAxisStep k) = 0) :
    ∃ G, UB G ∧ ∀ᶠ L in atTop, ∀ h, star (dd k) * dd k * G L h = F L h ∧ star (G L h) = G L h := by
  obtain ⟨a, ha, C, h0'⟩ := id h0
  obtain ⟨G, hG⟩ := ob_choose (P := fun L n G => star (dd k) * dd k * G = F L n ∧ star G = G) (by
    filter_upwards [h0', he0, he1, hs] with L h1 e0 e1 h2 n
    refine ob_second_sum ha (h1.1 n).toPt k (fun x => ?_) ?_ (h2 n)
    · unfold obR
      split_ifs
      · exact e0 n x
      · exact e1 n x
    · ext x
      exact (e0 n (x.1, -x.2)).trans (e1 n x))
  refine ⟨G, ?_, hG⟩
  have h1 : UB fun L n => star (dd k) * G L n := ob_ub_div h0 k one_ne_zero (hG.mono fun L h2 n => by
    rw [one_smul, ← (h2 n).1]
    change star (dd k) * G L n * dd k = _
    ring)
  exact ob_ub_div h1 k (n := -1) (by norm_num) (Eventually.of_forall fun L n => by rw [← ob_star_dd, mul_comm])

end BKer

end PCMMassGap
