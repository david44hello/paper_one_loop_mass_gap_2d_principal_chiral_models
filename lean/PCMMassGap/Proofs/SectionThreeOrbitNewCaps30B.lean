-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitNewRep30B
import Mathlib

/-!
# Section 3, the canonical orbit: bounds of the orbit of the new lists

`v1.tex` lines 1190-1225. For each slot the new list is the substituted old list of the slot plus a part from the earlier slots (`nxtF`). The
substitution contracts by `1/4`, and `nxt_rep` bounds the part from the earlier slots, so that `slt_orbit_caps` applies.

* `nxt_caps_proof`: the bound of the orbit in the pair norms with the parameters `2 ^ h`, together with the bound of `nxtK`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. The parameters -/

/-- The square condition on the parameter gives the plain one. -/
lemma ncb_hist {L : ℕ} (hL : 1 ≤ L) {h : ℕ} {A : ℝ} (hh : A ^ 2 * (L : ℝ) ^ (-(h : ℤ)) ≤ 1) :
    A * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hz : 0 ≤ (L : ℝ) ^ (-(h : ℤ)) := by positivity
  have hz1 : (L : ℝ) ^ (-(h : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hL1 (by omega)
  nlinarith [mul_nonneg (sq_nonneg (A - 1)) hz]

/-- The same for the next depth. -/
lemma ncb_hist_succ {L : ℕ} (hL : 1 ≤ L) {h : ℕ} {A : ℝ} (hA : 0 ≤ A) (hh : A * (L : ℝ) ^ (-(h : ℤ)) ≤ 1) :
    A * (L : ℝ) ^ (-((h + 1 : ℕ) : ℤ)) ≤ 1 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  exact (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hL1 (by push_cast; omega)) hA).trans hh

/-- The parameters `2 ^ h` are allowed. -/
lemma ncb_two {L : ℕ} (hL : 16 ≤ L) (h : ℕ) : ((2 : ℝ) ^ h) ^ 2 * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 := by
  have hL1 : (4 : ℝ) ≤ L := by exact_mod_cast (show 4 ≤ L by omega)
  have hpos : (0 : ℝ) < (L : ℝ) ^ h := by positivity
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_one hpos, ← pow_mul, mul_comm h 2, pow_mul]
  norm_num
  exact pow_le_pow_left₀ (by norm_num) hL1 h

lemma ncb_deg : ∀ k ∈ Finset.range 7, k ≤ 6 := fun k hk => by have := Finset.mem_range.mp hk; omega

/-! ### 2. Values of the new functionals -/

section Values

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ}

/-- **Each new functional is its part from the earlier slots plus the substituted list of the slot.** -/
lemma ncb_val (H : TorCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ) (l : CanonLists M σ) {Y : CLeg M.dim → ℝ}
    (hY : LstFld Y) :
    Pkd T fam spec τ h l 2 4 Y = nxtF T fam spec τ 0 h l Y + slt_col fam h l.P4 Y ∧
    Pkd T fam spec τ h l 2 2 Y = nxtF T fam spec τ 1 h l Y + slt_qua fam h l.I2 Y ∧
    nxtR5 T fam spec τ h l Y = nxtF T fam spec τ 2 h l Y + slt_col fam h l.P5 Y ∧
    nxtR3 T fam spec τ h l Y = nxtF T fam spec τ 3 h l Y + slt_col fam h l.I3 Y ∧
    nxtR6 T fam spec τ h l Y = nxtF T fam spec τ 4 h l Y + slt_col fam h l.P6 Y ∧
    nxtR4 T fam spec τ h l Y = nxtF T fam spec τ 5 h l Y + slt_col fam h l.I4 Y ∧
    Pkd T fam spec τ h l 4 2 Y = nxtF T fam spec τ 6 h l Y + slt_qua fam h l.J2 Y := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := slt_val H hσ h l hY.1
  refine ⟨h0, h1, ?_, ?_, ?_, ?_, h6⟩
  · unfold nxtR5; rw [h2]; simp only [nxtF]; ring
  · unfold nxtR3; rw [h3]; simp only [nxtF]; ring
  · unfold nxtR6; rw [h4]; simp only [nxtF]; ring
  · unfold nxtR4; rw [h5]; simp only [nxtF]; ring

end Values

/-! ### 3. The bound of the orbit -/

/-- **Bounds of the orbit.** Contraction slot by slot, with a constant that depends on the earlier slots. The number `L₀` depends on the
constants `K` and on the rates only. -/
theorem nxt_caps_proof (S4 : SharpO4ClusterBlockInputs) (K : O4Consts) {τ σ : ℝ} (hσ0 : 0 < σ) (hσK : σ ≤ K.m_op / 2)
    (hστ : 200000 * σ ≤ τ) : ∃ L₀ : ℕ, 16 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 7 * τ ≤ σ * L →
    ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam → ∀ (M : PCMGroupRep)
      (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (spec : GroupObsSpec M L), TorCtx M T L fam spec τ →
      (∀ h, (nxtOrb T fam spec τ h : CanonLists M σ).IsInvariant T) →
      (∃ β : ℝ, 0 ≤ β ∧ ∀ h : ℕ, PairCap (2 ^ h) β (nxtOrb T fam spec τ h) (nxtOrb T fam spec τ (h + 1) : CanonLists M σ)) ∧
        ∃ G : ℝ, ∀ h : ℕ, pairNorm (2 ^ h) (nxtK T fam spec τ h (nxtOrb T fam spec τ h : CanonLists M σ),
          nxtK T fam spec τ (h + 1) (nxtOrb T fam spec τ (h + 1) : CanonLists M σ)) ≤ G := by
  have hσρ : σ < 2 * σ := by linarith
  obtain ⟨Lc, Cc, hLc, hCc, hcol⟩ := slt_color_step S4 K hσ0 hσK hσρ
  obtain ⟨Lq, Cq, hLq, hCq, hqua⟩ := slt_quad_step S4 K hσ0 hσK hσρ
  refine ⟨max Lc Lq, hLc.trans (le_max_left _ _), fun L _ hLL hσL fam hfam M T spec H hinv => ?_⟩
  have hL16 : 16 ≤ L := (hLc.trans (le_max_left _ _)).trans hLL
  have hL1 : 1 ≤ L := by omega
  obtain ⟨Dc, hDc, hcol⟩ := hcol L ((le_max_left _ _).trans hLL)
  obtain ⟨Dq, hDq, hqua⟩ := hqua L ((le_max_right _ _).trans hLL)
  obtain ⟨Bk, hBk, hkin⟩ := lst_rep_kin (M := M) H.toStepCtx
  set orb : ℕ → CanonLists M σ := fun h => nxtOrb T fam spec τ h with horb
  -- the kinetic form at the depths `h + 1`, `h + 2`
  have hKin : ∀ (h : ℕ) (A : ℝ), 0 ≤ A → A * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 →
      LstRep {2} A (2 * σ) Bk (lst_kin M fam (h + 1)) (lst_kin M fam (h + 2)) := fun h A hA hh =>
    lst_rep_mono hA (hkin (h + 1) A hA (ncb_hist_succ hL1 hA hh)) (Finset.Subset.refl _) (by linarith) le_rfl
  have h2 : ∀ k ∈ ({2} : Finset ℕ), k ≤ 6 := fun k hk => by rw [Finset.mem_singleton.mp hk]; norm_num
  have hv : ∀ (h : ℕ) (Y : CLeg M.dim → ℝ), LstFld Y → _ := fun h Y hY => ncb_val H hσL h (orb h) hY
  have hstep : ∀ (s : Fin 7) (β : ℝ), 0 ≤ β → ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ (h : ℕ) (A : ℝ), 0 ≤ A → A ≤ 2 ^ h →
      A ^ 2 * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 → (∀ t < s, slt_cap A β (orb h) (orb (h + 1)) t) →
      (∀ t < s, slt_cap A β (orb (h + 1)) (orb (h + 2)) t) → ∀ x ν : ℝ, slt_cap A x (orb h) (orb (h + 1)) s →
      slt_cap 0 ν (orb h) (orb (h + 1)) s →
      slt_cap A (x / 4 + B + A * (L : ℝ) ^ (-(h : ℤ)) * D * ν) (orb (h + 1)) (orb (h + 2)) s := by
    intro s β hβ
    obtain ⟨B, hB, hrep⟩ := nxt_rep H hσ0 hστ hσL s hβ
    have hC : 0 ≤ Cc * B := mul_nonneg (by linarith) hB
    have hQ : 0 ≤ Cq * B * (1 + Cq * Bk) :=
      mul_nonneg (mul_nonneg (by linarith) hB) (add_nonneg zero_le_one (mul_nonneg (by linarith) hBk))
    match s with
    | ⟨0, _⟩ =>
      refine ⟨Cc * B, Dc, hC, hDc, fun h A hA _ hh hs _ x ν hx hν => ?_⟩
      exact hcol fam hfam M 4 (by norm_num) (by norm_num) h A hA (ncb_hist hL1 hh) _ _ x ν hx hν _ ncb_deg B _ _ _ _
        (hrep h A hA hh _ _ (hinv h) (hinv (h + 1)) hs) (fun Y hY => (hv h Y hY).1) fun Y hY => (hv (h + 1) Y hY).1
    | ⟨1, _⟩ =>
      refine ⟨Cq * B * (1 + Cq * Bk), Dq, hQ, hDq, fun h A hA _ hh hs _ x ν hx hν => ?_⟩
      exact (hqua fam hfam M h A hA (ncb_hist hL1 hh) _ _ x ν hx hν _ _ ncb_deg h2 B Bk _ _ _ _ _ _
        (hrep h A hA hh _ _ (hinv h) (hinv (h + 1)) hs) (hKin h A hA (ncb_hist hL1 hh))
        (fun Y hY => (hv h Y hY).2.1) fun Y hY => (hv (h + 1) Y hY).2.1).2.2.2
    | ⟨2, _⟩ =>
      refine ⟨Cc * B, Dc, hC, hDc, fun h A hA _ hh hs _ x ν hx hν => ?_⟩
      exact hcol fam hfam M 5 (by norm_num) (by norm_num) h A hA (ncb_hist hL1 hh) _ _ x ν hx hν _ ncb_deg B _ _ _ _
        (hrep h A hA hh _ _ (hinv h) (hinv (h + 1)) hs) (fun Y hY => (hv h Y hY).2.2.1) fun Y hY => (hv (h + 1) Y hY).2.2.1
    | ⟨3, _⟩ =>
      refine ⟨Cc * B, Dc, hC, hDc, fun h A hA _ hh hs _ x ν hx hν => ?_⟩
      exact hcol fam hfam M 3 (by norm_num) (by norm_num) h A hA (ncb_hist hL1 hh) _ _ x ν hx hν _ ncb_deg B _ _ _ _
        (hrep h A hA hh _ _ (hinv h) (hinv (h + 1)) hs) (fun Y hY => (hv h Y hY).2.2.2.1)
        fun Y hY => (hv (h + 1) Y hY).2.2.2.1
    | ⟨4, _⟩ =>
      refine ⟨Cc * B, Dc, hC, hDc, fun h A hA _ hh hs _ x ν hx hν => ?_⟩
      exact hcol fam hfam M 6 (by norm_num) (by norm_num) h A hA (ncb_hist hL1 hh) _ _ x ν hx hν _ ncb_deg B _ _ _ _
        (hrep h A hA hh _ _ (hinv h) (hinv (h + 1)) hs) (fun Y hY => (hv h Y hY).2.2.2.2.1)
        fun Y hY => (hv (h + 1) Y hY).2.2.2.2.1
    | ⟨5, _⟩ =>
      refine ⟨Cc * B, Dc, hC, hDc, fun h A hA _ hh hs _ x ν hx hν => ?_⟩
      exact hcol fam hfam M 4 (by norm_num) (by norm_num) h A hA (ncb_hist hL1 hh) _ _ x ν hx hν _ ncb_deg B _ _ _ _
        (hrep h A hA hh _ _ (hinv h) (hinv (h + 1)) hs) (fun Y hY => (hv h Y hY).2.2.2.2.2.1)
        fun Y hY => (hv (h + 1) Y hY).2.2.2.2.2.1
    | ⟨6, _⟩ =>
      refine ⟨Cq * B * (1 + Cq * Bk), Dq, hQ, hDq, fun h A hA _ hh hs _ x ν hx hν => ?_⟩
      exact (hqua fam hfam M h A hA (ncb_hist hL1 hh) _ _ x ν hx hν _ _ ncb_deg h2 B Bk _ _ _ _ _ _
        (hrep h A hA hh _ _ (hinv h) (hinv (h + 1)) hs) (hKin h A hA (ncb_hist hL1 hh))
        (fun Y hY => (hv h Y hY).2.2.2.2.2.2) fun Y hY => (hv (h + 1) Y hY).2.2.2.2.2.2).2.2.2
  obtain ⟨β, hβ, hcap⟩ := slt_orbit_caps hL16 orb hstep
  refine ⟨⟨β, hβ, hcap⟩, ?_⟩
  obtain ⟨B, _, hrep⟩ := nxt_rep H hσ0 hστ hσL 6 hβ
  refine ⟨Cq * B, fun h => ?_⟩
  have hA : (0 : ℝ) ≤ 2 ^ h := by positivity
  have hh := ncb_two hL16 h
  have hs := slt_cap_iff.mp (hcap h)
  exact (hqua fam hfam M h (2 ^ h) hA (ncb_hist hL1 hh) (orb h).J2 (orb (h + 1)).J2 β β (hs 6)
    (grw_cap_mono hA le_rfl 6 (hs 6)) _ _ ncb_deg h2 B Bk _ _ _ _ _ _
    (hrep h _ hA hh _ _ (hinv h) (hinv (h + 1)) fun t _ => hs t) (hKin h _ hA (ncb_hist hL1 hh))
    (fun Y hY => (hv h Y hY).2.2.2.2.2.2) fun Y hY => (hv (h + 1) Y hY).2.2.2.2.2.2).2.2.1

end PCMMassGap
