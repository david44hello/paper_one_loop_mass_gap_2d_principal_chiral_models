-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.HalfAnnulusAndCutoff
public import PCMMassGap.Proofs.CutoffTrigBounds
public import PCMMassGap.Proofs.DiscreteTrigAndParseval
public import PCMMassGap.Proofs.ConcreteJointScore
public import PCMMassGap.Proofs.ConcreteSmoothPoly29
public import PCMMassGap.Proofs.ConcreteCellDerivBounds29
public import PCMMassGap.Proofs.ConcreteEqRes1And2Bounds29
public import PCMMassGap.Proofs.ConcreteFiveTermBridge29
public import PCMMassGap.Proofs.ConcreteModeAssembly29
public import PCMMassGap.Proofs.ConcreteModeCalculus29
public import PCMMassGap.Proofs.ConcretePhysicalLattice29
public import PCMMassGap.Proofs.ConcretePhysicalContact29
public import PCMMassGap.Proofs.ConcretePhysicalRes2Column29
public import PCMMassGap.Proofs.ConcretePhysicalEqRes2Final29
public import PCMMassGap.Proofs.ConcretePhysicalEqRes2Columns29
public import PCMMassGap.Proofs.ConcretePhysicalBracketPairFinal29
import PCMMassGap.Proofs.TransverseBoundMain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.2 Complete Ordered Bracket-Pair `L²` Assembly (`eq:bracketpair`)

Assembles the full `bracketpair_L2_sum_le_of_liu_6_5` bound (`v1.tex:699–739`) directly on
`jointCellMeasure M C` for ALL FOUR normalized physical blocks (`ũ_i ∈ {f_i, p_i g_i}`,
`ṽ_j ∈ {f_j, q_j g_j}`) via the rotation-only midpoint Fourier decomposition:
1. **`modeJointCurrent_ward_sum_le_of_liu_6_5`:** Direct transfer of `transverse_bound_of_moment_bound`
   to `jointCurrentOfField M C h T (modeMidField ...) (modeAnchorCoords ...)` via
   `ConcreteJointScore.integral_jointCurrentOfField_sq_eq` (zero extra coefficient witnesses!).
2. **`mid_rot_grad_fourier_decomp_29`:** Universal pointwise-in-`(z₁, z₂) : ℝ × ℝ` identity expanding
   `√2 χ(z) cos(π k_μ / S) φ_i(2π k·z) * [S (ṽ_j(z + δ e_μ) - ṽ_j(z - δ e_μ))]`
   into `∑ r ∈ cutoffBox2 m, ∑ s : Fin 4, coef(r, s) * χ(z) * trig(r, s)(2π n(r, s)·z)` with
   `|coef(r, s)| ≤ |c2 r|` (`∑ |c2 r| ≤ 16`) and `n(r, s) = (k ± l) ± r`!
3. **`bracketpair_L2_sum_le_of_liu_6_5`:** Splits `J(p B_{ũ_i} (d_S ṽ_j), p BuF_anc i j)` into
   `J(M, M_anc) + J(R_edge, 0) + J(0, δ_anc)` and bounds all three parts with zero `L`-growth:
   - Main term via (1), (2), and `carrier_weight_sum_le`;
   - Edge remainder via `endpoint_avg_normPhysMode_sub_mid_le`, `crude_jointCurrent_L2_le`, and `halfAnnulus_inv_sum_le`;
   - Anchor remainder via `pure_noise_anchor_L2_le`, `1 - cos(π k_μ / S) ≤ p² / (8 S²)`, and `halfAnnulus_inv_sum_le`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Direct `transverse_bound_of_moment_bound` Transfer to `jointCurrentOfField` -/

/-- Single-coordinate anchor array placing `modeAnchorVal L m n phase c` in coordinate `(μ, a)`
and `0` elsewhere. -/
public noncomputable def modeAnchorCoords (M : PCMGroupRep) (L m : ℕ) (n : ℤ × ℤ) (phase : ℝ → ℝ)
    (μ : Fin 2) (a : Fin M.dim) (c : Fin L × Fin L) (idx : Fin 2 × Fin M.dim) : ℝ :=
  if idx = (μ, a) then modeAnchorVal L m n phase c else 0

/-- Direct transfer of `transverse_bound_of_moment_bound` to `jointCurrentOfField` via
`ConcreteJointScore.integral_jointCurrentOfField_sq_eq`! -/
public theorem modeJointCurrent_ward_sum_le_of_liu_6_5
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (L_in : LiuPinnedCellInputs) :
    ∃ b₀ : ℕ, 1 ≤ b₀ ∧
      ∀ b : ℕ, b₀ ≤ b →
        ∃ C_W B0_W : ℝ, 0 < C_W ∧ 16 ≤ B0_W ∧
          ∀ (B0 : ℝ), B0_W ≤ B0 →
          ∀ (β : ℝ), 0 < β →
          let B := max B0 (1 + β * (M.repDim : ℝ))
          let Cstar := 8 * Real.pi / (M.cG / 2) + 2
          ∀ (R L : ℕ), 1 ≤ R → 1 ≤ L →
          ∀ (C : PinnedCellData M β (R * L)) (h : ℝ),
            1 ≤ h → h ≤ B →
            concretePinnedHessianSup M β R ≤ h →
            Real.log (2 + ((R * L : ℕ) : ℝ)) ≤ Cstar * B →
            B ^ (10 * b) ≤ (L : ℝ) →
            Real.log (L : ℝ) ≤ h →
            let M_cut := B ^ b
            let K := (L : ℝ) / B ^ (4 * b)
            let m := Nat.ceil (B ^ 4)
            ∀ (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
              (∀ a, (T a)ᴴ = -T a) →
              (∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) →
              (∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a)) →
            (∑ n ∈ intFreqDisk2Pi (4 * K), (M_cut + norm2Pi n)⁻¹ ^ 2 *
              ∑ a : Fin M.dim, ∑ μ : Fin 2,
                let fC := modeMidField (R * L) m n Real.cos (T a) μ
                let fS := modeMidField (R * L) m n Real.sin (T a) μ
                ((∫ p, (jointCurrentOfField M C h T fC.1 fC.2 (modeAnchorCoords M L m n Real.cos μ a) p) ^ 2
                    ∂(jointCellMeasure M C)) +
                 (∫ p, (jointCurrentOfField M C h T fS.1 fS.2 (modeAnchorCoords M L m n Real.sin μ a) p) ^ 2
                    ∂(jointCellMeasure M C)))) ≤
              C_W * (h + 1) * (h + 2 + Real.log (L : ℝ)) := by
  obtain ⟨b₀, hb₀, hspec⟩ := transverse_bound_of_moment_bound L_in.liu_prop_5_1 M hM
  refine ⟨b₀, hb₀, fun b hb => ?_⟩
  obtain ⟨C_W, B0_W, hCW, hB0W, hliu⟩ := hspec b hb
  refine ⟨C_W, B0_W, hCW, hB0W, fun B0 hB0 β hβ R L hR hL C h hh1 hhB hH hRL hLbig hlogh
      T hskew horth hexp => ?_⟩
  have hT_lie : ∀ a, IsInLieAlg M (T a) := fun a => ⟨hskew a, hexp a⟩
  have hmain := hliu B0 hB0 β hβ R L hR hL C h hh1 hhB hH hRL hLbig hlogh T hT_lie horth
  have heq_single : ∀ (n : ℤ × ℤ) (a : Fin M.dim) (μ : Fin 2) (phase : ℝ → ℝ),
      let m := Nat.ceil ((max B0 (1 + β * (M.repDim : ℝ))) ^ 4)
      let f := modeMidField (R * L) m n phase (T a) μ
      let A_pair : Matrix (Fin M.repDim) (Fin M.repDim) ℂ × Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        if μ = 0 then (T a, 0) else (0, T a)
      (∫ p, (jointCurrentOfField M C h T f.1 f.2 (modeAnchorCoords M L m n phase μ a) p) ^ 2
        ∂(jointCellMeasure M C)) =
      ringExpect M C (fun ω_ring =>
        (ringFieldCurrent M C f.1 f.2 ω_ring) ^ 2 +
        ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          (modeAnchorVal L m n phase c) ^ 2 *
            ((h + 1) - pinnedCellHessian M (restrictSubcell C ω_ring c) A_pair.1 A_pair.2)) := fun n a μ phase => by
    intro m f A_pair
    rw [integral_jointCurrentOfField_sq_eq M hM hβ (by linarith) hR hL C T hskew horth hexp hH]
    congr 1; funext ω_ring; congr 1; congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsum_sq : (∑ i : Fin 2 × Fin M.dim, (modeAnchorCoords M L m n phase μ a c i) ^ 2) =
        (modeAnchorVal L m n phase c) ^ 2 := by
      unfold modeAnchorCoords; rw [Finset.sum_eq_single (μ, a)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlc : (linCombPair T (modeAnchorCoords M L m n phase μ a c)).1 =
          ((modeAnchorVal L m n phase c : ℝ) : ℂ) • A_pair.1 ∧
        (linCombPair T (modeAnchorCoords M L m n phase μ a c)).2 =
          ((modeAnchorVal L m n phase c : ℝ) : ℂ) • A_pair.2 := by
      unfold linCombPair modeAnchorCoords; dsimp only [A_pair]
      by_cases hμ : μ = 0
      · subst hμ; simp only [↓reduceIte]
        constructor
        · rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ a) h
        · rw [smul_zero]; refine Finset.sum_eq_zero fun b _ => by simp
      · have hμ1 : μ = 1 := by omega
        subst hμ1; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
        constructor
        · rw [smul_zero]; refine Finset.sum_eq_zero fun b _ => by simp
        · rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ a) h
    have hhess_sc : pinnedCellHessian M (restrictSubcell C ω_ring c)
          (linCombPair T (modeAnchorCoords M L m n phase μ a c)).1
          (linCombPair T (modeAnchorCoords M L m n phase μ a c)).2 =
        (modeAnchorVal L m n phase c) ^ 2 *
          pinnedCellHessian M (restrictSubcell C ω_ring c) A_pair.1 A_pair.2 := by
      let v : Fin (2 * M.dim) → ℝ := (modeAnchorCoords M L m n phase μ a c) ∘ finProdFinEquiv.symm
      let e : Fin (2 * M.dim) → ℝ := fun i => if i = finProdFinEquiv (μ, a) then 1 else 0
      have hv_eq : v = fun i => modeAnchorVal L m n phase c * e i := by
        ext i; dsimp only [v, e, Function.comp_apply]; unfold modeAnchorCoords
        by_cases h1 : i = finProdFinEquiv (μ, a)
        · subst h1; simp
        · have h2 : finProdFinEquiv.symm i ≠ (μ, a) := fun h => h1 (by rw [← h, Equiv.apply_symm_apply])
          simp only [h1, ↓reduceIte, mul_zero]; rw [ite_eq_right h2]
      have h1 := cellHessianMat_quad_eq M (restrictSubcell C ω_ring c) T v
      have h2 := cellHessianMat_quad_eq M (restrictSubcell C ω_ring c) T e
      have hv_comp : v ∘ finProdFinEquiv = modeAnchorCoords M L m n phase μ a c := by
        ext i; simp [v]
      have he_lc : (linCombPair T (e ∘ finProdFinEquiv)).1 = A_pair.1 ∧
          (linCombPair T (e ∘ finProdFinEquiv)).2 = A_pair.2 := by
        unfold linCombPair; dsimp only [A_pair, e, Function.comp_apply]
        by_cases hμ : μ = 0
        · subst hμ; simp only [↓reduceIte]
          constructor
          · rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ a) h
          · refine Finset.sum_eq_zero fun b _ => by simp
        · have hμ1 : μ = 1 := by omega
          subst hμ1; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
          constructor
          · refine Finset.sum_eq_zero fun b _ => by simp
          · rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ a) h
      rw [hv_comp] at h1; rw [he_lc.1, he_lc.2] at h2
      rw [← h1, ← h2, hv_eq]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_sq, hhess_sc]; ring
  refine le_trans (le_of_eq ?_) hmain
  refine Finset.sum_congr rfl fun n _ => congrArg _ (Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun μ _ => by
      dsimp only; rw [heq_single n a μ Real.cos, heq_single n a μ Real.sin])

/-! ### 2. Universal Midpoint Rotation × Exact Gradient 4-Term Fourier Expansion -/

/-- Exact trig product-to-sum helper: for ANY `b1 b2 : Bool` and `A B : ℝ`,
`2 * (if b1 then modePhaseG σ₁ A else modePhaseF σ₁ A) * (if b2 then modePhaseG σ₂ B else modePhaseF σ₂ B)`
equals `s₁ * trig₁ (A + B) + s₂ * trig₂ (A - B)` with `|s₁| = |s₂| = 1` and `trig₁, trig₂ ∈ {cos, sin}`! -/
private lemma two_mul_phase_prod_eq_29 (isG₁ isG₂ σ₁ σ₂ : Bool) :
    ∃ (s₁ s₂ : ℝ) (isSin₁ isSin₂ : Bool), |s₁| = 1 ∧ |s₂| = 1 ∧
      ∀ A B : ℝ,
        2 * (if isG₁ then modePhaseG σ₁ A else modePhaseF σ₁ A) *
            (if isG₂ then modePhaseG σ₂ B else modePhaseF σ₂ B) =
          s₁ * (if isSin₁ then Real.sin (A + B) else Real.cos (A + B)) +
          s₂ * (if isSin₂ then Real.sin (A - B) else Real.cos (A - B)) := by
  have hcc : ∀ A B, 2 * Real.cos A * Real.cos B = 1 * Real.cos (A + B) + 1 * Real.cos (A - B) := fun A B => by
    rw [Real.cos_add, Real.cos_sub]; ring
  have hss : ∀ A B, 2 * Real.sin A * Real.sin B = (-1) * Real.cos (A + B) + 1 * Real.cos (A - B) := fun A B => by
    rw [Real.cos_add, Real.cos_sub]; ring
  have hcs : ∀ A B, 2 * Real.cos A * Real.sin B = 1 * Real.sin (A + B) + (-1) * Real.sin (A - B) := fun A B => by
    rw [Real.sin_add, Real.sin_sub]; ring
  have hsc : ∀ A B, 2 * Real.sin A * Real.cos B = 1 * Real.sin (A + B) + 1 * Real.sin (A - B) := fun A B => by
    rw [Real.sin_add, Real.sin_sub]; ring
  cases isG₁ <;> cases σ₁ <;> cases isG₂ <;> cases σ₂ <;>
    simp only [modePhaseF, modePhaseG, ↓reduceIte, Bool.false_eq_true]
  · exact ⟨1, 1, false, false, by norm_num, by norm_num, fun A B => by simpa using hcc A B⟩
  · exact ⟨1, -1, true, true, by norm_num, by norm_num, fun A B => by simpa using hcs A B⟩
  · exact ⟨1, -1, true, true, by norm_num, by norm_num, fun A B => by simpa using hcs A B⟩
  · exact ⟨-1, -1, false, false, by norm_num, by norm_num, fun A B => by simp; linarith [hcc A B]⟩
  · exact ⟨1, 1, true, true, by norm_num, by norm_num, fun A B => by simpa using hsc A B⟩
  · exact ⟨-1, 1, false, false, by norm_num, by norm_num, fun A B => by simpa using hss A B⟩
  · exact ⟨-1, 1, false, false, by norm_num, by norm_num, fun A B => by simpa using hss A B⟩
  · exact ⟨-1, -1, true, true, by norm_num, by norm_num, fun A B => by simp; linarith [hsc A B]⟩
  · exact ⟨1, 1, true, true, by norm_num, by norm_num, fun A B => by simpa using hsc A B⟩
  · exact ⟨-1, 1, false, false, by norm_num, by norm_num, fun A B => by simpa using hss A B⟩
  · exact ⟨-1, 1, false, false, by norm_num, by norm_num, fun A B => by simpa using hss A B⟩
  · exact ⟨-1, -1, true, true, by norm_num, by norm_num, fun A B => by simp; linarith [hsc A B]⟩
  · exact ⟨-1, -1, false, false, by norm_num, by norm_num, fun A B => by simp; linarith [hcc A B]⟩
  · exact ⟨-1, 1, true, true, by norm_num, by norm_num, fun A B => by simp; linarith [hcs A B]⟩
  · exact ⟨-1, 1, true, true, by norm_num, by norm_num, fun A B => by simp; linarith [hcs A B]⟩
  · exact ⟨1, 1, false, false, by norm_num, by norm_num, fun A B => by simp; linarith [hcc A B]⟩

/-- Universal exact 4-term Fourier expansion of
`√2 * cutoffChiReal m z₁ z₂ * cos(π k_μ / S) * φ_i(2π k·z) * [S * (ṽ_j(z + δ e_μ) - ṽ_j(z - δ e_μ))]`
valid at EVERY `(z₁, z₂) : ℝ × ℝ` (hence simultaneously on edge midpoints AND cell corners!!). -/
public theorem mid_rot_grad_fourier_decomp_29
    {M : PCMGroupRep} {S m : ℕ} (hS : 1 ≤ S) (μ : Fin 2)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut)
    (c2 : ℤ × ℤ → ℝ)
    (hc2_rep : ∀ z₁ z₂ : ℝ, cutoffChiReal m z₁ z₂ =
      ∑ q ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ)) ×ˢ Finset.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ)),
        c2 q * Real.cos (2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂)))
    (isG_i isG_j : Bool) (i j : OrderedModeIdx M M_cut K_cut) :
    let k := i.2.2.1
    let l := j.2.2.1
    let δ : ℝ := (2 * (S : ℝ))⁻¹
    let ak : ℝ := Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) / (S : ℝ)
    let φi : ℝ → ℝ := fun t => if isG_i then modePhaseG i.2.1 t else modePhaseF i.2.1 t
    let dSv : ℝ → ℝ → ℝ := fun z₁ z₂ =>
      if μ = 0 then (S : ℝ) * (normPhysModeScalar m isG_j j (z₁ + δ) z₂ - normPhysModeScalar m isG_j j (z₁ - δ) z₂)
      else (S : ℝ) * (normPhysModeScalar m isG_j j z₁ (z₂ + δ) - normPhysModeScalar m isG_j j z₁ (z₂ - δ))
    let carrier : ℤ × ℤ → Fin 4 → ℤ × ℤ := fun r s =>
      match s with
      | ⟨0, _⟩ => (k.1 + l.1 + r.1, k.2 + l.2 + r.2)
      | ⟨1, _⟩ => (k.1 - l.1 - r.1, k.2 - l.2 - r.2)
      | ⟨2, _⟩ => (k.1 + l.1 - r.1, k.2 + l.2 - r.2)
      | ⟨3, _⟩ => (k.1 - l.1 + r.1, k.2 - l.2 + r.2)
    ∃ (coef : ℤ × ℤ → Fin 4 → ℝ) (isSin : Fin 4 → Bool),
      (∀ r ∈ cutoffBox2 m, ∀ s : Fin 4, |coef r s| ≤ |c2 r|) ∧
      (∀ z₁ z₂ : ℝ,
        Real.sqrt 2 * cutoffChiReal m z₁ z₂ * Real.cos ak * φi (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂)) *
            dSv z₁ z₂ =
          ∑ r ∈ cutoffBox2 m, ∑ s : Fin 4,
            coef r s * (cutoffChiReal m z₁ z₂ *
              (if isSin s then Real.sin (2 * Real.pi * (((carrier r s).1 : ℝ) * z₁ + ((carrier r s).2 : ℝ) * z₂))
               else Real.cos (2 * Real.pi * (((carrier r s).1 : ℝ) * z₁ + ((carrier r s).2 : ℝ) * z₂))))) := by
  intro k l δ ak φi dSv carrier
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hq_ge : M_cut ≤ norm2Pi l := by rw [← freq2PiNorm_eq_norm2Pi]; exact (mem_halfAnnulusInt_ge_M hM_pos.le j.2.2.2).1
  have hq_pos : 0 < norm2Pi l := lt_of_lt_of_le hM_pos hq_ge
  -- Product-to-sum for `φi` against the derivative phase of `ψj` (`isG_j' = !isG_j`)
  obtain ⟨s₁, s₂, isSin₁, isSin₂, hs1, hs2, hprod2⟩ := two_mul_phase_prod_eq_29 isG_i (!isG_j) i.2.1 j.2.1
  let sgn_j : ℝ := if isG_j then 1 else -1
  have hsgn_abs : |sgn_j| = 1 := by dsimp only [sgn_j]; split_ifs <;> norm_num
  let mP : ℤ × ℤ → ℝ := fun r =>
    sgn_j * Real.cos ak * ((S : ℝ) * Real.sin (Real.pi * (if μ = 0 then ((l.1 + r.1 : ℤ) : ℝ) else ((l.2 + r.2 : ℤ) : ℝ)) / (S : ℝ)) / norm2Pi l)
  let mM : ℤ × ℤ → ℝ := fun r =>
    sgn_j * Real.cos ak * ((S : ℝ) * Real.sin (Real.pi * (if μ = 0 then ((l.1 - r.1 : ℤ) : ℝ) else ((l.2 - r.2 : ℤ) : ℝ)) / (S : ℝ)) / norm2Pi l)
  let coef : ℤ × ℤ → Fin 4 → ℝ := fun r s =>
    match s with
    | ⟨0, _⟩ => c2 r * mP r * s₁
    | ⟨1, _⟩ => c2 r * mP r * s₂
    | ⟨2, _⟩ => c2 r * mM r * s₁
    | ⟨3, _⟩ => c2 r * mM r * s₂
  let isSin : Fin 4 → Bool := fun s =>
    match s with
    | ⟨0, _⟩ => isSin₁
    | ⟨1, _⟩ => isSin₂
    | ⟨2, _⟩ => isSin₁
    | ⟨3, _⟩ => isSin₂
  have hm_le : ∀ r ∈ cutoffBox2 m, |mP r| ≤ 1 ∧ |mM r| ≤ 1 := by
    intro r hr
    rcases Finset.mem_product.mp hr with ⟨hr1, hr2⟩
    rcases Finset.mem_Icc.mp hr1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp hr2 with ⟨_, _⟩
    have hrm : |(if μ = 0 then (r.1 : ℝ) else (r.2 : ℝ))| ≤ 2 * (m : ℝ) := by
      split_ifs <;> rw [abs_le] <;> constructor <;> exact_mod_cast (by omega : _)
    have hlm : 2 * Real.pi * |(if μ = 0 then (l.1 : ℝ) else (l.2 : ℝ))| ≤ norm2Pi l := by
      unfold norm2Pi; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      split_ifs
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (l.2 : ℝ)])
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (l.1 : ℝ)])
    have hbd_pm : ∀ (sgn : ℝ), |sgn| = 1 →
        |(S : ℝ) * Real.sin (Real.pi * ((if μ = 0 then (l.1 : ℝ) else (l.2 : ℝ)) +
          sgn * (if μ = 0 then (r.1 : ℝ) else (r.2 : ℝ))) / (S : ℝ)) / norm2Pi l| ≤ 1 := fun sgn hsgn => by
      rw [abs_div, abs_of_pos hq_pos, div_le_one hq_pos, abs_mul, abs_of_pos hS_pos]
      calc (S : ℝ) * |Real.sin _|
          ≤ (S : ℝ) * |Real.pi * ((if μ = 0 then (l.1 : ℝ) else (l.2 : ℝ)) +
              sgn * (if μ = 0 then (r.1 : ℝ) else (r.2 : ℝ))) / (S : ℝ)| :=
            mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hS_pos.le
        _ = Real.pi * |(if μ = 0 then (l.1 : ℝ) else (l.2 : ℝ)) +
              sgn * (if μ = 0 then (r.1 : ℝ) else (r.2 : ℝ))| := by
            rw [abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos Real.pi_pos]; field_simp [hS_pos.ne']
        _ ≤ Real.pi * (|(if μ = 0 then (l.1 : ℝ) else (l.2 : ℝ))| + |(if μ = 0 then (r.1 : ℝ) else (r.2 : ℝ))|) := by
            refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq ?_) Real.pi_pos.le
            rw [abs_mul, hsgn, one_mul]
        _ ≤ norm2Pi l / 2 + 2 * Real.pi * (m : ℝ) := by nlinarith [Real.pi_pos, hlm, hrm]
        _ ≤ norm2Pi l := by linarith
    constructor
    · dsimp only [mP]; rw [abs_mul, abs_mul, hsgn_abs, one_mul]
      have h1 : (if μ = 0 then ((l.1 + r.1 : ℤ) : ℝ) else ((l.2 + r.2 : ℤ) : ℝ)) =
          (if μ = 0 then (l.1 : ℝ) else (l.2 : ℝ)) + 1 * (if μ = 0 then (r.1 : ℝ) else (r.2 : ℝ)) := by
        split_ifs <;> (push_cast; ring)
      rw [h1]
      exact (mul_le_mul (Real.abs_cos_le_one ak) (hbd_pm 1 (by norm_num)) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · dsimp only [mM]; rw [abs_mul, abs_mul, hsgn_abs, one_mul]
      have h1 : (if μ = 0 then ((l.1 - r.1 : ℤ) : ℝ) else ((l.2 - r.2 : ℤ) : ℝ)) =
          (if μ = 0 then (l.1 : ℝ) else (l.2 : ℝ)) + (-1) * (if μ = 0 then (r.1 : ℝ) else (r.2 : ℝ)) := by
        split_ifs <;> (push_cast; ring)
      rw [h1]
      exact (mul_le_mul (Real.abs_cos_le_one ak) (hbd_pm (-1) (by norm_num)) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  refine ⟨coef, isSin, ?_, ?_⟩
  · intro r hr s
    fin_cases s <;> dsimp only [coef] <;> rw [abs_mul, abs_mul]
    · rw [hs1, mul_one]; exact mul_le_of_le_one_right (abs_nonneg _) (hm_le r hr).1
    · rw [hs2, mul_one]; exact mul_le_of_le_one_right (abs_nonneg _) (hm_le r hr).1
    · rw [hs1, mul_one]; exact mul_le_of_le_one_right (abs_nonneg _) (hm_le r hr).2
    · rw [hs2, mul_one]; exact mul_le_of_le_one_right (abs_nonneg _) (hm_le r hr).2
  · intro z₁ z₂
    let θk : ℝ := 2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂)
    let θl : ℝ := 2 * Real.pi * ((l.1 : ℝ) * z₁ + (l.2 : ℝ) * z₂)
    let al : ℝ := Real.pi * (if μ = 0 then (l.1 : ℝ) else (l.2 : ℝ)) / (S : ℝ)
    let θr : ℤ × ℤ → ℝ := fun r => 2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * z₂)
    let br : ℤ × ℤ → ℝ := fun r => Real.pi * (if μ = 0 then (r.1 : ℝ) else (r.2 : ℝ)) / (S : ℝ)
    let ψj : ℝ → ℝ := fun t => if isG_j then modePhaseG j.2.1 t else modePhaseF j.2.1 t
    let ψj' : ℝ → ℝ := fun t => if (!isG_j) then modePhaseG j.2.1 t else modePhaseF j.2.1 t
    -- Trig difference identity for `cos(θr + b) ψj(θl + a) - cos(θr - b) ψj(θl - a)`
    have hdiff_r : ∀ r : ℤ × ℤ,
        Real.cos (θr r + br r) * ψj (θl + al) - Real.cos (θr r - br r) * ψj (θl - al) =
        sgn_j * (Real.sin (al + br r) * ψj' (θl + θr r) + Real.sin (al - br r) * ψj' (θl - θr r)) := fun r => by
      dsimp only [ψj, ψj', sgn_j]
      cases isG_j <;> cases j.2.1 <;>
        simp only [modePhaseF, modePhaseG, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub] <;> ring
    have hdSv_eq : dSv z₁ z₂ = Real.sqrt 2 * (norm2Pi l)⁻¹ * (S : ℝ) *
        ∑ r ∈ cutoffBox2 m, c2 r * (sgn_j * (Real.sin (al + br r) * ψj' (θl + θr r) + Real.sin (al - br r) * ψj' (θl - θr r))) := by
      dsimp only [dSv]; unfold normPhysModeScalar
      have harg_p : ∀ q : ℤ × ℤ,
          (if μ = 0 then 2 * Real.pi * ((q.1 : ℝ) * (z₁ + δ) + (q.2 : ℝ) * z₂)
           else 2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * (z₂ + δ))) =
          2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂) + Real.pi * (if μ = 0 then (q.1 : ℝ) else (q.2 : ℝ)) / (S : ℝ) := fun q => by
        dsimp only [δ]; split_ifs <;> field_simp [hS_pos.ne'] <;> ring
      have harg_m : ∀ q : ℤ × ℤ,
          (if μ = 0 then 2 * Real.pi * ((q.1 : ℝ) * (z₁ - δ) + (q.2 : ℝ) * z₂)
           else 2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * (z₂ - δ))) =
          2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂) - Real.pi * (if μ = 0 then (q.1 : ℝ) else (q.2 : ℝ)) / (S : ℝ) := fun q => by
        dsimp only [δ]; split_ifs <;> field_simp [hS_pos.ne'] <;> ring
      by_cases hμ : μ = 0
      · simp only [hμ, ↓reduceIte] at harg_p harg_m ⊢
        rw [harg_p l, harg_m l, hc2_rep (z₁ + δ) z₂, hc2_rep (z₁ - δ) z₂]
        have h1 : ∀ r, 2 * Real.pi * ((r.1 : ℝ) * (z₁ + δ) + (r.2 : ℝ) * z₂) = θr r + br r := fun r => by
          simpa [θr, br, hμ] using harg_p r
        have h2 : ∀ r, 2 * Real.pi * ((r.1 : ℝ) * (z₁ - δ) + (r.2 : ℝ) * z₂) = θr r - br r := fun r => by
          simpa [θr, br, hμ] using harg_m r
        have hpa : 2 * Real.pi * ((l.1 : ℝ) * z₁ + (l.2 : ℝ) * z₂) + Real.pi * (l.1 : ℝ) / (S : ℝ) = θl + al := by
          dsimp only [θl, al]; simp [hμ]
        have hma : 2 * Real.pi * ((l.1 : ℝ) * z₁ + (l.2 : ℝ) * z₂) - Real.pi * (l.1 : ℝ) / (S : ℝ) = θl - al := by
          dsimp only [θl, al]; simp [hμ]
        simp_rw [h1, h2, hpa, hma]
        dsimp only [cutoffBox2, ψj, l]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hdr := hdiff_r r; dsimp only [ψj] at hdr
        calc (S : ℝ) * (Real.sqrt 2 * (norm2Pi j.2.2.1)⁻¹ * (c2 r * Real.cos (θr r + br r)) *
                (if isG_j then modePhaseG j.2.1 (θl + al) else modePhaseF j.2.1 (θl + al)) -
              Real.sqrt 2 * (norm2Pi j.2.2.1)⁻¹ * (c2 r * Real.cos (θr r - br r)) *
                (if isG_j then modePhaseG j.2.1 (θl - al) else modePhaseF j.2.1 (θl - al)))
            = Real.sqrt 2 * (norm2Pi j.2.2.1)⁻¹ * (S : ℝ) * (c2 r *
                (Real.cos (θr r + br r) * (if isG_j then modePhaseG j.2.1 (θl + al) else modePhaseF j.2.1 (θl + al)) -
                 Real.cos (θr r - br r) * (if isG_j then modePhaseG j.2.1 (θl - al) else modePhaseF j.2.1 (θl - al)))) := by ring
          _ = _ := by rw [hdr]
      · simp only [hμ, ↓reduceIte] at harg_p harg_m ⊢
        rw [harg_p l, harg_m l, hc2_rep z₁ (z₂ + δ), hc2_rep z₁ (z₂ - δ)]
        have h1 : ∀ r, 2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * (z₂ + δ)) = θr r + br r := fun r => by
          simpa [θr, br, hμ] using harg_p r
        have h2 : ∀ r, 2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * (z₂ - δ)) = θr r - br r := fun r => by
          simpa [θr, br, hμ] using harg_m r
        have hpa : 2 * Real.pi * ((l.1 : ℝ) * z₁ + (l.2 : ℝ) * z₂) + Real.pi * (l.2 : ℝ) / (S : ℝ) = θl + al := by
          dsimp only [θl, al]; simp [hμ]
        have hma : 2 * Real.pi * ((l.1 : ℝ) * z₁ + (l.2 : ℝ) * z₂) - Real.pi * (l.2 : ℝ) / (S : ℝ) = θl - al := by
          dsimp only [θl, al]; simp [hμ]
        simp_rw [h1, h2, hpa, hma]
        dsimp only [cutoffBox2, ψj, l]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hdr := hdiff_r r; dsimp only [ψj] at hdr
        calc (S : ℝ) * (Real.sqrt 2 * (norm2Pi j.2.2.1)⁻¹ * (c2 r * Real.cos (θr r + br r)) *
                (if isG_j then modePhaseG j.2.1 (θl + al) else modePhaseF j.2.1 (θl + al)) -
              Real.sqrt 2 * (norm2Pi j.2.2.1)⁻¹ * (c2 r * Real.cos (θr r - br r)) *
                (if isG_j then modePhaseG j.2.1 (θl - al) else modePhaseF j.2.1 (θl - al)))
            = Real.sqrt 2 * (norm2Pi j.2.2.1)⁻¹ * (S : ℝ) * (c2 r *
                (Real.cos (θr r + br r) * (if isG_j then modePhaseG j.2.1 (θl + al) else modePhaseF j.2.1 (θl + al)) -
                 Real.cos (θr r - br r) * (if isG_j then modePhaseG j.2.1 (θl - al) else modePhaseF j.2.1 (θl - al)))) := by ring
          _ = _ := by rw [hdr]
    rw [hdSv_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fin.sum_univ_four]
    dsimp only [coef, isSin, carrier]
    have haP : al + br r = Real.pi * (if μ = 0 then ((l.1 + r.1 : ℤ) : ℝ) else ((l.2 + r.2 : ℤ) : ℝ)) / (S : ℝ) := by
      dsimp only [al, br]; split_ifs <;> (push_cast; ring)
    have haM : al - br r = Real.pi * (if μ = 0 then ((l.1 - r.1 : ℤ) : ℝ) else ((l.2 - r.2 : ℤ) : ℝ)) / (S : ℝ) := by
      dsimp only [al, br]; split_ifs <;> (push_cast; ring)
    have h0 : 2 * Real.pi * (((k.1 + l.1 + r.1 : ℤ) : ℝ) * z₁ + ((k.2 + l.2 + r.2 : ℤ) : ℝ) * z₂) = θk + (θl + θr r) := by
      dsimp only [θk, θl, θr]; push_cast; ring
    have h1 : 2 * Real.pi * (((k.1 - l.1 - r.1 : ℤ) : ℝ) * z₁ + ((k.2 - l.2 - r.2 : ℤ) : ℝ) * z₂) = θk - (θl + θr r) := by
      dsimp only [θk, θl, θr]; push_cast; ring
    have h2 : 2 * Real.pi * (((k.1 + l.1 - r.1 : ℤ) : ℝ) * z₁ + ((k.2 + l.2 - r.2 : ℤ) : ℝ) * z₂) = θk + (θl - θr r) := by
      dsimp only [θk, θl, θr]; push_cast; ring
    have h3 : 2 * Real.pi * (((k.1 - l.1 + r.1 : ℤ) : ℝ) * z₁ + ((k.2 - l.2 + r.2 : ℤ) : ℝ) * z₂) = θk - (θl - θr r) := by
      dsimp only [θk, θl, θr]; push_cast; ring
    rw [h0, h1, h2, h3]
    have hRHS :
        c2 r * mP r * s₁ * (cutoffChiReal m z₁ z₂ * if isSin₁ then Real.sin (θk + (θl + θr r)) else Real.cos (θk + (θl + θr r))) +
        c2 r * mP r * s₂ * (cutoffChiReal m z₁ z₂ * if isSin₂ then Real.sin (θk - (θl + θr r)) else Real.cos (θk - (θl + θr r))) +
        c2 r * mM r * s₁ * (cutoffChiReal m z₁ z₂ * if isSin₁ then Real.sin (θk + (θl - θr r)) else Real.cos (θk + (θl - θr r))) +
        c2 r * mM r * s₂ * (cutoffChiReal m z₁ z₂ * if isSin₂ then Real.sin (θk - (θl - θr r)) else Real.cos (θk - (θl - θr r))) =
        cutoffChiReal m z₁ z₂ *
          (c2 r * mP r * ((s₁ * if isSin₁ then Real.sin (θk + (θl + θr r)) else Real.cos (θk + (θl + θr r))) +
            s₂ * if isSin₂ then Real.sin (θk - (θl + θr r)) else Real.cos (θk - (θl + θr r))) +
           c2 r * mM r * ((s₁ * if isSin₁ then Real.sin (θk + (θl - θr r)) else Real.cos (θk + (θl - θr r))) +
            s₂ * if isSin₂ then Real.sin (θk - (θl - θr r)) else Real.cos (θk - (θl - θr r)))) := by ring
    rw [hRHS, ← hprod2 θk (θl + θr r), ← hprod2 θk (θl - θr r)]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    dsimp only [mP, mM, φi, ψj', θk]; rw [← haP, ← haM]
    calc Real.sqrt 2 * cutoffChiReal m z₁ z₂ * Real.cos ak * (if isG_i then modePhaseG i.2.1 θk else modePhaseF i.2.1 θk) *
            (Real.sqrt 2 * (norm2Pi l)⁻¹ * (S : ℝ) * (c2 r * (sgn_j * (Real.sin (al + br r) * ψj' (θl + θr r) +
              Real.sin (al - br r) * ψj' (θl - θr r)))))
        = (Real.sqrt 2 * Real.sqrt 2) * cutoffChiReal m z₁ z₂ * c2 r * Real.cos ak * sgn_j * (S : ℝ) * (norm2Pi l)⁻¹ *
            ((if isG_i then modePhaseG i.2.1 θk else modePhaseF i.2.1 θk) *
              (Real.sin (al + br r) * ψj' (θl + θr r) + Real.sin (al - br r) * ψj' (θl - θr r))) := by ring
      _ = _ := by rw [hsq2]; dsimp only [ψj']; field_simp [hq_pos.ne']; ring

/-! ### 3. Complete Ordered Bracket-Pair `L²` Bound (`bracketpair_L2_sum_le_of_liu_6_5`) -/

private lemma cutoffChiReal_bounds_01_bp29 (m : ℕ) (z₁ z₂ : ℝ) :
    0 ≤ cutoffChiReal m z₁ z₂ ∧ cutoffChiReal m z₁ z₂ ≤ 1 := by
  unfold cutoffChiReal
  have h1 : ∀ t : ℝ, 0 ≤ 1 - Real.cos t ^ (2 * m) ∧ 1 - Real.cos t ^ (2 * m) ≤ 1 := fun t => by
    have hsq : 0 ≤ Real.cos t ^ 2 ∧ Real.cos t ^ 2 ≤ 1 :=
      ⟨sq_nonneg _, by nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]⟩
    have hp : 0 ≤ Real.cos t ^ (2 * m) ∧ Real.cos t ^ (2 * m) ≤ 1 := by
      rw [pow_mul]; exact ⟨pow_nonneg hsq.1 m, pow_le_one₀ hsq.1 hsq.2⟩
    constructor <;> linarith
  have ha := h1 (Real.pi * z₁); have hb := h1 (Real.pi * z₂)
  exact ⟨sq_nonneg _, by nlinarith [mul_nonneg ha.1 hb.1, mul_le_mul ha.2 hb.2 hb.1 zero_le_one]⟩

/-- Uniform bound on `|S * (normPhysModeScalar m isG j (z + δ e_μ) - normPhysModeScalar m isG j (z - δ e_μ))|`:
`≤ 100` whenever `4π m ≤ M_cut`! -/
private lemma abs_S_centered_diff_normPhysMode_le_29
    {M : PCMGroupRep} {S m : ℕ} (hS : 1 ≤ S) (μ : Fin 2)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut)
    (isG : Bool) (j : OrderedModeIdx M M_cut K_cut) (z₁ z₂ : ℝ) :
    let δ : ℝ := (2 * (S : ℝ))⁻¹
    |(if μ = 0 then (S : ℝ) * (normPhysModeScalar m isG j (z₁ + δ) z₂ - normPhysModeScalar m isG j (z₁ - δ) z₂)
      else (S : ℝ) * (normPhysModeScalar m isG j z₁ (z₂ + δ) - normPhysModeScalar m isG j z₁ (z₂ - δ)))| ≤ 100 := by
  intro δ
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hq_ge : M_cut ≤ norm2Pi j.2.2.1 := by rw [← freq2PiNorm_eq_norm2Pi]; exact (mem_halfAnnulusInt_ge_M hM_pos.le j.2.2.2).1
  have hq_pos : 0 < norm2Pi j.2.2.1 := lt_of_lt_of_le hM_pos hq_ge
  let k := j.2.2.1
  let θ : ℝ := 2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂)
  let a : ℝ := Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) / (S : ℝ)
  let χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
  let χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
  let φ : ℝ → ℝ := fun t => if isG then modePhaseG j.2.1 t else modePhaseF j.2.1 t
  have hφ_le : ∀ t, |φ t| ≤ 1 := fun t => by
    dsimp only [φ]; cases isG <;> cases j.2.1 <;>
      simp [modePhaseF, modePhaseG, Real.abs_cos_le_one, Real.abs_sin_le_one]
  have hφ_lip : |φ (θ + a) - φ (θ - a)| ≤ 2 * |a| := by
    have h1 : |φ (θ + a) - φ (θ - a)| ≤ |(θ + a) - (θ - a)| := by
      dsimp only [φ]; cases isG <;> cases j.2.1 <;>
        simp only [modePhaseF, modePhaseG, ↓reduceIte, Bool.false_eq_true]
      · simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using Real.lipschitzWith_cos.dist_le_mul (θ + a) (θ - a)
      · simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using Real.lipschitzWith_sin.dist_le_mul (θ + a) (θ - a)
      · simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using Real.lipschitzWith_sin.dist_le_mul (θ + a) (θ - a)
      · rw [show -Real.cos (θ + a) - -Real.cos (θ - a) = -(Real.cos (θ + a) - Real.cos (θ - a)) by ring, abs_neg]
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using Real.lipschitzWith_cos.dist_le_mul (θ + a) (θ - a)
    exact h1.trans_eq (by rw [show (θ + a) - (θ - a) = 2 * a by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
  have ha_le : 2 * (S : ℝ) * |a| ≤ norm2Pi k := by
    dsimp only [a]; rw [abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos Real.pi_pos]
    have h1 : 2 * (S : ℝ) * (Real.pi * |(if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ))| / (S : ℝ)) =
        2 * Real.pi * |(if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ))| := by field_simp [hS_pos.ne']
    rw [h1]; unfold norm2Pi; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.2 : ℝ)])
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.1 : ℝ)])
  have hχ_avg : |(χp + χm) / 2| ≤ 1 := by
    dsimp only [χp, χm]; split_ifs
    · have h1 := cutoffChiReal_bounds_01_bp29 m (z₁ + δ) z₂; have h2 := cutoffChiReal_bounds_01_bp29 m (z₁ - δ) z₂
      rw [abs_of_nonneg (by linarith)]; linarith
    · have h1 := cutoffChiReal_bounds_01_bp29 m z₁ (z₂ + δ); have h2 := cutoffChiReal_bounds_01_bp29 m z₁ (z₂ - δ)
      rw [abs_of_nonneg (by linarith)]; linarith
  have hχ_diff : (S : ℝ) * |χp - χm| ≤ 64 * Real.pi * (m : ℝ) := by
    dsimp only [χp, χm]; split_ifs
    · have hl := cutoffChiReal_lipschitz m (z₁ - δ) z₂ (z₁ + δ) z₂
      have hd : |(z₁ + δ) - (z₁ - δ)| + |z₂ - z₂| = (S : ℝ)⁻¹ := by
        rw [sub_self, abs_zero, add_zero, show (z₁ + δ) - (z₁ - δ) = (S : ℝ)⁻¹ by dsimp only [δ]; field_simp [hS_pos.ne']; ring,
          abs_of_pos (inv_pos.mpr hS_pos)]
      rw [hd] at hl
      calc (S : ℝ) * _ ≤ (S : ℝ) * (64 * Real.pi * (m : ℝ) * (S : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hl hS_pos.le
        _ = 64 * Real.pi * (m : ℝ) := by field_simp [hS_pos.ne']
    · have hl := cutoffChiReal_lipschitz m z₁ (z₂ - δ) z₁ (z₂ + δ)
      have hd : |z₁ - z₁| + |(z₂ + δ) - (z₂ - δ)| = (S : ℝ)⁻¹ := by
        rw [sub_self, abs_zero, zero_add, show (z₂ + δ) - (z₂ - δ) = (S : ℝ)⁻¹ by dsimp only [δ]; field_simp [hS_pos.ne']; ring,
          abs_of_pos (inv_pos.mpr hS_pos)]
      rw [hd] at hl
      calc (S : ℝ) * _ ≤ (S : ℝ) * (64 * Real.pi * (m : ℝ) * (S : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hl hS_pos.le
        _ = 64 * Real.pi * (m : ℝ) := by field_simp [hS_pos.ne']
  have hrew : (if μ = 0 then (S : ℝ) * (normPhysModeScalar m isG j (z₁ + δ) z₂ - normPhysModeScalar m isG j (z₁ - δ) z₂)
      else (S : ℝ) * (normPhysModeScalar m isG j z₁ (z₂ + δ) - normPhysModeScalar m isG j z₁ (z₂ - δ))) =
      Real.sqrt 2 * (norm2Pi k)⁻¹ * (((χp + χm) / 2) * ((S : ℝ) * (φ (θ + a) - φ (θ - a))) +
        ((S : ℝ) * (χp - χm)) * ((φ (θ + a) + φ (θ - a)) / 2)) := by
    have harg_p : (if μ = 0 then 2 * Real.pi * ((k.1 : ℝ) * (z₁ + δ) + (k.2 : ℝ) * z₂)
        else 2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * (z₂ + δ))) = θ + a := by
      dsimp only [θ, a, δ]; split_ifs <;> field_simp [hS_pos.ne'] <;> ring
    have harg_m : (if μ = 0 then 2 * Real.pi * ((k.1 : ℝ) * (z₁ - δ) + (k.2 : ℝ) * z₂)
        else 2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * (z₂ - δ))) = θ - a := by
      dsimp only [θ, a, δ]; split_ifs <;> field_simp [hS_pos.ne'] <;> ring
    unfold normPhysModeScalar; dsimp only [χp, χm, φ, k]
    by_cases hμ : μ = 0
    · simp only [hμ, ↓reduceIte] at harg_p harg_m ⊢; rw [harg_p, harg_m]; ring
    · simp only [hμ, ↓reduceIte] at harg_p harg_m ⊢; rw [harg_p, harg_m]; ring
  rw [hrew, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_pos (inv_pos.mpr hq_pos)]
  have hrt2 : Real.sqrt 2 ≤ 2 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have h1 : |((χp + χm) / 2) * ((S : ℝ) * (φ (θ + a) - φ (θ - a)))| ≤ norm2Pi k := by
    rw [abs_mul, abs_mul, abs_of_pos hS_pos]
    have ha' : (S : ℝ) * |φ (θ + a) - φ (θ - a)| ≤ norm2Pi k := by
      calc _ ≤ (S : ℝ) * (2 * |a|) := mul_le_mul_of_nonneg_left hφ_lip hS_pos.le
        _ = 2 * (S : ℝ) * |a| := by ring
        _ ≤ norm2Pi k := ha_le
    exact (mul_le_mul hχ_avg ha' (by positivity) zero_le_one).trans_eq (one_mul _)
  have h2 : |((S : ℝ) * (χp - χm)) * ((φ (θ + a) + φ (θ - a)) / 2)| ≤ 16 * norm2Pi k := by
    rw [abs_mul, abs_mul, abs_of_pos hS_pos, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hpa : |φ (θ + a) + φ (θ - a)| / 2 ≤ 1 := by linarith [abs_add_le (φ (θ + a)) (φ (θ - a)), hφ_le (θ + a), hφ_le (θ - a)]
    have h16 : 64 * Real.pi * (m : ℝ) ≤ 16 * norm2Pi k := by linarith
    exact (mul_le_mul (hχ_diff.trans h16) hpa (by positivity) (by positivity)).trans_eq (mul_one _)
  have htot : |((χp + χm) / 2) * ((S : ℝ) * (φ (θ + a) - φ (θ - a))) +
      ((S : ℝ) * (χp - χm)) * ((φ (θ + a) + φ (θ - a)) / 2)| ≤ 17 * norm2Pi k := by
    linarith [abs_add_le (((χp + χm) / 2) * ((S : ℝ) * (φ (θ + a) - φ (θ - a))))
      (((S : ℝ) * (χp - χm)) * ((φ (θ + a) + φ (θ - a)) / 2))]
  calc Real.sqrt 2 * (norm2Pi k)⁻¹ * |_|
      ≤ 2 * (norm2Pi k)⁻¹ * (17 * norm2Pi k) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hrt2 (inv_nonneg.mpr hq_pos.le)) htot (abs_nonneg _) (by positivity)
    _ = 34 := by have hq_ne : norm2Pi k ≠ 0 := hq_pos.ne'; field_simp [hq_ne]; ring
    _ ≤ 100 := by norm_num

private lemma norm2Pi_add_le_bp29 (a b : ℤ × ℤ) :
    norm2Pi (a.1 + b.1, a.2 + b.2) ≤ norm2Pi a + norm2Pi b := by
  unfold norm2Pi; push_cast
  have hsq : ((a.1 : ℝ) + (b.1 : ℝ)) ^ 2 + ((a.2 : ℝ) + (b.2 : ℝ)) ^ 2 ≤
      (Real.sqrt ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) + Real.sqrt ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2)) ^ 2 := by
    have hcs : ((a.1 : ℝ) * (b.1 : ℝ) + (a.2 : ℝ) * (b.2 : ℝ)) ^ 2 ≤
        ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) * ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2) := by
      nlinarith [sq_nonneg ((a.1 : ℝ) * (b.2 : ℝ) - (a.2 : ℝ) * (b.1 : ℝ))]
    have hrt : (a.1 : ℝ) * (b.1 : ℝ) + (a.2 : ℝ) * (b.2 : ℝ) ≤
        Real.sqrt ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) * Real.sqrt ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
    have ha := Real.sq_sqrt (show (0 : ℝ) ≤ (a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2 by positivity)
    have hb := Real.sq_sqrt (show (0 : ℝ) ≤ (b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2 by positivity)
    nlinarith
  have hrt := (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  nlinarith [Real.pi_pos]

private lemma R_field_pt_le_bp29
    {M : PCMGroupRep} {S m : ℕ} (hS : 1 ≤ S)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut)
    (isG_i isG_j : Bool) (i j : OrderedModeIdx M M_cut K_cut)
    (col_i col_j : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (C_i C_j : ℝ) (hCi : 0 ≤ C_i) (hCj : 0 ≤ C_j)
    (hX_frob : frobNormSq (matAd col_j col_i) ≤ 4 * C_i ^ 2 * C_j ^ 2)
    (μ : Fin 2) (q : LatticeSite) :
    let δ : ℝ := (2 * (S : ℝ))⁻¹
    let u_i : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun x =>
      ((normPhysModeScalar m isG_i i ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_i
    let v_j : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun x =>
      ((normPhysModeScalar m isG_j j ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_j
    let dSv_sc : ℝ → ℝ → ℝ := fun z₁ z₂ =>
      if μ = 0 then (S : ℝ) * (normPhysModeScalar m isG_j j (z₁ + δ) z₂ - normPhysModeScalar m isG_j j (z₁ - δ) z₂)
      else (S : ℝ) * (normPhysModeScalar m isG_j j z₁ (z₂ + δ) - normPhysModeScalar m isG_j j z₁ (z₂ - δ))
    let z₁ : ℝ := if μ = 0 then ((q.1 : ℝ) + 1 / 2) / (S : ℝ) else (q.1 : ℝ) / (S : ℝ)
    let z₂ : ℝ := if μ = 0 then (q.2 : ℝ) / (S : ℝ) else ((q.2 : ℝ) + 1 / 2) / (S : ℝ)
    let mid_val : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      ((Real.sqrt 2 * cutoffChiReal m z₁ z₂ *
        Real.cos (Real.pi * (if μ = 0 then (i.2.2.1.1 : ℝ) else (i.2.2.1.2 : ℝ)) / (S : ℝ)) *
        (if isG_i then modePhaseG i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * z₁ + (i.2.2.1.2 : ℝ) * z₂))
         else modePhaseF i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * z₁ + (i.2.2.1.2 : ℝ) * z₂))) *
        dSv_sc z₁ z₂ : ℝ) : ℂ) • matAd col_j col_i
    let full_val : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      ((orderedModeFreq i : ℝ) : ℂ) •
        (if μ = 0 then (endpointAvgBracketField u_i (discreteGradField S v_j).1 (discreteGradField S v_j).2).1 q
         else (endpointAvgBracketField u_i (discreteGradField S v_j).1 (discreteGradField S v_j).2).2 q)
    Real.sqrt (frobNormSq (full_val - mid_val)) ≤
      12800 * C_i * C_j * (Real.pi * (m : ℝ) * orderedModeFreq i) / (S : ℝ) ^ 2 := by
  intro δ u_i v_j dSv_sc z₁ z₂ mid_val full_val
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hp_ge : M_cut ≤ orderedModeFreq i := by unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).1
  have hmatAd_smul : ∀ r₁ r₂ : ℝ, matAd (((r₂ : ℝ) : ℂ) • col_j) (((r₁ : ℝ) : ℂ) • col_i) =
      (((r₁ * r₂ : ℝ) : ℂ)) • matAd col_j col_i := fun r₁ r₂ => by
    unfold matAd
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, mul_comm (r₁ : ℂ) (r₂ : ℂ), ← smul_sub, ← Complex.ofReal_mul, mul_comm r₂ r₁]
  have hdiff_eq : full_val - mid_val =
      ((((orderedModeFreq i * (if μ = 0 then (normPhysModeScalar m isG_i i (z₁ + δ) z₂ + normPhysModeScalar m isG_i i (z₁ - δ) z₂) / 2
                  else (normPhysModeScalar m isG_i i z₁ (z₂ + δ) + normPhysModeScalar m isG_i i z₁ (z₂ - δ)) / 2) -
          Real.sqrt 2 * cutoffChiReal m z₁ z₂ * Real.cos (Real.pi * (if μ = 0 then (i.2.2.1.1 : ℝ) else (i.2.2.1.2 : ℝ)) / (S : ℝ)) *
            (if isG_i then modePhaseG i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * z₁ + (i.2.2.1.2 : ℝ) * z₂))
             else modePhaseF i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * z₁ + (i.2.2.1.2 : ℝ) * z₂)))) *
          dSv_sc z₁ z₂ : ℝ) : ℂ)) • matAd col_j col_i := by
    by_cases hμ : μ = 0
    · subst hμ
      have hp1 : ((q.1 + 1 : ℤ) : ℝ) / (S : ℝ) = z₁ + δ := by dsimp only [z₁, δ]; simp only [↓reduceIte]; push_cast; field_simp [hS_pos.ne']; ring
      have hm1 : (q.1 : ℝ) / (S : ℝ) = z₁ - δ := by dsimp only [z₁, δ]; simp only [↓reduceIte]; field_simp [hS_pos.ne']; ring
      have hz2 : (q.2 : ℝ) / (S : ℝ) = z₂ := by dsimp only [z₂]; simp
      dsimp only [full_val, mid_val, dSv_sc, u_i, v_j]
      simp only [↓reduceIte]; unfold endpointAvgBracketField discreteGradField; dsimp only
      rw [hp1, hm1, hz2, ← add_smul, ← sub_smul, smul_smul, smul_smul,
        ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        hmatAd_smul, smul_smul, ← Complex.ofReal_mul, ← sub_smul, ← Complex.ofReal_sub]; congr 2; ring
    · have hμ1 : μ = 1 := by omega
      subst hμ1
      have hp2 : ((q.2 + 1 : ℤ) : ℝ) / (S : ℝ) = z₂ + δ := by dsimp only [z₂, δ]; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]; push_cast; field_simp [hS_pos.ne']; ring
      have hm2 : (q.2 : ℝ) / (S : ℝ) = z₂ - δ := by dsimp only [z₂, δ]; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]; field_simp [hS_pos.ne']; ring
      have hz1 : (q.1 : ℝ) / (S : ℝ) = z₁ := by dsimp only [z₁]; simp
      dsimp only [full_val, mid_val, dSv_sc, u_i, v_j]
      simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]; unfold endpointAvgBracketField discreteGradField; dsimp only
      rw [hp2, hm2, hz1, ← add_smul, ← sub_smul, smul_smul, smul_smul,
        ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        hmatAd_smul, smul_smul, ← Complex.ofReal_mul, ← sub_smul, ← Complex.ofReal_sub]; congr 2; ring
  rw [hdiff_eq]
  have hfrob_sc : ∀ α : ℝ, Real.sqrt (frobNormSq (((α : ℝ) : ℂ) • matAd col_j col_i)) = |α| * Real.sqrt (frobNormSq (matAd col_j col_i)) := fun α => by
    have hsq : frobNormSq (((α : ℝ) : ℂ) • matAd col_j col_i) = α ^ 2 * frobNormSq (matAd col_j col_i) := by
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq_eq_abs]
  rw [hfrob_sc, abs_mul]
  have hord : orderedModeFreq i = norm2Pi i.2.2.1 := freq2PiNorm_eq_norm2Pi i.2.2.1
  rw [hord] at hp_ge ⊢
  have hnp_nn : 0 ≤ norm2Pi i.2.2.1 := by unfold norm2Pi; positivity
  have he1 := endpoint_avg_normPhysMode_sub_mid_le (m := m) hS μ hM_pos isG_i i z₁ z₂
  have he2 := abs_S_centered_diff_normPhysMode_le_29 (m := m) hS μ hM_pos hMm isG_j j z₁ z₂
  have hX_rt : Real.sqrt (frobNormSq (matAd col_j col_i)) ≤ 2 * C_i * C_j :=
    (Real.sqrt_le_sqrt hX_frob).trans_eq (by
      rw [show 4 * C_i ^ 2 * C_j ^ 2 = (2 * C_i * C_j) ^ 2 by ring, Real.sqrt_sq (by positivity)])
  have hpm2 : 32 * (Real.pi * (m : ℝ) * norm2Pi i.2.2.1 + 2 * Real.pi ^ 2 * (m : ℝ) ^ 2) / (S : ℝ) ^ 2 ≤
      64 * (Real.pi * (m : ℝ) * norm2Pi i.2.2.1) / (S : ℝ) ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have h2 : 2 * Real.pi ^ 2 * (m : ℝ) ^ 2 ≤ Real.pi * (m : ℝ) * norm2Pi i.2.2.1 := by
      have h1 : 4 * Real.pi * (m : ℝ) ≤ norm2Pi i.2.2.1 := hMm.trans hp_ge
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.pi * (m : ℝ))
      linarith only [hm, show Real.pi * (m : ℝ) * (4 * Real.pi * (m : ℝ)) = 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 by ring,
        show (0 : ℝ) ≤ Real.pi ^ 2 * (m : ℝ) ^ 2 by positivity]
    calc 32 * (Real.pi * (m : ℝ) * norm2Pi i.2.2.1 + 2 * Real.pi ^ 2 * (m : ℝ) ^ 2)
        ≤ 32 * (Real.pi * (m : ℝ) * norm2Pi i.2.2.1 + Real.pi * (m : ℝ) * norm2Pi i.2.2.1) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (by norm_num)
      _ = 64 * (Real.pi * (m : ℝ) * norm2Pi i.2.2.1) := by ring
  exact (mul_le_mul (mul_le_mul (he1.trans hpm2) he2 (abs_nonneg _) (by positivity)) hX_rt (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)

private lemma bracketpair_midField_expand_bp29
    (M : PCMGroupRep) {S m : ℕ}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hX_span : X ∈ Submodule.span ℝ (Set.range T))
    (carrier : ℤ × ℤ → Fin 4 → ℤ × ℤ)
    (coef : Fin 2 → ℤ × ℤ → Fin 4 → ℝ)
    (isSin : Fin 2 → Fin 4 → Bool)
    (μ : Fin 2) (q : LatticeSite) (sc : ℝ)
    (hrep :
      let x : ℝ := if μ = 0 then ((q.1 : ℝ) + 1 / 2) / (S : ℝ) else (q.1 : ℝ) / (S : ℝ)
      let y : ℝ := if μ = 0 then (q.2 : ℝ) / (S : ℝ) else ((q.2 : ℝ) + 1 / 2) / (S : ℝ)
      sc = ∑ r ∈ cutoffBox2 m, ∑ s : Fin 4,
        coef μ r s * (cutoffChiReal m x y *
          (if isSin μ s then Real.sin (2 * Real.pi * (((carrier r s).1 : ℝ) * x + ((carrier r s).2 : ℝ) * y))
           else Real.cos (2 * Real.pi * (((carrier r s).1 : ℝ) * x + ((carrier r s).2 : ℝ) * y))))) :
    ((sc : ℝ) : ℂ) • X =
      ∑ p_idx : (Fin 2 × Fin 4) × ((cutoffBox2 m) × Fin M.dim),
        (((coef p_idx.1.1 p_idx.2.1.1 p_idx.1.2 * frobInner (T p_idx.2.2) X : ℝ) : ℂ)) •
          (if μ = 0 then
            (modeMidField S m (carrier p_idx.2.1.1 p_idx.1.2)
              (if isSin p_idx.1.1 p_idx.1.2 then Real.sin else Real.cos) (T p_idx.2.2) p_idx.1.1).1 q
           else
            (modeMidField S m (carrier p_idx.2.1.1 p_idx.1.2)
              (if isSin p_idx.1.1 p_idx.1.2 then Real.sin else Real.cos) (T p_idx.2.2) p_idx.1.1).2 q) := by
  let x : ℝ := if μ = 0 then ((q.1 : ℝ) + 1 / 2) / (S : ℝ) else (q.1 : ℝ) / (S : ℝ)
  let y : ℝ := if μ = 0 then (q.2 : ℝ) / (S : ℝ) else ((q.2 : ℝ) + 1 / 2) / (S : ℝ)
  have hsm_mat : ∀ (a b c : ℝ) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      (((a * b : ℝ) : ℂ)) • (((c : ℝ) : ℂ) • A) = (((a * c : ℝ) : ℂ)) • (((b : ℝ) : ℂ) • A) := fun a b c A => by
    rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 2; ring
  have hmf : ∀ (ν : Fin 2) (r : ℤ × ℤ) (s : Fin 4) (b : Fin M.dim),
      (if μ = 0 then
        (modeMidField S m (carrier r s) (if isSin ν s then Real.sin else Real.cos) (T b) ν).1 q
       else
        (modeMidField S m (carrier r s) (if isSin ν s then Real.sin else Real.cos) (T b) ν).2 q) =
      if ν = μ then
        ((cutoffChiReal m x y *
          (if isSin μ s then Real.sin (2 * Real.pi * (((carrier r s).1 : ℝ) * x + ((carrier r s).2 : ℝ) * y))
           else Real.cos (2 * Real.pi * (((carrier r s).1 : ℝ) * x + ((carrier r s).2 : ℝ) * y))) : ℝ) : ℂ) • T b
      else 0 := fun ν r s b => by
    unfold modeMidField; dsimp only [x, y]
    fin_cases μ <;> fin_cases ν <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, ↓reduceIte, zero_ne_one] <;> split_ifs <;> rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single μ]
  · have hrew : ∀ s : Fin 4,
        (∑ y_i : ↥(cutoffBox2 m) × Fin M.dim,
          (((coef μ y_i.1.1 s * frobInner (T y_i.2) X : ℝ) : ℂ)) •
            (if μ = 0 then (modeMidField S m (carrier y_i.1.1 s) (if isSin μ s then Real.sin else Real.cos) (T y_i.2) μ).1 q
             else (modeMidField S m (carrier y_i.1.1 s) (if isSin μ s then Real.sin else Real.cos) (T y_i.2) μ).2 q)) =
        ∑ r ∈ cutoffBox2 m, ∑ b : Fin M.dim,
          (((coef μ r s * (cutoffChiReal m x y *
            (if isSin μ s then Real.sin (2 * Real.pi * (((carrier r s).1 : ℝ) * x + ((carrier r s).2 : ℝ) * y))
             else Real.cos (2 * Real.pi * (((carrier r s).1 : ℝ) * x + ((carrier r s).2 : ℝ) * y)))) : ℝ) : ℂ)) •
          (((frobInner (T b) X : ℝ) : ℂ) • T b) := fun s => by
      rw [Fintype.sum_prod_type]; dsimp only
      refine (Finset.sum_coe_sort (cutoffBox2 m) (fun r => ∑ b : Fin M.dim,
        (((coef μ r s * frobInner (T b) X : ℝ) : ℂ)) •
          (if μ = 0 then (modeMidField S m (carrier r s) (if isSin μ s then Real.sin else Real.cos) (T b) μ).1 q
           else (modeMidField S m (carrier r s) (if isSin μ s then Real.sin else Real.cos) (T b) μ).2 q))).trans ?_
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hmf μ r s b, ite_eq_left rfl]; exact hsm_mat _ _ _ _
    conv_lhs => rw [hrep, eq_sum_frobInner_of_mem_span M T horth hX_span, Finset.sum_comm,
      Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    rw [hrew s, Complex.ofReal_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun r _ => Finset.smul_sum
  · intro ν _ hν
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun y_i _ => ?_
    rw [hmf ν y_i.1.1 s y_i.2, ite_eq_right hν, smul_zero]
  · intro h; exact absurd (Finset.mem_univ μ) h

private lemma bracketpair_J_lin_bp29
    (M : PCMGroupRep) {β h : ℝ} {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut)
    (c2 : ℤ × ℤ → ℝ)
    (hc2_rep : ∀ z₁ z₂ : ℝ, cutoffChiReal m z₁ z₂ =
      ∑ r ∈ cutoffBox2 m, c2 r * Real.cos (2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * z₂)))
    (isG_i isG_j : Bool) (i j : OrderedModeIdx M M_cut K_cut)
    (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hX_span : X ∈ Submodule.span ℝ (Set.range T)) :
    let S : ℕ := R * L
    let δ : ℝ := (2 * (S : ℝ))⁻¹
    let k := i.2.2.1; let l := j.2.2.1
    let carrier : ℤ × ℤ → Fin 4 → ℤ × ℤ := fun r s =>
      match s with
      | ⟨0, _⟩ => (k.1 + l.1 + r.1, k.2 + l.2 + r.2)
      | ⟨1, _⟩ => (k.1 - l.1 - r.1, k.2 - l.2 - r.2)
      | ⟨2, _⟩ => (k.1 + l.1 - r.1, k.2 + l.2 - r.2)
      | ⟨3, _⟩ => (k.1 - l.1 + r.1, k.2 - l.2 + r.2)
    let dSv_sc : Fin 2 → ℝ → ℝ → ℝ := fun μ z₁ z₂ =>
      if μ = 0 then (S : ℝ) * (normPhysModeScalar m isG_j j (z₁ + δ) z₂ - normPhysModeScalar m isG_j j (z₁ - δ) z₂)
      else (S : ℝ) * (normPhysModeScalar m isG_j j z₁ (z₂ + δ) - normPhysModeScalar m isG_j j z₁ (z₂ - δ))
    let midSc : Fin 2 → ℝ → ℝ → ℝ := fun μ z₁ z₂ =>
      Real.sqrt 2 * cutoffChiReal m z₁ z₂ *
        Real.cos (Real.pi * (if μ = 0 then (i.2.2.1.1 : ℝ) else (i.2.2.1.2 : ℝ)) / (S : ℝ)) *
        (if isG_i then modePhaseG i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * z₁ + (i.2.2.1.2 : ℝ) * z₂))
         else modePhaseF i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * z₁ + (i.2.2.1.2 : ℝ) * z₂))) *
        dSv_sc μ z₁ z₂
    let M_field1 : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun q =>
      ((midSc 0 (((q.1 : ℝ) + 1 / 2) / (S : ℝ)) ((q.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • X
    let M_field2 : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun q =>
      ((midSc 1 ((q.1 : ℝ) / (S : ℝ)) (((q.2 : ℝ) + 1 / 2) / (S : ℝ)) : ℝ) : ℂ) • X
    let M_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ := fun c idx =>
      midSc idx.1 ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ)) * frobInner (T idx.2) X
    let Jmode : ℤ × ℤ → Bool → Fin 2 → Fin M.dim →
        (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ := fun n isSin μ a =>
      let ph : ℝ → ℝ := if isSin then Real.sin else Real.cos
      jointCurrentOfField M C h T (modeMidField S m n ph (T a) μ).1 (modeMidField S m n ph (T a) μ).2
        (modeAnchorCoords M L m n ph μ a)
    ∃ (coef : Fin 2 → ℤ × ℤ → Fin 4 → ℝ) (isSin : Fin 2 → Fin 4 → Bool),
      (∀ μ r, r ∈ cutoffBox2 m → ∀ s, |coef μ r s| ≤ |c2 r|) ∧
      ∀ ω, jointCurrentOfField M C h T M_field1 M_field2 M_anc ω =
        ∑ μ : Fin 2, ∑ s : Fin 4, ∑ r ∈ cutoffBox2 m, coef μ r s *
          (∑ b : Fin M.dim, frobInner (T b) X * Jmode (carrier r s) (isSin μ s) μ b ω) := by
  intro S δ k l carrier dSv_sc midSc M_field1 M_field2 M_anc Jmode
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  obtain ⟨coef0, isSin0, hcoef0, hrep0⟩ := mid_rot_grad_fourier_decomp_29 (m := m) hS 0 hM_pos hMm c2 hc2_rep isG_i isG_j i j
  obtain ⟨coef1, isSin1, hcoef1, hrep1⟩ := mid_rot_grad_fourier_decomp_29 (m := m) hS 1 hM_pos hMm c2 hc2_rep isG_i isG_j i j
  let coef : Fin 2 → ℤ × ℤ → Fin 4 → ℝ := fun μ => if μ = 0 then coef0 else coef1
  let isSin : Fin 2 → Fin 4 → Bool := fun μ => if μ = 0 then isSin0 else isSin1
  refine ⟨coef, isSin, fun μ r hr s => by dsimp only [coef]; split_ifs; exact hcoef0 r hr s; exact hcoef1 r hr s, fun ω => ?_⟩
  have hF1 : M_field1 = fun q => ∑ p_idx : (Fin 2 × Fin 4) × ((cutoffBox2 m) × Fin M.dim),
      (((coef p_idx.1.1 p_idx.2.1.1 p_idx.1.2 * frobInner (T p_idx.2.2) X : ℝ) : ℂ)) •
        (modeMidField S m (carrier p_idx.2.1.1 p_idx.1.2) (if isSin p_idx.1.1 p_idx.1.2 then Real.sin else Real.cos)
          (T p_idx.2.2) p_idx.1.1).1 q := funext fun q => by
    have h0 := bracketpair_midField_expand_bp29 M (S := S) (m := m) T horth X hX_span carrier coef isSin 0 q
      (midSc 0 (((q.1 : ℝ) + 1 / 2) / (S : ℝ)) ((q.2 : ℝ) / (S : ℝ)))
      (by dsimp only [midSc, dSv_sc, coef, isSin, carrier]; simpa only [↓reduceIte] using
        hrep0 (((q.1 : ℝ) + 1 / 2) / (S : ℝ)) ((q.2 : ℝ) / (S : ℝ)))
    simpa only [↓reduceIte, M_field1] using h0
  have hF2 : M_field2 = fun q => ∑ p_idx : (Fin 2 × Fin 4) × ((cutoffBox2 m) × Fin M.dim),
      (((coef p_idx.1.1 p_idx.2.1.1 p_idx.1.2 * frobInner (T p_idx.2.2) X : ℝ) : ℂ)) •
        (modeMidField S m (carrier p_idx.2.1.1 p_idx.1.2) (if isSin p_idx.1.1 p_idx.1.2 then Real.sin else Real.cos)
          (T p_idx.2.2) p_idx.1.1).2 q := funext fun q => by
    have h1 := bracketpair_midField_expand_bp29 M (S := S) (m := m) T horth X hX_span carrier coef isSin 1 q
      (midSc 1 ((q.1 : ℝ) / (S : ℝ)) (((q.2 : ℝ) + 1 / 2) / (S : ℝ)))
      (by dsimp only [midSc, dSv_sc, coef, isSin, carrier]; simpa only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] using
        hrep1 ((q.1 : ℝ) / (S : ℝ)) (((q.2 : ℝ) + 1 / 2) / (S : ℝ)))
    simpa only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, M_field2] using h1
  have hAnc : M_anc = fun c idx => ∑ p_idx : (Fin 2 × Fin 4) × ((cutoffBox2 m) × Fin M.dim),
      (coef p_idx.1.1 p_idx.2.1.1 p_idx.1.2 * frobInner (T p_idx.2.2) X) *
        modeAnchorCoords M L m (carrier p_idx.2.1.1 p_idx.1.2)
          (if isSin p_idx.1.1 p_idx.1.2 then Real.sin else Real.cos) p_idx.1.1 p_idx.2.2 c idx := by
    funext c ⟨μ, b⟩
    dsimp only [M_anc, midSc]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single μ]
    · have hsum_s : ∀ s : Fin 4,
          (∑ y : ↥(cutoffBox2 m) × Fin M.dim,
            (coef μ y.1.1 s * frobInner (T y.2) X) *
              modeAnchorCoords M L m (carrier y.1.1 s) (if isSin μ s then Real.sin else Real.cos) μ y.2 c (μ, b)) =
          ∑ r ∈ cutoffBox2 m, (coef μ r s * frobInner (T b) X) *
            modeAnchorCoords M L m (carrier r s) (if isSin μ s then Real.sin else Real.cos) μ b c (μ, b) := fun s => by
        rw [Fintype.sum_prod_type]; dsimp only
        refine (Finset.sum_coe_sort (cutoffBox2 m) (fun r => ∑ b' : Fin M.dim,
          (coef μ r s * frobInner (T b') X) *
            modeAnchorCoords M L m (carrier r s) (if isSin μ s then Real.sin else Real.cos) μ b' c (μ, b))).trans ?_
        refine Finset.sum_congr rfl fun r _ => Finset.sum_eq_single b
          (fun b' _ hb' => by unfold modeAnchorCoords; simp [Prod.ext_iff, Ne.symm hb'])
          (fun h => absurd (Finset.mem_univ b) h)
      simp_rw [hsum_s]; rw [Finset.sum_comm]
      have hrep_μ : Real.sqrt 2 * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ)) *
          Real.cos (Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) / (S : ℝ)) *
          (if isG_i then modePhaseG i.2.1 (2 * Real.pi * ((k.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (k.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))))
           else modePhaseF i.2.1 (2 * Real.pi * ((k.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (k.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))))) *
          dSv_sc μ ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ)) =
          ∑ r ∈ cutoffBox2 m, ∑ s : Fin 4,
            coef μ r s * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ)) *
              (if isSin μ s then Real.sin (2 * Real.pi * (((carrier r s).1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + ((carrier r s).2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))))
               else Real.cos (2 * Real.pi * (((carrier r s).1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + ((carrier r s).2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))))) := by
        by_cases hμ : μ = 0
        · subst hμ; dsimp only [coef, isSin]; simp only [↓reduceIte]; exact hrep0 ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ))
        · have h1 : μ = 1 := by omega
          subst h1; dsimp only [coef, isSin]; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
          exact hrep1 ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ))
      rw [hrep_μ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => ?_
      unfold modeAnchorCoords modeAnchorVal; simp only [↓reduceIte]
      split_ifs <;> ring
    · intro μ' _ hμ'
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun y _ => by
        unfold modeAnchorCoords; simp [Prod.ext_iff, Ne.symm hμ']
    · intro h; exact absurd (Finset.mem_univ μ) h
  rw [hF1, hF2, hAnc, jointCurrentOfField_sum]
  simp_rw [jointCurrentOfField_smul]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]; dsimp only
  refine (Finset.sum_coe_sort (cutoffBox2 m) (fun r => ∑ b : Fin M.dim,
    (coef μ r s * frobInner (T b) X) *
      jointCurrentOfField M C h T
        (modeMidField S m (carrier r s) (if isSin μ s then Real.sin else Real.cos) (T b) μ).1
        (modeMidField S m (carrier r s) (if isSin μ s then Real.sin else Real.cos) (T b) μ).2
        (modeAnchorCoords M L m (carrier r s) (if isSin μ s then Real.sin else Real.cos) μ b) ω)).trans ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by dsimp only [Jmode]; ring

private lemma bracketpair_pair_M_le_bp29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hH : concretePinnedHessianSup M β R ≤ h)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut)
    (c2 : ℤ × ℤ → ℝ)
    (hc2_rep : ∀ z₁ z₂ : ℝ, cutoffChiReal m z₁ z₂ =
      ∑ r ∈ cutoffBox2 m, c2 r * Real.cos (2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * z₂)))
    (hc2_l1 : ∑ r ∈ cutoffBox2 m, |c2 r| ≤ 16)
    (isG_i isG_j : Bool) (i j : OrderedModeIdx M M_cut K_cut)
    (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hX_span : X ∈ Submodule.span ℝ (Set.range T))
    (C_i C_j : ℝ) (hX_frob : frobNormSq X ≤ 4 * C_i ^ 2 * C_j ^ 2) :
    let S : ℕ := R * L
    let δ : ℝ := (2 * (S : ℝ))⁻¹
    let dSv_sc : Fin 2 → ℝ → ℝ → ℝ := fun μ z₁ z₂ =>
      if μ = 0 then (S : ℝ) * (normPhysModeScalar m isG_j j (z₁ + δ) z₂ - normPhysModeScalar m isG_j j (z₁ - δ) z₂)
      else (S : ℝ) * (normPhysModeScalar m isG_j j z₁ (z₂ + δ) - normPhysModeScalar m isG_j j z₁ (z₂ - δ))
    let midSc : Fin 2 → ℝ → ℝ → ℝ := fun μ z₁ z₂ =>
      Real.sqrt 2 * cutoffChiReal m z₁ z₂ *
        Real.cos (Real.pi * (if μ = 0 then (i.2.2.1.1 : ℝ) else (i.2.2.1.2 : ℝ)) / (S : ℝ)) *
        (if isG_i then modePhaseG i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * z₁ + (i.2.2.1.2 : ℝ) * z₂))
         else modePhaseF i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * z₁ + (i.2.2.1.2 : ℝ) * z₂))) *
        dSv_sc μ z₁ z₂
    let M_field1 : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun q =>
      ((midSc 0 (((q.1 : ℝ) + 1 / 2) / (S : ℝ)) ((q.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • X
    let M_field2 : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun q =>
      ((midSc 1 ((q.1 : ℝ) / (S : ℝ)) (((q.2 : ℝ) + 1 / 2) / (S : ℝ)) : ℝ) : ℂ) • X
    let M_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ := fun c idx =>
      midSc idx.1 ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ)) * frobInner (T idx.2) X
    let Jmode : ℤ × ℤ → Bool → Fin 2 → Fin M.dim →
        (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ := fun n isSin μ a =>
      let ph : ℝ → ℝ := if isSin then Real.sin else Real.cos
      jointCurrentOfField M C h T (modeMidField S m n ph (T a) μ).1 (modeMidField S m n ph (T a) μ).2
        (modeAnchorCoords M L m n ph μ a)
    let W_n : ℤ × ℤ → ℝ := fun n =>
      ∑ a : Fin M.dim, ∑ μ : Fin 2,
        ((∫ ω, (Jmode n false μ a ω) ^ 2 ∂(jointCellMeasure M C)) +
         (∫ ω, (Jmode n true μ a ω) ^ 2 ∂(jointCellMeasure M C)))
    (∫ ω, (jointCurrentOfField M C h T M_field1 M_field2 M_anc ω) ^ 2 ∂(jointCellMeasure M C)) ≤
      512 * C_i ^ 2 * C_j ^ 2 *
        (∑ r ∈ cutoffBox2 m, |c2 r| *
          (W_n (i.2.2.1.1 + j.2.2.1.1 + r.1, i.2.2.1.2 + j.2.2.1.2 + r.2) +
           W_n (i.2.2.1.1 - j.2.2.1.1 - r.1, i.2.2.1.2 - j.2.2.1.2 - r.2) +
           W_n (i.2.2.1.1 + j.2.2.1.1 - r.1, i.2.2.1.2 + j.2.2.1.2 - r.2) +
           W_n (i.2.2.1.1 - j.2.2.1.1 + r.1, i.2.2.1.2 - j.2.2.1.2 + r.2))) := by
  intro S δ dSv_sc midSc M_field1 M_field2 M_anc Jmode W_n
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have hcur_int : ∀ (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
      (FA : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ),
      Integrable (fun ω => (jointCurrentOfField M C h T F₁ F₂ FA ω) ^ 2) (jointCellMeasure M C) := fun F₁ F₂ FA =>
    (jointSmoothPoly_memLp_two M hR hL C (jointSmoothPoly_jointCurrentOfField M hM hβ hh hR C T hskew horth hexp hH F₁ F₂ FA)).integrable_sq
  let k := i.2.2.1; let l := j.2.2.1
  let carrier : ℤ × ℤ → Fin 4 → ℤ × ℤ := fun r s =>
    match s with
    | ⟨0, _⟩ => (k.1 + l.1 + r.1, k.2 + l.2 + r.2)
    | ⟨1, _⟩ => (k.1 - l.1 - r.1, k.2 - l.2 - r.2)
    | ⟨2, _⟩ => (k.1 + l.1 - r.1, k.2 + l.2 - r.2)
    | ⟨3, _⟩ => (k.1 - l.1 + r.1, k.2 - l.2 + r.2)
  obtain ⟨coef, isSin, hcoef_le, hJ_lin⟩ := bracketpair_J_lin_bp29 (h := h) M hR hL C T horth hM_pos hMm c2 hc2_rep isG_i isG_j i j X hX_span
  -- Pointwise Cauchy–Schwarz on `hJ_lin ω`, then integrate!
  have hpt_sq : ∀ ω, (jointCurrentOfField M C h T M_field1 M_field2 M_anc ω) ^ 2 ≤
      512 * C_i ^ 2 * C_j ^ 2 *
        ∑ r ∈ cutoffBox2 m, |c2 r| * ∑ s : Fin 4, ∑ μ : Fin 2, ∑ b : Fin M.dim,
          ((Jmode (carrier r s) false μ b ω) ^ 2 + (Jmode (carrier r s) true μ b ω) ^ 2) := fun ω => by
    rw [hJ_lin ω]
    have hstep1 : (∑ μ : Fin 2, ∑ s : Fin 4, ∑ r ∈ cutoffBox2 m, coef μ r s *
          (∑ b : Fin M.dim, frobInner (T b) X * Jmode (carrier r s) (isSin μ s) μ b ω)) ^ 2 ≤
        8 * ∑ μ : Fin 2, ∑ s : Fin 4, (∑ r ∈ cutoffBox2 m, coef μ r s *
          (∑ b : Fin M.dim, frobInner (T b) X * Jmode (carrier r s) (isSin μ s) μ b ω)) ^ 2 := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2 × Fin 4)) (fun _ => (1 : ℝ))
        (fun p => ∑ r ∈ cutoffBox2 m, coef p.1 r p.2 *
          (∑ b : Fin M.dim, frobInner (T b) X * Jmode (carrier r p.2) (isSin p.1 p.2) p.1 b ω))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at hcs
      norm_num at hcs; exact hcs
    have hstep2 : ∀ μ : Fin 2, ∀ s : Fin 4,
        (∑ r ∈ cutoffBox2 m, coef μ r s *
          (∑ b : Fin M.dim, frobInner (T b) X * Jmode (carrier r s) (isSin μ s) μ b ω)) ^ 2 ≤
        16 * ∑ r ∈ cutoffBox2 m, |c2 r| *
          (∑ b : Fin M.dim, frobInner (T b) X * Jmode (carrier r s) (isSin μ s) μ b ω) ^ 2 := fun μ s => by
      let f_b : ℤ × ℤ → ℝ := fun r => ∑ b : Fin M.dim, frobInner (T b) X * Jmode (carrier r s) (isSin μ s) μ b ω
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (cutoffBox2 m)
        (fun r => Real.sqrt |coef μ r s|) (fun r => Real.sqrt |coef μ r s| * |f_b r|)
      have hL : |∑ r ∈ cutoffBox2 m, coef μ r s * f_b r| ≤
          ∑ r ∈ cutoffBox2 m, Real.sqrt |coef μ r s| * (Real.sqrt |coef μ r s| * |f_b r|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [abs_mul, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have hsq1 : (∑ r ∈ cutoffBox2 m, coef μ r s * f_b r) ^ 2 ≤
          (∑ r ∈ cutoffBox2 m, |coef μ r s|) * (∑ r ∈ cutoffBox2 m, |coef μ r s| * (f_b r) ^ 2) := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hL 2
        rw [sq_abs] at h1
        refine h1.trans (hcs.trans_eq ?_)
        congr 1
        · refine Finset.sum_congr rfl fun r _ => Real.sq_sqrt (abs_nonneg _)
        · refine Finset.sum_congr rfl fun r _ => by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
      have h1 : (∑ r ∈ cutoffBox2 m, |coef μ r s|) ≤ 16 :=
        (Finset.sum_le_sum fun r hr => hcoef_le μ r hr s).trans hc2_l1
      have h2 : (∑ r ∈ cutoffBox2 m, |coef μ r s| * (f_b r) ^ 2) ≤ ∑ r ∈ cutoffBox2 m, |c2 r| * (f_b r) ^ 2 :=
        Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_right (hcoef_le μ r hr s) (sq_nonneg _)
      exact hsq1.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) (by norm_num))
    have hstep3 : ∀ (μ : Fin 2) (s : Fin 4) (r : ℤ × ℤ),
        (∑ b : Fin M.dim, frobInner (T b) X * Jmode (carrier r s) (isSin μ s) μ b ω) ^ 2 ≤
        4 * C_i ^ 2 * C_j ^ 2 * ∑ b : Fin M.dim,
          ((Jmode (carrier r s) false μ b ω) ^ 2 + (Jmode (carrier r s) true μ b ω) ^ 2) := fun μ s r => by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M.dim))
        (fun b => frobInner (T b) X) (fun b => Jmode (carrier r s) (isSin μ s) μ b ω)
      have hX_sum : (∑ b : Fin M.dim, frobInner (T b) X ^ 2) = frobNormSq X := by
        have he := frobInner_eq_sum_coords_of_mem_span M T hskew horth hX_span hX_span
        unfold frobNormSq; rw [← he]; refine Finset.sum_congr rfl fun b _ => by ring
      have hJ_le : (∑ b : Fin M.dim, Jmode (carrier r s) (isSin μ s) μ b ω ^ 2) ≤
          ∑ b : Fin M.dim, ((Jmode (carrier r s) false μ b ω) ^ 2 + (Jmode (carrier r s) true μ b ω) ^ 2) :=
        Finset.sum_le_sum fun b _ => by
          cases isSin μ s <;> simp only [le_add_iff_nonneg_right, le_add_iff_nonneg_left] <;> exact sq_nonneg _
      rw [hX_sum] at hcs
      exact hcs.trans (mul_le_mul hX_frob hJ_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    calc _ ≤ 8 * ∑ μ : Fin 2, ∑ s : Fin 4, (16 * ∑ r ∈ cutoffBox2 m, |c2 r| *
            (4 * C_i ^ 2 * C_j ^ 2 * ∑ b : Fin M.dim,
              ((Jmode (carrier r s) false μ b ω) ^ 2 + (Jmode (carrier r s) true μ b ω) ^ 2))) :=
          hstep1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun s _ =>
            (hstep2 μ s).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
              mul_le_mul_of_nonneg_left (hstep3 μ s r) (abs_nonneg _)) (by norm_num))) (by norm_num))
      _ = 512 * C_i ^ 2 * C_j ^ 2 * ∑ r ∈ cutoffBox2 m, |c2 r| * ∑ s : Fin 4, ∑ μ : Fin 2, ∑ b : Fin M.dim,
            ((Jmode (carrier r s) false μ b ω) ^ 2 + (Jmode (carrier r s) true μ b ω) ^ 2) := by
          have hpull4 : ∀ (μ : Fin 2) (s : Fin 4) (r : ℤ × ℤ),
              |c2 r| * (4 * C_i ^ 2 * C_j ^ 2 * ∑ b : Fin M.dim,
                ((Jmode (carrier r s) false μ b ω) ^ 2 + (Jmode (carrier r s) true μ b ω) ^ 2)) =
              (4 * C_i ^ 2 * C_j ^ 2) * (|c2 r| * ∑ b : Fin M.dim,
                ((Jmode (carrier r s) false μ b ω) ^ 2 + (Jmode (carrier r s) true μ b ω) ^ 2)) := fun _ _ _ => by ring
          simp_rw [hpull4, ← Finset.mul_sum]
          have hswap : (∑ μ : Fin 2, ∑ s : Fin 4, ∑ r ∈ cutoffBox2 m, |c2 r| * ∑ b : Fin M.dim,
                ((Jmode (carrier r s) false μ b ω) ^ 2 + (Jmode (carrier r s) true μ b ω) ^ 2)) =
              ∑ r ∈ cutoffBox2 m, |c2 r| * ∑ s : Fin 4, ∑ μ : Fin 2, ∑ b : Fin M.dim,
                ((Jmode (carrier r s) false μ b ω) ^ 2 + (Jmode (carrier r s) true μ b ω) ^ 2) := by
            rw [Finset.sum_comm]
            have h2 : ∀ s : Fin 4, (∑ μ : Fin 2, ∑ r ∈ cutoffBox2 m, |c2 r| * ∑ b : Fin M.dim,
                  ((Jmode (carrier r s) false μ b ω) ^ 2 + (Jmode (carrier r s) true μ b ω) ^ 2)) =
                ∑ r ∈ cutoffBox2 m, |c2 r| * ∑ μ : Fin 2, ∑ b : Fin M.dim,
                  ((Jmode (carrier r s) false μ b ω) ^ 2 + (Jmode (carrier r s) true μ b ω) ^ 2) := fun s => by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
            simp_rw [h2]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
          rw [hswap]; ring
  have hJ2_int : ∀ n μ b, Integrable (fun ω => (Jmode n false μ b ω) ^ 2 + (Jmode n true μ b ω) ^ 2)
      (jointCellMeasure M C) := fun n μ b => (hcur_int _ _ _).add (hcur_int _ _ _)
  have hR_int : Integrable (fun ω => 512 * C_i ^ 2 * C_j ^ 2 *
      ∑ r ∈ cutoffBox2 m, |c2 r| * ∑ s : Fin 4, ∑ μ : Fin 2, ∑ b : Fin M.dim,
        ((Jmode (carrier r s) false μ b ω) ^ 2 + (Jmode (carrier r s) true μ b ω) ^ 2)) (jointCellMeasure M C) :=
    (integrable_finsetSum _ fun r _ => (integrable_finsetSum _ fun s _ =>
      integrable_finsetSum _ fun μ _ => integrable_finsetSum _ fun b _ =>
        hJ2_int (carrier r s) μ b).const_mul _).const_mul _
  refine (integral_mono (hcur_int _ _ _) hR_int hpt_sq).trans_eq ?_
  rw [integral_const_mul]; congr 1
  rw [integral_finsetSum _ fun r _ => (integrable_finsetSum _ fun s _ =>
      integrable_finsetSum _ fun μ _ => integrable_finsetSum _ fun b _ =>
        hJ2_int (carrier r s) μ b).const_mul _]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_const_mul]; congr 1
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun μ _ => integrable_finsetSum _ fun b _ =>
        hJ2_int (carrier r s) μ b, Fin.sum_univ_four]
  have h1s : ∀ n : ℤ × ℤ, (∫ ω, ∑ μ : Fin 2, ∑ b : Fin M.dim,
        ((Jmode n false μ b ω) ^ 2 + (Jmode n true μ b ω) ^ 2) ∂(jointCellMeasure M C)) = W_n n := fun n => by
    rw [integral_finsetSum _ fun μ _ => integrable_finsetSum _ fun b _ => hJ2_int n μ b]
    have h2 : ∀ μ : Fin 2, (∫ ω, ∑ b : Fin M.dim, ((Jmode n false μ b ω) ^ 2 + (Jmode n true μ b ω) ^ 2) ∂(jointCellMeasure M C)) =
        ∑ b : Fin M.dim, ((∫ ω, (Jmode n false μ b ω) ^ 2 ∂(jointCellMeasure M C)) +
          (∫ ω, (Jmode n true μ b ω) ^ 2 ∂(jointCellMeasure M C))) := fun μ => by
      rw [integral_finsetSum _ fun b _ => hJ2_int n μ b]
      exact Finset.sum_congr rfl fun b _ => integral_add (hcur_int _ _ _) (hcur_int _ _ _)
    simp_rw [h2]; dsimp only [W_n]; rw [Finset.sum_comm]
  dsimp only [carrier]; rw [h1s, h1s, h1s, h1s]

private lemma bracketpair_pair_edge_le_bp29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hH : concretePinnedHessianSup M β R ≤ h)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut)
    (isG_i isG_j : Bool) (i j : OrderedModeIdx M M_cut K_cut)
    (col_i col_j : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (C_i C_j : ℝ) (hCi : 0 ≤ C_i) (hCj : 0 ≤ C_j)
    (hX_frob : frobNormSq (matAd col_j col_i) ≤ 4 * C_i ^ 2 * C_j ^ 2) :
    let S : ℕ := R * L
    let δ : ℝ := (2 * (S : ℝ))⁻¹
    let u_i : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun x =>
      ((normPhysModeScalar m isG_i i ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_i
    let v_j : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun x =>
      ((normPhysModeScalar m isG_j j ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_j
    let dSv_sc : Fin 2 → ℝ → ℝ → ℝ := fun μ z₁ z₂ =>
      if μ = 0 then (S : ℝ) * (normPhysModeScalar m isG_j j (z₁ + δ) z₂ - normPhysModeScalar m isG_j j (z₁ - δ) z₂)
      else (S : ℝ) * (normPhysModeScalar m isG_j j z₁ (z₂ + δ) - normPhysModeScalar m isG_j j z₁ (z₂ - δ))
    let midSc : Fin 2 → ℝ → ℝ → ℝ := fun μ z₁ z₂ =>
      Real.sqrt 2 * cutoffChiReal m z₁ z₂ *
        Real.cos (Real.pi * (if μ = 0 then (i.2.2.1.1 : ℝ) else (i.2.2.1.2 : ℝ)) / (S : ℝ)) *
        (if isG_i then modePhaseG i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * z₁ + (i.2.2.1.2 : ℝ) * z₂))
         else modePhaseF i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * z₁ + (i.2.2.1.2 : ℝ) * z₂))) *
        dSv_sc μ z₁ z₂
    let R_field1 : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun q =>
      ((orderedModeFreq i : ℝ) : ℂ) • (endpointAvgBracketField u_i (discreteGradField S v_j).1 (discreteGradField S v_j).2).1 q -
      ((midSc 0 (((q.1 : ℝ) + 1 / 2) / (S : ℝ)) ((q.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • matAd col_j col_i
    let R_field2 : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun q =>
      ((orderedModeFreq i : ℝ) : ℂ) • (endpointAvgBracketField u_i (discreteGradField S v_j).1 (discreteGradField S v_j).2).2 q -
      ((midSc 1 ((q.1 : ℝ) / (S : ℝ)) (((q.2 : ℝ) + 1 / 2) / (S : ℝ)) : ℝ) : ℂ) • matAd col_j col_i
    (∫ ω, (jointCurrentOfField M C h T R_field1 R_field2 (fun _ _ => 0) ω) ^ 2 ∂(jointCellMeasure M C)) ≤
      ((8 * β * Real.sqrt (M.repDim : ℝ)) ^ 2 + (h + 1 + β + 8 * β ^ 2 * (M.repDim : ℝ))) *
        (12800 * C_i * C_j * (Real.pi * (m : ℝ) * orderedModeFreq i)) ^ 2 / (L : ℝ) ^ 2 := by
  intro S δ u_i v_j dSv_sc midSc R_field1 R_field2
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  let A : ℝ := 12800 * C_i * C_j * (Real.pi * (m : ℝ) * orderedModeFreq i) / (S : ℝ) ^ 2
  have hA_nn : 0 ≤ A := by dsimp only [A]; unfold orderedModeFreq freq2PiNorm freq2PiNormSq freqNormSq; positivity
  have hR1 : ∀ q, Real.sqrt (frobNormSq (R_field1 q)) ≤ A := fun q => by
    have h0 := R_field_pt_le_bp29 (m := m) hS hM_pos hMm isG_i isG_j i j col_i col_j C_i C_j hCi hCj hX_frob 0 q
    dsimp only [R_field1, midSc, dSv_sc, A]; simpa only [↓reduceIte] using h0
  have hR2 : ∀ q, Real.sqrt (frobNormSq (R_field2 q)) ≤ A := fun q => by
    have h0 := R_field_pt_le_bp29 (m := m) hS hM_pos hMm isG_i isG_j i j col_i col_j C_i C_j hCi hCj hX_frob 1 q
    dsimp only [R_field2, midSc, dSv_sc, A]; simpa only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] using h0
  have hcrude := crude_jointCurrent_L2_le M hM hβ hh hR hL C T hskew horth hexp hH
    R_field1 R_field2 (fun _ _ => 0) hA_nn hR1 hR2 (fun _ => by simp [sq_nonneg A])
  refine hcrude.trans ?_
  have hR_le_S : (R : ℝ) ≤ (S : ℝ) := by dsimp only [S]; push_cast; nlinarith [show (1 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL]
  have hL_le_S : (L : ℝ) ≤ (S : ℝ) := by dsimp only [S]; push_cast; nlinarith [show (1 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR]
  have hpref : (8 * β * (S : ℝ) * Real.sqrt (M.repDim : ℝ)) ^ 2 + (h + 1 + β + 8 * (R : ℝ) ^ 2 * β ^ 2 * (M.repDim : ℝ)) ≤
      (S : ℝ) ^ 2 * ((8 * β * Real.sqrt (M.repDim : ℝ)) ^ 2 + (h + 1 + β + 8 * β ^ 2 * (M.repDim : ℝ))) := by
    have h1 : (8 * β * (S : ℝ) * Real.sqrt (M.repDim : ℝ)) ^ 2 = (S : ℝ) ^ 2 * (8 * β * Real.sqrt (M.repDim : ℝ)) ^ 2 := by ring
    have hS1 : (1 : ℝ) ≤ (S : ℝ) ^ 2 := by
      have h1' : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
      nlinarith only [h1']
    have hR2s : (R : ℝ) ^ 2 ≤ (S : ℝ) ^ 2 := pow_le_pow_left₀ hR_pos.le hR_le_S 2
    have hhb : 0 ≤ h + 1 + β := by linarith
    nlinarith [mul_nonneg (sq_nonneg β) (Nat.cast_nonneg (α := ℝ) M.repDim)]
  have hA_sq : (S : ℝ) ^ 2 * A ^ 2 ≤ (12800 * C_i * C_j * (Real.pi * (m : ℝ) * orderedModeFreq i)) ^ 2 / (L : ℝ) ^ 2 := by
    dsimp only [A]; rw [div_pow, show ((S : ℝ) ^ 2) ^ 2 = (S : ℝ) ^ 2 * (S : ℝ) ^ 2 by ring]
    rw [mul_div_assoc', mul_div_mul_left _ _ (pow_ne_zero 2 hS_pos.ne')]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hL_pos) (pow_le_pow_left₀ hL_pos.le hL_le_S 2)
  calc _ ≤ ((S : ℝ) ^ 2 * ((8 * β * Real.sqrt (M.repDim : ℝ)) ^ 2 + (h + 1 + β + 8 * β ^ 2 * (M.repDim : ℝ)))) * A ^ 2 :=
        mul_le_mul_of_nonneg_right hpref (sq_nonneg A)
    _ = ((8 * β * Real.sqrt (M.repDim : ℝ)) ^ 2 + (h + 1 + β + 8 * β ^ 2 * (M.repDim : ℝ))) * ((S : ℝ) ^ 2 * A ^ 2) := by ring
    _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hA_sq (by positivity)

private lemma bracketpair_cell_delta_le_bp29
    (M : PCMGroupRep) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut)
    (isG_i isG_j : Bool) (i j : OrderedModeIdx M M_cut K_cut)
    (col_i col_j : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hcol_j_span : col_j ∈ Submodule.span ℝ (Set.range T))
    (hX_span : matAd col_j col_i ∈ Submodule.span ℝ (Set.range T))
    (C_i C_j : ℝ) (hX_frob : frobNormSq (matAd col_j col_i) ≤ 4 * C_i ^ 2 * C_j ^ 2)
    (c : Fin L × Fin L) :
    let S : ℕ := R * L
    let δ : ℝ := (2 * (S : ℝ))⁻¹
    let uCont : ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun x y =>
      ((normPhysModeScalar m isG_i i x y : ℝ) : ℂ) • col_i
    let vCont : ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun x y =>
      ((normPhysModeScalar m isG_j j x y : ℝ) : ℂ) • col_j
    let u_i : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun x =>
      uCont ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
    let F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ := centeredHalfStepCornerCoords M S L T vCont
    let BuF_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ := fun c' =>
      cornerBracketCoords M T (F_anc c') (u_i (subcellShiftSite R c' (0, 0)))
    let dSv_sc : Fin 2 → ℝ → ℝ → ℝ := fun μ z₁ z₂ =>
      if μ = 0 then (S : ℝ) * (normPhysModeScalar m isG_j j (z₁ + δ) z₂ - normPhysModeScalar m isG_j j (z₁ - δ) z₂)
      else (S : ℝ) * (normPhysModeScalar m isG_j j z₁ (z₂ + δ) - normPhysModeScalar m isG_j j z₁ (z₂ - δ))
    let midSc : Fin 2 → ℝ → ℝ → ℝ := fun μ z₁ z₂ =>
      Real.sqrt 2 * cutoffChiReal m z₁ z₂ *
        Real.cos (Real.pi * (if μ = 0 then (i.2.2.1.1 : ℝ) else (i.2.2.1.2 : ℝ)) / (S : ℝ)) *
        (if isG_i then modePhaseG i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * z₁ + (i.2.2.1.2 : ℝ) * z₂))
         else modePhaseF i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * z₁ + (i.2.2.1.2 : ℝ) * z₂))) *
        dSv_sc μ z₁ z₂
    let M_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ := fun c' idx =>
      midSc idx.1 ((c'.1.1 : ℝ) / (L : ℝ)) ((c'.2.1 : ℝ) / (L : ℝ)) * frobInner (T idx.2) (matAd col_j col_i)
    let δ_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ := fun c' idx =>
      orderedModeFreq i * BuF_anc c' idx - M_anc c' idx
    (∑ idx : Fin 2 × Fin M.dim, (δ_anc c idx) ^ 2) ≤
      80000 * C_i ^ 2 * C_j ^ 2 * orderedModeFreq i ^ 4 / (S : ℝ) ^ 4 := by
  intro S δ uCont vCont u_i F_anc BuF_anc dSv_sc midSc M_anc δ_anc
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ); let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
  let k := i.2.2.1; let p_i := orderedModeFreq i
  have hp_pos : 0 < p_i := lt_of_lt_of_le hM_pos (by dsimp only [p_i]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).1)
  have hcoord : ∀ (μ : Fin 2) (b : Fin M.dim),
      δ_anc c (μ, b) = (1 - Real.cos (Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) / (S : ℝ))) *
        (Real.sqrt 2 * cutoffChiReal m z₁ z₂ *
          (if isG_i then modePhaseG i.2.1 (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂))
           else modePhaseF i.2.1 (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂))) *
          dSv_sc μ z₁ z₂) * frobInner (T b) (matAd col_j col_i) := fun μ b => by
    have hz_sh : ((subcellShiftSite R c (0, 0)).1 : ℝ) / (S : ℝ) = z₁ ∧
        ((subcellShiftSite R c (0, 0)).2 : ℝ) / (S : ℝ) = z₂ := by
      unfold subcellShiftSite; dsimp only [z₁, z₂, S]
      constructor <;> (push_cast; field_simp [hR_pos.ne', hL_pos.ne']; ring)
    have hBuF_eq : BuF_anc c (μ, b) =
        (normPhysModeScalar m isG_i i z₁ z₂ * dSv_sc μ z₁ z₂) * frobInner (T b) (matAd col_j col_i) := by
      dsimp only [BuF_anc]; unfold cornerBracketCoords
      have hlc_F : (if μ = 0 then (linCombPair T (F_anc c)).1 else (linCombPair T (F_anc c)).2) =
          ((dSv_sc μ z₁ z₂ : ℝ) : ℂ) • col_j := by
        have hfc : ∀ b' : Fin M.dim, F_anc c (μ, b') = dSv_sc μ z₁ z₂ * frobInner (T b') col_j := fun b' => by
          dsimp only [F_anc, vCont, dSv_sc]; unfold centeredHalfStepCornerCoords
          have hfsm : ∀ r : ℝ, frobInner (T b') (((r : ℝ) : ℂ) • col_j) = r * frobInner (T b') col_j := fun r => by
            unfold frobInner; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im]; ring
          by_cases hμ : μ = 0
          · subst hμ; simp only [↓reduceIte, z₁, z₂, δ]
            rw [← sub_smul, smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul, hfsm]
          · have h1 : μ = 1 := by omega
            subst h1; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, z₁, z₂, δ]
            rw [← sub_smul, smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul, hfsm]
        have hlin : (if μ = 0 then (linCombPair T (F_anc c)).1 else (linCombPair T (F_anc c)).2) =
            ∑ b' : Fin M.dim, ((F_anc c (μ, b') : ℝ) : ℂ) • T b' := by
          unfold linCombPair
          by_cases hμ : μ = 0
          · simp [hμ]
          · have h1 : μ = 1 := by omega
            simp [h1]
        rw [hlin]; simp_rw [hfc, Complex.ofReal_mul, ← smul_smul, ← Finset.smul_sum,
          ← eq_sum_frobInner_of_mem_span M T horth hcol_j_span]
      have hmatAd_smul : ∀ r₁ r₂ : ℝ, matAd (((r₂ : ℝ) : ℂ) • col_j) (((r₁ : ℝ) : ℂ) • col_i) = (((r₁ * r₂ : ℝ) : ℂ)) • matAd col_j col_i := fun r₁ r₂ => by
        unfold matAd
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, smul_smul, mul_comm (r₁ : ℂ) (r₂ : ℂ), ← smul_sub, ← Complex.ofReal_mul, mul_comm r₂ r₁]
      have hfsm : ∀ r : ℝ, frobInner (T b) (((r : ℝ) : ℂ) • matAd col_j col_i) = r * frobInner (T b) (matAd col_j col_i) := fun r => by
        unfold frobInner; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      have hu_c : u_i (subcellShiftSite R c (0, 0)) = ((normPhysModeScalar m isG_i i z₁ z₂ : ℝ) : ℂ) • col_i := by
        dsimp only [u_i, uCont]; rw [hz_sh.1, hz_sh.2]
      rw [hlc_F, hu_c, hmatAd_smul, hfsm]
    dsimp only [δ_anc, M_anc, midSc]
    rw [hBuF_eq]; unfold normPhysModeScalar
    dsimp only [p_i, k, orderedModeFreq, z₁, z₂] at hp_pos ⊢
    rw [freq2PiNorm_eq_norm2Pi] at hp_pos ⊢
    have hp_ne : norm2Pi i.2.2.1 ≠ 0 := hp_pos.ne'
    field_simp [hp_ne]
  have hcos_le : ∀ μ : Fin 2, |1 - Real.cos (Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) / (S : ℝ))| ≤
      p_i ^ 2 / (8 * (S : ℝ) ^ 2) := fun μ => by
    set θ := Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) / (S : ℝ)
    have h1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have hc := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hc
      have hsc := Real.sin_sq_add_cos_sq (θ / 2); linarith
    rw [h1, abs_of_nonneg (by positivity)]
    have hs : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := θ / 2)) 2
      rwa [sq_abs, sq_abs] at this
    have hθ_le : |θ| ≤ p_i / (2 * (S : ℝ)) := by
      dsimp only [θ, p_i, k]; unfold orderedModeFreq; rw [freq2PiNorm_eq_norm2Pi]; unfold norm2Pi
      rw [abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos Real.pi_pos]
      have hk1 : |(if μ = 0 then (i.2.2.1.1 : ℝ) else (i.2.2.1.2 : ℝ))| ≤
          Real.sqrt ((i.2.2.1.1 : ℝ) ^ 2 + (i.2.2.1.2 : ℝ) ^ 2) := by
        split_ifs
        · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (i.2.2.1.2 : ℝ)])
        · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (i.2.2.1.1 : ℝ)])
      calc Real.pi * |(if μ = 0 then (i.2.2.1.1 : ℝ) else (i.2.2.1.2 : ℝ))| / (S : ℝ)
          ≤ Real.pi * Real.sqrt ((i.2.2.1.1 : ℝ) ^ 2 + (i.2.2.1.2 : ℝ) ^ 2) / (S : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk1 Real.pi_pos.le) hS_pos.le
        _ = _ := by ring
    have hθ2 : θ ^ 2 ≤ (p_i / (2 * (S : ℝ))) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hθ_le 2; rwa [sq_abs] at this
    calc 2 * Real.sin (θ / 2) ^ 2 ≤ 2 * (θ / 2) ^ 2 := mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = θ ^ 2 / 2 := by ring
      _ ≤ (p_i / (2 * (S : ℝ))) ^ 2 / 2 := div_le_div_of_nonneg_right hθ2 (by norm_num)
      _ = p_i ^ 2 / (8 * (S : ℝ) ^ 2) := by ring
  have hsc_le : ∀ μ : Fin 2, |Real.sqrt 2 * cutoffChiReal m z₁ z₂ *
      (if isG_i then modePhaseG i.2.1 (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂))
       else modePhaseF i.2.1 (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂))) * dSv_sc μ z₁ z₂| ≤ 200 := fun μ => by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have hrt2 : Real.sqrt 2 ≤ 2 := by
      calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hχ : |cutoffChiReal m z₁ z₂| ≤ 1 := by
      have h := cutoffChiReal_bounds_01_bp29 m z₁ z₂
      rw [abs_of_nonneg h.1]; exact h.2
    have hφ : |if isG_i then modePhaseG i.2.1 (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂))
        else modePhaseF i.2.1 (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂))| ≤ 1 := by
      cases isG_i <;> cases i.2.1 <;> simp [modePhaseF, modePhaseG, Real.abs_cos_le_one, Real.abs_sin_le_one]
    have hd := abs_S_centered_diff_normPhysMode_le_29 (m := m) hS μ hM_pos hMm isG_j j z₁ z₂
    have h1 : Real.sqrt 2 * |cutoffChiReal m z₁ z₂| *
        |if isG_i then modePhaseG i.2.1 (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂))
         else modePhaseF i.2.1 (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂))| ≤ 2 := by
      calc _ ≤ 2 * 1 * 1 := mul_le_mul (mul_le_mul hrt2 hχ (abs_nonneg _) (by norm_num)) hφ (abs_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    exact (mul_le_mul h1 hd (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hX_sum : (∑ b : Fin M.dim, frobInner (T b) (matAd col_j col_i) ^ 2) = frobNormSq (matAd col_j col_i) := by
    have he := frobInner_eq_sum_coords_of_mem_span M T hskew horth hX_span hX_span
    unfold frobNormSq; rw [← he]; refine Finset.sum_congr rfl fun b _ => by ring
  rw [Fintype.sum_prod_type]
  calc ∑ μ : Fin 2, ∑ b : Fin M.dim, (δ_anc c (μ, b)) ^ 2
      ≤ ∑ _μ : Fin 2, ((p_i ^ 2 / (8 * (S : ℝ) ^ 2) * 200) ^ 2 * (4 * C_i ^ 2 * C_j ^ 2)) := by
        refine Finset.sum_le_sum fun μ _ => ?_
        have h1 : ∀ b : Fin M.dim, (δ_anc c (μ, b)) ^ 2 ≤
            (p_i ^ 2 / (8 * (S : ℝ) ^ 2) * 200) ^ 2 * frobInner (T b) (matAd col_j col_i) ^ 2 := fun b => by
          rw [hcoord μ b, mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hab := mul_le_mul (hcos_le μ) (hsc_le μ) (abs_nonneg _) (by positivity)
          rw [← abs_mul] at hab
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
          rwa [sq_abs] at hsq
        calc ∑ b : Fin M.dim, (δ_anc c (μ, b)) ^ 2
            ≤ ∑ b : Fin M.dim, (p_i ^ 2 / (8 * (S : ℝ) ^ 2) * 200) ^ 2 * frobInner (T b) (matAd col_j col_i) ^ 2 :=
              Finset.sum_le_sum fun b _ => h1 b
          _ = (p_i ^ 2 / (8 * (S : ℝ) ^ 2) * 200) ^ 2 * frobNormSq (matAd col_j col_i) := by rw [← Finset.mul_sum, hX_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left hX_frob (sq_nonneg _)
    _ = 5000 * C_i ^ 2 * C_j ^ 2 * p_i ^ 4 / (S : ℝ) ^ 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ 80000 * C_i ^ 2 * C_j ^ 2 * p_i ^ 4 / (S : ℝ) ^ 4 := by
        have hnn : 0 ≤ C_i ^ 2 * C_j ^ 2 * p_i ^ 4 / (S : ℝ) ^ 4 := by positivity
        have h1 : 5000 * C_i ^ 2 * C_j ^ 2 * p_i ^ 4 / (S : ℝ) ^ 4 = 5000 * (C_i ^ 2 * C_j ^ 2 * p_i ^ 4 / (S : ℝ) ^ 4) := by ring
        have h2 : 80000 * C_i ^ 2 * C_j ^ 2 * p_i ^ 4 / (S : ℝ) ^ 4 = 80000 * (C_i ^ 2 * C_j ^ 2 * p_i ^ 4 / (S : ℝ) ^ 4) := by ring
        linarith only [hnn, h1, h2]

private lemma bracketpair_part3_le_bp29
    (M : PCMGroupRep)
    {β h : ℝ} (hβ : 0 < β) (hh1 : 1 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {M_cut K_cut C_2 : ℝ} (hM_pos : 0 < M_cut) (hK_nn : 0 ≤ K_cut) (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut)
    (_hC2_pos : 0 < C_2)
    (isG_i isG_j : Bool)
    (col_i col_j : OrderedModeIdx M M_cut K_cut → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hcol_j_span : ∀ j, col_j j ∈ Submodule.span ℝ (Set.range T))
    (hX_span : ∀ i j, matAd (col_j j) (col_i i) ∈ Submodule.span ℝ (Set.range T))
    (C_i C_j : ℝ) (_hCi : 0 ≤ C_i) (_hCj : 0 ≤ C_j)
    (hX_frob : ∀ i j, frobNormSq (matAd (col_j j) (col_i i)) ≤ 4 * C_i ^ 2 * C_j ^ 2)
    (hpure_inst : ∀ (F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ),
      let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
      (∫ p, (jointCurrentOfField M C h T (fun _ => 0) (fun _ => 0) F_anc p) ^ 2 ∂(jointCellMeasure M C)) ≤
        2 * (h + 1 + 2 * (M.dim : ℝ) * H_sc) *
          (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ∑ idx : Fin 2 × Fin M.dim, (F_anc c idx) ^ 2)) :
    let S : ℕ := R * L
    let δ : ℝ := (2 * (S : ℝ))⁻¹
    let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
    let uCont : OrderedModeIdx M M_cut K_cut → ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun i x y => ((normPhysModeScalar m isG_i i x y : ℝ) : ℂ) • col_i i
    let vCont : OrderedModeIdx M M_cut K_cut → ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun j x y => ((normPhysModeScalar m isG_j j x y : ℝ) : ℂ) • col_j j
    let u_i : OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun i x => uCont i ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
    let F_anc : OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
      fun j => centeredHalfStepCornerCoords M S L T (vCont j)
    let BuF_anc : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
      fun i j c => cornerBracketCoords M T (F_anc j c) (u_i i (subcellShiftSite R c (0, 0)))
    let dSv_sc : OrderedModeIdx M M_cut K_cut → Fin 2 → ℝ → ℝ → ℝ := fun j μ z₁ z₂ =>
      if μ = 0 then (S : ℝ) * (normPhysModeScalar m isG_j j (z₁ + δ) z₂ - normPhysModeScalar m isG_j j (z₁ - δ) z₂)
      else (S : ℝ) * (normPhysModeScalar m isG_j j z₁ (z₂ + δ) - normPhysModeScalar m isG_j j z₁ (z₂ - δ))
    let midSc : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → Fin 2 → ℝ → ℝ → ℝ := fun i j μ z₁ z₂ =>
      Real.sqrt 2 * cutoffChiReal m z₁ z₂ *
        Real.cos (Real.pi * (if μ = 0 then (i.2.2.1.1 : ℝ) else (i.2.2.1.2 : ℝ)) / (S : ℝ)) *
        (if isG_i then modePhaseG i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * z₁ + (i.2.2.1.2 : ℝ) * z₂))
         else modePhaseF i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * z₁ + (i.2.2.1.2 : ℝ) * z₂))) *
        dSv_sc j μ z₁ z₂
    let M_anc : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
      fun i j c idx => midSc i j idx.1 ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ)) * frobInner (T idx.2) (matAd (col_j j) (col_i i))
    let δ_anc : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
      fun i j c idx => orderedModeFreq i * BuF_anc i j c idx - M_anc i j c idx
    let S_ord := (Finset.univ : Finset (OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut)).filter
      (fun p => orderedModeFreq p.2 ≤ orderedModeFreq p.1)
    (∑ p ∈ S_ord, (orderedModeFreq p.1 ^ 3 * orderedModeFreq p.2)⁻¹ *
      ∫ ω, (jointCurrentOfField M C h T (fun _ => 0) (fun _ => 0) (δ_anc p.1 p.2) ω) ^ 2 ∂(jointCellMeasure M C)) ≤
    10 ^ 8 * (M.dim : ℝ) ^ 2 * C_i ^ 2 * C_j ^ 2 * (h + 1 + 2 * (M.dim : ℝ) * H_sc) * ((K_cut + 1) / (L : ℝ)) ^ 4 := by
  intro S δ H_sc uCont vCont u_i F_anc BuF_anc dSv_sc midSc M_anc δ_anc S_ord
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hHsc_nn : 0 ≤ H_sc := by dsimp only [H_sc]; positivity
  have hpair_anc : ∀ i j : OrderedModeIdx M M_cut K_cut,
      (∫ ω, (jointCurrentOfField M C h T (fun _ => 0) (fun _ => 0) (δ_anc i j) ω) ^ 2 ∂(jointCellMeasure M C)) ≤
      160000 * (h + 1 + 2 * (M.dim : ℝ) * H_sc) * C_i ^ 2 * C_j ^ 2 * orderedModeFreq i ^ 4 / (L : ℝ) ^ 4 := by
    intro i j
    have hpn := hpure_inst (δ_anc i j)
    refine hpn.trans ?_
    have hcell_δ : ∀ c : Fin L × Fin L,
        (∑ idx : Fin 2 × Fin M.dim, (δ_anc i j c idx) ^ 2) ≤
        80000 * C_i ^ 2 * C_j ^ 2 * orderedModeFreq i ^ 4 / (S : ℝ) ^ 4 := fun c =>
      bracketpair_cell_delta_le_bp29 M (m := m) hR hL T hskew horth hM_pos hMm isG_i isG_j i j
        (col_i i) (col_j j) (hcol_j_span j) (hX_span i j) C_i C_j (hX_frob i j) c
    have hL_le_S : (L : ℝ) ≤ (S : ℝ) := by
      dsimp only [S]; push_cast; nlinarith [show (1 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR]
    calc 2 * (h + 1 + 2 * (M.dim : ℝ) * H_sc) * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ∑ idx, (δ_anc i j c idx) ^ 2)
        ≤ 2 * (h + 1 + 2 * (M.dim : ℝ) * H_sc) * (((L : ℝ) ^ 2)⁻¹ * ∑ _c : Fin L × Fin L,
            (80000 * C_i ^ 2 * C_j ^ 2 * orderedModeFreq i ^ 4 / (S : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hcell_δ c) (by positivity)) (by positivity)
      _ = 160000 * (h + 1 + 2 * (M.dim : ℝ) * H_sc) * C_i ^ 2 * C_j ^ 2 * orderedModeFreq i ^ 4 / (S : ℝ) ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; field_simp [hL_pos.ne', hS_pos.ne']; ring
      _ ≤ 160000 * (h + 1 + 2 * (M.dim : ℝ) * H_sc) * C_i ^ 2 * C_j ^ 2 * orderedModeFreq i ^ 4 / (L : ℝ) ^ 4 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hL_pos 4) (pow_le_pow_left₀ hL_pos.le hL_le_S 4)
  have hcard_i : ((Fintype.card (OrderedModeIdx M M_cut K_cut) : ℕ) : ℝ) ≤ 2 * (M.dim : ℝ) * (K_cut + 1) ^ 2 := by
    have h1 : Fintype.card (OrderedModeIdx M M_cut K_cut) = M.dim * (2 * (halfAnnulusInt M_cut K_cut).card) := by
      unfold OrderedModeIdx
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe]
    rw [h1]; push_cast
    have hc : ((halfAnnulusInt M_cut K_cut).card : ℝ) ≤ (K_cut + 1) ^ 2 := by
      set N2 : ℕ := Nat.floor (K_cut / 2)
      have hsub2 : halfAnnulusInt M_cut K_cut ⊆
          Finset.Icc (-(N2 : ℤ)) (N2 : ℤ) ×ˢ Finset.Icc (-(N2 : ℤ)) (N2 : ℤ) := by
        intro k hk
        have hk_le : norm2Pi k ≤ K_cut := by rw [← freq2PiNorm_eq_norm2Pi]; exact mem_halfAnnulusInt_le_K hK_nn hk
        have h1 : |(k.1 : ℝ)| ≤ K_cut / 2 := by
          have ha : |(k.1 : ℝ)| ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.2 : ℝ)])
          unfold norm2Pi at hk_le; nlinarith [Real.pi_gt_three, Real.sqrt_nonneg ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)]
        have h2 : |(k.2 : ℝ)| ≤ K_cut / 2 := by
          have ha : |(k.2 : ℝ)| ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.1 : ℝ)])
          unfold norm2Pi at hk_le; nlinarith [Real.pi_gt_three, Real.sqrt_nonneg ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)]
        have hnat : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
          cases Int.natAbs_eq z with
          | inl h => have h' : (z : ℝ) = ((z.natAbs : ℕ) : ℝ) := by rw [h]; simp
                     rw [h', abs_of_nonneg (Nat.cast_nonneg _)]
          | inr h => have h' : (z : ℝ) = -((z.natAbs : ℕ) : ℝ) := by rw [h]; simp
                     rw [h', abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        have h1i : k.1.natAbs ≤ N2 := Nat.le_floor (by rw [hnat]; exact h1)
        have h2i : k.2.natAbs ≤ N2 := Nat.le_floor (by rw [hnat]; exact h2)
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have hc2 := Finset.card_le_card hsub2
      rw [Finset.card_product, Int.card_Icc] at hc2
      have hto : ((N2 : ℤ) + 1 - -(N2 : ℤ)).toNat = 2 * N2 + 1 := by omega
      rw [hto] at hc2
      have hc2_r : ((halfAnnulusInt M_cut K_cut).card : ℝ) ≤ (2 * (N2 : ℝ) + 1) ^ 2 := by
        have hcast : ((halfAnnulusInt M_cut K_cut).card : ℝ) ≤ (((2 * N2 + 1) * (2 * N2 + 1) : ℕ) : ℝ) := by
          exact_mod_cast hc2
        push_cast at hcast
        linarith only [hcast, show (2 * (N2 : ℝ) + 1) * (2 * (N2 : ℝ) + 1) = (2 * (N2 : ℝ) + 1) ^ 2 by ring]
      exact hc2_r.trans (pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le (show 0 ≤ K_cut / 2 by positivity)]) 2)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)) (Nat.cast_nonneg (α := ℝ) M.dim)
    linarith only [h2]
  have hinv_j : (∑ j : OrderedModeIdx M M_cut K_cut, (orderedModeFreq j)⁻¹) ≤ 6 * (M.dim : ℝ) * K_cut := by
    unfold OrderedModeIdx orderedModeFreq
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    rw [Finset.sum_coe_sort (halfAnnulusInt M_cut K_cut) (fun k => (freq2PiNorm k)⁻¹)]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left (halfAnnulus_inv_sum_le (M_cut := M_cut) (K_cut := K_cut) hM_pos hK_nn)
      (by positivity : 0 ≤ 2 * (M.dim : ℝ))
    linarith only [h1, show (M.dim : ℝ) * (2 * ∑ k ∈ halfAnnulusInt M_cut K_cut, (freq2PiNorm k)⁻¹) =
      2 * (M.dim : ℝ) * ∑ k ∈ halfAnnulusInt M_cut K_cut, (freq2PiNorm k)⁻¹ by ring]
  have hSord_pq : (∑ p ∈ S_ord, orderedModeFreq p.1 / orderedModeFreq p.2) ≤ 12 * (M.dim : ℝ) ^ 2 * (K_cut + 1) ^ 4 := by
    calc ∑ p ∈ S_ord, orderedModeFreq p.1 / orderedModeFreq p.2
        ≤ ∑ p : OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut, K_cut * (orderedModeFreq p.2)⁻¹ := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by unfold orderedModeFreq freq2PiNorm freq2PiNormSq freqNormSq; positivity).trans
            (Finset.sum_le_sum fun p _ => ?_)
          have hp_le : orderedModeFreq p.1 ≤ K_cut := by unfold orderedModeFreq; exact mem_halfAnnulusInt_le_K hK_nn p.1.2.2.2
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hp_le (by unfold orderedModeFreq freq2PiNorm freq2PiNormSq freqNormSq; positivity)
      _ = ((Fintype.card (OrderedModeIdx M M_cut K_cut) : ℕ) : ℝ) * (K_cut * ∑ j : OrderedModeIdx M M_cut K_cut, (orderedModeFreq j)⁻¹) := by
          rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (2 * (M.dim : ℝ) * (K_cut + 1) ^ 2) * (K_cut * (6 * (M.dim : ℝ) * K_cut)) :=
          mul_le_mul hcard_i (mul_le_mul_of_nonneg_left hinv_j hK_nn)
            (mul_nonneg hK_nn (Finset.sum_nonneg fun _ _ => by unfold orderedModeFreq freq2PiNorm freq2PiNormSq freqNormSq; positivity)) (by positivity)
      _ = 12 * (M.dim : ℝ) ^ 2 * (K_cut + 1) ^ 2 * K_cut ^ 2 := by ring
      _ ≤ 12 * (M.dim : ℝ) ^ 2 * (K_cut + 1) ^ 2 * (K_cut + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK_nn (le_add_of_nonneg_right zero_le_one) 2) (by positivity)
      _ = 12 * (M.dim : ℝ) ^ 2 * (K_cut + 1) ^ 4 := by ring
  set P3 := 160000 * (h + 1 + 2 * (M.dim : ℝ) * H_sc) * C_i ^ 2 * C_j ^ 2 / (L : ℝ) ^ 4
  have hP3_nn : 0 ≤ P3 := by dsimp only [P3]; positivity
  calc ∑ p ∈ S_ord, (orderedModeFreq p.1 ^ 3 * orderedModeFreq p.2)⁻¹ * _
      ≤ ∑ p ∈ S_ord, P3 * (orderedModeFreq p.1 / orderedModeFreq p.2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hp_pos : 0 < orderedModeFreq p.1 := lt_of_lt_of_le hM_pos (by unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le p.1.2.2.2).1)
        have hq_pos : 0 < orderedModeFreq p.2 := lt_of_lt_of_le hM_pos (by unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le p.2.2.2.2).1)
        refine (mul_le_mul_of_nonneg_left (hpair_anc p.1 p.2) (by positivity)).trans_eq ?_
        dsimp only [P3]; field_simp [hp_pos.ne', hq_pos.ne', hL_pos.ne']
    _ = P3 * ∑ p ∈ S_ord, orderedModeFreq p.1 / orderedModeFreq p.2 := by rw [← Finset.mul_sum]
    _ ≤ P3 * (12 * (M.dim : ℝ) ^ 2 * (K_cut + 1) ^ 4) := mul_le_mul_of_nonneg_left hSord_pq hP3_nn
    _ ≤ 10 ^ 8 * (M.dim : ℝ) ^ 2 * C_i ^ 2 * C_j ^ 2 * (h + 1 + 2 * (M.dim : ℝ) * H_sc) * ((K_cut + 1) / (L : ℝ)) ^ 4 := by
        dsimp only [P3]; rw [div_pow (K_cut + 1) (L : ℝ) 4]
        have hrew : (160000 * (h + 1 + 2 * (M.dim : ℝ) * H_sc) * C_i ^ 2 * C_j ^ 2 / (L : ℝ) ^ 4) *
            (12 * (M.dim : ℝ) ^ 2 * (K_cut + 1) ^ 4) =
            1920000 * ((M.dim : ℝ) ^ 2 * C_i ^ 2 * C_j ^ 2 * (h + 1 + 2 * (M.dim : ℝ) * H_sc) * ((K_cut + 1) ^ 4 / (L : ℝ) ^ 4)) := by ring
        rw [hrew]
        have hnn : 0 ≤ (M.dim : ℝ) ^ 2 * C_i ^ 2 * C_j ^ 2 * (h + 1 + 2 * (M.dim : ℝ) * H_sc) * ((K_cut + 1) ^ 4 / (L : ℝ) ^ 4) := by positivity
        linarith only [hnn]

private lemma bracketpair_part2_le_bp29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh1 : 1 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hH : concretePinnedHessianSup M β R ≤ h)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hK_nn : 0 ≤ K_cut) (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut)
    (isG_i isG_j : Bool)
    (col_i col_j : OrderedModeIdx M M_cut K_cut → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (C_i C_j : ℝ) (hCi : 0 ≤ C_i) (hCj : 0 ≤ C_j)
    (hX_frob : ∀ i j, frobNormSq (matAd (col_j j) (col_i i)) ≤ 4 * C_i ^ 2 * C_j ^ 2) :
    let S : ℕ := R * L
    let δ : ℝ := (2 * (S : ℝ))⁻¹
    let uCont : OrderedModeIdx M M_cut K_cut → ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun i x y => ((normPhysModeScalar m isG_i i x y : ℝ) : ℂ) • col_i i
    let vCont : OrderedModeIdx M M_cut K_cut → ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun j x y => ((normPhysModeScalar m isG_j j x y : ℝ) : ℂ) • col_j j
    let u_i : OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun i x => uCont i ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
    let v_j : OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun j x => vCont j ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
    let dSv_sc : OrderedModeIdx M M_cut K_cut → Fin 2 → ℝ → ℝ → ℝ := fun j μ z₁ z₂ =>
      if μ = 0 then (S : ℝ) * (normPhysModeScalar m isG_j j (z₁ + δ) z₂ - normPhysModeScalar m isG_j j (z₁ - δ) z₂)
      else (S : ℝ) * (normPhysModeScalar m isG_j j z₁ (z₂ + δ) - normPhysModeScalar m isG_j j z₁ (z₂ - δ))
    let midSc : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → Fin 2 → ℝ → ℝ → ℝ := fun i j μ z₁ z₂ =>
      Real.sqrt 2 * cutoffChiReal m z₁ z₂ *
        Real.cos (Real.pi * (if μ = 0 then (i.2.2.1.1 : ℝ) else (i.2.2.1.2 : ℝ)) / (S : ℝ)) *
        (if isG_i then modePhaseG i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * z₁ + (i.2.2.1.2 : ℝ) * z₂))
         else modePhaseF i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * z₁ + (i.2.2.1.2 : ℝ) * z₂))) *
        dSv_sc j μ z₁ z₂
    let M_field1 : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun i j q => ((midSc i j 0 (((q.1 : ℝ) + 1 / 2) / (S : ℝ)) ((q.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • matAd (col_j j) (col_i i)
    let M_field2 : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun i j q => ((midSc i j 1 ((q.1 : ℝ) / (S : ℝ)) (((q.2 : ℝ) + 1 / 2) / (S : ℝ)) : ℝ) : ℂ) • matAd (col_j j) (col_i i)
    let R_field1 : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun i j p => ((orderedModeFreq i : ℝ) : ℂ) •
        (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).1 p - M_field1 i j p
    let R_field2 : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun i j p => ((orderedModeFreq i : ℝ) : ℂ) •
        (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).2 p - M_field2 i j p
    let S_ord := (Finset.univ : Finset (OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut)).filter
      (fun p => orderedModeFreq p.2 ≤ orderedModeFreq p.1)
    (∑ p ∈ S_ord, (orderedModeFreq p.1 ^ 3 * orderedModeFreq p.2)⁻¹ *
      ∫ ω, (jointCurrentOfField M C h T (R_field1 p.1 p.2) (R_field2 p.1 p.2) (fun _ _ => 0) ω) ^ 2 ∂(jointCellMeasure M C)) ≤
    10 ^ 10 * (M.dim : ℝ) ^ 2 * C_i ^ 2 * C_j ^ 2 *
      ((8 * β * Real.sqrt (M.repDim : ℝ)) ^ 2 + (h + 1 + β + 8 * β ^ 2 * (M.repDim : ℝ))) *
        (Real.pi * (m : ℝ)) ^ 2 * (K_cut / (L : ℝ)) ^ 2 := by
  intro S δ uCont vCont u_i v_j dSv_sc midSc M_field1 M_field2 R_field1 R_field2 S_ord
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hpair_edge : ∀ i j : OrderedModeIdx M M_cut K_cut,
      (∫ ω, (jointCurrentOfField M C h T (R_field1 i j) (R_field2 i j) (fun _ _ => 0) ω) ^ 2 ∂(jointCellMeasure M C)) ≤
      ((8 * β * Real.sqrt (M.repDim : ℝ)) ^ 2 + (h + 1 + β + 8 * β ^ 2 * (M.repDim : ℝ))) *
        (12800 * C_i * C_j * (Real.pi * (m : ℝ) * orderedModeFreq i)) ^ 2 / (L : ℝ) ^ 2 := fun i j =>
    bracketpair_pair_edge_le_bp29 M hM hβ (by linarith only [hh1]) hR hL C T hskew horth hexp hH
      hM_pos hMm isG_i isG_j i j (col_i i) (col_j j) C_i C_j hCi hCj (hX_frob i j)
  have hinv_sum := halfAnnulus_inv_sum_le (M_cut := M_cut) (K_cut := K_cut) hM_pos hK_nn
  have hSord_inv : (∑ p ∈ S_ord, (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹) ≤
      36 * (M.dim : ℝ) ^ 2 * K_cut ^ 2 := by
    calc ∑ p ∈ S_ord, (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹
        ≤ ∑ p : OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut,
            (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by unfold orderedModeFreq freq2PiNorm freq2PiNormSq freqNormSq; positivity
      _ = (∑ i : OrderedModeIdx M M_cut K_cut, (orderedModeFreq i)⁻¹) *
          (∑ j : OrderedModeIdx M M_cut K_cut, (orderedModeFreq j)⁻¹) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => mul_inv _ _
      _ ≤ (2 * (M.dim : ℝ) * (3 * K_cut)) * (2 * (M.dim : ℝ) * (3 * K_cut)) := by
          have h1 : (∑ i : OrderedModeIdx M M_cut K_cut, (orderedModeFreq i)⁻¹) ≤ 2 * (M.dim : ℝ) * (3 * K_cut) := by
            unfold OrderedModeIdx orderedModeFreq
            rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
            rw [Finset.sum_coe_sort (halfAnnulusInt M_cut K_cut) (fun k => (freq2PiNorm k)⁻¹)]
            push_cast
            rw [show (M.dim : ℝ) * (2 * ∑ k ∈ halfAnnulusInt M_cut K_cut, (freq2PiNorm k)⁻¹) =
                2 * (M.dim : ℝ) * ∑ k ∈ halfAnnulusInt M_cut K_cut, (freq2PiNorm k)⁻¹ by ring]
            exact mul_le_mul_of_nonneg_left hinv_sum (by positivity)
          exact mul_le_mul h1 h1 (Finset.sum_nonneg fun _ _ => by unfold orderedModeFreq freq2PiNorm freq2PiNormSq freqNormSq; positivity) (by positivity)
      _ = 36 * (M.dim : ℝ) ^ 2 * K_cut ^ 2 := by ring
  set P2 := ((8 * β * Real.sqrt (M.repDim : ℝ)) ^ 2 + (h + 1 + β + 8 * β ^ 2 * (M.repDim : ℝ))) *
      (12800 * C_i * C_j * (Real.pi * (m : ℝ))) ^ 2 / (L : ℝ) ^ 2
  have hP2_nn : 0 ≤ P2 := by dsimp only [P2]; positivity
  calc ∑ p ∈ S_ord, (orderedModeFreq p.1 ^ 3 * orderedModeFreq p.2)⁻¹ * _
      ≤ ∑ p ∈ S_ord, P2 * (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹ := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hp_pos : 0 < orderedModeFreq p.1 := lt_of_lt_of_le hM_pos (by unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le p.1.2.2.2).1)
        have hq_pos : 0 < orderedModeFreq p.2 := lt_of_lt_of_le hM_pos (by unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le p.2.2.2.2).1)
        refine (mul_le_mul_of_nonneg_left (hpair_edge p.1 p.2) (by positivity)).trans_eq ?_
        dsimp only [P2]; field_simp [hp_pos.ne', hq_pos.ne', hL_pos.ne']
    _ = P2 * ∑ p ∈ S_ord, (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ P2 * (36 * (M.dim : ℝ) ^ 2 * K_cut ^ 2) := mul_le_mul_of_nonneg_left hSord_inv hP2_nn
    _ ≤ 10 ^ 10 * (M.dim : ℝ) ^ 2 * C_i ^ 2 * C_j ^ 2 *
          ((8 * β * Real.sqrt (M.repDim : ℝ)) ^ 2 + (h + 1 + β + 8 * β ^ 2 * (M.repDim : ℝ))) *
            (Real.pi * (m : ℝ)) ^ 2 * (K_cut / (L : ℝ)) ^ 2 := by
        dsimp only [P2]; rw [div_pow K_cut (L : ℝ) 2]
        have hrew : (((8 * β * Real.sqrt (M.repDim : ℝ)) ^ 2 + (h + 1 + β + 8 * β ^ 2 * (M.repDim : ℝ))) *
            (12800 * C_i * C_j * (Real.pi * (m : ℝ))) ^ 2 / (L : ℝ) ^ 2) * (36 * (M.dim : ℝ) ^ 2 * K_cut ^ 2) =
            5898240000 * ((M.dim : ℝ) ^ 2 * C_i ^ 2 * C_j ^ 2 *
              ((8 * β * Real.sqrt (M.repDim : ℝ)) ^ 2 + (h + 1 + β + 8 * β ^ 2 * (M.repDim : ℝ))) *
                (Real.pi * (m : ℝ)) ^ 2 * (K_cut ^ 2 / (L : ℝ) ^ 2)) := by ring
        rw [hrew]
        have hnn : 0 ≤ (M.dim : ℝ) ^ 2 * C_i ^ 2 * C_j ^ 2 *
            ((8 * β * Real.sqrt (M.repDim : ℝ)) ^ 2 + (h + 1 + β + 8 * β ^ 2 * (M.repDim : ℝ))) *
              (Real.pi * (m : ℝ)) ^ 2 * (K_cut ^ 2 / (L : ℝ) ^ 2) := by positivity
        linarith only [hnn]
/-- **COMPLETE ORDERED BRACKET-PAIR `L²` BOUND (`eq:bracketpair`, `v1.tex:699–739`):**
for ANY normalized physical families `(isG_i, col_i)` and `(isG_j, col_j)` (covering ALL FOUR
blocks `ff, gg, gf, fg` uniformly!), bounds
`∑_{q ≤ p} (p³ q)⁻¹ * ∫ ω, (jointCurrentOfField M C h T (p B_{ũ_i} d_S ṽ_j) (p BuF_anc i j) ω)²`
directly via `transverse_bound_of_moment_bound` + `crude_jointCurrent_L2_le` + `pure_noise_anchor_L2_le`! -/
public theorem bracketpair_L2_sum_le_of_liu_6_5
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
    ∃ b₀ : ℕ, 1 ≤ b₀ ∧
      ∀ b : ℕ, b₀ ≤ b →
        ∃ C_W B0_W C_2 : ℝ, 0 < C_W ∧ 16 ≤ B0_W ∧ 0 < C_2 ∧
          ∀ (B0 : ℝ), B0_W ≤ B0 →
          ∀ (β : ℝ), 0 < β →
          let B := max B0 (1 + β * (M.repDim : ℝ))
          let Cstar := 8 * Real.pi / (M.cG / 2) + 2
          ∀ (R L : ℕ), 1 ≤ R → 1 ≤ L →
          ∀ (C : PinnedCellData M β (R * L)) (h : ℝ),
            1 ≤ h → h ≤ B →
            concretePinnedHessianSup M β R ≤ h →
            Real.log (2 + ((R * L : ℕ) : ℝ)) ≤ Cstar * B →
            B ^ (10 * b) ≤ (L : ℝ) →
            Real.log (L : ℝ) ≤ h →
            let S : ℕ := R * L
            let M_cut := B ^ b
            let K_cut := (L : ℝ) / B ^ (4 * b)
            let m := Nat.ceil (B ^ 4)
            8 * Real.pi * (m : ℝ) ≤ M_cut →
            2 * M_cut ≤ K_cut →
            ∀ (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
              (∀ a, (T a)ᴴ = -T a) →
              (∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) →
              (∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a)) →
              (∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
                Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
                X ∈ Submodule.span ℝ (Set.range T)) →
              (∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T)) →
            ∀ (isG_i isG_j : Bool)
              (col_i col_j : OrderedModeIdx M M_cut K_cut → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
              (_hcol_i_span : ∀ i, col_i i ∈ Submodule.span ℝ (Set.range T))
              (_hcol_j_span : ∀ j, col_j j ∈ Submodule.span ℝ (Set.range T))
              {C_i C_j : ℝ}, 0 ≤ C_i → 0 ≤ C_j →
              (∀ i, frobNormSq (col_i i) ≤ C_i ^ 2) →
              (∀ j, frobNormSq (col_j j) ≤ C_j ^ 2) →
              let uCont : OrderedModeIdx M M_cut K_cut → ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
                fun i x y => ((normPhysModeScalar m isG_i i x y : ℝ) : ℂ) • col_i i
              let vCont : OrderedModeIdx M M_cut K_cut → ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
                fun j x y => ((normPhysModeScalar m isG_j j x y : ℝ) : ℂ) • col_j j
              let u_i : OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
                fun i p => uCont i ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ))
              let v_j : OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
                fun j p => vCont j ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ))
              let F_anc : OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
                fun j => centeredHalfStepCornerCoords M S L T (vCont j)
              let BuF_anc : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut →
                  Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
                fun i j c => cornerBracketCoords M T (F_anc j c) (u_i i (subcellShiftSite R c (0, 0)))
              let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
              (∑ p ∈ (Finset.univ : Finset (OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut)).filter
                  (fun p => orderedModeFreq p.2 ≤ orderedModeFreq p.1),
                (orderedModeFreq p.1 ^ 3 * orderedModeFreq p.2)⁻¹ *
                  ∫ ω, (orderedModeFreq p.1 *
                    jointCurrentOfField M C h T
                      (endpointAvgBracketField (u_i p.1) (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2).1
                      (endpointAvgBracketField (u_i p.1) (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2).2
                      (BuF_anc p.1 p.2) ω) ^ 2 ∂(jointCellMeasure M C)) ≤
              (10 ^ 11 * (M.dim : ℝ) ^ 2 * C_i ^ 2 * C_j ^ 2) *
                (C_W * (h + 1) * (h + 2 + Real.log (L : ℝ)) +
                 ((8 * β * Real.sqrt (M.repDim : ℝ)) ^ 2 + (h + 1 + β + 8 * β ^ 2 * (M.repDim : ℝ))) *
                    (Real.pi * (m : ℝ)) ^ 2 * (K_cut / (L : ℝ)) ^ 2 +
                 (h + 1 + 2 * (M.dim : ℝ) * H_sc) * ((K_cut + 1) / (L : ℝ)) ^ 4) := by
  obtain ⟨b₀, hb₀, hward_spec⟩ := modeJointCurrent_ward_sum_le_of_liu_6_5 M hM hLiu
  obtain ⟨C_2, hC2_pos, hpure⟩ := pure_noise_anchor_L2_le M hM hLiu
  refine ⟨b₀, hb₀, fun b hb => ?_⟩
  obtain ⟨C_W, B0_W, hCW, hB0W, hward⟩ := hward_spec b hb
  refine ⟨C_W, B0_W, C_2, hCW, hB0W, hC2_pos,
    fun B0 hB0 β hβ R L hR hL C h hh1 hhB hH hRL hLbig hlogh h8m h2MK
      T hskew horth hexp hspan hclosed isG_i isG_j col_i col_j hcol_i_span hcol_j_span
      C_i C_j hCi hCj hCi_bd hCj_bd => ?_⟩
  intro uCont vCont u_i v_j F_anc BuF_anc H_sc
  let S : ℕ := R * L
  let M_cut := (max B0 (1 + β * (M.repDim : ℝ))) ^ b
  let K_cut := (L : ℝ) / (max B0 (1 + β * (M.repDim : ℝ))) ^ (4 * b)
  let m := Nat.ceil ((max B0 (1 + β * (M.repDim : ℝ))) ^ 4)
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hB16 : 16 ≤ max B0 (1 + β * (M.repDim : ℝ)) := le_trans hB0W (le_trans hB0 (le_max_left _ _))
  have hM_pos : 0 < M_cut := by dsimp only [M_cut]; positivity
  have hK_nn : 0 ≤ K_cut := by dsimp only [K_cut]; positivity
  have hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut := by linarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) m]
  have hM_2pi : 2 * Real.pi ≤ M_cut := by
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (by positivity)))
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    nlinarith [Real.pi_pos]
  have hM_8pi : 8 * Real.pi ≤ M_cut := by
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (by positivity)))
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    nlinarith [Real.pi_pos]
  have hward_bd := hward B0 hB0 β hβ R L hR hL C h hh1 hhB hH hRL hLbig hlogh T hskew horth hexp
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  -- Define the 3 pieces for each `(i, j)` pair:
  -- `J_tot = J_main + J_edge + J_anc` where `(a + b + c)² ≤ 3 a² + 3 b² + 3 c²`!
  let δ : ℝ := (2 * (S : ℝ))⁻¹
  let dSv_sc : OrderedModeIdx M M_cut K_cut → Fin 2 → ℝ → ℝ → ℝ := fun j μ z₁ z₂ =>
    if μ = 0 then (S : ℝ) * (normPhysModeScalar m isG_j j (z₁ + δ) z₂ - normPhysModeScalar m isG_j j (z₁ - δ) z₂)
    else (S : ℝ) * (normPhysModeScalar m isG_j j z₁ (z₂ + δ) - normPhysModeScalar m isG_j j z₁ (z₂ - δ))
  let X_ij : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun i j => matAd (col_j j) (col_i i)
  have hX_span : ∀ i j, X_ij i j ∈ Submodule.span ℝ (Set.range T) := fun i j =>
    matAd_mem_span_of_closed T hclosed (hcol_j_span j) (hcol_i_span i)
  have hX_frob : ∀ i j, frobNormSq (X_ij i j) ≤ 4 * C_i ^ 2 * C_j ^ 2 := fun i j => by
    have h1 := sqrt_frobNormSq_matAd_le (col_j j) (col_i i)
    have hi : Real.sqrt (frobNormSq (col_i i)) ≤ C_i := (Real.sqrt_le_sqrt (hCi_bd i)).trans_eq (Real.sqrt_sq hCi)
    have hj : Real.sqrt (frobNormSq (col_j j)) ≤ C_j := (Real.sqrt_le_sqrt (hCj_bd j)).trans_eq (Real.sqrt_sq hCj)
    have hrt : Real.sqrt (frobNormSq (X_ij i j)) ≤ 2 * C_i * C_j := by
      have hm := mul_le_mul hj hi (Real.sqrt_nonneg _) hCj; linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
    rw [Real.sq_sqrt (frobNormSq_nonneg _)] at hsq; linarith [show (2 * C_i * C_j) ^ 2 = 4 * C_i ^ 2 * C_j ^ 2 by ring]
  let midSc : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → Fin 2 → ℝ → ℝ → ℝ := fun i j μ z₁ z₂ =>
    let k := i.2.2.1
    let ak := Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) / (S : ℝ)
    let φi : ℝ → ℝ := fun t => if isG_i then modePhaseG i.2.1 t else modePhaseF i.2.1 t
    Real.sqrt 2 * cutoffChiReal m z₁ z₂ * Real.cos ak *
      φi (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂)) * dSv_sc j μ z₁ z₂
  let M_field1 : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut →
      LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun i j p =>
    ((midSc i j 0 (((p.1 : ℝ) + 1 / 2) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • X_ij i j
  let M_field2 : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut →
      LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun i j p =>
    ((midSc i j 1 ((p.1 : ℝ) / (S : ℝ)) (((p.2 : ℝ) + 1 / 2) / (S : ℝ)) : ℝ) : ℂ) • X_ij i j
  let M_anc : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut →
      Fin L × Fin L → Fin 2 × Fin M.dim → ℝ := fun i j c idx =>
    midSc i j idx.1 ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ)) * frobInner (T idx.2) (X_ij i j)
  let R_field1 : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut →
      LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun i j p =>
    ((orderedModeFreq i : ℝ) : ℂ) • (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).1 p -
      M_field1 i j p
  let R_field2 : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut →
      LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun i j p =>
    ((orderedModeFreq i : ℝ) : ℂ) • (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).2 p -
      M_field2 i j p
  let δ_anc : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut →
      Fin L × Fin L → Fin 2 × Fin M.dim → ℝ := fun i j c idx =>
    orderedModeFreq i * BuF_anc i j c idx - M_anc i j c idx
  -- Exact pointwise 3-way decomposition of `p * J(B, BuF)`!
  have h3_split : ∀ i j ω,
      (orderedModeFreq i * jointCurrentOfField M C h T
          (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).1
          (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).2
          (BuF_anc i j) ω) ^ 2 ≤
      3 * (jointCurrentOfField M C h T (M_field1 i j) (M_field2 i j) (M_anc i j) ω) ^ 2 +
      3 * (jointCurrentOfField M C h T (R_field1 i j) (R_field2 i j) (fun _ _ => 0) ω) ^ 2 +
      3 * (jointCurrentOfField M C h T (fun _ => 0) (fun _ => 0) (δ_anc i j) ω) ^ 2 := fun i j ω => by
    have heq : orderedModeFreq i * jointCurrentOfField M C h T
          (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).1
          (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).2
          (BuF_anc i j) ω =
        jointCurrentOfField M C h T (M_field1 i j) (M_field2 i j) (M_anc i j) ω +
        jointCurrentOfField M C h T (R_field1 i j) (R_field2 i j) (fun _ _ => 0) ω +
        jointCurrentOfField M C h T (fun _ => 0) (fun _ => 0) (δ_anc i j) ω := by
      rw [← jointCurrentOfField_smul, ← jointCurrentOfField_add, ← jointCurrentOfField_add]
      congr 1
      · funext p; dsimp only [R_field1]; rw [add_zero, add_sub_cancel]
      · funext p; dsimp only [R_field2]; rw [add_zero, add_sub_cancel]
      · funext c idx; dsimp only [δ_anc]; ring
    rw [heq]
    set a := jointCurrentOfField M C h T (M_field1 i j) (M_field2 i j) (M_anc i j) ω
    set b' := jointCurrentOfField M C h T (R_field1 i j) (R_field2 i j) (fun _ _ => 0) ω
    set c' := jointCurrentOfField M C h T (fun _ => 0) (fun _ => 0) (δ_anc i j) ω
    nlinarith [sq_nonneg (a - b'), sq_nonneg (b' - c'), sq_nonneg (c' - a)]
  have hcur_int : ∀ (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
      (FA : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ),
      Integrable (fun ω => (jointCurrentOfField M C h T F₁ F₂ FA ω) ^ 2) (jointCellMeasure M C) := fun F₁ F₂ FA =>
    (jointSmoothPoly_memLp_two M hR hL C (jointSmoothPoly_jointCurrentOfField M hM hβ (by linarith only [hh1]) hR C T hskew horth hexp hH F₁ F₂ FA)).integrable_sq
  have h3_int : ∀ i j,
      (∫ ω, (orderedModeFreq i * jointCurrentOfField M C h T
          (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).1
          (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).2
          (BuF_anc i j) ω) ^ 2 ∂(jointCellMeasure M C)) ≤
      3 * (∫ ω, (jointCurrentOfField M C h T (M_field1 i j) (M_field2 i j) (M_anc i j) ω) ^ 2 ∂(jointCellMeasure M C)) +
      3 * (∫ ω, (jointCurrentOfField M C h T (R_field1 i j) (R_field2 i j) (fun _ _ => 0) ω) ^ 2 ∂(jointCellMeasure M C)) +
      3 * (∫ ω, (jointCurrentOfField M C h T (fun _ => 0) (fun _ => 0) (δ_anc i j) ω) ^ 2 ∂(jointCellMeasure M C)) := fun i j => by
    have hL_int : Integrable (fun ω => (orderedModeFreq i * jointCurrentOfField M C h T
          (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).1
          (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).2
          (BuF_anc i j) ω) ^ 2) (jointCellMeasure M C) := by
      simp_rw [mul_pow]; exact (hcur_int _ _ _).const_mul _
    have hR1 := (hcur_int (M_field1 i j) (M_field2 i j) (M_anc i j)).const_mul 3
    have hR2 := (hcur_int (R_field1 i j) (R_field2 i j) (fun _ _ => 0)).const_mul 3
    have hR3 := (hcur_int (fun _ => 0) (fun _ => 0) (δ_anc i j)).const_mul 3
    have hadd1 := integral_add (hR1.add hR2) hR3
    have hadd2 := integral_add hR1 hR2
    dsimp only [Pi.add_apply] at hadd1 hadd2
    calc _ ≤ ∫ ω, (3 * (jointCurrentOfField M C h T (M_field1 i j) (M_field2 i j) (M_anc i j) ω) ^ 2 +
                3 * (jointCurrentOfField M C h T (R_field1 i j) (R_field2 i j) (fun _ _ => 0) ω) ^ 2 +
                3 * (jointCurrentOfField M C h T (fun _ => 0) (fun _ => 0) (δ_anc i j) ω) ^ 2) ∂(jointCellMeasure M C) :=
          integral_mono hL_int ((hR1.add hR2).add hR3) (h3_split i j)
      _ = _ := by
          rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul]
  let S_ord := (Finset.univ : Finset (OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut)).filter
    (fun p => orderedModeFreq p.2 ≤ orderedModeFreq p.1)
  -- PART 1: Main term `∑_{p ∈ S_ord} (p³ q)⁻¹ ∫ J(M, M_anc)²` via `modeJointCurrent_ward_sum_le_of_liu_6_5`!
  have hPart1 :
      (∑ p ∈ S_ord, (orderedModeFreq p.1 ^ 3 * orderedModeFreq p.2)⁻¹ *
        ∫ ω, (jointCurrentOfField M C h T (M_field1 p.1 p.2) (M_field2 p.1 p.2) (M_anc p.1 p.2) ω) ^ 2 ∂(jointCellMeasure M C)) ≤
      2 * 10 ^ 10 * (M.dim : ℝ) ^ 2 * C_i ^ 2 * C_j ^ 2 * (C_W * (h + 1) * (h + 2 + Real.log (L : ℝ))) := by
    let Jmode : ℤ × ℤ → Bool → Fin 2 → Fin M.dim →
        (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ := fun n isSin μ a =>
      let ph : ℝ → ℝ := if isSin then Real.sin else Real.cos
      jointCurrentOfField M C h T (modeMidField S m n ph (T a) μ).1 (modeMidField S m n ph (T a) μ).2
        (modeAnchorCoords M L m n ph μ a)
    let W_n : ℤ × ℤ → ℝ := fun n =>
      ∑ a : Fin M.dim, ∑ μ : Fin 2,
        ((∫ ω, (Jmode n false μ a ω) ^ 2 ∂(jointCellMeasure M C)) +
         (∫ ω, (Jmode n true μ a ω) ^ 2 ∂(jointCellMeasure M C)))
    have hWn_nn : ∀ n, 0 ≤ W_n n := fun n =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    obtain ⟨c2, hc2_rep, hc2_l1⟩ := cutoffChiReal_fourier_2d m
    have hc2_l1' : ∑ r ∈ cutoffBox2 m, |c2 r| ≤ 16 := hc2_l1
    have hpair_M : ∀ p ∈ S_ord,
        (∫ ω, (jointCurrentOfField M C h T (M_field1 p.1 p.2) (M_field2 p.1 p.2) (M_anc p.1 p.2) ω) ^ 2 ∂(jointCellMeasure M C)) ≤
        512 * C_i ^ 2 * C_j ^ 2 *
          (∑ r ∈ cutoffBox2 m, |c2 r| *
            (W_n (p.1.2.2.1.1 + p.2.2.2.1.1 + r.1, p.1.2.2.1.2 + p.2.2.2.1.2 + r.2) +
             W_n (p.1.2.2.1.1 - p.2.2.2.1.1 - r.1, p.1.2.2.1.2 - p.2.2.2.1.2 - r.2) +
             W_n (p.1.2.2.1.1 + p.2.2.2.1.1 - r.1, p.1.2.2.1.2 + p.2.2.2.1.2 - r.2) +
             W_n (p.1.2.2.1.1 - p.2.2.2.1.1 + r.1, p.1.2.2.1.2 - p.2.2.2.1.2 + r.2))) := fun ⟨i, j⟩ _ =>
      bracketpair_pair_M_le_bp29 M hM hβ (by linarith only [hh1]) hR hL C T hskew horth hexp hH
        hM_pos hMm c2 hc2_rep hc2_l1' isG_i isG_j i j (X_ij i j) (hX_span i j) C_i C_j (hX_frob i j)
    -- Now sum `hpair_M` over `S_ord` using `carrier_weight_sum_le` and `hward_bd`!
    have hcarrier_single : ∀ (r : ℤ × ℤ), r ∈ cutoffBox2 m → ∀ (s : Fin 4),
        (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut,
          if freq2PiNorm l ≤ freq2PiNorm k then
            (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ *
              W_n (match s with
                   | ⟨0, _⟩ => (k.1 + l.1 + r.1, k.2 + l.2 + r.2)
                   | ⟨1, _⟩ => (k.1 - l.1 - r.1, k.2 - l.2 - r.2)
                   | ⟨2, _⟩ => (k.1 + l.1 - r.1, k.2 + l.2 - r.2)
                   | ⟨3, _⟩ => (k.1 - l.1 + r.1, k.2 - l.2 + r.2))
          else 0) ≤
        80000 * (C_W * (h + 1) * (h + 2 + Real.log (L : ℝ))) := by
      intro r hr s
      let car : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun k l =>
        match s with
        | ⟨0, _⟩ => (k.1 + l.1 + r.1, k.2 + l.2 + r.2)
        | ⟨1, _⟩ => (k.1 - l.1 - r.1, k.2 - l.2 - r.2)
        | ⟨2, _⟩ => (k.1 + l.1 - r.1, k.2 + l.2 - r.2)
        | ⟨3, _⟩ => (k.1 - l.1 + r.1, k.2 - l.2 + r.2)
      have hr_norm : norm2Pi r ≤ M_cut := by
        rcases Finset.mem_product.mp hr with ⟨hr1, hr2⟩
        rcases Finset.mem_Icc.mp hr1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp hr2 with ⟨_, _⟩
        have h1 : |(r.1 : ℝ)| ≤ 2 * (m : ℝ) := by rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
        have h2 : |(r.2 : ℝ)| ≤ 2 * (m : ℝ) := by rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
        have hsq : (r.1 : ℝ) ^ 2 + (r.2 : ℝ) ^ 2 ≤ (4 * (m : ℝ)) ^ 2 := by
          have hs1 : (r.1 : ℝ) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          have hs2 : (r.2 : ℝ) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
          nlinarith only [hs1, hs2]
        unfold norm2Pi
        have hrt : Real.sqrt ((r.1 : ℝ) ^ 2 + (r.2 : ℝ) ^ 2) ≤ 4 * (m : ℝ) :=
          (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
        nlinarith only [Real.pi_pos, h8m, hrt]
      have htri_2d : ∀ a b : ℤ × ℤ, norm2Pi (a.1 + b.1, a.2 + b.2) ≤ norm2Pi a + norm2Pi b := norm2Pi_add_le_bp29
      have hnorm_neg : ∀ a : ℤ × ℤ, norm2Pi (-a.1, -a.2) = norm2Pi a := fun a => by
        unfold norm2Pi; push_cast; rw [neg_sq, neg_sq]
      have hcar_mem : ∀ k ∈ halfAnnulusInt M_cut K_cut, ∀ l ∈ halfAnnulusInt M_cut K_cut,
          car k l ∈ intFreqDisk2Pi (4 * K_cut) := fun k hk l hl => by
        have hk_le : norm2Pi k ≤ K_cut := by rw [← freq2PiNorm_eq_norm2Pi]; exact mem_halfAnnulusInt_le_K hK_nn hk
        have hl_le : norm2Pi l ≤ K_cut := by rw [← freq2PiNorm_eq_norm2Pi]; exact mem_halfAnnulusInt_le_K hK_nn hl
        refine mem_intFreqDisk2Pi_of_norm2Pi_le (by positivity) ?_
        have hle3 : norm2Pi (car k l) ≤ norm2Pi k + norm2Pi l + norm2Pi r := by
          fin_cases s <;> dsimp only [car]
          · exact (htri_2d (k.1 + l.1, k.2 + l.2) r).trans (add_le_add (htri_2d k l) le_rfl)
          · have h1 := (htri_2d (k.1 + (-l.1), k.2 + (-l.2)) (-r.1, -r.2)).trans
              (add_le_add (htri_2d k (-l.1, -l.2)) le_rfl)
            rw [hnorm_neg l, hnorm_neg r] at h1
            simpa only [← sub_eq_add_neg] using h1
          · have h1 := (htri_2d (k.1 + l.1, k.2 + l.2) (-r.1, -r.2)).trans
              (add_le_add (htri_2d k l) le_rfl)
            rw [hnorm_neg r] at h1
            simpa only [← sub_eq_add_neg] using h1
          · have h1 := (htri_2d (k.1 + (-l.1), k.2 + (-l.2)) r).trans
              (add_le_add (htri_2d k (-l.1, -l.2)) le_rfl)
            rw [hnorm_neg l] at h1
            simpa only [← sub_eq_add_neg] using h1
        linarith
      -- Rewrite as sum over `n ∈ intFreqDisk2Pi (4 * K_cut)`!
      have hgroup :
          (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut,
            if freq2PiNorm l ≤ freq2PiNorm k then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ * W_n (car k l) else 0) =
          ∑ n ∈ intFreqDisk2Pi (4 * K_cut), W_n n *
            (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut,
              if freq2PiNorm l ≤ freq2PiNorm k ∧ car k l = n then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) := by
        have h1 : ∀ k ∈ halfAnnulusInt M_cut K_cut, ∀ l ∈ halfAnnulusInt M_cut K_cut,
            (if freq2PiNorm l ≤ freq2PiNorm k then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ * W_n (car k l) else 0) =
            ∑ n ∈ intFreqDisk2Pi (4 * K_cut), W_n n *
              (if freq2PiNorm l ≤ freq2PiNorm k ∧ car k l = n then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) := fun k hk l hl => by
          rw [Finset.sum_eq_single (car k l)]
          · by_cases hle : freq2PiNorm l ≤ freq2PiNorm k <;> simp [hle, mul_comm]
          · intro n _ hn; simp [Ne.symm hn]
          · intro h; exact absurd (hcar_mem k hk l hl) h
        rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => h1 k hk l hl]
        conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp_rw [← Finset.mul_sum]
      rw [hgroup]
      have hcoef_n : ∀ n ∈ intFreqDisk2Pi (4 * K_cut),
          (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut,
            if freq2PiNorm l ≤ freq2PiNorm k ∧ car k l = n then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) ≤
          80000 * (M_cut + norm2Pi n)⁻¹ ^ 2 := fun n _ => by
        let n₀ : ℤ × ℤ := match s with
          | ⟨0, _⟩ => (n.1 - r.1, n.2 - r.2)
          | ⟨1, _⟩ => (n.1 + r.1, n.2 + r.2)
          | ⟨2, _⟩ => (n.1 + r.1, n.2 + r.2)
          | ⟨3, _⟩ => (n.1 - r.1, n.2 - r.2)
        have hsub_n0 : ∀ k l : ℤ × ℤ, car k l = n →
            (k.1 + l.1, k.2 + l.2) = n₀ ∨ (k.1 - l.1, k.2 - l.2) = n₀ ∨
            (-k.1 + l.1, -k.2 + l.2) = n₀ ∨ (-k.1 - l.1, -k.2 - l.2) = n₀ := fun k l heq => by
          fin_cases s <;> dsimp only [car, n₀] at heq ⊢
          · left; exact Prod.ext (by have := congrArg Prod.fst heq; dsimp only at this; omega)
              (by have := congrArg Prod.snd heq; dsimp only at this; omega)
          · right; left; exact Prod.ext (by have := congrArg Prod.fst heq; dsimp only at this; omega)
              (by have := congrArg Prod.snd heq; dsimp only at this; omega)
          · left; exact Prod.ext (by have := congrArg Prod.fst heq; dsimp only at this; omega)
              (by have := congrArg Prod.snd heq; dsimp only at this; omega)
          · right; left; exact Prod.ext (by have := congrArg Prod.fst heq; dsimp only at this; omega)
              (by have := congrArg Prod.snd heq; dsimp only at this; omega)
        have hle_c := carrier_weight_sum_le hM_8pi hK_nn n₀
        have hle_sum : (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut,
              if freq2PiNorm l ≤ freq2PiNorm k ∧ car k l = n then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) ≤
            20000 / (M_cut + norm2Pi n₀) ^ 2 :=
          (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => by
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd ⟨h1.1, hsub_n0 k l h1.2⟩ h2
            · unfold freq2PiNorm freq2PiNormSq freqNormSq; positivity
            · exact le_rfl).trans hle_c
        have hn_le : M_cut + norm2Pi n ≤ 2 * (M_cut + norm2Pi n₀) := by
          have hdn : norm2Pi n ≤ norm2Pi n₀ + norm2Pi r := by
            fin_cases s <;> dsimp only [n₀]
            · have h1 := htri_2d (n.1 - r.1, n.2 - r.2) r
              simpa only [sub_add_cancel] using h1
            · have h1 := htri_2d (n.1 + r.1, n.2 + r.2) (-r.1, -r.2)
              rw [hnorm_neg r] at h1; simpa only [add_neg_cancel_right] using h1
            · have h1 := htri_2d (n.1 + r.1, n.2 + r.2) (-r.1, -r.2)
              rw [hnorm_neg r] at h1; simpa only [add_neg_cancel_right] using h1
            · have h1 := htri_2d (n.1 - r.1, n.2 - r.2) r
              simpa only [sub_add_cancel] using h1
          have hn0_nn : 0 ≤ norm2Pi n₀ := by unfold norm2Pi; positivity
          linarith only [hdn, hr_norm, hn0_nn]
        have hMn0_pos : 0 < M_cut + norm2Pi n₀ := by unfold norm2Pi; positivity
        have hMn_pos : 0 < M_cut + norm2Pi n := by unfold norm2Pi; positivity
        have hsq_inv : 20000 / (M_cut + norm2Pi n₀) ^ 2 ≤ 80000 * (M_cut + norm2Pi n)⁻¹ ^ 2 := by
          rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos hMn0_pos) (sq_pos_of_pos hMn_pos)]
          have hsq := pow_le_pow_left₀ hMn_pos.le hn_le 2
          linarith only [hsq, show (2 * (M_cut + norm2Pi n₀)) ^ 2 = 4 * (M_cut + norm2Pi n₀) ^ 2 by ring]
        exact hle_sum.trans hsq_inv
      calc ∑ n ∈ intFreqDisk2Pi (4 * K_cut), W_n n * _
          ≤ ∑ n ∈ intFreqDisk2Pi (4 * K_cut), W_n n * (80000 * (M_cut + norm2Pi n)⁻¹ ^ 2) :=
            Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hcoef_n n hn) (hWn_nn n)
        _ = 80000 * ∑ n ∈ intFreqDisk2Pi (4 * K_cut), (M_cut + norm2Pi n)⁻¹ ^ 2 * W_n n := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
        _ ≤ 80000 * (C_W * (h + 1) * (h + 2 + Real.log (L : ℝ))) :=
            mul_le_mul_of_nonneg_left hward_bd (by norm_num)
    -- Combine `hpair_M` + `hcarrier_single` over all `p ∈ S_ord`!
    have hSord_rew : ∀ (g : ℤ × ℤ → ℤ × ℤ → ℝ),
        (∑ p ∈ S_ord, if orderedModeFreq p.2 ≤ orderedModeFreq p.1 then g p.1.2.2.1 p.2.2.2.1 else 0) =
        4 * (M.dim : ℝ) ^ 2 * ∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut,
          if freq2PiNorm l ≤ freq2PiNorm k then g k l else 0 := fun g => by
      dsimp only [S_ord]; rw [Finset.sum_filter]
      have hid : ∀ p : OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut,
          (if orderedModeFreq p.2 ≤ orderedModeFreq p.1 then
            (if orderedModeFreq p.2 ≤ orderedModeFreq p.1 then g p.1.2.2.1 p.2.2.2.1 else 0) else 0) =
          if freq2PiNorm p.2.2.2.1 ≤ freq2PiNorm p.1.2.2.1 then g p.1.2.2.1 p.2.2.2.1 else 0 := fun p => by
        unfold orderedModeFreq; split_ifs <;> rfl
      simp_rw [hid]
      rw [Fintype.sum_prod_type]
      have hin1 : ∀ i : OrderedModeIdx M M_cut K_cut,
          (∑ j : OrderedModeIdx M M_cut K_cut, if freq2PiNorm j.2.2.1 ≤ freq2PiNorm i.2.2.1 then g i.2.2.1 j.2.2.1 else 0) =
          (2 * (M.dim : ℝ)) * ∑ l ∈ halfAnnulusInt M_cut K_cut, if freq2PiNorm l ≤ freq2PiNorm i.2.2.1 then g i.2.2.1 l else 0 := fun i => by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
        rw [Finset.sum_coe_sort (halfAnnulusInt M_cut K_cut) (fun l => if freq2PiNorm l ≤ freq2PiNorm i.2.2.1 then g i.2.2.1 l else 0)]
        ring
      simp_rw [hin1, ← Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      rw [Finset.sum_coe_sort (halfAnnulusInt M_cut K_cut) (fun k => ∑ l ∈ halfAnnulusInt M_cut K_cut, if freq2PiNorm l ≤ freq2PiNorm k then g k l else 0)]
      ring
    have h1 : (∑ p ∈ S_ord, (orderedModeFreq p.1 ^ 3 * orderedModeFreq p.2)⁻¹ *
          ∫ ω, (jointCurrentOfField M C h T (M_field1 p.1 p.2) (M_field2 p.1 p.2) (M_anc p.1 p.2) ω) ^ 2 ∂(jointCellMeasure M C)) ≤
        512 * C_i ^ 2 * C_j ^ 2 * (4 * (M.dim : ℝ) ^ 2) *
          (∑ r ∈ cutoffBox2 m, |c2 r| * ∑ s : Fin 4,
            ∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut,
              if freq2PiNorm l ≤ freq2PiNorm k then
                (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ *
                  W_n (match s with
                       | ⟨0, _⟩ => (k.1 + l.1 + r.1, k.2 + l.2 + r.2)
                       | ⟨1, _⟩ => (k.1 - l.1 - r.1, k.2 - l.2 - r.2)
                       | ⟨2, _⟩ => (k.1 + l.1 - r.1, k.2 + l.2 - r.2)
                       | ⟨3, _⟩ => (k.1 - l.1 + r.1, k.2 - l.2 + r.2))
              else 0) := by
      calc _ ≤ ∑ p ∈ S_ord, (orderedModeFreq p.1 ^ 3 * orderedModeFreq p.2)⁻¹ *
                (512 * C_i ^ 2 * C_j ^ 2 * ∑ r ∈ cutoffBox2 m, |c2 r| *
                  (W_n (p.1.2.2.1.1 + p.2.2.2.1.1 + r.1, p.1.2.2.1.2 + p.2.2.2.1.2 + r.2) +
                   W_n (p.1.2.2.1.1 - p.2.2.2.1.1 - r.1, p.1.2.2.1.2 - p.2.2.2.1.2 - r.2) +
                   W_n (p.1.2.2.1.1 + p.2.2.2.1.1 - r.1, p.1.2.2.1.2 + p.2.2.2.1.2 - r.2) +
                   W_n (p.1.2.2.1.1 - p.2.2.2.1.1 + r.1, p.1.2.2.1.2 - p.2.2.2.1.2 + r.2))) :=
              Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hpair_M p hp)
                (by unfold orderedModeFreq freq2PiNorm freq2PiNormSq freqNormSq; positivity)
        _ = 512 * C_i ^ 2 * C_j ^ 2 * ∑ p ∈ S_ord,
              (if orderedModeFreq p.2 ≤ orderedModeFreq p.1 then
                (freq2PiNorm p.1.2.2.1 ^ 3 * freq2PiNorm p.2.2.2.1)⁻¹ *
                  ∑ r ∈ cutoffBox2 m, |c2 r| * ∑ s : Fin 4,
                    W_n (match s with
                         | ⟨0, _⟩ => (p.1.2.2.1.1 + p.2.2.2.1.1 + r.1, p.1.2.2.1.2 + p.2.2.2.1.2 + r.2)
                         | ⟨1, _⟩ => (p.1.2.2.1.1 - p.2.2.2.1.1 - r.1, p.1.2.2.1.2 - p.2.2.2.1.2 - r.2)
                         | ⟨2, _⟩ => (p.1.2.2.1.1 + p.2.2.2.1.1 - r.1, p.1.2.2.1.2 + p.2.2.2.1.2 - r.2)
                         | ⟨3, _⟩ => (p.1.2.2.1.1 - p.2.2.2.1.1 + r.1, p.1.2.2.1.2 - p.2.2.2.1.2 + r.2))
               else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp => ?_
              have hle : orderedModeFreq p.2 ≤ orderedModeFreq p.1 := (Finset.mem_filter.mp hp).2
              rw [ite_eq_left hle]
              simp only [Fin.sum_univ_four, orderedModeFreq]; ring
        _ = _ := by
              rw [hSord_rew (fun k l => (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ * ∑ r ∈ cutoffBox2 m, |c2 r| * ∑ s : Fin 4,
                W_n (match s with
                     | ⟨0, _⟩ => (k.1 + l.1 + r.1, k.2 + l.2 + r.2)
                     | ⟨1, _⟩ => (k.1 - l.1 - r.1, k.2 - l.2 - r.2)
                     | ⟨2, _⟩ => (k.1 + l.1 - r.1, k.2 + l.2 - r.2)
                     | ⟨3, _⟩ => (k.1 - l.1 + r.1, k.2 - l.2 + r.2)))]
              have hswap : (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut,
                    if freq2PiNorm l ≤ freq2PiNorm k then
                      (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ * ∑ r ∈ cutoffBox2 m, |c2 r| * ∑ s : Fin 4,
                        W_n (match s with
                             | ⟨0, _⟩ => (k.1 + l.1 + r.1, k.2 + l.2 + r.2)
                             | ⟨1, _⟩ => (k.1 - l.1 - r.1, k.2 - l.2 - r.2)
                             | ⟨2, _⟩ => (k.1 + l.1 - r.1, k.2 + l.2 - r.2)
                             | ⟨3, _⟩ => (k.1 - l.1 + r.1, k.2 - l.2 + r.2))
                    else 0) =
                  ∑ r ∈ cutoffBox2 m, |c2 r| * ∑ s : Fin 4,
                    ∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut,
                      if freq2PiNorm l ≤ freq2PiNorm k then
                        (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ *
                          W_n (match s with
                               | ⟨0, _⟩ => (k.1 + l.1 + r.1, k.2 + l.2 + r.2)
                               | ⟨1, _⟩ => (k.1 - l.1 - r.1, k.2 - l.2 - r.2)
                               | ⟨2, _⟩ => (k.1 + l.1 - r.1, k.2 + l.2 - r.2)
                               | ⟨3, _⟩ => (k.1 - l.1 + r.1, k.2 - l.2 + r.2))
                      else 0 := by
                have hin : ∀ k l, (if freq2PiNorm l ≤ freq2PiNorm k then
                      (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ * ∑ r ∈ cutoffBox2 m, |c2 r| * ∑ s : Fin 4,
                        W_n (match s with
                             | ⟨0, _⟩ => (k.1 + l.1 + r.1, k.2 + l.2 + r.2)
                             | ⟨1, _⟩ => (k.1 - l.1 - r.1, k.2 - l.2 - r.2)
                             | ⟨2, _⟩ => (k.1 + l.1 - r.1, k.2 + l.2 - r.2)
                             | ⟨3, _⟩ => (k.1 - l.1 + r.1, k.2 - l.2 + r.2))
                    else 0) = ∑ r ∈ cutoffBox2 m, |c2 r| * ∑ s : Fin 4,
                      if freq2PiNorm l ≤ freq2PiNorm k then
                        (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ *
                          W_n (match s with
                               | ⟨0, _⟩ => (k.1 + l.1 + r.1, k.2 + l.2 + r.2)
                               | ⟨1, _⟩ => (k.1 - l.1 - r.1, k.2 - l.2 - r.2)
                               | ⟨2, _⟩ => (k.1 + l.1 - r.1, k.2 + l.2 - r.2)
                               | ⟨3, _⟩ => (k.1 - l.1 + r.1, k.2 - l.2 + r.2))
                      else 0 := fun k l => by
                  by_cases hle : freq2PiNorm l ≤ freq2PiNorm k
                  · simp only [hle, ↓reduceIte, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun r _ => ?_
                    refine Finset.sum_congr rfl fun s _ => by ring
                  · simp [hle]
                simp_rw [hin]
                conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
                simp_rw [← Finset.mul_sum]; congr 1
                conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
              rw [hswap]; ring
    have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
    have hW_nn : 0 ≤ C_W * (h + 1) * (h + 2 + Real.log (L : ℝ)) := by positivity
    calc _ ≤ 512 * C_i ^ 2 * C_j ^ 2 * (4 * (M.dim : ℝ) ^ 2) *
              (∑ r ∈ cutoffBox2 m, |c2 r| * ∑ _s : Fin 4, (80000 * (C_W * (h + 1) * (h + 2 + Real.log (L : ℝ))))) :=
          h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hcarrier_single r hr s) (abs_nonneg _)) (by positivity))
      _ = 512 * C_i ^ 2 * C_j ^ 2 * (4 * (M.dim : ℝ) ^ 2) * ((∑ r ∈ cutoffBox2 m, |c2 r|) *
            (320000 * (C_W * (h + 1) * (h + 2 + Real.log (L : ℝ))))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]; ring
      _ ≤ 512 * C_i ^ 2 * C_j ^ 2 * (4 * (M.dim : ℝ) ^ 2) * (16 * (320000 * (C_W * (h + 1) * (h + 2 + Real.log (L : ℝ))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc2_l1' (by positivity)) (by positivity)
      _ ≤ 2 * 10 ^ 10 * (M.dim : ℝ) ^ 2 * C_i ^ 2 * C_j ^ 2 * (C_W * (h + 1) * (h + 2 + Real.log (L : ℝ))) := by
          have hnn : 0 ≤ (M.dim : ℝ) ^ 2 * C_i ^ 2 * C_j ^ 2 * (C_W * (h + 1) * (h + 2 + Real.log (L : ℝ))) := by positivity
          linarith only [hnn]
  -- PART 2: Edge-field remainder `J(R_field1, R_field2, 0)` via `bracketpair_part2_le_bp29`!
  have hPart2 :
      (∑ p ∈ S_ord, (orderedModeFreq p.1 ^ 3 * orderedModeFreq p.2)⁻¹ *
        ∫ ω, (jointCurrentOfField M C h T (R_field1 p.1 p.2) (R_field2 p.1 p.2) (fun _ _ => 0) ω) ^ 2 ∂(jointCellMeasure M C)) ≤
      10 ^ 10 * (M.dim : ℝ) ^ 2 * C_i ^ 2 * C_j ^ 2 *
        ((8 * β * Real.sqrt (M.repDim : ℝ)) ^ 2 + (h + 1 + β + 8 * β ^ 2 * (M.repDim : ℝ))) *
          (Real.pi * (m : ℝ)) ^ 2 * (K_cut / (L : ℝ)) ^ 2 :=
    bracketpair_part2_le_bp29 M hM (m := m) hβ hh1 hR hL C T hskew horth hexp hH hM_pos hK_nn hMm
      isG_i isG_j col_i col_j C_i C_j hCi hCj hX_frob
  -- PART 3: Pure-noise anchor remainder `J(0, 0, δ_anc)` via `bracketpair_part3_le_bp29`!
  have hPart3 :
      (∑ p ∈ S_ord, (orderedModeFreq p.1 ^ 3 * orderedModeFreq p.2)⁻¹ *
        ∫ ω, (jointCurrentOfField M C h T (fun _ => 0) (fun _ => 0) (δ_anc p.1 p.2) ω) ^ 2 ∂(jointCellMeasure M C)) ≤
      10 ^ 8 * (M.dim : ℝ) ^ 2 * C_i ^ 2 * C_j ^ 2 * (h + 1 + 2 * (M.dim : ℝ) * H_sc) * ((K_cut + 1) / (L : ℝ)) ^ 4 :=
    bracketpair_part3_le_bp29 M (m := m) hβ hh1 hR hL C T hskew horth hM_pos hK_nn hMm hC2_pos
      isG_i isG_j col_i col_j hcol_j_span hX_span C_i C_j hCi hCj hX_frob
      (hpure β h hβ (by linarith only [hh1]) R L hR hL C T hskew horth hexp hspan hclosed hH)
  -- Combine Parts 1, 2, 3 via `h3_int`!
  have hsum3 :
      (∑ p ∈ S_ord, (orderedModeFreq p.1 ^ 3 * orderedModeFreq p.2)⁻¹ *
        ∫ ω, (orderedModeFreq p.1 * jointCurrentOfField M C h T
          (endpointAvgBracketField (u_i p.1) (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2).1
          (endpointAvgBracketField (u_i p.1) (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2).2
          (BuF_anc p.1 p.2) ω) ^ 2 ∂(jointCellMeasure M C)) ≤
      3 * (∑ p ∈ S_ord, (orderedModeFreq p.1 ^ 3 * orderedModeFreq p.2)⁻¹ *
        ∫ ω, (jointCurrentOfField M C h T (M_field1 p.1 p.2) (M_field2 p.1 p.2) (M_anc p.1 p.2) ω) ^ 2 ∂(jointCellMeasure M C)) +
      3 * (∑ p ∈ S_ord, (orderedModeFreq p.1 ^ 3 * orderedModeFreq p.2)⁻¹ *
        ∫ ω, (jointCurrentOfField M C h T (R_field1 p.1 p.2) (R_field2 p.1 p.2) (fun _ _ => 0) ω) ^ 2 ∂(jointCellMeasure M C)) +
      3 * (∑ p ∈ S_ord, (orderedModeFreq p.1 ^ 3 * orderedModeFreq p.2)⁻¹ *
        ∫ ω, (jointCurrentOfField M C h T (fun _ => 0) (fun _ => 0) (δ_anc p.1 p.2) ω) ^ 2 ∂(jointCellMeasure M C)) := by
    have hpt := Finset.sum_le_sum fun p (_ : p ∈ S_ord) =>
      mul_le_mul_of_nonneg_left (h3_int p.1 p.2) (by unfold orderedModeFreq freq2PiNorm freq2PiNormSq freqNormSq; positivity : (0 : ℝ) ≤ (orderedModeFreq p.1 ^ 3 * orderedModeFreq p.2)⁻¹)
    refine hpt.trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm _ (3 : ℝ), ← Finset.mul_sum]
  have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
  have hHsc_nn : 0 ≤ H_sc := by dsimp only [H_sc]; positivity
  have hnn1 : 0 ≤ (M.dim : ℝ) ^ 2 * C_i ^ 2 * C_j ^ 2 * (C_W * (h + 1) * (h + 2 + Real.log (L : ℝ))) := by positivity
  have hnn2 : 0 ≤ (M.dim : ℝ) ^ 2 * C_i ^ 2 * C_j ^ 2 *
      ((8 * β * Real.sqrt (M.repDim : ℝ)) ^ 2 + (h + 1 + β + 8 * β ^ 2 * (M.repDim : ℝ))) *
        (Real.pi * (m : ℝ)) ^ 2 * (K_cut / (L : ℝ)) ^ 2 := by positivity
  have hnn3 : 0 ≤ (M.dim : ℝ) ^ 2 * C_i ^ 2 * C_j ^ 2 * (h + 1 + 2 * (M.dim : ℝ) * H_sc) * ((K_cut + 1) / (L : ℝ)) ^ 4 := by positivity
  have htot := hsum3.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hPart1 (by norm_num))
    (mul_le_mul_of_nonneg_left hPart2 (by norm_num))) (mul_le_mul_of_nonneg_left hPart3 (by norm_num)))
  linarith only [htot, hnn1, hnn2, hnn3]

end PCMMassGap
