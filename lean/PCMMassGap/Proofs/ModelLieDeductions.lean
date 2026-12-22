-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SimpleModelBasis
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs

/-!
# Model-Level Lie-Algebra & Torus-Saddle Deductions (§2, §3, §4)

Direct deductions from `IsSimpleNonAbelianModel M`:
1. `lie_center_trivial`: the center of the real Lie algebra `𝔤 = span ℝ (range T)` vanishes
   (ruling out linear invariant forms on `𝔤`, §3 "Canonical coefficients").
2. The row sums `∑ a, frobNormSq (matAd (T a) (T b)) = M.cG` (`PinnedTorusSystem.commSqNorm_row_sum`, §4) are proved in
   `SimpleModelBasis.lean`.
3. `torus_aligned_saddle_unique`: on `(ℤ / nℤ)²`, zero squared-chord energy with `V 0 = 1`
   forces `V x = 1` for every site `x` (`§4`, Proposition 4.2 unique aligned saddle).
4. `ordered_score_variance_step` and `ordered_score_moment_lower_algebra`: Section 2.3 Cauchy–Schwarz
   variance reduction (`hessian_from_variance`) and exact annulus/Casimir algebra
   (`score_moment_pos`, `score_moment_lower`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Zero center of a simple non-Abelian Lie algebra (§3) -/

private lemma frobInner_symm_mld {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  have h : ((Aᴴ * B).trace) = star ((Bᴴ * A).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h, Complex.star_def, Complex.conj_re]

private lemma frobInner_add_right_mld {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  unfold frobInner
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

private lemma frobInner_smul_right_mld {N : ℕ} (t : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A ((t : ℂ) • B) = t * frobInner A B := by
  unfold frobInner
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma matAd_add_right_mld {N : ℕ} (X Y Z : Matrix (Fin N) (Fin N) ℂ) :
    matAd X (Y + Z) = matAd X Y + matAd X Z := by
  unfold matAd
  rw [Matrix.mul_add, Matrix.add_mul]
  abel

private lemma matAd_smul_right_mld {N : ℕ} (t : ℝ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    matAd X ((t : ℂ) • Y) = (t : ℂ) • matAd X Y := by
  unfold matAd
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private lemma matAd_add_left_mld {N : ℕ} (X Y Z : Matrix (Fin N) (Fin N) ℂ) :
    matAd (X + Y) Z = matAd X Z + matAd Y Z := by
  unfold matAd
  rw [Matrix.add_mul, Matrix.mul_add]
  abel

private lemma matAd_smul_left_mld {N : ℕ} (t : ℝ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    matAd ((t : ℂ) • X) Y = (t : ℂ) • matAd X Y := by
  unfold matAd
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

private lemma matAd_zero_right_mld {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    matAd X 0 = 0 := by
  unfold matAd; simp

private lemma matAd_zero_left_mld {N : ℕ} (Y : Matrix (Fin N) (Fin N) ℂ) :
    matAd 0 Y = 0 := by
  unfold matAd; simp

private lemma matAd_antisymm_mld {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    matAd X Y = -matAd Y X := by
  unfold matAd; abel

private lemma frobNormSq_zero_mld {N : ℕ} :
    frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  unfold frobNormSq frobInner; simp

/-- The center `{Z ∈ 𝔤 | ∀ X ∈ 𝔤, [X, Z] = 0}` of the simple Lie algebra of an eligible
`IsSimpleNonAbelianModel M` is trivial (`= {0}`) — so no nonzero conjugation-fixed tangent
vector exists (`§3`, "Canonical coefficients"). -/
public theorem lie_center_trivial (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) :
    ∃ T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      (∀ a, (T a)ᴴ = -T a) ∧
      (∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) ∧
      (∀ b, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG) ∧
      (∀ Z ∈ Submodule.span ℝ (Set.range T),
        (∀ X ∈ Submodule.span ℝ (Set.range T), matAd X Z = 0) → Z = 0) := by
  rcases hM.has_orthonormal_lie_basis with ⟨T, hskew, horth, _, _, _, hsimple, hcas⟩
  refine ⟨T, hskew, horth, hcas, ?_⟩
  let gAlg : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    Submodule.span ℝ (Set.range T)
  let Zcent : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    { carrier := {Z | Z ∈ gAlg ∧ ∀ X ∈ gAlg, matAd X Z = 0}
      add_mem' := by
        rintro Z₁ Z₂ ⟨h1, hc1⟩ ⟨h2, hc2⟩
        refine ⟨gAlg.add_mem h1 h2, fun X hX => ?_⟩
        rw [matAd_add_right_mld, hc1 X hX, hc2 X hX, add_zero]
      zero_mem' := ⟨gAlg.zero_mem, fun X _ => matAd_zero_right_mld X⟩
      smul_mem' := by
        rintro t Z ⟨hZ, hcZ⟩
        refine ⟨gAlg.smul_mem t hZ, fun X hX => ?_⟩
        change matAd X ((t : ℂ) • Z) = 0
        rw [matAd_smul_right_mld, hcZ X hX, smul_zero] }
  have hZ_le : Zcent ≤ gAlg := fun _ h => h.1
  have hZ_ideal : ∀ X ∈ gAlg, ∀ Y ∈ Zcent, matAd X Y ∈ Zcent := by
    intro X hX Y hY
    rw [hY.2 X hX]
    exact Zcent.zero_mem
  have hne_top : Zcent ≠ gAlg := by
    intro heq
    let b0 : Fin M.dim := ⟨0, M.dim_pos⟩
    have hb0_mem : T b0 ∈ Zcent := by
      rw [heq]; exact Submodule.subset_span ⟨b0, rfl⟩
    have hzero_sum : ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b0)) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have hcomm : matAd (T a) (T b0) = 0 :=
        hb0_mem.2 (T a) (Submodule.subset_span ⟨a, rfl⟩)
      rw [hcomm, frobNormSq_zero_mld]
    have hcas0 := hcas b0
    linarith [M.cG_pos]
  have hZ_bot : Zcent = ⊥ := by
    rcases hsimple Zcent hZ_le hZ_ideal with hbot | htop
    · exact hbot
    · exact (hne_top htop).elim
  intro Z hZg hZcomm
  have hmem : Z ∈ Zcent := ⟨hZg, hZcomm⟩
  rw [hZ_bot] at hmem
  exact hmem

/-! ### 2. Unique aligned saddle on the pinned discrete torus `(ℤ / nℤ)²` (§4) -/

private lemma chordDist_eq_zero_iff (M : PCMGroupRep) (u v : M.G) :
    M.chordDist u v = 0 ↔ u = v := by
  constructor
  · intro h
    unfold PCMGroupRep.chordDist at h
    have hnn : 0 ≤ frobNormSq (M.ρ u - M.ρ v) := by
      unfold frobNormSq frobInner
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg ((M.ρ u - M.ρ v) k i).re, sq_nonneg ((M.ρ u - M.ρ v) k i).im]
    have hsq : frobNormSq (M.ρ u - M.ρ v) = 0 := by
      have := Real.sq_sqrt hnn
      rw [h] at this
      linarith
    have hmat : M.ρ u - M.ρ v = 0 := by
      ext i j
      unfold frobNormSq frobInner at hsq
      rw [Matrix.trace, Complex.re_sum] at hsq
      have hcol : (((M.ρ u - M.ρ v)ᴴ * (M.ρ u - M.ρ v)) j j).re = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => by
          rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_nonneg fun k _ => ?_
          simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
            Complex.conj_re, Complex.conj_im]
          nlinarith [sq_nonneg ((M.ρ u - M.ρ v) k c).re, sq_nonneg ((M.ρ u - M.ρ v) k c).im])).mp
          hsq j (Finset.mem_univ j)
        simpa [Matrix.diag_apply] using this
      rw [Matrix.mul_apply, Complex.re_sum] at hcol
      have hentry : (((M.ρ u - M.ρ v)ᴴ j i) * ((M.ρ u - M.ρ v) i j)).re = 0 := by
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
          simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
            Complex.conj_re, Complex.conj_im]
          nlinarith [sq_nonneg ((M.ρ u - M.ρ v) k j).re, sq_nonneg ((M.ρ u - M.ρ v) k j).im])).mp
          hcol i (Finset.mem_univ i)
      simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im] at hentry
      have hre : ((M.ρ u - M.ρ v) i j).re = 0 := by
        nlinarith [sq_nonneg ((M.ρ u - M.ρ v) i j).re, sq_nonneg ((M.ρ u - M.ρ v) i j).im]
      have him : ((M.ρ u - M.ρ v) i j).im = 0 := by
        nlinarith [sq_nonneg ((M.ρ u - M.ρ v) i j).re, sq_nonneg ((M.ρ u - M.ρ v) i j).im]
      exact Complex.ext hre him
    exact M.ρ_faithful (sub_eq_zero.mp hmat)
  · rintro rfl
    unfold PCMGroupRep.chordDist frobNormSq frobInner
    simp

/-- Unique aligned saddle on the pinned discrete torus `(ℤ / nℤ)²`: zero squared-chord energy
together with `V 0 = 1` forces `V x = 1` at every site `x` (`§4`, Proposition 4.2). -/
public theorem torus_aligned_saddle_unique (M : PCMGroupRep) {n : ℕ} [NeZero n]
    (V : TorusConfig M n) (h0 : V 0 = 1) (henergy : torusSqChordEnergy M V = 0) :
    ∀ x : TorusSite n, V x = 1 := by
  have hstep : ∀ x : TorusSite n,
      V (x + stepX n) = V x ∧ V (x + stepY n) = V x := by
    intro x
    unfold torusSqChordEnergy at henergy
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
      add_nonneg (sq_nonneg _) (sq_nonneg _))).mp henergy x (Finset.mem_univ x)
    have hx0 : torusEdgeChord M V x (stepX n) = 0 := by
      have : torusEdgeChord M V x (stepX n) ^ 2 = 0 := by
        nlinarith [sq_nonneg (torusEdgeChord M V x (stepX n)),
          sq_nonneg (torusEdgeChord M V x (stepY n))]
      exact sq_eq_zero_iff.mp this
    have hy0 : torusEdgeChord M V x (stepY n) = 0 := by
      have : torusEdgeChord M V x (stepY n) ^ 2 = 0 := by
        nlinarith [sq_nonneg (torusEdgeChord M V x (stepX n)),
          sq_nonneg (torusEdgeChord M V x (stepY n))]
      exact sq_eq_zero_iff.mp this
    exact ⟨((chordDist_eq_zero_iff M _ _).mp hx0).symm,
      ((chordDist_eq_zero_iff M _ _).mp hy0).symm⟩
  have hrow : ∀ a : ℕ, V ((a : ZMod n), 0) = 1 := by
    intro a
    induction a with
    | zero =>
      have hz : (((0 : ℕ) : ZMod n), (0 : ZMod n)) = (0 : TorusSite n) := by ext <;> simp
      rw [hz]; exact h0
    | succ a ih =>
      have h1 := (hstep ((a : ZMod n), 0)).1
      have hcoord : ((a : ZMod n), (0 : ZMod n)) + stepX n = (((a + 1 : ℕ) : ZMod n), 0) := by
        ext <;> simp [stepX]
      rw [hcoord] at h1
      rw [h1, ih]
  have hcol : ∀ (a : ZMod n) (b : ℕ), V (a, (b : ZMod n)) = V (a, 0) := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
      have h2 := (hstep (a, (b : ZMod n))).2
      have hcoord : (a, (b : ZMod n)) + stepY n = (a, ((b + 1 : ℕ) : ZMod n)) := by
        ext <;> simp [stepY]
      rw [hcoord] at h2
      rw [h2, ih]
  intro ⟨x1, x2⟩
  have hx1 : (x1.val : ZMod n) = x1 := ZMod.natCast_zmod_val x1
  have hx2 : (x2.val : ZMod n) = x2 := ZMod.natCast_zmod_val x2
  rw [← hx2, hcol x1 x2.val, ← hx1, hrow x1.val]

/-! ### 3. Section 2.3 Ordered-Score Cauchy–Schwarz Variance Bound & Annulus Algebra -/

/-- Cauchy–Schwarz variance deduction for `hessian_from_variance` (`§2.3`):
given total variance `H_S ≤ v - Var(J)` and a zero-mean test `S₀` with
`v Λ - ε ≤ E[S₀ J]` (`0 ≤ v Λ - ε`) and `E[S₀²] ≤ 2 v² Λ + Cvar (v T² + v²)` (strictly positive),
we obtain `H_S ≤ v - (v Λ - ε)² / (2 v² Λ + Cvar (v T² + v²))`. -/
public theorem ordered_score_variance_step
    {H_S v varJ covSJ varS0 Λ T eps Cvar : ℝ}
    (h_total : H_S ≤ v - varJ)
    (h_cs : covSJ ^ 2 ≤ varJ * varS0)
    (h_cov_lower : v * Λ - eps ≤ covSJ)
    (h_cov_nonneg : 0 ≤ v * Λ - eps)
    (h_varS0_pos : 0 < varS0)
    (h_varS0_upper : varS0 ≤ 2 * v ^ 2 * Λ + Cvar * (v * T ^ 2 + v ^ 2)) :
    H_S ≤ v - (v * Λ - eps) ^ 2 / (2 * v ^ 2 * Λ + Cvar * (v * T ^ 2 + v ^ 2)) := by
  have hden_pos : 0 < 2 * v ^ 2 * Λ + Cvar * (v * T ^ 2 + v ^ 2) :=
    lt_of_lt_of_le h_varS0_pos h_varS0_upper
  have hsq : (v * Λ - eps) ^ 2 ≤ covSJ ^ 2 := by
    nlinarith
  have hvarJ_ge : (v * Λ - eps) ^ 2 / (2 * v ^ 2 * Λ + Cvar * (v * T ^ 2 + v ^ 2)) ≤ varJ := by
    rw [div_le_iff₀ hden_pos]
    have hvarJ_nn : 0 ≤ varJ := by
      have h1 : 0 ≤ varJ * varS0 := le_trans (sq_nonneg covSJ) h_cs
      exact nonneg_of_mul_nonneg_left h1 h_varS0_pos
    calc (v * Λ - eps) ^ 2
        ≤ covSJ ^ 2 := hsq
      _ ≤ varJ * varS0 := h_cs
      _ ≤ varJ * (2 * v ^ 2 * Λ + Cvar * (v * T ^ 2 + v ^ 2)) :=
          mul_le_mul_of_nonneg_left h_varS0_upper hvarJ_nn
  linarith

/-- Exact Section 2.3 algebraic deduction of `score_moment_lower` from the annulus sum
`T = (log L - 5 b log B) / (2π) + O(1)`, cutoff factor `I_χ = 1 - O(B⁻²)`, `Λ = I_χ c_G T / 2`,
and `eps = O(B⁻²)`. Uses ONLY `log L ≤ Cstar * B` (from `log(2 + R * L) ≤ C_* B`), with NO
upper bound required on `v = h + 1`. -/
public theorem ordered_score_moment_lower_algebra
    {cG logL logB v B Λ T eps Cvar Cb Cquad Cchi CT b_real Cstar : ℝ}
    (hcG : 0 < cG) (hlogB : 1 ≤ logB) (hv : 1 ≤ v) (hB : 1 ≤ B)
    (hCvar : 1 ≤ Cvar) (hCchi : 0 ≤ Cchi) (hCT : 0 ≤ CT) (hCstar : 0 ≤ Cstar)
    (hlogL_Cstar : logL ≤ Cstar * B)
    (hT_lower : (logL - 5 * b_real * logB) / (2 * Real.pi) - CT ≤ T)
    (hT_upper : T ≤ logL / (2 * Real.pi) + CT)
    (hT_nonneg : 0 ≤ T)
    (hΛ_lower : (1 - Cchi / B ^ 2) * (cG * T / 2) ≤ Λ)
    (heps_upper : eps ≤ Cchi)
    (hCquad_ge : Cvar / (2 * Real.pi ^ 2) ≤ Cquad)
    (hCb_ge :
      1 + 5 * b_real * cG / (8 * Real.pi) + (cG / 4) * CT +
        (cG / 4) * Cchi * (Cstar / (2 * Real.pi) + CT) +
        Cchi + (Cvar / 4) * (2 * CT ^ 2 + 1) ≤ Cb) :
    (cG / (8 * Real.pi)) * logL - (Cb - 1) * logB - Cquad * logL ^ 2 / v ≤
      Λ / 2 - eps / v - (Cvar / 4) * (T ^ 2 / v + 1) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hv_pos : 0 < v := by linarith
  have hB_pos : 0 < B := by linarith
  have hB2_pos : 0 < B ^ 2 := sq_pos_of_pos hB_pos
  have hT_sq : T ^ 2 ≤ 2 * (logL / (2 * Real.pi)) ^ 2 + 2 * CT ^ 2 := by
    nlinarith [sq_nonneg (logL / (2 * Real.pi) - CT)]
  have hT_sq_div : T ^ 2 / v ≤ (2 / (4 * Real.pi ^ 2)) * (logL ^ 2 / v) + 2 * CT ^ 2 := by
    have h1 : T ^ 2 / v ≤ (2 * (logL / (2 * Real.pi)) ^ 2 + 2 * CT ^ 2) / v :=
      div_le_div_of_nonneg_right hT_sq hv_pos.le
    have h2 : 2 * CT ^ 2 / v ≤ 2 * CT ^ 2 :=
      div_le_self (by positivity) hv
    have h3 : (2 * (logL / (2 * Real.pi)) ^ 2 + 2 * CT ^ 2) / v =
        (2 / (4 * Real.pi ^ 2)) * (logL ^ 2 / v) + 2 * CT ^ 2 / v := by
      field_simp [hv_pos.ne', hpi.ne']
      ring
    linarith
  have hquad_term : (Cvar / 4) * (T ^ 2 / v + 1) ≤
      Cquad * logL ^ 2 / v + (Cvar / 4) * (2 * CT ^ 2 + 1) := by
    have hCvar_pos : 0 ≤ Cvar / 4 := by linarith
    have hstep1 : (Cvar / 4) * (T ^ 2 / v + 1) ≤
        (Cvar / 4) * ((2 / (4 * Real.pi ^ 2)) * (logL ^ 2 / v) + 2 * CT ^ 2 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hCvar_pos
    have hstep2 : (Cvar / 4) * ((2 / (4 * Real.pi ^ 2)) * (logL ^ 2 / v)) =
        (Cvar / (8 * Real.pi ^ 2)) * (logL ^ 2 / v) := by ring
    have hcoeff : Cvar / (8 * Real.pi ^ 2) ≤ Cquad := by
      have : Cvar / (8 * Real.pi ^ 2) ≤ Cvar / (2 * Real.pi ^ 2) := by
        apply div_le_div_of_nonneg_left (by linarith) (by positivity)
        nlinarith [sq_pos_of_pos hpi]
      linarith
    have hlogL2v_nn : 0 ≤ logL ^ 2 / v := div_nonneg (sq_nonneg _) hv_pos.le
    have hstep3 : (Cvar / (8 * Real.pi ^ 2)) * (logL ^ 2 / v) ≤ Cquad * logL ^ 2 / v := by
      have := mul_le_mul_of_nonneg_right hcoeff hlogL2v_nn
      linarith [mul_div_assoc Cquad (logL ^ 2) v]
    linarith
  have hTB2 : T / B ^ 2 ≤ Cstar / (2 * Real.pi) + CT := by
    have hlogLB2 : logL / B ^ 2 ≤ Cstar := by
      rw [div_le_iff₀ hB2_pos]
      have hB_le_B2 : B ≤ B ^ 2 := by nlinarith
      have : Cstar * B ≤ Cstar * B ^ 2 := mul_le_mul_of_nonneg_left hB_le_B2 hCstar
      linarith
    have hCTB2 : CT / B ^ 2 ≤ CT := div_le_self hCT (by nlinarith)
    have hdiv : T / B ^ 2 ≤ (logL / (2 * Real.pi) + CT) / B ^ 2 :=
      div_le_div_of_nonneg_right hT_upper hB2_pos.le
    have hrw : (logL / (2 * Real.pi) + CT) / B ^ 2 =
        (logL / B ^ 2) / (2 * Real.pi) + CT / B ^ 2 := by
      field_simp [hB2_pos.ne', hpi.ne']
    have h1 : (logL / B ^ 2) / (2 * Real.pi) ≤ Cstar / (2 * Real.pi) :=
      div_le_div_of_nonneg_right hlogLB2 (by positivity)
    linarith
  have hΛ_half : (cG / (8 * Real.pi)) * logL -
      (5 * b_real * cG / (8 * Real.pi)) * logB - (cG / 4) * CT -
      (cG / 4) * Cchi * (Cstar / (2 * Real.pi) + CT) ≤ Λ / 2 := by
    have h1 : (cG / 4) * T - (cG / 4) * Cchi * (T / B ^ 2) ≤ Λ / 2 := by
      have : (1 - Cchi / B ^ 2) * (cG * T / 2) / 2 =
          (cG / 4) * T - (cG / 4) * Cchi * (T / B ^ 2) := by ring
      linarith
    have h2 : (cG / 4) * Cchi * (T / B ^ 2) ≤
        (cG / 4) * Cchi * (Cstar / (2 * Real.pi) + CT) :=
      mul_le_mul_of_nonneg_left hTB2 (by positivity)
    have h3 : (cG / 4) * ((logL - 5 * b_real * logB) / (2 * Real.pi) - CT) ≤ (cG / 4) * T :=
      mul_le_mul_of_nonneg_left hT_lower (by positivity)
    have h4 : (cG / 4) * ((logL - 5 * b_real * logB) / (2 * Real.pi) - CT) =
        (cG / (8 * Real.pi)) * logL - (5 * b_real * cG / (8 * Real.pi)) * logB -
          (cG / 4) * CT := by
      field_simp [hpi.ne']
      ring
    linarith
  have heps_div : eps / v ≤ Cchi := by
    calc eps / v ≤ Cchi / v := div_le_div_of_nonneg_right heps_upper hv_pos.le
      _ ≤ Cchi := div_le_self hCchi hv
  have hlin_err :
      (5 * b_real * cG / (8 * Real.pi)) * logB +
        ((cG / 4) * CT + (cG / 4) * Cchi * (Cstar / (2 * Real.pi) + CT) +
          Cchi + (Cvar / 4) * (2 * CT ^ 2 + 1)) ≤
      (Cb - 1) * logB := by
    have hconst_nn : 0 ≤ (cG / 4) * CT + (cG / 4) * Cchi * (Cstar / (2 * Real.pi) + CT) +
        Cchi + (Cvar / 4) * (2 * CT ^ 2 + 1) := by positivity
    have hmul : (cG / 4) * CT + (cG / 4) * Cchi * (Cstar / (2 * Real.pi) + CT) +
        Cchi + (Cvar / 4) * (2 * CT ^ 2 + 1) ≤
        ((cG / 4) * CT + (cG / 4) * Cchi * (Cstar / (2 * Real.pi) + CT) +
          Cchi + (Cvar / 4) * (2 * CT ^ 2 + 1)) * logB :=
      le_mul_of_one_le_right hconst_nn hlogB
    have hcb : (5 * b_real * cG / (8 * Real.pi) +
        ((cG / 4) * CT + (cG / 4) * Cchi * (Cstar / (2 * Real.pi) + CT) +
          Cchi + (Cvar / 4) * (2 * CT ^ 2 + 1))) * logB ≤ (Cb - 1) * logB :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  linarith

end PCMMassGap
