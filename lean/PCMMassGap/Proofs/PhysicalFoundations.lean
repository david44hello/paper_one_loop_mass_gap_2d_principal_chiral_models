-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Physical Foundations Proved in Lean

Unconditional proofs of concrete physical-model bridges used across Sections 2, 4, and 5:
1. Induced faithful action `effectiveAct` of `EffectiveGroup G = (G × G) ⧸ diagCenter G` on `G`
   and point separation by matrix entries of any faithful unitary representation `ρ` (§5.3);
2. Concrete non-invariant `SU(2)` matrix-entry function `u ↦ (ρ (u 0)) 0 0` with unit sup bound
   and unit chord Lipschitz constant (§5.3);
3. Inner `i`-indexed `√w(k_i)` dyadic-weight convolution factorization (§2.1);
4. Exponential-series strict positivity for the two-slice conditioned integral (§5.3);
5. Adjoint Casimir double-basis sum `∑_{a,b} |[a, b]|² = d c_G` (§4);
6. Reflection-positive sesquilinear form Cauchy–Schwarz, null-space preservation, and
   Osterwalder–Schrader shift contraction `B(τ x, τ x) ≤ B(x, x)` (§5.2).
-/

public section

namespace PCMMassGap.Proofs

open scoped BigOperators Matrix ComplexConjugate

/-! ### 1. Faithful action of `EffectiveGroup G` and matrix-entry separation (§5.3) -/

/-- Exact kernel characterization: `(a, b) · u = a u b⁻¹` fixes every `u ∈ G` iff
`(a, b) ∈ diag Z(G)`. -/
public theorem effective_action_kernel_proof {G : Type*} [Group G] :
    ∀ p : G × G, (∀ u : G, leftRightAct p u = u) ↔ p ∈ diagCenter G := by
  rintro ⟨a, b⟩
  constructor
  · intro h
    have h1 : a * 1 * b⁻¹ = 1 := h 1
    rw [mul_one, mul_inv_eq_one] at h1
    subst h1
    refine ⟨rfl, Subgroup.mem_center_iff.mpr (fun g => ?_)⟩
    have hg : a * g * a⁻¹ = g := h g
    calc g * a = (a * g * a⁻¹) * a := by rw [hg]
      _ = a * g := by simp [mul_assoc]
  · rintro ⟨hab, hz⟩ u
    dsimp only [leftRightAct] at hab hz ⊢
    subst hab
    rw [← Subgroup.mem_center_iff.mp hz u, mul_assoc, mul_inv_cancel, mul_one]

/-- Faithfulness of `effectiveAct`: `q ∈ EffectiveGroup G` fixes all `u ∈ G` iff `q = 1`. -/
public theorem effectiveAct_faithful {G : Type*} [Group G] (q : EffectiveGroup G) :
    (∀ u : G, effectiveAct q u = u) ↔ q = 1 := by
  induction q using QuotientGroup.induction_on with
  | H p =>
    change (∀ u : G, leftRightAct p u = u) ↔ (p : EffectiveGroup G) = 1
    rw [effective_action_kernel_proof p, QuotientGroup.eq_one_iff]

/-- Matrix entries of any faithful unitary representation `ρ` separate points of
`EffectiveGroup M.G` (`§5.3`, Lemma 5.2). -/
public theorem effective_matrix_entries_separate (M : PCMGroupRep) (q : EffectiveGroup M.G) :
    (∀ (u : M.G) (i j : Fin M.repDim), M.ρ (effectiveAct q u) i j = M.ρ u i j) → q = 1 := by
  intro h
  rw [← effectiveAct_faithful]
  intro u
  apply M.ρ_faithful
  ext i j
  exact h u i j

/-! ### 2. Concrete non-invariant `SU(2)` matrix-entry witness (§5.3) -/

/-- Matrix entry `u ↦ (u 0).1 0 0` on `(Fin 1 → SU(2))`. -/
public noncomputable def su2MatrixEntry00 (u : Fin 1 → (suNGroupRep 2 (le_refl 2)).G) : ℂ :=
  ((u 0 : Matrix.specialUnitaryGroup (Fin 2) ℂ).1) 0 0

private lemma matrix_entry_norm_le_frob {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ‖A i j‖ ≤ Real.sqrt (frobNormSq A) := by
  have hterm : ‖A i j‖ ^ 2 = (A i j).re ^ 2 + (A i j).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsum : frobNormSq A = ∑ k : Fin N, ∑ l : Fin N, ((A l k).re ^ 2 + (A l k).im ^ 2) := by
    unfold frobNormSq frobInner
    rw [Matrix.trace, Complex.re_sum]
    congr 1; ext k
    change ((Aᴴ * A) k k).re = _
    rw [Matrix.mul_apply, Complex.re_sum]
    congr 1; ext l
    simp [Matrix.conjTranspose_apply, Complex.mul_re]; ring
  have hle : ‖A i j‖ ^ 2 ≤ frobNormSq A := by
    rw [hsum, hterm]
    have hinner : (A i j).re ^ 2 + (A i j).im ^ 2 ≤
        ∑ l : Fin N, ((A l j).re ^ 2 + (A l j).im ^ 2) :=
      Finset.single_le_sum (f := fun l : Fin N => (A l j).re ^ 2 + (A l j).im ^ 2)
        (fun l _ => by positivity) (Finset.mem_univ i)
    exact le_trans hinner
      (Finset.single_le_sum
        (f := fun k : Fin N => ∑ l : Fin N, ((A l k).re ^ 2 + (A l k).im ^ 2))
        (fun k _ => Finset.sum_nonneg (fun l _ => by positivity))
        (Finset.mem_univ j))
  rw [← Real.sqrt_sq (norm_nonneg (A i j))]
  exact Real.sqrt_le_sqrt hle

/-- The `SU(2)` matrix-entry function `u ↦ (u 0).1 0 0` is bounded by `1`, `1`-Lipschitz
in the chord metric, and genuinely non-invariant under `EffectiveGroup (SU 2)`. -/
public theorem su2MatrixEntry00_props :
    (∀ u, ‖su2MatrixEntry00 u‖ ≤ 1) ∧
    (∀ u v, ‖su2MatrixEntry00 u - su2MatrixEntry00 v‖ ≤
      1 * ∑ i : Fin 1, (suNGroupRep 2 (le_refl 2)).chordDist (u i) (v i)) ∧
    (∃ (q : EffectiveGroup (suNGroupRep 2 (le_refl 2)).G)
       (u : Fin 1 → (suNGroupRep 2 (le_refl 2)).G),
      su2MatrixEntry00 (fun i => effectiveAct q (u i)) ≠ su2MatrixEntry00 u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    set U : Matrix (Fin 2) (Fin 2) ℂ := (u 0 : Matrix.specialUnitaryGroup (Fin 2) ℂ).1
    have hU : Uᴴ * U = 1 := (suNGroupRep 2 (le_refl 2)).ρ_unitary (u 0)
    have h00 : (Uᴴ * U) 0 0 = 1 := by rw [hU]; rfl
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
    have hre := congrArg Complex.re h00
    simp only [Complex.add_re, Complex.one_re, Matrix.conjTranspose_apply,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at hre
    have hsq : ‖su2MatrixEntry00 u‖ ^ 2 ≤ 1 := by
      change ‖U 0 0‖ ^ 2 ≤ 1
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_nonneg (U 1 0).re, sq_nonneg (U 1 0).im]
    nlinarith [norm_nonneg (su2MatrixEntry00 u)]
  · intro u v
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
    set U : Matrix (Fin 2) (Fin 2) ℂ := (u 0 : Matrix.specialUnitaryGroup (Fin 2) ℂ).1
    set V : Matrix (Fin 2) (Fin 2) ℂ := (v 0 : Matrix.specialUnitaryGroup (Fin 2) ℂ).1
    change ‖(U - V) 0 0‖ ≤ Real.sqrt (frobNormSq (U - V))
    exact matrix_entry_norm_le_frob (U - V) 0 0
  · let gNeg : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
      ⟨-(1 : Matrix (Fin 2) (Fin 2) ℂ), by
        rw [Matrix.mem_specialUnitaryGroup_iff]
        exact ⟨by rw [Matrix.mem_unitaryGroup_iff']; simp,
          by rw [Matrix.det_neg, Matrix.det_one]; norm_num⟩⟩
    refine ⟨QuotientGroup.mk (gNeg, 1), fun _ => 1, ?_⟩
    change ((gNeg * 1 * 1⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ).1) 0 0 ≠
      ((1 : Matrix.specialUnitaryGroup (Fin 2) ℂ).1) 0 0
    simp only [mul_one, inv_one]
    have hl : (gNeg.1) 0 0 = -1 := by simp [gNeg]
    have hr : ((1 : Matrix.specialUnitaryGroup (Fin 2) ℂ).1) 0 0 = 1 := rfl
    rw [hl, hr]
    norm_num

/-! ### 3. Inner `i`-indexed `√w(k_i)` dyadic-weight convolution factorization (§2.1) -/

/-- Exact `i`-indexed `√w(k_i)` weight convolution identity (`§2.1`, square-root correction to
Liu Proposition 6.4): squaring a `√w(k_i)` direction produces weight `w(k_i)` once in `U_{r'}`,
and multiplying two modes `u_i u_l` produces `w(k_i) w(k_l)`, whose sum over `i, l` factors
as `T_w · U_{r'}`. -/
public theorem sqrt_weight_convolution_factorization
    {J_idx I_idx : Type*} [Fintype J_idx] [Fintype I_idx]
    (b : J_idx → ℝ) (w : I_idx → ℝ) (E_mode : J_idx → I_idx → ℝ)
    (Tw Ur' : ℝ)
    (hTw : ∑ i : I_idx, w i = Tw)
    (hUr' : ∑ j : J_idx, ∑ l : I_idx, b j * (Real.sqrt (w l)) ^ 2 * E_mode j l = Ur')
    (hw : ∀ i, 0 ≤ w i) :
    ∑ j : J_idx, ∑ i : I_idx, ∑ l : I_idx,
      b j * ((Real.sqrt (w i)) ^ 2 * (Real.sqrt (w l)) ^ 2) * E_mode j l = Tw * Ur' := by
  have hsq : ∀ i, (Real.sqrt (w i)) ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
  simp_rw [hsq] at hUr' ⊢
  calc ∑ j : J_idx, ∑ i : I_idx, ∑ l : I_idx, b j * (w i * w l) * E_mode j l
      = ∑ j : J_idx, ∑ i : I_idx, w i * (∑ l : I_idx, b j * w l * E_mode j l) := by
        congr 1; ext j; congr 1; ext i
        rw [Finset.mul_sum]; congr 1; ext l; ring
    _ = ∑ j : J_idx, (∑ i : I_idx, w i) * (∑ l : I_idx, b j * w l * E_mode j l) := by
        congr 1; ext j; rw [Finset.sum_mul]
    _ = Tw * ∑ j : J_idx, ∑ l : I_idx, b j * w l * E_mode j l := by
        rw [hTw, Finset.mul_sum]
    _ = Tw * Ur' := by rw [hUr']

/-! ### 4. Exponential-series strict positivity for the two-slice integral (§5.3) -/

/-- If `c_j ≥ 0` for all `j`, `c_{j₀} > 0` for some `j₀`, and `∑_j (β^j / j!) c_j` converges
for `β > 0`, then the sum is strictly positive (`§5.3`). -/
public theorem exp_series_strict_pos (β : ℝ) (hβ : 0 < β) (c : ℕ → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hpos : ∃ j₀ : ℕ, 0 < c j₀)
    (hsumm : Summable (fun j : ℕ => β ^ j / (Nat.factorial j : ℝ) * c j)) :
    0 < ∑' j : ℕ, (β ^ j / (Nat.factorial j : ℝ)) * c j := by
  rcases hpos with ⟨j₀, hj₀⟩
  have hterm_pos : 0 < β ^ j₀ / (Nat.factorial j₀ : ℝ) * c j₀ := by
    have hfac : (0 : ℝ) < (Nat.factorial j₀ : ℝ) := by exact_mod_cast Nat.factorial_pos j₀
    positivity
  have hle : β ^ j₀ / (Nat.factorial j₀ : ℝ) * c j₀ ≤
      ∑' j : ℕ, (β ^ j / (Nat.factorial j : ℝ)) * c j := by
    exact hsumm.le_tsum j₀ (fun j _ => by
      have hfac : (0 : ℝ) < (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
      have hcj := hc j
      positivity)
  linarith

/-! ### 5. Adjoint Casimir double-basis sum (§4) -/

/-- For an orthonormal basis indexed by `Fin d`, if `∑_a |[a, b]|² = c_G` for every `b`,
then `∑_{a, b} |[a, b]|² = d c_G` (`§4`, Lemma 4.1 Wick contraction). -/
public theorem wick_adjoint_casimir_sum (d : ℕ) (cG : ℝ) (sqNorm : Fin d → Fin d → ℝ)
    (hrow : ∀ b : Fin d, ∑ a : Fin d, sqNorm a b = cG) :
    ∑ a : Fin d, ∑ b : Fin d, sqNorm a b = (d : ℝ) * cG := by
  rw [Finset.sum_comm]
  simp_rw [hrow]
  simp

/-! ### 6. Reflection-positive sesquilinear form & Osterwalder–Schrader shift contraction (§5.2) -/

/-- On any complex vector space `V` with a positive-semidefinite Hermitian reflection form `B`
and a symmetric shift `τ` with uniformly bounded iterates:
(a) Cauchy–Schwarz `‖B x y‖² ≤ (B x x).re * (B y y).re`;
(b) `τ` preserves null vectors `(B x x).re = 0 → (B (τ x) (τ x)).re = 0`;
(c) `τ` is a contraction `(B (τ x) (τ x)).re ≤ (B x x).re` for every `x : V` (`§5.2`). -/
public theorem os_reflection_form_contraction
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V → V → ℂ)
    (B_add_right : ∀ x y z, B x (y + z) = B x y + B x z)
    (B_smul_right : ∀ (c : ℂ) (x y : V), B x (c • y) = c * B x y)
    (B_symm : ∀ x y, B y x = starRingEnd ℂ (B x y))
    (B_nonneg : ∀ x, 0 ≤ (B x x).re)
    (B_im_zero : ∀ x, (B x x).im = 0)
    (τ : V →ₗ[ℂ] V)
    (τ_symm : ∀ x y, B (τ x) y = B x (τ y))
    (τ_bdd : ∀ x : V, ∃ M : ℝ, ∀ k : ℕ, (B (τ^[k] x) (τ^[k] x)).re ≤ M) :
    (∀ x y : V, ‖B x y‖ ^ 2 ≤ (B x x).re * (B y y).re) ∧
    (∀ x : V, (B x x).re = 0 → (B (τ x) (τ x)).re = 0) ∧
    (∀ x : V, (B (τ x) (τ x)).re ≤ (B x x).re) := by
  have B_add_left : ∀ x y z, B (x + y) z = B x z + B y z := by
    intro x y z
    rw [B_symm, B_add_right, map_add, ← B_symm, ← B_symm]
  have B_smul_left : ∀ (c : ℂ) (x y : V), B (c • x) y = starRingEnd ℂ c * B x y := by
    intro c x y
    rw [B_symm, B_smul_right, map_mul, ← B_symm]
  have hCS : ∀ x y : V, ‖B x y‖ ^ 2 ≤ (B x x).re * (B y y).re := by
    intro x y
    by_cases hBy : (B y y).re = 0
    · by_contra hgt
      push Not at hgt
      rw [hBy, mul_zero] at hgt
      have hne : B x y ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hgt; norm_num at hgt
      -- Test B (x + t • y) with t = -((B x x).re + 1) / B x y
      set c : ℂ := -(((B x x).re + 1 : ℝ) : ℂ) * (starRingEnd ℂ (B x y)) / (‖B x y‖ ^ 2 : ℂ)
      have hnn := B_nonneg (x + c • y)
      rw [B_add_left, B_add_right, B_add_right, B_smul_left, B_smul_right, B_smul_left,
        B_smul_right] at hnn
      have hBy_zero : B y y = 0 := Complex.ext hBy (B_im_zero y)
      rw [hBy_zero, mul_zero, mul_zero, add_zero, B_symm x y] at hnn
      have hprod : c * B x y = -(((B x x).re + 1 : ℝ) : ℂ) := by
        have hnsq_pos : (0 : ℝ) < ‖B x y‖ ^ 2 := hgt
        have hnsq_ne : ((‖B x y‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hnsq_pos)
        have hmul_conj : starRingEnd ℂ (B x y) * B x y = ((‖B x y‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        dsimp only [c]
        calc -(((B x x).re + 1 : ℝ) : ℂ) * starRingEnd ℂ (B x y) / (‖B x y‖ ^ 2 : ℂ) * B x y
            = -(((B x x).re + 1 : ℝ) : ℂ) * (starRingEnd ℂ (B x y) * B x y) / (‖B x y‖ ^ 2 : ℂ) := by ring
          _ = -(((B x x).re + 1 : ℝ) : ℂ) * ((‖B x y‖ ^ 2 : ℝ) : ℂ) / ((‖B x y‖ ^ 2 : ℝ) : ℂ) := by
              rw [hmul_conj]; norm_cast
          _ = -(((B x x).re + 1 : ℝ) : ℂ) := by
              exact mul_div_cancel_right₀ _ hnsq_ne
      have hre_sum : (B x x + c * B x y + starRingEnd ℂ c * starRingEnd ℂ (B x y)).re =
          (B x x).re + 2 * (c * B x y).re := by
        have h1 : starRingEnd ℂ c * starRingEnd ℂ (B x y) = starRingEnd ℂ (c * B x y) :=
          (map_mul (starRingEnd ℂ) c (B x y)).symm
        rw [h1, Complex.add_re, Complex.add_re, Complex.conj_re]; ring
      rw [hre_sum, hprod] at hnn
      simp only [Complex.neg_re, Complex.ofReal_re] at hnn
      linarith [B_nonneg x]
    · have hBy_pos : 0 < (B y y).re := lt_of_le_of_ne (B_nonneg y) (Ne.symm hBy)
      set c : ℂ := -starRingEnd ℂ (B x y) / ((B y y).re : ℂ)
      have hnn := B_nonneg (x + c • y)
      rw [B_add_left, B_add_right, B_add_right, B_smul_left, B_smul_right, B_smul_left,
        B_smul_right, B_symm x y] at hnn
      have hBy_eq : B y y = ((B y y).re : ℂ) := Complex.ext rfl (by simp [B_im_zero y])
      have hBy_ne : ((B y y).re : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hBy_pos)
      have hmul_conj : starRingEnd ℂ (B x y) * B x y = ((‖B x y‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h1 : c * B x y = -((‖B x y‖ ^ 2 / (B y y).re : ℝ) : ℂ) := by
        dsimp only [c]
        rw [Complex.ofReal_div]
        calc -starRingEnd ℂ (B x y) / ((B y y).re : ℂ) * B x y
            = -(starRingEnd ℂ (B x y) * B x y) / ((B y y).re : ℂ) := by ring
          _ = -((‖B x y‖ ^ 2 : ℝ) : ℂ) / ((B y y).re : ℂ) := by rw [hmul_conj]
          _ = -(((‖B x y‖ ^ 2 : ℝ) : ℂ) / ((B y y).re : ℂ)) := by ring
      have h2 : starRingEnd ℂ c * starRingEnd ℂ (B x y) = -((‖B x y‖ ^ 2 / (B y y).re : ℝ) : ℂ) := by
        rw [← map_mul, h1, map_neg, Complex.conj_ofReal]
      have h3 : starRingEnd ℂ c * (c * B y y) = ((‖B x y‖ ^ 2 / (B y y).re : ℝ) : ℂ) := by
        rw [hBy_eq]
        dsimp only [c]
        rw [map_div₀, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply,
          Complex.conj_ofReal, Complex.ofReal_div]
        simp only [Complex.ofReal_re]
        have hcalc : (-B x y / ((B y y).re : ℂ)) * (-starRingEnd ℂ (B x y) / ((B y y).re : ℂ) * ((B y y).re : ℂ)) =
            (starRingEnd ℂ (B x y) * B x y) / ((B y y).re : ℂ) := by
          field_simp [hBy_ne]
        rw [hcalc, hmul_conj]
      rw [h1, h2, h3] at hnn
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hnn
      have hdiv : ‖B x y‖ ^ 2 / (B y y).re ≤ (B x x).re := by linarith
      exact (div_le_iff₀ hBy_pos).mp hdiv
  have hlogconv : ∀ x : V, (B (τ x) (τ x)).re ^ 2 ≤ (B x x).re * (B (τ (τ x)) (τ (τ x))).re := by
    intro x
    have h1 : B (τ x) (τ x) = B x (τ (τ x)) := τ_symm x (τ x)
    have h2 := hCS x (τ (τ x))
    have hnorm : (B (τ x) (τ x)).re ^ 2 ≤ ‖B x (τ (τ x))‖ ^ 2 := by
      rw [← h1, Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_nonneg (B (τ x) (τ x)).im]
    linarith
  have hnull : ∀ x : V, (B x x).re = 0 → (B (τ x) (τ x)).re = 0 := by
    intro x hx
    have h1 := hlogconv x
    rw [hx, zero_mul] at h1
    nlinarith [B_nonneg (τ x)]
  refine ⟨hCS, hnull, ?_⟩
  intro x
  rcases τ_bdd x with ⟨M, hM⟩
  set a : ℕ → ℝ := fun k => (B (τ^[k] x) (τ^[k] x)).re
  have ha0 : ∀ k, 0 ≤ a k := fun k => B_nonneg _
  have hac : ∀ k, a (k + 1) ^ 2 ≤ a k * a (k + 2) := fun k => by
    dsimp only [a]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hlogconv (τ^[k] x)
  -- Iterate a 1 ^ (k + 1) ≤ a 0 ^ k * a (k + 1) ≤ a 0 ^ k * M
  by_cases ha0_zero : a 0 = 0
  · have h1 := hnull x ha0_zero
    have ha1 : a 1 = (B (τ x) (τ x)).re := rfl
    change a 1 ≤ a 0
    linarith [h1, ha1]
  · have ha0_pos : 0 < a 0 := lt_of_le_of_ne (ha0 0) (Ne.symm ha0_zero)
    by_contra hgt
    push Not at hgt
    have ha1_pos : 0 < a 1 := lt_trans ha0_pos hgt
    have hratio : 1 < a 1 / a 0 := (one_lt_div ha0_pos).mpr hgt
    -- Prove by induction: 0 < a n ∧ a 1 * a n ≤ a 0 * a (n + 1)
    have hmono : ∀ n : ℕ, 0 < a n ∧ a 1 * a n ≤ a 0 * a (n + 1) := by
      intro n
      induction n with
      | zero => exact ⟨ha0_pos, by linarith⟩
      | succ m ih =>
        have ham1_pos : 0 < a (m + 1) := by nlinarith [ih.1, ih.2]
        refine ⟨ham1_pos, ?_⟩
        have hstep : a (m + 1) ^ 2 ≤ a m * a (m + 2) := hac m
        have hmul : a 1 * a m * a (m + 1) ≤ a 0 * a m * a (m + 2) := by
          calc a 1 * a m * a (m + 1) = (a 1 * a m) * a (m + 1) := by ring
            _ ≤ (a 0 * a (m + 1)) * a (m + 1) :=
                mul_le_mul_of_nonneg_right ih.2 (le_of_lt ham1_pos)
            _ = a 0 * a (m + 1) ^ 2 := by ring
            _ ≤ a 0 * (a m * a (m + 2)) :=
                mul_le_mul_of_nonneg_left hstep (le_of_lt ha0_pos)
            _ = a 0 * a m * a (m + 2) := by ring
        nlinarith [ih.1]
    have hpow : ∀ k : ℕ, a 0 * (a 1 / a 0) ^ k ≤ a k := by
      intro k
      induction k with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        have h1 : a 0 * ((a 1 / a 0) ^ n * (a 1 / a 0)) = (a 0 * (a 1 / a 0) ^ n) * (a 1 / a 0) := by ring
        rw [h1]
        have h2 : (a 0 * (a 1 / a 0) ^ n) * (a 1 / a 0) ≤ a n * (a 1 / a 0) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
        have h3 : a n * (a 1 / a 0) ≤ a (n + 1) := by
          rw [mul_div_assoc', div_le_iff₀ ha0_pos]
          linarith [(hmono n).2]
        exact le_trans h2 h3
    -- Bernoulli: (a 1 / a 0) ^ k ≥ 1 + k * (a 1 / a 0 - 1), contradicting a k ≤ M
    set d : ℝ := a 1 / a 0 - 1
    have hd_pos : 0 < d := by linarith
    set k : ℕ := Nat.ceil (max 0 M / (a 0 * d)) + 1
    have hbern : 1 + (k : ℝ) * d ≤ (1 + d) ^ k :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ d) k
    have h1d : 1 + d = a 1 / a 0 := by dsimp only [d]; ring
    rw [h1d] at hbern
    have hk_gt : max 0 M / (a 0 * d) < (k : ℝ) := by
      dsimp only [k]
      have hceil := Nat.le_ceil (max 0 M / (a 0 * d))
      push_cast
      linarith
    have hmul_gt : max 0 M < (k : ℝ) * (a 0 * d) := (div_lt_iff₀ (mul_pos ha0_pos hd_pos)).mp hk_gt
    have hak_gt : M < a k := by
      have h1 := hpow k
      have h2 := hM k
      have h3 : a 0 * (1 + (k : ℝ) * d) ≤ a 0 * (a 1 / a 0) ^ k :=
        mul_le_mul_of_nonneg_left hbern (le_of_lt ha0_pos)
      have h4 : M ≤ max 0 M := le_max_right _ _
      nlinarith
    linarith [hM k]

end PCMMassGap.Proofs
