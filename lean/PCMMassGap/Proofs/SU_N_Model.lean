-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.Casimir
import PCMMassGap.Proofs.CasimirOfSimple
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standing Physical-Model Eligibility for `SU(N)` (`N ≥ 2`, Defining Representation)

Unconditional proof of `PCMMassGap.suN_is_simple_nonabelian_model`:
for every `N ≥ 2`, `suNGroupRep N hN` satisfies `IsSimpleNonAbelianModel`, i.e.:
1. `ConnectedSpace (Matrix.specialUnitaryGroup (Fin N) ℂ)` (via explicit `SU(2)` Givens
   factorization + diagonal torus paths);
2. `SU(N)` is non-Abelian;
3. `𝔰𝔲(N) = {X : Xᴴ = -X ∧ X.trace = 0}` has real dimension `N² - 1`, an orthonormal basis
   `T : Fin (N² - 1) → M_N(ℂ)` in the Frobenius inner product, coincides with the exact real
   tangent Lie algebra `{X : Xᴴ = -X ∧ ∀ t : ℝ, exp(t X) ∈ SU(N)}` (via Hermitian spectral
   decomposition + `Matrix.exp_diagonal`), is closed under `matAd`, is simple as a real Lie
   algebra (via explicit double-commutator isolation `D² + D`), and has adjoint Casimir
   `∑_a ‖[T_a, T_b]‖_HS² = 2 N`.
-/

public section

namespace PCMMassGap.Proofs

open scoped BigOperators Matrix ComplexConjugate

/-! ### Part 1: Skew-Hermitian exponential identity `det (exp Y) = exp (trace Y)` -/

private lemma conjTranspose_smul_real {N : ℕ} (t : ℝ) (X : Matrix (Fin N) (Fin N) ℂ) :
    ((t : ℂ) • X)ᴴ = (t : ℂ) • Xᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

private lemma exp_skewHermitian_mem_unitary {N : ℕ} (Y : Matrix (Fin N) (Fin N) ℂ)
    (hY : Yᴴ = -Y) : NormedSpace.exp Y ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hY]
  have hcomm : Commute (-Y) Y := (Commute.refl Y).neg_left
  rw [← Matrix.exp_add_of_commute (-Y) Y hcomm, neg_add_cancel, NormedSpace.exp_zero]

private lemma det_exp_skewHermitian {N : ℕ} (Y : Matrix (Fin N) (Fin N) ℂ)
    (hY : Yᴴ = -Y) : (NormedSpace.exp Y).det = Complex.exp Y.trace := by
  let H : Matrix (Fin N) (Fin N) ℂ := Complex.I • Y
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp only [H, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_I]
    have hij := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) hY
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] at hij
    rw [hij]; ring
  set U : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hU_mul : U * Uᴴ = 1 := by
    have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hU_mul' : Uᴴ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  set d : Fin N → ℂ := fun j => (-Complex.I) * (hH.eigenvalues j : ℂ)
  have hH_spec : H = U * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem
  have hY_eq : Y = U * Matrix.diagonal d * Uᴴ := by
    have h1 : Y = (-Complex.I) • H := by
      simp [H, smul_smul]
    rw [h1, hH_spec, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext a b
    by_cases hab : a = b <;> simp [d, hab]
  let uUnit : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
    { val := U
      inv := Uᴴ
      val_inv := hU_mul
      inv_val := hU_mul' }
  have hexp_Y : NormedSpace.exp Y = U * Matrix.diagonal (fun j => Complex.exp (d j)) * Uᴴ := by
    rw [hY_eq]
    have hconj := Matrix.exp_units_conj uUnit (Matrix.diagonal d)
    change NormedSpace.exp (U * Matrix.diagonal d * Uᴴ) =
      U * NormedSpace.exp (Matrix.diagonal d) * Uᴴ at hconj
    rw [hconj, Matrix.exp_diagonal]
    congr 2
    congr 1
    rw [Pi.exp_def]
    funext j
    exact congrFun Complex.exp_eq_exp_ℂ.symm (d j)
  have hdet_U : U.det * Uᴴ.det = 1 := by
    rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
  have htr_Y : Y.trace = ∑ j : Fin N, d j := by
    rw [hY_eq, Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul, Matrix.trace_diagonal]
  rw [hexp_Y, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, htr_Y, Complex.exp_sum]
  calc U.det * (∏ j : Fin N, Complex.exp (d j)) * Uᴴ.det
      = (U.det * Uᴴ.det) * (∏ j : Fin N, Complex.exp (d j)) := by ring
    _ = 1 * (∏ j : Fin N, Complex.exp (d j)) := by rw [hdet_U]
    _ = ∏ j : Fin N, Complex.exp (d j) := one_mul _

private lemma exp_mem_suN_of_isInSuN {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (hX : IsInSuN X) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • X) ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  have hskew : ((t : ℂ) • X)ᴴ = -((t : ℂ) • X) := by
    rw [conjTranspose_smul_real, hX.1, smul_neg]
  refine ⟨exp_skewHermitian_mem_unitary _ hskew, ?_⟩
  rw [det_exp_skewHermitian _ hskew, Matrix.trace_smul, hX.2, smul_zero, Complex.exp_zero]

private lemma trace_eq_zero_of_exp_mem_suN {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (hskew : Xᴴ = -X)
    (hexp : ∀ t : ℝ, ∃ g : Matrix.specialUnitaryGroup (Fin N) ℂ,
      (g : Matrix (Fin N) (Fin N) ℂ) = NormedSpace.exp ((t : ℂ) • X)) :
    X.trace = 0 := by
  have htr_re : X.trace.re = 0 := by
    have h1 : star X.trace = -X.trace := by
      rw [← Matrix.trace_conjTranspose, hskew, Matrix.trace_neg]
    have hre := congrArg Complex.re h1
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
    linarith
  set s : ℝ := X.trace.im
  have htr_eq : X.trace = (s : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [s, htr_re]
  have hs0 : s = 0 := by
    by_contra hne
    obtain ⟨g, hg⟩ := hexp (Real.pi / (2 * s))
    have hdet1 : (NormedSpace.exp (((Real.pi / (2 * s) : ℝ) : ℂ) • X)).det = 1 := by
      rw [← hg]; exact (Matrix.mem_specialUnitaryGroup_iff.mp g.prop).2
    have hskewt : (((Real.pi / (2 * s) : ℝ) : ℂ) • X)ᴴ = -(((Real.pi / (2 * s) : ℝ) : ℂ) • X) := by
      rw [conjTranspose_smul_real, hskew, smul_neg]
    rw [det_exp_skewHermitian _ hskewt, Matrix.trace_smul, smul_eq_mul, htr_eq] at hdet1
    have harg : (((Real.pi / (2 * s) : ℝ) : ℂ) * ((s : ℂ) * Complex.I)) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hne
      push_cast
      field_simp [hsC]
    rw [harg, Complex.exp_mul_I] at hdet1
    have hcos : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
    have hsin : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
    rw [hcos, hsin, zero_add, one_mul] at hdet1
    have him := congrArg Complex.im hdet1
    simp at him
  rw [htr_eq, hs0, Complex.ofReal_zero, zero_mul]

/-! ### Part 2: `ConnectedSpace (Matrix.specialUnitaryGroup (Fin N) ℂ)` and non-Abelianness -/

private lemma suN_joined_mul {N : ℕ} {g₁ g₂ : Matrix.specialUnitaryGroup (Fin N) ℂ}
    (h₁ : Joined (1 : Matrix.specialUnitaryGroup (Fin N) ℂ) g₁)
    (h₂ : Joined (1 : Matrix.specialUnitaryGroup (Fin N) ℂ) g₂) :
    Joined (1 : Matrix.specialUnitaryGroup (Fin N) ℂ) (g₁ * g₂) := by
  rcases h₁ with ⟨p₁⟩
  rcases h₂ with ⟨p₂⟩
  refine ⟨{
    toFun := fun t => p₁ t * p₂ t
    continuous_toFun := p₁.continuous.mul p₂.continuous
    source' := by simp [p₁.source, p₂.source]
    target' := by simp [p₁.target, p₂.target]
  }⟩

private lemma suN_joined_inv {N : ℕ} {g : Matrix.specialUnitaryGroup (Fin N) ℂ}
    (h : Joined (1 : Matrix.specialUnitaryGroup (Fin N) ℂ) g) :
    Joined (1 : Matrix.specialUnitaryGroup (Fin N) ℂ) g⁻¹ := by
  rcases h with ⟨p⟩
  refine ⟨{
    toFun := fun t => (p t)⁻¹
    continuous_toFun := p.continuous.inv
    source' := by simp [p.source]
    target' := by simp [p.target]
  }⟩

private def embedSU2Mat {N : ℕ} (i j : Fin N) (a b : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun r c =>
    if r = i ∧ c = i then a
    else if r = i ∧ c = j then -star b
    else if r = j ∧ c = i then b
    else if r = j ∧ c = j then star a
    else if r = c then 1 else 0

private lemma embedSU2Mat_mem_suN {N : ℕ} {i j : Fin N} (hij : i ≠ j) {a b : ℂ}
    (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    embedSU2Mat i j a b ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  have hnormC : star a * a + star b * b = 1 := by
    have h1 : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : star b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h2, ← Complex.ofReal_add, hab, Complex.ofReal_one]
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    ext r c
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ k : Fin N,
        (embedSU2Mat i j a b)ᴴ r k * embedSU2Mat i j a b k c =
        star (embedSU2Mat i j a b k r) * embedSU2Mat i j a b k c := fun _ => rfl
    simp_rw [hterm]
    by_cases hr_i : r = i
    · subst r
      have hsum : ∑ k : Fin N, star (embedSU2Mat i j a b k i) * embedSU2Mat i j a b k c =
          star (embedSU2Mat i j a b i i) * embedSU2Mat i j a b i c +
          star (embedSU2Mat i j a b j i) * embedSU2Mat i j a b j c := by
        rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hij]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [embedSU2Mat, hk.1, hk.2]
      rw [hsum]
      by_cases hc_i : c = i
      · subst c
        simp only [embedSU2Mat, hij, hij.symm, and_true, and_false, ↓reduceIte]
        exact hnormC
      · by_cases hc_j : c = j
        · subst c; simp [embedSU2Mat, hij, hij.symm]; ring
        · simp [embedSU2Mat, hij, hij.symm, hc_i, hc_j, Ne.symm hc_i, Ne.symm hc_j]
    · by_cases hr_j : r = j
      · subst r
        have hsum : ∑ k : Fin N, star (embedSU2Mat i j a b k j) * embedSU2Mat i j a b k c =
            star (embedSU2Mat i j a b i j) * embedSU2Mat i j a b i c +
            star (embedSU2Mat i j a b j j) * embedSU2Mat i j a b j c := by
          rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hij]
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [embedSU2Mat, hk.1, hk.2]
        rw [hsum]
        by_cases hc_i : c = i
        · subst c; simp [embedSU2Mat, hij, hij.symm]; ring
        · by_cases hc_j : c = j
          · subst c
            simp only [embedSU2Mat, hij.symm, and_true, and_false,
              ↓reduceIte, star_neg, star_star, mul_neg, neg_mul, neg_neg]
            linear_combination hnormC
          · simp [embedSU2Mat, hij, hij.symm, hc_i, hc_j, Ne.symm hc_i, Ne.symm hc_j]
      · rw [Finset.sum_eq_single r]
        · by_cases hrc : r = c
          · subst c; simp [embedSU2Mat, hr_i, hr_j]
          · simp [embedSU2Mat, hr_i, hr_j, hrc]
        · intro k _ hkr
          simp [embedSU2Mat, hr_i, hr_j, hkr]
        · intro h; exact (h (Finset.mem_univ r)).elim
  · rw [Matrix.det_apply]
    have hsub : ({1, Equiv.swap i j} : Finset (Equiv.Perm (Fin N))) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · have hne_perm : (1 : Equiv.Perm (Fin N)) ≠ Equiv.swap i j := by
        intro h
        have hi := congrArg (fun σ : Equiv.Perm (Fin N) => σ i) h
        simp [Equiv.swap_apply_left] at hi
        exact hij hi
      rw [Finset.sum_pair hne_perm]
      have h1 : ∏ k : Fin N, embedSU2Mat i j a b ((1 : Equiv.Perm (Fin N)) k) k = a * star a := by
        rw [← Finset.prod_subset (s₁ := {i, j}) (Finset.subset_univ _)]
        · rw [Finset.prod_pair hij]; simp [embedSU2Mat, hij.symm]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [embedSU2Mat, hk.1, hk.2]
      have h2 : ∏ k : Fin N, embedSU2Mat i j a b (Equiv.swap i j k) k = b * (-star b) := by
        rw [← Finset.prod_subset (s₁ := {i, j}) (Finset.subset_univ _)]
        · rw [Finset.prod_pair hij]
          simp [embedSU2Mat, hij, hij.symm, Equiv.swap_apply_left, Equiv.swap_apply_right]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
          simp [embedSU2Mat, hk.1, hk.2]
      rw [Equiv.Perm.sign_one, Equiv.Perm.sign_swap hij, h1, h2]
      change (1 : ℤ) • (a * star a) + (-1 : ℤ) • (b * -star b) = 1
      simp only [one_zsmul, neg_smul, mul_neg, neg_neg]
      linear_combination hnormC
    · intro σ _ hσ
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ
      suffices hzero : ∏ k : Fin N, embedSU2Mat i j a b (σ k) k = 0 by
        rw [hzero, smul_zero]
      by_cases hfix : ∀ k : Fin N, k ≠ i → k ≠ j → σ k = k
      · exfalso
        have hσi : σ i = i ∨ σ i = j := by
          by_contra h
          push Not at h
          have h1 := hfix (σ i) h.1 h.2
          have h2 : σ i = i := σ.injective h1
          exact h.1 h2
        rcases hσi with h1 | h1
        · apply hσ.1
          apply Equiv.ext; intro k
          by_cases hki : k = i
          · subst k; exact h1
          · by_cases hkj : k = j
            · subst k
              by_contra hne
              have hσj_ne_i : σ j ≠ i := fun heq => hij.symm (σ.injective (heq.trans h1.symm))
              have h2 := hfix (σ j) hσj_ne_i hne
              exact hne (σ.injective h2)
            · exact hfix k hki hkj
        · apply hσ.2
          apply Equiv.ext; intro k
          by_cases hki : k = i
          · subst k; rw [Equiv.swap_apply_left]; exact h1
          · by_cases hkj : k = j
            · subst k; rw [Equiv.swap_apply_right]
              by_contra hne
              have hσj_ne_j : σ j ≠ j := fun heq => hij.symm (σ.injective (heq.trans h1.symm))
              have h2 := hfix (σ j) hne hσj_ne_j
              exact hσj_ne_j (σ.injective h2)
            · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]; exact hfix k hki hkj
      · push Not at hfix
        rcases hfix with ⟨k, hki, hkj, hne⟩
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        simp [embedSU2Mat, hki, hkj, hne]

private def embedSU2 {N : ℕ} {i j : Fin N} (hij : i ≠ j) (a b : ℂ)
    (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : Matrix.specialUnitaryGroup (Fin N) ℂ :=
  ⟨embedSU2Mat i j a b, embedSU2Mat_mem_suN hij hab⟩

private lemma embedSU2_diag_joined {N : ℕ} {i j : Fin N} (hij : i ≠ j) (φ : ℝ) :
    Joined (1 : Matrix.specialUnitaryGroup (Fin N) ℂ)
      (embedSU2 hij (Complex.exp ((φ : ℂ) * Complex.I)) 0
        (by simp [Complex.norm_exp_ofReal_mul_I])) := by
  let γ : unitInterval → Matrix.specialUnitaryGroup (Fin N) ℂ := fun t =>
    embedSU2 hij (Complex.exp ((((t : ℝ) * φ : ℝ) : ℂ) * Complex.I)) 0
      (by
        have h1 : ‖Complex.exp ((((t : ℝ) * φ : ℝ) : ℂ) * Complex.I)‖ = 1 :=
          Complex.norm_exp_ofReal_mul_I ((t : ℝ) * φ)
        rw [h1]; norm_num)
  refine ⟨{
    toFun := γ
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun r => continuous_pi fun c => ?_
      dsimp only [γ, embedSU2, embedSU2Mat]
      split_ifs
      · exact Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_subtype_val.mul continuous_const)).mul
            continuous_const)
      · exact continuous_const
      · exact continuous_const
      · exact continuous_star.comp (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_subtype_val.mul continuous_const)).mul
            continuous_const))
      · exact continuous_const
      · exact continuous_const
    source' := by
      apply Subtype.ext; ext r c
      simp only [γ, embedSU2, embedSU2Mat, Set.Icc.coe_zero, zero_mul, Complex.ofReal_zero,
        Complex.exp_zero, star_zero, neg_zero, star_one]
      split_ifs <;> simp_all
    target' := by
      apply Subtype.ext; ext r c
      simp [γ, embedSU2]
  }⟩

private lemma embedSU2_rot_joined {N : ℕ} {i j : Fin N} (hij : i ≠ j) (θ : ℝ) :
    Joined (1 : Matrix.specialUnitaryGroup (Fin N) ℂ)
      (embedSU2 hij ((Real.cos θ : ℝ) : ℂ) ((Real.sin θ : ℝ) : ℂ)
        (by
          rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              sq_abs, sq_abs]
          exact Real.cos_sq_add_sin_sq θ)) := by
  let γ : unitInterval → Matrix.specialUnitaryGroup (Fin N) ℂ := fun t =>
    embedSU2 hij ((Real.cos ((t : ℝ) * θ) : ℝ) : ℂ) ((Real.sin ((t : ℝ) * θ) : ℝ) : ℂ)
      (by
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            sq_abs, sq_abs]
        exact Real.cos_sq_add_sin_sq _)
  refine ⟨{
    toFun := γ
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun r => continuous_pi fun c => ?_
      dsimp only [γ, embedSU2, embedSU2Mat]
      split_ifs
      · exact Complex.continuous_ofReal.comp (Real.continuous_cos.comp
          (continuous_subtype_val.mul continuous_const))
      · exact continuous_neg.comp (continuous_star.comp
          (Complex.continuous_ofReal.comp (Real.continuous_sin.comp
            (continuous_subtype_val.mul continuous_const))))
      · exact Complex.continuous_ofReal.comp (Real.continuous_sin.comp
          (continuous_subtype_val.mul continuous_const))
      · exact continuous_star.comp (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
          (continuous_subtype_val.mul continuous_const)))
      · exact continuous_const
      · exact continuous_const
    source' := by
      apply Subtype.ext; ext r c
      simp only [γ, embedSU2, embedSU2Mat, Set.Icc.coe_zero, zero_mul, Real.cos_zero,
        Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, star_zero, neg_zero, star_one]
      split_ifs <;> simp_all
    target' := by
      apply Subtype.ext; ext r c
      simp [γ, embedSU2]
  }⟩

private lemma embedSU2_joined {N : ℕ} {i j : Fin N} (hij : i ≠ j) (a b : ℂ)
    (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    Joined (1 : Matrix.specialUnitaryGroup (Fin N) ℂ) (embedSU2 hij a b hab) := by
  have ha_le1 : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, sq_nonneg ‖b‖]
  have ha_ge : -1 ≤ ‖a‖ := by linarith [norm_nonneg a]
  set θ : ℝ := Real.arccos ‖a‖
  have hcos : Real.cos θ = ‖a‖ := Real.cos_arccos ha_ge ha_le1
  have hsin : Real.sin θ = ‖b‖ := by
    have h1 := Real.sin_arccos ‖a‖
    have h2 : 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 := by linarith
    rw [h2, Real.sqrt_sq (norm_nonneg b)] at h1
    exact h1
  set φ₁ : ℝ := Complex.arg a
  set φ₂ : ℝ := Complex.arg b
  have ha_pol : ((Real.cos θ : ℝ) : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) = a := by
    rw [hcos]; exact Complex.norm_mul_exp_arg_mul_I a
  have hb_pol : ((Real.sin θ : ℝ) : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I) = b := by
    rw [hsin]; exact Complex.norm_mul_exp_arg_mul_I b
  set φ : ℝ := (φ₁ - φ₂) / 2
  set ψ : ℝ := (φ₁ + φ₂) / 2
  let D1 := embedSU2 hij (Complex.exp ((φ : ℂ) * Complex.I)) 0
    (by simp [Complex.norm_exp_ofReal_mul_I])
  let R := embedSU2 hij ((Real.cos θ : ℝ) : ℂ) ((Real.sin θ : ℝ) : ℂ)
    (by
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq θ)
  let D2 := embedSU2 hij (Complex.exp ((ψ : ℂ) * Complex.I)) 0
    (by simp [Complex.norm_exp_ofReal_mul_I])
  have hfac : embedSU2 hij a b hab = D1 * R * D2 := by
    apply Subtype.ext; ext r c
    change embedSU2Mat i j a b r c = ((D1.1 * R.1) * D2.1) r c
    have hexp_star : ∀ t : ℝ, star (Complex.exp ((t : ℂ) * Complex.I)) =
        Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
      intro t
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal]
    have hDR_ij : ∀ x y : Fin N, (D1.1 * R.1) x y =
        if x = i ∧ y = i then Complex.exp ((φ : ℂ) * Complex.I) * (Real.cos θ : ℂ)
        else if x = i ∧ y = j then -(Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin θ : ℂ))
        else if x = j ∧ y = i then Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * (Real.sin θ : ℂ)
        else if x = j ∧ y = j then Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * (Real.cos θ : ℂ)
        else if x = y then 1 else 0 := by
      intro x y
      rw [Matrix.mul_apply]
      by_cases hxi : x = i
      · subst x
        rw [Finset.sum_eq_single i]
        · dsimp only [D1, R, embedSU2, embedSU2Mat]
          by_cases hyi : y = i
          · subst y; simp only [and_true, ↓reduceIte]
          · by_cases hyj : y = j
            · subst y
              simp only [hij.symm, and_true, and_false, ↓reduceIte,
                Complex.star_def, Complex.conj_ofReal, mul_neg]
            · simp only [hyi, hyj, Ne.symm hyi, and_false, ↓reduceIte, mul_zero]
        · intro k _ hki; simp [D1, embedSU2, embedSU2Mat, hki, Ne.symm hki, hij]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · by_cases hxj : x = j
        · subst x
          rw [Finset.sum_eq_single j]
          · dsimp only [D1, R, embedSU2, embedSU2Mat]
            by_cases hyi : y = i
            · subst y
              simp only [hij, hij.symm, and_true, and_false, ↓reduceIte, hexp_star]
            · by_cases hyj : y = j
              · subst y
                simp only [hij.symm, and_true, and_false, ↓reduceIte,
                  hexp_star, Complex.star_def, Complex.conj_ofReal]
              · simp only [hij.symm, hyi, hyj, Ne.symm hyj, and_false, ↓reduceIte, mul_zero]
          · intro k _ hkj; simp [D1, embedSU2, embedSU2Mat, hkj, Ne.symm hkj, hij.symm]
          · intro h; exact (h (Finset.mem_univ j)).elim
        · rw [Finset.sum_eq_single x]
          · by_cases hxy : x = y
            · subst y; simp [D1, R, embedSU2, embedSU2Mat, hxi, hxj]
            · simp [D1, R, embedSU2, embedSU2Mat, hxi, hxj, hxy]
          · intro k _ hkx; simp [D1, embedSU2, embedSU2Mat, hxi, hxj, Ne.symm hkx]
          · intro h; exact (h (Finset.mem_univ x)).elim
    have hsum_ij : ∀ x y : Fin N, ((D1.1 * R.1) * D2.1) x y =
        (D1.1 * R.1) x y * D2.1 y y := by
      intro x y
      rw [Matrix.mul_apply, Finset.sum_eq_single y]
      · intro k _ hky
        have hz : D2.1 k y = 0 := by
          dsimp only [D2, embedSU2, embedSU2Mat]
          split_ifs <;> simp_all
        rw [hz, mul_zero]
      · intro h; exact (h (Finset.mem_univ y)).elim
    rw [hsum_ij r c, hDR_ij r c]
    have hD2_i : D2.1 i i = Complex.exp ((ψ : ℂ) * Complex.I) := by
      simp [D2, embedSU2, embedSU2Mat]
    have hD2_j : D2.1 j j = Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) := by
      simp [D2, embedSU2, embedSU2Mat, hij.symm, hexp_star]
    by_cases hri : r = i
    · subst r
      by_cases hci : c = i
      · subst c
        simp only [embedSU2Mat, true_and, ↓reduceIte, hD2_i]
        have hsum_ang : (φ : ℂ) * Complex.I + (ψ : ℂ) * Complex.I = (φ₁ : ℂ) * Complex.I := by
          dsimp only [φ, ψ]; push_cast; ring
        calc a = (Real.cos θ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) := ha_pol.symm
          _ = (Real.cos θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I + (ψ : ℂ) * Complex.I) := by
              rw [hsum_ang]
          _ = Complex.exp ((φ : ℂ) * Complex.I) * (Real.cos θ : ℂ) *
                Complex.exp ((ψ : ℂ) * Complex.I) := by rw [Complex.exp_add]; ring
      · by_cases hcj : c = j
        · subst c
          simp only [embedSU2Mat, hij.symm, and_true, and_false, ↓reduceIte, hD2_j]
          have hsub_ang : (φ : ℂ) * Complex.I + ((-ψ : ℝ) : ℂ) * Complex.I =
              ((-φ₂ : ℝ) : ℂ) * Complex.I := by
            dsimp only [φ, ψ]; push_cast; ring
          calc -star b
              = -star ((Real.sin θ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I)) := by rw [hb_pol]
            _ = -((Real.sin θ : ℂ) * Complex.exp (((-φ₂ : ℝ) : ℂ) * Complex.I)) := by
                rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
                    hexp_star, mul_comm]
            _ = -(Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin θ : ℂ)) *
                  Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) := by
                rw [← hsub_ang, Complex.exp_add]; ring
        · simp [embedSU2Mat, hij, hci, hcj, Ne.symm hci]
    · by_cases hrj : r = j
      · subst r
        by_cases hci : c = i
        · subst c
          simp only [embedSU2Mat, hij, hij.symm, and_true, and_false, ↓reduceIte, hD2_i]
          have hsub_ang : ((-φ : ℝ) : ℂ) * Complex.I + (ψ : ℂ) * Complex.I =
              (φ₂ : ℂ) * Complex.I := by
            dsimp only [φ, ψ]; push_cast; ring
          calc b = (Real.sin θ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I) := hb_pol.symm
            _ = (Real.sin θ : ℂ) *
                  Complex.exp (((-φ : ℝ) : ℂ) * Complex.I + (ψ : ℂ) * Complex.I) := by
                rw [hsub_ang]
            _ = Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * (Real.sin θ : ℂ) *
                  Complex.exp ((ψ : ℂ) * Complex.I) := by rw [Complex.exp_add]; ring
        · by_cases hcj : c = j
          · subst c
            simp only [embedSU2Mat, hij.symm, and_true, and_false, ↓reduceIte, hD2_j]
            have hsum_ang : ((-φ : ℝ) : ℂ) * Complex.I + ((-ψ : ℝ) : ℂ) * Complex.I =
                ((-φ₁ : ℝ) : ℂ) * Complex.I := by
              dsimp only [φ, ψ]; push_cast; ring
            calc star a
                = star ((Real.cos θ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)) := by rw [ha_pol]
              _ = (Real.cos θ : ℂ) * Complex.exp (((-φ₁ : ℝ) : ℂ) * Complex.I) := by
                  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
                      hexp_star, mul_comm]
              _ = Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * (Real.cos θ : ℂ) *
                    Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) := by
                  rw [← hsum_ang, Complex.exp_add]; ring
          · simp [embedSU2Mat, hij.symm, hci, hcj, Ne.symm hcj]
      · by_cases hrc : r = c
        · subst c
          have hD2_r : D2.1 r r = 1 := by simp [D2, embedSU2, embedSU2Mat, hri, hrj]
          simp [embedSU2Mat, hri, hrj, hD2_r]
        · simp [embedSU2Mat, hri, hrj, hrc]
  rw [hfac]
  exact suN_joined_mul (suN_joined_mul (embedSU2_diag_joined hij φ) (embedSU2_rot_joined hij θ))
    (embedSU2_diag_joined hij ψ)

private lemma embedSU2_mul_apply {N : ℕ} {i j : Fin N} (hij : i ≠ j) {a b : ℂ}
    (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (M : Matrix (Fin N) (Fin N) ℂ) (r c : Fin N) :
    ((embedSU2 hij a b hab).1 * M) r c =
      if r = i then a * M i c - star b * M j c
      else if r = j then b * M i c + star a * M j c
      else M r c := by
  rw [Matrix.mul_apply]
  by_cases hri : r = i
  · subst r
    rw [ite_eq_left rfl]
    rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hij]
      simp [embedSU2, embedSU2Mat, hij.symm]; ring
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [embedSU2, embedSU2Mat, hk.1, hk.2, Ne.symm hk.1]
  · rw [ite_eq_right_iff.mpr fun h => (hri h).elim]
    by_cases hrj : r = j
    · subst r
      rw [ite_eq_left rfl]
      rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hij]
        simp [embedSU2, embedSU2Mat, hij, hij.symm]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [embedSU2, embedSU2Mat, hk.1, hk.2, Ne.symm hk.2]
    · rw [ite_eq_right_iff.mpr fun h => (hrj h).elim, Finset.sum_eq_single r]
      · simp [embedSU2, embedSU2Mat, hri, hrj]
      · intro k _ hkr
        simp [embedSU2, embedSU2Mat, hri, hrj, Ne.symm hkr]
      · intro h; exact (h (Finset.mem_univ r)).elim

private lemma suN_diag_joined {N : ℕ} (hN : 2 ≤ N)
    (g : Matrix.specialUnitaryGroup (Fin N) ℂ)
    (hdiag : ∀ r c : Fin N, r ≠ c → g.1 r c = 0) :
    Joined (1 : Matrix.specialUnitaryGroup (Fin N) ℂ) g := by
  let last : Fin N := ⟨N - 1, by omega⟩
  have hunit : ∀ k : Fin N, ‖g.1 k k‖ = 1 := by
    intro k
    have hU := Matrix.mem_unitaryGroup_iff'.mp g.prop.1
    rw [Matrix.star_eq_conjTranspose] at hU
    have hkk : (g.1ᴴ * g.1) k k = 1 := by rw [hU]; simp
    rw [Matrix.mul_apply, Finset.sum_eq_single k] at hkk
    · have hre := congrArg Complex.re hkk
      simp only [Matrix.conjTranspose_apply, Complex.one_re, Complex.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im] at hre
      have hsq : ‖g.1 k k‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; linarith
      nlinarith [norm_nonneg (g.1 k k)]
    · intro r _ hrk
      rw [hdiag r k hrk, mul_zero]
    · intro h; exact (h (Finset.mem_univ k)).elim
  let θ : Fin N → ℝ := fun k =>
    if k = last then -(∑ m ∈ Finset.univ.erase last, Complex.arg (g.1 m m))
    else Complex.arg (g.1 k k)
  have hθ_sum : ∑ k : Fin N, θ k = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    have hrest : ∑ k ∈ Finset.univ.erase last, θ k =
        ∑ k ∈ Finset.univ.erase last, Complex.arg (g.1 k k) :=
      Finset.sum_congr rfl fun k hk => by simp [θ, Finset.ne_of_mem_erase hk]
    rw [hrest]
    simp [θ]
  have hg_exp : ∀ k : Fin N, g.1 k k = Complex.exp ((θ k : ℂ) * Complex.I) := by
    have hne_last : ∀ k : Fin N, k ≠ last → g.1 k k = Complex.exp ((θ k : ℂ) * Complex.I) := by
      intro k hk
      simp only [θ, ite_eq_right_iff.mpr fun h => (hk h).elim]
      have h1 := Complex.norm_mul_exp_arg_mul_I (g.1 k k)
      rw [hunit k, Complex.ofReal_one, one_mul] at h1
      exact h1.symm
    intro k
    by_cases hkl : k = last
    · subst k
      have hdet1 : g.1.det = 1 := g.prop.2
      have hdiag_eq : g.1 = Matrix.diagonal (fun r => g.1 r r) := by
        ext r c
        by_cases hrc : r = c
        · subst c; simp
        · rw [hdiag r c hrc, Matrix.diagonal_apply_ne _ hrc]
      rw [hdiag_eq, Matrix.det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ last)] at hdet1
      have hprod_eq : ∏ r ∈ Finset.univ.erase last, g.1 r r =
          Complex.exp (((∑ r ∈ Finset.univ.erase last, Complex.arg (g.1 r r) : ℝ) : ℂ) * Complex.I) := by
        have h1 : ∏ r ∈ Finset.univ.erase last, g.1 r r =
            ∏ r ∈ Finset.univ.erase last, Complex.exp ((Complex.arg (g.1 r r) : ℂ) * Complex.I) :=
          Finset.prod_congr rfl fun r hr => by
            have := hne_last r (Finset.ne_of_mem_erase hr)
            simpa [θ, Finset.ne_of_mem_erase hr] using this
        rw [h1, ← Complex.exp_sum, ← Finset.sum_mul, Complex.ofReal_sum]
      rw [hprod_eq] at hdet1
      have hinv := congrArg (· * Complex.exp ((θ last : ℂ) * Complex.I)) hdet1
      rw [one_mul, mul_assoc, ← Complex.exp_add] at hinv
      have hzero_arg :
          (((∑ r ∈ Finset.univ.erase last, Complex.arg (g.1 r r) : ℝ) : ℂ) * Complex.I +
            (θ last : ℂ) * Complex.I) = 0 := by
        simp only [θ, ↓reduceIte, Complex.ofReal_neg]; ring
      rw [hzero_arg, Complex.exp_zero, mul_one] at hinv
      exact hinv
    · exact hne_last k hkl
  let γ : unitInterval → Matrix.specialUnitaryGroup (Fin N) ℂ := fun t =>
    ⟨Matrix.diagonal (fun k => Complex.exp ((((t : ℝ) * θ k : ℝ) : ℂ) * Complex.I)), by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff']
        ext r c
        rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        by_cases hrc : r = c
        · subst c
          simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Matrix.one_apply_eq]
          rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
          have h0 : starRingEnd ℂ ((((t : ℝ) * θ r : ℝ) : ℂ) * Complex.I) +
              ((((t : ℝ) * θ r : ℝ) : ℂ) * Complex.I) = 0 := by
            simp [Complex.conj_ofReal]
          rw [h0, Complex.exp_zero]
        · simp [Matrix.diagonal_apply_ne, hrc, Matrix.one_apply_ne]
      · rw [Matrix.det_diagonal, ← Complex.exp_sum]
        have hsum0 : ∑ k : Fin N, ((((t : ℝ) * θ k : ℝ) : ℂ) * Complex.I) = 0 := by
          have h1 : ∑ k : Fin N, ((((t : ℝ) * θ k : ℝ) : ℂ) * Complex.I) =
              ((t : ℝ) : ℂ) * ((∑ k : Fin N, θ k : ℝ) : ℂ) * Complex.I := by
            rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by push_cast; ring
          rw [h1, hθ_sum, Complex.ofReal_zero, mul_zero, zero_mul]
        rw [hsum0, Complex.exp_zero]⟩
  refine ⟨{
    toFun := γ
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun r => continuous_pi fun c => ?_
      by_cases hrc : r = c
      · subst c
        have hfun : (fun a : unitInterval => (γ a).1 r r) =
            fun a : unitInterval => Complex.exp (((a : ℝ) : ℂ) * (θ r : ℂ) * Complex.I) := by
          funext a; simp [γ]
        rw [hfun]
        exact Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const).mul
            continuous_const)
      · have hfun : (fun a : unitInterval => (γ a).1 r c) = fun _ => 0 := by
          funext a; simp [γ, Matrix.diagonal_apply_ne, hrc]
        rw [hfun]
        exact continuous_const
    source' := by
      apply Subtype.ext; ext r c
      by_cases hrc : r = c
      · subst c; simp [γ]
      · simp [γ, Matrix.diagonal_apply_ne, hrc, Matrix.one_apply_ne]
    target' := by
      apply Subtype.ext; ext r c
      by_cases hrc : r = c
      · subst c; simp [γ, hg_exp]
      · rw [hdiag r c hrc]; simp [γ, Matrix.diagonal_apply_ne, hrc]
  }⟩

private lemma suN_connected (N : ℕ) (hN : 2 ≤ N) :
    ConnectedSpace (Matrix.specialUnitaryGroup (Fin N) ℂ) := by
  have hjoined_one : ∀ g : Matrix.specialUnitaryGroup (Fin N) ℂ,
      Joined (1 : Matrix.specialUnitaryGroup (Fin N) ℂ) g := by
    intro g
    suffices hred : ∀ k : ℕ, k ≤ N →
        ∃ q : Matrix.specialUnitaryGroup (Fin N) ℂ,
          Joined 1 q ∧
          ∀ c : Fin N, c.val < k → ∀ r : Fin N, c.val < r.val → (q * g).1 r c = 0 by
      obtain ⟨q, hq_join, htri⟩ := hred N le_rfl
      set h : Matrix.specialUnitaryGroup (Fin N) ℂ := q * g
      have hdiag : ∀ r c : Fin N, r ≠ c → h.1 r c = 0 := by
        have hcol_diag : ∀ k : ℕ, ∀ c : Fin N, c.val < k → ∀ r : Fin N, r ≠ c → h.1 r c = 0 := by
          intro k
          induction k with
          | zero => intro c hc; omega
          | succ m ih =>
            intro c hc r hrc
            by_cases hcm : c.val < m
            · exact ih c hcm r hrc
            · have hceq : c.val = m := by omega
              by_cases hgt : c.val < r.val
              · exact htri c (by omega) r hgt
              · have hlt : r.val < c.val := by
                  have hne : r.val ≠ c.val := fun heq => hrc (Fin.ext heq)
                  omega
                have hUr := Matrix.mem_unitaryGroup_iff.mp h.prop.1
                rw [Matrix.star_eq_conjTranspose] at hUr
                have hUc := Matrix.mem_unitaryGroup_iff'.mp h.prop.1
                rw [Matrix.star_eq_conjTranspose] at hUc
                have hrr_row : (h.1 * h.1ᴴ) r r = 1 := by rw [hUr]; simp
                have hrr_col : (h.1ᴴ * h.1) r r = 1 := by rw [hUc]; simp
                have hnorm_rr : ‖h.1 r r‖ ^ 2 = 1 := by
                  rw [Matrix.mul_apply, Finset.sum_eq_single r] at hrr_col
                  · have hre := congrArg Complex.re hrr_col
                    simp only [Matrix.conjTranspose_apply, Complex.one_re, Complex.star_def,
                      Complex.mul_re, Complex.conj_re, Complex.conj_im] at hre
                    rw [Complex.sq_norm, Complex.normSq_apply]; linarith
                  · intro s _ hsr
                    rw [ih r (by omega) s hsr, mul_zero]
                  · intro hm; exact (hm (Finset.mem_univ r)).elim
                have hrow_re := congrArg Complex.re hrr_row
                rw [Matrix.mul_apply, Complex.one_re, Complex.re_sum] at hrow_re
                have hpair : (h.1 r r * h.1ᴴ r r).re + (h.1 r c * h.1ᴴ c r).re ≤
                    ∑ s : Fin N, (h.1 r s * h.1ᴴ s r).re := by
                  rw [← Finset.sum_pair (f := fun s : Fin N => (h.1 r s * h.1ᴴ s r).re) hrc]
                  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ => by
                    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re,
                      Complex.conj_re, Complex.conj_im]
                    nlinarith [sq_nonneg (h.1 r s).re, sq_nonneg (h.1 r s).im]
                have h1 : (h.1 r r * h.1ᴴ r r).re = ‖h.1 r r‖ ^ 2 := by
                  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re,
                    Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]; ring
                have h2 : (h.1 r c * h.1ᴴ c r).re = ‖h.1 r c‖ ^ 2 := by
                  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re,
                    Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]; ring
                have hrc0 : ‖h.1 r c‖ ^ 2 ≤ 0 := by linarith
                have hrc_norm : ‖h.1 r c‖ = 0 := by nlinarith [norm_nonneg (h.1 r c)]
                exact norm_eq_zero.mp hrc_norm
        exact fun r c hrc => hcol_diag N c c.isLt r hrc
      have hh_join : Joined 1 h := suN_diag_joined hN h hdiag
      have hg_eq : g = q⁻¹ * h := by simp [h]
      rw [hg_eq]
      exact suN_joined_mul (suN_joined_inv hq_join) hh_join
    intro k
    induction k with
    | zero => intro _; exact ⟨1, Joined.refl 1, fun c hc => by omega⟩
    | succ m ih =>
      intro hmN
      obtain ⟨q₀, hq₀_join, hq₀_tri⟩ := ih (Nat.le_of_succ_le hmN)
      let col : Fin N := ⟨m, hmN⟩
      have hcol_val : col.val = m := rfl
      suffices hcol : ∀ s : ℕ, s ≤ N →
          ∃ q : Matrix.specialUnitaryGroup (Fin N) ℂ,
            Joined 1 q ∧
            (∀ c : Fin N, c.val < m → ∀ r : Fin N, c.val < r.val → (q * g).1 r c = 0) ∧
            (∀ r : Fin N, m < r.val → r.val < s → (q * g).1 r col = 0) by
        obtain ⟨q, hq_join, hprev, hcurr⟩ := hcol N le_rfl
        refine ⟨q, hq_join, fun c hc r hrc => ?_⟩
        by_cases hcm : c.val < m
        · exact hprev c hcm r hrc
        · have hc_eq : c = col := Fin.ext (by omega)
          rw [hc_eq]
          exact hcurr r (by omega) r.isLt
      intro s
      induction s with
      | zero => intro _; exact ⟨q₀, hq₀_join, hq₀_tri, fun r _ hr0 => by omega⟩
      | succ t iht =>
        intro htN
        obtain ⟨q₁, hq₁_join, hprev₁, hcurr₁⟩ := iht (Nat.le_of_succ_le htN)
        by_cases htm : m < t
        · let row : Fin N := ⟨t, htN⟩
          have hrow_val : row.val = t := rfl
          have hne : col ≠ row := fun heq => by
            have := congrArg Fin.val heq; omega
          set u : ℂ := (q₁ * g).1 col col
          set v : ℂ := (q₁ * g).1 row col
          by_cases hv0 : v = 0
          · refine ⟨q₁, hq₁_join, hprev₁, fun r hmr hrt => ?_⟩
            by_cases hrt' : r.val < t
            · exact hcurr₁ r hmr hrt'
            · have hr_eq : r = row := Fin.ext (by omega)
              rw [hr_eq]; exact hv0
          · set ρ : ℝ := Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2)
            have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by
              have : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
              linarith [sq_nonneg ‖u‖])
            set a : ℂ := star u / (ρ : ℂ)
            set b : ℂ := -(v / (ρ : ℂ))
            have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
              have hρ_sq : ρ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
              have ha_n : ‖a‖ = ‖u‖ / ρ := by
                simp [a, Real.norm_of_nonneg (le_of_lt hρ_pos)]
              have hb_n : ‖b‖ = ‖v‖ / ρ := by
                simp [b, Real.norm_of_nonneg (le_of_lt hρ_pos)]
              rw [ha_n, hb_n, div_pow, div_pow, ← add_div, ← hρ_sq,
                  div_self (ne_of_gt (sq_pos_of_pos hρ_pos))]
            let G := embedSU2 hne a b hab
            refine ⟨G * q₁, suN_joined_mul (embedSU2_joined hne a b hab) hq₁_join, ?_, ?_⟩
            · intro c hcm r hcr
              have hmul : ((G * q₁) * g).1 r c = (G.1 * (q₁ * g).1) r c := by
                rw [mul_assoc]; rfl
              rw [hmul, embedSU2_mul_apply hne hab]
              split_ifs
              · rw [hprev₁ c hcm col (by omega), hprev₁ c hcm row (by omega)]; ring
              · rw [hprev₁ c hcm col (by omega), hprev₁ c hcm row (by omega)]; ring
              · exact hprev₁ c hcm r hcr
            · intro r hmr hrt
              have hmul : ((G * q₁) * g).1 r col = (G.1 * (q₁ * g).1) r col := by
                rw [mul_assoc]; rfl
              rw [hmul, embedSU2_mul_apply hne hab]
              have hrc_ne : r ≠ col := fun heq => by
                have := congrArg Fin.val heq; omega
              rw [ite_eq_right_iff.mpr fun h => (hrc_ne h).elim]
              by_cases hr_row : r = row
              · rw [ite_eq_left hr_row]
                have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hρ_pos)
                change b * u + star a * v = 0
                dsimp only [a, b]
                rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
                field_simp [hρC]; ring
              · rw [ite_eq_right_iff.mpr fun h => (hr_row h).elim]
                have hrt' : r.val < t := by
                  have hne_val : r.val ≠ t := fun heq => hr_row (Fin.ext heq)
                  omega
                exact hcurr₁ r hmr hrt'
        · refine ⟨q₁, hq₁_join, hprev₁, fun r hmr hrt => ?_⟩
          omega
  have hpath : PathConnectedSpace (Matrix.specialUnitaryGroup (Fin N) ℂ) :=
    { nonempty := ⟨1⟩
      joined := fun x y => (hjoined_one x).symm.trans (hjoined_one y) }
  exact hpath.connectedSpace

private lemma suN_nonabelian (N : ℕ) (hN : 2 ≤ N) :
    ∃ a b : Matrix.specialUnitaryGroup (Fin N) ℂ, a * b ≠ b * a := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by
    have := congrArg Fin.val h; simp [i0, i1] at this
  let a := embedSU2 h01 Complex.I 0 (by simp)
  let b := embedSU2 h01 0 1 (by simp)
  refine ⟨a, b, ?_⟩
  intro heq
  have h01_eq := congrArg (fun g : Matrix.specialUnitaryGroup (Fin N) ℂ => g.1 i0 i1) heq
  change (a.1 * b.1) i0 i1 = (b.1 * a.1) i0 i1 at h01_eq
  rw [embedSU2_mul_apply h01 (by simp) b.1 i0 i1,
      embedSU2_mul_apply h01 (by simp) a.1 i0 i1] at h01_eq
  simp [a, b, embedSU2, embedSU2Mat, h01.symm] at h01_eq
  have him := congrArg Complex.im h01_eq
  norm_num at him

/-! ### Part 3: The real Lie algebra `𝔰𝔲(N)`, its dimension `N² - 1`, simplicity, and Casimir -/

private def suNSubmodule (N : ℕ) : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ) where
  carrier := {X | IsInSuN X}
  add_mem' := fun {X Y} hX hY =>
    ⟨by rw [Matrix.conjTranspose_add, hX.1, hY.1, neg_add],
     by rw [Matrix.trace_add, hX.2, hY.2, add_zero]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := fun r {X} hX =>
    ⟨by
      change ((r : ℂ) • X)ᴴ = -((r : ℂ) • X)
      rw [conjTranspose_smul_real, hX.1, smul_neg],
     by
      change ((r : ℂ) • X).trace = 0
      rw [Matrix.trace_smul, hX.2, smul_zero]⟩

private structure SuNSpace (N : ℕ) where
  val : suNSubmodule N

private lemma SuNSpace.ext {N : ℕ} {x y : SuNSpace N} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private noncomputable instance SuNSpace.instZero (N : ℕ) : Zero (SuNSpace N) := ⟨⟨0⟩⟩
private noncomputable instance SuNSpace.instAdd (N : ℕ) : Add (SuNSpace N) :=
  ⟨fun x y => ⟨x.val + y.val⟩⟩
private noncomputable instance SuNSpace.instNeg (N : ℕ) : Neg (SuNSpace N) :=
  ⟨fun x => ⟨-x.val⟩⟩
private noncomputable instance SuNSpace.instSub (N : ℕ) : Sub (SuNSpace N) :=
  ⟨fun x y => ⟨x.val - y.val⟩⟩

private noncomputable instance SuNSpace.instAddCommGroup (N : ℕ) : AddCommGroup (SuNSpace N) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := SuNSpace.ext (add_assoc _ _ _)
  zero_add _ := SuNSpace.ext (zero_add _)
  add_zero _ := SuNSpace.ext (add_zero _)
  neg_add_cancel _ := SuNSpace.ext (neg_add_cancel _)
  add_comm _ _ := SuNSpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := SuNSpace.ext (sub_eq_add_neg _ _)

private noncomputable instance SuNSpace.instModule (N : ℕ) : Module ℝ (SuNSpace N) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := SuNSpace.ext (one_smul _ _)
  mul_smul _ _ _ := SuNSpace.ext (mul_smul _ _ _)
  smul_zero _ := SuNSpace.ext (smul_zero _)
  smul_add _ _ _ := SuNSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := SuNSpace.ext (add_smul _ _ _)
  zero_smul _ := SuNSpace.ext (zero_smul _ _)

private lemma frobInner_symm {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  have h1 : (Aᴴ * B)ᴴ = Bᴴ * A := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h2 : star (Aᴴ * B).trace = (Bᴴ * A).trace := by
    rw [← Matrix.trace_conjTranspose, h1]
  have hre := congrArg Complex.re h2
  simpa [Complex.star_def] using hre

private lemma frobNormSq_eq_sum_norm_sq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq A = ∑ i : Fin N, ∑ j : Fin N, ‖A j i‖ ^ 2 := by
  unfold frobNormSq frobInner
  change (∑ i : Fin N, (Aᴴ * A) i i).re = _
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  ring

@[instance_reducible]
private noncomputable def suNCore (N : ℕ) : InnerProductSpace.Core ℝ (SuNSpace N) where
  inner x y := frobInner x.val.1 y.val.1
  conj_inner_symm x y := by simpa using frobInner_symm y.val.1 x.val.1
  re_inner_nonneg x := by
    change 0 ≤ frobNormSq x.val.1
    rw [frobNormSq_eq_sum_norm_sq]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  definite x hx := by
    change frobNormSq x.val.1 = 0 at hx
    rw [frobNormSq_eq_sum_norm_sq] at hx
    apply SuNSpace.ext; apply Subtype.ext; ext j i
    have h1 : ∑ k : Fin N, ‖x.val.1 k i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hx i (Finset.mem_univ i)
    have h2 : ‖x.val.1 j i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h1 j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
  add_left x y z := by
    unfold frobInner
    change (((x.val.1 + y.val.1)ᴴ * z.val.1).trace).re = _
    rw [Matrix.conjTranspose_add, add_mul, Matrix.trace_add, Complex.add_re]
  smul_left x y r := by
    unfold frobInner
    change ((((r : ℂ) • x.val.1)ᴴ * y.val.1).trace).re = _
    rw [conjTranspose_smul_real, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl

private noncomputable instance SuNSpace.instNormedAddCommGroup (N : ℕ) :
    NormedAddCommGroup (SuNSpace N) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (SuNSpace N) _ _ _ (suNCore N)

private noncomputable instance SuNSpace.instInnerProductSpace (N : ℕ) :
    InnerProductSpace ℝ (SuNSpace N) :=
  InnerProductSpace.ofCore (suNCore N).toCore

private def suNFromCoords (N : ℕ)
    (pair : ({p : Fin N × Fin N // p.1 < p.2} → ℝ × ℝ) × (Fin (N - 1) → ℝ)) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun i j =>
    if hlt : i < j then
      ⟨(pair.1 ⟨(i, j), hlt⟩).1, (pair.1 ⟨(i, j), hlt⟩).2⟩
    else if hgt : j < i then
      ⟨-(pair.1 ⟨(j, i), hgt⟩).1, (pair.1 ⟨(j, i), hgt⟩).2⟩
    else if hki : i.val < N - 1 then
      ⟨0, pair.2 ⟨i.val, hki⟩⟩
    else
      ⟨0, -(∑ k : Fin (N - 1), pair.2 k)⟩

private noncomputable def suNCoordEquiv (N : ℕ) (hN : 2 ≤ N) :
    SuNSpace N ≃ₗ[ℝ]
      ({p : Fin N × Fin N // p.1 < p.2} → ℝ × ℝ) × (Fin (N - 1) → ℝ) := by
  let last : Fin N := ⟨N - 1, by omega⟩
  refine
    { toFun := fun x =>
        (fun p => ((x.val.1 p.1.1 p.1.2).re, (x.val.1 p.1.1 p.1.2).im),
         fun k => (x.val.1 ⟨k.val, by omega⟩ ⟨k.val, by omega⟩).im)
      invFun := fun pair =>
        ⟨⟨suNFromCoords N pair, by
            constructor
            · ext i j
              rw [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def]
              dsimp only [suNFromCoords]
              by_cases hlt : i < j
              · have hngt : ¬ (j < i) := not_lt_of_gt hlt
                simp only [hlt, hngt, ↓reduceDIte]
                apply Complex.ext <;> simp
              · by_cases hgt : j < i
                · simp only [hlt, hgt, ↓reduceDIte]
                  apply Complex.ext <;> simp
                · have hij : i = j := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
                  subst j
                  simp only [lt_irrefl, ↓reduceDIte]
                  split_ifs <;> (apply Complex.ext <;> simp)
            · change ∑ i : Fin N, suNFromCoords N pair i i = 0
              have hdiag : ∀ i : Fin N, suNFromCoords N pair i i =
                  if hki : i.val < N - 1 then ⟨0, pair.2 ⟨i.val, hki⟩⟩
                  else ⟨0, -(∑ k : Fin (N - 1), pair.2 k)⟩ := fun i => by
                dsimp only [suNFromCoords]; simp
              simp_rw [hdiag]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
              have hlast : ¬ (last.val < N - 1) := by dsimp [last]; omega
              rw [dite_eq_right_iff.mpr fun h => (hlast h).elim]
              have hrest :
                  ∑ i ∈ Finset.univ.erase last,
                    (if hki : i.val < N - 1 then (⟨0, pair.2 ⟨i.val, hki⟩⟩ : ℂ)
                      else ⟨0, -(∑ k : Fin (N - 1), pair.2 k)⟩) =
                  ∑ k : Fin (N - 1), (⟨0, pair.2 k⟩ : ℂ) := by
                refine Finset.sum_bij (fun i hi => ⟨i.val, by
                  have hne := Finset.ne_of_mem_erase hi
                  have hval : i.val ≠ N - 1 := fun h => hne (Fin.ext h)
                  omega⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                · intro k _
                  refine ⟨⟨k.val, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by
                    ext; rfl⟩
                  intro heq; have := congrArg Fin.val heq; dsimp [last] at this; omega
                · intro i hi
                  have hne := Finset.ne_of_mem_erase hi
                  have hlt : i.val < N - 1 := by
                    have hval : i.val ≠ N - 1 := fun h => hne (Fin.ext h); omega
                  rw [dite_eq_left hlt]
              rw [hrest]
              apply Complex.ext
              · simp
              · simp
        ⟩⟩
      left_inv := by
        intro x
        apply SuNSpace.ext; apply Subtype.ext; ext i j
        have hskew := x.val.2.1
        have htr := x.val.2.2
        dsimp only [suNFromCoords]
        by_cases hlt : i < j
        · simp only [hlt, ↓reduceDIte]
        · by_cases hgt : j < i
          · simp only [hlt, hgt, ↓reduceDIte]
            have hji := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) hskew
            simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] at hji
            apply Complex.ext
            · have := congrArg Complex.re hji; simp at this; linarith
            · have := congrArg Complex.im hji; simp at this; linarith
          · have hij : i = j := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
            subst j
            have hre0 : (x.val.1 i i).re = 0 := by
              have hii := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) hskew
              simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] at hii
              have := congrArg Complex.re hii; simp at this; linarith
            simp only [lt_irrefl, ↓reduceDIte]
            by_cases hki : i.val < N - 1
            · rw [dite_eq_left hki]
              apply Complex.ext
              · simp [hre0]
              · simp
            · rw [dite_eq_right_iff.mpr fun h => (hki h).elim]
              have hi_last : i = last := Fin.ext (by dsimp [last]; omega)
              subst i
              have htr_im : ∑ r : Fin N, (x.val.1 r r).im = 0 := by
                have := congrArg Complex.im htr
                simpa [Matrix.trace] using this
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)] at htr_im
              have hsum_eq :
                  ∑ k : Fin (N - 1), (x.val.1 ⟨k.val, by omega⟩ ⟨k.val, by omega⟩).im =
                  ∑ r ∈ Finset.univ.erase last, (x.val.1 r r).im := by
                refine Finset.sum_bij (fun k _ => ⟨k.val, by omega⟩) ?_ ?_ ?_ ?_
                · intro k _
                  exact Finset.mem_erase.mpr ⟨fun heq => by
                    have := congrArg Fin.val heq; dsimp [last] at this; omega, Finset.mem_univ _⟩
                · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                · intro r hr
                  have hne := Finset.ne_of_mem_erase hr
                  have hlt' : r.val < N - 1 := by
                    have hval : r.val ≠ N - 1 := fun h => hne (Fin.ext h); omega
                  exact ⟨⟨r.val, hlt'⟩, Finset.mem_univ _, Fin.ext rfl⟩
                · intro k _; rfl
              apply Complex.ext
              · simp [hre0]
              · change -(∑ k : Fin (N - 1), (x.val.1 ⟨k.val, by omega⟩ ⟨k.val, by omega⟩).im) =
                  (x.val.1 last last).im
                rw [hsum_eq]
                linarith
      right_inv := by
        rintro ⟨f, g⟩
        ext p
        · simp [suNFromCoords, p.2]
        · simp [suNFromCoords, p.2]
        · simp [suNFromCoords, p.isLt]
      map_add' := fun x y => by ext p <;> rfl
      map_smul' := fun r x => by
        ext p
        · change ((r : ℂ) * x.val.1 p.1.1 p.1.2).re = r * (x.val.1 p.1.1 p.1.2).re
          simp
        · change ((r : ℂ) * x.val.1 p.1.1 p.1.2).im = r * (x.val.1 p.1.1 p.1.2).im
          simp
        · change ((r : ℂ) * x.val.1 ⟨p.val, by omega⟩ ⟨p.val, by omega⟩).im =
            r * (x.val.1 ⟨p.val, by omega⟩ ⟨p.val, by omega⟩).im
          simp }

private lemma suN_finrank (N : ℕ) (hN : 2 ≤ N) :
    FiniteDimensional ℝ (SuNSpace N) ∧ Module.finrank ℝ (SuNSpace N) = N ^ 2 - 1 := by
  let e := suNCoordEquiv N hN
  have hfd : FiniteDimensional ℝ (SuNSpace N) := e.symm.finiteDimensional
  refine ⟨hfd, ?_⟩
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
  simp only [Module.finrank_prod, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Fintype.card_fin]
  have hcard : 2 * Fintype.card {p : Fin N × Fin N // p.1 < p.2} = N * (N - 1) := by
    let S_lt : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.1 < p.2
    let S_gt : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.2 < p.1
    let S_eq : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.1 = p.2
    have hlt_eq : Fintype.card {p : Fin N × Fin N // p.1 < p.2} = S_lt.card :=
      Fintype.card_subtype _
    have hgt_eq : S_gt.card = S_lt.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
    have heq_card : S_eq.card = N := by
      have hbij : S_eq.card = (Finset.univ : Finset (Fin N)).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext h (by rw [← hp₁, ← hp₂, h])
        · intro i _; exact ⟨(i, i), by simp [S_eq], rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hpart : S_lt ∪ S_gt ∪ S_eq = Finset.univ := by
      ext ⟨a, b⟩
      simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have hdisj1 : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact lt_asymm hp1 hp2
    have hdisj2 : Disjoint (S_lt ∪ S_gt) S_eq := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp1 hp2
      rcases hp1 with h | h <;> rw [hp2] at h <;> exact lt_irrefl _ h
    have htot := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        hgt_eq, heq_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
    rw [hlt_eq]
    have hmul : N * (N - 1) + N = N * N := by
      cases N with
      | zero => omega
      | succ m => simp [Nat.mul_succ]
    omega
  have hsq : N * (N - 1) + (N - 1) = N ^ 2 - 1 := by
    cases N with
    | zero => omega
    | succ m =>
      have h1 : (m + 1) * m + m = (m + 1) ^ 2 - 1 := by
        have h2 : (m + 1) ^ 2 = ((m + 1) * m + m) + 1 := by ring
        omega
      simpa using h1
  omega

/-! ### Part 4: Simplicity of `𝔰𝔲(N)` as a real Lie algebra (`N ≥ 2`) -/

private lemma trace_single_apply {N : ℕ} (j k : Fin N) (c : ℂ) :
    (Matrix.single j k c).trace = if j = k then c else 0 := by
  rw [Matrix.trace]
  by_cases hjk : j = k
  · subst k
    rw [ite_eq_left rfl, Finset.sum_eq_single j]
    · simp
    · intro r _ hrj; simp [Ne.symm hrj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · rw [ite_eq_right_iff.mpr fun h => (hjk h).elim]
    exact Finset.sum_eq_zero fun r _ => by
      have hne : ¬ (j = r ∧ k = r) := fun h => hjk (h.1.trans h.2.symm)
      simp [hne]

private lemma single_mul_single_eq {N : ℕ} (a b c d : Fin N) :
    Matrix.single a b (1 : ℂ) * Matrix.single c d (1 : ℂ) =
      if b = c then Matrix.single a d (1 : ℂ) else 0 := by
  ext r s
  rw [Matrix.mul_apply]
  by_cases hbc : b = c
  · subst c
    rw [ite_eq_left rfl, Finset.sum_eq_single b]
    · by_cases har : a = r <;> by_cases hds : d = s <;> simp [har, hds]
    · intro k _ hkb; simp [Ne.symm hkb]
    · intro h; exact (h (Finset.mem_univ b)).elim
  · rw [ite_eq_right_iff.mpr fun h => (hbc h).elim, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ => by
      simp only [Matrix.single_apply]
      split_ifs with h1 h2
      · exact (hbc (h1.2.trans h2.1.symm)).elim
      · simp
      · simp
      · simp

private def suA {N : ℕ} (j k : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Complex.I • (Matrix.single j k 1 + Matrix.single k j 1)

private def suB {N : ℕ} (j k : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.single j k 1 - Matrix.single k j 1

private def suH {N : ℕ} (j k : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Complex.I • (Matrix.single j j 1 - Matrix.single k k 1)

private lemma conjTranspose_single_one {N : ℕ} (x y : Fin N) :
    (Matrix.single x y (1 : ℂ))ᴴ = Matrix.single y x (1 : ℂ) := by
  ext r c
  rw [Matrix.conjTranspose_apply, Matrix.single_apply, Matrix.single_apply]
  by_cases h1 : x = c <;> by_cases h2 : y = r <;> simp [h1, h2]

private lemma suA_mem {N : ℕ} {j k : Fin N} (hjk : j ≠ k) : suA j k ∈ suNSubmodule N := by
  refine ⟨?_, ?_⟩
  · unfold suA
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, conjTranspose_single_one,
        conjTranspose_single_one, Complex.star_def, Complex.conj_I, neg_smul, add_comm]
  · simp [suA, Matrix.trace_add, hjk, hjk.symm]

private lemma suB_mem {N : ℕ} {j k : Fin N} (hjk : j ≠ k) : suB j k ∈ suNSubmodule N := by
  refine ⟨?_, ?_⟩
  · unfold suB
    rw [Matrix.conjTranspose_sub, conjTranspose_single_one, conjTranspose_single_one, neg_sub]
  · simp [suB, Matrix.trace_sub, hjk, hjk.symm]

private lemma suH_mem {N : ℕ} (j k : Fin N) : suH j k ∈ suNSubmodule N := by
  refine ⟨?_, ?_⟩
  · unfold suH
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, conjTranspose_single_one,
        conjTranspose_single_one, Complex.star_def, Complex.conj_I, neg_smul]
  · simp [suH, Matrix.trace_sub]

private lemma matAd_suH_apply {N : ℕ} {p q : Fin N} (hpq : p ≠ q)
    (X : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N) :
    matAd (suH p q) X a b =
      Complex.I *
        (((if a = p then (1 : ℂ) else 0) - (if a = q then 1 else 0)) -
         ((if b = p then 1 else 0) - (if b = q then 1 else 0))) * X a b := by
  unfold matAd suH
  rw [Matrix.sub_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply, Matrix.sub_apply]
  have hL : ∀ s : Fin N, (Matrix.single s s (1 : ℂ) * X) a b = if a = s then X a b else 0 := by
    intro s
    rw [Matrix.mul_apply, Finset.sum_eq_single s]
    · by_cases has : a = s
      · subst a; simp
      · simp [has, Ne.symm has]
    · intro k _ hks; simp [Ne.symm hks]
    · intro h; exact (h (Finset.mem_univ s)).elim
  have hR : ∀ s : Fin N, (X * Matrix.single s s (1 : ℂ)) a b = if b = s then X a b else 0 := by
    intro s
    rw [Matrix.mul_apply, Finset.sum_eq_single s]
    · by_cases hbs : b = s
      · subst b; simp
      · simp [hbs, Ne.symm hbs]
    · intro k _ hks; simp [Ne.symm hks]
    · intro h; exact (h (Finset.mem_univ s)).elim
  rw [hL p, hL q, hR p, hR q]
  simp only [smul_eq_mul]
  by_cases hap : a = p <;> by_cases haq : a = q <;> by_cases hbp : b = p <;> by_cases hbq : b = q
  all_goals simp_all [hpq.symm]
  all_goals ring

private lemma matAd_suA_suB {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    matAd (suA p q) (suB p q) = (-2 : ℝ) • suH p q := by
  ext a b
  unfold matAd suA suB suH
  rw [Matrix.sub_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.sub_mul]
  simp_rw [single_mul_single_eq]
  simp only [hpq, hpq.symm, ↓reduceIte, Matrix.zero_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_neg,
    Complex.ofReal_ofNat]
  ring

private lemma matAd_suB_suA {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    matAd (suB p q) (suA p q) = (2 : ℝ) • suH p q := by
  have hanti : matAd (suB p q) (suA p q) = -matAd (suA p q) (suB p q) := by
    unfold matAd; abel
  rw [hanti, matAd_suA_suB hpq, neg_smul, neg_neg]

private lemma matAd_suA_suH {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    matAd (suA p q) (suH p q) = (2 : ℝ) • suB p q := by
  ext a b
  unfold matAd suA suB suH
  rw [Matrix.sub_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.sub_mul]
  simp_rw [single_mul_single_eq]
  simp only [hpq, hpq.symm, ↓reduceIte, Matrix.zero_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_ofNat]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma matAd_suB_suH {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    matAd (suB p q) (suH p q) = (-2 : ℝ) • suA p q := by
  ext a b
  unfold matAd suA suB suH
  rw [Matrix.sub_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply]
  simp_rw [Matrix.sub_mul, Matrix.mul_sub, single_mul_single_eq]
  simp only [hpq, hpq.symm, ↓reduceIte, Matrix.zero_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_neg,
    Complex.ofReal_ofNat]
  ring

private lemma matAd_suB_suH_third {N : ℕ} {p q r : Fin N} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) :
    matAd (suB p r) (suH p q) = -suA p r := by
  ext a b
  unfold matAd suA suB suH
  rw [Matrix.sub_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply]
  simp_rw [Matrix.sub_mul, Matrix.mul_sub, single_mul_single_eq]
  simp only [hpq, hpq.symm, hpr, hpr.symm, hqr, hqr.symm, ↓reduceIte, Matrix.zero_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma suN_simple (N : ℕ) (hN : 2 ≤ N)
    (I : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ))
    (hI_le : I ≤ suNSubmodule N)
    (hI_ideal : ∀ X ∈ suNSubmodule N, ∀ Y ∈ I, matAd X Y ∈ I) :
    I = ⊥ ∨ I = suNSubmodule N := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    apply le_antisymm hI_le
    have hex : ∃ Y ∈ I, Y ≠ 0 := by
      by_contra h
      push Not at h
      exact hbot (le_antisymm (fun Y hY => by rw [Submodule.mem_bot]; exact h Y hY) bot_le)
    rcases hex with ⟨Y, hYI, hYne⟩
    have hget_H : ∀ (Z : Matrix (Fin N) (Fin N) ℂ), Z ∈ I →
        ∀ p q : Fin N, p ≠ q → Z p q ≠ 0 → suH p q ∈ I := by
      intro Z hZI p q hpq hZpq
      let D : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ :=
        fun X => matAd (suH p q) (matAd (suH p q) X)
      have hD_mem : ∀ X ∈ I, D X ∈ I := fun X hX =>
        hI_ideal (suH p q) (suH_mem p q) _ (hI_ideal (suH p q) (suH_mem p q) X hX)
      set W : Matrix (Fin N) (Fin N) ℂ := D (D Z) + D Z
      have hWI : W ∈ I := I.add_mem (hD_mem _ (hD_mem Z hZI)) (hD_mem Z hZI)
      have hW_su : W ∈ suNSubmodule N := hI_le hWI
      have hD_apply : ∀ X a b, D X a b =
          -((((if a = p then (1 : ℂ) else 0) - (if a = q then 1 else 0)) -
             ((if b = p then 1 else 0) - (if b = q then 1 else 0))) ^ 2) * X a b := by
        intro X a b
        dsimp only [D]
        rw [matAd_suH_apply hpq, matAd_suH_apply hpq]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination
          ((((if a = p then (1 : ℂ) else 0) - (if a = q then 1 else 0)) -
            ((if b = p then 1 else 0) - (if b = q then 1 else 0))) ^ 2 * X a b) * hI2
      have hW_pq : W p q = (12 : ℂ) * Z p q := by
        dsimp only [W]
        rw [Matrix.add_apply, hD_apply (D Z) p q, hD_apply Z p q]
        simp [hpq, hpq.symm]; ring
      have hW_zero : ∀ a b : Fin N, ¬ (a = p ∧ b = q) → ¬ (a = q ∧ b = p) → W a b = 0 := by
        intro a b h1 h2
        dsimp only [W]
        rw [Matrix.add_apply, hD_apply (D Z) a b, hD_apply Z a b]
        by_cases hap : a = p <;> by_cases haq : a = q <;>
          by_cases hbp : b = p <;> by_cases hbq : b = q
        all_goals simp_all [hpq.symm]
      set u : ℝ := (W p q).re
      set v : ℝ := (W p q).im
      have hW_eq : W = u • suB p q + v • suA p q := by
        ext a b
        by_cases h1 : a = p ∧ b = q
        · rcases h1 with ⟨hap, hbq⟩
          subst a; subst b
          simp only [suB, suA, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
            Matrix.single_apply, hpq, Complex.real_smul, smul_eq_mul]
          apply Complex.ext <;> simp [u, v]
        · by_cases h2 : a = q ∧ b = p
          · rcases h2 with ⟨haq, hbp⟩
            subst a; subst b
            have hqp := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M q p) hW_su.1
            simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] at hqp
            simp only [suB, suA, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
              Matrix.single_apply, hpq.symm, Complex.real_smul, smul_eq_mul]
            apply Complex.ext
            · have := congrArg Complex.re hqp; simp at this; simp [u, v]; linarith
            · have := congrArg Complex.im hqp; simp at this; simp [u, v]; linarith
          · rw [hW_zero a b h1 h2]
            have h1' : ¬ (p = a ∧ q = b) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
            have h2' : ¬ (q = a ∧ p = b) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
            simp [suB, suA, h1', h2']
      have huv : u ≠ 0 ∨ v ≠ 0 := by
        by_contra h
        push Not at h
        have hW0 : W p q = 0 := Complex.ext h.1 h.2
        rw [hW_pq] at hW0
        have : (12 : ℂ) ≠ 0 := by norm_num
        exact hZpq ((mul_eq_zero.mp hW0).resolve_left this)
      have hAd_linear : ∀ (A X₁ X₂ : Matrix (Fin N) (Fin N) ℂ) (c₁ c₂ : ℝ),
          matAd A (c₁ • X₁ + c₂ • X₂) = c₁ • matAd A X₁ + c₂ • matAd A X₂ := by
        intro A X₁ X₂ c₁ c₂
        simp only [matAd, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
        abel
      have hAd_self : ∀ A : Matrix (Fin N) (Fin N) ℂ, matAd A A = 0 := fun A => by
        unfold matAd; exact sub_self _
      rcases huv with hu | hv
      · have hmem : matAd (suA p q) W ∈ I := hI_ideal (suA p q) (suA_mem hpq) W hWI
        rw [hW_eq, hAd_linear, matAd_suA_suB hpq, hAd_self, smul_zero, add_zero, smul_smul] at hmem
        have hinv := I.smul_mem ((u * (-2))⁻¹) hmem
        rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hu (by norm_num)), one_smul] at hinv
        exact hinv
      · have hmem : matAd (suB p q) W ∈ I := hI_ideal (suB p q) (suB_mem hpq) W hWI
        rw [hW_eq, hAd_linear, hAd_self, smul_zero, zero_add, matAd_suB_suA hpq, smul_smul] at hmem
        have hinv := I.smul_mem ((v * 2)⁻¹) hmem
        rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hv (by norm_num)), one_smul] at hinv
        exact hinv
    have hexH : ∃ p q : Fin N, p ≠ q ∧ suH p q ∈ I := by
      by_cases hoff : ∃ p q : Fin N, p ≠ q ∧ Y p q ≠ 0
      · rcases hoff with ⟨p, q, hpq, hYpq⟩
        exact ⟨p, q, hpq, hget_H Y hYI p q hpq hYpq⟩
      · push Not at hoff
        have hdiff : ∃ p q : Fin N, p ≠ q ∧ Y p p ≠ Y q q := by
          by_contra hall
          push Not at hall
          have hconst : ∀ p q : Fin N, Y p p = Y q q := fun p q =>
            if hpq : p = q then by rw [hpq] else hall p q hpq
          let i0 : Fin N := ⟨0, by omega⟩
          have htr := (hI_le hYI).2
          have htr_eq : Y.trace = (N : ℂ) * Y i0 i0 := by
            change ∑ p : Fin N, Y p p = _
            have h1 : ∀ p : Fin N, Y p p = Y i0 i0 := fun p => hconst p i0
            simp_rw [h1]
            simp
          rw [htr_eq] at htr
          have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
          have h0 : Y i0 i0 = 0 := (mul_eq_zero.mp htr).resolve_left hN0
          apply hYne
          ext p q
          by_cases hpq : p = q
          · subst q; rw [hconst p i0, h0]; rfl
          · exact hoff p q hpq
        rcases hdiff with ⟨p, q, hpq, hYdiff⟩
        let Y' := matAd (suB p q) Y
        have hY'I : Y' ∈ I := hI_ideal (suB p q) (suB_mem hpq) Y hYI
        have hY'pq : Y' p q = Y q q - Y p p := by
          dsimp only [Y', matAd, suB]
          rw [Matrix.sub_apply, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply,
              Matrix.sub_apply]
          have h1 : (Matrix.single p q (1 : ℂ) * Y) p q = Y q q := by
            rw [Matrix.mul_apply, Finset.sum_eq_single q]
            · simp
            · intro k _ hkq; simp [Ne.symm hkq]
            · intro h; exact (h (Finset.mem_univ q)).elim
          have h2 : (Matrix.single q p (1 : ℂ) * Y) p q = 0 := by
            rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
              simp [hpq.symm]
          have h3 : (Y * Matrix.single p q (1 : ℂ)) p q = Y p p := by
            rw [Matrix.mul_apply, Finset.sum_eq_single p]
            · simp
            · intro k _ hkp; simp [Ne.symm hkp]
            · intro h; exact (h (Finset.mem_univ p)).elim
          have h4 : (Y * Matrix.single q p (1 : ℂ)) p q = 0 := by
            rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
              simp [hpq]
          rw [h1, h2, h3, h4]; ring
        have hY'ne : Y' p q ≠ 0 := by rw [hY'pq]; exact sub_ne_zero.mpr hYdiff.symm
        exact ⟨p, q, hpq, hget_H Y' hY'I p q hpq hY'ne⟩
    rcases hexH with ⟨p, q, hpq, hHpq⟩
    have hAB_of_H : ∀ j k : Fin N, j ≠ k → suH j k ∈ I → suA j k ∈ I ∧ suB j k ∈ I := by
      intro j k hjk hHjk
      have h1 : matAd (suB j k) (suH j k) ∈ I := hI_ideal _ (suB_mem hjk) _ hHjk
      rw [matAd_suB_suH hjk] at h1
      have hA : suA j k ∈ I := by
        have := I.smul_mem ((-2 : ℝ)⁻¹) h1
        rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at this
      have h2 : matAd (suA j k) (suH j k) ∈ I := hI_ideal _ (suA_mem hjk) _ hHjk
      rw [matAd_suA_suH hjk] at h2
      have hB : suB j k ∈ I := by
        have := I.smul_mem ((2 : ℝ)⁻¹) h2
        rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at this
      exact ⟨hA, hB⟩
    have hHpr : ∀ r : Fin N, p ≠ r → suH p r ∈ I := by
      intro r hpr
      by_cases hrq : q = r
      · subst r; exact hHpq
      · have hAr : suA p r ∈ I := by
          have hneg := hI_ideal _ (suB_mem hpr) _ hHpq
          rw [matAd_suB_suH_third hpq hpr hrq] at hneg
          simpa using I.neg_mem hneg
        have hH : matAd (suB p r) (suA p r) ∈ I := hI_ideal _ (suB_mem hpr) _ hAr
        rw [matAd_suB_suA hpr] at hH
        have := I.smul_mem ((2 : ℝ)⁻¹) hH
        rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at this
    have hall_H : ∀ j k : Fin N, j ≠ k → suH j k ∈ I := by
      intro j k hjk
      by_cases hjp : j = p
      · subst j; exact hHpr k hjk
      · by_cases hkp : k = p
        · subst k
          have hneg : suH j p = -suH p j := by unfold suH; ext a b; simp; ring
          rw [hneg]
          exact I.neg_mem (hHpr j (Ne.symm hjp))
        · have hsub : suH j k = suH p k - suH p j := by
            unfold suH; ext a b; simp; ring
          rw [hsub]
          exact I.sub_mem (hHpr k (Ne.symm hkp)) (hHpr j (Ne.symm hjp))
    intro X hX
    let S_lt : Finset (Fin N × Fin N) := Finset.univ.filter fun pair => pair.1 < pair.2
    have hX_decomp :
        X = (∑ pair ∈ S_lt, ((X pair.1 pair.2).re • suB pair.1 pair.2 +
                             (X pair.1 pair.2).im • suA pair.1 pair.2)) +
            ∑ r ∈ Finset.univ.erase p, (X r r).im • suH r p := by
      ext a b
      rw [Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
      by_cases hab : a = b
      · subst b
        have hoff0 : ∑ pair ∈ S_lt, ((X pair.1 pair.2).re • suB pair.1 pair.2 +
            (X pair.1 pair.2).im • suA pair.1 pair.2) a a = 0 := by
          refine Finset.sum_eq_zero fun pair hpair => ?_
          have hlt : pair.1 < pair.2 := (Finset.mem_filter.mp hpair).2
          have hne : pair.1 ≠ pair.2 := ne_of_lt hlt
          simp only [suB, suA, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
            Matrix.single_apply, smul_eq_mul, Complex.real_smul]
          have h1 : ¬ (pair.1 = a ∧ pair.2 = a) := fun h => hne (h.1.trans h.2.symm)
          have h2 : ¬ (pair.2 = a ∧ pair.1 = a) := fun h => hne (h.2.trans h.1.symm)
          simp [h1, h2]
        rw [hoff0, zero_add]
        have hre0 : (X a a).re = 0 := by
          have haa := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) hX.1
          simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] at haa
          have := congrArg Complex.re haa; simp at this; linarith
        by_cases hap : a = p
        · subst a
          have htr_im : ∑ r : Fin N, (X r r).im = 0 := by
            have := congrArg Complex.im hX.2
            simpa [Matrix.trace] using this
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at htr_im
          have hsum_val :
              ∑ r ∈ Finset.univ.erase p, ((X r r).im • suH r p) p p =
              ∑ r ∈ Finset.univ.erase p, (-((X r r).im : ℂ) * Complex.I) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrp : r ≠ p := Finset.ne_of_mem_erase hr
            simp [suH, hrp, Complex.real_smul]
          rw [hsum_val]
          apply Complex.ext
          · simp [hre0]
          · rw [Complex.im_sum]
            simp only [Complex.mul_im, Complex.neg_re, Complex.ofReal_re, Complex.I_im, mul_one,
              Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.I_re, mul_zero, add_zero,
              Finset.sum_neg_distrib]
            linarith
        · rw [Finset.sum_eq_single a]
          · simp only [suH, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply,
              Ne.symm hap, and_self, ↓reduceIte, sub_zero, smul_eq_mul, mul_one, Complex.real_smul]
            apply Complex.ext <;> simp [hre0]
          · intro r hr hra
            simp [suH, hra, Ne.symm hap]
          · intro ha; exact (ha (Finset.mem_erase.mpr ⟨hap, Finset.mem_univ a⟩)).elim
      · have hdiag0 : ∑ r ∈ Finset.univ.erase p, ((X r r).im • suH r p) a b = 0 :=
          Finset.sum_eq_zero fun r _ => by
            simp only [suH, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply,
              smul_eq_mul, Complex.real_smul]
            have h1 : ¬ (r = a ∧ r = b) := fun h => hab (h.1.symm.trans h.2)
            have h2 : ¬ (p = a ∧ p = b) := fun h => hab (h.1.symm.trans h.2)
            simp [h1, h2]
        rw [hdiag0, add_zero]
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · rw [Finset.sum_eq_single (a, b)]
          · simp only [suB, suA, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
              Matrix.single_apply, hab, Ne.symm hab, and_self, ↓reduceIte,
              Complex.real_smul, smul_eq_mul]
            apply Complex.ext <;> simp
          · intro pair hpair hne
            have hne_ab : ¬ (pair.1 = a ∧ pair.2 = b) := fun ⟨h1, h2⟩ =>
              hne (Prod.ext h1 h2)
            have hne_ba : ¬ (pair.2 = a ∧ pair.1 = b) := by
              rintro ⟨h1, h2⟩
              have hlt' : pair.1 < pair.2 := (Finset.mem_filter.mp hpair).2
              rw [h1, h2] at hlt'
              exact lt_asymm hlt hlt'
            simp only [suB, suA, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
              Matrix.single_apply, Complex.real_smul, smul_eq_mul, hne_ab, hne_ba, ↓reduceIte]
            ring
          · intro hmem; exact (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)).elim
        · rw [Finset.sum_eq_single (b, a)]
          · have hba := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M a b) hX.1
            simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] at hba
            simp only [suB, suA, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
              Matrix.single_apply, hab, Ne.symm hab, and_self, ↓reduceIte,
              Complex.real_smul, smul_eq_mul]
            apply Complex.ext
            · have := congrArg Complex.re hba; simp at this; simp; linarith
            · have := congrArg Complex.im hba; simp at this; simp; linarith
          · intro pair hpair hne
            have hne_ba : ¬ (pair.1 = b ∧ pair.2 = a) := fun ⟨h1, h2⟩ =>
              hne (Prod.ext h1 h2)
            have hne_ab : ¬ (pair.2 = b ∧ pair.1 = a) := by
              rintro ⟨h1, h2⟩
              have hlt' : pair.1 < pair.2 := (Finset.mem_filter.mp hpair).2
              rw [h1, h2] at hlt'
              exact lt_asymm hgt hlt'
            have hne_ab' : ¬ (pair.1 = a ∧ pair.2 = b) := fun ⟨h1, h2⟩ => hne_ab ⟨h2, h1⟩
            have hne_ba' : ¬ (pair.2 = a ∧ pair.1 = b) := fun ⟨h1, h2⟩ => hne_ba ⟨h2, h1⟩
            simp only [suB, suA, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
              Matrix.single_apply, Complex.real_smul, smul_eq_mul, hne_ab', hne_ba', ↓reduceIte]
            ring
          · intro hmem; exact (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)).elim
    rw [hX_decomp]
    refine I.add_mem (I.sum_mem fun pair hpair => ?_) (I.sum_mem fun r hr => ?_)
    · have hne : pair.1 ≠ pair.2 := ne_of_lt (Finset.mem_filter.mp hpair).2
      have hAB := hAB_of_H pair.1 pair.2 hne (hall_H pair.1 pair.2 hne)
      exact I.add_mem (I.smul_mem _ hAB.2) (I.smul_mem _ hAB.1)
    · exact I.smul_mem _ (hall_H r p (Finset.ne_of_mem_erase hr))

/-! ### Part 5: Adjoint Casimir `∑ a, frobNormSq (matAd (T a) (T b)) = 2 N` for any ONB of `𝔰𝔲(N)` -/

private lemma suN_onb_casimir (N : ℕ) (hN : 2 ≤ N)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → Matrix (Fin N) (Fin N) ℂ)
    (hT_mem : ∀ a, IsInSuN (T a))
    (hT_onb : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hT_span : ∀ X : Matrix (Fin N) (Fin N) ℂ, IsInSuN X → X ∈ Submodule.span ℝ (Set.range T))
    (b : ι) :
    ∑ a : ι, frobNormSq (matAd (T a) (T b)) = 2 * (N : ℝ) := by
  have hC_inner : ∀ a c : ι, ((T a)ᴴ * T c).trace = if a = c then (1 : ℂ) else 0 := by
    intro a c
    have him : (((T a)ᴴ * T c).trace).im = 0 := by
      have h1 : star ((T a)ᴴ * T c).trace = ((T a)ᴴ * T c).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, (hT_mem a).1, (hT_mem c).1,
            Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_neg,
            Matrix.trace_mul_comm]
      have h2 := congrArg Complex.im h1
      simp only [Complex.star_def, Complex.conj_im] at h2
      linarith
    have hre : (((T a)ᴴ * T c).trace).re = if a = c then (1 : ℝ) else 0 := hT_onb a c
    apply Complex.ext
    · rw [hre]; split_ifs <;> simp
    · rw [him]; split_ifs <;> simp
  have hdecomp : ∀ Z : Matrix (Fin N) (Fin N) ℂ,
      Z = (Z.trace / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
        ∑ a : ι, ((T a)ᴴ * Z).trace • T a := by
    have hsu_exp : ∀ X : Matrix (Fin N) (Fin N) ℂ, IsInSuN X →
        X = ∑ a : ι, ((T a)ᴴ * X).trace • T a := by
      intro X hX
      have hmem := hT_span X hX
      refine Submodule.span_induction
        (p := fun Y _ => Y = ∑ a : ι, ((T a)ᴴ * Y).trace • T a) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨c, rfl⟩
        simp_rw [hC_inner]
        simp
      · simp
      · intro X₁ X₂ _ _ h₁ h₂
        conv_lhs => rw [h₁, h₂]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_add, Matrix.trace_add, add_smul]
      · intro r X₁ _ h₁
        conv_lhs => rw [h₁]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        change (r : ℂ) • (((T a)ᴴ * X₁).trace • T a) = ((T a)ᴴ * ((r : ℂ) • X₁)).trace • T a
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_smul]
    intro Z
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    set Z₀ : Matrix (Fin N) (Fin N) ℂ := Z - (Z.trace / (N : ℂ)) • 1
    have hZ₀_tr : Z₀.trace = 0 := by
      simp [Z₀, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hN0]
    set X₁ : Matrix (Fin N) (Fin N) ℂ := ((1 / 2 : ℂ)) • (Z₀ - Z₀ᴴ)
    set X₂ : Matrix (Fin N) (Fin N) ℂ := (-Complex.I / 2) • (Z₀ + Z₀ᴴ)
    have hX₁ : IsInSuN X₁ := by
      refine ⟨?_, ?_⟩
      · ext i j
        simp only [X₁, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.neg_apply, smul_eq_mul, star_mul', star_sub, Complex.star_def,
          map_div₀, map_one, map_ofNat, Complex.conj_conj]
        ring
      · simp [X₁, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_conjTranspose, hZ₀_tr]
    have hX₂ : IsInSuN X₂ := by
      refine ⟨?_, ?_⟩
      · ext i j
        simp only [X₂, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.neg_apply, smul_eq_mul, star_mul', star_add, Complex.star_def,
          map_div₀, map_neg, Complex.conj_I, map_ofNat, Complex.conj_conj]
        ring
      · simp [X₂, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose, hZ₀_tr]
    have hZ₀_eq : Z₀ = X₁ + Complex.I • X₂ := by
      ext i j
      simp only [X₁, X₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hZ₀_sum : Z₀ = ∑ a : ι, ((T a)ᴴ * Z₀).trace • T a := by
      conv_lhs => rw [hZ₀_eq, hsu_exp X₁ hX₁, hsu_exp X₂ hX₂]
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have htr2 : ((T a)ᴴ * (Complex.I • X₂)).trace = Complex.I * ((T a)ᴴ * X₂).trace := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have htr_eq : ((T a)ᴴ * Z₀).trace =
          ((T a)ᴴ * X₁).trace + Complex.I * ((T a)ᴴ * X₂).trace := by
        conv_lhs => rw [hZ₀_eq]
        rw [mul_add, Matrix.trace_add, htr2]
      rw [htr_eq, add_smul, smul_smul]
    have hcoeff : ∀ a : ι, ((T a)ᴴ * Z₀).trace = ((T a)ᴴ * Z).trace := by
      intro a
      dsimp only [Z₀]
      rw [mul_sub, Matrix.mul_smul, mul_one, Matrix.trace_sub, Matrix.trace_smul,
          (hT_mem a).1, Matrix.trace_neg, (hT_mem a).2, neg_zero, smul_zero, sub_zero]
    simp_rw [hcoeff] at hZ₀_sum
    have hZ_split : Z = (Z.trace / (N : ℂ)) • 1 + Z₀ := by simp [Z₀]
    conv_lhs => rw [hZ_split, hZ₀_sum]
  set X : Matrix (Fin N) (Fin N) ℂ := T b
  let L : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ := fun Z => matAd X (matAd X Z)
  have hL_one : L 1 = 0 := by simp [L, matAd]
  have hL_add : ∀ A B, L (A + B) = L A + L B := fun A B => by
    dsimp only [L, matAd]; noncomm_ring
  have hL_smul : ∀ (c : ℂ) A, L (c • A) = c • L A := fun c A => by
    dsimp only [L, matAd]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, Matrix.mul_sub, Matrix.sub_mul]
  have hL_sum : ∀ (f : ι → Matrix (Fin N) (Fin N) ℂ),
      L (∑ a : ι, f a) = ∑ a : ι, L (f a) := by
    intro f
    classical
    refine Finset.induction_on Finset.univ ?_ ?_
    · simp [L, matAd]
    · intro a s ha ih
      rw [Finset.sum_insert ha, hL_add, ih, Finset.sum_insert ha]
  have had_eq : adOperatorTrace X X = ∑ a : ι, ((T a)ᴴ * L (T a)).trace := by
    unfold adOperatorTrace
    have hterm : ∀ i j : Fin N,
        L (Matrix.single i j (1 : ℂ)) i j =
        ∑ a : ι, (T a)ᴴ j i * (L (T a)) i j := by
      intro i j
      have hd := hdecomp (Matrix.single i j (1 : ℂ))
      conv_lhs => rw [hd]
      rw [hL_add, hL_smul, hL_one, smul_zero, zero_add, hL_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hL_smul, Matrix.smul_apply, smul_eq_mul]
      congr 1
      rw [Matrix.trace, Finset.sum_eq_single j]
      · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · intro k _ hkj
        rw [Matrix.diag_apply, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    change ∑ i : Fin N, ∑ j : Fin N, L (Matrix.single i j (1 : ℂ)) i j = _
    simp_rw [hterm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
  have hcas := (suN_adjoint_casimir_proof N hN).2.1 X X (hT_mem b) (hT_mem b)
  rw [had_eq] at hcas
  have hterm_re : ∀ a : ι, -(((T a)ᴴ * L (T a)).trace).re = frobNormSq (matAd (T a) X) := by
    intro a
    unfold frobNormSq frobInner
    have hX_skew : Xᴴ = -X := (hT_mem b).1
    have hTa_skew : (T a)ᴴ = -T a := (hT_mem a).1
    have hmat : ((matAd (T a) X)ᴴ * matAd (T a) X).trace = -((T a)ᴴ * L (T a)).trace := by
      have had_h : (matAd (T a) X)ᴴ = -matAd (T a) X := by
        unfold matAd
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            hX_skew, hTa_skew]
        noncomm_ring
      rw [had_h, hTa_skew, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_neg,
          neg_neg]
      dsimp only [L, matAd]
      have h1 : ((T a * X - X * T a) * (T a * X - X * T a)).trace =
          (T a * X * T a * X - T a * X * X * T a - X * T a * T a * X + X * T a * X * T a).trace := by
        congr 1; noncomm_ring
      have h2 : (T a * (X * (X * T a - T a * X) - (X * T a - T a * X) * X)).trace =
          (T a * X * X * T a - T a * X * T a * X - T a * X * T a * X + T a * T a * X * X).trace := by
        congr 1; noncomm_ring
      rw [h1, h2]
      simp only [Matrix.trace_add, Matrix.trace_sub]
      have hc1 : (X * T a * X * T a).trace = (T a * X * T a * X).trace := by
        rw [Matrix.trace_mul_cycle (X * T a) X (T a)]
        simp [Matrix.mul_assoc]
      have hc2 : (X * T a * T a * X).trace = (T a * T a * X * X).trace := by
        calc (X * T a * T a * X).trace = (X * (T a * T a * X)).trace := by simp [Matrix.mul_assoc]
          _ = (T a * T a * X * X).trace := Matrix.trace_mul_comm _ _
      have hc3 : (T a * X * X * T a).trace = (T a * T a * X * X).trace := by
        calc (T a * X * X * T a).trace = ((T a * X * X) * T a).trace := rfl
          _ = (T a * (T a * X * X)).trace := Matrix.trace_mul_comm _ _
          _ = (T a * T a * X * X).trace := by simp [Matrix.mul_assoc]
      rw [hc1, hc2, hc3]; ring
    rw [hmat, Complex.neg_re]
  have hre := congrArg Complex.re hcas
  have h2Nim : (2 * (N : ℂ)).im = 0 := by simp
  have h2Nre : (2 * (N : ℂ)).re = 2 * (N : ℝ) := by simp
  rw [Complex.neg_re, Complex.re_sum, Complex.mul_re, h2Nre, h2Nim, zero_mul, sub_zero] at hre
  have hnorm_b : (-(X * X).trace).re = 1 := by
    have h1 : -(X * X).trace = (Xᴴ * X).trace := by
      rw [(hT_mem b).1, Matrix.neg_mul, Matrix.trace_neg]
    rw [h1]
    have hb := hT_onb b b
    unfold frobInner at hb
    simpa [X] using hb
  rw [hnorm_b, mul_one] at hre
  calc ∑ a : ι, frobNormSq (matAd (T a) X)
      = ∑ a : ι, -(((T a)ᴴ * L (T a)).trace).re := Finset.sum_congr rfl fun a _ => (hterm_re a).symm
    _ = -∑ a : ι, (((T a)ᴴ * L (T a)).trace).re := by rw [Finset.sum_neg_distrib]
    _ = 2 * (N : ℝ) := hre

/-! ### Part 6: Main Theorem `suN_is_simple_nonabelian_model_proof` -/

/-- Proof of `PCMMassGap.suN_is_simple_nonabelian_model`. -/
public theorem suN_is_simple_nonabelian_model_proof (N : ℕ) (hN : 2 ≤ N) :
    IsSimpleNonAbelianModel (suNGroupRep N hN) := by
  have ⟨hfd, hrank⟩ := suN_finrank N hN
  let eIdx : Fin (N ^ 2 - 1) ≃ Fin (Module.finrank ℝ (SuNSpace N)) :=
    finCongr hrank.symm
  let b : OrthonormalBasis (Fin (Module.finrank ℝ (SuNSpace N))) ℝ (SuNSpace N) :=
    stdOrthonormalBasis ℝ (SuNSpace N)
  let T : Fin (N ^ 2 - 1) → Matrix (Fin N) (Fin N) ℂ := fun a => (b (eIdx a)).val.1
  have hT_mem : ∀ a, IsInSuN (T a) := fun a => (b (eIdx a)).val.2
  have hT_onb : ∀ a c, frobInner (T a) (T c) = if a = c then 1 else 0 := by
    intro a c
    have h1 : inner ℝ (b (eIdx a)) (b (eIdx c)) = if eIdx a = eIdx c then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal (eIdx a) (eIdx c)
    change inner ℝ (b (eIdx a)) (b (eIdx c)) = _
    rw [h1]
    by_cases hac : a = c
    · subst c; simp
    · have hne : eIdx a ≠ eIdx c := fun h => hac (eIdx.injective h)
      simp [hac, hne]
  have hspan_eq : Submodule.span ℝ (Set.range T) = suNSubmodule N := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact hT_mem a
    · intro X hX
      let x : SuNSpace N := ⟨⟨X, hX⟩⟩
      have hrep := b.sum_repr' x
      have hval : X = ∑ a : Fin (N ^ 2 - 1), inner ℝ (b (eIdx a)) x • T a := by
        have h1 : x.val.1 = (∑ i : Fin (Module.finrank ℝ (SuNSpace N)),
            inner ℝ (b i) x • b i).val.1 := by rw [hrep]
        have hlin : (∑ i : Fin (Module.finrank ℝ (SuNSpace N)),
            inner ℝ (b i) x • b i).val.1 =
            ∑ i : Fin (Module.finrank ℝ (SuNSpace N)), inner ℝ (b i) x • (b i).val.1 := by
          let f : SuNSpace N →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
            { toFun := fun y => y.val.1
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          change f (∑ i, inner ℝ (b i) x • b i) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => map_smul f _ _
        rw [hlin] at h1
        rw [show X = x.val.1 from rfl, h1]
        exact (Equiv.sum_comp eIdx (fun i => inner ℝ (b i) x • (b i).val.1)).symm
      rw [hval]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  refine ⟨suN_connected N hN, suN_nonabelian N hN, ⟨T, ?_, hT_onb, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun a => (hT_mem a).1
  · intro a t
    exact ⟨⟨NormedSpace.exp ((t : ℂ) • T a), exp_mem_suN_of_isInSuN (T a) (hT_mem a) t⟩, rfl⟩
  · intro X hskew hexp
    change X ∈ Submodule.span ℝ (Set.range T)
    rw [hspan_eq]
    exact ⟨hskew, trace_eq_zero_of_exp_mem_suN X hskew hexp⟩
  · intro a c
    change matAd (T a) (T c) ∈ Submodule.span ℝ (Set.range T)
    rw [hspan_eq]
    have hA := hT_mem a
    have hC := hT_mem c
    refine ⟨?_, ?_⟩
    · unfold matAd
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hA.1, hC.1]
      noncomm_ring
    · unfold matAd
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  · intro I hI_le hI_ideal
    change I ≤ Submodule.span ℝ (Set.range T) at hI_le
    change ∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I at hI_ideal
    change I = ⊥ ∨ I = Submodule.span ℝ (Set.range T)
    rw [hspan_eq] at hI_le hI_ideal ⊢
    exact suN_simple N hN I hI_le hI_ideal
  · exact casimir_total_of_const T fun c =>
      suN_onb_casimir N hN T hT_mem hT_onb (fun X hX => by rw [hspan_eq]; exact hX) c

end PCMMassGap.Proofs
