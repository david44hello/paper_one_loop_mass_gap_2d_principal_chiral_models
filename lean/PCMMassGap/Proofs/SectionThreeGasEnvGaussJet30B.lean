-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvGaussBase30B
public import PCMMassGap.Proofs.SectionThreeC8Curve30B
import Mathlib

/-!
# Section 3, the gas of one step: derivatives of an exponential letter with a small exponent

Rules for `envqJet`, and the letter `exp h - 1` for an exponent `h` of size `η (1 + F)`, where `F` is a sum of
squares of the Gaussian field. All polynomial losses in `F` go into the Gaussian growth `exp (T F)`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators ContDiff
open Classical

/-- The number that pays for all derivatives of one letter. -/
noncomputable def envqK : ℝ := 2 * 3 * (Nat.factorial 8 : ℝ) * 20 ^ 9

lemma envq_one_le_fac : (1 : ℝ) ≤ (Nat.factorial 8 : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 8)

lemma envq_K_ge : (20 : ℝ) ≤ envqK := by
  unfold envqK
  nlinarith [envq_one_le_fac]

/-! ### 1. Rules -/

section Rules

variable {r : ℕ} {f g : (Fin r → ℝ) → ℝ} {C C' κ κ' : ℝ}

lemma envq_order {i : ℕ} (hi : i ≤ 8) : ((i : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hi

lemma envq_jet_congr (hf : envqJet f C κ) (h : g = f) : envqJet g C κ := h ▸ hf

lemma envq_jet_mono (hf : envqJet f C κ) (hC0 : 0 ≤ C) (hC : C ≤ C') (hκ0 : 0 ≤ κ) (hκ : κ ≤ κ') : envqJet f C' κ' :=
  ⟨hf.1, fun hr i hi => (hf.2 hr i hi).trans
    (mul_le_mul hC (pow_le_pow_left₀ hκ0 hκ i) (pow_nonneg hκ0 i) (hC0.trans hC))⟩

lemma envq_jet_const_mul (hf : envqJet f C κ) (c : ℝ) : envqJet (fun θ => c * f θ) (|c| * C) κ := by
  refine ⟨contDiffAt_const.mul hf.1, fun hr i hi => ?_⟩
  have h1 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := i) (a := c) (x := (0 : Fin r → ℝ))
    (hf.1.of_le (envq_order hi))
  change ‖iteratedFDeriv ℝ i (c • f) 0‖ ≤ _
  rw [h1, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2 hr i hi) (abs_nonneg c)

lemma envq_jet_neg (hf : envqJet f C κ) : envqJet (fun θ => -f θ) C κ := by
  have h := envq_jet_const_mul hf (-1)
  rw [abs_neg, abs_one, one_mul] at h
  exact envq_jet_congr h (funext fun θ => by ring)

lemma envq_jet_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin r → ℝ) → ℝ} {C : ι → ℝ}
    (hf : ∀ i ∈ s, envqJet (f i) (C i) κ) : envqJet (fun θ => ∑ i ∈ s, f i θ) (∑ i ∈ s, C i) κ := by
  refine ⟨ContDiffAt.sum fun i hi => (hf i hi).1, fun hr j hj => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply fun i hi => (hf i hi).1.of_le (envq_order hj), Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (hf i hi).2 hr j hj)

lemma envq_jet_mul (hf : envqJet f C κ) (hg : envqJet g C' κ') (hC : 0 ≤ C) (hκ : 0 ≤ κ) :
    envqJet (fun θ => f θ * g θ) (C * C') (κ + κ') := by
  refine ⟨hf.1.mul hg.1, fun hr i hi => ?_⟩
  obtain ⟨U, hUo, hU0, hUf⟩ := exists_isOpen_contDiffOn hf.1
  obtain ⟨V, hVo, hV0, hVg⟩ := exists_isOpen_contDiffOn hg.1
  have hWo := hUo.inter hVo
  have hW0 : (0 : Fin r → ℝ) ∈ U ∩ V := ⟨hU0, hV0⟩
  have h := norm_iteratedFDerivWithin_mul_le (hUf.mono Set.inter_subset_left) (hVg.mono Set.inter_subset_right)
    hWo.uniqueDiffOn hW0 (n := i) (envq_order hi)
  rw [iteratedFDerivWithin_of_isOpen i hWo hW0] at h
  refine h.trans ?_
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : k ≤ i := by rw [Finset.mem_range] at hk; omega
  rw [iteratedFDerivWithin_of_isOpen k hWo hW0, iteratedFDerivWithin_of_isOpen (i - k) hWo hW0]
  calc _ ≤ (i.choose k : ℝ) * (C * κ ^ k) * (C' * κ' ^ (i - k)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hf.2 hr k (hk'.trans hi)) (Nat.cast_nonneg _))
          (hg.2 hr (i - k) (by omega)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- An affine function with coefficients of size `s`. -/
lemma envq_jet_affine (c : ℝ) (v : Fin r → ℝ) {s κ : ℝ} (hv : ∀ k, |v k| ≤ s) (hκ : 1 ≤ κ)
    (hs : 8 * s ≤ κ) : envqJet (fun θ : Fin r → ℝ => c + ∑ k, θ k * v k) (1 + |c|) κ := by
  let φ : (Fin r → ℝ) →L[ℝ] ℝ := ∑ k, (v k) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) k)
  have hφ : ∀ θ, φ θ = ∑ k, θ k * v k := fun θ => by
    simp only [φ, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hf : (fun θ : Fin r → ℝ => c + ∑ k, θ k * v k) = fun θ => c + φ θ := funext fun θ => by rw [hφ]
  rw [hf]
  refine ⟨(contDiff_const.add φ.contDiff).contDiffAt, fun hr i hi => ?_⟩
  have hc := abs_nonneg c
  rcases i with _ | i
  · rw [norm_iteratedFDeriv_zero, map_zero, add_zero, Real.norm_eq_abs, pow_zero, mul_one]
    linarith
  · have hfd : fderiv ℝ (fun θ => c + φ θ) = fun _ => φ := by
      funext θ
      rw [fderiv_const_add]
      exact φ.fderiv
    rw [← norm_iteratedFDeriv_fderiv, hfd]
    have hφn : ‖φ‖ ≤ κ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun θ => ?_
      rw [hφ, Real.norm_eq_abs]
      calc |∑ k, θ k * v k| ≤ ∑ k, |θ k * v k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin r, ‖θ‖ * s := Finset.sum_le_sum fun k _ => by
            rw [abs_mul]
            exact mul_le_mul (norm_le_pi_norm θ k) (hv k) (abs_nonneg _) (norm_nonneg _)
        _ = r * s * ‖θ‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ κ * ‖θ‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            by_cases hr0 : r = 0
            · subst hr0; rw [Nat.cast_zero, zero_mul]; linarith
            · have hs0 : 0 ≤ s := (abs_nonneg _).trans (hv ⟨0, Nat.pos_of_ne_zero hr0⟩)
              have : (r : ℝ) ≤ 8 := by exact_mod_cast hr
              nlinarith
    rcases i with _ | i
    · rw [norm_iteratedFDeriv_zero, zero_add, pow_one]
      exact hφn.trans (le_mul_of_one_le_left (by linarith) (by linarith))
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i), Pi.zero_apply, norm_zero]
      positivity

end Rules

/-! ### 2. The letter -/

lemma envq_abs_exp_sub_one (s : ℝ) : |Real.exp s - 1| ≤ |s| * Real.exp |s| := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hs))]
    have h1 := Real.add_one_le_exp (-s)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos s).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  · rw [abs_of_nonpos hs, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hs))]
    have h1 := Real.add_one_le_exp s
    have h2 := Real.one_le_exp (neg_nonneg.mpr hs)
    nlinarith

/-- The letter `exp h - 1`. -/
theorem envq_jet_letter {r : ℕ} {h : (Fin r → ℝ) → ℝ} {η N κ : ℝ} (hh : envqJet h (η * N) κ) (hη : 0 < η)
    (hη1 : η ≤ 1) (hN : 1 ≤ N) (hκ : 1 ≤ κ) :
    ContDiffAt ℝ 8 (fun θ => Real.exp (h θ) - 1) 0 ∧ (r ≤ 8 →
      |iteratedFDeriv ℝ r (fun θ => Real.exp (h θ) - 1) 0 (fun i => Pi.single i 1)| ≤
        (Nat.factorial 8 : ℝ) * (η * N * Real.exp (η * N)) * (N * κ) ^ r) := by
  refine ⟨(Real.contDiff_exp.contDiffAt.comp _ hh.1).sub contDiffAt_const, fun hr => ?_⟩
  have hN0 : 0 < N := by linarith
  set k : (Fin r → ℝ) → ℝ := fun θ => η⁻¹ * h θ with hk
  have hkj : envqJet k N κ := by
    have h1 := envq_jet_const_mul hh η⁻¹
    rwa [abs_of_pos (inv_pos.mpr hη), ← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] at h1
  let G : ℝ → ℝ := fun s => Real.exp (η * s) - 1
  have hG : ContDiff ℝ 8 G := (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub contDiff_const
  have hcomp : (fun θ => Real.exp (h θ) - 1) = G ∘ k := by
    funext θ
    simp only [G, k, Function.comp, ← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul]
  have hk0 : |k 0| ≤ N := by
    have h1 := hkj.2 hr 0 (Nat.zero_le _)
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one] at h1
  have hexp : Real.exp (η * k 0) ≤ Real.exp (η * N) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hk0) hη.le)
  have hηN : η ≤ η * N := le_mul_of_one_le_right hη.le hN
  have hout : ∀ j ≤ r, ‖iteratedFDeriv ℝ j G (k 0)‖ ≤ η * N * Real.exp (η * N) := by
    intro j hj
    rcases j with _ | j
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      refine (envq_abs_exp_sub_one _).trans ?_
      have h1 : |η * k 0| ≤ η * N := by
        rw [abs_mul, abs_of_pos hη]; exact mul_le_mul_of_nonneg_left hk0 hη.le
      exact mul_le_mul h1 (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le (by positivity)
    · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have h1 : iteratedDeriv (j + 1) G (k 0) = η ^ (j + 1) * Real.exp (η * k 0) := by
        have h2 : iteratedDeriv (j + 1) G = iteratedDeriv (j + 1) fun s => Real.exp (η * s) := by
          rw [iteratedDeriv_succ', iteratedDeriv_succ']
          congr 1
          funext s
          exact deriv_sub_const _
        rw [h2, iteratedDeriv_exp_const_mul]
      rw [h1, Real.norm_eq_abs, abs_of_pos (by positivity)]
      refine mul_le_mul ((pow_le_of_le_one hη.le hη1 (Nat.succ_ne_zero j)).trans hηN) hexp (Real.exp_pos _).le
        (by positivity)
  have hin : ∀ j, 1 ≤ j → j ≤ r → ‖iteratedFDeriv ℝ j k 0‖ ≤ (N * κ) ^ j := fun j hj1 hj => by
    refine (hkj.2 hr j (hj.trans hr)).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hN (by omega)) (by positivity)
  have hmain := norm_iteratedFDeriv_comp_le_at hG.contDiffAt hkj.1 hr hout hin
  rw [← hcomp] at hmain
  have hev := (iteratedFDeriv ℝ r (fun θ => Real.exp (h θ) - 1) 0).le_opNorm
    (fun i => (Pi.single i 1 : Fin r → ℝ))
  rw [Finset.prod_eq_one fun i _ => by rw [Pi.norm_single, norm_one], mul_one, Real.norm_eq_abs] at hev
  refine hev.trans (hmain.trans ?_)
  have hfac : (r.factorial : ℝ) ≤ (Nat.factorial 8 : ℝ) := by exact_mod_cast Nat.factorial_le hr
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (by positivity)) (by positivity)

/-- **Absorption of the losses.** -/
theorem envq_letter_close {η T F Q B : ℝ} (hη : 0 ≤ η) (hT : 0 < T) (hT1 : T ≤ 1) (hF : 0 ≤ F) (hQ : 1 ≤ Q)
    (hB : 1 ≤ B) (h : envqK * Q ^ 8 * η ≤ T ^ 10) {r : ℕ} (hr : r ≤ 8) :
    (Nat.factorial 8 : ℝ) * (η * (1 + F) * Real.exp (η * (1 + F))) * ((1 + F) * (Q * B)) ^ r ≤
      B ^ 8 * (T / 2) * Real.exp (T * F) := by
  have hQ8 : 1 ≤ Q ^ 8 := one_le_pow₀ hQ
  have hηT : η ≤ T / 20 := by
    have h1 : 20 * η ≤ envqK * Q ^ 8 * η := by
      refine mul_le_mul_of_nonneg_right ?_ hη
      nlinarith [envq_K_ge]
    have h2 : T ^ 10 ≤ T := pow_le_of_le_one hT.le hT1 (by norm_num)
    linarith
  have h1F : 1 ≤ 1 + F := by linarith
  have hbase : 1 ≤ (1 + F) * (Q * B) := one_le_mul_of_one_le_of_one_le h1F (one_le_mul_of_one_le_of_one_le hQ hB)
  have hpow : ((1 + F) * (Q * B)) ^ r ≤ (1 + F) ^ 8 * (Q ^ 8 * B ^ 8) := by
    refine (pow_le_pow_right₀ hbase hr).trans (le_of_eq ?_)
    ring
  have hexp1 : Real.exp (η * (1 + F)) ≤ 3 * Real.exp (T * F / 20) := by
    have h1 : η * (1 + F) ≤ 1 + T * F / 20 := by nlinarith
    calc Real.exp (η * (1 + F)) ≤ Real.exp (1 + T * F / 20) := Real.exp_le_exp.mpr h1
      _ = Real.exp 1 * Real.exp (T * F / 20) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num)) (Real.exp_pos _).le
  have hF9 : (1 + F) ^ 9 ≤ (20 / T) ^ 9 * Real.exp (9 * (T * F / 20)) := by
    have h1 : 1 + F ≤ 20 / T * Real.exp (T * F / 20) := by
      have h2 := Real.add_one_le_exp (T * F / 20)
      have h3 : 1 + F ≤ 20 / T * (T * F / 20 + 1) := by
        have h4 : 20 / T * (T * F / 20 + 1) = F + 20 / T := by field_simp
        have h5 : 1 ≤ 20 / T := by rw [le_div_iff₀ hT]; linarith
        rw [h4]; linarith
      exact h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    refine (pow_le_pow_left₀ (by linarith) h1 9).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring
  have hexp2 : Real.exp (9 * (T * F / 20)) * Real.exp (T * F / 20) ≤ Real.exp (T * F) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hT.le hF])
  have hT9 : T ^ 10 * (20 / T) ^ 9 = 20 ^ 9 * T := by field_simp
  have hB8 : 0 ≤ B ^ 8 := by positivity
  have hK0 : 0 ≤ envqK := by linarith [envq_K_ge]
  calc (Nat.factorial 8 : ℝ) * (η * (1 + F) * Real.exp (η * (1 + F))) * ((1 + F) * (Q * B)) ^ r
      ≤ (Nat.factorial 8 : ℝ) * (η * (1 + F) * (3 * Real.exp (T * F / 20))) * ((1 + F) ^ 8 * (Q ^ 8 * B ^ 8)) := by
        gcongr
    _ = B ^ 8 * ((Nat.factorial 8 : ℝ) * 3 * Q ^ 8 * η * Real.exp (T * F / 20) * (1 + F) ^ 9) := by ring
    _ ≤ B ^ 8 * ((Nat.factorial 8 : ℝ) * 3 * Q ^ 8 * η * Real.exp (T * F / 20) *
          ((20 / T) ^ 9 * Real.exp (9 * (T * F / 20)))) := by gcongr
    _ = B ^ 8 * ((envqK * Q ^ 8 * η) * (20 / T) ^ 9 / (2 * 20 ^ 9) *
          (Real.exp (9 * (T * F / 20)) * Real.exp (T * F / 20))) := by unfold envqK; ring
    _ ≤ B ^ 8 * (T ^ 10 * (20 / T) ^ 9 / (2 * 20 ^ 9) * Real.exp (T * F)) := by gcongr
    _ = _ := by rw [hT9]; ring

/-- The size alone. -/
theorem envq_letter_size {η T F s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hF : 0 ≤ F) (hs : |s| ≤ η * (1 + F))
    (h : envqK * η ≤ T ^ 10) : |Real.exp s - 1| ≤ T / 2 * Real.exp (T * F) := by
  have hη : 0 ≤ η := by
    by_contra hneg
    have := (abs_nonneg s).trans hs
    nlinarith
  have h1 := envq_letter_close (r := 0) hη hT hT1 hF le_rfl le_rfl (by simpa using h) (Nat.zero_le _)
  rw [pow_zero, mul_one, one_pow, one_mul] at h1
  have h2 : 0 ≤ η * (1 + F) := by positivity
  refine (envq_abs_exp_sub_one s).trans (le_trans ?_ h1)
  refine le_trans (mul_le_mul hs (Real.exp_le_exp.mpr hs) (Real.exp_pos _).le h2) ?_
  exact le_mul_of_one_le_left (by positivity) envq_one_le_fac

end PCMMassGap
