-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitTaylor30B
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib

/-!
# Section 3, the canonical orbit: composition of Taylor expansions

* `Tay.aeval`: a polynomial of finitely many expansions is an expansion, with a constant that depends only
  on the polynomial and on the bound of the arguments.
* `HasPoly`: a function of finitely many real variables has a Taylor polynomial at zero.
  `hasPoly_of_contDiffAt` gives it for every smooth function.
* `Tay.comp`: the composition of such a function with expansions that vanish at zero.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

variable {Λ : Type}

namespace TayAt

variable {A : ℝ} {w : Λ → ℝ} {J : ℕ} {r B : ℝ} {F : (Λ → ℝ) → RPair} {P : ℕ → Fam Λ}

/-- A homogeneous polynomial of positive degree vanishes at zero. -/
lemma ev_zero_of_pos (h : TayAt A w J r B F P) {j : ℕ} (hj : j ≠ 0) :
    (P j).ev (fun _ => 0) = 0 := by
  unfold Fam.ev
  refine (tsum_congr fun i => ?_).trans tsum_zero
  unfold Fam.term
  rw [mprod_const, h.homog j i, zero_pow hj, zero_smul]

/-- The constant term does not depend on the field. -/
lemma ev_zero_eq (h : TayAt A w J r B F P) (ζ ζ' : Λ → ℝ) : (P 0).ev ζ = (P 0).ev ζ' := by
  unfold Fam.ev
  refine tsum_congr fun i => ?_
  unfold Fam.term
  rw [List.length_eq_zero_iff.mp (h.homog 0 i)]
  simp

/-- The constant term is the value at zero. -/
lemma ev_zero (h : TayAt A w J r B F P) (hr : 0 ≤ r) (ζ : Λ → ℝ) :
    (P 0).ev ζ = F (fun _ => 0) := by
  have h1 := h.rem (fun _ => 0) 0 le_rfl zero_le_one (fun _ => by simpa using hr) (by simp)
  rw [zero_pow (Nat.succ_ne_zero J), mul_zero] at h1
  have h2 := sub_eq_zero.mp (norm_le_zero_iff.mp h1)
  rw [h2, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add, h.ev_zero_eq ζ (fun _ => 0)]
  exact fun j _ => h.ev_zero_of_pos (Nat.succ_ne_zero j)

end TayAt

namespace Tay

variable {A : ℝ} {w : Λ → ℝ} {J : ℕ} {r r' B B' : ℝ} {F G : (Λ → ℝ) → RPair}

lemma nonneg (h : Tay A w J r B F) : 0 ≤ B := h.choose_spec.nonneg

lemma mono (h : Tay A w J r B F) (hB : B ≤ B') (hr : r' ≤ r) : Tay A w J r' B' F :=
  let ⟨P, hP⟩ := h; ⟨P, hP.mono hB hr⟩

lemma const (hA : 0 ≤ A) {c : RPair} (hc : pairNorm A c ≤ B) : Tay A w J r B (fun _ => c) :=
  ⟨_, TayAt.const hA hc⟩

lemma mul (hA : 0 ≤ A) (hw1 : ∀ x, 1 ≤ w x) (hF : Tay A w J r B F) (hG : Tay A w J r B' G) :
    Tay A w J r (TayAt.mulConst J * (B * B')) (fun ζ => F ζ * G ζ) :=
  let ⟨_, hP⟩ := hF; let ⟨_, hQ⟩ := hG; ⟨_, hP.mul hA hw1 hQ⟩

lemma fsum {κ : Type} [Fintype κ] (hA : 0 ≤ A) (hw1 : ∀ x, 1 ≤ w x) (hr : r ≤ 1)
    {F : κ → (Λ → ℝ) → RPair} {b : κ → ℝ} (h : ∀ k, Tay A w J r (b k) (F k)) :
    Tay A w J r (∑ k, b k) (fun ζ => ∑ k, F k ζ) := by
  choose P hP using h
  exact ⟨_, TayAt.fsum hA hw1 hr hP⟩

lemma ksum {κ : Type} (hA : 0 ≤ A) (hw1 : ∀ x, 1 ≤ w x) (hr : r ≤ 1) {a : κ → RPair}
    {F : κ → (Λ → ℝ) → RPair} {b : κ → ℝ} (h : ∀ k, Tay A w J r (b k) (F k))
    (hb : ∀ S : Finset κ, ∑ k ∈ S, pairNorm A (a k) * b k ≤ B) :
    Tay A w J r B (fun ζ => ∑' k, a k * F k ζ) := by
  choose P hP using h
  exact ⟨_, TayAt.ksum hA hw1 hr hP hb⟩

lemma add (hA : 0 ≤ A) (hw1 : ∀ x, 1 ≤ w x) (hr : r ≤ 1) (hF : Tay A w J r B F)
    (hG : Tay A w J r B' G) : Tay A w J r (B + B') (fun ζ => F ζ + G ζ) := by
  have h := fsum (κ := Bool) (F := fun k => if k then F else G) (b := fun k => if k then B else B')
    hA hw1 hr (fun k => by cases k <;> simpa)
  simpa using h

lemma smul (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x) {c : RPair} {b : ℝ} (hc : pairNorm A c ≤ b)
    (h : Tay A w J r B F) : Tay A w J r (b * B) (fun ζ => c * F ζ) :=
  let ⟨_, hP⟩ := h; ⟨_, hP.smul hA hw hc⟩

lemma reweight {w' : Λ → ℝ} (hA : 0 ≤ A) (hw1 : ∀ x, 1 ≤ w x) (hw1' : ∀ x, 1 ≤ w' x) (hr : r ≤ 1)
    {c : ℝ} (hc : 1 ≤ c) (h1 : ∀ x, w' x ≤ c * w x) (h : Tay A w J r B F) :
    Tay A w' J r ((2 * J + 3) * c ^ (J + 1) * B) F :=
  let ⟨_, hP⟩ := h; ⟨_, hP.reweight hA hw1 hw1' hr hc h1⟩

lemma norm_le_of_zero (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x) (hr0 : 0 ≤ r) (h : Tay A w J r B F)
    (h0 : F (fun _ => 0) = 0) {ζ : Λ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hr : ∀ x, |ζ x| ≤ r) (hζ : ∀ x, |ζ x| ≤ s * w x) : ‖F ζ‖ ≤ (J + 1) * B * s :=
  let ⟨_, hP⟩ := h
  hP.norm_le_of_zero hA hw (fun ζ => (hP.ev_zero hr0 ζ).trans h0) hs hs1 hr hζ

/-- Polynomials of expansions. -/
theorem aeval (σ : Type) (p : MvPolynomial σ ℝ) (J : ℕ) (B : ℝ) :
    ∃ B' : ℝ, 0 ≤ B' ∧ ∀ {Λ : Type} {A : ℝ} {w : Λ → ℝ} {r : ℝ}, 0 ≤ A → (∀ x, 1 ≤ w x) → r ≤ 1 →
      ∀ F : σ → (Λ → ℝ) → RPair, (∀ i, Tay A w J r B (F i)) →
        Tay A w J r B' (fun ζ => MvPolynomial.aeval (fun i => F i ζ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨|a|, abs_nonneg a, fun hA _ _ F _ => ?_⟩
    simp only [MvPolynomial.aeval_C]
    exact Tay.const hA (pairNorm_diag a).le
  | add p q hp hq =>
    obtain ⟨b, hb, h1⟩ := hp
    obtain ⟨b', hb', h2⟩ := hq
    refine ⟨b + b', add_nonneg hb hb', fun hA hw hr F hF => ?_⟩
    simp only [map_add]
    exact (h1 hA hw hr F hF).add hA hw hr (h2 hA hw hr F hF)
  | mul_X p i hp =>
    obtain ⟨b, hb, h1⟩ := hp
    refine ⟨TayAt.mulConst J * (b * |B|), by unfold TayAt.mulConst; positivity,
      fun hA hw hr F hF => ?_⟩
    simp only [map_mul, MvPolynomial.aeval_X]
    exact (h1 hA hw hr F hF).mul hA hw ((hF i).mono (le_abs_self B) le_rfl)

end Tay

/-! ### Functions of finitely many variables -/

/-- `G` agrees with a polynomial up to an error of order `J + 1` near zero. -/
def HasPoly {σ : Type} (J : ℕ) (G : (σ → ℝ) → ℝ) : Prop :=
  ∃ (p : MvPolynomial σ ℝ) (C r₀ : ℝ), 0 ≤ C ∧ 0 < r₀ ∧ ∀ (x : σ → ℝ) (s : ℝ), 0 ≤ s → s ≤ r₀ →
    (∀ i, |x i| ≤ s) → |G x - MvPolynomial.eval x p| ≤ C * s ^ (J + 1)

/-- A smooth function has Taylor polynomials. -/
theorem hasPoly_of_contDiffAt {σ : Type} [Fintype σ] {J : ℕ} {G : (σ → ℝ) → ℝ}
    (hG : ContDiffAt ℝ (J + 1) G 0) : HasPoly J G := by
  classical
  -- a neighborhood on which the function is smooth and its last derivative is bounded
  have hcont : ContinuousAt (iteratedFDeriv ℝ (J + 1) G) 0 :=
    hG.continuousAt_iteratedFDeriv (by norm_cast)
  obtain ⟨C, hC⟩ : ∃ C, C = ‖iteratedFDeriv ℝ (J + 1) G 0‖ + 1 := ⟨_, rfl⟩
  have hbd : ∀ᶠ x in nhds (0 : σ → ℝ), ‖iteratedFDeriv ℝ (J + 1) G x‖ < C :=
    hcont.norm.eventually_lt continuousAt_const (by rw [hC]; linarith)
  have hsm : ∀ᶠ x in nhds (0 : σ → ℝ), ContDiffAt ℝ (J + 1) G x := hG.eventually (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hbd.and hsm)
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  -- the polynomial
  let p : MvPolynomial σ ℝ := ∑ k ∈ Finset.range (J + 1), ∑ f : Fin k → σ,
    MvPolynomial.C ((k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k G 0 (fun j => Pi.single (f j) 1)) *
      ∏ j, MvPolynomial.X (f j)
  have hp : ∀ x : σ → ℝ, MvPolynomial.eval x p =
      ∑ k ∈ Finset.range (J + 1), (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k G 0 (fun _ => x) := by
    intro x
    simp only [p, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hx : (fun _ : Fin k => x) = fun _ => ∑ i, x i • (Pi.single i 1 : σ → ℝ) := by
      funext _
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, ContinuousMultilinearMap.map_sum]
    simp_rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring
  refine ⟨p, C, ε / 2, hC0, half_pos hε, fun x s hs hsε hx => ?_⟩
  have hxs : ‖x‖ ≤ s := (pi_norm_le_iff_of_nonneg hs).mpr fun i => by simpa using hx i
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (0 : σ → ℝ) + t • x ∈ Metric.ball (0 : σ → ℝ) ε := by
    intro t ht
    rw [zero_add, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have : t * ‖x‖ ≤ 1 * s := mul_le_mul ht.2 hxs (norm_nonneg _) zero_le_one
    linarith
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (n := J) (f := G) (x := 0) (y := x)
    fun t ht => (hball _ (hmem t ht)).2
  rw [zero_add] at htay
  rw [hp x, htay, add_sub_cancel_left, smul_eq_mul, abs_mul]
  have hint : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ J •
      iteratedFDeriv ℝ (J + 1) G (0 + t • x) (fun _ => x)‖ ≤ C * s ^ (J + 1) * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith [ht.2]) _)]
    have h1 : (1 - t) ^ J ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
    have h2 : ‖iteratedFDeriv ℝ (J + 1) G (0 + t • x) (fun _ => x)‖ ≤ C * s ^ (J + 1) := by
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul (hball _ (hmem t ht')).1.le (pow_le_pow_left₀ (norm_nonneg _) hxs _)
        (pow_nonneg (norm_nonneg _) _) hC0
    calc _ ≤ 1 * (C * s ^ (J + 1)) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hfac : |((J.factorial : ℝ)⁻¹)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast J.factorial_pos)
  calc _ ≤ 1 * (C * s ^ (J + 1) * |1 - 0|) := mul_le_mul hfac hint (norm_nonneg _) zero_le_one
    _ = _ := by simp

lemma aeval_pair_fst {σ : Type} (x : σ → RPair) (p : MvPolynomial σ ℝ) :
    (MvPolynomial.aeval x p).1 = MvPolynomial.eval (fun i => (x i).1) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]; rfl
  | add p q hp hq => rw [map_add, map_add, Prod.fst_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, Prod.fst_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

lemma aeval_pair_snd {σ : Type} (x : σ → RPair) (p : MvPolynomial σ ℝ) :
    (MvPolynomial.aeval x p).2 = MvPolynomial.eval (fun i => (x i).2) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]; rfl
  | add p q hp hq => rw [map_add, map_add, Prod.snd_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, Prod.snd_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

/-- Composition of a function that has a Taylor polynomial with expansions that vanish at zero. -/
theorem Tay.comp {σ : Type} [Finite σ] {J : ℕ} {G : (σ → ℝ) → ℝ} (hG : HasPoly J G) {B r : ℝ}
    (hB : 0 ≤ B) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ B' r' : ℝ, 0 ≤ B' ∧ 0 < r' ∧ r' ≤ r ∧ ∀ {Λ : Type} {A : ℝ} {w : Λ → ℝ}, 0 ≤ A →
      (∀ x, 1 ≤ w x) → ∀ F : σ → (Λ → ℝ) → RPair, (∀ i, Tay A w J r B (F i)) →
        (∀ i, F i (fun _ => 0) = 0) →
        Tay A w J r' B' (fun ζ => (G fun i => (F i ζ).1, G fun i => (F i ζ).2)) := by
  obtain ⟨p, C, r₀, hC, hr₀, hp⟩ := hG
  obtain ⟨B₁, hB₁, h1⟩ := Tay.aeval σ p J B
  set D : ℝ := (J + 1) * B with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨B₁ + C * D ^ (J + 1), min r (r₀ / (D + 1)), by positivity,
    lt_min hr0 (by positivity), min_le_left _ _, fun {Λ A w} hA hw F hF hF0 => ?_⟩
  have hw0 : ∀ x, 0 ≤ w x := fun x => zero_le_one.trans (hw x)
  obtain ⟨P, hP⟩ := (h1 hA hw hr1 F hF).mono le_rfl (min_le_left r (r₀ / (D + 1)))
  refine ⟨P, hP.homog, fun j hj => (hP.norm j hj).mono (by
    have : 0 ≤ C * D ^ (J + 1) := by positivity
    linarith), fun ζ s hs hs1 hζr hζs => ?_⟩
  have hr' : 0 < min r (r₀ / (D + 1)) := lt_min hr0 (by positivity)
  have hr'1 : min r (r₀ / (D + 1)) ≤ 1 := (min_le_left _ _).trans hr1
  have hζr' : ∀ x, |ζ x| ≤ r := fun x => (hζr x).trans (min_le_left _ _)
  -- the smaller of the two scales
  set t : ℝ := min s (min r (r₀ / (D + 1))) with ht
  have ht0 : 0 ≤ t := le_min hs hr'.le
  have ht1 : t ≤ 1 := (min_le_left _ _).trans hs1
  have hζt : ∀ x, |ζ x| ≤ t * w x := fun x => by
    rcases min_choice s (min r (r₀ / (D + 1))) with h | h
    · rw [ht, h]; exact hζs x
    · rw [ht, h]; exact (hζr x).trans (le_mul_of_one_le_right hr'.le (hw x))
  have hFs : ∀ i, ‖F i ζ‖ ≤ D * t := fun i =>
    (hF i).norm_le_of_zero hA hw0 hr0.le (hF0 i) ht0 ht1 hζr' hζt
  have hDt : D * t ≤ r₀ := by
    have h2 : t ≤ r₀ / (D + 1) := (min_le_right _ _).trans (min_le_right _ _)
    calc D * t ≤ (D + 1) * (r₀ / (D + 1)) := mul_le_mul (by linarith) h2 ht0 (by positivity)
      _ = r₀ := by field_simp
  have hDt0 : 0 ≤ D * t := mul_nonneg hD0 ht0
  have hpow : C * (D * t) ^ (J + 1) ≤ C * D ^ (J + 1) * s ^ (J + 1) := by
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht0 (min_le_left _ _) _) (pow_nonneg hD0 _)) hC
  have e1 := (hp (fun i => (F i ζ).1) (D * t) hDt0 hDt
    fun i => (norm_fst_le (F i ζ)).trans (hFs i)).trans hpow
  have e2 := (hp (fun i => (F i ζ).2) (D * t) hDt0 hDt
    fun i => (norm_snd_le (F i ζ)).trans (hFs i)).trans hpow
  have hfst := aeval_pair_fst (fun i => F i ζ) p
  have hsnd := aeval_pair_snd (fun i => F i ζ) p
  have e3 : ‖((G fun i => (F i ζ).1, G fun i => (F i ζ).2) : RPair) -
      MvPolynomial.aeval (fun i => F i ζ) p‖ ≤ C * D ^ (J + 1) * s ^ (J + 1) := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Prod.fst_sub, hfst]; exact e1
    · rw [Prod.snd_sub, hsnd]; exact e2
  have e4 := hP.rem ζ s hs hs1 hζr hζs
  calc _ ≤ ‖((G fun i => (F i ζ).1, G fun i => (F i ζ).2) : RPair) -
          MvPolynomial.aeval (fun i => F i ζ) p‖ +
        ‖MvPolynomial.aeval (fun i => F i ζ) p -
          ∑ j ∈ Finset.range (J + 1), (P j).ev ζ‖ := by
        rw [← sub_add_sub_cancel]; exact norm_add_le _ _
    _ ≤ C * D ^ (J + 1) * s ^ (J + 1) + B₁ * s ^ (J + 1) := add_le_add e3 e4
    _ = _ := by ring

end PCMMassGap
