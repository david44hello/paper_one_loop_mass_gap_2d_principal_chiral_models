-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitCumulant30B
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib

/-!
# Section 3, the canonical orbit: connected expectations of functions

`cexp μ f` is the connected expectation of `f 0` with `f 1, ..., f n` under the probability measure `μ`. If each
factor is an absolutely convergent sum, the connected expectation is the corresponding multiple sum
(`hasSum_cexp`). If the factors `f 1, ..., f n` are equal, it is given by the usual recursion
(`ursell_of_card`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open MeasureTheory

/-! ### 1. Multiple sums of a multilinear expression -/

lemma summable_mul_pair {α β : Type} {f : α → ℝ} {g : β → ℝ} (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) : Summable fun p : α × β => f p.1 * g p.2 :=
  hf.mul_of_nonneg hg hf0 hg0

/-- If `U` can be expanded in each argument separately, it can be expanded in all arguments at once. -/
theorem hasSum_multilinear {𝓕 : Type} (G : Set 𝓕) :
    ∀ (n : ℕ) {κ : Fin n → Type} (U : (Fin n → 𝓕) → ℝ) (f : Fin n → 𝓕) (g : ∀ t, κ t → 𝓕)
      (a : ∀ t, κ t → ℝ) (B : ℝ),
      (∀ t (h : Fin n → 𝓕), (∀ s, h s ∈ G) → h t = f t →
        HasSum (fun i => a t i * U (Function.update h t (g t i))) (U h)) →
      (∀ h : Fin n → 𝓕, (∀ s, h s ∈ G) → |U h| ≤ B) → (∀ t, f t ∈ G) → (∀ t i, g t i ∈ G) →
      (∀ t, Summable fun i => |a t i|) →
      (Summable fun i : ∀ t, κ t => ∏ t, |a t (i t)|) ∧
      HasSum (fun i : ∀ t, κ t => (∏ t, a t (i t)) * U fun t => g t (i t)) (U f) := by
  intro n
  induction n with
  | zero =>
    intro κ U f g a B _ _ _ _ _
    have hU : ∀ i : ∀ t : Fin 0, κ t, (∏ t, a t (i t)) * U (fun t => g t (i t)) = U f := fun i => by
      rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      congr 1
      exact funext fun t => t.elim0
    have : Unique (∀ t : Fin 0, κ t) := ⟨⟨fun t => t.elim0⟩, fun i => funext fun t => t.elim0⟩
    refine ⟨Summable.of_finite, ?_⟩
    simp only [hU]
    simpa using hasSum_unique fun _ : ∀ t : Fin 0, κ t => U f
  | succ n ih =>
    intro κ U f g a B h1 h2 hf hg ha
    let e : (κ 0 × ∀ t : Fin n, κ t.succ) ≃ ∀ t, κ t := Fin.consEquiv κ
    have he0 : ∀ p, e p 0 = p.1 := fun p => rfl
    have hes : ∀ p (t : Fin n), e p t.succ = p.2 t := fun p t => rfl
    have hB : 0 ≤ B := (abs_nonneg _).trans (h2 f hf)
    -- the expansion of the last arguments at a fixed first argument
    have hrec : ∀ x ∈ G, (Summable fun i : ∀ t : Fin n, κ t.succ => ∏ t, |a t.succ (i t)|) ∧
        HasSum (fun i : ∀ t : Fin n, κ t.succ => (∏ t, a t.succ (i t)) *
          U (Fin.cons x fun t => g t.succ (i t))) (U (Fin.cons x fun t => f t.succ)) := by
      intro x hx
      refine ih (κ := fun t => κ t.succ) (fun h => U (Fin.cons x h)) (fun t => f t.succ)
        (fun t => g t.succ) (fun t => a t.succ) B (fun t h hh hht => ?_) (fun h hh => h2 _ fun s => ?_)
        (fun t => hf _) (fun t i => hg _ i) fun t => ha _
      · have h3 := h1 t.succ (Fin.cons x h) (fun s => by
          refine Fin.cases hx (fun s => ?_) s
          simpa using hh s) (by simpa using hht)
        refine h3.congr_fun fun i => ?_
        rw [← Fin.cons_update]
      · refine Fin.cases hx (fun s => ?_) s
        simpa using hh s
    have hg0 : ∀ i : ∀ t : Fin n, κ t.succ, 0 ≤ ∏ t, |a t.succ (i t)| := fun i =>
      Finset.prod_nonneg fun _ _ => abs_nonneg _
    have hsum0 := summable_mul_pair (ha 0) (hrec (f 0) (hf 0)).1 (fun _ => abs_nonneg _) hg0
    have hsum1 : Summable ((fun i : ∀ t, κ t => ∏ t, |a t (i t)|) ∘ e) :=
      hsum0.congr fun p => by
        simp only [Function.comp_apply]
        rw [Fin.prod_univ_succ]; rfl
    have hs : Summable fun i : ∀ t, κ t => ∏ t, |a t (i t)| := e.summable_iff.mp hsum1
    refine ⟨hs, ?_⟩
    have hterm : Summable fun i : ∀ t, κ t => (∏ t, a t (i t)) * U fun t => g t (i t) := by
      refine Summable.of_norm_bounded (hs.mul_right B) fun i => ?_
      rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
      exact mul_le_mul_of_nonneg_left (h2 _ fun t => hg t _)
        (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    have hval : ∑' i : ∀ t, κ t, (∏ t, a t (i t)) * U (fun t => g t (i t)) = U f := by
      have hterm' : Summable fun p : κ 0 × (∀ t : Fin n, κ t.succ) =>
          (∏ t, a t (e p t)) * U fun t => g t (e p t) := e.summable_iff.mpr hterm
      rw [← e.tsum_eq, hterm'.tsum_prod]
      have h0 := h1 0 f hf rfl
      rw [← h0.tsum_eq]
      refine tsum_congr fun i₀ => ?_
      have h4 := (hrec (g 0 i₀) (hg 0 i₀)).2
      have h5 : Function.update f 0 (g 0 i₀) = Fin.cons (g 0 i₀) fun t => f t.succ := by
        rw [← Fin.cons_self_tail f, Fin.update_cons_zero]; rfl
      rw [h5, ← h4.tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun i => ?_
      rw [Fin.prod_univ_succ, ← mul_assoc]
      congr 2
      funext t
      refine Fin.cases rfl (fun t => ?_) t
      rfl
    rw [← hval]
    exact hterm.hasSum

/-! ### 2. Connected expectations -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- Connected expectation of `f 0` with `f 1, ..., f n`. -/
noncomputable def cexp (μ : Measure Ω) {n : ℕ} (f : Fin (n + 1) → Ω → ℝ) : ℝ :=
  ursell (fun S : Finset (Fin n) => ∫ ω, f 0 ω * ∏ t ∈ S, f t.succ ω ∂μ)
    (fun S => ∫ ω, ∏ t ∈ S, f t.succ ω ∂μ) Finset.univ

/-- The connected part of real moment functions that are bounded is bounded. -/
lemma ursell_real_bound {τ : Type} [DecidableEq τ] (n : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ K' : ℝ, 1 ≤ K' ∧ ∀ (N D : Finset τ → ℝ) (S : Finset τ), S.card ≤ n → (∀ T ⊆ S, |N T| ≤ K) →
      (∀ T ⊆ S, |D T| ≤ K) → |ursell N D S| ≤ K' := by
  obtain ⟨K', hK', h⟩ := ursell_bounds (τ := τ) n hK
  refine ⟨K', hK', fun N D S hS hN hD => ?_⟩
  have hdiag : ∀ a : ℝ, pairNorm 0 (a, a) = |a| := fun a => pairNorm_diag a
  have h1 := (h (A := 0) (η := 0) le_rfl le_rfl (fun T => (N T, N T)) (fun T => (N T, N T))
    (fun T => (D T, D T)) (fun T => (D T, D T)) S hS (fun T hT => by rw [hdiag]; exact hN T hT)
    (fun T hT => by rw [hdiag]; exact hD T hT) (fun T hT => by rw [hdiag]; exact hD T hT)
    (fun T _ => by rw [sub_self, pairNorm_zero, mul_zero])
    fun T _ => by rw [sub_self, pairNorm_zero, mul_zero]).1
  have h2 : (ursell (fun T => ((N T, N T) : RPair)) (fun T => (D T, D T)) S).1 = ursell N D S :=
    map_ursell (RingHom.fst ℝ ℝ) _ _ S
  rw [← h2]
  exact ((norm_fst_le _).trans (norm_le_pairNorm le_rfl _)).trans h1

/-- Functions bounded by `H`. -/
def BddBy (μ : Measure Ω) (H : Ω → ℝ) : Set (Ω → ℝ) :=
  {f | AEStronglyMeasurable f μ ∧ ∀ ω, |f ω| ≤ H ω}

section Bounds

variable {μ : Measure Ω} {H : Ω → ℝ} {n : ℕ}

lemma aesm_prod {f : Fin (n + 1) → Ω → ℝ} (hf : ∀ t, f t ∈ BddBy μ H) (S : Finset (Fin n)) :
    AEStronglyMeasurable (fun ω => ∏ t ∈ S, f t.succ ω) μ :=
  Finset.aestronglyMeasurable_fun_prod S fun t _ => (hf t.succ).1

lemma abs_prod_le (hH1 : ∀ ω, 1 ≤ H ω) {f : Fin (n + 1) → Ω → ℝ} (hf : ∀ t, f t ∈ BddBy μ H)
    (S : Finset (Fin n)) (ω : Ω) : |∏ t ∈ S, f t.succ ω| ≤ H ω ^ n := by
  rw [Finset.abs_prod]
  calc ∏ t ∈ S, |f t.succ ω| ≤ ∏ _t ∈ S, H ω := by
        gcongr with t _
        exact (hf t.succ).2 ω
    _ = H ω ^ S.card := by simp
    _ ≤ H ω ^ n := pow_le_pow_right₀ (hH1 ω) (by simpa using Finset.card_le_univ S)

lemma integrable_prod (hH1 : ∀ ω, 1 ≤ H ω) (hH : Integrable (fun ω => H ω ^ (n + 1)) μ)
    {f : Fin (n + 1) → Ω → ℝ} (hf : ∀ t, f t ∈ BddBy μ H) (S : Finset (Fin n)) :
    Integrable (fun ω => ∏ t ∈ S, f t.succ ω) μ :=
  hH.mono' (aesm_prod hf S) (Filter.Eventually.of_forall fun ω =>
    (abs_prod_le hH1 hf S ω).trans (pow_le_pow_right₀ (hH1 ω) (Nat.le_succ n)))

lemma abs_mul_prod_le (hH1 : ∀ ω, 1 ≤ H ω) {f : Fin (n + 1) → Ω → ℝ} (hf : ∀ t, f t ∈ BddBy μ H)
    (S : Finset (Fin n)) (ω : Ω) : |f 0 ω * ∏ t ∈ S, f t.succ ω| ≤ H ω ^ (n + 1) := by
  rw [abs_mul, pow_succ']
  exact mul_le_mul ((hf 0).2 ω) (abs_prod_le hH1 hf S ω) (abs_nonneg _)
    (zero_le_one.trans (hH1 ω))

lemma integrable_mul_prod (hH1 : ∀ ω, 1 ≤ H ω) (hH : Integrable (fun ω => H ω ^ (n + 1)) μ)
    {f : Fin (n + 1) → Ω → ℝ} (hf : ∀ t, f t ∈ BddBy μ H) (S : Finset (Fin n)) :
    Integrable (fun ω => f 0 ω * ∏ t ∈ S, f t.succ ω) μ :=
  hH.mono' ((hf 0).1.mul (aesm_prod hf S)) (Filter.Eventually.of_forall fun ω =>
    abs_mul_prod_le hH1 hf S ω)

/-- Uniform bound of the connected expectation of bounded functions. -/
lemma exists_cexp_bound (hH1 : ∀ ω, 1 ≤ H ω) (hH : Integrable (fun ω => H ω ^ (n + 1)) μ) :
    ∃ B : ℝ, ∀ f : Fin (n + 1) → Ω → ℝ, (∀ t, f t ∈ BddBy μ H) → |cexp μ f| ≤ B := by
  set K : ℝ := max 1 (∫ ω, H ω ^ (n + 1) ∂μ) with hK
  obtain ⟨K', _, h⟩ := ursell_real_bound (τ := Fin n) n (le_max_left 1 (∫ ω, H ω ^ (n + 1) ∂μ))
  refine ⟨K', fun f hf => h _ _ _ (by simp) (fun T _ => ?_) fun T _ => ?_⟩
  · have h1 := norm_integral_le_of_norm_le (f := fun ω => f 0 ω * ∏ t ∈ T, f t.succ ω) hH
      (Filter.Eventually.of_forall fun ω => abs_mul_prod_le hH1 hf T ω)
    exact h1.trans (le_max_right _ _)
  · have h1 := norm_integral_le_of_norm_le (f := fun ω => ∏ t ∈ T, f t.succ ω) hH
      (Filter.Eventually.of_forall fun ω =>
        (abs_prod_le hH1 hf T ω).trans (pow_le_pow_right₀ (hH1 ω) (Nat.le_succ n)))
    exact h1.trans (le_max_right _ _)

/-- Termwise integration of an absolutely convergent sum against a bounded function. -/
lemma hasSum_integral_mul {κ : Type} [Countable κ] {a : κ → ℝ} (ha : Summable fun i => |a i|)
    {g : κ → Ω → ℝ} {f p : Ω → ℝ} {Q : Ω → ℝ} (hf : ∀ ω, f ω = ∑' i, a i * g i ω)
    (hg : ∀ i, AEStronglyMeasurable (fun ω => g i ω * p ω) μ) (hQ : Integrable Q μ)
    (hgp : ∀ i ω, |g i ω * p ω| ≤ Q ω) :
    HasSum (fun i => a i * ∫ ω, g i ω * p ω ∂μ) (∫ ω, f ω * p ω ∂μ) := by
  have h1 : ∀ i, Integrable (fun ω => a i * (g i ω * p ω)) μ := fun i =>
    (hQ.mono' (hg i) (Filter.Eventually.of_forall fun ω => hgp i ω)).const_mul _
  have hQ0 : 0 ≤ ∫ ω, |Q ω| ∂μ := integral_nonneg fun ω => abs_nonneg _
  have h2 : Summable fun i => ∫ ω, ‖a i * (g i ω * p ω)‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun ω => norm_nonneg _) (fun i => ?_)
      (ha.mul_right (∫ ω, |Q ω| ∂μ))
    rw [← integral_const_mul]
    refine integral_mono (h1 i).norm (hQ.abs.const_mul _) fun ω => ?_
    change ‖a i * (g i ω * p ω)‖ ≤ |a i| * |Q ω|
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((hgp i ω).trans (le_abs_self _)) (abs_nonneg _)
  have h3 := hasSum_integral_of_summable_integral_norm h1 h2
  simp only [integral_const_mul] at h3
  convert h3 using 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  rw [hf ω, ← tsum_mul_right]
  exact tsum_congr fun i => by ring

/-- **Expansion of the connected expectation.** If each factor is an absolutely convergent sum of bounded
functions, the connected expectation is the multiple sum. -/
theorem hasSum_cexp (hH1 : ∀ ω, 1 ≤ H ω) (hH : Integrable (fun ω => H ω ^ (n + 1)) μ)
    {κ : Fin (n + 1) → Type} [∀ t, Countable (κ t)] {f : Fin (n + 1) → Ω → ℝ}
    {g : ∀ t, κ t → Ω → ℝ} {a : ∀ t, κ t → ℝ} (hf : ∀ t, f t ∈ BddBy μ H)
    (hg : ∀ t i, g t i ∈ BddBy μ H) (ha : ∀ t, Summable fun i => |a t i|)
    (hfg : ∀ t ω, f t ω = ∑' i, a t i * g t i ω) :
    HasSum (fun i : ∀ t, κ t => (∏ t, a t (i t)) * cexp μ fun t => g t (i t)) (cexp μ f) := by
  classical
  obtain ⟨B, hB⟩ := exists_cexp_bound (n := n) hH1 hH
  refine (hasSum_multilinear (BddBy μ H) (n + 1) (cexp μ) f g a B (fun t h hh hht => ?_) hB hf hg
    ha).2
  have hsummand : ∀ ω, h t ω = ∑' i, a t i * g t i ω := fun ω => by rw [hht]; exact hfg t ω
  refine Fin.cases (motive := fun t => (∀ ω, h t ω = ∑' i, a t i * g t i ω) →
    HasSum (fun i => a t i * cexp μ (Function.update h t (g t i))) (cexp μ h)) (fun hs => ?_)
    (fun t hs => ?_) t hsummand
  · -- the anchored factor
    unfold cexp
    have h1 : ∀ S : Finset (Fin n), HasSum (fun i => a 0 i *
        ∫ ω, g 0 i ω * ∏ t ∈ S, h t.succ ω ∂μ) (∫ ω, h 0 ω * ∏ t ∈ S, h t.succ ω ∂μ) := fun S =>
      hasSum_integral_mul (ha 0) hs (fun i => (hg 0 i).1.mul (aesm_prod hh S)) hH fun i ω => by
        rw [abs_mul, pow_succ']
        exact mul_le_mul ((hg 0 i).2 ω) (abs_prod_le hH1 hh S ω) (abs_nonneg _)
          (zero_le_one.trans (hH1 ω))
    have h2 := hasSum_ursell_anchor (D := fun S => ∫ ω, ∏ t ∈ S, h t.succ ω ∂μ) h1 Finset.univ
    refine h2.congr_fun fun i => ?_
    congr 1
  · -- one of the other factors
    unfold cexp
    have hupd0 : ∀ i, Function.update h t.succ (g t.succ i) 0 = h 0 := fun i =>
      Function.update_of_ne (Fin.succ_ne_zero t).symm _ _
    have hupd : ∀ i (s : Fin n), s ≠ t → Function.update h t.succ (g t.succ i) s.succ = h s.succ :=
      fun i s hs => Function.update_of_ne (fun h => hs (Fin.succ_injective _ h)) _ _
    have hprod : ∀ i (S : Finset (Fin n)), t ∈ S → ∀ ω,
        ∏ s ∈ S, Function.update h t.succ (g t.succ i) s.succ ω =
          g t.succ i ω * ∏ s ∈ S.erase t, h s.succ ω := fun i S hS ω => by
      rw [← Finset.mul_prod_erase S _ hS, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun s hs => by rw [hupd i s (Finset.ne_of_mem_erase hs)]
    have hprod' : ∀ i (S : Finset (Fin n)), t ∉ S → ∀ ω,
        ∏ s ∈ S, Function.update h t.succ (g t.succ i) s.succ ω = ∏ s ∈ S, h s.succ ω :=
      fun i S hS ω => Finset.prod_congr rfl fun s hs => by rw [hupd i s fun h => hS (h ▸ hs)]
    have hH' : ∀ ω, 0 ≤ H ω := fun ω => zero_le_one.trans (hH1 ω)
    have hbd : ∀ i (S : Finset (Fin n)), t ∈ S → ∀ ω,
        |g t.succ i ω * ∏ s ∈ S.erase t, h s.succ ω| ≤ H ω ^ n := fun i S hS ω => by
      rw [abs_mul, Finset.abs_prod]
      calc _ ≤ H ω * ∏ _s ∈ S.erase t, H ω := by
            refine mul_le_mul ((hg _ i).2 ω) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) (hH' ω)
            gcongr with s _
            exact (hh s.succ).2 ω
        _ = H ω ^ S.card := by
            rw [Finset.prod_const, Finset.card_erase_of_mem hS, ← pow_succ',
              Nat.sub_add_cancel (Finset.card_pos.mpr ⟨t, hS⟩)]
        _ ≤ _ := pow_le_pow_right₀ (hH1 ω) (by simpa using Finset.card_le_univ S)
    refine hasSum_ursell (t := t) (fun S hS => ?_) (fun S hS => ?_) (fun S hS i => ?_)
      (fun S hS i => ?_) Finset.univ (Finset.mem_univ t)
    · have h1 := hasSum_integral_mul (μ := μ) (p := fun ω => h 0 ω * ∏ s ∈ S.erase t, h s.succ ω)
        (ha t.succ) hs (fun i => (hg t.succ i).1.mul ((hh 0).1.mul (aesm_prod hh _))) hH fun i ω => by
          rw [mul_left_comm, abs_mul, pow_succ']
          exact mul_le_mul ((hh 0).2 ω) (hbd i S hS ω) (abs_nonneg _) (hH' ω)
      convert h1 using 1
      · funext i
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only [hupd0, hprod i S hS ω]; ring
      · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only
        rw [← Finset.mul_prod_erase S _ hS]; ring
    · have h1 := hasSum_integral_mul (μ := μ) (p := fun ω => ∏ s ∈ S.erase t, h s.succ ω)
        (Q := fun ω => H ω ^ (n + 1)) (ha t.succ) hs
        (fun i => (hg t.succ i).1.mul (aesm_prod hh _)) hH
        fun i ω => (hbd i S hS ω).trans (pow_le_pow_right₀ (hH1 ω) (Nat.le_succ n))
      convert h1 using 1
      · funext i
        congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only [hprod i S hS ω])
      · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only
        rw [← Finset.mul_prod_erase S _ hS]
    · exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
        simp only [hupd0, hprod' i S hS ω])
    · exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only [hprod' i S hS ω])

end Bounds

/-! ### 3. Equal factors -/

/-- The connected part of moment functions that depend only on the number of factors. -/
noncomputable def cardUrsell (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  a n - ∑ j : Fin n, (n.choose j) * cardUrsell a b j * b (n - j)

theorem ursell_of_card {τ : Type} [DecidableEq τ] {N D : Finset τ → ℝ} {a b : ℕ → ℝ}
    (hb : b 0 = 1) (hN : ∀ S, N S = a S.card) (hD : ∀ S, D S = b S.card) (S : Finset τ) :
    ursell N D S = cardUrsell a b S.card := by
  induction S using Finset.strongInduction with
  | H S ih =>
    have h1 := sum_ursell N D (by rw [hD, Finset.card_empty, hb]) S
    have h2 : ∑ T ∈ S.powerset, ursell N D T * D (S \ T) =
        ursell N D S + ∑ T ∈ S.ssubsets, cardUrsell a b T.card * b (S.card - T.card) := by
      have h : S.powerset = insert S S.ssubsets := by
        ext T
        simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_ssubsets]
        exact ⟨fun h => h.eq_or_ssubset, fun h => h.elim (fun h => h ▸ subset_rfl) fun h => h.subset⟩
      rw [h, Finset.sum_insert (fun h => (Finset.mem_ssubsets.mp h).ne rfl), hD, sdiff_self,
        Finset.bot_eq_empty, Finset.card_empty, hb, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun T hT => ?_
      have hT' := Finset.mem_ssubsets.mp hT
      rw [ih T hT', hD, Finset.card_sdiff_of_subset hT'.subset]
    have h3 : ∑ T ∈ S.powerset, cardUrsell a b T.card * b (S.card - T.card) =
        ∑ j ∈ Finset.range (S.card + 1), (S.card.choose j) * (cardUrsell a b j * b (S.card - j)) := by
      rw [Finset.sum_powerset_apply_card fun j => cardUrsell a b j * b (S.card - j)]
      exact Finset.sum_congr rfl fun j _ => by rw [nsmul_eq_mul]
    have h4 : ∑ T ∈ S.powerset, cardUrsell a b T.card * b (S.card - T.card) =
        cardUrsell a b S.card + ∑ T ∈ S.ssubsets, cardUrsell a b T.card * b (S.card - T.card) := by
      have h : S.powerset = insert S S.ssubsets := by
        ext T
        simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_ssubsets]
        exact ⟨fun h => h.eq_or_ssubset, fun h => h.elim (fun h => h ▸ subset_rfl) fun h => h.subset⟩
      rw [h, Finset.sum_insert (fun h => (Finset.mem_ssubsets.mp h).ne rfl), Nat.sub_self, hb, mul_one]
    have h5 : cardUrsell a b S.card = a S.card - ∑ j ∈ Finset.range S.card,
        (S.card.choose j) * cardUrsell a b j * b (S.card - j) := by
      rw [cardUrsell, Fin.sum_univ_eq_sum_range
        (fun j => (S.card.choose j : ℝ) * cardUrsell a b j * b (S.card - j))]
    rw [h2, hN] at h1
    rw [h4, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, hb] at h3
    have h6 : ∑ j ∈ Finset.range S.card, (S.card.choose j : ℝ) * (cardUrsell a b j * b (S.card - j)) =
        ∑ j ∈ Finset.range S.card, (S.card.choose j : ℝ) * cardUrsell a b j * b (S.card - j) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [h6] at h3
    push_cast at h3
    linarith

end PCMMassGap
