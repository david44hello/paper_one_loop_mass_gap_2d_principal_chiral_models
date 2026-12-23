-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumLowCumGas30B
public import PCMMassGap.Proofs.SectionThreeVacuumLowCumCexp30B
import Mathlib

/-!
# Section 3, the vacuum part: the marked connected sums through order four

`vacl_order`: for functions `lam w i` the marked connected sums with at most four letters are minus the connected
expectations with at most four factors, up to an error `C lam^5`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory Classical Filter

set_option linter.unusedSectionVars false

section Order

variable {ι S Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {w : ι → Ω → ℝ} {supp : ι → Finset S}

lemma vacl_polyHit_one {N : Finset S → ℕ → ℝ} {ν : ℝ} (hN : ∀ X s, 0 ≤ N X s) (h : PolyHit (1 + 1) ν N) :
    PolyHit 1 ν N := fun x Λ => (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
  (Real.exp_le_exp.mpr (by linarith [(Nat.cast_nonneg p.2 : (0 : ℝ) ≤ p.2)])) (hN _ _)).trans (h x Λ)

/-- Tails of two series. -/
lemma vacl_tail_lip {a a' g : ℕ → ℝ} (ha : Summable a) (ha' : Summable a') (hg : Summable g) (hg0 : ∀ s, 0 ≤ g s)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ s, |a (s + 5) - a' (s + 5)| ≤ K * g (s + 5)) :
    |∑' s, a (s + 5) - ∑' s, a' (s + 5)| ≤ K * ∑' s, g s := by
  have h1 := (summable_nat_add_iff 5).mpr ha
  have h2 := (summable_nat_add_iff 5).mpr ha'
  have h3 := (summable_nat_add_iff 5).mpr hg
  rw [← h1.tsum_sub h2]
  have h4 : |∑' s, (a (s + 5) - a' (s + 5))| ≤ _ := tsum_of_norm_bounded (f := fun s => a (s + 5) - a' (s + 5))
    (h3.mul_left K).hasSum h
  rw [tsum_mul_left] at h4
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ hK)
  rw [← hg.sum_add_tsum_nat_add 5]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun s _ => hg0 s)

lemma vacl_integral_pow (n : ℕ) :
    ∫ lam in (0 : ℝ)..1, (-lam) ^ n / n.factorial = (-1) ^ n / (n + 1).factorial := by
  have h1 : ∀ lam : ℝ, (-lam) ^ n / n.factorial = ((-1) ^ n / n.factorial) * lam ^ n := fun lam => by
    rw [neg_pow]; ring
  rw [intervalIntegral.integral_congr fun lam _ => h1 lam, intervalIntegral.integral_const_mul,
    integral_pow, Nat.factorial_succ]
  have h2 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h3 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.cast_mul, Nat.cast_succ,
    div_mul_div_comm, mul_one, mul_comm (n.factorial : ℝ)]

/-- The connected sums with five letters or more. -/
noncomputable def vaclRest (supp : ι → Finset S) (μ : Measure Ω) (w : ι → Ω → ℝ) (u : ι → ℝ) : ℝ :=
  ∑ Y : Finset S, ∑' s : ℕ, clusG 1 logCoef (fun X s => famAct supp μ w u s X) Y (s + 5)

section Small

variable {κ β ν : ℝ} (hm : ∀ i, Measurable (w i)) (hne : ∀ i, (supp i).Nonempty) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
  (hw : ∀ i ω, |w i ω| ≤ κ) (hβ : 0 < β) (hν : 0 ≤ ν) (hKν : ((∑ i, (supp i).card : ℕ) + 1 : ℝ) * ν ≤ 1)
  (hhit : PolyHit (1 + 1) ν (famMaj supp β)) (hκβ : 20 * κ ≤ β)

include hm hκ0 hκ1 hw hκβ in
lemma vacl_famAct_le {u : ι → ℝ} (hu : ∀ i, |u i| ≤ 2) (X : Finset S) (s : ℕ) :
    |famAct supp μ w u s X| ≤ famMaj supp β X s :=
  (famAct_lip (μ := μ) (supp := supp) hm hκ1 (Y := Finset.univ) (fun i _ => hw i) le_rfl hu hu
    (fun i => by simp) (Finset.subset_univ X) s).1.trans (vacl_famMaj_mono (by positivity) hκβ X s)

include hm hne hκ0 hκ1 hw hβ hν hKν hhit hκβ in
/-- **The logarithm of the mean.** -/
theorem vacl_log (G_kp : KoteckyPreissFacts) {u : ι → ℝ} (hu : ∀ i, |u i| ≤ 2)
    (hmul : ∀ A₁ A₂ : Finset ι, Disjoint (A₁.biUnion supp) (A₂.biUnion supp) →
      famMean μ w u (A₁ ∪ A₂) = famMean μ w u A₁ * famMean μ w u A₂) :
    ∫ ω, Real.exp (-∑ i, u i * w i ω) ∂μ = Real.exp (∑ Y, famLow supp μ w u Y + vaclRest supp μ w u) := by
  have hN := fun X s => vacl_famMaj_nonneg (supp := supp) hβ.le X s
  have hk := vacl_famAct_le (μ := μ) (supp := supp) hm hκ0 hκ1 hw hκβ hu
  have hK : (0 : ℝ) < (∑ i, (supp i).card : ℕ) + 1 := by positivity
  have h1 := vacl_polyHit_one hN hhit
  have hok := vacl_famMaj_ok (supp := supp) hne β
  rw [vacl_gas hm (fun i => ⟨κ, hw i⟩) hne u hmul,
    gasZ_eq_exp G_kp hK hν hKν (k := fun X s => famAct supp μ w u s X) hk hok h1]
  congr 1
  unfold vaclRest
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  have hs : Summable fun s : ℕ => clusG 1 logCoef (fun X s => famAct supp μ w u s X) Y s :=
    Summable.of_norm_bounded ((summable_clus G_kp hK hν hKν hN hok h1).comp_injective (i := fun s : ℕ => (Y, s))
      fun s s' h => (Prod.mk.inj h).2) fun s => abs_clusG_le hk Y s
  exact (hs.sum_add_tsum_nat_add 5).symm

include hm hne hκ0 hκ1 hw hβ hν hKν hhit hκβ in
/-- **The rest is Lipschitz in the couplings.** -/
theorem vacl_rest_lip (G_kp : KoteckyPreissFacts) {u u' : ι → ℝ} (hu : ∀ i, |u i| ≤ 2) (hu' : ∀ i, |u' i| ≤ 2)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : ∀ i, |u i - u' i| ≤ δ) : |vaclRest supp μ w u - vaclRest supp μ w u'| ≤
      δ * ((20 * κ / β) ^ 5 * ∑ Y : Finset S, ∑' s : ℕ, (s : ℝ) * clusG 1 absCoef (famMaj supp β) Y s) := by
  have hN := fun X s => vacl_famMaj_nonneg (supp := supp) hβ.le X s
  have hK : (0 : ℝ) < (∑ i, (supp i).card : ℕ) + 1 := by positivity
  have hok := vacl_famMaj_ok (supp := supp) hne β
  have h1 := vacl_polyHit_one hN hhit
  have hG := vacl_weight_summable G_kp hK hN hok hν hKν hhit
  have hc : ∀ Y s, 0 ≤ clusG 1 absCoef (famMaj supp β) Y s := fun Y s => clusG_nonneg hN Y s
  set c := 20 * κ / β with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by rw [hcdef, div_le_one hβ]; exact hκβ
  have hcβ : 20 * κ = c * β := by rw [hcdef]; field_simp
  unfold vaclRest
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Y _ => ?_)
  have hGY : Summable fun s : ℕ => (s : ℝ) * clusG 1 absCoef (famMaj supp β) Y s :=
    hG.comp_injective (i := fun s : ℕ => (Y, s)) fun s s' h => (Prod.mk.inj h).2
  have hsum : ∀ v : ι → ℝ, (∀ i, |v i| ≤ 2) →
      Summable fun s : ℕ => clusG 1 logCoef (fun X s => famAct supp μ w v s X) Y s := fun v hv =>
    Summable.of_norm_bounded ((summable_clus G_kp hK hν hKν hN hok h1).comp_injective (i := fun s : ℕ => (Y, s))
      fun s s' h => (Prod.mk.inj h).2) fun s =>
        abs_clusG_le (vacl_famAct_le (μ := μ) (supp := supp) hm hκ0 hκ1 hw hκβ hv) Y s
  rw [← mul_assoc]
  refine vacl_tail_lip (hsum u hu) (hsum u' hu') hGY (fun s => mul_nonneg (Nat.cast_nonneg _) (hc _ _))
    (by positivity) fun s => ?_
  have key := fun (X : Finset S) (s' : ℕ) => famAct_lip (μ := μ) (supp := supp) hm hκ1 (Y := Finset.univ)
    (fun i _ => hw i) hδ hu hu' hd (Finset.subset_univ X) s'
  have key' := fun (X : Finset S) (s' : ℕ) => famAct_lip (μ := μ) (supp := supp) hm hκ1 (Y := Finset.univ)
    (fun i _ => hw i) (δ := 0) le_rfl hu' hu' (fun i => by simp) (Finset.subset_univ X) s'
  have h4 := clusG_lip (Y := Y) (s := s + 5) hδ (fun X _ s' => (key X s').1) (fun X _ s' => (key' X s').1)
    fun X _ s' => (key X s').2
  rw [hcβ, vacl_clusG_scale] at h4
  refine h4.trans ?_
  have h5 : c ^ (s + 5) ≤ c ^ 5 := pow_le_pow_of_le_one hc0 hc1 (Nat.le_add_left 5 s)
  have h6 := hc Y (s + 5)
  generalize clusG 1 absCoef (famMaj supp β) Y (s + 5) = x at h6 ⊢
  have h7 : (0 : ℝ) ≤ ((s + 5 : ℕ) : ℝ) := Nat.cast_nonneg _
  generalize ((s + 5 : ℕ) : ℝ) = y at h7 ⊢
  calc _ = δ * (c ^ (s + 5) * (y * x)) := by ring
    _ ≤ δ * (c ^ 5 * (y * x)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (mul_nonneg h7 h6)) hδ
    _ = _ := by ring

end Small

/-! ### The derivative of the logarithm -/

lemma vacl_exp_deriv {v W : Ω → ℝ} (hv : Measurable v) (hW : Measurable W) {B : ℝ}
    (hvB : ∀ ω, |v ω| ≤ B) (hWB : ∀ ω, |W ω| ≤ B) (r : ℝ) :
    HasDerivAt (fun e : ℝ => ∫ ω, Real.exp (-(r * W ω + e * v ω)) ∂μ) (∫ ω, -v ω * Real.exp (-(r * W ω)) ∂μ) 0 := by
  have hB : 0 ≤ B := by
    obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg _).trans (hvB ω)
  have hbd : ∀ e ∈ Metric.ball (0 : ℝ) 1, ∀ ω, -(r * W ω + e * v ω) ≤ |r| * B + B := fun e he ω => by
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at he
    refine (neg_le_abs _).trans ((abs_add_le _ _).trans ?_)
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hWB ω) (abs_nonneg _))
      ((mul_le_mul he.le (hvB ω) (abs_nonneg _) zero_le_one).trans (by rw [one_mul]))
  have hme : ∀ e : ℝ, Measurable fun ω => Real.exp (-(r * W ω + e * v ω)) := fun e =>
    ((hW.const_mul r).add (hv.const_mul e)).neg.exp
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℝ) (x₀ := (0 : ℝ))
    (s := Metric.ball 0 1) (F := fun e ω => Real.exp (-(r * W ω + e * v ω)))
    (F' := fun e ω => -v ω * Real.exp (-(r * W ω + e * v ω))) (bound := fun _ => B * Real.exp (|r| * B + B))
    (Metric.ball_mem_nhds _ one_pos) (Eventually.of_forall fun e => (hme e).aestronglyMeasurable)
    (Integrable.of_bound (hme 0).aestronglyMeasurable (Real.exp (|r| * B + B)) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (hbd 0 (Metric.mem_ball_self one_pos) ω)))
    (hv.neg.mul (hme 0)).aestronglyMeasurable
    (Eventually.of_forall fun ω e he => by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hvB ω) (Real.exp_le_exp.mpr (hbd e he ω)) (Real.exp_pos _).le hB)
    (integrable_const _) (Eventually.of_forall fun ω e _ => by
      have h1 : HasDerivAt (fun e : ℝ => -(r * W ω + e * v ω)) (-v ω) e := by
        have h2 := (((hasDerivAt_id e).mul_const (v ω)).const_add (r * W ω)).fun_neg
        rw [one_mul] at h2
        exact h2
      have h3 := h1.exp
      rw [mul_comm (Real.exp _)] at h3
      exact h3)
  have h1 := h.2
  simp only [zero_mul, add_zero] at h1
  exact h1

/-- **The marked connected sums through order four.** -/
theorem vacl_order (G_kp : KoteckyPreissFacts) (hm : ∀ i, Measurable (w i)) (hb : ∀ i, ∃ B : ℝ, ∀ ω, |w i ω| ≤ B)
    (hne : ∀ i, (supp i).Nonempty) (hmul : ∀ (u : ι → ℝ) (A₁ A₂ : Finset ι),
      Disjoint (A₁.biUnion supp) (A₂.biUnion supp) →
        famMean μ w u (A₁ ∪ A₂) = famMean μ w u A₁ * famMean μ w u A₂) (p : ι → Prop) :
    ∃ C lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      |∑ Y : Finset S, markLow supp μ (fun i ω => lam * w i ω) p Y +
        ∑ n ∈ Finset.range 4, (-1) ^ n / ((n + 1).factorial : ℝ) * lam ^ (n + 1) *
          cexp μ (Fin.cons (fun ω => ∑ i, if p i then w i ω else 0) fun _ : Fin n => fun ω => ∑ i, w i ω)| ≤
        C * lam ^ 5 := by
  choose B hB using hb
  set B₀ : ℝ := 1 + ∑ i, |B i| with hB₀
  have hs0 : 0 ≤ ∑ i, |B i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB1 : 1 ≤ B₀ := by linarith
  have hwB : ∀ i ω, |w i ω| ≤ B₀ := fun i ω => by
    have h1 := Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := (hB i ω).trans (le_abs_self _)
    rw [hB₀]; linarith
  set v : Ω → ℝ := fun ω => ∑ i, if p i then w i ω else 0 with hv
  set W : Ω → ℝ := fun ω => ∑ i, w i ω with hW
  have hvm : Measurable v := Finset.measurable_fun_sum _ fun i _ => by
    split_ifs
    · exact hm i
    · exact measurable_const
  have hWm : Measurable W := Finset.measurable_fun_sum _ fun i _ => hm i
  have hvB : ∀ ω, |v ω| ≤ B₀ := fun ω => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ i, |if p i then w i ω else 0| ≤ ∑ i, |B i| := Finset.sum_le_sum fun i _ => by
      split_ifs
      · exact (hB i ω).trans (le_abs_self _)
      · rw [abs_zero]; exact abs_nonneg _
    linarith
  have hWB : ∀ ω, |W ω| ≤ B₀ := fun ω => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ i, |w i ω| ≤ ∑ i, |B i| := Finset.sum_le_sum fun i _ => (hB i ω).trans (le_abs_self _)
    linarith
  obtain ⟨Cr, hCr, hratio⟩ := vacl_ratio (μ := μ) hvm hWm ⟨B₀, hvB⟩ ⟨B₀, hWB⟩
  obtain ⟨β, hβ, ν, hν, hKν, hhit⟩ := vacl_exists_weight supp
  set D := ∑ Y : Finset S, ∑' s : ℕ, (s : ℝ) * clusG 1 absCoef (famMaj supp β) Y s with hD
  refine ⟨(20 * B₀ / β) ^ 5 * D + Cr, min (min 1 B₀⁻¹) (β / (20 * B₀)), by positivity, fun lam hl hl0 => ?_⟩
  have hl1 : lam ≤ 1 := hl0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hlB : lam * B₀ ≤ 1 := by
    have h1 : lam ≤ B₀⁻¹ := hl0.trans ((min_le_left _ _).trans (min_le_right _ _))
    calc _ ≤ B₀⁻¹ * B₀ := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = 1 := inv_mul_cancel₀ (by linarith)
  have hlβ : 20 * (lam * B₀) ≤ β := by
    have h1 : lam ≤ β / (20 * B₀) := hl0.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set w' : ι → Ω → ℝ := fun i ω => lam * w i ω with hw'
  have hm' : ∀ i, Measurable (w' i) := fun i => (hm i).const_mul lam
  have hwκ : ∀ i ω, |w' i ω| ≤ lam * B₀ := fun i ω => by
    rw [hw']; dsimp only; rw [abs_mul, abs_of_pos hl]
    exact mul_le_mul_of_nonneg_left (hwB i ω) hl.le
  have hmul' : ∀ (u : ι → ℝ) (A₁ A₂ : Finset ι), Disjoint (A₁.biUnion supp) (A₂.biUnion supp) →
      famMean μ w' u (A₁ ∪ A₂) = famMean μ w' u A₁ * famMean μ w' u A₂ := fun u A₁ A₂ h => by
    have h1 : ∀ A, famMean μ w' u A = famMean μ w (fun i => u i * lam) A := fun A => by
      unfold famMean; simp only [hw', mul_assoc]
    rw [h1, h1, h1]; exact hmul _ A₁ A₂ h
  have hκ0 : 0 ≤ lam * B₀ := by positivity
  let κn : ℕ → ℝ := fun n => cexp μ (Fin.cons v fun _ : Fin n => W)
  let G : ℝ → ℝ := fun r => ∑ Y : Finset S,
    deriv (fun e : ℝ => famLow supp μ w' (fun i => r + if p i then e else 0) Y) 0
  -- the derivative of the logarithm at one coupling
  have key : ∀ r ∈ Set.Icc (0 : ℝ) 1, |G r + lam * ∑ n ∈ Finset.range 4, (-(lam * r)) ^ n / n.factorial * κn n| ≤
      ((20 * B₀ / β) ^ 5 * D + Cr) * lam ^ 5 := by
    intro r hr
    let u : ℝ → ι → ℝ := fun e i => r + if p i then e else 0
    have hu : ∀ e : ℝ, |e| < 1 → ∀ i, |u e i| ≤ 2 := fun e he i => by
      have h3 := abs_lt.mp he
      rw [abs_le]
      simp only [u]
      split_ifs <;> constructor <;> linarith [hr.1, hr.2]
    have hlog := fun (e : ℝ) (he : |e| < 1) => vacl_log (μ := μ) (supp := supp) hm' hne hκ0 hlB hwκ hβ hν hKν hhit hlβ
      G_kp (hu e he) (hmul' (u e))
    have hexp : ∀ e ω, ∑ i, u e i * w' i ω = (lam * r) * W ω + e * (lam * v ω) := fun e ω => by
      simp only [u, hw', hv, hW, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    simp only [hexp] at hlog
    have hφ := vacl_exp_deriv (μ := μ) (v := fun ω => lam * v ω) (hvm.const_mul lam) hWm (B := B₀)
      (fun ω => by
        rw [abs_mul, abs_of_pos hl]
        exact (mul_le_of_le_one_left (abs_nonneg _) hl1).trans (hvB ω)) hWB (lam * r)
    have h0 : (0 : ℝ) < ∫ ω, Real.exp (-(lam * r * W ω + 0 * (lam * v ω))) ∂μ := by
      rw [hlog 0 (by simp)]; exact Real.exp_pos _
    have hL := hφ.log h0.ne'
    have hF : HasDerivAt (fun e : ℝ => ∑ Y : Finset S, famLow supp μ w' (u e) Y) (G r) 0 := by
      refine HasDerivAt.fun_sum fun Y _ => ?_
      exact (deriv_mark (μ := μ) (supp := supp) hm' (fun i => ⟨_, hwκ i⟩) Y p r).differentiableAt.hasDerivAt
    have hnear : ∀ᶠ e : ℝ in 𝓝 0, |e| < 1 := by
      have h3 : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [h3] with e he using abs_lt.mpr he
    have hR : HasDerivAt (fun e : ℝ => vaclRest supp μ w' (u e)) _ 0 := (hL.sub hF).congr_of_eventuallyEq (by
      filter_upwards [hnear] with e he
      rw [Pi.sub_apply, hlog e he, Real.log_exp]; ring)
    have hRd := norm_deriv_le_of_lip' (f := fun e : ℝ => vaclRest supp μ w' (u e)) (x₀ := 0)
      (C := (20 * (lam * B₀) / β) ^ 5 * D) (mul_nonneg (by positivity) (Finset.sum_nonneg fun Y _ => tsum_nonneg fun s =>
        mul_nonneg (Nat.cast_nonneg _) (clusG_nonneg (fun X s => vacl_famMaj_nonneg hβ.le X s) _ _))) (by
      filter_upwards [hnear] with e he
      have h4 := vacl_rest_lip (μ := μ) (supp := supp) hm' hne hκ0 hlB hwκ hβ hν hKν hhit hlβ G_kp (hu e he)
        (hu 0 (by simp)) (abs_nonneg e) (fun i => by simp only [u]; split_ifs <;> simp)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, mul_comm]
      exact h4)
    rw [hR.deriv, Real.norm_eq_abs] at hRd
    -- the ratio
    have h5 := hratio (lam * r) (by
      rw [abs_of_nonneg (mul_nonneg hl.le hr.1)]
      exact (mul_le_of_le_one_right hl.le hr.2).trans hl1)
    have h6 : (∫ ω, -(lam * v ω) * Real.exp (-(lam * r * W ω)) ∂μ) /
        (∫ ω, Real.exp (-(lam * r * W ω + 0 * (lam * v ω))) ∂μ) =
        -lam * ((∫ ω, v ω * Real.exp (-(lam * r) * W ω) ∂μ) / ∫ ω, Real.exp (-(lam * r) * W ω) ∂μ) := by
      rw [← mul_div_assoc, ← integral_const_mul]
      congr 1
      · exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [neg_mul]; ring)
      · exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [neg_mul, zero_mul, add_zero])
    rw [h6] at hRd
    set T := (∫ ω, v ω * Real.exp (-(lam * r) * W ω) ∂μ) / ∫ ω, Real.exp (-(lam * r) * W ω) ∂μ with hT
    have h7 : |lam * r| ^ 4 ≤ lam ^ 4 := by
      rw [abs_of_nonneg (mul_nonneg hl.le hr.1)]
      exact pow_le_pow_left₀ (mul_nonneg hl.le hr.1) (mul_le_of_le_one_right hl.le hr.2) 4
    have h8 : G r + lam * ∑ n ∈ Finset.range 4, (-(lam * r)) ^ n / n.factorial * κn n =
        -(-lam * T - G r) - lam * (T - ∑ n ∈ Finset.range 4, (-(lam * r)) ^ n / n.factorial * κn n) := by ring
    rw [h8]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul lam, abs_of_pos hl]
    calc _ ≤ (20 * (lam * B₀) / β) ^ 5 * D + lam * (Cr * lam ^ 4) :=
          add_le_add hRd (mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left h7 hCr)) hl.le)
      _ = _ := by ring
  -- integration over the coupling
  have hcont : ∀ Y : Finset S, Continuous fun r : ℝ =>
      deriv (fun e : ℝ => famLow supp μ w' (fun i => r + if p i then e else 0) Y) 0 := fun Y => by
    have h1 : (fun r : ℝ => deriv (fun e : ℝ => famLow supp μ w' (fun i => r + if p i then e else 0) Y) 0) =
        fun r : ℝ => fderiv ℝ (fun u : ι → ℝ => famLow supp μ w' u Y) (fun _ => r) fun i => if p i then 1 else 0 :=
      funext fun r => (deriv_mark (μ := μ) (supp := supp) hm' (fun i => ⟨_, hwκ i⟩) Y p r).deriv
    rw [h1]
    exact continuous_deriv_mark (μ := μ) (supp := supp) hm' (fun i => ⟨_, hwκ i⟩) Y _
  have hint1 : ∑ Y : Finset S, markLow supp μ w' p Y = ∫ r in (0 : ℝ)..1, G r := by
    unfold markLow
    exact (intervalIntegral.integral_finsetSum fun Y _ => (hcont Y).intervalIntegrable _ _).symm
  have hint2 : ∑ n ∈ Finset.range 4, (-1) ^ n / ((n + 1).factorial : ℝ) * lam ^ (n + 1) * κn n =
      ∫ r in (0 : ℝ)..1, lam * ∑ n ∈ Finset.range 4, (-(lam * r)) ^ n / n.factorial * κn n := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun n _ =>
      (by fun_prop : Continuous fun r : ℝ => (-(lam * r)) ^ n / n.factorial * κn n).intervalIntegrable _ _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h1 : ∀ r : ℝ, (-(lam * r)) ^ n / n.factorial * κn n = lam ^ n * κn n * ((-r) ^ n / n.factorial) := fun r => by
      rw [show -(lam * r) = lam * -r by ring, mul_pow]; ring
    rw [intervalIntegral.integral_congr fun r _ => h1 r, intervalIntegral.integral_const_mul, vacl_integral_pow]
    ring
  change |∑ Y : Finset S, markLow supp μ w' p Y +
    ∑ n ∈ Finset.range 4, (-1) ^ n / ((n + 1).factorial : ℝ) * lam ^ (n + 1) * κn n| ≤ _
  rw [hint1, hint2, ← intervalIntegral.integral_add
    ((continuous_finsetSum _ fun Y _ => hcont Y).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun r : ℝ => lam * ∑ n ∈ Finset.range 4, (-(lam * r)) ^ n / n.factorial * κn n)
      |>.intervalIntegrable _ _)]
  have h9 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ((20 * B₀ / β) ^ 5 * D + Cr) * lam ^ 5)
    (f := fun r => G r + lam * ∑ n ∈ Finset.range 4, (-(lam * r)) ^ n / n.factorial * κn n) fun r hr => ?_
  · simpa using h9
  · rw [Set.uIoc_of_le zero_le_one] at hr
    exact key r ⟨hr.1.le, hr.2⟩

end Order

end PCMMassGap
