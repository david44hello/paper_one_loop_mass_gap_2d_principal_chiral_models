-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitContr30B
import Mathlib

/-!
# Section 3, the canonical orbit: the coefficients of the anchored logarithm on `ℤ²`

`kFam C V k` is the coefficient of `g ^ k`: all connected contractions of order `k`. Its norm in coarse units is bounded with a
rate that does not depend on `L`. On a torus of side `m` the coefficient is the same up to `exp(-c m)`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. The families -/

/-- Covariance of the fluctuation on `ℤ²` at two consecutive depths, as a function of fine letters. -/
noncomputable def planeCov {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) {d : ℕ}
    (x y : FLeg d) : RPair :=
  if x.2 = y.2 then (fam.C_ker h x.1 y.1, fam.C_ker (h + 1) x.1 y.1) else 0

/-- Choices of at most four vertices with their orders. -/
abbrev PickIdx := Σ n : Fin 4, Fin ((n : ℕ) + 1) → Fin 4

/-- Weight of a choice in the logarithm. -/
noncomputable def pickWt (n : ℕ) : ℝ := (-1) ^ n / ((n + 1).factorial : ℝ)

/-- The part of the order `k` that comes from one choice. -/
noncomputable def kPart {d : ℕ} (L : ℕ) (C : FLeg d → FLeg d → RPair) (V : Fin 4 → Fam (Leg d)) (k : ℕ)
    (p : PickIdx) : Fam (CLeg d) :=
  if pickOrd p.2 = k then (connFam L C fun t => V (p.2 t)).smul (pickWt p.1, pickWt p.1) else Fam.zero

/-- **The coefficient of `g ^ k`.** -/
noncomputable def kFam {d : ℕ} (L : ℕ) (C : FLeg d → FLeg d → RPair) (V : Fin 4 → Fam (Leg d)) (k : ℕ) :
    Fam (CLeg d) := Fam.sigma (kPart L C V k)

lemma abs_pickWt_le (n : ℕ) : |pickWt n| ≤ 1 := by
  unfold pickWt
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
  exact div_le_one_of_le₀ (by exact_mod_cast (n + 1).factorial_pos) (Nat.cast_nonneg _)

lemma Fam.sigma_ev_sum {κ Λ : Type} [Fintype κ] {P : κ → Fam Λ} {ζ : Λ → ℝ}
    (h : ∀ k, Summable ((P k).term ζ)) : (Fam.sigma P).ev ζ = ∑ k, (P k).ev ζ ∧
      Summable ((Fam.sigma P).term ζ) := by
  have h3 : Summable ((Fam.sigma P).term ζ) :=
    Summable.of_norm ((summable_sigma_of_nonneg fun p => norm_nonneg _).mpr
      ⟨fun k => (h k).norm, Summable.of_finite⟩)
  exact ⟨by rw [Fam.sigma_ev P ζ h3, tsum_fintype], h3⟩

/-! ### 2. Length of the monomials -/

lemma conn_snd {r : ℕ} {X : Type} (C : X → X → RPair) (l : Fin (r + 1) → List X) :
    (conn C l).2 = conn (fun x y => (C x y).2) l := map_conn (RingHom.snd ℝ ℝ) C l

lemma conn_odd_pair {r : ℕ} {X : Type} (C : X → X → RPair) (l : Fin (r + 1) → List X)
    (h : (∑ t, (l t).length) % 2 = 1) : conn C l = 0 :=
  Prod.ext (by rw [conn_fst, conn_odd _ l h]; rfl) (by rw [conn_snd, conn_odd _ l h]; rfl)

lemma length_cList {d r : ℕ} (l : Fin (r + 1) → List (Leg d)) (O : Fin r → LatticeSite) :
    (cList l O).length = ∑ t, (cPart (l t)).length := by
  unfold cList
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun t _ => by simp

/-- **Degree and parity.** A monomial of order `k` with a coefficient has at most `k + 2` letters, and the parity of
`k`. -/
lemma kFam_length {d L : ℕ} (C : FLeg d → FLeg d → RPair) {V : Fin 4 → Fam (Leg d)}
    (hV : ∀ j i, ((V j).m i).length ≤ j + 3 ∧ ((V j).m i).length % 2 = (j + 1) % 2) (k : ℕ)
    (i : (kFam L C V k).ι) (hi : (kFam L C V k).a i ≠ 0) :
    ((kFam L C V k).m i).length ≤ k + 2 ∧ ((kFam L C V k).m i).length % 2 = k % 2 := by
  obtain ⟨p, i⟩ := i
  by_cases hp : pickOrd p.2 = k
  · have key : ∀ P : Fam (CLeg d), P = (connFam L C fun t => V (p.2 t)).smul (pickWt p.1, pickWt p.1) →
        ∀ i : P.ι, P.a i ≠ 0 → (P.m i).length ≤ k + 2 ∧ (P.m i).length % 2 = k % 2 := by
      rintro P rfl i hi
      obtain ⟨n, js⟩ := p
      obtain ⟨i, O⟩ := i
      set l : Fin ((n : ℕ) + 1) → List (Leg d) := fun t => (V (js t)).m (i t) with hl
      have hconn : conn C (fLists L l O) ≠ 0 := fun h0 => hi (by
        change (pickWt n, pickWt n) * ((∏ t, (V (js t)).a (i t)) * conn C (fLists L l O)) = 0
        rw [h0, mul_zero, mul_zero])
      have hf : ∀ t, (fLists L l O t).length = (fPart (l t)).length := fun t => by unfold fLists; simp
      have h1 : 2 * (n : ℕ) ≤ ∑ t, (fPart (l t)).length := by
        by_contra hlt
        push Not at hlt
        exact hconn (conn_eq_zero_of_few C _ (by simpa only [hf] using hlt))
      have h2 : (∑ t, (fPart (l t)).length) % 2 = 0 := by
        by_contra hodd
        exact hconn (conn_odd_pair C _ (by simp only [hf]; omega))
      have h3 : ∑ t, (cPart (l t)).length + ∑ t, (fPart (l t)).length = ∑ t, (l t).length := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => length_cPart_add_fPart (l t)
      have hk : ∑ t, ((js t : ℕ) + 1) = k := hp
      have h4 : ∑ t, (l t).length ≤ k + 2 * ((n : ℕ) + 1) := by
        calc _ ≤ ∑ t, (((js t : ℕ) + 1) + 2) := Finset.sum_le_sum fun t _ => (hV (js t) (i t)).1
          _ = _ := by rw [Finset.sum_add_distrib, hk]; simp; ring
      have h5 : (∑ t, (l t).length) % 2 = k % 2 := by
        rw [← hk, Finset.sum_nat_mod, Finset.sum_nat_mod Finset.univ 2 fun t => (js t : ℕ) + 1]
        congr 1
        exact Finset.sum_congr rfl fun t _ => (hV (js t) (i t)).2
      change (cList l O).length ≤ k + 2 ∧ (cList l O).length % 2 = k % 2
      rw [length_cList]
      omega
    exact key _ (ite_eq_left hp) i hi
  · have key : ∀ P : Fam (CLeg d), P = Fam.zero → ∀ i : P.ι, (P.m i).length ≤ k + 2 ∧ (P.m i).length % 2 = k % 2 := by
      rintro P rfl i; exact i.elim
    exact key _ (ite_eq_right hp) i

/-! ### 3. Norm and comparison with the torus -/

section Model

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β : ℝ}

/-- The data of a step together with the properties of the covariance on tori. -/
structure TorCtx (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (L : ℕ) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L) (τ : ℝ) : Prop
    extends StepCtx M T L fam spec τ where
  hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350
  proj : Measurable fun cfg : (Fin L × Fin L) → M.G => spec.proj (blockMatrixMean M spec cfg)
  tor : ∃ K : ℝ, 1 ≤ K ∧ ∀ (h m : ℕ) [NeZero m] (x y : TorusSite (m * L)),
    |torusC fam h m x y| ≤ K * Real.exp (-(8 * τ) * (torusL1Dist (m * L) x y / L))

lemma planeCov_le (H : StepCtx M T L fam spec τ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (h : ℕ) (A : ℝ), 0 ≤ A →
    A ^ 2 * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 → ∀ x y : FLeg M.dim,
      pairNorm A (planeCov fam h x y) ≤ K * Real.exp (-(τ / 2) * (latDist x.1 y.1 / L)) := by
  obtain ⟨K, hK, h1⟩ := H.cov
  refine ⟨K, hK, fun h A hA hh x y => ?_⟩
  have hd : 0 ≤ latDist x.1 y.1 / L := div_nonneg (latDist_nonneg_oc _ _) (Nat.cast_nonneg _)
  unfold planeCov
  split_ifs
  · refine (h1 h A hA hh x.1 y.1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith))
    have := mul_nonneg H.τ_pos.le hd
    nlinarith
  · rw [pairNorm_zero]; positivity

/-- Norm of the coefficients for any pair covariance with this decay. -/
theorem exists_kFam_norm_gen (hτ : 0 < τ) {K : ℝ} (hK : 1 ≤ K) {B : ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρτ : 192 * ρ < τ) :
    ∃ B' : ℝ, 0 ≤ B' ∧ ∀ {A : ℝ}, 0 ≤ A → ∀ {d : ℕ} (C : FLeg d → FLeg d → RPair),
      (∀ x y, pairNorm A (C x y) ≤ K * Real.exp (-(τ / 2) * (latDist x.1 y.1 / L))) →
      ∀ (V : Fin 4 → Fam (Leg d)), (∀ j, (V j).NormLe A (lwt L τ 0) B) →
      (∀ j i, ((V j).m i).length ≤ 6) → ∀ k, (kFam L C V k).NormLe A (cwt ρ) B' := by
  have hex : ∀ n : Fin 4, ∃ B' : ℝ, 0 ≤ B' ∧ ∀ {A : ℝ}, 0 ≤ A → ∀ {d L : ℕ} [NeZero L]
      (C : FLeg d → FLeg d → RPair),
      (∀ x y, pairNorm A (C x y) ≤ K * Real.exp (-(τ / 2) * (latDist x.1 y.1 / L))) →
      ∀ V : Fin ((n : ℕ) + 1) → Fam (Leg d), (∀ t, (V t).NormLe A (lwt L τ 0) B) →
        (∀ t i, ((V t).m i).length ≤ 6) → (connFam L C V).NormLe A (cwt ρ) B' := fun n => by
    refine connFam_normLe (n : ℕ) 6 hK (by positivity) hρ (by linarith) (by linarith) ?_
    rw [lt_div_iff₀ (by positivity)]
    have h1 : ((n : ℕ) : ℝ) + 1 ≤ 4 := by have := n.2; exact_mod_cast (by omega : (n : ℕ) + 1 ≤ 4)
    have h2 : (((n : ℕ) : ℝ) + 1) ^ 2 ≤ 16 := by nlinarith [Nat.cast_nonneg (α := ℝ) (n : ℕ)]
    have h3 : ((6 : ℕ) : ℝ) * ρ * (((n : ℕ) : ℝ) + 1) ^ 2 ≤ 6 * ρ * 16 := by
      push_cast; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    exact h3.trans_lt (by linarith)
  choose b hb hbn using hex
  refine ⟨Fintype.card PickIdx * ∑ n, b n, mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun n _ => hb n),
    fun {A} hA {d} C hC V hV hlen k => ?_⟩
  refine Fam.sigma_normLe_fin hA (fun y => (cwt_pos ρ y).le) fun p => ?_
  have hle : b p.1 ≤ ∑ n, b n := Finset.single_le_sum (fun n _ => hb n) (Finset.mem_univ _)
  unfold kPart
  split_ifs
  · have h1 := hbn p.1 hA C hC (fun t => V (p.2 t))
      (fun t => hV (p.2 t)) fun t i => hlen (p.2 t) i
    have h2 := Fam.smul_normLe hA (fun y => (cwt_pos ρ y).le)
      (c := (pickWt p.1, pickWt p.1)) (b := 1) (by rw [pairNorm_diag]; exact abs_pickWt_le _) h1
    exact h2.mono (by rw [one_mul]; exact hle)
  · exact Fam.zero_normLe (Finset.sum_nonneg fun n _ => hb n)

/-- **Norm of the coefficients.** The rate `ρ` is any number below `τ / 192`. -/
theorem exists_kFam_norm (H : StepCtx M T L fam spec τ) {B : ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρτ : 192 * ρ < τ) :
    ∃ B' : ℝ, 0 ≤ B' ∧ ∀ (s : DI M L σ β) (V : Fin 4 → Fam (Leg M.dim)), (∀ j, (V j).NormLe s.A (lwt L τ 0) B) →
      (∀ j i, ((V j).m i).length ≤ 6) → ∀ k, (kFam L (planeCov fam s.h) V k).NormLe s.A (cwt ρ) B' := by
  obtain ⟨K, hK, hC⟩ := planeCov_le H
  obtain ⟨B', hB', h⟩ := exists_kFam_norm_gen (L := L) H.τ_pos hK (B := B) hρ hρτ
  exact ⟨B', hB', fun s V hV hlen k => h s.hA (planeCov fam s.h) (hC s.h s.A s.hA s.hist) V hV hlen k⟩

/-- Evaluation of the coefficient at a bounded field. -/
lemma kFam_ev_fst {C : FLeg M.dim → FLeg M.dim → RPair} {V : Fin 4 → Fam (Leg M.dim)} {Y : CLeg M.dim → ℝ}
    (hs : ∀ p : PickIdx, Summable ((connFam L C fun t => V (p.2 t)).term Y)) (k : ℕ) :
    ((kFam L C V k).ev Y).1 = ∑ p : PickIdx,
      if pickOrd p.2 = k then pickWt p.1 * ((connFam L C fun t => V (p.2 t)).ev Y).1 else 0 := by
  have hterm : ∀ p : PickIdx, Summable ((kPart L C V k p).term Y) := fun p => by
    by_cases hp : pickOrd p.2 = k
    · rw [show kPart L C V k p = (connFam L C fun t => V (p.2 t)).smul (pickWt p.1, pickWt p.1) from ite_eq_left hp]
      refine ((hs p).mul_left ((pickWt p.1, pickWt p.1) : RPair)).congr fun i => ?_
      unfold Fam.term Fam.smul
      simp only [mul_smul_comm]
    · rw [show kPart L C V k p = Fam.zero from ite_eq_right hp]
      have : IsEmpty (Fam.zero : Fam (CLeg M.dim)).ι := inferInstanceAs (IsEmpty Empty)
      exact summable_empty
  unfold kFam
  rw [(Fam.sigma_ev_sum hterm).1, Prod.fst_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold kPart
  split_ifs
  · rw [Fam.smul_ev _ _ _ (hs p)]; rfl
  · rw [Fam.zero_ev]; rfl

/-- **The coefficients on a torus**, for any families with these bounds and any pair covariance whose first component is
the covariance of depth `h`. -/
theorem exists_torus_coef_gen (H : TorCtx M T L fam spec τ) {K₁ : ℝ} (hK₁ : 1 ≤ K₁) {B : ℝ} (hB : 0 ≤ B) {R₀ : ℝ}
    (hR₀ : 1 ≤ R₀) :
    ∃ B' c : ℝ, 0 ≤ B' ∧ 0 < c ∧ ∀ (h : ℕ) (C : FLeg M.dim → FLeg M.dim → RPair),
      (∀ x y, pairNorm 0 (C x y) ≤ K₁ * Real.exp (-(τ / 2) * (latDist x.1 y.1 / L))) →
      (∀ x y, (C x y).1 = if x.2 = y.2 then fam.C_ker h x.1 y.1 else 0) →
      ∀ (V : Fin 4 → Fam (Leg M.dim)), VBound L 0 τ B V → ∀ (l : CanonLists M σ) (m : ℕ) [NeZero m]
        (Y : TorusSite m → Fin M.dim → ℝ), (∀ x a, |Y x a| ≤ R₀) → ∀ k, |expCoef ((fullModel T fam spec h l).law m)
          (vCo (L := L) V Y) (wCo (L := L) V Y) k - ((kFam L C V k).ev (yFld Y)).1| ≤ B' * Real.exp (-c * m) := by
  have hτ := H.τ_pos
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  obtain ⟨K₂, hK₂, hC₂⟩ := H.tor
  set K : ℝ := K₁ + K₂ + covEnvConst fam with hK
  have henv := covEnvConst_nonneg fam
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  set c₀ : ℝ := fam.m_C * L / 4 with hc₀
  have hc₀0 : 0 < c₀ := by have := fam.hm_C; positivity
  -- one choice of vertices
  have hex : ∀ n : Fin 4, ∃ b c : ℝ, 0 ≤ b ∧ 0 < c ∧ ∀ {d L m : ℕ} [NeZero L] [NeZero m]
      (C : FLeg d → FLeg d → RPair) (C' : FLeg d → FLeg d → ℝ),
      (∀ x y, pairNorm 0 (C x y) ≤ K * Real.exp (-(τ / 2) * (latDist x.1 y.1 / L))) →
      (∀ x y, |C' x y| ≤ K * Real.exp (-(τ / 2) *
        (torusL1Dist (m * L) (projTorus (m * L) x.1) (projTorus (m * L) y.1) / L))) →
      (∀ x y, latDist x.1 y.1 / L ≤ m / 2 → |C' x y - (C x y).1| ≤ K * Real.exp (-c₀ * m)) →
      ∀ V : Fin ((n : ℕ) + 1) → Fam (Leg d), (∀ t, (V t).NormLe 0 (lwt L τ 0) B) →
        (∀ t i, ((V t).m i).length ≤ 6) → ∀ Y : CLeg d → ℝ, (∀ y, |Y y| ≤ R₀) →
        (∀ O, Summable fun i => torTerm L C' V Y i O) ∧
        |∑ z : Fin (n : ℕ) → TorusSite m, ∑' i, torTerm L C' V Y i (fun t => cen (z t)) -
          ((connFam L C V).ev Y).1| ≤ b * Real.exp (-c * m) := fun n =>
    torus_compare (n : ℕ) 6 hK1 (by positivity) (by linarith) hc₀0 hR₀
  choose b c hb hc hbc using hex
  obtain ⟨c₁, hc₁, hc₁le⟩ : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n, c₁ ≤ c n :=
    ⟨Finset.univ.inf' Finset.univ_nonempty c, (Finset.lt_inf'_iff _).mpr fun n _ => hc n,
      fun n => Finset.inf'_le _ (Finset.mem_univ n)⟩
  refine ⟨∑ p : PickIdx, b p.1, c₁, Finset.sum_nonneg fun p _ => hb _, hc₁, fun h C₀ hC₀ hC₀1 V hV l m _ Y hY k => ?_⟩
  obtain ⟨hVc, hcount⟩ := hV.core hτ.le
  have hlen : ∀ j i, ((V j).m i).length ≤ 6 := fun j i => by have := (hV.len j i).1; omega
  have hY' : ∀ y : CLeg M.dim, |yFld Y y| ≤ R₀ := fun y => hY _ _
  -- the three hypotheses on the covariance
  have a1 : ∀ x y : FLeg M.dim, pairNorm 0 (C₀ x y) ≤ K * Real.exp (-(τ / 2) * (latDist x.1 y.1 / L)) := fun x y =>
    (hC₀ x y).trans (mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (Real.exp_pos _).le)
  have a2 : ∀ x y : FLeg M.dim, |torCov fam h m x y| ≤ K * Real.exp (-(τ / 2) *
      (torusL1Dist (m * L) (projTorus (m * L) x.1) (projTorus (m * L) y.1) / L)) := fun x y => by
    have hd : 0 ≤ torusL1Dist (m * L) (projTorus (m * L) x.1) (projTorus (m * L) y.1) / L :=
      div_nonneg (torusL1Dist_nonneg _ _ _) hL.le
    unfold torCov
    split_ifs
    · refine (hC₂ h m _ _).trans (mul_le_mul (by rw [hK]; linarith) (Real.exp_le_exp.mpr ?_)
        (Real.exp_pos _).le (by linarith))
      have := mul_nonneg hτ.le hd
      nlinarith
    · rw [abs_zero]; positivity
  have a3 : ∀ x y : FLeg M.dim, latDist x.1 y.1 / L ≤ m / 2 →
      |torCov fam h m x y - (C₀ x y).1| ≤ K * Real.exp (-c₀ * m) := fun x y hxy => by
    rw [hC₀1]
    unfold torCov
    split_ifs
    · refine (torusC_close H.six fam h m hxy).trans ?_
      rw [← hc₀]
      exact mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (Real.exp_pos _).le
    · simp; positivity
  have hnorm : ∀ j, (V j).NormLe 0 (lwt L τ 0) B := hV.norm
  have hcmp := fun p : PickIdx => hbc p.1 C₀ (torCov fam h m) a1 a2 a3 (fun t => V (p.2 t))
    (fun t => hnorm (p.2 t)) (fun t i => hlen (p.2 t) i) (yFld Y) hY'
  -- the torus coefficient as a sum over the choices
  have hlaw := law_full (T := T) (fam := fam) (spec := spec) h l m
  have hcoreterm : ∀ p : PickIdx, cexp ((fullModel T fam spec h l).law m)
      (pickVW (vCo (L := L) V Y) (wCo (L := L) V Y) p.2) =
      ∑ z : Fin (p.1 : ℕ) → TorusSite m, ∑' i, torTerm L (torCov fam h m) (fun t => V (p.2 t)) (yFld Y) i
        (fun t => cen (z t)) := fun p => by
    have hvco : vCo (L := L) (m := m) V Y = vCo (L := L) (fun j => (V j).core) Y := by
      funext j Z; unfold vCo; simp only [Fam.core_ev]
    have hwco : wCo (L := L) (m := m) V Y = wCo (L := L) (fun j => (V j).core) Y := by
      funext j Z; unfold wCo; simp only [Fam.core_ev]
    rw [hlaw, hvco, hwco, cexp_pick hτ.le hVc hcount H.six H.hhist hB h m (zero_le_one.trans hR₀) hY p.2]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← (hasSum_torTerm hτ.le hVc hcount H.six H.hhist hB h m (zero_le_one.trans hR₀) hY p.2
      fun t => cen (z t)).tsum_eq]
    -- monomials without coefficient do not contribute
    let e : (∀ t, (V (p.2 t)).core.ι) → ∀ t, (V (p.2 t)).ι := fun i t => (i t).1
    have he : Function.Injective e := fun i j hij => funext fun t => Subtype.ext (congrFun hij t)
    have hsupp : Function.support (fun i => torTerm L (torCov fam h m) (fun t => V (p.2 t)) (yFld Y) i
        fun t => cen (z t)) ⊆ Set.range e := fun i hi => by
      have hne : ∀ t, (V (p.2 t)).a (i t) ≠ 0 := fun t h0 => hi (by
        change torTerm L _ _ _ _ _ = 0
        unfold torTerm
        rw [Finset.prod_eq_zero (Finset.mem_univ t) (by rw [h0]; rfl), zero_mul, zero_mul])
      exact ⟨fun t => ⟨i t, hne t⟩, rfl⟩
    exact he.tsum_eq hsupp
  have hexp : expCoef ((fullModel T fam spec h l).law m) (vCo (L := L) V Y) (wCo (L := L) V Y) k =
      ∑ p : PickIdx, if pickOrd p.2 = k then pickWt p.1 * ∑ z : Fin (p.1 : ℕ) → TorusSite m,
        ∑' i, torTerm L (torCov fam h m) (fun t => V (p.2 t)) (yFld Y) i (fun t => cen (z t)) else 0 := by
    unfold expCoef
    rw [Fintype.sum_sigma, Finset.sum_range]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun js _ => ?_
    rw [← hcoreterm ⟨n, js⟩]
    split_ifs
    · rfl
    · rw [mul_zero]
  have hsC : ∀ p : PickIdx, Summable ((connFam L C₀ fun t => V (p.2 t)).term (yFld Y)) := fun p =>
    connFam_term_summable C₀ a1 (fun t => V (p.2 t)) (fun t => hnorm (p.2 t))
      (fun t i => hlen (p.2 t) i) (by linarith) hK1 (by positivity) (yFld Y) hR₀ hY'
  rw [hexp, kFam_ev_fst hsC k, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hexpc : Real.exp (-c p.1 * m) ≤ Real.exp (-c₁ * m) := Real.exp_le_exp.mpr (by
    have := mul_le_mul_of_nonneg_right (hc₁le p.1) hm0; linarith)
  split_ifs
  · rw [← mul_sub, abs_mul]
    calc _ ≤ 1 * (b p.1 * Real.exp (-c p.1 * m)) :=
          mul_le_mul (abs_pickWt_le _) (hcmp p).2 (abs_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hexpc (hb _)
  · rw [sub_zero, abs_zero]; exact mul_nonneg (hb _) (Real.exp_pos _).le

/-- **The coefficients on a torus.** -/
theorem exists_torus_coef (H : TorCtx M T L fam spec τ) {B : ℝ} (hB : 0 ≤ B) {r R₀ : ℝ} (hR₀ : 1 ≤ R₀) :
    ∃ B' c : ℝ, 0 ≤ B' ∧ 0 < c ∧ ∀ (s : DI M L σ β) (V : Fin 4 → Fam (Leg M.dim)),
      VertexOrders M T fam spec s τ B r V → ∀ (m : ℕ) [NeZero m] (Y : TorusSite m → Fin M.dim → ℝ),
        (∀ x a, |Y x a| ≤ R₀) → ∀ k, |expCoef ((fullModel T fam spec s.h s.l).law m)
          (vCo (L := L) V Y) (wCo (L := L) V Y) k - ((kFam L (planeCov fam s.h) V k).ev (yFld Y)).1| ≤
            B' * Real.exp (-c * m) := by
  obtain ⟨K₁, hK₁, hC₁⟩ := planeCov_le H.toStepCtx
  obtain ⟨B', c, hB', hc, h⟩ := exists_torus_coef_gen (σ := σ) H hK₁ hB hR₀
  refine ⟨B', c, hB', hc, fun s V hV m _ Y hY k => h s.h (planeCov fam s.h) (fun x y => ?_) (fun x y => ?_) V
    ⟨le_rfl, fun j S => ?_, hV.len⟩ s.l m Y hY k⟩
  · exact hC₁ s.h 0 le_rfl (by norm_num) x y
  · unfold planeCov; split_ifs <;> rfl
  · have h0 : ∀ x : RPair, pairNorm 0 x ≤ pairNorm s.A x := fun x => by
      unfold pairNorm; have := mul_nonneg s.hA (abs_nonneg (x.1 - x.2)); linarith
    exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h0 _)
      (mprod_nonneg (fun x => (lwt_pos L τ 0 x).le) _)).trans (hV.norm j S)

end Model

end PCMMassGap
