-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSums30B
import Mathlib

/-!
# Section 3, the gas of one step: chart, norms of the labels, and the order of the constants

* `exists_lieChart`: the exponential chart with its Haar density.
* `exists_classNorms`: norms of the single labels of a state of the class.
* `GasRegime.and`: statements in the regime of the constants can be combined.
* rules for sums of anchored weights.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-! ### 1. The chart -/

lemma exists_lieChart {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hT : IsLieFrame M T) : Nonempty (LieChart M T) := by
  obtain ⟨r₀, hr₀, W₀, hW₀, h1, ψ, expMap, c₀, hc₀, hψm, hψc, hexpc, hρ, -, hdet, -, hchart⟩ :=
    exterior_right_product_haar_chart M T hT.skew hT.orth hT.exp_mem hT.mem_span hT.closed
  have hE : expMap = expG M T := by
    funext y
    apply M.ρ_faithful
    rw [hρ, hT.rho_expG]
  subst hE
  -- the one-site statements, read off a torus with one exterior site
  have hsite := hchart (L := 1) 1 (∅ : Finset (TorusSite (1 * 1))) (fun _ => 1)
  obtain ⟨-, -, h2, h3, -⟩ := hsite
  have hx0 : ((0 : TorusSite (1 * 1)) ∈ holeExteriorSites 1 1 (∅ : Finset (TorusSite (1 * 1)))) := by
    simp [holeExteriorSites]
  refine ⟨{ r₀ := r₀, W₀ := W₀, psi := ψ, c₀ := c₀, r₀_pos := hr₀, W₀_open := hW₀, one_mem := h1,
            c₀_pos := hc₀, psi_meas := hψm, psi_cont := hψc, exp_cont := hexpc, det_pos := hdet,
            exp_psi := fun u hu => ?_, psi_exp := fun y hy => ?_, haar := ?_ }⟩
  · have hmem : (fun _ : {x // x ∈ holeExteriorSites 1 1 (∅ : Finset (TorusSite (1 * 1)))} => u) ∈
        Set.univ.pi (fun _ : {x // x ∈ holeExteriorSites 1 1 (∅ : Finset (TorusSite (1 * 1)))} =>
          (fun g => g * (1 : M.G)) '' W₀) := fun _ _ => ⟨u, hu, mul_one u⟩
    obtain ⟨h4, h5⟩ := h2 _ hmem
    have h6 := h4 ⟨0, hx0⟩ (Set.mem_univ _)
    have h7 := congrFun h5 ⟨0, hx0⟩
    simp only [inv_one, mul_one] at h6 h7
    exact ⟨h6, h7⟩
  · have hmem : (fun _ : {x // x ∈ holeExteriorSites 1 1 (∅ : Finset (TorusSite (1 * 1)))} => y) ∈
        Set.univ.pi (fun _ : {x // x ∈ holeExteriorSites 1 1 (∅ : Finset (TorusSite (1 * 1)))} =>
          Metric.ball (0 : Fin M.dim → ℝ) r₀) := fun _ _ => hy
    obtain ⟨h4, h5⟩ := h3 _ hmem
    obtain ⟨u, hu, hue⟩ := h4 ⟨0, hx0⟩ (Set.mem_univ _)
    have h7 := congrFun h5 ⟨0, hx0⟩
    simp only [mul_one, inv_one] at hue h7
    exact ⟨hue ▸ hu, h7⟩
  · intro L _ m _ Hole q0 F hF
    exact (hchart m Hole q0).2.2.2.2 F hF

/-! ### 2. Norms of the labels -/

lemma exists_classNorms {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    {L : ℕ} {Cadm P H : ℝ} {S : ClassState M} (hS : InClass T L Cadm P H S) :
    ∃ N : ClassNorms M, N.For T L Cadm P H S := by
  obtain ⟨Nb, hb0, hb1, hb2⟩ := hS.err_reg.bulk_bound
  obtain ⟨Kb, kb0, kb1, kb2⟩ := hS.cov_reg.bulk_bound
  have hw : ∀ n : ℕ, ∀ o : TorusSite n, ∃ N : Finset (TorusSite n) × ℕ → ℝ, (∀ l, 0 ≤ N l) ∧
      ∀ [NeZero n], LevelPeriod M L Cadm H n →
        (∀ X s, C8Bound M T (fun x => (torusSiteDist n o x : ℝ)) (terminalCutoff P H)
          {V | SmallOnTorus M n (4 * terminalCutoff P H) X V} (S.err.wind n o X s) (N (X, s))) ∧
        ∀ Λ : Finset (Finset (TorusSite n) × ℕ),
          ∑ l ∈ Λ, Real.exp (classExponent * l.2) * N l ≤ errCap H := by
    intro n o
    by_cases h : NeZero n ∧ LevelPeriod M L Cadm H n
    · have := h.1
      obtain ⟨N, h0, h1, h2⟩ := hS.err_reg.wind_bound n h.2 o
      exact ⟨N, h0, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => 0, fun _ => le_rfl, fun {hn} hp => absurd ⟨hn, hp⟩ h⟩
  choose Nw hw0 hw1 using hw
  have hk : ∀ n : ℕ, ∃ N : (Finset (TorusSite n) × Finset (TorusBond n)) × ℕ → ℝ, (∀ l, 0 ≤ N l) ∧
      ∀ [NeZero n], LevelPeriod M L Cadm H n →
        (∀ X D s V, |S.cov.wind n X D s V| ≤ N ((X, D), s)) ∧
        ∀ (x : TorusSite n) (Λ : Finset ((Finset (TorusSite n) × Finset (TorusBond n)) × ℕ)),
          ∑ l ∈ Λ.filter (fun l => x ∈ l.1.1), Real.exp (classExponent * l.2) * N l ≤ covCap P H := by
    intro n
    by_cases h : NeZero n ∧ LevelPeriod M L Cadm H n
    · have := h.1
      obtain ⟨N, h0, h1, h2⟩ := hS.cov_reg.wind_bound n h.2
      exact ⟨N, h0, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => 0, fun _ => le_rfl, fun {hn} hp => absurd ⟨hn, hp⟩ h⟩
  choose Kw kw0 kw1 using hk
  have hle : ∀ (p : Prop) [Decidable p] (x : ℝ), 0 ≤ x → (if p then 0 else x) ≤ x := by
    intro p _ x hx; split_ifs; exacts [hx, le_rfl]
  have hnn : ∀ (p : Prop) [Decidable p] (x : ℝ), 0 ≤ x → 0 ≤ if p then 0 else x := by
    intro p _ x hx; split_ifs; exacts [le_rfl, hx]
  refine ⟨{ errB := fun l => if S.err.bulk l.1 l.2 = 0 then 0 else Nb l
            errW := fun n o l => if S.err.wind n o l.1 l.2 = 0 then 0 else Nw n o l
            covB := fun l => if S.cov.bulk l.1.1 l.1.2 l.2 = 0 then 0 else Kb l
            covW := fun n l => if S.cov.wind n l.1.1 l.1.2 l.2 = 0 then 0 else Kw n l },
    { errB_nonneg := fun l => hnn _ _ (hb0 l)
      errB_zero := fun X s h => ite_eq_left h
      errB_bound := fun X s => ?_
      errB_sum := fun Λ => (Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (hle _ _ (hb0 l)) (Real.exp_pos _).le).trans (hb2 Λ)
      errW_nonneg := fun n o l => hnn _ _ (hw0 n o l)
      errW_zero := fun n o X s h => ite_eq_left h
      errW_bound := fun n _ hn o X s => ?_
      errW_sum := fun n _ hn o Λ => (Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (hle _ _ (hw0 n o l)) (Real.exp_pos _).le).trans ((hw1 n o hn).2 Λ)
      covB_nonneg := fun l => hnn _ _ (kb0 l)
      covB_zero := fun X D s h => ite_eq_left h
      covB_bound := fun X D s q => ?_
      covB_sum := fun Λ => (Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (hle _ _ (kb0 l)) (by positivity)).trans (kb2 Λ)
      covW_nonneg := fun n l => hnn _ _ (kw0 n l)
      covW_zero := fun n X D s h => ite_eq_left h
      covW_bound := fun n _ hn X D s V => ?_
      covW_sum := fun n _ hn x Λ => (Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (hle _ _ (kw0 n l)) (Real.exp_pos _).le).trans
          ((kw1 n hn).2 x Λ) }⟩
  · by_cases h : S.err.bulk X s = 0
    · dsimp only
      rw [ite_eq_left h, h]
      exact C8Bound.zero le_rfl
    · dsimp only
      rw [ite_eq_right h]
      exact hb1 X s
  · by_cases h : S.err.wind n o X s = 0
    · dsimp only
      rw [ite_eq_left h, h]
      exact C8Bound.zero le_rfl
    · dsimp only
      rw [ite_eq_right h]
      exact (hw1 n o hn).1 X s
  · by_cases h : S.cov.bulk X D s = 0
    · dsimp only
      rw [ite_eq_left h, h]; simp
    · dsimp only
      rw [ite_eq_right h]; exact kb1 X D s q
  · by_cases h : S.cov.wind n X D s = 0
    · dsimp only
      rw [ite_eq_left h, h]; simp
    · dsimp only
      rw [ite_eq_right h]; exact (kw1 n hn).1 X D s V

/-! ### 3. Statements in the regime -/

section Regime

variable {M : PCMGroupRep} {hM : IsSimpleNonAbelianModel M}
  {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {ch : LieChart M T} {K : O4Consts}
  {d0 σ : ℝ}

/-- Two statements that hold in the regime hold there together. -/
lemma GasRegime.and {Q₁ Q₂ : GasData M σ → Prop} (h₁ : GasRegime M hM T ch K d0 σ Q₁)
    (h₂ : GasRegime M hM T ch K d0 σ Q₂) : GasRegime M hM T ch K d0 σ fun 𝒟 => Q₁ 𝒟 ∧ Q₂ 𝒟 := by
  obtain ⟨W₁, D₁, hW₁, h₁⟩ := h₁
  obtain ⟨W₂, D₂, -, h₂⟩ := h₂
  refine ⟨max W₁ W₂, max D₁ D₂, lt_max_of_lt_left hW₁, fun W D hW hD δ hδ hδ_le => ?_⟩
  obtain ⟨L₁, h16, h₁⟩ := h₁ W D ((le_max_left _ _).trans hW) ((le_max_left _ _).trans hD) δ hδ hδ_le
  obtain ⟨L₂, -, h₂⟩ := h₂ W D ((le_max_right _ _).trans hW) ((le_max_right _ _).trans hD) δ hδ hδ_le
  refine ⟨max L₁ L₂, h16.trans (le_max_left _ _), fun L hL neL hLL hdy fam hfam hr B => ?_⟩
  obtain ⟨C₁, P₁, h₁⟩ := h₁ L hL neL ((le_max_left _ _).trans hLL) hdy fam hfam hr B
  obtain ⟨C₂, P₂, h₂⟩ := h₂ L hL neL ((le_max_right _ _).trans hLL) hdy fam hfam hr B
  refine ⟨max C₁ C₂, max P₁ P₂, fun Cadm P hC hP => ?_⟩
  obtain ⟨H₁, h₁⟩ := h₁ Cadm P ((le_max_left _ _).trans hC) ((le_max_left _ _).trans hP)
  obtain ⟨H₂, h₂⟩ := h₂ Cadm P ((le_max_right _ _).trans hC) ((le_max_right _ _).trans hP)
  exact ⟨max H₁ H₂, fun H' hH' h lists hcap hinv b hb1 hb2 S hS N hN =>
    ⟨h₁ H' ((le_max_left _ _).trans hH') h lists hcap hinv b hb1 hb2 S hS N hN,
      h₂ H' ((le_max_right _ _).trans hH') h lists hcap hinv b hb1 hb2 S hS N hN⟩⟩

end Regime

/-! ### 4. Sums of anchored weights -/

section Weights

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ}
  {Cadm P H A : ℝ}

/-- Sum of two anchored weights. -/
noncomputable def AnchoredW.add (w w' : AnchoredW M) : AnchoredW M :=
  fun m _ O X s V => w m O X s V + w' m O X s V

lemma AnchoredW.Exact.add {w w' : AnchoredW M} (h : w.Exact L Cadm H) (h' : w'.Exact L Cadm H) :
    (w.add w').Exact L Cadm H where
  shape := by
    intro m _ hm O X s V hne
    by_cases h1 : w m O X s V = 0
    · refine h'.shape m hm O X s V fun h2 => hne ?_
      show w m O X s V + w' m O X s V = 0
      rw [h1, h2, add_zero]
    · exact h.shape m hm O X s V h1
  fin := by
    intro m _ hm
    obtain ⟨s₁, h1⟩ := h.fin m hm
    obtain ⟨s₂, h2⟩ := h'.fin m hm
    refine ⟨max s₁ s₂, fun O X s V hs => ?_⟩
    show w m O X s V + w' m O X s V = 0
    rw [h1 O X s V ((le_max_left _ _).trans_lt hs), h2 O X s V ((le_max_right _ _).trans_lt hs), add_zero]
  loc := fun m _ hm O X s q q' hq => congrArg₂ (· + ·) (h.loc m hm O X s q q' hq) (h'.loc m hm O X s q q' hq)
  meas := fun m _ hm O X s => (h.meas m hm O X s).add (h'.meas m hm O X s)
  spin := fun m _ hm O X s hs u v V =>
    congrArg₂ (· + ·) (h.spin m hm O X s hs u v V) (h'.spin m hm O X s hs u v V)
  transl := fun m _ hm O X s hs a V =>
    congrArg₂ (· + ·) (h.transl m hm O X s hs a V) (h'.transl m hm O X s hs a V)
  square := fun m _ hm X s hs g V =>
    congrArg₂ (· + ·) (h.square m hm X s hs g V) (h'.square m hm X s hs g V)
  period := fun m m' _ _ hm hm' X s hs hs' h0 hX V V' hV =>
    congrArg₂ (· + ·) (h.period m m' hm hm' X s hs hs' h0 hX V V' hV)
      (h'.period m m' hm hm' X s hs hs' h0 hX V V' hV)

lemma AnchoredW.Bound.add {w w' : AnchoredW M} {c c' : ℝ} (h : w.Bound T L Cadm P H A c)
    (h' : w'.Bound T L Cadm P H A c') : (w.add w').Bound T L Cadm P H A (c + c') := by
  intro m _ hm O
  obtain ⟨N, h0, h1, h2⟩ := h m hm O
  obtain ⟨N', h0', h1', h2'⟩ := h' m hm O
  refine ⟨fun l => N l + N' l, fun l => add_nonneg (h0 l) (h0' l),
    fun X s => C8Bound.add (h1 X s) (h1' X s), fun Λ => ?_⟩
  simp_rw [mul_add, Finset.sum_add_distrib]
  exact add_le_add (h2 Λ) (h2' Λ)

lemma AnchoredW.Bound.mono {w : AnchoredW M} {c c' : ℝ} (h : w.Bound T L Cadm P H A c) (hc : c ≤ c') :
    w.Bound T L Cadm P H A c' := by
  intro m _ hm O
  obtain ⟨N, h0, h1, h2⟩ := h m hm O
  exact ⟨N, h0, h1, fun Λ => (h2 Λ).trans hc⟩

lemma AnchoredW.Exact.summable {w : AnchoredW M} (h : w.Exact L Cadm H) (m : ℕ) [NeZero m]
    (hm : LevelPeriod M L Cadm H m) (O : TorusSite m) (X : Finset (TorusSite m)) (V : TorusConfig M m) :
    Summable fun s => w m O X s V := by
  obtain ⟨s₀, hs₀⟩ := h.fin m hm
  refine summable_of_ne_finset_zero (s := Finset.range (s₀ + 1)) fun s hs => hs₀ O X s V ?_
  rw [Finset.mem_range] at hs; omega

lemma AnchoredW.total_add {w w' : AnchoredW M} (h : w.Exact L Cadm H) (h' : w'.Exact L Cadm H)
    (m : ℕ) [NeZero m] (hm : LevelPeriod M L Cadm H m) (V : TorusConfig M m) (X : Finset (TorusSite m)) :
    (w.add w').total m V X = w.total m V X + w'.total m V X := by
  unfold AnchoredW.total
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun O _ => (h.summable m hm O X V).tsum_add (h'.summable m hm O X V)

end Weights

/-- Two gases with the same weights on nonempty supports are equal. -/
lemma gas_congr {Site Bond : Type*} [Fintype Site] [DecidableEq Site] [Fintype Bond] [DecidableEq Bond]
    {reg reg' : Finset Site → ℝ} {seed seed' : Finset Site → Finset Bond → ℝ} {Bad : Finset Bond}
    (h1 : ∀ X, X.Nonempty → reg X = reg' X) (h2 : ∀ X D, X.Nonempty → D.Nonempty → seed X D = seed' X D) :
    gasSum reg seed Bad = gasSum reg' seed' Bad := by
  unfold gasSum
  refine Finset.sum_congr rfl fun Γ hΓ => Finset.prod_congr rfl fun γ hγ => ?_
  have hne := (Finset.mem_filter.1 hΓ).2.1 γ hγ
  by_cases hD : γ.2 = ∅
  · rw [ite_eq_left hD, ite_eq_left hD, h1 _ hne]
  · rw [ite_eq_right hD, ite_eq_right hD, h2 _ _ hne (Finset.nonempty_iff_ne_empty.2 hD)]

end PCMMassGap
