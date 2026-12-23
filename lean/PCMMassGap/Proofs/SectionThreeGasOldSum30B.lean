-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasOldWind30B
import Mathlib

/-!
# Section 3, the gas of one step: the sum over the old labels at one output anchor

An output block has `L²` old anchors. A short label costs `C / L³`, and its new load is a fixed number. A long
label is paid by the unused part of the old exponent. `[SharpO4, p. 53]`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-- Smallest block size for which the prices of the old labels are small. -/
noncomputable def oldMinL (ε C : ℝ) (k D : ℕ) : ℕ :=
  max (2 ^ 23) ⌈10 ^ 4 * (Real.exp (32 * gasExponent + 1) * ((D + k).factorial : ℝ) * C) / ε⌉₊

/-- **Price of a label against the class exponent.** -/
lemma old_cost_le {ε C : ℝ} (hε : 0 < ε) (hC : 1 ≤ C) {k D L : ℕ} (hL : oldMinL ε C k D ≤ L) (s : ℕ) :
    Real.exp (gasExponent * ((32 * (s / L) + 32 : ℕ) : ℝ)) *
      ((1 + (s : ℝ)) ^ (D + k) * (C * if 200 * s ≤ L then ((L : ℝ) ^ 3)⁻¹ else 1)) ≤
        ε / (4 * (L : ℝ) ^ 2) * Real.exp (classExponent * (s : ℝ)) := by
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hL23 : 2 ^ 23 ≤ L := (le_max_left _ _).trans hL
  have hL23' : (2 : ℝ) ^ 23 ≤ L := by exact_mod_cast hL23
  have hL0 : (0 : ℝ) < L := by linarith [show (0 : ℝ) < 2 ^ 23 by norm_num]
  set Q := Real.exp (32 * gasExponent + 1) * ((D + k).factorial : ℝ) * C with hQ
  have hQ0 : 0 < Q := by
    have h1 : (0 : ℝ) < ((D + k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    positivity
  have hLQ : 10 ^ 4 * Q / ε ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL)
  rw [div_le_iff₀ hε] at hLQ
  -- the exponents
  have h1 : Real.exp (gasExponent * ((32 * (s / L) + 32 : ℕ) : ℝ)) ≤
      Real.exp (32 * gasExponent) * Real.exp (s : ℝ) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h2 : ((s / L : ℕ) : ℝ) ≤ s / 2 ^ 23 :=
      Nat.cast_div_le.trans (div_le_div_of_nonneg_left hs (by norm_num) hL23')
    unfold gasExponent
    push_cast
    linarith
  have h2 : (1 + (s : ℝ)) ^ (D + k) ≤ Real.exp (1 + (s : ℝ)) * ((D + k).factorial : ℝ) := by
    have h3 := Real.pow_div_factorial_le_exp (1 + (s : ℝ)) (by linarith) (D + k)
    rwa [div_le_iff₀ (by positivity)] at h3
  set κ : ℝ := if 200 * s ≤ L then ((L : ℝ) ^ 3)⁻¹ else 1 with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ]; split_ifs <;> positivity
  have h3 : Q * κ ≤ ε / (4 * (L : ℝ) ^ 2) * Real.exp (62 * (s : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [hκ]
    split_ifs with h
    · have h4 : 1 ≤ Real.exp (62 * (s : ℝ)) := Real.one_le_exp (by positivity)
      have h5 : Q * ((L : ℝ) ^ 3)⁻¹ * (4 * (L : ℝ) ^ 2) = 4 * Q / L := by field_simp
      rw [h5, div_le_iff₀ hL0]
      nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (L : ℝ) * ε)]
    · have h4 : (L : ℝ) < 200 * s := by exact_mod_cast not_le.mp h
      have h5 : (L : ℝ) ^ 3 / 384 ≤ Real.exp (62 * (s : ℝ)) := by
        have h6 := Real.pow_div_factorial_le_exp ((L : ℝ) / 4) (by positivity) 3
        refine le_trans (le_of_eq ?_) (h6.trans (Real.exp_le_exp.mpr (by linarith)))
        rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num [Nat.factorial]]; ring
      calc Q * 1 * (4 * (L : ℝ) ^ 2) ≤ (L : ℝ) * ε / 10 ^ 4 * (4 * (L : ℝ) ^ 2) := by
            have : Q ≤ (L : ℝ) * ε / 10 ^ 4 := by rw [le_div_iff₀ (by norm_num)]; linarith
            nlinarith [mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 4 * (L : ℝ) ^ 2)]
        _ = ε * ((L : ℝ) ^ 3 / 2500) := by ring
        _ ≤ ε * ((L : ℝ) ^ 3 / 384) := by
            refine mul_le_mul_of_nonneg_left ?_ hε.le
            exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_left h5 hε.le
  calc _ ≤ Real.exp (32 * gasExponent) * Real.exp (s : ℝ) *
        (Real.exp (1 + (s : ℝ)) * ((D + k).factorial : ℝ) * (C * κ)) := by
          refine mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (mul_nonneg (by linarith) hκ0))
            (mul_nonneg (by positivity) (mul_nonneg (by linarith) hκ0)) (by positivity)
    _ = Q * κ * Real.exp (2 * (s : ℝ)) := by
        rw [hQ, Real.exp_add (32 * gasExponent), Real.exp_add 1, show 2 * (s : ℝ) = s + s by ring, Real.exp_add]
        ring
    _ ≤ ε / (4 * (L : ℝ) ^ 2) * Real.exp (62 * (s : ℝ)) * Real.exp (2 * (s : ℝ)) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        unfold classExponent; ring

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (m : ℕ) [NeZero m]

lemma old_phi_zero {α : Atom m 𝒟.L} {V : TorusConfig M m} (τ : ℝ)
    (h : ∀ Pt u tag Z, 𝒟.atomVal m τ Pt V u tag Z α = 0) : 𝒟.phi m τ {α} V = 0 := by
  unfold phi
  split_ifs
  · simp only [Finset.prod_singleton, h, mul_zero, integral_zero, Finset.sum_const_zero]
  · rfl

/-- Bound of the integrated old error of one atom. -/
noncomputable def oldN (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (CB CW : ℝ) (kB kW : ℕ) : Atom m 𝒟.L → ℝ
  | .oldB _ X s => 𝒟.oldCost CB kB s * 𝒟.N.errB (X.1, (s : ℕ))
  | .oldW x X => ∑' s : ℕ, 𝒟.oldCost CW kW s * 𝒟.N.errW (m * 𝒟.L) x (X, s)
  | _ => 0

lemma old_cost_nonneg (𝒟 : GasData M σ) {C : ℝ} (hC : 1 ≤ C) (k s : ℕ) : 0 ≤ 𝒟.oldCost C k s := by
  unfold oldCost
  have : (0 : ℝ) ≤ if 200 * s ≤ 𝒟.L then ((𝒟.L : ℝ) ^ 3)⁻¹ else 1 := by split_ifs <;> positivity
  exact mul_nonneg (by positivity) (mul_nonneg (by linarith) this)

end GasData

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ)

include hT hd0 hd0_lt hσ

/-- **The sum over the old labels.** -/
theorem old_sum {ε : ℝ} (hε : 0 < ε) :
    GasRegime M hM T ch K d0 σ fun 𝒟 =>
      𝒟.oldW.Bound 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (ε * errCap 𝒟.H') := by
  obtain ⟨CB, kB, hCB, hB⟩ := old_label_B M hM T hT ch K hd0 hd0_lt hσ
  obtain ⟨CW, kW, hCW, hW⟩ := old_label_W M hM T hT ch K hd0 hd0_lt hσ
  have hF := old_facts M hM T ch K d0 σ 1 (fun _ _ => 1) (fun _ _ => 1) (fun _ _ _ => one_pos)
    (fun D => max (oldMinL ε CB kB D) (oldMinL ε CW kW D))
  refine ((hB.and hW).and hF).mono ?_
  rintro 𝒟 ⟨⟨hB, hW⟩, hF⟩ m _ hm O
  have hLB : oldMinL ε CB kB 𝒟.D ≤ 𝒟.L := (le_max_left _ _).trans hF.L_ge
  have hLW : oldMinL ε CW kW 𝒟.D ≤ 𝒟.L := (le_max_right _ _).trans hF.L_ge
  have hper := hF.period m hm
  have hreg := hF.inClass.err_reg
  have hnB := hF.norms.errB_nonneg
  have hnW := hF.norms.errW_nonneg (m * 𝒟.L)
  have hL0 : (0 : ℝ) < 𝒟.L := by exact_mod_cast NeZero.pos 𝒟.L
  have hcap0 : 0 ≤ errCap 𝒟.H := by
    unfold errCap; exact Real.rpow_nonneg (by linarith [hF.hits.one_le_H]) _
  let n := 𝒟.oldN m CB CW kB kW
  have hn0 : ∀ α, 0 ≤ n α := fun α => by
    cases α with
    | oldB x X s => exact mul_nonneg (GasData.old_cost_nonneg 𝒟 hCB _ _) (hnB _)
    | oldW x X => exact tsum_nonneg fun s => mul_nonneg (GasData.old_cost_nonneg 𝒟 hCW _ _) (hnW _ _)
    | _ => exact le_rfl
  let P : Atom m 𝒟.L → Finset (TorusSite m) × ℕ → Prop := fun α l =>
    α.IsOld ∧ 𝒟.oldAnchor m α = O ∧ {α} ∈ 𝒟.famsOf m l.1 l.2
  refine ⟨fun l => ∑ α, if P α l then n α else 0, fun l => Finset.sum_nonneg fun α _ => ?_, fun X s => ?_,
    fun Λ => ?_⟩
  · split_ifs
    · exact hn0 α
    · exact le_rfl
  · -- the derivatives
    refine (C8Bound.sum Finset.univ (g := fun α V => if P α (X, s) then 𝒟.phi m (4 * 𝒟.t') {α} V else 0)
      fun α _ => ?_).congr rfl
    by_cases hP : P α (X, s)
    · simp only [hP, ite_true]
      obtain ⟨hold, hanc, hfam⟩ := hP
      obtain ⟨-, -, -, hhull, -⟩ := (GasData.mem_famsOf m).1 hfam
      have hsupp : 𝒟.supp m α = X := by
        simp only at hhull; rw [← hhull]; unfold GasData.hull; rw [Finset.singleton_biUnion]
      rw [← hsupp, ← hanc]
      cases α with
      | oldB x X₀ s₀ =>
          by_cases hz : 𝒟.S.err.bulk X₀.1 s₀ = 0 ∨ ¬IsShort (m * 𝒟.L) 𝒟.R s₀
          · refine (C8Bound.zero (hn0 _)).congr ?_
            funext V
            refine GasData.old_phi_zero m _ fun Pt u tag Z => ?_
            simp only [GasData.atomVal]
            rcases hz with hz | hz
            · rw [hz]; simp
            · rw [ite_eq_right hz]; simp
          · push Not at hz
            exact hB m hm x X₀ s₀ (hreg.bulk_shape _ _ hz.1) hz.2
      | oldW x X₀ =>
          by_cases hz : ∃ s : ℕ, 𝒟.S.err.wind (m * 𝒟.L) x X₀ s ≠ 0
          · exact hW m hm x X₀ hz
          · push Not at hz
            refine (C8Bound.zero (hn0 _)).congr ?_
            funext V
            refine GasData.old_phi_zero m _ fun Pt u tag Z => ?_
            simp only [GasData.atomVal]
            simp [hz]
      | _ => exact absurd hold not_false
    · simp only [hP, ite_false]
      exact C8Bound.zero le_rfl
  · -- the sum over the labels
    have h1 : ∑ l ∈ Λ, Real.exp (gasExponent * l.2) * (∑ α, if P α l then n α else 0) ≤
        ∑ α : Atom m 𝒟.L, if α.IsOld ∧ 𝒟.oldAnchor m α = O then
          Real.exp (gasExponent * (𝒟.load m α : ℝ)) * n α else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun α _ => ?_
      have h2 : ∀ l ∈ Λ, Real.exp (gasExponent * l.2) * (if P α l then n α else 0) ≤
          if l = (𝒟.supp m α, 𝒟.load m α) then (if α.IsOld ∧ 𝒟.oldAnchor m α = O then
            Real.exp (gasExponent * (𝒟.load m α : ℝ)) * n α else 0) else 0 := by
        rintro ⟨X, s⟩ -
        have hr : (0 : ℝ) ≤ if α.IsOld ∧ 𝒟.oldAnchor m α = O then
            Real.exp (gasExponent * (𝒟.load m α : ℝ)) * n α else 0 := by
          split_ifs
          · exact mul_nonneg (Real.exp_pos _).le (hn0 α)
          · exact le_rfl
        by_cases hP : P α (X, s)
        · obtain ⟨hold, hanc, hfam⟩ := hP
          obtain ⟨-, -, -, hhull, hload⟩ := (GasData.mem_famsOf m).1 hfam
          have hX : X = 𝒟.supp m α := by
            simp only at hhull; rw [← hhull]; unfold GasData.hull; rw [Finset.singleton_biUnion]
          have hs : s = 𝒟.load m α := by
            simp only at hload; rw [← hload]; unfold GasData.loadOf; rw [Finset.sum_singleton]
          subst hX; subst hs
          have hP' : P α (𝒟.supp m α, 𝒟.load m α) := ⟨hold, hanc, hfam⟩
          simp only [hP', hold, hanc, and_self, ite_true, le_refl]
        · simp only [hP, ite_false, mul_zero]
          split_ifs
          · exact hr.trans (le_of_eq (by simp_all))
          all_goals exact le_rfl
      have hr : (0 : ℝ) ≤ if α.IsOld ∧ 𝒟.oldAnchor m α = O then
          Real.exp (gasExponent * (𝒟.load m α : ℝ)) * n α else 0 := by
        split_ifs
        · exact mul_nonneg (Real.exp_pos _).le (hn0 α)
        · exact le_rfl
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_ite_eq']
      by_cases hΛ : (𝒟.supp m α, 𝒟.load m α) ∈ Λ
      · rw [ite_eq_left hΛ]
      · rw [ite_eq_right hΛ]; exact hr
    refine h1.trans ?_
    set F : Atom m 𝒟.L → ℝ := fun α => if α.IsOld ∧ 𝒟.oldAnchor m α = O then
      Real.exp (gasExponent * (𝒟.load m α : ℝ)) * n α else 0 with hFdef
    have hF0 : ∀ α, 0 ≤ F α := fun α => by
      simp only [hFdef]
      split_ifs
      · exact mul_nonneg (Real.exp_pos _).le (hn0 α)
      · exact le_rfl
    let iB : TorusSite (m * 𝒟.L) × LatSub (m * 𝒟.L) × Fin (m * 𝒟.L) → Atom m 𝒟.L := fun q => .oldB q.1 q.2.1 q.2.2
    let iW : TorusSite (m * 𝒟.L) × Finset (TorusSite (m * 𝒟.L)) → Atom m 𝒟.L := fun q => .oldW q.1 q.2
    have hiB : Function.Injective iB := by
      rintro ⟨x, X, s⟩ ⟨x', X', s'⟩ h
      injection h with e1 e2 e3
      exact Prod.ext e1 (Prod.ext e2 e3)
    have hiW : Function.Injective iW := by
      rintro ⟨x, X⟩ ⟨x', X'⟩ h
      injection h with e1 e2
      exact Prod.ext e1 e2
    have hsplit : ∑ α, F α ≤ ∑ q, F (iB q) + ∑ q, F (iW q) := by
      rw [← Finset.sum_image (f := F) (g := iB) (s := Finset.univ) hiB.injOn,
        ← Finset.sum_image (f := F) (g := iW) (s := Finset.univ) hiW.injOn]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image iB ∪ Finset.univ.image iW)) fun α _ hα => ?_]
      · rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun α _ => hF0 α)
      · simp only [hFdef]
        refine ite_eq_right fun h => hα ?_
        cases α with
        | oldB x X s => exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(x, X, s), Finset.mem_univ _, rfl⟩)
        | oldW x X => exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(x, X), Finset.mem_univ _, rfl⟩)
        | _ => exact absurd h.1 not_false
    set c₀ : ℝ := ε / (4 * (𝒟.L : ℝ) ^ 2) with hc₀
    have hc0 : 0 ≤ c₀ := by positivity
    have h32 : 32 ≤ 𝒟.L := le_trans (by norm_num) hF.hits.L_ge
    -- the load of a label with a record
    have hload : ∀ (α : Atom m 𝒟.L) (U : Finset (TorusSite (m * 𝒟.L))) (s : ℕ),
        𝒟.raw m α = U.image (blockOfFine m 𝒟.L) → 𝒟.baseLoad m α = 𝒟.projLoad s →
        TorusRecord (m * 𝒟.L) 𝒟.R U s → 𝒟.load m α = 32 * (s / 𝒟.L) + 32 := by
      intro α U s hraw hb hU
      have h3 := (hit_record_cover (m := m) h32 hF.hits.R'_ge hF.hits.R'_le hF.hits.R_le hU).1
      rw [GasData.hit_load_eq m, hb]
      · rfl
      · rw [hb]
        unfold GasData.supp
        rw [hraw]; exact h3
    have hblock : ∀ g : TorusSite (m * 𝒟.L) → ℝ, ∀ c : ℝ, 0 ≤ c → (∀ x, g x ≤ c) →
        ∑ x, (if blockOfFine m 𝒟.L x = O then g x else 0) ≤ (𝒟.L : ℝ) ^ 2 * c := by
      intro g c hc hg
      rw [← Finset.sum_filter]
      calc _ ≤ ∑ _x ∈ Finset.univ.filter (fun x : TorusSite (m * 𝒟.L) => blockOfFine m 𝒟.L x = O), c :=
            Finset.sum_le_sum fun x _ => hg x
        _ ≤ _ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hit_block_card O) hc
    -- bulk labels
    have hBsum : ∑ q, F (iB q) ≤ (𝒟.L : ℝ) ^ 2 * (c₀ * errCap 𝒟.H) := by
      let E : LatSub (m * 𝒟.L) × Fin (m * 𝒟.L) → ℝ := fun l =>
        Real.exp (classExponent * ((l.2 : ℕ) : ℝ)) * 𝒟.N.errB (l.1.1, (l.2 : ℕ))
      have hE0 : ∀ l, 0 ≤ E l := fun l => mul_nonneg (Real.exp_pos _).le (hnB _)
      have hEsum : ∑ l, E l ≤ errCap 𝒟.H := by
        have hinj : Set.InjOn (fun l : LatSub (m * 𝒟.L) × Fin (m * 𝒟.L) => (l.1.1, (l.2 : ℕ)))
            (Finset.univ : Finset (LatSub (m * 𝒟.L) × Fin (m * 𝒟.L))) := by
          rintro ⟨X, s⟩ - ⟨X', s'⟩ - h
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact Prod.ext (Subtype.ext h1) (Fin.ext h2)
        have h := hF.norms.errB_sum
          (Finset.univ.image fun l : LatSub (m * 𝒟.L) × Fin (m * 𝒟.L) => (l.1.1, (l.2 : ℕ)))
        rwa [Finset.sum_image hinj] at h
      have hterm : ∀ q, F (iB q) ≤ if blockOfFine m 𝒟.L q.1 = O then c₀ * E q.2 else 0 := by
        rintro ⟨x, X, s⟩
        by_cases hx : blockOfFine m 𝒟.L x = O
        · have hFe : F (iB (x, X, s)) = Real.exp (gasExponent * (𝒟.load m (.oldB x X s) : ℝ)) *
              (𝒟.oldCost CB kB s * 𝒟.N.errB (X.1, (s : ℕ))) := ite_eq_left ⟨trivial, hx⟩
          rw [hFe, ite_eq_left hx]
          by_cases hz : 𝒟.N.errB (X.1, (s : ℕ)) = 0
          · simp only [E, hz, mul_zero, le_refl]
          · have hb : 𝒟.S.err.bulk X.1 s ≠ 0 := fun h => hz (hF.norms.errB_zero _ _ h)
            obtain ⟨-, -, -, h4⟩ := hreg.bulk_shape _ _ hb
            rw [hload (.oldB x X s) (X.1.image fun z => x + projTorus (m * 𝒟.L) z) s
              (by rw [Finset.image_image]; rfl) rfl (h4.image_torus x)]
            have h5 := old_cost_le hε hCB hLB (s : ℕ)
            calc _ = Real.exp (gasExponent * ((32 * ((s : ℕ) / 𝒟.L) + 32 : ℕ) : ℝ)) * 𝒟.oldCost CB kB s *
                  𝒟.N.errB (X.1, (s : ℕ)) := by ring
              _ ≤ c₀ * Real.exp (classExponent * ((s : ℕ) : ℝ)) * 𝒟.N.errB (X.1, (s : ℕ)) :=
                  mul_le_mul_of_nonneg_right h5 (hnB _)
              _ = _ := by simp only [E]; ring
        · rw [show F (iB (x, X, s)) = 0 from ite_eq_right fun h => hx h.2, ite_eq_right hx]
      refine (Finset.sum_le_sum fun q _ => hterm q).trans ?_
      rw [Fintype.sum_prod_type]
      have h6 : ∀ x : TorusSite (m * 𝒟.L), (∑ l, if blockOfFine m 𝒟.L x = O then c₀ * E l else 0) =
          if blockOfFine m 𝒟.L x = O then c₀ * ∑ l, E l else 0 := fun x => by
        split_ifs
        · rw [Finset.mul_sum]
        · exact Finset.sum_const_zero
      simp only [h6]
      exact hblock (fun _ => c₀ * ∑ l, E l) _ (mul_nonneg hc0 hcap0) fun _ => mul_le_mul_of_nonneg_left hEsum hc0
    -- winding labels
    have hWsum : ∑ q, F (iW q) ≤ (𝒟.L : ℝ) ^ 2 * (c₀ * errCap 𝒟.H) := by
      let E : TorusSite (m * 𝒟.L) → Finset (TorusSite (m * 𝒟.L)) × ℕ → ℝ := fun x l =>
        Real.exp (classExponent * (l.2 : ℝ)) * 𝒟.N.errW (m * 𝒟.L) x l
      have hE0 : ∀ x l, 0 ≤ E x l := fun x l => mul_nonneg (Real.exp_pos _).le (hnW x l)
      have hE := fun x => hit_tsum_cap (hE0 x) (hF.norms.errW_sum (m * 𝒟.L) hper x)
      have hterm : ∀ q, F (iW q) ≤ if blockOfFine m 𝒟.L q.1 = O then c₀ * ∑' s, E q.1 (q.2, s) else 0 := by
        rintro ⟨x, X⟩
        by_cases hx : blockOfFine m 𝒟.L x = O
        · have hFe : F (iW (x, X)) = Real.exp (gasExponent * (𝒟.load m (.oldW x X) : ℝ)) *
              (∑' s : ℕ, 𝒟.oldCost CW kW s * 𝒟.N.errW (m * 𝒟.L) x (X, s)) := ite_eq_left ⟨trivial, hx⟩
          rw [hFe, ite_eq_left hx]
          by_cases hz : ∀ s : ℕ, 𝒟.N.errW (m * 𝒟.L) x (X, s) = 0
          · simp only [hz, mul_zero, tsum_zero]
            exact mul_nonneg hc0 (tsum_nonneg fun s => hE0 x _)
          · push Not at hz
            obtain ⟨s₁, hs₁⟩ := hz
            set A : Set ℕ := {s : ℕ | 𝒟.S.err.wind (m * 𝒟.L) x X s ≠ 0} with hA
            have hsub : ∀ s, 𝒟.N.errW (m * 𝒟.L) x (X, s) ≠ 0 → s ∈ A := fun s h h' =>
              h (hF.norms.errW_zero _ _ _ _ h')
            have hmem : sInf A ∈ A := Nat.sInf_mem ⟨s₁, hsub s₁ hs₁⟩
            obtain ⟨-, -, -, -, h5⟩ := hreg.wind_shape _ hper _ _ _ hmem
            rw [hload (.oldW x X) X (sInf A) rfl rfl h5, ← tsum_mul_left, ← tsum_mul_left]
            have hpt : ∀ s : ℕ, Real.exp (gasExponent * ((32 * (sInf A / 𝒟.L) + 32 : ℕ) : ℝ)) *
                (𝒟.oldCost CW kW s * 𝒟.N.errW (m * 𝒟.L) x (X, s)) ≤ c₀ * E x (X, s) := by
              intro s
              by_cases hz : 𝒟.N.errW (m * 𝒟.L) x (X, s) = 0
              · simp only [E, hz, mul_zero, le_refl]
              · have hle : sInf A ≤ s := Nat.sInf_le (hsub s hz)
                have h6 : Real.exp (gasExponent * ((32 * (sInf A / 𝒟.L) + 32 : ℕ) : ℝ)) ≤
                    Real.exp (gasExponent * ((32 * (s / 𝒟.L) + 32 : ℕ) : ℝ)) := by
                  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by unfold gasExponent; norm_num))
                  have h7 : sInf A / 𝒟.L ≤ s / 𝒟.L := Nat.div_le_div_right hle
                  exact_mod_cast (by omega : 32 * (sInf A / 𝒟.L) + 32 ≤ 32 * (s / 𝒟.L) + 32)
                have h8 := old_cost_le hε hCW hLW s
                have h9 := GasData.old_cost_nonneg 𝒟 hCW kW s
                calc _ = Real.exp (gasExponent * ((32 * (sInf A / 𝒟.L) + 32 : ℕ) : ℝ)) * 𝒟.oldCost CW kW s *
                      𝒟.N.errW (m * 𝒟.L) x (X, s) := by ring
                  _ ≤ Real.exp (gasExponent * ((32 * (s / 𝒟.L) + 32 : ℕ) : ℝ)) * 𝒟.oldCost CW kW s *
                      𝒟.N.errW (m * 𝒟.L) x (X, s) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6 h9) (hnW _ _)
                  _ ≤ c₀ * Real.exp (classExponent * (s : ℝ)) * 𝒟.N.errW (m * 𝒟.L) x (X, s) :=
                      mul_le_mul_of_nonneg_right h8 (hnW _ _)
                  _ = _ := by simp only [E]; ring
            have hsumE : Summable fun s => c₀ * E x (X, s) := ((hE x).1 X).mul_left c₀
            exact (Summable.of_nonneg_of_le (fun s => mul_nonneg (Real.exp_pos _).le
              (mul_nonneg (GasData.old_cost_nonneg 𝒟 hCW kW s) (hnW _ _))) hpt hsumE).tsum_le_tsum hpt hsumE
        · rw [show F (iW (x, X)) = 0 from ite_eq_right fun h => hx h.2, ite_eq_right hx]
      refine (Finset.sum_le_sum fun q _ => hterm q).trans ?_
      rw [Fintype.sum_prod_type]
      have h6 : ∀ x : TorusSite (m * 𝒟.L), (∑ X, if blockOfFine m 𝒟.L x = O then c₀ * ∑' s, E x (X, s) else 0) =
          if blockOfFine m 𝒟.L x = O then c₀ * ∑ X, ∑' s, E x (X, s) else 0 := fun x => by
        split_ifs
        · rw [Finset.mul_sum]
        · exact Finset.sum_const_zero
      simp only [h6]
      exact hblock (fun x => c₀ * ∑ X, ∑' s, E x (X, s)) _ (mul_nonneg hc0 hcap0) fun x =>
        mul_le_mul_of_nonneg_left (hE x).2 hc0
    refine hsplit.trans ((add_le_add hBsum hWsum).trans ?_)
    have h7 : (𝒟.L : ℝ) ^ 2 * (c₀ * errCap 𝒟.H) = ε / 4 * errCap 𝒟.H := by
      rw [hc₀]; field_simp
    rw [h7]
    calc ε / 4 * errCap 𝒟.H + ε / 4 * errCap 𝒟.H ≤ ε * errCap 𝒟.H := by nlinarith [mul_nonneg hε.le hcap0]
      _ ≤ _ := mul_le_mul_of_nonneg_left hF.cap_le hε.le

end PCMMassGap
