-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededGaussDens30B
public import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib

/-!
# Section 3, families with seeds: change of variables, part 1

Integrals over finitely many coordinates, part of which are only spectators.

* `seex_prod_int`: the integral of a product over the coordinates.
* `seex_spectator`: spectator coordinates give a constant.
* `seex_exchange`: if a spin integral over the sites of `A` equals a field integral over the same sites, then the
  complete integrals agree up to a constant.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators ENNReal
open MeasureTheory Function

section Marginal

variable {S G E : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace G] [MeasurableSpace E]

/-- The integral of a product over the coordinates is the product of the integrals. -/
lemma seex_prod_int {ι : Type*} [Fintype ι] (μ : Measure E) [SigmaFinite μ] {k : E → ℝ≥0∞} (hk : Measurable k) :
    ∫⁻ y : ι → E, ∏ i, k (y i) ∂(Measure.pi fun _ => μ) = (∫⁻ y, k y ∂μ) ^ Fintype.card ι := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι => E) e)
      (Measure.pi fun _ : Fin (Fintype.card ι) => μ) (Measure.pi fun _ : ι => μ) :=
    measurePreserving_piCongrLeft (fun _ : ι => μ) e
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piCongrLeft (fun _ : ι => E) e).measurableEmbedding]
  have h : ∀ z : Fin (Fintype.card ι) → E, ∏ i, k ((MeasurableEquiv.piCongrLeft (fun _ : ι => E) e z) i) =
      ∏ j, k (z j) := fun z => by
    rw [← Equiv.prod_comp e]
    exact Finset.prod_congr rfl fun j _ => by simp [MeasurableEquiv.piCongrLeft]
  simp_rw [h]
  rw [seeg_lintegral_pi_fin μ (fun _ => k) fun _ => hk, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [Fintype S] [MeasurableSpace E] in
lemma seex_upd_mem {u : S → E} {A : Finset S} {U : A → E} {x : S} (h : x ∈ A) : updateFinset u A U x = U ⟨x, h⟩ := by
  simp [updateFinset, h]

omit [Fintype S] [MeasurableSpace E] in
lemma seex_upd_notMem {u : S → E} {A : Finset S} {U : A → E} {x : S} (h : x ∉ A) : updateFinset u A U x = u x := by
  simp [updateFinset, h]

/-- **Spectators.** Coordinates in `B` that the function does not read give a constant. -/
lemma seex_spectator (μ : Measure E) [SigmaFinite μ] {k : E → ℝ≥0∞} (hk : Measurable k) (B : Finset S)
    {f : (S → E) → ℝ≥0∞} (hf : Measurable f) (hfB : ∀ W W', (∀ x, x ∉ B → W x = W' x) → f W = f W') (W₀ : S → E) :
    ∫⁻ W, (∏ x ∈ B, k (W x)) * f W ∂(Measure.pi fun _ => μ) =
      (∫⁻ y, k y ∂μ) ^ B.card * lmarginal (fun _ => μ) Bᶜ f W₀ := by
  have hm : Measurable fun W : S → E => (∏ x ∈ B, k (W x)) * f W :=
    (Finset.measurable_fun_prod _ fun x _ => hk.comp (measurable_pi_apply x)).mul hf
  rw [lintegral_eq_lmarginal_univ W₀, show (Finset.univ : Finset S) = Bᶜ ∪ B by
    ext x; simp [em'], lmarginal_union _ _ hm disjoint_compl_left]
  have h1 : lmarginal (fun _ => μ) B (fun W : S → E => (∏ x ∈ B, k (W x)) * f W) =
      fun W => (∫⁻ y, k y ∂μ) ^ B.card * f W := by
    funext W
    unfold lmarginal
    have h2 : ∀ y : B → E, (∏ x ∈ B, k (updateFinset W B y x)) * f (updateFinset W B y) = (∏ x, k (y x)) * f W := by
      intro y
      rw [hfB (updateFinset W B y) W fun x hx => seex_upd_notMem hx]
      congr 1
      rw [← Finset.prod_coe_sort]
      exact Finset.prod_congr rfl fun x _ => by rw [seex_upd_mem x.2]
    simp_rw [h2]
    have h3 : Measurable fun y : B → E => ∏ x, k (y x) :=
      Finset.measurable_fun_prod _ fun x _ => hk.comp (measurable_pi_apply x)
    rw [lintegral_mul_const _ h3, seex_prod_int μ hk, Fintype.card_coe]
  rw [h1]
  unfold lmarginal
  rw [lintegral_const_mul]
  exact hf.comp measurable_updateFinset

/-- Resampling the coordinates of `A` does not change the integral against a probability law. -/
lemma seex_resample (ν : Measure G) [IsProbabilityMeasure ν] (A : Finset S) {f : (S → G) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f u ∂(Measure.pi fun _ => ν) =
      ∫⁻ u, ∫⁻ U : A → G, f (updateFinset u A U) ∂(Measure.pi fun _ => ν) ∂(Measure.pi fun _ => ν) := by
  refine lintegral_eq_of_lmarginal_eq A hf (hf.lmarginal fun _ => ν) ?_
  funext u
  change _ = lmarginal (fun _ => ν) A (lmarginal (fun _ => ν) A f) u
  conv_rhs => unfold lmarginal
  have h : ∀ y : A → G, (∫⁻ U : A → G, f (updateFinset (updateFinset u A y) A U) ∂(Measure.pi fun _ => ν)) =
      lmarginal (fun _ => ν) A f u := fun y =>
    lmarginal_congr (μ := fun _ : S => ν) f fun x hx => seex_upd_notMem hx
  simp_rw [h]
  simp

/-- **Exchange.** The function `Ψ` reads the spins on `A` and no field there, the function `Q` reads the field on `A` and no
spins there. If their partial integrals over `A` agree up to the factor `cc`, so do the complete integrals. -/
lemma seex_exchange (ν : Measure G) [IsProbabilityMeasure ν] (μ : Measure E) [SigmaFinite μ] {A H : Finset S}
    (hAH : Disjoint A H) {k g : E → ℝ≥0∞} (hk : Measurable k) (hg : Measurable g)
    {Q Ψ : (S → G) → (S → E) → ℝ≥0∞} (hQ : Measurable (uncurry Q)) (hΨ : Measurable (uncurry Ψ))
    (hQH : ∀ u W W', (∀ x, x ∉ H → W x = W' x) → Q u W = Q u W')
    (hΨH : ∀ u W W', (∀ x, x ∉ A ∪ H → W x = W' x) → Ψ u W = Ψ u W') {cc : ℝ≥0∞}
    (hK : ∀ u W, ∫⁻ U : A → G, Ψ (updateFinset u A U) W ∂(Measure.pi fun _ => ν) =
      cc * ∫⁻ w : A → E, Q u (updateFinset W A w) ∂(Measure.pi fun _ => μ)) (W₀ : S → E) :
    ∃ I : ℝ≥0∞, ∫⁻ u, ∫⁻ W, (∏ x ∈ H, k (W x)) * Q u W ∂(Measure.pi fun _ => μ) ∂(Measure.pi fun _ => ν) =
        (∫⁻ y, k y ∂μ) ^ H.card * I ∧
      ∫⁻ u, ∫⁻ W, (∏ x ∈ A ∪ H, g (W x)) * Ψ u W ∂(Measure.pi fun _ => μ) ∂(Measure.pi fun _ => ν) =
        (∫⁻ y, g y ∂μ) ^ (A ∪ H).card * (cc * I) := by
  have hQu : ∀ u, Measurable (Q u) := fun u => hQ.comp measurable_prodMk_left
  have hΨu : ∀ u, Measurable (Ψ u) := fun u => hΨ.comp measurable_prodMk_left
  -- the partial integral of `Q` over `A`
  let h : (S → G) → (S → E) → ℝ≥0∞ := fun u W => ∫⁻ w : A → E, Q u (updateFinset W A w) ∂(Measure.pi fun _ => μ)
  have hh : Measurable (uncurry h) := by
    refine Measurable.lintegral_prod_right (f := fun (p : (S → G) × (S → E)) (w : A → E) =>
      Q p.1 (updateFinset p.2 A w)) ?_
    exact hQ.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_updateFinset'.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hR : Measurable fun p : (S → G) × ({x // x ∈ (A ∪ H)ᶜ} → E) => (p.1, updateFinset W₀ (A ∪ H)ᶜ p.2) :=
    measurable_fst.prodMk (measurable_updateFinset.comp measurable_snd)
  have hhm : Measurable fun p : (S → G) × ({x // x ∈ (A ∪ H)ᶜ} → E) => h p.1 (updateFinset W₀ (A ∪ H)ᶜ p.2) :=
    hh.comp hR
  have hΨm : Measurable fun p : (S → G) × ({x // x ∈ (A ∪ H)ᶜ} → E) => Ψ p.1 (updateFinset W₀ (A ∪ H)ᶜ p.2) :=
    hΨ.comp hR
  refine ⟨∫⁻ u, lmarginal (fun _ => μ) (A ∪ H)ᶜ (h u) W₀ ∂(Measure.pi fun _ => ν), ?_, ?_⟩
  · rw [← lintegral_const_mul]
    · refine lintegral_congr fun u => ?_
      rw [seex_spectator μ hk H (hQu u) (hQH u) W₀]
      congr 1
      have hd : Disjoint (A ∪ H)ᶜ A := by
        rw [Finset.disjoint_left]; intro x hx hA; simp [hA] at hx
      rw [show Hᶜ = (A ∪ H)ᶜ ∪ A by
        ext x
        have := fun hA : x ∈ A => Finset.disjoint_left.1 hAH hA
        simp only [Finset.mem_compl, Finset.mem_union]; tauto, lmarginal_union _ _ (hQu u) hd]
      rfl
    · exact Measurable.lintegral_prod_right hhm
  · have h1 : ∀ u, ∫⁻ W, (∏ x ∈ A ∪ H, g (W x)) * Ψ u W ∂(Measure.pi fun _ => μ) =
        (∫⁻ y, g y ∂μ) ^ (A ∪ H).card * lmarginal (fun _ => μ) (A ∪ H)ᶜ (Ψ u) W₀ := fun u =>
      seex_spectator μ hg (A ∪ H) (hΨu u) (hΨH u) W₀
    simp_rw [h1]
    have h2 : Measurable fun u => lmarginal (fun _ => μ) (A ∪ H)ᶜ (Ψ u) W₀ := Measurable.lintegral_prod_right hΨm
    rw [lintegral_const_mul _ h2]
    congr 1
    unfold lmarginal
    have h3 : Measurable fun y : {x // x ∈ (A ∪ H)ᶜ} → E =>
        ∫⁻ u, h u (updateFinset W₀ (A ∪ H)ᶜ y) ∂(Measure.pi fun _ => ν) :=
      Measurable.lintegral_prod_right (f := fun (y : {x // x ∈ (A ∪ H)ᶜ} → E) (u : S → G) =>
        h u (updateFinset W₀ (A ∪ H)ᶜ y)) (hhm.comp measurable_swap)
    refine (lintegral_lintegral_swap (f := fun u y => Ψ u (updateFinset W₀ (A ∪ H)ᶜ y)) hΨm.aemeasurable).trans ?_
    refine Eq.trans ?_ (congrArg (cc * ·) (lintegral_lintegral_swap
      (f := fun u y => h u (updateFinset W₀ (A ∪ H)ᶜ y)) hhm.aemeasurable).symm)
    dsimp only
    rw [← lintegral_const_mul _ h3]
    refine lintegral_congr fun y => ?_
    have h4 : Measurable fun u => Ψ u (updateFinset W₀ (A ∪ H)ᶜ y) := hΨm.comp measurable_prodMk_right
    have h5 : Measurable fun u => h u (updateFinset W₀ (A ∪ H)ᶜ y) := hhm.comp measurable_prodMk_right
    rw [seex_resample ν A h4, ← lintegral_const_mul _ h5]
    exact lintegral_congr fun u => hK u _

end Marginal

end PCMMassGap
