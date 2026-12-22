-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorExp30B
public import PCMMassGap.Proofs.SectionThreeGasSectorAtoms30B
public import PCMMassGap.Proofs.SectionThreeGasSectorMoeb30B
import Mathlib

/-!
# Sector identity: the pointwise identity

`[SharpO4, (5.19), Section 5.3, Appendix C.1-C.4]`. At fixed output spins, frozen spins, tags and field the prepared
integrand is the original one. If one default vanishes, both sides vanish. If not, every cutoff, gate and attached
profile is `1`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- A product of exponentials of negative terms, some of which are switched off. -/
lemma sec_prod_exp_neg {ι : Type*} [Fintype ι] (p : ι → Prop) (F G : ι → ℝ)
    (hG : ∀ i, G i = if p i then 1 else Real.exp (-F i)) :
    ∏ i, G i = Real.exp (-∑ i, if p i then 0 else F i) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hG]
  split_ifs <;> simp

/-- The quadratic letters add up. -/
lemma sec_quad_sum (Pt : Finset (Seed m 𝒟.L)) (Z : Field M m 𝒟.L) :
    ∑ J, 𝒟.quadAt m Pt Z J =
      1 / 2 * ∑ x, ∑ y, 𝒟.ratioMat m Pt Finset.univ x y * ∑ a, Z (x, a) * Z (y, a) := by
  unfold quadAt
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, sec_moeb_sum fun I => 𝒟.ratioMat m Pt I x y]

/-- The determinant letters add up. -/
lemma sec_det_sum (Pt : Finset (Seed m 𝒟.L)) :
    ∑ J, 𝒟.detAt m Pt J = (M.dim : ℝ) / 2 * (𝒟.detRest m Pt Finset.univ - 𝒟.detRest m ∅ Finset.univ) := by
  unfold detAt
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sec_moeb_sum, sec_moeb_sum]

/-- On a full sector a covering label has its original weight. -/
lemma sec_cov_val (h : 𝒟.SecOK) {Pt : Finset (Seed m 𝒟.L)} {V : TorusConfig M m} {u : TorusConfig M (m * 𝒟.L)}
    {tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L} {Z : Field M m 𝒟.L} (hξ : 𝒟.SecSmall m Pt (𝒟.ang m Pt V u Z))
    {α : Atom m 𝒟.L} (hα : α.IsCov) :
    𝒟.atomVal m 𝒟.t' Pt V u tag Z α = 𝒟.secCov m (𝒟.spins m Pt V u Z) α := by
  cases α with
  | covB x X D s g =>
    change 𝒟.attach m Pt (𝒟.ang m Pt V u Z) _ * _ = _
    rw [sec_attach_one h hξ, one_mul]; rfl
  | covW X D =>
    change 𝒟.attach m Pt (𝒟.ang m Pt V u Z) _ * _ = _
    rw [sec_attach_one h hξ, one_mul]; rfl
  | _ => exact absurd hα not_false

/-- The cutoff of a free row. -/
lemma sec_row_cut (h : 𝒟.SecOK) {Pt : Finset (Seed m 𝒟.L)} {ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ}
    (hξ : 𝒟.SecSmall m Pt ξ) {r : ℝ} (hr : 3 ≤ r) {i : Row m 𝒟.L} (hi : ¬𝒟.near m Pt r (rowCell i)) :
    𝒟.cutOn m (𝒟.blockBall m (StepModel.vacAnchor m (.inl i)) (2 * 𝒟.R)) ξ = 1 := by
  rcases i with f | o
  · exact sec_blockBall_one h hξ fun hn => hi (sec_near_mono hr hn)
  · refine sec_blockBall_one h hξ (y := blockCorner m 𝒟.L (coarseTurn m o.1 o.2)) fun hn => hi (sec_near_mono hr ?_)
    obtain ⟨s, hs, y, hy, z, hz, hd⟩ := hn
    rw [Finset.mem_singleton] at hy
    exact ⟨s, hs, y, hy ▸ corner_mem_blockSites _, z, hz, hd⟩

/-- The cutoff of a free coarse row. -/
lemma sec_coarse_cut (h : 𝒟.SecOK) {Pt : Finset (Seed m 𝒟.L)} {ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ}
    (hξ : 𝒟.SecSmall m Pt ξ) {Y : TorusSite m} (hY : ¬𝒟.near m Pt 5 (blockSites m 𝒟.L Y)) :
    𝒟.cutOn m (𝒟.blockBall m Y (2 * 𝒟.R)) ξ = 1 := by
  have hc : ¬𝒟.near m Pt 3 {blockCorner m 𝒟.L Y} := by
    rintro ⟨s, hs, y, hy, z, hz, hd⟩
    rw [Finset.mem_singleton] at hy
    exact hY (sec_near_mono (r := 3) (by norm_num) ⟨s, hs, y, hy ▸ corner_mem_blockSites _, z, hz, hd⟩)
  have h1 := sec_blockBall_one h hξ hc
  rwa [blockOf_corner] at h1

/-- One plus a letter. -/
noncomputable def secOne (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : Field M m 𝒟.L)
    (α : Atom m 𝒟.L) : ℝ :=
  if 𝒟.SecLetter m Pt α then 1 + 𝒟.atomVal m 𝒟.t' Pt V u tag Z α else 1

section Letters

variable {Pt : Finset (Seed m 𝒟.L)} {V : TorusConfig M m} {u : TorusConfig M (m * 𝒟.L)}
  {tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L} {Z : Field M m 𝒟.L}

lemma secOne_free {α : Atom m 𝒟.L} (h1 : ¬α.IsCov) (h2 : ∀ s, α ≠ .seed s) (h3 : 𝒟.Free m Pt α) :
    𝒟.secOne m Pt V u tag Z α = 1 + 𝒟.atomVal m 𝒟.t' Pt V u tag Z α := ite_eq_left ⟨h1, h2, h3⟩

lemma secOne_not {α : Atom m 𝒟.L} (h3 : ¬𝒟.Free m Pt α) : 𝒟.secOne m Pt V u tag Z α = 1 :=
  ite_eq_right fun hc => h3 hc.2.2

lemma secOne_cov {α : Atom m 𝒟.L} (h1 : α.IsCov) : 𝒟.secOne m Pt V u tag Z α = 1 :=
  ite_eq_right fun hc => hc.1 h1

lemma secOne_seed (s : Seed m 𝒟.L) : 𝒟.secOne m Pt V u tag Z (.seed s) = 1 :=
  ite_eq_right fun hc => hc.2.1 s rfl

/-- A letter `exp (-χ v) - 1` with cutoff `1`. -/
lemma sec_letter_exp {χ v : ℝ} (hχ : χ = 1) : 1 + (Real.exp (-(χ * v)) - 1) = Real.exp (-v) := by
  rw [hχ, one_mul]; ring

/-- A letter with an attached profile that is `1`. -/
lemma sec_letter_att {χ v : ℝ} (hχ : χ = 1) : 1 + χ * (Real.exp v - 1) = Real.exp v := by
  rw [hχ]; ring

/-- The product of all letters: defaults, charts and the rest. -/
lemma sec_letters_split :
    ∏ α ∈ 𝒟.secLetters m Pt, (1 + 𝒟.atomVal m 𝒟.t' Pt V u tag Z α) =
      𝒟.secLetDef m Pt V (𝒟.spins m Pt V u Z) *
      (∏ x, if x ∈ 𝒟.hole m Pt then 1 else StepModel.angleCut (𝒟.chart.r₀ / 2) (𝒟.ang m Pt V u Z x)) *
      ((∏ i, 𝒟.secOne m Pt V u tag Z (.vac i)) * (∏ E, 𝒟.secOne m Pt V u tag Z (.defect E)) *
        (∏ f, ∏ J, ∏ b, 𝒟.secOne m Pt V u tag Z (.inTail f J b)) *
        (∏ E, ∏ J, ∏ b, 𝒟.secOne m Pt V u tag Z (.outTail E J b)) *
        (∏ x, 𝒟.secOne m Pt V u tag Z (.theta x)) * (∏ x, ∏ X, ∏ s, 𝒟.secOne m Pt V u tag Z (.oldB x X s)) *
        (∏ x, ∏ X, 𝒟.secOne m Pt V u tag Z (.oldW x X)) * (∏ x, 𝒟.secOne m Pt V u tag Z (.lin x)) *
        (∏ J, 𝒟.secOne m Pt V u tag Z (.quad J)) * ∏ J, 𝒟.secOne m Pt V u tag Z (.det J)) := by
  have h1 : ∏ α ∈ 𝒟.secLetters m Pt, (1 + 𝒟.atomVal m 𝒟.t' Pt V u tag Z α) =
      ∏ α, 𝒟.secOne m Pt V u tag Z α := by
    unfold secLetters
    rw [Finset.prod_filter]
    exact Finset.prod_congr rfl fun α _ => rfl
  have hedge : ∏ e, 𝒟.secOne m Pt V u tag Z (.edge e) =
      ∏ e, if 𝒟.near m Pt 14 (seedSites m 𝒟.L (.inl e)) then 1 else
        edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) (𝒟.spins m Pt V u Z) e) := by
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases hn : 𝒟.near m Pt 14 (seedSites m 𝒟.L (.inl e))
    · rw [ite_eq_left hn, secOne_not (α := .edge e) (fun hf => hf hn)]
    · rw [ite_eq_right hn, secOne_free (α := .edge e) (fun hc => hc) (fun s hs => by cases hs) hn]
      exact add_sub_cancel _ _
  have hnoise : ∏ Y, 𝒟.secOne m Pt V u tag Z (.noise Y) =
      ∏ Y, if 𝒟.near m Pt 14 (blockSites m 𝒟.L Y) then 1 else 𝒟.freeNoise m V (𝒟.spins m Pt V u Z) Y := by
    refine Finset.prod_congr rfl fun Y _ => ?_
    by_cases hn : 𝒟.near m Pt 14 (blockSites m 𝒟.L Y)
    · rw [ite_eq_left hn, secOne_not (α := .noise Y) (fun hf => hf hn)]
    · rw [ite_eq_right hn, secOne_free (α := .noise Y) (fun hc => hc) (fun s hs => by cases hs) hn]
      exact add_sub_cancel _ _
  have hchart : ∏ x, 𝒟.secOne m Pt V u tag Z (.chart x) =
      ∏ x, if x ∈ 𝒟.hole m Pt then 1 else StepModel.angleCut (𝒟.chart.r₀ / 2) (𝒟.ang m Pt V u Z x) := by
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases hn : x ∈ 𝒟.hole m Pt
    · rw [ite_eq_left hn, secOne_not (α := .chart x) (fun hf => hf hn)]
    · rw [ite_eq_right hn, secOne_free (α := .chart x) (fun hc => hc) (fun s hs => by cases hs) hn]
      exact add_sub_cancel _ _
  rw [h1, sec_prod_atoms, hedge, hnoise, hchart]
  have hB : ∏ x, ∏ X, ∏ D, ∏ s, ∏ g, 𝒟.secOne m Pt V u tag Z (.covB x X D s g) = 1 := by
    simp only [secOne_cov (α := .covB _ _ _ _ _) trivial, Finset.prod_const_one]
  have hW : ∏ X, ∏ D, 𝒟.secOne m Pt V u tag Z (.covW X D) = 1 := by
    simp only [secOne_cov (α := .covW _ _) trivial, Finset.prod_const_one]
  have hS : ∏ s, 𝒟.secOne m Pt V u tag Z (.seed s) = 1 := Finset.prod_eq_one fun s _ => secOne_seed s
  rw [hB, hW, hS]
  unfold secLetDef
  ring

variable (h : 𝒟.SecOK) (hg : 𝒟.SecGood m Pt V tag (𝒟.spins m Pt V u Z))
  (hξ : 𝒟.SecSmall m Pt (𝒟.ang m Pt V u Z))

include h hξ

/-- The smooth letters of a full sector. -/
lemma sec_vac_letters (hg : 𝒟.SecGood m Pt V tag (𝒟.spins m Pt V u Z))
    (hball : ∀ x ∉ 𝒟.hole m Pt, 𝒟.ang m Pt V u Z x ∈ Metric.ball (0 : Fin M.dim → ℝ) 𝒟.chart.r₀) :
    ∏ i, 𝒟.secOne m Pt V u tag Z (.vac i) =
      Real.exp (-∑ i : Row m 𝒟.L, if 𝒟.near m Pt 5 (rowCell i) then 0 else
        𝒟.vertexAt m V (𝒟.mean m Pt V u) (𝒟.ang m Pt V u Z) (𝒟.spins m Pt V u Z) (.inl i)) *
      Real.exp (-∑ E : CoarseRow m, if 𝒟.near m Pt 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2)) then 0 else
        𝒟.vertexAt m V (𝒟.mean m Pt V u) (𝒟.ang m Pt V u Z) (𝒟.spins m Pt V u Z) (.inr (.inl E))) *
      Real.exp (-∑ i : Row m 𝒟.L, if 𝒟.near m Pt 8 (rowCell i) then 0 else
        𝒟.vertexAt m V (𝒟.mean m Pt V u) (𝒟.ang m Pt V u Z) (𝒟.spins m Pt V u Z) (.inr (.inr (.inl i)))) *
      Real.exp (-∑ x, if 𝒟.near m Pt 14 {x} then 0 else 𝒟.secList m (𝒟.spins m Pt V u Z) x) *
      ∏ x, if x ∈ 𝒟.hole m Pt then 1 else 𝒟.secHaar (𝒟.ang m Pt V u Z x) := by
  have hcov : ∀ i, ¬(Atom.vac i : Atom m 𝒟.L).IsCov := fun i hc => hc
  have hseed : ∀ i s, (Atom.vac i : Atom m 𝒟.L) ≠ .seed s := fun i s hs => by cases hs
  rw [sec_prod_vac]
  have h1 := sec_prod_exp_neg (fun i : Row m 𝒟.L => 𝒟.near m Pt 5 (rowCell i))
    (fun i => 𝒟.vertexAt m V (𝒟.mean m Pt V u) (𝒟.ang m Pt V u Z) (𝒟.spins m Pt V u Z) (.inl i))
    (fun i => 𝒟.secOne m Pt V u tag Z (.vac (.inl i))) fun i => by
      by_cases hn : 𝒟.near m Pt 5 (rowCell i)
      · rw [ite_eq_left hn, secOne_not (α := .vac (.inl i)) (fun hf => hf hn)]
      · rw [ite_eq_right hn, secOne_free (α := .vac (.inl i)) (hcov _) (hseed _) hn]
        exact sec_letter_exp (sec_row_cut h hξ (by norm_num) hn)
  have h2 := sec_prod_exp_neg
    (fun E : CoarseRow m => 𝒟.near m Pt 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2)))
    (fun E => 𝒟.vertexAt m V (𝒟.mean m Pt V u) (𝒟.ang m Pt V u Z) (𝒟.spins m Pt V u Z) (.inr (.inl E)))
    (fun E => 𝒟.secOne m Pt V u tag Z (.vac (.inr (.inl E)))) fun E => by
      by_cases hn : 𝒟.near m Pt 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2))
      · rw [ite_eq_left hn, secOne_not (α := .vac (.inr (.inl E))) (fun hf => hf hn)]
      · rw [ite_eq_right hn, secOne_free (α := .vac (.inr (.inl E))) (hcov _) (hseed _) hn]
        refine sec_letter_exp ?_
        have h3 : StepModel.vacAnchor m (.inr (.inl E) : StepModel.VacIdx m 𝒟.L) = coarseTurn m E.1 E.2.2 :=
          blockOf_corner _
        rw [h3]
        exact sec_coarse_cut h hξ hn
  have h3 := sec_prod_exp_neg (fun i : Row m 𝒟.L => 𝒟.near m Pt 8 (rowCell i))
    (fun i => 𝒟.vertexAt m V (𝒟.mean m Pt V u) (𝒟.ang m Pt V u Z) (𝒟.spins m Pt V u Z) (.inr (.inr (.inl i))))
    (fun i => 𝒟.secOne m Pt V u tag Z (.vac (.inr (.inr (.inl i))))) fun i => by
      by_cases hn : 𝒟.near m Pt 8 (rowCell i)
      · rw [ite_eq_left hn, secOne_not (α := .vac (.inr (.inr (.inl i)))) (fun hf => hf hn)]
      · rw [ite_eq_right hn, secOne_free (α := .vac (.inr (.inr (.inl i)))) (hcov _) (hseed _) hn]
        refine sec_letter_exp ?_
        have h4 : StepModel.vacAnchor m (.inr (.inr (.inl i)) : StepModel.VacIdx m 𝒟.L) =
            StepModel.vacAnchor m (.inl i) := by rcases i with f | o <;> rfl
        rw [h4]
        exact sec_row_cut h hξ (by norm_num) hn
  have h4 := sec_prod_exp_neg (fun x : TorusSite (m * 𝒟.L) => 𝒟.near m Pt 14 {x})
    (fun x => 𝒟.secList m (𝒟.spins m Pt V u Z) x)
    (fun x => 𝒟.secOne m Pt V u tag Z (.vac (.inr (.inr (.inr (.inl x)))))) fun x => by
      by_cases hn : 𝒟.near m Pt 14 {x}
      · rw [ite_eq_left hn, secOne_not (α := .vac (.inr (.inr (.inr (.inl x))))) (fun hf => hf hn)]
      · rw [ite_eq_right hn, secOne_free (α := .vac (.inr (.inr (.inr (.inl x))))) (hcov _) (hseed _) hn,
          ← sec_list_vertex (V := V) h hg.edge (𝒟.mean m Pt V u) (𝒟.ang m Pt V u Z) hn]
        exact sec_letter_exp (sec_blockBall_one h hξ (y := x) fun hc => hn (sec_near_mono (by norm_num) hc))
  have h5 : ∏ x, 𝒟.secOne m Pt V u tag Z (.vac (.inr (.inr (.inr (.inr x))))) =
      ∏ x, if x ∈ 𝒟.hole m Pt then 1 else 𝒟.secHaar (𝒟.ang m Pt V u Z x) := by
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases hn : x ∈ 𝒟.hole m Pt
    · rw [ite_eq_left hn, secOne_not (α := .vac (.inr (.inr (.inr (.inr x))))) (fun hf => hf hn)]
    · rw [ite_eq_right hn, secOne_free (α := .vac (.inr (.inr (.inr (.inr x))))) (hcov _) (hseed _) hn]
      refine (sec_letter_exp (sec_blockBall_one h hξ (y := x) (sec_not_hole hn))).trans ?_
      have hpos : 0 < 𝒟.secHaar (𝒟.ang m Pt V u Z x) := 𝒟.chart.det_pos _ (hball x hn)
      change Real.exp (-(-Real.log (𝒟.secHaar (𝒟.ang m Pt V u Z x)))) = _
      rw [neg_neg, Real.exp_log hpos]
  rw [h1, h2, h3, h4, h5]
  ring

/-- The defects of a full sector. -/
lemma sec_defect_letters : ∏ E, 𝒟.secOne m Pt V u tag Z (.defect E) =
    Real.exp (-∑ E : CoarseRow m, if 𝒟.near m Pt 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2)) then 0 else
      𝒟.defectAt m 𝒟.t' V (𝒟.spins m Pt V u Z) tag E) :=
  sec_prod_exp_neg (fun E : CoarseRow m => 𝒟.near m Pt 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2)))
    (fun E => 𝒟.defectAt m 𝒟.t' V (𝒟.spins m Pt V u Z) tag E) _ fun E => by
      by_cases hn : 𝒟.near m Pt 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2))
      · rw [ite_eq_left hn, secOne_not (α := .defect E) (fun hf => hf hn)]
      · rw [ite_eq_right hn, secOne_free (α := .defect E) (fun hc => hc) (fun s hs => by cases hs) hn]
        exact sec_letter_exp (sec_coarse_cut h hξ hn)

/-- All other letters of a full sector. -/
lemma sec_other_letters (hg : 𝒟.SecGood m Pt V tag (𝒟.spins m Pt V u Z)) :
    (∏ f, ∏ J, ∏ b, 𝒟.secOne m Pt V u tag Z (.inTail f J b)) =
      Real.exp (-∑ f, ∑ J, ∑ b, 𝒟.secInTail m (𝒟.spins m Pt V u Z) f J b) ∧
    (∏ E, ∏ J, ∏ b, 𝒟.secOne m Pt V u tag Z (.outTail E J b)) =
      Real.exp (∑ E, ∑ J, ∑ b, 𝒟.outTailAt m 𝒟.t' V E J b) ∧
    (∏ x, 𝒟.secOne m Pt V u tag Z (.theta x)) = Real.exp (-∑ x, 𝒟.secTheta m (𝒟.spins m Pt V u Z) x) ∧
    (∏ x, ∏ X, ∏ s, 𝒟.secOne m Pt V u tag Z (.oldB x X s)) =
      Real.exp (-∑ x, ∑ X, ∑ s, 𝒟.secOldB m (𝒟.spins m Pt V u Z) x X s) ∧
    (∏ x, ∏ X, 𝒟.secOne m Pt V u tag Z (.oldW x X)) =
      Real.exp (-∑ x, ∑ X, 𝒟.secOldW m (𝒟.spins m Pt V u Z) x X) ∧
    (∏ x, 𝒟.secOne m Pt V u tag Z (.lin x)) = Real.exp (-∑ x, Real.sqrt 𝒟.b * ∑ a, Z (x, a) *
      if x ∈ 𝒟.hole m Pt then 0 else 𝒟.gradRow m (𝒟.statRow m Pt V u) x a) ∧
    (∏ J, 𝒟.secOne m Pt V u tag Z (.quad J)) = Real.exp (∑ J, 𝒟.quadAt m Pt Z J) ∧
    (∏ J, 𝒟.secOne m Pt V u tag Z (.det J)) = Real.exp (∑ J, 𝒟.detAt m Pt J) := by
  have hatt := sec_attach_one h hξ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun f _ => Finset.prod_congr rfl fun J _ => Finset.prod_congr rfl fun b _ => ?_
    rw [secOne_free (α := .inTail f J b) (fun hc => hc) (fun s hs => by cases hs) trivial, ← sec_inTail h hg.edge]
    exact sec_letter_att (hatt _)
  · simp_rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun E _ => Finset.prod_congr rfl fun J _ => Finset.prod_congr rfl fun b _ => ?_
    rw [secOne_free (α := .outTail E J b) (fun hc => hc) (fun s hs => by cases hs) trivial]
    exact add_sub_cancel _ _
  · simp_rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [secOne_free (α := .theta x) (fun hc => hc) (fun s hs => by cases hs) trivial]
    refine (sec_letter_att (hatt _)).trans ?_
    rw [sec_latGate h hg.edge]
    unfold secTheta
    split_ifs <;> simp
  · simp_rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun X _ => Finset.prod_congr rfl fun s _ => ?_
    rw [secOne_free (α := .oldB x X s) (fun hc => hc) (fun s hs => by cases hs) trivial]
    refine (sec_letter_att (hatt _)).trans ?_
    rw [sec_latGate h hg.edge]
    unfold secOldB
    by_cases h1 : IsShort (m * 𝒟.L) 𝒟.R s
    · by_cases h2 : GoodOn M 𝒟.t X.1 (anchoredCfg (𝒟.spins m Pt V u Z) x)
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, one_mul]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun hc => h2 hc.2), zero_mul]
    · rw [ite_eq_right h1, ite_eq_right (fun hc => h1 hc.1)]
  · simp_rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun X _ => ?_
    rw [secOne_free (α := .oldW x X) (fun hc => hc) (fun s hs => by cases hs) trivial]
    refine (sec_letter_att (hatt _)).trans ?_
    rw [sec_torGate h hg.edge]
    unfold secOldW
    split_ifs <;> simp
  · simp_rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [secOne_free (α := .lin x) (fun hc => hc) (fun s hs => by cases hs) trivial]
    exact add_sub_cancel _ _
  · simp_rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun J _ => ?_
    rw [secOne_free (α := .quad J) (fun hc => hc) (fun s hs => by cases hs) trivial]
    exact add_sub_cancel _ _
  · simp_rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun J _ => ?_
    rw [secOne_free (α := .det J) (fun hc => hc) (fun s hs => by cases hs) trivial]
    exact add_sub_cancel _ _

end Letters

/-- **The pointwise identity.** -/
theorem sec_point (h : 𝒟.SecOK) (w : 𝒟.SecWin m) (Pt : Finset (Seed m 𝒟.L)) (C : Finset (Atom m 𝒟.L))
    (hC : 𝒟.SecCovFam m C) (V : TorusConfig M m) (hout : 𝒟.secOut m Pt = badBonds M m 𝒟.t' V)
    (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : Field M m 𝒟.L) :
    𝒟.coreVal m 𝒟.t' Pt (covBonds C) V u tag Z * (∏ α ∈ C, 𝒟.atomVal m 𝒟.t' Pt V u tag Z α) *
        ∏ α ∈ 𝒟.secLetters m Pt, (1 + 𝒟.atomVal m 𝒟.t' Pt V u tag Z α) =
      (𝒟.secNorm ^ (𝒟.hole m Pt).card)⁻¹ *
        Real.exp ((M.dim : ℝ) / 2 * (Real.log (𝒟.exCov m Pt).det - Real.log (𝒟.exCov m ∅).det)) *
        (𝒟.secJac m Pt (𝒟.ang m Pt V u Z) * 𝒟.secDens m Pt C V tag (𝒟.spins m Pt V u Z) *
          Real.exp (1 / 2 * 𝒟.exQuad m Pt Z)) := by
  set ξ := 𝒟.ang m Pt V u Z with hξdef
  set q := 𝒟.spins m Pt V u Z with hqdef
  have hcore : 𝒟.coreVal m 𝒟.t' Pt (covBonds C) V u tag Z =
      𝒟.secCoreDef m Pt (covBonds C) V tag q *
        𝒟.attach m Pt ξ (Finset.univ.filter fun x => 𝒟.near m Pt 24 {x}) *
        (𝒟.secNorm ^ (𝒟.hole m Pt).card)⁻¹ *
        Real.exp ((M.dim : ℝ) / 2 * ∑ x, (𝒟.detLead m Pt x - 𝒟.detLead m ∅ x)) *
        Real.exp (-(𝒟.b * (𝒟.model.assignedRows m 𝒟.d0 𝒟.t 𝒟.t' 𝒟.R V q tag Pt -
            𝒟.model.selectedSquares m 𝒟.R V ξ Pt Pt) +
          𝒟.b / 2 * (∑ i : Row m 𝒟.L, if 𝒟.near m Pt 8 (rowCell i) then
            ∑ a, 𝒟.statRow m Pt V u i a ^ 2 else 0) +
          ∑ x : TorusSite (m * 𝒟.L), if 𝒟.near m Pt 14 {x} then 𝒟.secList m q x else 0)) := rfl
  have hdef := sec_defaults (Pt := Pt) (V := V) (tag := tag) h (covBonds C) q
  rw [hcore, sec_letters_split]
  rw [← hξdef, ← hqdef]
  by_cases hbad : 𝒟.secProf m Pt V tag q * (if 𝒟.SecTest m Pt (covBonds C) q then 1 else 0) = 0
  · -- a default or a test fails
    have h1 : 𝒟.secDens m Pt C V tag q = 0 := by unfold secDens; rw [hbad]; ring
    rw [h1]
    rw [hbad] at hdef
    linear_combination (𝒟.attach m Pt ξ (Finset.univ.filter fun x => 𝒟.near m Pt 24 {x}) *
        (𝒟.secNorm ^ (𝒟.hole m Pt).card)⁻¹ *
        Real.exp ((M.dim : ℝ) / 2 * ∑ x, (𝒟.detLead m Pt x - 𝒟.detLead m ∅ x)) *
        Real.exp (-(𝒟.b * (𝒟.model.assignedRows m 𝒟.d0 𝒟.t 𝒟.t' 𝒟.R V q tag Pt -
            𝒟.model.selectedSquares m 𝒟.R V ξ Pt Pt) +
          𝒟.b / 2 * (∑ i : Row m 𝒟.L, if 𝒟.near m Pt 8 (rowCell i) then
            ∑ a, 𝒟.statRow m Pt V u i a ^ 2 else 0) +
          ∑ x : TorusSite (m * 𝒟.L), if 𝒟.near m Pt 14 {x} then 𝒟.secList m q x else 0)) *
        (∏ α ∈ C, 𝒟.atomVal m 𝒟.t' Pt V u tag Z α) *
        ((∏ x, if x ∈ 𝒟.hole m Pt then 1 else StepModel.angleCut (𝒟.chart.r₀ / 2) (ξ x)) *
      ((∏ i, 𝒟.secOne m Pt V u tag Z (.vac i)) * (∏ E, 𝒟.secOne m Pt V u tag Z (.defect E)) *
        (∏ f, ∏ J, ∏ b, 𝒟.secOne m Pt V u tag Z (.inTail f J b)) *
        (∏ E, ∏ J, ∏ b, 𝒟.secOne m Pt V u tag Z (.outTail E J b)) *
        (∏ x, 𝒟.secOne m Pt V u tag Z (.theta x)) * (∏ x, ∏ X, ∏ s, 𝒟.secOne m Pt V u tag Z (.oldB x X s)) *
        (∏ x, ∏ X, 𝒟.secOne m Pt V u tag Z (.oldW x X)) * (∏ x, 𝒟.secOne m Pt V u tag Z (.lin x)) *
        (∏ J, 𝒟.secOne m Pt V u tag Z (.quad J)) * ∏ J, 𝒟.secOne m Pt V u tag Z (.det J)))) * hdef
  by_cases hchart : ∃ x ∉ 𝒟.hole m Pt, StepModel.angleCut (𝒟.chart.r₀ / 2) (ξ x) = 0
  · -- an exterior angle leaves the chart
    obtain ⟨x, hx, h0⟩ := hchart
    have h1 : (∏ x, if x ∈ 𝒟.hole m Pt then 1 else StepModel.angleCut (𝒟.chart.r₀ / 2) (ξ x)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) (by rw [ite_eq_right hx, h0])
    have h2 : 𝒟.secJac m Pt ξ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) (by rw [ite_eq_right hx, h0, zero_mul])
    rw [h1, h2]; ring
  · -- the full sector
    push Not at hchart
    have hprof := left_ne_zero_of_mul hbad
    have hg : 𝒟.SecGood m Pt V tag q := SecGood.of_prof h hout hprof
    have hξ : 𝒟.SecSmall m Pt ξ := sec_small h hg hchart
    have hball : ∀ x ∉ 𝒟.hole m Pt, ξ x ∈ Metric.ball (0 : Fin M.dim → ℝ) 𝒟.chart.r₀ :=
      fun x hx => sec_mem_ball (hchart x hx)
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := sec_other_letters (tag := tag) h hξ hg
    have hvac := sec_vac_letters (tag := tag) h hξ hg hball
    have hdefect := sec_defect_letters (tag := tag) (V := V) (u := u) (Z := Z) h hξ
    have hcov : ∏ α ∈ C, 𝒟.atomVal m 𝒟.t' Pt V u tag Z α = ∏ α ∈ C, 𝒟.secCov m q α :=
      Finset.prod_congr rfl fun α hα => sec_cov_val h hξ (hC.1 α hα)
    have hjac : 𝒟.secJac m Pt ξ =
        (∏ x, if x ∈ 𝒟.hole m Pt then 1 else StepModel.angleCut (𝒟.chart.r₀ / 2) (ξ x)) *
          ∏ x, if x ∈ 𝒟.hole m Pt then 1 else 𝒟.secHaar (ξ x) := by
      unfold secJac
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun x _ => by split_ifs <;> simp
    rw [hvac, hdefect, e1, e2, e3, e4, e5, e6, e7, e8, hcov, sec_attach_one h hξ, hjac]
    rw [← hξdef, ← hqdef]
    -- the exponents
    have hrows := sec_rows_exponent (tag := tag) h hg
    rw [← hξdef, ← hqdef] at hrows
    have hquad := w.quad Pt Z
    have hqs := sec_quad_sum (𝒟 := 𝒟) Pt Z
    have hds := sec_det_sum (𝒟 := 𝒟) Pt
    have hl1 := w.logdet Pt
    have hl2 := w.logdet ∅
    have hlists := sec_sum_split (fun x : TorusSite (m * 𝒟.L) => 𝒟.near m Pt 14 {x}) (𝒟.secList m q)
    have hexp : (M.dim : ℝ) / 2 * ∑ x, (𝒟.detLead m Pt x - 𝒟.detLead m ∅ x) +
        -(𝒟.b * (𝒟.model.assignedRows m 𝒟.d0 𝒟.t 𝒟.t' 𝒟.R V q tag Pt -
            𝒟.model.selectedSquares m 𝒟.R V ξ Pt Pt) +
          𝒟.b / 2 * (∑ i : Row m 𝒟.L, if 𝒟.near m Pt 8 (rowCell i) then
            ∑ a, 𝒟.statRow m Pt V u i a ^ 2 else 0) +
          ∑ x : TorusSite (m * 𝒟.L), if 𝒟.near m Pt 14 {x} then 𝒟.secList m q x else 0) +
        ((-∑ i : Row m 𝒟.L, if 𝒟.near m Pt 5 (rowCell i) then 0 else
            𝒟.vertexAt m V (𝒟.mean m Pt V u) ξ q (.inl i)) +
          (-∑ E : CoarseRow m, if 𝒟.near m Pt 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2)) then 0 else
            𝒟.vertexAt m V (𝒟.mean m Pt V u) ξ q (.inr (.inl E))) +
          (-∑ i : Row m 𝒟.L, if 𝒟.near m Pt 8 (rowCell i) then 0 else
            𝒟.vertexAt m V (𝒟.mean m Pt V u) ξ q (.inr (.inr (.inl i)))) +
          (-∑ x, if 𝒟.near m Pt 14 {x} then 0 else 𝒟.secList m q x) +
          (-∑ E : CoarseRow m, if 𝒟.near m Pt 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2)) then 0 else
            𝒟.defectAt m 𝒟.t' V q tag E) +
          (-∑ f, ∑ J, ∑ b, 𝒟.secInTail m q f J b) + (∑ E, ∑ J, ∑ b, 𝒟.outTailAt m 𝒟.t' V E J b) +
          (-∑ x, 𝒟.secTheta m q x) + (-∑ x, ∑ X, ∑ s, 𝒟.secOldB m q x X s) +
          (-∑ x, ∑ X, 𝒟.secOldW m q x X) +
          (-∑ x, Real.sqrt 𝒟.b * ∑ a, Z (x, a) *
            if x ∈ 𝒟.hole m Pt then 0 else 𝒟.gradRow m (𝒟.statRow m Pt V u) x a) +
          (∑ J, 𝒟.quadAt m Pt Z J) + ∑ J, 𝒟.detAt m Pt J) =
        (M.dim : ℝ) / 2 * (Real.log (𝒟.exCov m Pt).det - Real.log (𝒟.exCov m ∅).det) +
          (-(𝒟.secEnergy m V tag q + 𝒟.secReg m q) + 1 / 2 * 𝒟.exQuad m Pt Z) := by
      rw [hqs, hds, hquad, hl1, hl2, Finset.sum_sub_distrib]
      unfold secEnergy secReg
      rw [hrows, hlists]
      ring
    have hexp' := congrArg Real.exp hexp
    simp only [Real.exp_add] at hexp'
    unfold secDens
    rw [← hdef]
    linear_combination ((𝒟.secNorm ^ (𝒟.hole m Pt).card)⁻¹ * (∏ α ∈ C, 𝒟.secCov m q α) *
      (∏ x, if x ∈ 𝒟.hole m Pt then 1 else StepModel.angleCut (𝒟.chart.r₀ / 2) (ξ x)) *
      (∏ x, if x ∈ 𝒟.hole m Pt then 1 else 𝒟.secHaar (ξ x)) *
      (𝒟.secCoreDef m Pt (covBonds C) V tag q * 𝒟.secLetDef m Pt V q)) * hexp'

end GasData

end PCMMassGap
