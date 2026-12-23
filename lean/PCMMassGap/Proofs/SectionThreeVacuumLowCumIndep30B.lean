-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExp30B
public import PCMMassGap.Proofs.SectionThreeVacuumLoc30B
public import PCMMassGap.Proofs.SectionThreeVacuumSpinLaw30B
public import PCMMassGap.Proofs.SectionThreeVacuumLowCumOrder30B
import Mathlib

/-!
# Section 3, the vacuum part: vertices with disjoint supports are independent

* `vacl_field_local`: a vertex reads the field near its anchor only.
* `vacl_indep`: families of vertices with disjoint supports are independent under the law of the window covariance.
* `vacl_torus_order`: on a torus the marked connected sums of the vertices, multiplied by `lam`, are minus the connected
  expectations over the ball, up to `C lam^5`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical Filter

set_option linter.unusedSectionVars false

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : VacData M σ}

/-- What the independence of the vertices uses. -/
structure VaclNums (𝒟 : VacData M σ) (ch : LieChart M 𝒟.T) : Prop where
  sc : exa_Scales (𝒟.gas ch)
  inv : 𝒟.lists.IsInvariant 𝒟.T
  wt : ∀ (g : Fin 8) (p : Fin 𝒟.L × Fin 𝒟.L), 𝒟.spec.b_wt (vac_blk g p) = 𝒟.spec.b_wt p
  R_le : 𝒟.R ≤ 2 * 𝒟.R'
  psd : ∀ (m : ℕ) [NeZero m], (Matrix.of fun p p' : TorusSite (m * 𝒟.L) × Fin M.dim =>
    if p.2 = p'.2 then 𝒟.model.cov m p.1 p'.1 else 0).PosSemidef

section Local

variable {ch : LieChart M 𝒟.T} (hN : VaclNums 𝒟 ch) {m : ℕ} [NeZero m] (hm : 2 ^ 12 * (𝒟.R' + 1) ≤ m)
include hN hm

/-- **A vertex reads the field near its anchor only.** -/
theorem vacl_field_local (V : TorusConfig M m) (i : StepModel.VacIdx m 𝒟.L)
    {Z Z' : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)}
    (h : ∀ x, torusSiteDist m (StepModel.vacAnchor m i) (blockOfFine m 𝒟.L x) ≤ 𝒟.R' / 4 → ∀ a, Z' (x, a) = Z (x, a)) :
    𝒟.cutV m V i Z' = 𝒟.cutV m V i Z := by
  have hR := hN.R_le
  have hper : 64 * (𝒟.gas ch).R ≤ m := by
    have h1 : (𝒟.gas ch).R = 𝒟.R := rfl
    rw [h1]; omega
  have he : exa_e (𝒟.gas ch) = 𝒟.R' / 60 := rfl
  let p₀ : Fin 𝒟.L × Fin 𝒟.L := (⟨0, NeZero.pos _⟩, ⟨0, NeZero.pos _⟩)
  have hsame : exa_Same (𝒟 := 𝒟.gas ch) (m := m) ((𝒟.gas ch).raw m (.vac i)) (𝒟.R' / 4) ∅ ∅ V V (fun _ => 1)
      (fun _ => 1) (fun _ => p₀) (fun _ => p₀) Z Z' :=
    ⟨fun _ _ _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun x ⟨b, hb, hd⟩ a => by
      have h1 : b = StepModel.vacAnchor m i := Finset.mem_singleton.mp hb
      exact h x (h1 ▸ hd) a⟩
  have h1 := exa_atom_local (𝒟 := 𝒟.gas ch) hN.sc hper hN.wt (VacData.gas_inv hN.inv) (VacData.gas_wind m)
    (τ := 𝒟.t') (.vac i) (Rad := 𝒟.R' / 4) (by rw [he]; omega) (Finset.Subset.refl _) hsame
    (exa_Sim.exa_tauAg le_rfl (exa_same_ag hN.sc hper hN.wt hsame).V)
  exact VacData.cutV_eq_of_letter
    ((VacData.gas_letter (ch := ch) m 𝒟.t' V _ _ Z' i).symm.trans (h1.trans (VacData.gas_letter m 𝒟.t' V _ _ Z i)))

/-- **Vertices with disjoint supports are independent.** -/
theorem vacl_indep (hmeas : ∀ (V : TorusConfig M m) (i : StepModel.VacIdx m 𝒟.L), Measurable (𝒟.cutV m V i))
    (V : TorusConfig M m) (A₁ A₂ : Finset (StepModel.VacIdx m 𝒟.L))
    (hdis : ∀ i ∈ A₁, ∀ j ∈ A₂, 𝒟.R' < torusSiteDist m (StepModel.vacAnchor m i) (StepModel.vacAnchor m j)) :
    IndepFun (fun Z (i : A₁) => 𝒟.cutV m V i Z) (fun Z (i : A₂) => 𝒟.cutV m V i Z) (𝒟.model.law m) := by
  let near : Finset (StepModel.VacIdx m 𝒟.L) → TorusSite (m * 𝒟.L) → Prop := fun A x =>
    ∃ i ∈ A, torusSiteDist m (StepModel.vacAnchor m i) (blockOfFine m 𝒟.L x) ≤ 𝒟.R' / 4
  let Idx : Finset (StepModel.VacIdx m 𝒟.L) → Type := fun A => {p : TorusSite (m * 𝒟.L) × Fin M.dim // near A p.1}
  have hF : ∀ A, Fintype (Idx A) := fun A => Subtype.fintype _
  let res : ∀ A, EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) → Idx A → ℝ := fun A Z p => Z p.1
  let ext : ∀ A, (Idx A → ℝ) → EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) := fun A w =>
    WithLp.toLp 2 fun p => if h : near A p.1 then w ⟨p, h⟩ else 0
  have hext : ∀ A, Measurable (ext A) := fun A => by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun p => ?_)
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  -- far blocks have no covariance
  have hcov : ∀ (k : Idx A₁) (l : Idx A₂), (Matrix.of fun p p' : TorusSite (m * 𝒟.L) × Fin M.dim =>
      if p.2 = p'.2 then 𝒟.model.cov m p.1 p'.1 else 0) k.1 l.1 = 0 := by
    rintro ⟨p, i, hi, hd⟩ ⟨p', j, hj, hd'⟩
    simp only [Matrix.of_apply]
    split_ifs
    swap
    · rfl
    by_contra hne
    have h1 : (𝒟.gas ch).winCov m ∅ p.1 p'.1 ≠ 0 := by
      rw [← GasData.model_cov (𝒟.gas ch) m p.1 p'.1]; exact hne
    have h2 := (exa_winCov_supp (𝒟.gas ch) m h1).1
    have h3 := exa_block_dist (m := m) (L := 𝒟.L) p.1 p'.1
    have h4 := hN.sc.step
    have h5 := hN.sc.budget
    have h6 := hN.sc.kr
    have hL : 0 < 𝒟.L := NeZero.pos _
    have h7 : torusSiteDist m (blockOfFine m 𝒟.L p.1) (blockOfFine m 𝒟.L p'.1) ≤ exa_e (𝒟.gas ch) := by
      refine Nat.le_of_mul_le_mul_right (h3.trans (le_trans ?_ h4)) hL
      change torusSiteDist (m * 𝒟.L) p.1 p'.1 ≤ kernelRange 𝒟.R at h2
      change kernelRange 𝒟.R ≤ 𝒟.R at h6
      change _ ≤ 40 * 𝒟.R + 2 * 𝒟.L
      omega
    have h8 := hdis i hi j hj
    have h9 := torusSiteDist_triangle m (StepModel.vacAnchor m i) (blockOfFine m 𝒟.L p.1) (StepModel.vacAnchor m j)
    have h10 := torusSiteDist_triangle m (blockOfFine m 𝒟.L p.1) (blockOfFine m 𝒟.L p'.1) (StepModel.vacAnchor m j)
    rw [torusSiteDist_symm m (blockOfFine m 𝒟.L p'.1)] at h10
    change 60 * exa_e (𝒟.gas ch) ≤ 𝒟.R' at h5
    omega
  have hI : IndepFun (res A₁) (res A₂) (𝒟.model.law m) :=
    exa_gauss_indep (hN.psd m) (f := fun p : Idx A₁ => p.1) (g := fun p : Idx A₂ => p.1) hcov
  have hread : ∀ (A : Finset (StepModel.VacIdx m 𝒟.L)) (i : A) Z, 𝒟.cutV m V i (ext A (res A Z)) = 𝒟.cutV m V i Z :=
    fun A i Z => vacl_field_local hN hm V i.1 fun x hx a => by
      have h1 : near A x := ⟨i.1, i.2, hx⟩
      change (if h : near A (x, a).1 then res A Z ⟨(x, a), h⟩ else 0) = _
      rw [dite_eq_left h1]
  have hG : ∀ A : Finset (StepModel.VacIdx m 𝒟.L), Measurable fun (w : Idx A → ℝ) (i : A) => 𝒟.cutV m V i (ext A w) :=
    fun A => measurable_pi_iff.mpr fun i => (hmeas V i).comp (hext A)
  have h1 := hI.comp (hG A₁) (hG A₂)
  have h2 : ∀ A : Finset (StepModel.VacIdx m 𝒟.L), (fun (w : Idx A → ℝ) (i : A) => 𝒟.cutV m V i (ext A w)) ∘ res A =
      fun Z (i : A) => 𝒟.cutV m V i Z := fun A => by
    funext Z i; exact hread A i Z
  rwa [h2, h2] at h1

end Local

/-- The vertices with a given anchor, for a fixed configuration. -/
noncomputable def vaclAt (𝒟 : VacData M σ) (m : ℕ) [NeZero m] (V : TorusConfig M m) (O : TorusSite m)
    (Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)) : ℝ :=
  ∑ i : StepModel.VacIdx m 𝒟.L, if StepModel.vacAnchor m i = O then 𝒟.cutV m V i Z else 0

/-- **Marked connected sums of the vertices on a torus.** -/
theorem vacl_torus_order (G_kp : KoteckyPreissFacts) {ch : LieChart M 𝒟.T} (hN : VaclNums 𝒟 ch) (hF : 𝒟.LetterFacts)
    {m : ℕ} [NeZero m] (hm : 2 ^ 12 * (𝒟.R' + 1) ≤ m) (V : TorusConfig M m) (o : TorusSite m)
    {N : Finset (TorusSite m)} (hball : ∀ O, torusSiteDist m o O ≤ 6 * 𝒟.R' → O ∈ N) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ δ →
      |∑ Y : Finset (TorusSite m), markLow (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') (𝒟.model.law m)
          (fun i Z => lam * 𝒟.cutV m V i Z) (fun i => StepModel.vacAnchor m i = o) Y +
        ∑ n ∈ Finset.range 4, lam ^ (n + 1) * ((-1) ^ n / ((n + 1).factorial : ℝ) *
          ∑ O ∈ Fintype.piFinset fun _ : Fin n => N,
            cexp (𝒟.model.law m) (Fin.cons (vaclAt 𝒟 m V o) fun t => vaclAt 𝒟 m V (O t)))| ≤ C * lam ^ 5 := by
  have hprob : IsProbabilityMeasure (𝒟.model.law m) := by unfold StepModel.law; infer_instance
  have hmeas : ∀ (V : TorusConfig M m) (i : StepModel.VacIdx m 𝒟.L), Measurable (𝒟.cutV m V i) := fun V i =>
    VacData.cutV_meas hF m V i
  have hb := hF.bdd m V
  have hdist : ∀ (A₁ A₂ : Finset (StepModel.VacIdx m 𝒟.L)),
      Disjoint (A₁.biUnion (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R'))
        (A₂.biUnion (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R')) → ∀ i ∈ A₁, ∀ j ∈ A₂,
        𝒟.R' < torusSiteDist m (StepModel.vacAnchor m i) (StepModel.vacAnchor m j) := by
    intro A₁ A₂ h i hi j hj
    by_contra hd
    exact Finset.disjoint_left.mp h (Finset.mem_biUnion.mpr ⟨i, hi, mem_letterSupp.mpr (not_lt.mp hd)⟩)
      (Finset.mem_biUnion.mpr ⟨j, hj, anchor_mem_supp j⟩)
  have hmul : ∀ (u : StepModel.VacIdx m 𝒟.L → ℝ) (A₁ A₂ : Finset (StepModel.VacIdx m 𝒟.L)),
      Disjoint (A₁.biUnion (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R'))
        (A₂.biUnion (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R')) →
      famMean (𝒟.model.law m) (𝒟.cutV m V) u (A₁ ∪ A₂) =
        famMean (𝒟.model.law m) (𝒟.cutV m V) u A₁ * famMean (𝒟.model.law m) (𝒟.cutV m V) u A₂ := by
    intro u A₁ A₂ h
    have hA : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      exact Finset.disjoint_left.mp h (Finset.mem_biUnion.mpr ⟨i, hi, anchor_mem_supp i⟩)
        (Finset.mem_biUnion.mpr ⟨i, hi', anchor_mem_supp i⟩)
    have hI := vacl_indep hN hm hmeas V A₁ A₂ (hdist A₁ A₂ h)
    let g : ∀ A : Finset (StepModel.VacIdx m 𝒟.L), (A → ℝ) → ℝ := fun A w => ∏ i : A, (Real.exp (-(u i * w i)) - 1)
    have hg : ∀ A, Measurable (g A) := fun A => Finset.measurable_prod _ fun i _ =>
      ((measurable_pi_apply i).const_mul _).neg.exp.sub_const 1
    have hgA : ∀ (A : Finset (StepModel.VacIdx m 𝒟.L)) Z, ∏ i ∈ A, (Real.exp (-(u i * 𝒟.cutV m V i Z)) - 1) =
        g A fun i => 𝒟.cutV m V i Z := fun A Z =>
      (Finset.prod_coe_sort A fun i => Real.exp (-(u i * 𝒟.cutV m V i Z)) - 1).symm
    have h1 := hI.comp (hg A₁) (hg A₂)
    have h2 := h1.integral_fun_mul_eq_mul_integral
      ((hg A₁).comp (measurable_pi_iff.mpr fun i => hmeas V i)).aestronglyMeasurable
      ((hg A₂).comp (measurable_pi_iff.mpr fun i => hmeas V i)).aestronglyMeasurable
    unfold famMean
    simp only [Finset.prod_union hA, hgA]
    exact h2
  obtain ⟨C, δ, hδ, h⟩ := vacl_order (supp := StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') (μ := 𝒟.model.law m) G_kp
    (hmeas V) hb (fun i => ⟨_, anchor_mem_supp i⟩) hmul fun i => StepModel.vacAnchor m i = o
  refine ⟨C, δ, hδ, fun lam hl hl' => ?_⟩
  have h1 := h lam hl hl'
  -- the sum over all vertices, anchor by anchor
  have hfm : ∀ O, Measurable (vaclAt 𝒟 m V O) := fun O => Finset.measurable_fun_sum _ fun i _ => by
    split_ifs
    · exact hmeas V i
    · exact measurable_const
  have hfb : ∀ O, ∃ B : ℝ, ∀ Z, |vaclAt 𝒟 m V O Z| ≤ B := fun O => by
    choose b hb using hb
    refine ⟨∑ i, |b i|, fun Z => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)⟩
    split_ifs
    · exact (hb i Z).trans (le_abs_self _)
    · rw [abs_zero]; exact abs_nonneg _
  have hW : (fun Z => ∑ i, 𝒟.cutV m V i Z) = fun Z => ∑ O, vaclAt 𝒟 m V O Z := by
    funext Z
    unfold vaclAt
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  have hfar : ∀ n ≤ 3, cexp (𝒟.model.law m) (Fin.cons (vaclAt 𝒟 m V o) fun _ : Fin n => fun Z => ∑ i, 𝒟.cutV m V i Z) =
      ∑ O ∈ Fintype.piFinset fun _ : Fin n => N,
        cexp (𝒟.model.law m) (Fin.cons (vaclAt 𝒟 m V o) fun t => vaclAt 𝒟 m V (O t)) := by
    intro n hn
    rw [hW, vacl_cexp_sum hfm hfb o n]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun O _ hO => ?_
    rw [Fintype.mem_piFinset] at hO
    push Not at hO
    obtain ⟨t₀, ht₀⟩ := hO
    have hd : 3 * (2 * 𝒟.R') < torusSiteDist m o (O t₀) := by
      by_contra hd
      exact ht₀ (hball _ (by omega))
    refine vacl_cexp_far (d := torusSiteDist m) (ρ := 2 * 𝒟.R') hfm (fun a => torusSiteDist_self m a)
      (torusSiteDist_triangle m) (fun U W hUW => ?_) hn hd
    let A : Finset (TorusSite m) → Finset (StepModel.VacIdx m 𝒟.L) := fun U =>
      Finset.univ.filter fun i => StepModel.vacAnchor m i ∈ U
    have hI := vacl_indep hN hm hmeas V (A U) (A W) fun i hi j hj => by
      have h2 := hUW _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
      omega
    let G : ∀ U : Finset (TorusSite m), (A U → ℝ) → U → ℝ := fun U w a =>
      ∑ i : A U, if StepModel.vacAnchor m i.1 = a.1 then w i else 0
    have hG : ∀ U, Measurable (G U) := fun U => measurable_pi_iff.mpr fun a =>
      Finset.measurable_fun_sum _ fun i _ => by
        split_ifs
        · exact measurable_pi_apply i
        · exact measurable_const
    have hGU : ∀ (U : Finset (TorusSite m)), (G U) ∘ (fun Z (i : A U) => 𝒟.cutV m V i Z) =
        fun Z (a : U) => vaclAt 𝒟 m V a Z := fun U => by
      funext Z a
      simp only [Function.comp, G, vaclAt]
      rw [Finset.sum_coe_sort (A U) fun i => if StepModel.vacAnchor m i = a.1 then 𝒟.cutV m V i Z else 0]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      refine ite_eq_right fun h3 => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [h3]; exact a.2
    have h2 := hI.comp (hG U) (hG W)
    rwa [hGU, hGU] at h2
  refine le_trans (le_of_eq (congrArg abs (congrArg₂ (fun x y : ℝ => x + y) rfl ?_))) h1
  refine Finset.sum_congr rfl fun n hn => ?_
  have h2 := hfar n (by have := Finset.mem_range.mp hn; omega)
  have h3 : (fun Z => ∑ i, @ite ℝ (StepModel.vacAnchor m i = o) (Classical.propDecidable _) (𝒟.cutV m V i Z) 0) =
      vaclAt 𝒟 m V o := by
    funext Z
    unfold vaclAt
    exact Finset.sum_congr rfl fun i _ => by by_cases h4 : StepModel.vacAnchor m i = o <;> simp [h4]
  rw [← h2, h3]; ring

end PCMMassGap
