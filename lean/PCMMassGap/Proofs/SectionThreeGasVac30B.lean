-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSplit30B
import Mathlib

/-!
# Section 3, the gas of one step: the smooth part, and tests of the definitions

* `phi_empty`: the empty family has weight one. All normalizations cancel for the empty pattern.
* `vacCut_eq_vacActivity`: without seeds the smooth letters, their supports, the mean, the spins and the law
  are those of `StepModel`, so `vacCut` is `vacActivity` of the short model.
* `atomVal_oldB_zero`, `atomVal_theta_zero`: without old errors the letters of old errors vanish.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

lemma hole_empty : 𝒟.hole m ∅ = ∅ := by
  unfold hole near
  simp

/-- Without seeds the window covariance is that of the short model. -/
lemma winCov_empty (x y : TorusSite (m * 𝒟.L)) : 𝒟.winCov m ∅ x y = windowCov 𝒟.fam 𝒟.h m 𝒟.R x y := by
  have key : ∀ Hole : Finset (TorusSite (m * 𝒟.L)), Hole = ∅ →
      𝒟.extend m Hole ((1 / 2 : ℝ) • (principalWindowInvMat
          (fun x y : {z // z ∈ holeExteriorSites m 𝒟.L Hole} => 𝒟.prec m x.1 y.1)
          (holeExtWindow m 𝒟.L Hole (kernelRange 𝒟.R : ℝ)) +
        (principalWindowInvMat (fun x y : {z // z ∈ holeExteriorSites m 𝒟.L Hole} => 𝒟.prec m x.1 y.1)
          (holeExtWindow m 𝒟.L Hole (kernelRange 𝒟.R : ℝ)))ᵀ)) x y = windowCov 𝒟.fam 𝒟.h m 𝒟.R x y := by
    rintro _ rfl
    have hx : ∀ z, z ∈ holeExteriorSites m 𝒟.L (∅ : Finset (TorusSite (m * 𝒟.L))) := fun z => by
      simp [holeExteriorSites]
    simp only [extend, Matrix.of_apply, hx, dite_true]
    rfl
  exact key _ (hole_empty 𝒟 m)

lemma model_cov (x y : TorusSite (m * 𝒟.L)) : 𝒟.model.cov m x y = 𝒟.winCov m ∅ x y := by
  rw [winCov_empty]
  unfold model shortModel
  simp only [NeZero.ne m, dite_false]

lemma holeAngle_empty (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) :
    𝒟.holeAngle m ∅ V u = 0 := by
  funext x a
  unfold holeAngle
  rw [hole_empty, ite_eq_right (Finset.notMem_empty x)]; rfl

lemma linRow_zero (i : Row m 𝒟.L) (a : Fin M.dim) : 𝒟.linRow m 0 i a = 0 := by
  rcases i with f | o
  · simp [linRow, StepModel.linF]
  · simp [linRow, StepModel.linO]

lemma gradRow_aff (V : TorusConfig M m) (x : TorusSite (m * 𝒟.L)) (a : Fin M.dim) :
    𝒟.gradRow m (𝒟.affRow m V) x a = 𝒟.model.affGrad m V x a := by
  unfold gradRow StepModel.affGrad
  rw [Fintype.sum_sum_type, sub_eq_add_neg]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [rowMat, affRow]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [rowMat, affRow]
    ring

lemma mean_empty (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) :
    𝒟.mean m ∅ V u = 𝒟.model.predMean m V := by
  funext x a
  unfold mean StepModel.predMean
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [model_cov]
  congr 1
  have h : (fun i a => if 𝒟.selRow m ∅ i then 𝒟.affRow m V i a + 𝒟.linRow m (𝒟.holeAngle m ∅ V u) i a
      else 0) = 𝒟.affRow m V := by
    funext i a
    have hs : 𝒟.selRow m ∅ i := fun s hs => absurd hs (Finset.notMem_empty s)
    rw [ite_eq_left hs, holeAngle_empty, linRow_zero, add_zero]
  rw [h, gradRow_aff]

lemma ang_empty (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (Z : Field M m 𝒟.L) :
    𝒟.ang m ∅ V u Z = 𝒟.model.angle m 𝒟.b V Z := by
  funext x a
  unfold ang StepModel.angle
  rw [hole_empty, ite_eq_right (Finset.notMem_empty x), mean_empty]

lemma spins_empty (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (Z : Field M m 𝒟.L) :
    𝒟.spins m ∅ V u Z = 𝒟.model.spin m 𝒟.b V Z := by
  funext x
  unfold spins StepModel.spin
  rw [hole_empty, ite_eq_right (Finset.notMem_empty x), ang_empty]; rfl

lemma vertexAt_empty (V : TorusConfig M m) (Z : Field M m 𝒟.L) (i : StepModel.VacIdx m 𝒟.L) :
    𝒟.vertexAt m V (𝒟.model.predMean m V) (𝒟.model.angle m 𝒟.b V Z) (𝒟.model.spin m 𝒟.b V Z) i =
      𝒟.model.vertex m 𝒟.b V Z i := by
  rcases i with (f | o) | E | (f | o) | x | x <;> rfl

/-- Without seeds the smooth letters are the letters of the short model. -/
lemma atomVal_vac_empty (τ : ℝ) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : Field M m 𝒟.L) (i : StepModel.VacIdx m 𝒟.L) :
    𝒟.atomVal m τ ∅ V u tag Z (.vac i) = 𝒟.model.letter m 𝒟.R 𝒟.t 𝒟.b V i Z := by
  simp only [atomVal]
  rw [ang_empty, spins_empty, mean_empty, vertexAt_empty]
  rfl

lemma supp_vac (i : StepModel.VacIdx m 𝒟.L) :
    𝒟.supp m (.vac i) = StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' i := by
  unfold supp StepModel.letterSupp raw
  ext Y
  simp

/-- The core factor of the empty pattern is one. -/
lemma coreVal_empty (τ : ℝ) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : Field M m 𝒟.L) :
    𝒟.coreVal m τ ∅ ∅ V u tag Z = 1 := by
  have hn : ∀ (r : ℝ) (B : Finset (TorusSite (m * 𝒟.L))), ¬𝒟.near m ∅ r B := fun r B h => by
    obtain ⟨s, hs, -⟩ := h
    exact Finset.notMem_empty s hs
  have hf : (Finset.univ.filter fun x => 𝒟.near m ∅ 24 {x}) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x _ => hn _ _
  unfold coreVal
  simp only [inSeed, Finset.notMem_empty, ite_false, hn, Finset.prod_const_one, hole_empty,
    Finset.card_empty, pow_zero, inv_one, sub_self, Finset.sum_const_zero, mul_zero, Real.exp_zero, mul_one,
    add_zero]
  have h1 : 𝒟.attach m ∅ (𝒟.ang m ∅ V u Z) (Finset.univ.filter fun x => 𝒟.near m ∅ 24 {x}) = 1 := by
    rw [hf]; unfold attach cutOn; simp
  have h2 : 𝒟.model.assignedRows m 𝒟.d0 𝒟.t τ 𝒟.R V (𝒟.spins m ∅ V u Z) tag ∅ = 0 := by
    unfold StepModel.assignedRows; simp
  have h3 : 𝒟.model.selectedSquares m 𝒟.R V (𝒟.ang m ∅ V u Z) ∅ ∅ = 0 := by
    unfold StepModel.selectedSquares; simp
  simp only [hn, ite_false] at h1
  rw [h2, h3]
  simp [attach, cutOn]

lemma sum_tag_weights : ∑ tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L, ∏ Y, 𝒟.spec.b_wt (tag Y) = 1 := by
  have h := Finset.prod_univ_sum (fun _ : TorusSite m => (Finset.univ : Finset (Fin 𝒟.L × Fin 𝒟.L)))
    (fun _ p => 𝒟.spec.b_wt p)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp [𝒟.spec.hb_sum]

lemma patOf_vac {Γ : Finset (Atom m 𝒟.L)} (h : ∀ α ∈ Γ, α.IsVac) : patOf Γ = ∅ := by
  unfold patOf
  exact Finset.filter_eq_empty_iff.2 fun s _ hs => h _ hs

lemma covBonds_vac {Γ : Finset (Atom m 𝒟.L)} (h : ∀ α ∈ Γ, α.IsVac) : covBonds Γ = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun e he => ?_
  obtain ⟨α, hα, heα⟩ := Finset.mem_biUnion.1 he
  have hv := h α hα
  cases α <;> first | exact absurd hv not_false | exact Finset.notMem_empty e heα

lemma adm_vac {Γ : Finset (Atom m 𝒟.L)} (h : ∀ α ∈ Γ, α.IsVac) : 𝒟.Adm m Γ := by
  have hn : ∀ (r : ℝ) (B : Finset (TorusSite (m * 𝒟.L))), ¬𝒟.near m ∅ r B := fun r B h => by
    obtain ⟨s, hs, -⟩ := h
    exact Finset.notMem_empty s hs
  have hc : ∀ α ∈ Γ, ¬α.IsCov := fun α hα hcov => by
    have hv := h α hα
    cases α <;> first | exact hv | exact hcov
  refine ⟨fun α hα => ?_, fun α hα hcov => absurd hcov (hc α hα),
    fun α hα β _ hcov => absurd hcov (hc α hα), by rw [covBonds_vac 𝒟 m h]; simp⟩
  rw [patOf_vac 𝒟 m h]
  have hv := h α hα
  cases α with
  | vac i =>
    rcases i with i | E | i | x | x
    · exact hn _ _
    · exact hn _ _
    · exact hn _ _
    · exact hn _ _
    · show x ∉ 𝒟.hole m ∅
      rw [hole_empty]; exact Finset.notMem_empty x
  | _ => exact absurd hv not_false

/-- **Families of smooth letters.** Their weight is the Gaussian expectation of the product of the letters. -/
theorem phi_vac (τ : ℝ) {Γ : Finset (Atom m 𝒟.L)} (h : ∀ α ∈ Γ, α.IsVac) (V : TorusConfig M m) :
    𝒟.phi m τ Γ V = ∫ Z, ∏ α ∈ Γ, 𝒟.atomVal m τ ∅ V (fun _ => 1) (fun _ => (⟨0, NeZero.pos _⟩,
      ⟨0, NeZero.pos _⟩)) Z α ∂(𝒟.law m ∅) := by
  have hprob : IsProbabilityMeasure (𝒟.law m ∅) := by unfold law; infer_instance
  have hval : ∀ (u : TorusConfig M (m * 𝒟.L)) tag (Z : Field M m 𝒟.L), ∏ α ∈ Γ, 𝒟.atomVal m τ ∅ V u tag Z α =
      ∏ α ∈ Γ, 𝒟.atomVal m τ ∅ V (fun _ => 1) (fun _ => (⟨0, NeZero.pos _⟩, ⟨0, NeZero.pos _⟩)) Z α := by
    intro u tag Z
    refine Finset.prod_congr rfl fun α hα => ?_
    have hv := h α hα
    cases α with
    | vac i => rw [atomVal_vac_empty, atomVal_vac_empty]
    | _ => exact absurd hv not_false
  unfold phi
  rw [ite_eq_left (adm_vac 𝒟 m h), patOf_vac 𝒟 m h, covBonds_vac 𝒟 m h]
  simp_rw [coreVal_empty, one_mul, hval]
  rw [← Finset.sum_mul, sum_tag_weights, one_mul]
  have h2 := integral_prod_smul (μ := M.productHaar (TorusSite (m * 𝒟.L))) (ν := 𝒟.law m ∅)
    (fun _ : TorusConfig M (m * 𝒟.L) => (1 : ℝ)) (fun Z => ∏ α ∈ Γ, 𝒟.atomVal m τ ∅ V (fun _ => 1)
      (fun _ => (⟨0, NeZero.pos _⟩, ⟨0, NeZero.pos _⟩)) Z α)
  simpa using h2

/-- The empty family has weight one. -/
theorem phi_empty (τ : ℝ) (V : TorusConfig M m) : 𝒟.phi m τ ∅ V = 1 := by
  have hprob : IsProbabilityMeasure (𝒟.law m ∅) := by unfold law; infer_instance
  rw [phi_vac 𝒟 m τ (by simp)]
  simp

/-- **The smooth part.** The polymers made of smooth letters only are exactly `vacActivity`. -/
theorem vacCut_eq_vacActivity (V : TorusConfig M m) (X : Finset (TorusSite m)) :
    𝒟.vacCut m V X = 𝒟.model.vacActivity m 𝒟.R 𝒟.R' 𝒟.t 𝒟.b V X := by
  have hinj : Function.Injective (Atom.vac (m := m) (L := 𝒟.L)) := fun i j h => by injection h
  have hlaw : 𝒟.law m ∅ = 𝒟.model.law m := by
    unfold law StepModel.law
    congr 1
    ext p p'
    simp only [Matrix.of_apply, model_cov]
  let e : StepModel.VacIdx m 𝒟.L ↪ Atom m 𝒟.L := ⟨Atom.vac, hinj⟩
  have hadj : ∀ (A : Finset (StepModel.VacIdx m 𝒟.L)),
      IsSuppConnected (𝒟.supp m) (A.map e) ↔ IsSuppConnected (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') A := by
    intro A
    have hstep : ∀ i j, suppAdj (𝒟.supp m) (e i) (e j) ↔
        suppAdj (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') i j := by
      intro i j
      show ¬Disjoint (𝒟.supp m (.vac i)) (𝒟.supp m (.vac j)) ↔ _
      rw [supp_vac, supp_vac]; rfl
    constructor
    · intro h i hi j hj
      have h1 := h (e i) (Finset.mem_map_of_mem e hi) (e j) (Finset.mem_map_of_mem e hj)
      have key : ∀ β, InSetReach (𝒟.supp m) (A.map e) (e i) β →
          ∃ k, β = e k ∧ InSetReach (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') A i k := by
        intro β hβ
        induction hβ with
        | refl => exact ⟨i, rfl, Relation.ReflTransGen.refl⟩
        | @tail b c _ hbc ih =>
          obtain ⟨k, rfl, hk⟩ := ih
          obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hbc.2.1
          obtain ⟨k', hk', hkk'⟩ := Finset.mem_map.1 hbc.1
          have : k' = k := e.injective hkk'
          subst this
          exact ⟨l, rfl, hk.tail ⟨hk', hl, (hstep _ _).1 hbc.2.2⟩⟩
      obtain ⟨k, hk, hr⟩ := key _ h1
      rwa [e.injective hk]
    · intro h α hα β hβ
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hα
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hβ
      exact (h i hi j hj).lift e fun a b hab => ⟨Finset.mem_map_of_mem e hab.1,
        Finset.mem_map_of_mem e hab.2.1, (hstep _ _).2 hab.2.2⟩
  have hhull : ∀ (A : Finset (StepModel.VacIdx m 𝒟.L)),
      𝒟.hull m (A.map e) = A.biUnion (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') := by
    intro A
    unfold hull
    rw [Finset.map_eq_image, Finset.image_biUnion]
    exact Finset.biUnion_congr rfl fun i _ => supp_vac 𝒟 m i
  unfold vacCut StepModel.vacActivity
  symm
  refine Finset.sum_bij (fun A _ => A.map e) ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hA
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.map, (hadj A).2 h2, (hhull A).trans h3, ?_⟩
    intro α hα
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hα
    exact trivial
  · exact fun A _ B _ h => Finset.map_injective e h
  · intro Γ hΓ
    obtain ⟨-, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hΓ
    have hmap : (Finset.univ.filter fun i => e i ∈ Γ).map e = Γ := by
      ext α
      rw [Finset.mem_map]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact (Finset.mem_filter.1 hi).2
      · intro hα
        have hv := h4 α hα
        cases α with
        | vac i => exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hα⟩, rfl⟩
        | _ => exact absurd hv not_false
    refine ⟨Finset.univ.filter fun i => e i ∈ Γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, hmap⟩
    · rw [← hmap] at h1; exact Finset.map_nonempty.1 h1
    · rw [← hadj, hmap]; exact h2
    · rw [← hhull, hmap]; exact h3
  · intro A _
    have hv : ∀ α ∈ A.map e, α.IsVac := by
      intro α hα
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hα
      exact trivial
    rw [phi_vac 𝒟 m _ hv, hlaw]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
    show ∏ i ∈ A, 𝒟.model.letter m 𝒟.R 𝒟.t 𝒟.b V i Z = ∏ α ∈ A.map e, _
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ => (atomVal_vac_empty 𝒟 m _ V _ _ Z i).symm

/-- Without old errors the letters of old errors vanish. -/
lemma atomVal_oldB_zero (h : 𝒟.S.err = ErrFamily.zero M) (τ : ℝ) (Pt : Finset (Seed m 𝒟.L))
    (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (Z : Field M m 𝒟.L) (x : TorusSite (m * 𝒟.L)) (X : LatSub (m * 𝒟.L)) (s : Fin (m * 𝒟.L)) :
    𝒟.atomVal m τ Pt V u tag Z (.oldB x X s) = 0 := by
  simp [atomVal, h, ErrFamily.zero]

/-- Without the affine remainder its letter vanishes. -/
lemma atomVal_theta_zero (h : 𝒟.S.theta = 0) (τ : ℝ) (Pt : Finset (Seed m 𝒟.L))
    (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (Z : Field M m 𝒟.L) (x : TorusSite (m * 𝒟.L)) :
    𝒟.atomVal m τ Pt V u tag Z (.theta x) = 0 := by
  simp [atomVal, h]

end GasData

end PCMMassGap
