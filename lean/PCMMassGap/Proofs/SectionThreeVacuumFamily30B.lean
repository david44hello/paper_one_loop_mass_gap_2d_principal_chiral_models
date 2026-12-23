-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumTransport30B
public import PCMMassGap.Proofs.SectionThreeVacuumLetters30B
public import PCMMassGap.Proofs.SectionThreeVacuumLetter30B
public import PCMMassGap.Proofs.SectionThreeVacuumFrame30B
public import PCMMassGap.Proofs.SectionThreeVacuumLog30B
import Mathlib

/-!
# Section 3, the vacuum part: the family of the smooth polymers

* `letters_C8`: eight derivatives of the mean of a family of letters.
* `VacData.actT_C8`: the same for the sum over all families with a given support on the torus.
* `VacData.latAct`: the activity over `ℤ²`. It is the activity on every large torus.
* `vac_family`: the smooth polymers form a smooth activity pair.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter

/-! ### 1. Derivatives of the mean of a family -/

section C8

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {t : ℝ}

/-- Change of the base site of the directions. -/
lemma FamC8.base {S Ω : Type*} {K : ℝ} {dom : Set (S → M.G)} {f : Ω → (S → M.G) → ℝ} (d : S → S → ℕ)
    (tri : ∀ a b c, d a c ≤ d a b + d b c) (ht : 0 ≤ t) {a b : S} {D : ℕ} (hD : d a b ≤ D)
    (h : FamC8 M T (fun x => (d b x : ℝ)) t dom f K) :
    FamC8 M T (fun x => (d a x : ℝ)) (t / (1 + (D : ℝ)) ^ 8) dom f K := by
  refine h.mono fun x => ⟨by positivity, ?_⟩
  have h1 : (d a x : ℝ) ≤ D + d b x := by exact_mod_cast (tri a b x).trans (by omega)
  have h2 : 1 + (d a x : ℝ) ≤ (1 + D) * (1 + d b x) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D) (Nat.cast_nonneg (d b x) : (0 : ℝ) ≤ d b x)]
  have h3 : (1 + (d a x : ℝ)) ^ 8 ≤ (1 + (D : ℝ)) ^ 8 * (1 + d b x) ^ 8 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 8
  calc t / (1 + (D : ℝ)) ^ 8 * (1 + (d a x : ℝ)) ^ 8
      ≤ t / (1 + (D : ℝ)) ^ 8 * ((1 + (D : ℝ)) ^ 8 * (1 + d b x) ^ 8) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = t * (1 + d b x) ^ 8 := by field_simp

/-- **Eight derivatives of the mean of a family of letters.** -/
theorem letters_C8 {ι S Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {dist : S → ℝ}
    {dom : Set (S → M.G)} (A : Finset ι) {w : (S → M.G) → ι → Ω → ℝ} {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (h : ∀ i ∈ A, FamC8 M T dist t dom (fun ω q => w q i ω) κ) (hm : ∀ i ∈ A, ∀ q, Measurable (w q i)) :
    C8Bound M T dist t dom (fun q => famMean μ (w q) (fun _ => 1) A)
      (((A.card : ℝ) + 1) ^ 8 * (241920 * κ) ^ A.card) := by
  have h1 := (FamC8.prod A (f := fun i ω q => Real.exp (-(1 * w q i ω)) - 1)
    (K := fun _ => 40320 * (6 * (1 * κ))) fun i hi =>
      (h i hi).expSub hκ zero_le_one (by rwa [one_mul])).integral (μ := μ) fun q =>
        (Finset.measurable_prod _ fun i hi =>
          (((hm i hi q).const_mul 1).neg.exp.sub_const 1)).aestronglyMeasurable
  refine C8Bound.weaken (f := fun q => famMean μ (w q) (fun _ => 1) A) h1 subset_rfl (le_of_eq ?_)
  rw [Finset.prod_const]
  congr 2
  ring

end C8

/-! ### 2. The activity on the torus -/

/-- The part of the activity with a given number of letters is invariant under the turns. -/
theorem StepModel.vacActS_turn {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]
    (hS : 𝒮.VacSym m) (R R' : ℕ) (t b : ℝ) (g : Fin 8) (V : TorusConfig M m) (s : ℕ) (X : Finset (TorusSite m)) :
    𝒮.vacActS m R R' t b (fun x => V (coarseTurn m g x)) s X =
      𝒮.vacActS m R R' t b V s (X.image (vac_turn (0 : ZMod m) g)) := by
  have hletter : ∀ i Z, 𝒮.letter m R t b (fun x => V (coarseTurn m g x)) i
      (vac_perm (vac_coord m L M.dim g) Z) = 𝒮.letter m R t b V (vac_idx m L g i) Z := by
    intro i Z
    change 𝒮.vac_letterOn m (vac_reach m R) R t b _ i _ = 𝒮.vac_letterOn m (vac_reach m R) R t b V _ Z
    unfold vac_letterOn
    rw [𝒮.vac_vertex_turn m g V hS, 𝒮.vac_angle_turn m g V hS, vac_reach_turn,
      Finset.prod_image fun x _ y _ h => (vac_turn _ g).injective h]
    rfl
  unfold vacActS
  refine Finset.sum_equiv (Equiv.finsetCongr (vac_idx m L g)) (fun A => ?_) fun A _ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.finsetCongr_apply, Finset.map_nonempty,
      Finset.card_map]
    rw [vac_connected_map _ _ (vac_turn (0 : ZMod m) g) (vac_supp_turn m L R' g)]
    have h1 : (A.map (vac_idx m L g).toEmbedding).biUnion (letterSupp (L := L) m R') =
        (A.biUnion (letterSupp (L := L) m R')).image (vac_turn (0 : ZMod m) g) := by
      rw [Finset.map_eq_image, Finset.image_biUnion, Finset.biUnion_image]
      exact Finset.biUnion_congr rfl fun i _ => vac_supp_turn m L R' g i
    rw [h1, (Finset.image_injective (vac_turn (0 : ZMod m) g).injective).eq_iff]
  · unfold law
    rw [← vac_integral_perm _ (vac_coord m L M.dim g)]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
      simp only [Equiv.finsetCongr_apply, Finset.prod_map, hletter]
      rfl
    · intro p p'
      simp only [Matrix.of_apply]
      exact if_congr Iff.rfl (hS.cov g p.1 p'.1) rfl

instance StepModel.law_prob {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m] :
    IsProbabilityMeasure (𝒮.law m) := by unfold StepModel.law; infer_instance

namespace VacData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : VacData M σ)

/-- Norm of one letter, with the loss from the change of the base site. -/
noncomputable def letNorm : ℝ :=
  (17 * (𝒟.R' : ℝ)) ^ 64 * (Real.exp 64 * 256 * 241920) * 𝒟.H' ^ (-(19 / 40 : ℝ))

/-- The numerical facts used for the family. -/
structure FamNums : Prop where
  one_le_R' : 1 ≤ 𝒟.R'
  t'_pos : 0 < 𝒟.t'
  one_le_H' : 1 ≤ 𝒟.H'
  small : (((2 * 𝒟.R' + 1) ^ 2 : ℕ) : ℝ) * ((((2 * 𝒟.R' + 1) ^ 2 * Fintype.card (LocIdx 𝒟.L) : ℕ) : ℝ) *
    (𝒟.letNorm * Real.exp (𝒟.bigExp + 1))) ≤ 1

variable {𝒟}

lemma FamNums.kap_pos (h : 𝒟.FamNums) : 0 < 𝒟.H' ^ (-(19 / 40 : ℝ)) :=
  Real.rpow_pos_of_pos (by linarith [h.one_le_H']) _

lemma FamNums.kap_le (h : 𝒟.FamNums) : 𝒟.H' ^ (-(19 / 40 : ℝ)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos h.one_le_H' (by norm_num)

lemma FamNums.letNorm_nonneg (h : 𝒟.FamNums) : 0 ≤ 𝒟.letNorm := by
  have := h.kap_pos
  unfold letNorm; positivity

variable (𝒟)

/-- The part of the activity with `s` letters. -/
noncomputable def actT (m : ℕ) [NeZero m] (V : TorusConfig M m) (s : ℕ) (X : Finset (TorusSite m)) : ℝ :=
  𝒟.model.vacActS m 𝒟.R 𝒟.R' 𝒟.t 𝒟.b V s X

lemma actT_eq (m : ℕ) [NeZero m] (V : TorusConfig M m) (s : ℕ) (X : Finset (TorusSite m)) :
    𝒟.actT m V s X = ∑ A ∈ famsOf (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') s X,
      famMean (𝒟.model.law m) (𝒟.cutV m V) (fun _ => 1) A := by
  unfold actT
  rw [StepModel.vacActS_eq]
  rfl

variable {𝒟}

/-- The norm of one family. -/
lemma FamNums.fam_norm (hN : 𝒟.FamNums) {s : ℕ} (hs : 1 ≤ s) :
    ((1 + ((16 * 𝒟.R' * s : ℕ) : ℝ)) ^ 8) ^ 8 * (((s : ℝ) + 1) ^ 8 *
      (241920 * 𝒟.H' ^ (-(19 / 40 : ℝ))) ^ s) ≤ 𝒟.letNorm ^ s := by
  have hκ := hN.kap_pos
  have hR : (1 : ℝ) ≤ 𝒟.R' := by exact_mod_cast hN.one_le_R'
  have h1 := pow_64_le hN.one_le_R' s
  have h2 : (17 * (𝒟.R' : ℝ)) ^ 64 ≤ ((17 * (𝒟.R' : ℝ)) ^ 64) ^ s :=
    le_self_pow₀ (one_le_pow₀ (by linarith)) (by omega)
  have h3 := succ_pow_eight_le hs
  have h4 : Real.exp (64 * s) = Real.exp 64 ^ s := by rw [← Real.exp_nat_mul]; congr 1; ring
  calc ((1 + ((16 * 𝒟.R' * s : ℕ) : ℝ)) ^ 8) ^ 8 * (((s : ℝ) + 1) ^ 8 * (241920 * 𝒟.H' ^ (-(19 / 40 : ℝ))) ^ s)
      ≤ (((17 * (𝒟.R' : ℝ)) ^ 64) ^ s * Real.exp 64 ^ s) * (256 ^ s * (241920 * 𝒟.H' ^ (-(19 / 40 : ℝ))) ^ s) := by
        refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right h3 (by positivity)) (by positivity) (by positivity)
        rw [← pow_mul, ← h4]
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
    _ = 𝒟.letNorm ^ s := by unfold letNorm; simp only [mul_pow]; ring

lemma cutV_meas (hF : 𝒟.LetterFacts) (m : ℕ) [NeZero m] (V : TorusConfig M m) (i : StepModel.VacIdx m 𝒟.L) :
    Measurable (𝒟.cutV m V i) := by
  have h : Measurable (Function.uncurry fun V Z => 𝒟.cutV m V i Z) := hF.meas m i
  exact h.of_uncurry_left

/-- **Eight derivatives of the activity with `s` letters.** -/
theorem actT_C8 (hF : 𝒟.LetterFacts) (hN : 𝒟.FamNums) {m : ℕ} [NeZero m] (hm : 2 ^ 12 * (𝒟.R' + 1) ≤ m) {s : ℕ}
    {X : Finset (TorusSite m)} {a : TorusSite m} (ha : a ∈ X) :
    C8Bound M 𝒟.T (fun x => (torusSiteDist m a x : ℝ)) 𝒟.t' {V | SmallOnTorus M m (4 * 𝒟.t') X V}
      (fun V => 𝒟.actT m V s X) (famMaj (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') 𝒟.letNorm X s) := by
  have hm4 : 4 ≤ m := by omega
  have h1 : ∀ A ∈ famsOf (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') s X,
      C8Bound M 𝒟.T (fun x => (torusSiteDist m a x : ℝ)) 𝒟.t' {V | SmallOnTorus M m (4 * 𝒟.t') X V}
        (fun V => famMean (𝒟.model.law m) (𝒟.cutV m V) (fun _ => 1) A) (𝒟.letNorm ^ s) := by
    intro A hA
    obtain ⟨hs, -, -, hrec⟩ := famsOf_shape hm4 hA
    obtain ⟨hcard, -, -, hsup⟩ := mem_famsOf.mp hA
    have hD : ∀ x ∈ X, torusSiteDist m a x ≤ 16 * 𝒟.R' * s := fun x hx => hrec.dist_le ha hx
    have hnorm := hN.fam_norm hs
    generalize 16 * 𝒟.R' * s = D at hD hnorm
    have hD1 : (1 : ℝ) ≤ (1 + (D : ℝ)) ^ 8 := one_le_pow₀ (by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)])
    have h2 := letters_C8 (μ := 𝒟.model.law m) (T := 𝒟.T) (t := 𝒟.t' / (1 + (D : ℝ)) ^ 8)
      (dist := fun x => (torusSiteDist m a x : ℝ)) (dom := {V | SmallOnTorus M m (4 * 𝒟.t') X V}) A
      (w := fun V => 𝒟.cutV m V) hN.kap_pos hN.kap_le (fun i hi => ?_) (fun i _ V => cutV_meas hF m V i)
    · refine (h2.rescale hD1).weaken subset_rfl ?_
      rw [hcard]; exact hnorm
    · have hsub : StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' i ⊆ X := by
        rw [← hsup]; exact Finset.subset_biUnion_of_mem (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') hi
      exact ((hF.small m hm i _ (anchor_mem_supp i)).weaken
        (fun V (hV : SmallOnTorus M m (4 * 𝒟.t') X V) e h5 h6 => hV e (hsub h5) (hsub h6)) le_rfl).base (torusSiteDist m) (torusSiteDist_triangle m)
          hN.t'_pos.le (hD _ (hsub (anchor_mem_supp i)))
  refine C8Bound.weaken ((C8Bound.sum _ h1).congr (funext fun V => 𝒟.actT_eq m V s X)) subset_rfl (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]; rfl

lemma actT_shape {m : ℕ} [NeZero m] (hm : 4 ≤ m) {V : TorusConfig M m} {s : ℕ} {X : Finset (TorusSite m)}
    (h : 𝒟.actT m V s X ≠ 0) : 1 ≤ s ∧ X.Nonempty ∧ TorConn m X ∧ TorusRecord m 𝒟.R' X s := by
  rw [actT_eq] at h
  obtain ⟨A, hA, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact famsOf_shape hm hA

lemma actT_local (hF : 𝒟.LetterFacts) (m : ℕ) [NeZero m] (hm : 2 ^ 12 * (𝒟.R' + 1) ≤ m) (s : ℕ) (X : Finset (TorusSite m)) :
    DependsOnSites X fun V => 𝒟.actT m V s X := by
  intro V V' h
  dsimp only
  rw [actT_eq, actT_eq]
  refine Finset.sum_congr rfl fun A hA => ?_
  unfold famMean
  refine integral_congr_ae (Eventually.of_forall fun Z => Finset.prod_congr rfl fun i hi => ?_)
  have h1 : 𝒟.cutV m V i Z = 𝒟.cutV m V' i Z := hF.loc m hm i Z V V' fun x hx => h x (by
    rw [← (mem_famsOf.mp hA).2.2.2]
    exact Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)
  dsimp only
  rw [h1]

lemma actT_meas (hF : 𝒟.LetterFacts) (m : ℕ) [NeZero m] (s : ℕ) (X : Finset (TorusSite m)) :
    Measurable fun V => 𝒟.actT m V s X := by
  simp only [actT_eq]
  refine Finset.measurable_sum _ fun A _ => ?_
  unfold famMean
  have h1 : Measurable fun p : TorusConfig M m × EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) =>
      ∏ i ∈ A, (Real.exp (-(1 * 𝒟.cutV m p.1 i p.2)) - 1) :=
    Finset.measurable_prod _ fun i _ => ((hF.meas m i).const_mul 1).neg.exp.sub_const 1
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := 𝒟.model.law m)).measurable

lemma actT_spin (hF : 𝒟.LetterFacts) (m : ℕ) [NeZero m] (u v : M.G) (V : TorusConfig M m) (s : ℕ)
    (X : Finset (TorusSite m)) : 𝒟.actT m (fun x => u * V x * v) s X = 𝒟.actT m V s X := by
  rw [actT_eq, actT_eq]
  exact Finset.sum_congr rfl fun A _ => hF.spin m u v V _ A

lemma actT_hit (hN : 𝒟.FamNums) (m : ℕ) [NeZero m] :
    PolyHit 𝒟.bigExp 1 (famMaj (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') 𝒟.letNorm) := by
  have h1 := fam_hit (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') (K := (2 * 𝒟.R' + 1) ^ 2)
    (N := (2 * 𝒟.R' + 1) ^ 2 * Fintype.card (LocIdx 𝒟.L)) (fun i => letterSupp_card i)
    (fun x => card_hit_le 𝒟.R' x) (A := 𝒟.bigExp) hN.letNorm_nonneg hN.small
  intro x Λ
  refine (h1 x Λ).trans ?_
  have h2 : (1 : ℝ) ≤ (((2 * 𝒟.R' + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have h3 : 0 ≤ (((2 * 𝒟.R' + 1) ^ 2 * Fintype.card (LocIdx 𝒟.L) : ℕ) : ℝ) *
      (𝒟.letNorm * Real.exp (𝒟.bigExp + 1)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hN.letNorm_nonneg (Real.exp_pos _).le)
  exact (le_mul_of_one_le_left h3 h2).trans hN.small

/-! ### 3. The activity over the plane -/

variable (𝒟)

/-- The period is large against `X` and the origin. -/
structure Fits (m : ℕ) (X : Finset LatticeSite) : Prop where
  small : LatSmall m (insert (0, 0) X)
  large : 2 ^ 13 * (𝒟.R' + 1) ≤ m

lemma exists_fits (X : Finset LatticeSite) : ∃ m : ℕ, NeZero m ∧ 𝒟.Fits m X := by
  let Y : Finset LatticeSite := insert (0, 0) X
  let m : ℕ := 2 ^ 13 * (𝒟.R' + 1) + 4 * ∑ x ∈ Y, ∑ y ∈ Y, latDistNat x y
  refine ⟨m, ⟨by simp only [m]; positivity⟩, fun x hx y hy => ?_, Nat.le_add_right _ _⟩
  have h1 : latDistNat x y ≤ ∑ y ∈ Y, latDistNat x y :=
    Finset.single_le_sum (f := fun y => latDistNat x y) (fun _ _ => Nat.zero_le _) hy
  have h2 : ∑ y ∈ Y, latDistNat x y ≤ ∑ x ∈ Y, ∑ y ∈ Y, latDistNat x y :=
    Finset.single_le_sum (f := fun x => ∑ y ∈ Y, latDistNat x y) (fun _ _ => Nat.zero_le _) hx
  simp only [m]; omega

/-- The activity over `ℤ²`. -/
noncomputable def latAct (pm : Finset (LatticeSite × LocIdx 𝒟.L) → (LatticeSite × LocIdx 𝒟.L → ℝ) →
    (LatticeSite → M.G) → ℝ) (X : Finset LatticeSite) (s : ℕ) (q : LatticeSite → M.G) : ℝ :=
  ∑ A ∈ plFams 𝒟.L 𝒟.R' s X, pm A (fun _ => 1) q

variable {𝒟}
variable {pm : Finset (LatticeSite × LocIdx 𝒟.L) → (LatticeSite × LocIdx 𝒟.L → ℝ) → (LatticeSite → M.G) → ℝ}

lemma Fits.mono {m : ℕ} {X Y : Finset LatticeSite} (h : 𝒟.Fits m Y) (hXY : X ⊆ Y) : 𝒟.Fits m X :=
  ⟨h.small.mono (Finset.insert_subset_insert _ hXY), h.large⟩

lemma cellLift_proj {m : ℕ} [NeZero m] {x : LatticeSite} (h : 4 * latDistNat (0, 0) x ≤ m) :
    cellLift (projTorus m x) = x := by
  have h0 : 0 < m := NeZero.pos m
  unfold latDistNat at h
  dsimp only at h
  have h1 : ∀ z : ℤ, 4 * z.natAbs ≤ m → ZMod.valMinAbs ((z : ℤ) : ZMod m) = z := fun z hz =>
    (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, by constructor <;> omega⟩
  exact Prod.ext (h1 x.1 (by omega)) (h1 x.2 (by omega))

lemma Fits.cell {m : ℕ} [NeZero m] {X : Finset LatticeSite} (h : 𝒟.Fits m X) {x : LatticeSite} (hx : x ∈ X) :
    cellLift (torMap (0 : TorusSite m) x) = x := by
  unfold torMap
  rw [zero_add]
  exact cellLift_proj (h.small _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem hx))

lemma Fits.smallX {m : ℕ} {X : Finset LatticeSite} (h : 𝒟.Fits m X) : LatSmall m X :=
  h.small.mono (Finset.subset_insert _ _)

/-- A small set that contains the support of one member and the anchor of another one leaves room for the radius. -/
lemma supp_dist_le {L R m : ℕ} {X : Finset LatticeSite} (hX : LatSmall m X) {i j : LatticeSite × LocIdx L}
    (hi : plSupp L R i ⊆ X) (hj : j.1 ∈ X) : 4 * (latDistNat i.1 j.1 + R) ≤ m := by
  by_cases h : j.1.1 ≤ i.1.1
  · have h1 := hX _ (hi (x := (i.1.1 + R, i.1.2)) (mem_plSupp.mpr (by unfold latDistNat; simp))) _ hj
    refine le_trans (le_of_eq ?_) h1
    unfold latDistNat
    simp only
    omega
  · have h1 := hX _ (hi (x := (i.1.1 - R, i.1.2)) (mem_plSupp.mpr (by unfold latDistNat; simp))) _ hj
    refine le_trans (le_of_eq ?_) h1
    unfold latDistNat
    simp only
    omega

/-- **On every large torus the activity is the placement of the activity over `ℤ²`.** -/
lemma actT_image (hpm : 𝒟.IsPlane pm) {m : ℕ} [NeZero m] {X : Finset LatticeSite} (hX : LatSmall m X)
    (hm : 2 ^ 13 * (𝒟.R' + 1) ≤ m) (o : TorusSite m) (s : ℕ) (V : TorusConfig M m) :
    𝒟.actT m V s (X.image (torMap o)) = 𝒟.latAct pm X s (anchoredCfg V o) := by
  rw [actT_eq, fams_transport hX (by omega) o s]
  exact Finset.sum_congr rfl fun A hA => hpm.eq m o A (fun i hi j hj =>
    supp_dist_le hX (plSupp_sub hA hi) (plSupp_sub hA hj (self_mem_plSupp _ j))) (by omega) (fun _ => 1) (fun _ => 1)
    (fun _ _ => rfl) V

lemma latAct_local (hpm : 𝒟.IsPlane pm) (X : Finset LatticeSite) (s : ℕ) :
    DependsOnSites X (𝒟.latAct pm X s) := fun q q' h =>
  Finset.sum_congr rfl fun _A hA => hpm.loc _ _ q q' fun _j hj x hx => h x (plSupp_sub hA hj (mem_plSupp.mpr hx))

lemma latAct_fold (hpm : 𝒟.IsPlane pm) {m : ℕ} [NeZero m] {X : Finset LatticeSite} (hX : 𝒟.Fits m X) (s : ℕ)
    (q : LatticeSite → M.G) :
    𝒟.latAct pm X s q = 𝒟.actT m (foldCfg m q) s (X.image (torMap 0)) := by
  rw [actT_image hpm hX.smallX hX.large]
  refine latAct_local hpm X s _ _ fun x hx => ?_
  change q x = q (cellLift (torMap 0 x))
  rw [hX.cell hx]

lemma latAct_shape {X : Finset LatticeSite} {s : ℕ} {q : LatticeSite → M.G} (h : 𝒟.latAct pm X s q ≠ 0) :
    1 ≤ s ∧ X.Nonempty ∧ LatConn X ∧ LatRecord 𝒟.R' X s := by
  obtain ⟨A, hA, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact plFams_shape hA

lemma measurable_foldCfg (m : ℕ) : Measurable (foldCfg (M := M) m) :=
  Measurable.of_eval fun x => measurable_pi_apply (cellLift x)

lemma latAct_meas (hF : 𝒟.LetterFacts) (hpm : 𝒟.IsPlane pm) (X : Finset LatticeSite) (s : ℕ) :
    Measurable (𝒟.latAct pm X s) := by
  obtain ⟨m, hm0, hm⟩ := 𝒟.exists_fits X
  rw [show 𝒟.latAct pm X s = fun q => 𝒟.actT m (foldCfg m q) s (X.image (torMap 0)) from
    funext fun q => latAct_fold hpm hm s q]
  exact (actT_meas hF m s _).comp (measurable_foldCfg m)

lemma latAct_spin (hF : 𝒟.LetterFacts) (hpm : 𝒟.IsPlane pm) (X : Finset LatticeSite) (s : ℕ) (u v : M.G)
    (q : LatticeSite → M.G) : 𝒟.latAct pm X s (fun x => u * q x * v) = 𝒟.latAct pm X s q := by
  obtain ⟨m, hm0, hm⟩ := 𝒟.exists_fits X
  rw [latAct_fold hpm hm, latAct_fold hpm hm]
  exact actT_spin hF m u v (foldCfg m q) s _

lemma latAct_square (hpm : 𝒟.IsPlane pm) (hS : ∀ (m : ℕ) [NeZero m], 𝒟.model.VacSym m) (X : Finset LatticeSite)
    (s : ℕ) (g : Fin 8) (q : LatticeSite → M.G) :
    𝒟.latAct pm (X.image (squareSym g)) s q = 𝒟.latAct pm X s fun x => q (squareSym g x) := by
  obtain ⟨m, hm0, hm⟩ := 𝒟.exists_fits (X ∪ X.image (squareSym g))
  have hX := hm.mono Finset.subset_union_left
  have hX' := hm.mono (Finset.subset_union_right (s₁ := X))
  have hturn : ∀ x : LatticeSite, torMap (0 : TorusSite m) (squareSym g x) = coarseTurn m g (torMap 0 x) := fun x => by
    unfold torMap coarseTurn
    rw [zero_add, zero_add, vac_proj_sym]
  have h1 : (X.image (squareSym g)).image (torMap (0 : TorusSite m)) =
      (X.image (torMap 0)).image (vac_turn (0 : ZMod m) g) := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => hturn x
  rw [latAct_fold hpm hX', h1]
  unfold actT
  rw [← StepModel.vacActS_turn 𝒟.model m (hS m)]
  change 𝒟.actT m _ s _ = _
  rw [actT_image hpm hX.smallX hX.large]
  refine latAct_local hpm X s _ _ fun x hx => ?_
  change q (cellLift (coarseTurn m g (torMap 0 x))) = q (squareSym g x)
  rw [← hturn, hX'.cell (Finset.mem_image_of_mem _ hx)]

/-- Number of families with a given support. -/
lemma plFams_card {m : ℕ} [NeZero m] {X : Finset LatticeSite} (hX : 𝒟.Fits m X) (s : ℕ) :
    (plFams 𝒟.L 𝒟.R' s X).card = (famsOf (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') s (X.image (torMap 0))).card := by
  have h1 := fams_transport (L := 𝒟.L) (R := 𝒟.R') hX.smallX (by have := hX.large; omega) (0 : TorusSite m) s fun _ => 1
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h1
  exact_mod_cast h1.symm

/-- Eight derivatives of the activity over `ℤ²`. -/
theorem latAct_C8 (hF : 𝒟.LetterFacts) (hN : 𝒟.FamNums) (hpm : 𝒟.IsPlane pm) {s : ℕ} {X : Finset LatticeSite}
    {a : LatticeSite} (ha : a ∈ X) :
    C8Bound M 𝒟.T (fun x => (latDistNat a x : ℝ)) 𝒟.t' {q | SmallOn M (4 * 𝒟.t') X q} (𝒟.latAct pm X s)
      ((plFams 𝒟.L 𝒟.R' s X).card * 𝒟.letNorm ^ s) := by
  obtain ⟨m, hm0, hm⟩ := 𝒟.exists_fits X
  have hmL := hm.large
  have h1 := actT_C8 hF hN (m := m) (by omega) (s := s) (X := X.image (torMap 0))
    (Finset.mem_image_of_mem (torMap 0) ha)
  unfold famMaj at h1
  rw [← plFams_card hm] at h1
  intro r v hv q hq
  -- directions on the torus
  let v' : Fin r → TorusSite m → Fin M.dim → ℝ := fun i y => if cellLift y ∈ X then v i (cellLift y) else 0
  have hv' : ∀ i, DirectionLe (fun x => (torusSiteDist m (torMap 0 a) x : ℝ)) 𝒟.t' (v' i) := by
    intro i y
    simp only [v']
    split_ifs with hy
    · refine (hv i _).trans (le_of_eq ?_)
      have h2 : torMap (0 : TorusSite m) (cellLift y) = y := by
        unfold torMap projTorus cellLift
        rw [zero_add]; exact Prod.ext (ZMod.coe_valMinAbs _) (ZMod.coe_valMinAbs _)
      have h3 := torusSiteDist_torMap (0 : TorusSite m) a (cellLift y) (by have := hm.smallX a ha _ hy; omega)
      rw [h2] at h3
      rw [h3]
    · simp only [Pi.zero_apply]
      rw [Finset.sum_eq_zero fun _ _ => by norm_num]
      positivity
  have hdom : SmallOnTorus M m (4 * 𝒟.t') (X.image (torMap 0)) (foldCfg m q) := by
    have h4 : 4 ≤ m := by omega
    intro e h5 h6
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp h5
    obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp h6
    have h7 : e = torBond 0 (x, e.2) := Prod.ext hxe.symm rfl
    have h8 : torMap (0 : TorusSite m) (latBondTip (x, e.2)) = torMap 0 y := by
      rw [torMap_tip, ← h7, hye]
    have h9 : latDistNat (latBondTip (x, e.2)) y < m := by
      have h10 := hm.smallX x hx y hy
      have h11 : latDistNat (latBondTip (x, e.2)) y ≤ 1 + latDistNat x y := by
        unfold latBondTip latDistNat; split_ifs <;> dsimp only <;> omega
      omega
    have h10 : latBondTip (x, e.2) = y := torMap_inj 0 h8 h9
    have h11 := hq (x, e.2) hx (by rw [h10]; exact hy)
    have h12 : torusBondChord M m (foldCfg m q) e = latBondChord M q (x, e.2) := by
      change M.chordDist (q (cellLift (bondEnd1 e))) (q (cellLift (bondEnd2 e))) =
        M.chordDist (q x) (q (latBondTip (x, e.2)))
      rw [← hxe, ← hye, hm.cell hx, hm.cell hy, h10]
    rw [h12]; exact h11
  have h2 := h1 r v' hv' (foldCfg m q) hdom
  have h3 : (fun θ : Fin r → ℝ => 𝒟.latAct pm X s (moveCfg M 𝒟.T v θ q)) = fun θ =>
      𝒟.actT m (moveCfg M 𝒟.T v' θ (foldCfg m q)) s (X.image (torMap 0)) := by
    funext θ
    rw [actT_image hpm hm.smallX hm.large]
    refine latAct_local hpm X s _ _ fun x hx => ?_
    change _ = moveCfg M 𝒟.T v' θ (foldCfg m q) (torMap 0 x)
    unfold moveCfg foldCfg
    simp only [v', hm.cell hx, hx, ite_true]
  rw [h3]
  exact h2

/-- The norm of the activity over `ℤ²`. -/
theorem latAct_hit (hN : 𝒟.FamNums) :
    PolyHit 𝒟.bigExp 1 fun (X : Finset LatticeSite) s => ((plFams 𝒟.L 𝒟.R' s X).card : ℝ) * 𝒟.letNorm ^ s := by
  intro x Λ
  let U : Finset LatticeSite := Λ.biUnion fun p => p.1
  obtain ⟨m, hm0, hm⟩ := 𝒟.exists_fits U
  have hsub : ∀ p ∈ Λ, p.1 ⊆ U := fun p hp => Finset.subset_biUnion_of_mem (fun p : Finset LatticeSite × ℕ => p.1) hp
  have hinj : ∀ p ∈ Λ.filter (fun p => x ∈ p.1), ∀ p' ∈ Λ.filter (fun p => x ∈ p.1),
      ((p.1.image (torMap (0 : TorusSite m)), p.2) : Finset (TorusSite m) × ℕ) = (p'.1.image (torMap 0), p'.2) →
      p = p' := by
    intro p hp p' hp' h
    have h1 := hsub p (Finset.mem_filter.mp hp).1
    have h2 := hsub p' (Finset.mem_filter.mp hp').1
    refine Prod.ext ?_ (congrArg (fun z : Finset (TorusSite m) × ℕ => z.2) h)
    have h3 := congrArg (fun z : Finset (TorusSite m) × ℕ => z.1) h
    dsimp only at h3
    have h4 : ∀ {A B : Finset LatticeSite}, A ⊆ U → B ⊆ U → A.image (torMap (0 : TorusSite m)) = B.image (torMap 0) →
        A ⊆ B := fun {A B} hA hB hAB y hy => by
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp (hAB ▸ Finset.mem_image_of_mem (torMap (0 : TorusSite m)) hy)
      exact hm.smallX.injOn 0 (hB hz) (hA hy) hzy ▸ hz
    exact Finset.Subset.antisymm (h4 h1 h2 h3) (h4 h2 h1 h3.symm)
  refine le_trans ?_ (actT_hit hN m (torMap 0 x) (Λ.image fun p => (p.1.image (torMap 0), p.2)))
  rw [show ∑ p ∈ Λ.filter (fun p => x ∈ p.1), Real.exp (𝒟.bigExp * p.2) *
      (((plFams 𝒟.L 𝒟.R' p.2 p.1).card : ℝ) * 𝒟.letNorm ^ p.2) =
      ∑ p ∈ (Λ.filter (fun p => x ∈ p.1)).image (fun p => (p.1.image (torMap (0 : TorusSite m)), p.2)),
        Real.exp (𝒟.bigExp * p.2) * famMaj (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') 𝒟.letNorm p.1 p.2 by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p hp => ?_
    unfold famMaj
    rw [plFams_card (hm.mono (hsub p (Finset.mem_filter.mp hp).1))]]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => ?_
  · obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp'
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩
  · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hN.letNorm_nonneg _))

/-! ### 4. The pair -/

variable (𝒟) in
/-- The activity pair of the smooth polymers. -/
noncomputable def smoothPair (pm : Finset (LatticeSite × LocIdx 𝒟.L) → (LatticeSite × LocIdx 𝒟.L → ℝ) →
    (LatticeSite → M.G) → ℝ) : ActPair M where
  lat l q := if l.1.2 = ∅ then 𝒟.latAct pm l.1.1 l.2 q else 0
  tor m l V := if hm : m = 0 then 0 else haveI : NeZero m := ⟨hm⟩
    if l.1.2 = ∅ then 𝒟.actT m V l.2 l.1.1 else 0

lemma smoothPair_tor (m : ℕ) [NeZero m] (l : TLab m) (V : TorusConfig M m) :
    (𝒟.smoothPair pm).tor m l V = if l.1.2 = ∅ then 𝒟.actT m V l.2 l.1.1 else 0 := by
  simp only [smoothPair, dite_eq_right (NeZero.ne m)]

/-- **The smooth polymers form a smooth activity pair.** -/
theorem smoothPair_isFamily (hF : 𝒟.LetterFacts) (hN : 𝒟.FamNums) (hpm : 𝒟.IsPlane pm)
    (hS : ∀ (m : ℕ) [NeZero m], 𝒟.model.VacSym m) (hper : ∀ m, 𝒟.Per m → 4 ≤ m ∧ 2 ^ 21 * (𝒟.R' + 1) ≤ m) :
    𝒟.IsFamily (𝒟.smoothPair pm) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨⟨X, D⟩, s⟩ q h
    simp only [smoothPair] at h
    split_ifs at h with hD
    · subst hD
      obtain ⟨h1, h2, -, h3⟩ := latAct_shape h
      exact ⟨h1, h2, fun e he => absurd he (Finset.notMem_empty e), h3⟩
    · exact absurd rfl h
  · rintro ⟨⟨X, D⟩, s⟩ q q' h
    simp only [smoothPair]
    rw [latAct_local hpm X s q q' h]
  · rintro ⟨⟨X, D⟩, s⟩
    simp only [smoothPair]
    split_ifs
    · exact latAct_meas hF hpm X s
    · exact measurable_const
  · rintro ⟨⟨X, D⟩, s⟩ u v q
    simp only [smoothPair]
    rw [latAct_spin hF hpm]
  · rintro ⟨⟨X, D⟩, s⟩ g q
    simp only [smoothPair, mapLabel, Finset.image_eq_empty]
    rw [latAct_square hpm hS]
  · rintro m _ hm ⟨⟨X, D⟩, s⟩ V h
    rw [smoothPair_tor] at h
    dsimp only at h
    split_ifs at h with hD
    · subst hD
      obtain ⟨h1, h2, -, h3⟩ := actT_shape (hper m hm).1 h
      exact ⟨h1, h2, fun e he => absurd he (Finset.notMem_empty e), h3⟩
    · exact absurd rfl h
  · rintro m _ hm ⟨⟨X, D⟩, s⟩ V V' h
    rw [smoothPair_tor, smoothPair_tor]
    have h1 := actT_local hF m (by have := (hper m hm).2; omega) s X V V' h
    dsimp only at h1 ⊢
    rw [h1]
  · rintro m _ hm ⟨⟨X, D⟩, s⟩
    simp only [show (𝒟.smoothPair pm).tor m ((X, D), s) = _ from funext fun V => smoothPair_tor m _ V]
    split_ifs
    · exact actT_meas hF m s X
    · exact measurable_const
  · rintro m _ hm o ⟨⟨X, D⟩, s⟩ V - h2 -
    rw [smoothPair_tor]
    simp only [smoothPair, torLabel, mapLabel, Finset.image_eq_empty]
    rw [actT_image hpm h2 (by have := (hper m hm).2; omega)]
  · rintro ⟨⟨X, D⟩, s⟩ q h
    simp only [smoothPair] at h
    split_ifs at h with hD
    · exact ⟨hD, (latAct_shape h).2.2.1⟩
    · exact absurd rfl h
  · rintro m _ hm ⟨⟨X, D⟩, s⟩ V h
    rw [smoothPair_tor] at h
    dsimp only at h
    split_ifs at h with hD
    · exact ⟨hD, (actT_shape (hper m hm).1 h).2.2.1⟩
    · exact absurd rfl h
  · refine ⟨fun l => if l.1.2 = ∅ then ((plFams 𝒟.L 𝒟.R' l.2 l.1.1).card : ℝ) * 𝒟.letNorm ^ l.2 else 0,
      fun l => ?_, ?_, ?_, hitLe_of_polyHit (latAct_hit hN)⟩
    · dsimp only; split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hN.letNorm_nonneg _)
      · exact le_rfl
    · rintro ⟨⟨X, D⟩, s⟩ h
      dsimp only at h
      split_ifs at h with hD
      · subst hD
        have h1 : (plFams 𝒟.L 𝒟.R' s X).card ≠ 0 := by exact_mod_cast left_ne_zero_of_mul h
        obtain ⟨A, hA⟩ := Finset.card_ne_zero.mp h1
        obtain ⟨h1, h2, -, h3⟩ := plFams_shape hA
        exact ⟨h1, h2, fun e he => absurd he (Finset.notMem_empty e), h3⟩
      · exact absurd rfl h
    · rintro ⟨⟨X, D⟩, s⟩ a ha
      by_cases hD : D = ∅
      · subst hD
        simp only [smoothPair, ite_true]
        exact latAct_C8 hF hN hpm ha
      · simp only [smoothPair, hD, ite_false]
        exact C8Bound.zero le_rfl
  · intro m _ hm
    refine ⟨fun l => if l.1.2 = ∅ then famMaj (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') 𝒟.letNorm l.1.1 l.2 else 0,
      fun l => ?_, ?_, ?_, hitLe_of_polyHit (actT_hit hN m)⟩
    · dsimp only; split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hN.letNorm_nonneg _)
      · exact le_rfl
    · rintro ⟨⟨X, D⟩, s⟩ h
      dsimp only at h
      split_ifs at h with hD
      · subst hD
        have h1 : (famsOf (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') s X).card ≠ 0 := by
          exact_mod_cast left_ne_zero_of_mul h
        obtain ⟨A, hA⟩ := Finset.card_ne_zero.mp h1
        obtain ⟨h1, h2, -, h3⟩ := famsOf_shape (hper m hm).1 hA
        exact ⟨h1, h2, fun e he => absurd he (Finset.notMem_empty e), h3⟩
      · exact absurd rfl h
    · rintro ⟨⟨X, D⟩, s⟩ a ha
      rw [show (𝒟.smoothPair pm).tor m ((X, D), s) = _ from funext fun V => smoothPair_tor m _ V]
      by_cases hD : D = ∅
      · subst hD
        simp only [ite_true]
        exact actT_C8 hF hN (by have := (hper m hm).2; omega) ha
      · simp only [hD, ite_false]
        exact C8Bound.zero le_rfl
  · intro m _ hm V X _
    simp only [smoothPair_tor, ite_true]
    rw [StepModel.vacActivity_eq_sum]
    refine tsum_eq_sum fun s hs => StepModel.vacActS_eq_zero _ _ _ _ _ _ _ ?_ X
    rw [Finset.mem_range] at hs; omega
  · intro m _ hm V X s _ _
    rw [smoothPair_tor]; simp only [ite_true]; rfl

end VacData

/-! ### 5. The regime -/

/-- The numerical facts for the family hold in the regime. -/
theorem fam_nums {M : PCMGroupRep} {hM : IsSimpleNonAbelianModel M}
    {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {K : O4Consts} {d0 σ : ℝ} :
    VacRegime M hM T K d0 σ fun 𝒟 _ => 𝒟.FamNums := by
  refine VacRegime.of_scales 0 fun L hL Cadm P hC ε hε => ?_
  have e1 := eventually_polylog_mul_le (81 * Fintype.card (LocIdx L) *
    (17 ^ 64 * (Real.exp 64 * 256 * 241920) * Real.exp 1)) 68 0 (show (-(1 / 40 : ℝ)) < 0 by norm_num)
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop 1, e1] with H' h1 h2 e1
  rintro 𝒟 hDL hDC hDP hDH - -
  have hH0 : 0 < H' := by linarith
  have hRdef : 𝒟.R' = levelRad H' := by unfold VacData.R'; rw [hDH]
  have hR1 : (1 : ℝ) ≤ (levelRad H' : ℝ) := by exact_mod_cast one_le_levelRad h1
  simp only [Real.rpow_zero, one_pow, mul_one] at e1
  refine ⟨by rw [hRdef]; exact one_le_levelRad h1, ?_, by rw [hDH]; exact h2, ?_⟩
  · unfold VacData.t' terminalCutoff
    rw [hDH, hDP]
    exact mul_pos (Real.rpow_pos_of_pos hH0 _) (Real.rpow_pos_of_pos (by linarith) _)
  · have hc : Fintype.card (LocIdx 𝒟.L) = Fintype.card (LocIdx L) := by rw [hDL]
    have h3 : 𝒟.letNorm * Real.exp (𝒟.bigExp + 1) = 17 ^ 64 * (Real.exp 64 * 256 * 241920) * Real.exp 1 *
        (levelRad H' : ℝ) ^ 64 * H' ^ (-(1 / 40 : ℝ)) := by
      unfold VacData.letNorm VacData.bigExp
      rw [hRdef, hDH, Real.exp_add, VacData.exp_log_mul hH0, mul_pow,
        show (-(1 / 40 : ℝ)) = -(19 / 40) + 9 / 20 by norm_num, Real.rpow_add hH0]
      ring
    rw [hc, h3, hRdef]
    set r : ℝ := (levelRad H' : ℝ) with hr
    set c : ℝ := (Fintype.card (LocIdx L) : ℝ) with hcdef
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have h4 : (((2 * levelRad H' + 1) ^ 2 : ℕ) : ℝ) ≤ 9 * r ^ 2 := by
      push_cast; rw [← hr]; nlinarith
    have h5 : (0 : ℝ) ≤ H' ^ (-(1 / 40 : ℝ)) := Real.rpow_nonneg hH0.le _
    have h6 : (((2 * levelRad H' + 1) ^ 2 * Fintype.card (LocIdx L) : ℕ) : ℝ) ≤ 9 * r ^ 2 * c := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right h4 hc0
    calc _ ≤ 9 * r ^ 2 * ((9 * r ^ 2 * c) * (17 ^ 64 * (Real.exp 64 * 256 * 241920) * Real.exp 1 * r ^ 64 *
          H' ^ (-(1 / 40 : ℝ)))) := by
          refine mul_le_mul h4 (mul_le_mul_of_nonneg_right h6 (by positivity)) (by positivity) (by positivity)
      _ = 81 * c * (17 ^ 64 * (Real.exp 64 * 256 * 241920) * Real.exp 1) * r ^ 68 * H' ^ (-(1 / 40 : ℝ)) := by ring
      _ ≤ 1 := e1

/-- The steps with numerical kernels have the symmetries of the square. -/
theorem model_sym (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (K : O4Consts) (d0 : ℝ) {σ : ℝ} :
    VacRegime M hM T K d0 σ fun 𝒟 _ => ∀ (m : ℕ) [NeZero m], 𝒟.model.VacSym m := by
  refine VacRegime.of_frame 0 fun fr hfr B hB => ⟨0, 0, fun Cadm P hC hP ε hε => ?_⟩
  refine Eventually.of_forall fun H' h b lists lists' al ka hD m _ => ?_
  obtain ⟨hL, δ, hδ, hδ_le, hspec⟩ := hfr.spec_eq
  change (shortModel fr.T fr.fam fr.spec h lists _).VacSym m
  rw [hspec]
  exact StepModel.vac_shortModel_sym m hM fr.T hL fr.fam δ hδ hδ_le h lists hD.inv _

/-- The polymers of the smooth part form a smooth activity pair. -/
theorem vac_family (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    VacRegime M hM T K d0 σ fun 𝒟 _ => ∃ P : ActPair M, 𝒟.IsFamily P := by
  refine ((letter_facts M hM T hT K d0 hσ).and (fam_nums.and ((model_sym M hM T K d0).and
    (period_short M hM T K d0)))).mono ?_
  rintro 𝒟 ε - ⟨h1, h2, h3, h4⟩
  obtain ⟨pm, hpm⟩ := h1.plane
  exact ⟨_, VacData.smoothPair_isFamily h1 h2 hpm h3 h4⟩

end PCMMassGap
