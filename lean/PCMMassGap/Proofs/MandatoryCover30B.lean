-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import PCMMassGap.Defs.PolymerGasDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.5 Finite-Volume Polymer Gas, Kotecký–Preiss, & Mandatory Cover Reassembly

Pure Lean deductions (`v1.tex:1132–1166`, `SharpO4 §5.4 (5.29)–(5.30)`, Perkins Thm 4.1 (23)):
1. **Finite-volume hard-core polymer gas (`FinitePolymerGas`):**
   - `polymerZ_split_insert`: exact deletion/insertion recurrence
     `Z(insert γ Λ) = Z(Λ) + w(γ) * Z(Λ \ N(γ))`.
   - `polymerZ_union_of_compatible`: exact factorization `Z(Λ₁ ∪ Λ₂) = Z(Λ₁) * Z(Λ₂)` for
     mutually compatible subsets (`v1.tex:1157–1158`).
2. **Self-contained finite-volume Kotecký–Preiss theorem (`kp_finite_pos_and_subset_ratio`):**
   - Proved directly in Lean by induction on `Λ.card` (zero external assumptions!): under the
     finite-volume KP criterion `∀ γ, ∑_{γ' ∼ γ} |w(γ')| * exp(a(γ')) ≤ a(γ)` (`0 ≤ a`),
     EVERY finite subvolume `Λ` has strictly positive partition function `0 < polymerZ G Λ`
     and satisfies the exact subset ratio bound
     `polymerZ G (Λ \ S) ≤ exp(∑_{x ∈ S} |w(x)| * exp(a(x))) * polymerZ G Λ`
     (in particular `polymerZ G (Λ \ N(γ)) ≤ exp(a(γ)) * polymerZ G Λ`).
   - `kp_from_support_overlap`: exact support-overlap reduction (`|supp γ| ≤ C_L ℳ² s`,
     per-site weighted hit sum `≤ η`, `C_L ℳ² η ≤ 1/4` ⇒ finite-volume KP with `a = s` and
     margin `1/4`, plus `tree_child_exp_closure` for unordered child exponentiation).
3. **Exact mandatory cover reassembly & pinned tail bound (`v1.tex:1155–1165`):**
   - `mandatory_cover_partition_sum_factorization`: exact factorization of the total weight
     over compatible `(mandatory cover F, background S)` pairs as
     `Z_bg(Λ) * ∑_{F ∈ MandatoryCovers} (∏_{c ∈ F} w_seed c) * exp(log Z_bg(Λ \ N(F)) - log Z_bg(Λ))`.
   - `removal_exponential_expansion_preserves_cover`: expanding each removed cluster term
     `exp(-φ_τ) = 1 + (exp(-φ_τ) - 1)` joins empty-inventory corrections to `F` while
     preserving the exact bad-edge partition `F.biUnion cov = Bad`.
   - `kp_pinned_family_tail_bound`: aggregating the finite-volume Perkins Thm 4.1 (23)
     root-cluster tail bound `a(γ) * exp(-t)` across a seeded family `F` gives
     `(∑_{γ ∈ roots F} a(γ)) * exp(-t)`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-! ### 1. Finite-Volume Hard-Core Polymer Gas & Exact Deletion / Factorization Identities -/

/-- Set of polymers in `Λ` compatible with a given polymer `γ` (`Λ \ N(γ)`). -/
def compatSub {Poly : Type*} [Fintype Poly] [DecidableEq Poly]
    (G : FinitePolymerGas Poly) (Λ : Finset Poly) (γ : Poly) : Finset Poly :=
  Λ.filter (fun γ' => ¬G.incomp γ γ')

public lemma polymerZ_empty {Poly : Type*} [Fintype Poly] [DecidableEq Poly]
    (G : FinitePolymerGas Poly) :
    polymerZ G ∅ = 1 := by
  unfold polymerZ
  have hcompat : IsCompatibleSet G ∅ := fun _ h => by simp at h
  rw [Finset.powerset_empty, Finset.filter_singleton]
  simp [hcompat]

/-- Exact one-polymer deletion/insertion identity for finite-volume hard-core polymer gases:
for `γ ∉ Λ`, `Z(insert γ Λ) = Z(Λ) + w(γ) * Z(Λ \ N(γ))`. -/
public theorem polymerZ_split_insert {Poly : Type*} [Fintype Poly] [DecidableEq Poly]
    (G : FinitePolymerGas Poly) (Λ : Finset Poly) (γ : Poly) (hγ : γ ∉ Λ) :
    polymerZ G (insert γ Λ) = polymerZ G Λ + G.w γ * polymerZ G (compatSub G Λ γ) := by
  unfold polymerZ
  let A := (insert γ Λ).powerset.filter (IsCompatibleSet G)
  have hsplit : A = A.filter (fun S => γ ∉ S) ∪ A.filter (fun S => γ ∈ S) := by
    ext S; by_cases h : γ ∈ S <;> simp [h]
  have hdisj : Disjoint (A.filter (fun S => γ ∉ S)) (A.filter (fun S => γ ∈ S)) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  change ∑ S ∈ A, ∏ x ∈ S, G.w x = _
  rw [hsplit, Finset.sum_union hdisj]
  -- First sum: subsets not containing `γ` are exactly compatible subsets of `Λ`
  have h1 : A.filter (fun S => γ ∉ S) = Λ.powerset.filter (IsCompatibleSet G) := by
    ext S
    simp only [A, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hsub, hcomp⟩, hnot⟩
      refine ⟨fun x hx => ?_, hcomp⟩
      rcases Finset.mem_insert.mp (hsub hx) with rfl | hxΛ
      · exact (hnot hx).elim
      · exact hxΛ
    · rintro ⟨hsub, hcomp⟩
      exact ⟨⟨hsub.trans (Finset.subset_insert γ Λ), hcomp⟩, fun hmem => hγ (hsub hmem)⟩
  -- Second sum: subsets containing `γ` biject via `S' ↦ insert γ S'` with compatible subsets of `compatSub G Λ γ`
  have h2 : A.filter (fun S => γ ∈ S) =
      ((compatSub G Λ γ).powerset.filter (IsCompatibleSet G)).image (insert γ) := by
    ext S
    simp only [A, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨⟨hsub, hcomp⟩, hmem⟩
      refine ⟨S.erase γ, ⟨?_, ?_⟩, Finset.insert_erase hmem⟩
      · intro x hx
        have hxe := Finset.mem_erase.mp hx
        have hxΛ : x ∈ Λ := by
          rcases Finset.mem_insert.mp (hsub hxe.2) with rfl | hx'
          · exact (hxe.1 rfl).elim
          · exact hx'
        exact Finset.mem_filter.mpr ⟨hxΛ, hcomp γ hmem x hxe.2 (Ne.symm hxe.1)⟩
      · intro x hx y hy hxy
        exact hcomp x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
    · rintro ⟨T, ⟨hTsub, hTcomp⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self γ T⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxe | hxT
        · rw [hxe]; exact Finset.mem_insert_self γ Λ
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp (hTsub hxT)).1
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hxe | hxT <;>
          rcases Finset.mem_insert.mp hy with hye | hyT
        · exact (hxy (hxe.trans hye.symm)).elim
        · rw [hxe]; exact (Finset.mem_filter.mp (hTsub hyT)).2
        · rw [hye]; exact fun h => (Finset.mem_filter.mp (hTsub hxT)).2 (G.incomp_symm _ _ h)
        · exact hTcomp x hxT y hyT hxy
  rw [h1, h2]
  congr 1
  have hinj : Set.InjOn (insert γ) (((compatSub G Λ γ).powerset.filter (IsCompatibleSet G) : Finset (Finset Poly)) : Set (Finset Poly)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    have hT₁' : T₁ ∈ (compatSub G Λ γ).powerset.filter (IsCompatibleSet G) := hT₁
    have hT₂' : T₂ ∈ (compatSub G Λ γ).powerset.filter (IsCompatibleSet G) := hT₂
    have h1n : γ ∉ T₁ := fun h => hγ (Finset.mem_filter.mp
      ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁').1) h)).1
    have h2n : γ ∉ T₂ := fun h => hγ (Finset.mem_filter.mp
      ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂').1) h)).1
    have := congrArg (fun S => S.erase γ) heq
    simpa [Finset.erase_insert h1n, Finset.erase_insert h2n] using this
  rw [Finset.sum_image hinj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hnot : γ ∉ T := fun h => hγ (Finset.mem_filter.mp
    ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) h)).1
  rw [Finset.prod_insert hnot]

/-- Exact disjoint factorization (`v1.tex:1157–1158`): if every polymer in `Λ₁` is compatible with
every polymer in `Λ₂`, then `polymerZ G (Λ₁ ∪ Λ₂) = polymerZ G Λ₁ * polymerZ G Λ₂`. -/
public theorem polymerZ_union_of_compatible {Poly : Type*} [Fintype Poly] [DecidableEq Poly]
    (G : FinitePolymerGas Poly) (Λ₁ Λ₂ : Finset Poly)
    (hcompat : ∀ γ₁ ∈ Λ₁, ∀ γ₂ ∈ Λ₂, ¬G.incomp γ₁ γ₂) :
    polymerZ G (Λ₁ ∪ Λ₂) = polymerZ G Λ₁ * polymerZ G Λ₂ := by
  have hrec : ∀ n (A : Finset Poly), A.card ≤ n →
      (∀ γ₁ ∈ A, ∀ γ₂ ∈ Λ₂, ¬G.incomp γ₁ γ₂) →
      polymerZ G (A ∪ Λ₂) = polymerZ G A * polymerZ G Λ₂ := by
    intro n
    induction n with
    | zero =>
      intro A hA _
      have hAe : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA)
      subst hAe; simp [polymerZ_empty]
    | succ k ihk =>
      intro A hA hcA
      by_cases hAe : A = ∅
      · subst hAe; simp [polymerZ_empty]
      · rcases Finset.nonempty_iff_ne_empty.mpr hAe with ⟨a, ha⟩
        let B := A.erase a
        have hAB : A = insert a B := (Finset.insert_erase ha).symm
        have haB : a ∉ B := Finset.notMem_erase a A
        have hBcard : B.card ≤ k := by
          have := Finset.card_erase_lt_of_mem ha; dsimp only [B]; omega
        have ha₂ : a ∉ Λ₂ := fun h => hcA a ha a h (G.incomp_refl a)
        have haU : a ∉ B ∪ Λ₂ := by simp [haB, ha₂]
        have hcB : ∀ γ₁ ∈ B, ∀ γ₂ ∈ Λ₂, ¬G.incomp γ₁ γ₂ :=
          fun γ₁ h1 γ₂ h2 => hcA γ₁ (Finset.mem_of_mem_erase h1) γ₂ h2
        have hcsB : compatSub G (B ∪ Λ₂) a = compatSub G B a ∪ Λ₂ := by
          ext x; simp only [compatSub, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hni⟩
            · exact Or.inl ⟨h1, hni⟩
            · exact Or.inr h2
          · rintro (⟨h1, hni⟩ | h2)
            · exact ⟨Or.inl h1, hni⟩
            · exact ⟨Or.inr h2, hcA a ha x h2⟩
        have hc_csB : ∀ γ₁ ∈ compatSub G B a, ∀ γ₂ ∈ Λ₂, ¬G.incomp γ₁ γ₂ :=
          fun γ₁ h1 γ₂ h2 => hcB γ₁ (Finset.mem_filter.mp h1).1 γ₂ h2
        have hcsB_card : (compatSub G B a).card ≤ k :=
          (Finset.card_filter_le B _).trans hBcard
        rw [hAB, Finset.insert_union, polymerZ_split_insert G (B ∪ Λ₂) a haU,
          polymerZ_split_insert G B a haB, hcsB, ihk B hBcard hcB,
          ihk (compatSub G B a) hcsB_card hc_csB]
        ring
  exact hrec Λ₁.card Λ₁ le_rfl hcompat

/-! ### 2. Self-Contained Finite-Volume Kotecký–Preiss Positivity & Subset Ratio Bound -/

/-- Self-contained finite-volume Kotecký–Preiss theorem (`Perkins Thm 4.1`, `SharpO4 §5.4`):
under the finite-volume KP criterion `∀ γ, ∑_{γ' ∼ γ} |w(γ')| * exp(a(γ')) ≤ a(γ)` (`0 ≤ a`),
for EVERY finite subvolume `Λ : Finset Poly`:
1. `0 < polymerZ G Λ` (strict positivity — no complex log needed for real activities!), and
2. For EVERY subset `S ⊆ Λ`:
   `polymerZ G (Λ \ S) ≤ Real.exp (∑ x ∈ S, |G.w x| * Real.exp (a x)) * polymerZ G Λ`. -/
public theorem kp_finite_pos_and_subset_ratio {Poly : Type*} [Fintype Poly] [DecidableEq Poly]
    (G : FinitePolymerGas Poly) (a : Poly → ℝ) (_ha : ∀ γ, 0 ≤ a γ)
    (hKP : ∀ γ : Poly, ∑ γ' ∈ Finset.univ.filter (fun γ' => G.incomp γ γ'),
      |G.w γ'| * Real.exp (a γ') ≤ a γ) :
    ∀ Λ : Finset Poly,
      0 < polymerZ G Λ ∧
      ∀ S ⊆ Λ, polymerZ G (Λ \ S) ≤
        Real.exp (∑ x ∈ S, |G.w x| * Real.exp (a x)) * polymerZ G Λ := by
  have hstrong : ∀ n (Λ : Finset Poly), Λ.card ≤ n →
      0 < polymerZ G Λ ∧
      ∀ S ⊆ Λ, polymerZ G (Λ \ S) ≤
        Real.exp (∑ x ∈ S, |G.w x| * Real.exp (a x)) * polymerZ G Λ := by
    intro n
    induction n with
    | zero =>
      intro Λ hΛ
      have hLe : Λ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hΛ)
      subst hLe
      refine ⟨by rw [polymerZ_empty]; exact zero_lt_one, fun S hS => ?_⟩
      have hSe : S = ∅ := Finset.subset_empty.mp hS
      subst hSe; simp [polymerZ_empty]
    | succ k ih =>
      intro Λ hΛ
      by_cases hLe : Λ = ∅
      · subst hLe
        refine ⟨by rw [polymerZ_empty]; exact zero_lt_one, fun S hS => ?_⟩
        have hSe : S = ∅ := Finset.subset_empty.mp hS
        subst hSe; simp [polymerZ_empty]
      · -- Single-element deletion bound for every `x ∈ Λ`
        have hstep_single : ∀ x ∈ Λ,
            0 < polymerZ G Λ ∧
            polymerZ G (Λ.erase x) ≤ Real.exp (|G.w x| * Real.exp (a x)) * polymerZ G Λ := by
          intro x hx
          let Λ' := Λ.erase x
          have hΛ'_card : Λ'.card ≤ k := by have := Finset.card_erase_lt_of_mem hx; dsimp only [Λ']; omega
          have ⟨hZ'_pos, hZ'_ratio⟩ := ih Λ' hΛ'_card
          let S' := Λ'.filter (fun y => G.incomp x y)
          have hS'_sub : S' ⊆ Λ' := Finset.filter_subset _ Λ'
          have hcs_eq : compatSub G Λ' x = Λ' \ S' := by
            ext y; simp only [compatSub, S', Finset.mem_filter, Finset.mem_sdiff]; tauto
          have hrec_ratio := hZ'_ratio S' hS'_sub
          rw [← hcs_eq] at hrec_ratio
          -- Key KP budget split: `|w(x)| e^{a(x)} + ∑_{y ∈ S'} |w(y)| e^{a(y)} ≤ a(x)`
          let u : ℝ := |G.w x| * Real.exp (a x)
          have hu_nn : 0 ≤ u := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
          have hx_not_S' : x ∉ S' := fun h => Finset.notMem_erase x Λ (Finset.mem_filter.mp h).1
          have hbudget : u + ∑ y ∈ S', |G.w y| * Real.exp (a y) ≤ a x := by
            have hsub_u : insert x S' ⊆ Finset.univ.filter (fun y => G.incomp x y) := by
              intro y hy
              rcases Finset.mem_insert.mp hy with hye | hyS'
              · rw [hye]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.incomp_refl x⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hyS').2⟩
            have hsum_le : ∑ y ∈ insert x S', |G.w y| * Real.exp (a y) ≤
                ∑ y ∈ Finset.univ.filter (fun y => G.incomp x y), |G.w y| * Real.exp (a y) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_u
                (fun y _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
            rw [Finset.sum_insert hx_not_S'] at hsum_le
            exact hsum_le.trans (hKP x)
          have hS'_le : ∑ y ∈ S', |G.w y| * Real.exp (a y) ≤ a x - u := by linarith
          -- Also `0 < polymerZ G (compatSub G Λ' x)` by IH since `(compatSub G Λ' x).card ≤ k`
          have hcs_pos : 0 < polymerZ G (compatSub G Λ' x) :=
            (ih (compatSub G Λ' x) ((Finset.card_filter_le Λ' _).trans hΛ'_card)).1
          have hterm_le : |G.w x| * polymerZ G (compatSub G Λ' x) ≤
              u * Real.exp (-u) * polymerZ G Λ' := by
            have h1 : polymerZ G (compatSub G Λ' x) ≤ Real.exp (a x - u) * polymerZ G Λ' :=
              hrec_ratio.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hS'_le) hZ'_pos.le)
            calc |G.w x| * polymerZ G (compatSub G Λ' x)
                ≤ |G.w x| * (Real.exp (a x - u) * polymerZ G Λ') :=
                  mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
              _ = (|G.w x| * Real.exp (a x)) * Real.exp (-u) * polymerZ G Λ' := by
                  rw [sub_eq_add_neg, Real.exp_add]; ring
              _ = u * Real.exp (-u) * polymerZ G Λ' := rfl
          -- Deletion identity: `Z(Λ) = Z(Λ') + w(x) Z(compatSub G Λ' x)`
          have hsplit := polymerZ_split_insert G Λ' x (Finset.notMem_erase x Λ)
          rw [Finset.insert_erase hx] at hsplit
          have hw_ge : -(u * Real.exp (-u) * polymerZ G Λ') ≤ G.w x * polymerZ G (compatSub G Λ' x) := by
            have h1 : -(|G.w x| * polymerZ G (compatSub G Λ' x)) ≤ G.w x * polymerZ G (compatSub G Λ' x) := by
              have hneg := neg_abs_le (G.w x)
              nlinarith [hcs_pos]
            linarith
          have hZ_lower : Real.exp (-u) * polymerZ G Λ' ≤ polymerZ G Λ := by
            -- Fundamental real inequality: `exp(-u) ≤ 1 - u * exp(-u)` (from `1 + u ≤ exp(u)`)
            have hexp_ineq : Real.exp (-u) ≤ 1 - u * Real.exp (-u) := by
              have h1 := Real.add_one_le_exp u
              have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
              have h3 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              rw [h3] at h2
              linarith
            have h4 : Real.exp (-u) * polymerZ G Λ' ≤ (1 - u * Real.exp (-u)) * polymerZ G Λ' :=
              mul_le_mul_of_nonneg_right hexp_ineq hZ'_pos.le
            linarith
          have hZ_pos : 0 < polymerZ G Λ := lt_of_lt_of_le (mul_pos (Real.exp_pos (-u)) hZ'_pos) hZ_lower
          refine ⟨hZ_pos, ?_⟩
          have hmul := mul_le_mul_of_nonneg_left hZ_lower (Real.exp_pos u).le
          have hcancel : Real.exp u * (Real.exp (-u) * polymerZ G Λ') = polymerZ G Λ' := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          rwa [hcancel] at hmul
        -- Combine for positivity of `Λ` and arbitrary subset `S ⊆ Λ`
        rcases Finset.nonempty_iff_ne_empty.mpr hLe with ⟨x₀, hx₀⟩
        refine ⟨(hstep_single x₀ hx₀).1, fun S hS => ?_⟩
        by_cases hSe : S = ∅
        · subst hSe; simp
        · rcases Finset.nonempty_iff_ne_empty.mpr hSe with ⟨x, hxS⟩
          have hxΛ : x ∈ Λ := hS hxS
          let S₀ := S.erase x
          have hS_eq : S = insert x S₀ := (Finset.insert_erase hxS).symm
          have hS₀_sub : S₀ ⊆ Λ.erase x := Finset.erase_subset_erase x hS
          have hΛ'_card : (Λ.erase x).card ≤ k := by have := Finset.card_erase_lt_of_mem hxΛ; omega
          have hdiff : Λ \ S = (Λ.erase x) \ S₀ := by
            ext y; simp only [S₀, Finset.mem_sdiff, Finset.mem_erase]
            by_cases hyx : y = x
            · subst hyx; simp [hxS]
            · simp [hyx]
          have hrec := (ih (Λ.erase x) hΛ'_card).2 S₀ hS₀_sub
          have hsing := (hstep_single x hxΛ).2
          rw [hdiff, hS_eq, Finset.sum_insert (Finset.notMem_erase x S), Real.exp_add]
          calc polymerZ G ((Λ.erase x) \ S₀)
              ≤ Real.exp (∑ y ∈ S₀, |G.w y| * Real.exp (a y)) * polymerZ G (Λ.erase x) := hrec
            _ ≤ Real.exp (∑ y ∈ S₀, |G.w y| * Real.exp (a y)) *
                  (Real.exp (|G.w x| * Real.exp (a x)) * polymerZ G Λ) :=
                mul_le_mul_of_nonneg_left hsing (Real.exp_pos _).le
            _ = Real.exp (|G.w x| * Real.exp (a x)) * Real.exp (∑ y ∈ S₀, |G.w y| * Real.exp (a y)) *
                  polymerZ G Λ := by ring
  exact fun Λ => hstrong Λ.card Λ le_rfl

/-- Direct KP corollary for removing the neighborhood `N(γ)` of a single root `γ`:
`polymerZ G (compatSub G Λ γ) ≤ Real.exp (a γ) * polymerZ G Λ`. -/
public theorem kp_finite_compat_ratio {Poly : Type*} [Fintype Poly] [DecidableEq Poly]
    (G : FinitePolymerGas Poly) (a : Poly → ℝ) (ha : ∀ γ, 0 ≤ a γ)
    (hKP : ∀ γ : Poly, ∑ γ' ∈ Finset.univ.filter (fun γ' => G.incomp γ γ'),
      |G.w γ'| * Real.exp (a γ') ≤ a γ)
    (Λ : Finset Poly) (γ : Poly) :
    polymerZ G (compatSub G Λ γ) ≤ Real.exp (a γ) * polymerZ G Λ := by
  have ⟨hZ_pos, hsub⟩ := kp_finite_pos_and_subset_ratio G a ha hKP Λ
  let S := Λ.filter (fun γ' => G.incomp γ γ')
  have hcs : compatSub G Λ γ = Λ \ S := by
    ext y; simp only [compatSub, S, Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [hcs]
  have hsum : ∑ x ∈ S, |G.w x| * Real.exp (a x) ≤ a γ := by
    have hsub_u : S ⊆ Finset.univ.filter (fun γ' => G.incomp γ γ') :=
      fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_u
      (fun x _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)).trans (hKP γ)
  exact (hsub S (Finset.filter_subset _ Λ)).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum) hZ_pos.le)

/-! ### 3. Support-Overlap Comparison & Tree Child Bound (`v1.tex:1132–1154`, `SharpO4 §5.4 (5.29)`) -/

/-- Support-overlap reduction to the finite-volume KP criterion (`v1.tex:1145–1154`, `(5.29)`):
if each polymer `γ` has support size `|supp γ| ≤ C_L * M² * s γ`, the per-site weighted hit sum
(reserving decay `b`) is bounded by `η`, and `C_L * M² * η ≤ 1 / 4`, then the finite-volume KP
criterion holds with `a = s` and a `1 / 4` margin (`≤ (1 / 4) * s γ ≤ s γ`). -/
public theorem kp_from_support_overlap {Poly Site : Type*} [Fintype Poly] [DecidableEq Poly] [DecidableEq Site]
    (G : FinitePolymerGas Poly) (supp : Poly → Finset Site)
    (hsupp_incomp : ∀ γ₁ γ₂, G.incomp γ₁ γ₂ → ∃ x ∈ supp γ₁, x ∈ supp γ₂)
    (s b : Poly → ℝ) (hs_nn : ∀ γ, 0 ≤ s γ) (hb_nn : ∀ γ, 0 ≤ b γ)
    (C_L M η : ℝ) (_hCL : 0 ≤ C_L) (hη : 0 ≤ η)
    (hsupp_card : ∀ γ : Poly, ((supp γ).card : ℝ) ≤ C_L * M ^ 2 * s γ)
    (hhit : ∀ x : Site, ∑ γ' ∈ Finset.univ.filter (fun γ' => x ∈ supp γ'),
      |G.w γ'| * Real.exp (s γ' + b γ') ≤ η)
    (hsmall : C_L * M ^ 2 * η ≤ 1 / 4) :
    (∀ γ : Poly, ∑ γ' ∈ Finset.univ.filter (fun γ' => G.incomp γ γ'),
      |G.w γ'| * Real.exp (s γ' + b γ') ≤ (1 / 4) * s γ) ∧
    (∀ γ : Poly, ∑ γ' ∈ Finset.univ.filter (fun γ' => G.incomp γ γ'),
      |G.w γ'| * Real.exp (s γ') ≤ s γ) := by
  have h1 : ∀ γ : Poly, ∑ γ' ∈ Finset.univ.filter (fun γ' => G.incomp γ γ'),
      |G.w γ'| * Real.exp (s γ' + b γ') ≤ (1 / 4) * s γ := by
    intro γ
    have hpt : ∀ γ' ∈ Finset.univ.filter (fun γ' => G.incomp γ γ'),
        |G.w γ'| * Real.exp (s γ' + b γ') ≤
          ∑ x ∈ supp γ, if x ∈ supp γ' then |G.w γ'| * Real.exp (s γ' + b γ') else 0 := by
      intro γ' hγ'
      rcases hsupp_incomp γ γ' (Finset.mem_filter.mp hγ').2 with ⟨x₀, hx₀, hx₀'⟩
      have hterm : (if x₀ ∈ supp γ' then |G.w γ'| * Real.exp (s γ' + b γ') else 0) =
          |G.w γ'| * Real.exp (s γ' + b γ') := by simp [hx₀']
      conv_lhs => rw [← hterm]
      exact Finset.single_le_sum
        (f := fun x => if x ∈ supp γ' then |G.w γ'| * Real.exp (s γ' + b γ') else 0)
        (fun x _ => by split_ifs <;> positivity) hx₀
    have hsum1 : ∑ γ' ∈ Finset.univ.filter (fun γ' => G.incomp γ γ'),
          |G.w γ'| * Real.exp (s γ' + b γ') ≤
        ∑ x ∈ supp γ, ∑ γ' ∈ Finset.univ.filter (fun γ' => x ∈ supp γ'),
          |G.w γ'| * Real.exp (s γ' + b γ') := by
      calc ∑ γ' ∈ Finset.univ.filter (fun γ' => G.incomp γ γ'), |G.w γ'| * Real.exp (s γ' + b γ')
          ≤ ∑ γ' ∈ Finset.univ.filter (fun γ' => G.incomp γ γ'),
              ∑ x ∈ supp γ, if x ∈ supp γ' then |G.w γ'| * Real.exp (s γ' + b γ') else 0 :=
            Finset.sum_le_sum hpt
        _ = ∑ x ∈ supp γ, ∑ γ' ∈ Finset.univ.filter (fun γ' => G.incomp γ γ'),
              if x ∈ supp γ' then |G.w γ'| * Real.exp (s γ' + b γ') else 0 := Finset.sum_comm
        _ ≤ ∑ x ∈ supp γ, ∑ γ' : Poly,
              if x ∈ supp γ' then |G.w γ'| * Real.exp (s γ' + b γ') else 0 :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_univ_sum_of_nonneg
              (fun γ' => by split_ifs <;> positivity)
        _ = ∑ x ∈ supp γ, ∑ γ' ∈ Finset.univ.filter (fun γ' => x ∈ supp γ'),
              |G.w γ'| * Real.exp (s γ' + b γ') := by
            refine Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm
    calc ∑ γ' ∈ Finset.univ.filter (fun γ' => G.incomp γ γ'), |G.w γ'| * Real.exp (s γ' + b γ')
        ≤ ∑ x ∈ supp γ, η := hsum1.trans (Finset.sum_le_sum fun x _ => hhit x)
      _ = ((supp γ).card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_L * M ^ 2 * s γ) * η := mul_le_mul_of_nonneg_right (hsupp_card γ) hη
      _ = (C_L * M ^ 2 * η) * s γ := by ring
      _ ≤ (1 / 4) * s γ := mul_le_mul_of_nonneg_right hsmall (hs_nn γ)
  refine ⟨h1, fun γ => ?_⟩
  have hmono : ∑ γ' ∈ Finset.univ.filter (fun γ' => G.incomp γ γ'), |G.w γ'| * Real.exp (s γ') ≤
      ∑ γ' ∈ Finset.univ.filter (fun γ' => G.incomp γ γ'), |G.w γ'| * Real.exp (s γ' + b γ') :=
    Finset.sum_le_sum fun γ' _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [hb_nn γ'])) (abs_nonneg _)
  linarith [h1 γ, hs_nn γ]

/-- Inductive unordered-child exponentiation closure (`v1.tex:1148–1152`):
if children meeting a parent of load `s ≥ 0` sum to at most `C_L * M² * s * η` with
`C_L * M² * η ≤ 1 / 4`, then exponentiating over unordered children closes `exp(childSum) ≤ exp(s)`. -/
public lemma tree_child_exp_closure {C_L M η s childSum : ℝ}
    (hs : 0 ≤ s) (hsmall : C_L * M ^ 2 * η ≤ 1 / 4)
    (hchild : childSum ≤ C_L * M ^ 2 * s * η) :
    Real.exp childSum ≤ Real.exp s := by
  refine Real.exp_le_exp.mpr ?_
  have h1 : C_L * M ^ 2 * s * η = (C_L * M ^ 2 * η) * s := by ring
  have h2 : (C_L * M ^ 2 * η) * s ≤ (1 / 4) * s := mul_le_mul_of_nonneg_right hsmall hs
  linarith

/-! ### 4. Exact Mandatory Cover Reassembly & Pinned Cluster Tail Aggregation (`v1.tex:1155–1165`) -/

/-- A seeded component family `F : Finset 𝒮` is a mandatory bad-edge cover of `Bad : Finset Edge`
if its components are pairwise compatible and their covered edge sets partition `Bad`. -/
def IsMandatoryCover {𝒮 Edge : Type*} [DecidableEq 𝒮] [DecidableEq Edge]
    (incomp_s : 𝒮 → 𝒮 → Prop) (cov : 𝒮 → Finset Edge) (Bad : Finset Edge)
    (F : Finset 𝒮) : Prop :=
  (∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁ ≠ c₂ → ¬incomp_s c₁ c₂) ∧
  (∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁ ≠ c₂ → Disjoint (cov c₁) (cov c₂)) ∧
  F.biUnion cov = Bad

/-- Nonempty-inventory uniqueness at `Bad = ∅` (`v1.tex:910–913`):
when every seeded component covers at least one bad edge (`∀ c, (cov c).Nonempty`),
the ONLY mandatory cover of `Bad = ∅` is the empty family `F = ∅`, so the mandatory-cover
factor satisfies `Ξ = 1` identically whenever `Bad = ∅`. -/
public theorem mandatory_cover_empty_iff_of_nonempty_cov
    {𝒮 Edge : Type*} [DecidableEq 𝒮] [DecidableEq Edge]
    (incomp_s : 𝒮 → 𝒮 → Prop) (cov : 𝒮 → Finset Edge)
    (hcov_ne : ∀ c : 𝒮, (cov c).Nonempty) (F : Finset 𝒮) :
    IsMandatoryCover incomp_s cov ∅ F ↔ F = ∅ := by
  constructor
  · rintro ⟨_, _, hbi⟩
    by_contra hFne
    obtain ⟨c, hcF⟩ := Finset.nonempty_iff_ne_empty.mpr hFne
    obtain ⟨e, hec⟩ := hcov_ne c
    have he_in : e ∈ F.biUnion cov := Finset.mem_biUnion.mpr ⟨c, hcF, hec⟩
    rw [hbi] at he_in
    exact Finset.notMem_empty e he_in
  · rintro rfl
    exact ⟨fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩

/-- Background polymers in `Λ_bg` compatible with every seeded component in `F`. -/
def bgCompatWithSeeded {Poly 𝒮 : Type*} [DecidableEq Poly]
    (cross : 𝒮 → Poly → Prop) [DecidableRel cross]
    (Λ_bg : Finset Poly) (F : Finset 𝒮) : Finset Poly :=
  Λ_bg.filter (fun γ => ∀ c ∈ F, ¬cross c γ)

/-- Exact `Ξ = 1` collapse when `Bad = ∅` and all seeded components have nonempty bad-edge
inventory (`v1.tex:910–913`). -/
public theorem mandatory_cover_factor_eq_one_of_bad_empty
    {Poly 𝒮 Edge : Type*} [Fintype Poly] [DecidableEq Poly] [DecidableEq 𝒮] [DecidableEq Edge]
    (G : FinitePolymerGas Poly) (cross : 𝒮 → Poly → Prop) [DecidableRel cross]
    (w_seed : 𝒮 → ℝ) (Λ_bg : Finset Poly) (_hZ_pos : 0 < polymerZ G Λ_bg)
    (incomp_s : 𝒮 → 𝒮 → Prop) (cov : 𝒮 → Finset Edge)
    (hcov_ne : ∀ c : 𝒮, (cov c).Nonempty)
    (Covers : Finset (Finset 𝒮))
    (hCovers : ∀ F : Finset 𝒮, F ∈ Covers ↔ IsMandatoryCover incomp_s cov ∅ F) :
    (∑ F ∈ Covers, (∏ c ∈ F, w_seed c) *
      Real.exp (Real.log (polymerZ G (bgCompatWithSeeded cross Λ_bg F)) -
        Real.log (polymerZ G Λ_bg))) = 1 := by
  have hC_eq : Covers = {∅} := by
    ext F
    rw [hCovers, mandatory_cover_empty_iff_of_nonempty_cov incomp_s cov hcov_ne,
      Finset.mem_singleton]
  rw [hC_eq, Finset.sum_singleton, Finset.prod_empty, one_mul]
  have hbg_eq : bgCompatWithSeeded cross Λ_bg (∅ : Finset 𝒮) = Λ_bg := by
    unfold bgCompatWithSeeded; simp
  rw [hbg_eq, sub_self, Real.exp_zero]

/-- Exact mandatory cover reassembly identity (`v1.tex:1155–1165`):
under the finite-volume KP criterion on the empty-output background gas `G`, EVERY background
subvolume `Λ_bg` and every family-excluded subvolume `Λ_F := bgCompatWithSeeded cross Λ_bg F`
have strictly positive partition functions, and the full joint sum over compatible pairs
`(mandatory cover F, disjoint background S ⊆ Λ_bg)` factors **EXACTLY** as
`Z_bg(Λ_bg) * ∑_{F ∈ Covers} (∏_{c ∈ F} w_seed c) * exp(log Z_bg(Λ_F) - log Z_bg(Λ_bg))`. -/
public theorem mandatory_cover_partition_sum_factorization
    {Poly 𝒮 Edge : Type*} [Fintype Poly] [DecidableEq Poly] [DecidableEq 𝒮] [DecidableEq Edge]
    (G : FinitePolymerGas Poly) (a : Poly → ℝ) (ha : ∀ γ, 0 ≤ a γ)
    (hKP : ∀ γ : Poly, ∑ γ' ∈ Finset.univ.filter (fun γ' => G.incomp γ γ'),
      |G.w γ'| * Real.exp (a γ') ≤ a γ)
    (cross : 𝒮 → Poly → Prop) [DecidableRel cross]
    (w_seed : 𝒮 → ℝ) (Λ_bg : Finset Poly) (Covers : Finset (Finset 𝒮)) :
    0 < polymerZ G Λ_bg ∧
    (∀ F ∈ Covers, 0 < polymerZ G (bgCompatWithSeeded cross Λ_bg F)) ∧
    ∑ F ∈ Covers,
      ∑ S ∈ (bgCompatWithSeeded cross Λ_bg F).powerset.filter (IsCompatibleSet G),
        (∏ c ∈ F, w_seed c) * (∏ γ ∈ S, G.w γ) =
      polymerZ G Λ_bg *
        ∑ F ∈ Covers, (∏ c ∈ F, w_seed c) *
          Real.exp (Real.log (polymerZ G (bgCompatWithSeeded cross Λ_bg F)) -
            Real.log (polymerZ G Λ_bg)) := by
  have hZ_pos : 0 < polymerZ G Λ_bg := (kp_finite_pos_and_subset_ratio G a ha hKP Λ_bg).1
  have hZF_pos : ∀ F ∈ Covers, 0 < polymerZ G (bgCompatWithSeeded cross Λ_bg F) :=
    fun F _ => (kp_finite_pos_and_subset_ratio G a ha hKP (bgCompatWithSeeded cross Λ_bg F)).1
  refine ⟨hZ_pos, hZF_pos, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun F hF => ?_
  rw [← Finset.mul_sum]
  change (∏ c ∈ F, w_seed c) * polymerZ G (bgCompatWithSeeded cross Λ_bg F) = _
  rw [Real.exp_sub, Real.exp_log (hZF_pos F hF), Real.exp_log hZ_pos]
  field_simp [hZ_pos.ne']

/-- Exact expansion of removed cluster terms (`v1.tex:1158–1163`):
for any finite set `T_F` of removed cluster terms `φ_τ` (`τ ∈ T_F`) with empty outgoing bad-edge
inventory (`cov_bg τ = ∅`),
`exp(-∑_{τ ∈ T_F} φ_τ) = ∑_{U ⊆ T_F} ∏_{τ ∈ U} (exp(-φ_τ) - 1)`,
and joining any `U ⊆ T_F` to a mandatory cover `F` preserves the exact bad-edge partition
`F.biUnion cov ∪ U.biUnion (fun _ => ∅) = Bad`. -/
public theorem removal_exponential_expansion_preserves_cover
    {𝒮 τ Edge : Type*} [DecidableEq 𝒮] [DecidableEq τ] [DecidableEq Edge]
    (incomp_s : 𝒮 → 𝒮 → Prop) (cov : 𝒮 → Finset Edge) (Bad : Finset Edge)
    (F : Finset 𝒮) (hF : IsMandatoryCover incomp_s cov Bad F)
    (T_F : Finset τ) (φ : τ → ℝ) :
    Real.exp (-(∑ t ∈ T_F, φ t)) =
      ∑ U ∈ T_F.powerset, ∏ t ∈ U, (Real.exp (-φ t) - 1) ∧
    ∀ U ∈ T_F.powerset,
      F.biUnion cov ∪ U.biUnion (fun _ => (∅ : Finset Edge)) = Bad := by
  constructor
  · rw [← Finset.sum_neg_distrib, Real.exp_sum]
    have h1 : ∀ t ∈ T_F, Real.exp (-φ t) = (Real.exp (-φ t) - 1) + 1 := fun t _ => by ring
    rw [Finset.prod_congr rfl h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp
  · intro U _
    have hempty : U.biUnion (fun _ => (∅ : Finset Edge)) = ∅ := by ext e; simp
    rw [hempty, Finset.union_empty, hF.2.2]

/-- Finite-volume Perkins Thm 4.1 (23) pinned tail aggregation across a seeded family `F`:
if for each root `γ ∈ roots` the sum of `|φ(X)|` over clusters incompatible with `γ` and
having total decay `≥ t` is bounded by `a(γ) * exp(-t)`, then the sum over all clusters
incompatible with AT LEAST ONE root `γ ∈ roots` and having total decay `≥ t` is bounded by
`(∑_{γ ∈ roots} a(γ)) * exp(-t)`. -/
public theorem kp_pinned_family_tail_bound {Poly Clust : Type*} [DecidableEq Clust]
    (clusters : Finset Clust) (touches : Poly → Clust → Prop) [DecidableRel touches]
    (φ : Clust → ℝ) (decay : Clust → ℝ) (a : Poly → ℝ)
    (roots : Finset Poly) (t : ℝ)
    (hperkins : ∀ γ ∈ roots,
      ∑ X ∈ clusters.filter (fun X => touches γ X ∧ t ≤ decay X), |φ X| ≤
        a γ * Real.exp (-t)) :
    ∑ X ∈ clusters.filter (fun X => (∃ γ ∈ roots, touches γ X) ∧ t ≤ decay X), |φ X| ≤
      (∑ γ ∈ roots, a γ) * Real.exp (-t) := by
  have hpt : ∀ X ∈ clusters.filter (fun X => (∃ γ ∈ roots, touches γ X) ∧ t ≤ decay X),
      |φ X| ≤ ∑ γ ∈ roots, if touches γ X ∧ t ≤ decay X then |φ X| else 0 := by
    intro X hX
    rcases (Finset.mem_filter.mp hX).2 with ⟨⟨γ₀, hγ₀, ht₀⟩, hd⟩
    have hterm : (if touches γ₀ X ∧ t ≤ decay X then |φ X| else 0) = |φ X| := by
      simp [ht₀, hd]
    conv_lhs => rw [← hterm]
    exact Finset.single_le_sum
      (f := fun γ => if touches γ X ∧ t ≤ decay X then |φ X| else 0)
      (fun γ _ => by split_ifs <;> positivity) hγ₀
  calc ∑ X ∈ clusters.filter (fun X => (∃ γ ∈ roots, touches γ X) ∧ t ≤ decay X), |φ X|
      ≤ ∑ X ∈ clusters.filter (fun X => (∃ γ ∈ roots, touches γ X) ∧ t ≤ decay X),
          ∑ γ ∈ roots, if touches γ X ∧ t ≤ decay X then |φ X| else 0 :=
        Finset.sum_le_sum hpt
    _ = ∑ γ ∈ roots, ∑ X ∈ clusters.filter (fun X => (∃ γ' ∈ roots, touches γ' X) ∧ t ≤ decay X),
          if touches γ X ∧ t ≤ decay X then |φ X| else 0 := Finset.sum_comm
    _ ≤ ∑ γ ∈ roots, ∑ X ∈ clusters, if touches γ X ∧ t ≤ decay X then |φ X| else 0 :=
        Finset.sum_le_sum fun γ _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ clusters) (fun X _ _ => by split_ifs <;> positivity)
    _ = ∑ γ ∈ roots, ∑ X ∈ clusters.filter (fun X => touches γ X ∧ t ≤ decay X), |φ X| := by
        refine Finset.sum_congr rfl fun γ _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ γ ∈ roots, a γ * Real.exp (-t) := Finset.sum_le_sum hperkins
    _ = (∑ γ ∈ roots, a γ) * Real.exp (-t) := (Finset.sum_mul _ _ _).symm

end PCMMassGap
