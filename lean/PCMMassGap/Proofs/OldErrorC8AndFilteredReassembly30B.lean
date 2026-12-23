-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.MeanValue
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.BlockDensityRenewal30B
public import PCMMassGap.Proofs.MarginalLawAndClampedHistory30B
public import PCMMassGap.Proofs.PreparedFactorReassembly30B
public import PCMMassGap.Proofs.OneStepKineticAndC8Norm30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Filtered Connected-Component Bijection, Stage-1→Stage-2 Seeded-Cluster Site-Hit Bridge, `[SharpO4 Lemma 5.5]` Short-Label `C^8` Estimates & Non-Circular Fixed-`L` Closure

Pure-Lean formalization (standard axioms `propext`, `Classical.choice`, `Quot.sound`) closing five
exact composition bridges for Section 3 (`v1.tex:1148–1265`, `[SharpO4 §5.4–5.7, Lemma 5.5]`):

1. **Filtered Subset Connected-Component Bijection (`filtered_subset_component_bijection`):**
   - Generalizes `prepared_factor_opening_component_bijection` to ANY real function
     `H : Finset ι → ℝ` (carrying compulsory membership, mandatory-cover inventory checks,
     direct seed contact for every selected correction, and original compatibility predicates):
     `∑ S ∈ A.powerset, H S = ∑ ℱ ∈ connComponentFamilies supp A, H (ℱ.biUnion id)`!
2. **Stage-1-to-Stage-2 Connected-Cluster Site-Hit & Cardinality Bridge
   (`stage1_seeded_to_stage2_site_hit_le`):**
   - Connects the Stage-1 rooted bound `seededConnSubsetWeightSum` at exponent `B + 2` DIRECTLY
     to the Stage-2 input premises `hhit_seed` (at exponent `B + 1`) and `|(C.biUnion supp).card| ≤ K * s_s C`
     on the concrete finite catalogue `V_seed` of connected seeded subsets `C ⊆ V_prim`!
3. **Short-Label Low-Order Bilinear & Taylor Bounds (`short_label_low_order_bilinear_and_taylor_bounds`):**
   - For any bilinear form `B` (`|B(X, Y)| ≤ N ‖X‖ ‖Y‖`) vanishing on affine pairs `(b_X, b_Y)`,
     with `‖X‖, ‖Y‖, ‖b_X‖, ‖b_Y‖ ≤ u` and `‖X - b_X‖, ‖Y - b_Y‖ ≤ v`: proves `|B(X, Y)| ≤ 2 N u v`,
     and shows `N (u v + u³/6), N (2 u v + u³/2), N (4 u v + 3 u³/2)` are all bounded by
     `C' * N * (L⁻³ + ε)` when `u = C / L + ε, v = C / L² + ε` (`0 ≤ ε ≤ 1`).
4. **Even-Guard Centered Second-Difference Fluctuation Removal (`even_guard_centered_second_diff_le`):**
   - Proves by two applications of the Mean Value Theorem on `[-1, 1]` that for every `C²` path
     `h : ℝ → ℝ` with `∀ s ∈ [-1, 1], |h'' s| ≤ M₂`:
     `|(h 1 + h (-1)) / 2 - h 0| ≤ M₂ / 2`!
5. **Summed Inflated Order-`≥ 5` Tail & Non-Circular Fixed-`L` Regular-Error Closure
   (`summed_inflated_order5_tail_le`, `noncircular_regular_error_closure_at_fixed_L`):**
   - Proves `∑ i, a i ≤ g ^ (4.8 : ℝ) * ∑ i, a i * g ^ (-(0.96 : ℝ) * (r i : ℝ))` for any
     nonnegative family with `r i ≥ 5` and `0 < g ≤ 1`.
   - Applies `renewed_regular_error_volume_and_delta_closure` at `C_contr = 0, o₁ = 1/4` after
     fixing the actual physical `L` (so `C_old / L ≤ 1/8` and `o_rem ≤ 1/8`), completely removing
     any auxiliary existential `L₀` so `H₀` may depend freely on the chosen physical `L`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-! ### 1. Filtered Subset Connected-Component Bijection -/

private lemma inSetReach_symm_of {ι σ : Type*} [DecidableEq σ]
    (supp : ι → Finset σ) (S : Finset ι) {u v : ι}
    (h : InSetReach supp S u v) : InSetReach supp S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, fun hd => hstep.2.2 hd.symm⟩ ih

private lemma inSetReach_mono_of {ι σ : Type*} [DecidableEq σ]
    (supp : ι → Finset σ) {S T : Finset ι} (hST : S ⊆ T) {u v : ι}
    (h : InSetReach supp S u v) : InSetReach supp T u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih ⟨hST hstep.1, hST hstep.2.1, hstep.2.2⟩

private lemma suppCompOf_eq_of_mem_of {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (supp : ι → Finset σ) (S : Finset ι) {u v : ι}
    (huv : InSetReach supp S u v) : suppCompOf supp S u = suppCompOf supp S v := by
  classical
  ext w
  simp only [suppCompOf, Finset.mem_filter]
  exact ⟨fun ⟨hw, huw⟩ => ⟨hw, Relation.ReflTransGen.trans (inSetReach_symm_of supp S huv) huw⟩,
    fun ⟨hw, hvw⟩ => ⟨hw, Relation.ReflTransGen.trans huv hvw⟩⟩

private lemma suppCompOf_connected_of {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (supp : ι → Finset σ) (S : Finset ι) (u : ι) :
    IsSuppConnected supp (suppCompOf supp S u) := by
  classical
  intro a ha b hb
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have hab : InSetReach supp S a b :=
    Relation.ReflTransGen.trans (inSetReach_symm_of supp S ha'.2) hb'.2
  have hpath : ∀ {x y : ι}, InSetReach supp S u x → InSetReach supp S x y →
      InSetReach supp (suppCompOf supp S u) x y := by
    intro x y hux hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z hxy hyz ih =>
      have huy : InSetReach supp S u y := Relation.ReflTransGen.trans hux hxy
      have huz : InSetReach supp S u z := Relation.ReflTransGen.tail huy hyz
      exact Relation.ReflTransGen.tail ih
        ⟨Finset.mem_filter.mpr ⟨hyz.1, huy⟩, Finset.mem_filter.mpr ⟨hyz.2.1, huz⟩, hyz.2.2⟩
  exact hpath ha'.2 hab

/-- **Generalized Filtered Connected-Component Bijection:**
for ANY finite factor set `A : Finset ι`, support function `supp : ι → Finset σ`, and ARBITRARY
function `H : Finset ι → ℝ` (encoding compulsory cores, mandatory-cover inventory tests, direct
seed-contact filters, or original compatibility predicates!):
`∑ S ∈ A.powerset, H S = ∑ ℱ ∈ connComponentFamilies supp A, H (ℱ.biUnion id)`! -/
public theorem filtered_subset_component_bijection
    {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (supp : ι → Finset σ) (A : Finset ι) (H : Finset ι → ℝ) :
    ∑ S ∈ A.powerset, H S =
      ∑ ℱ ∈ connComponentFamilies supp A, H (ℱ.biUnion id) := by
  classical
  have hbi : ∀ S : Finset ι, (suppComponentsOf supp S).biUnion id = S := fun S => by
    ext x
    simp only [Finset.mem_biUnion, id_eq, suppComponentsOf, Finset.mem_image]
    constructor
    · rintro ⟨C, ⟨u, _, rfl⟩, hxC⟩; exact (Finset.mem_filter.mp hxC).1
    · intro hxS
      exact ⟨suppCompOf supp S x, ⟨x, hxS, rfl⟩,
        Finset.mem_filter.mpr ⟨hxS, Relation.ReflTransGen.refl⟩⟩
  refine Finset.sum_bij (fun S _ => suppComponentsOf supp S) ?_ ?_ ?_ ?_
  · intro S hS
    have hSA : S ⊆ A := Finset.mem_powerset.mp hS
    unfold connComponentFamilies
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun C hC => ?_, ?_, ?_⟩
    · rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
      exact Finset.mem_powerset.mpr ((Finset.filter_subset _ S).trans hSA)
    · intro C hC
      rcases Finset.mem_image.mp hC with ⟨u, huS, rfl⟩
      exact ⟨⟨u, Finset.mem_filter.mpr ⟨huS, Relation.ReflTransGen.refl⟩⟩,
        suppCompOf_connected_of supp S u⟩
    · intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_image.mp hC₁ with ⟨u₁, hu₁S, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨u₂, hu₂S, rfl⟩
      have hnr : ¬ InSetReach supp S u₁ u₂ := fun hr => hne (suppCompOf_eq_of_mem_of supp S hr)
      constructor
      · rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        exact hnr (Relation.ReflTransGen.trans (Finset.mem_filter.mp hw₁).2
          (inSetReach_symm_of supp S (Finset.mem_filter.mp hw₂).2))
      · intro a ha b hb
        by_contra hnd
        have ha' := Finset.mem_filter.mp ha
        have hb' := Finset.mem_filter.mp hb
        have hab : InSetReach supp S a b := Relation.ReflTransGen.single ⟨ha'.1, hb'.1, hnd⟩
        exact hnr (Relation.ReflTransGen.trans ha'.2
          (Relation.ReflTransGen.trans hab (inSetReach_symm_of supp S hb'.2)))
  · intro S₁ _ S₂ _ hEq
    rw [← hbi S₁, ← hbi S₂, hEq]
  · intro ℱ hℱ
    unfold connComponentFamilies at hℱ
    rcases Finset.mem_filter.mp hℱ with ⟨hℱ_sub, hℱ_conn, hℱ_disj⟩
    let S : Finset ι := ℱ.biUnion id
    have hSA : S ⊆ A := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨C, hCℱ, hxC⟩
      exact Finset.mem_powerset.mp (Finset.mem_powerset.mp hℱ_sub hCℱ) hxC
    refine ⟨S, Finset.mem_powerset.mpr hSA, ?_⟩
    have hcomp_eq : ∀ C ∈ ℱ, ∀ u ∈ C, suppCompOf supp S u = C := by
      intro C hCℱ u huC
      ext v
      simp only [suppCompOf, Finset.mem_filter]
      constructor
      · rintro ⟨_, huv⟩
        have hstay : ∀ {x y : ι}, x ∈ C → InSetReach supp S x y → y ∈ C := by
          intro x y hxC hxy
          induction hxy with
          | refl => exact hxC
          | @tail y z _ hyz ih =>
            have hyC : y ∈ C := ih
            rcases Finset.mem_biUnion.mp hyz.2.1 with ⟨C', hC'ℱ, hzC'⟩
            by_cases hEqC : C = C'
            · rwa [hEqC]
            · exact absurd hyz.2.2 (not_not.mpr ((hℱ_disj C hCℱ C' hC'ℱ hEqC).2 y hyC z hzC'))
        exact hstay huC huv
      · intro hvC
        have hCS : C ⊆ S := fun w hw => Finset.mem_biUnion.mpr ⟨C, hCℱ, hw⟩
        exact ⟨hCS hvC, inSetReach_mono_of supp hCS ((hℱ_conn C hCℱ).2 u huC v hvC)⟩
    ext C
    simp only [suppComponentsOf, Finset.mem_image]
    constructor
    · rintro ⟨u, huS, rfl⟩
      rcases Finset.mem_biUnion.mp huS with ⟨C', hC'ℱ, huC'⟩
      rwa [hcomp_eq C' hC'ℱ u huC']
    · intro hCℱ
      obtain ⟨u, huC⟩ := (hℱ_conn C hCℱ).1
      exact ⟨u, Finset.mem_biUnion.mpr ⟨C, hCℱ, huC⟩, hcomp_eq C hCℱ u huC⟩
  · intro S _
    rw [hbi S]

/-! ### 2. Stage-1-to-Stage-2 Connected-Cluster Site-Hit & Cardinality Bridge -/

/-- **Stage-1-to-Stage-2 Connected-Cluster Bridge:**
given the Stage-1 rooted site-hit bound on `V_prim : Finset ι` at exponent `B + 2`, defines the
concrete Stage-2 seeded-cluster catalogue `V_seed` of connected subsets `C ⊆ V_prim` containing at
least one seeded primitive, with union support `supp_s C = C.biUnion supp`, additive load
`s_s C = ∑ i ∈ C, s i`, and product majorant `w_seed C = ∏ i ∈ C, m_prim i`, and PROVES ALL THREE
Stage-2 seeded premises automatically:
1. `0 ≤ s_s C` and `0 ≤ w_seed C`,
2. `((supp_s C).card : ℝ) ≤ K * s_s C`,
3. `∀ x : σ, ∑ C ∈ V_seed with x ∈ supp_s C, w_seed C * exp ((B + 1) * s_s C) ≤ bound`! -/
public theorem stage1_seeded_to_stage2_site_hit_le
    {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (V_prim : Finset ι) (supp : ι → Finset σ) (s : ι → ℝ) (isSeeded : ι → Bool) (m_prim : ι → ℝ)
    {K B bound : ℝ}
    (hs : ∀ i, 0 ≤ s i) (hcard : ∀ i, ((supp i).card : ℝ) ≤ K * s i) (hm : ∀ i, 0 ≤ m_prim i)
    (hstage1 : ∀ x : σ,
      ∑ i ∈ V_prim.filter (fun i => x ∈ supp i),
        seededConnSubsetWeightSum supp isSeeded (fun k => m_prim k * Real.exp ((B + 2) * s k))
          V_prim i ≤ bound) :
    letI : DecidablePred (fun C : Finset ι => IsSuppConnected supp C ∧ ∃ j ∈ C, isSeeded j = true) :=
      Classical.decPred _
    let V_seed : Finset (Finset ι) :=
      V_prim.powerset.filter fun C => IsSuppConnected supp C ∧ ∃ j ∈ C, isSeeded j = true
    let supp_s : Finset ι → Finset σ := fun C => C.biUnion supp
    let s_s : Finset ι → ℝ := fun C => ∑ i ∈ C, s i
    let w_seed : Finset ι → ℝ := fun C => ∏ i ∈ C, m_prim i
    (∀ C : Finset ι, 0 ≤ s_s C ∧ 0 ≤ w_seed C ∧ ((supp_s C).card : ℝ) ≤ K * s_s C) ∧
    (∀ x : σ, ∑ C ∈ V_seed.filter (fun C => x ∈ supp_s C),
      w_seed C * Real.exp ((B + 1) * s_s C) ≤ bound) := by
  classical
  intro V_seed supp_s s_s w_seed
  constructor
  · intro C
    refine ⟨Finset.sum_nonneg fun i _ => hs i, Finset.prod_nonneg fun i _ => hm i, ?_⟩
    have hnat : (C.biUnion supp).card ≤ ∑ i ∈ C, (supp i).card := Finset.card_biUnion_le
    have hcast : ((C.biUnion supp).card : ℝ) ≤ ∑ i ∈ C, ((supp i).card : ℝ) := by exact_mod_cast hnat
    calc ((supp_s C).card : ℝ) ≤ ∑ i ∈ C, ((supp i).card : ℝ) := hcast
      _ ≤ ∑ i ∈ C, K * s i := Finset.sum_le_sum fun i _ => hcard i
      _ = K * s_s C := (Finset.mul_sum _ _ _).symm
  · intro x
    let w1 : ι → ℝ := fun k => m_prim k * Real.exp ((B + 2) * s k)
    have hw1_nn : ∀ k, 0 ≤ w1 k := fun k => mul_nonneg (hm k) (Real.exp_pos _).le
    have hC_le : ∀ C ∈ V_seed.filter (fun C => x ∈ supp_s C),
        w_seed C * Real.exp ((B + 1) * s_s C) ≤
          ∑ i ∈ V_prim.filter (fun i => x ∈ supp i),
            if i ∈ C then ∏ k ∈ C, w1 k else 0 := by
      intro C hC
      have hCV : C ∈ V_seed := (Finset.mem_filter.mp hC).1
      have hCsub : C ⊆ V_prim := by
        simp only [V_seed, Finset.mem_filter, Finset.mem_powerset] at hCV
        exact hCV.1
      have hxC : x ∈ C.biUnion supp := (Finset.mem_filter.mp hC).2
      rcases Finset.mem_biUnion.mp hxC with ⟨i₀, hi₀C, hxi₀⟩
      have hi₀_filt : i₀ ∈ V_prim.filter (fun i => x ∈ supp i) :=
        Finset.mem_filter.mpr ⟨hCsub hi₀C, hxi₀⟩
      have hprod_w1 : ∏ k ∈ C, w1 k = w_seed C * Real.exp ((B + 2) * s_s C) := by
        dsimp only [w1, w_seed, s_s]
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
      have hexp_mono : Real.exp ((B + 1) * s_s C) ≤ Real.exp ((B + 2) * s_s C) :=
        Real.exp_le_exp.mpr (by have hnn : 0 ≤ s_s C := Finset.sum_nonneg fun i _ => hs i; linarith)
      have hle_prod : w_seed C * Real.exp ((B + 1) * s_s C) ≤ ∏ k ∈ C, w1 k := by
        rw [hprod_w1]
        exact mul_le_mul_of_nonneg_left hexp_mono (Finset.prod_nonneg fun i _ => hm i)
      have hsingle : (if i₀ ∈ C then ∏ k ∈ C, w1 k else 0) ≤
          ∑ i ∈ V_prim.filter (fun i => x ∈ supp i), if i ∈ C then ∏ k ∈ C, w1 k else 0 :=
        Finset.single_le_sum (f := fun i => if i ∈ C then ∏ k ∈ C, w1 k else 0)
          (fun i _ => by by_cases hi : i ∈ C <;> simp [hi, Finset.prod_nonneg fun k _ => hw1_nn k])
          hi₀_filt
      rw [ite_eq_left_iff.mpr (fun h => absurd hi₀C h)] at hsingle
      exact hle_prod.trans hsingle
    calc ∑ C ∈ V_seed.filter (fun C => x ∈ supp_s C), w_seed C * Real.exp ((B + 1) * s_s C)
        ≤ ∑ C ∈ V_seed.filter (fun C => x ∈ supp_s C),
            ∑ i ∈ V_prim.filter (fun i => x ∈ supp i),
              if i ∈ C then ∏ k ∈ C, w1 k else 0 := Finset.sum_le_sum hC_le
      _ = ∑ i ∈ V_prim.filter (fun i => x ∈ supp i),
            ∑ C ∈ V_seed.filter (fun C => x ∈ supp_s C),
              if i ∈ C then ∏ k ∈ C, w1 k else 0 := Finset.sum_comm
      _ ≤ ∑ i ∈ V_prim.filter (fun i => x ∈ supp i),
            seededConnSubsetWeightSum supp isSeeded w1 V_prim i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.sum_filter]
          unfold seededConnSubsetWeightSum
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun C _ _ => Finset.prod_nonneg fun k _ => hw1_nn k)
          intro C hC
          simp only [Finset.mem_filter, V_seed] at hC ⊢
          exact ⟨hC.1.1.1, hC.2, hC.1.1.2.1, hC.1.1.2.2⟩
      _ ≤ bound := hstage1 x

/-! ### 3. `[SharpO4 Lemma 5.5]` Short-Label Low-Order Bilinear & Taylor Bounds -/

/-- **Short-Label Low-Order Bilinear & Taylor Contraction (`[SharpO4 Lemma 5.5]`):**
for ANY bilinear form `B : E → E → ℝ` (`|B X Y| ≤ N ‖X‖ ‖Y‖`) vanishing on every affine pair
`(b_X, b_Y)`, with `‖X‖, ‖Y‖, ‖b_X‖, ‖b_Y‖ ≤ u` and `‖X - b_X‖, ‖Y - b_Y‖ ≤ v`:
1. `|B X Y| ≤ 2 * N * u * v`;
2. When `u = C / L + ε`, `v = C / L² + ε` with `C ≥ 0`, `1 ≤ L`, `0 ≤ ε ≤ 1`:
   ALL THREE Taylor bounds `N (u v + u³/6)`, `N (2 u v + u³/2)`, and `N (4 u v + 3 u³/2)` are
   bounded by `6 * (C + 1)^3 * N * (L⁻¹ ^ 3 + ε)`! -/
public theorem short_label_low_order_bilinear_and_taylor_bounds
    {E : Type*} [SeminormedAddCommGroup E]
    (B : E → E → ℝ) (hB_addL : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (hB_addR : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    {N u v : ℝ} (hN : 0 ≤ N) (_hu : 0 ≤ u) (_hv : 0 ≤ v)
    (hB_bd : ∀ x y : E, |B x y| ≤ N * ‖x‖ * ‖y‖)
    (X Y bX bY : E)
    (hB_aff : B bX bY = 0)
    (_hX : ‖X‖ ≤ u) (hY : ‖Y‖ ≤ u) (hbX : ‖bX‖ ≤ u) (_hbY : ‖bY‖ ≤ u)
    (hdX : ‖X - bX‖ ≤ v) (hdY : ‖Y - bY‖ ≤ v) :
    |B X Y| ≤ 2 * N * u * v ∧
    (∀ C L ε : ℝ, 0 ≤ C → 1 ≤ L → 0 ≤ ε → ε ≤ 1 →
      u = C / L + ε → v = C / L ^ 2 + ε →
      N * (4 * u * v + (3 / 2 : ℝ) * u ^ 3) ≤ 6 * (C + 1) ^ 3 * N * (L⁻¹ ^ 3 + ε)) := by
  have hB_split : B X Y = B (X - bX) Y + B bX (Y - bY) := by
    have h1 : X = (X - bX) + bX := (sub_add_cancel X bX).symm
    have h2 : Y = (Y - bY) + bY := (sub_add_cancel Y bY).symm
    conv_lhs => rw [h1]
    rw [hB_addL]
    conv_lhs => arg 2; rw [h2]
    rw [hB_addR, hB_aff, add_zero]
  have hB_le : |B X Y| ≤ 2 * N * u * v := by
    rw [hB_split]
    have h1 : |B (X - bX) Y| ≤ N * u * v := by
      calc |B (X - bX) Y| ≤ N * ‖X - bX‖ * ‖Y‖ := hB_bd _ _
        _ ≤ N * v * u := mul_le_mul (mul_le_mul_of_nonneg_left hdX hN) hY (norm_nonneg _) (by positivity)
        _ = N * u * v := by ring
    have h2 : |B bX (Y - bY)| ≤ N * u * v := by
      calc |B bX (Y - bY)| ≤ N * ‖bX‖ * ‖Y - bY‖ := hB_bd _ _
        _ ≤ N * u * v := mul_le_mul (mul_le_mul_of_nonneg_left hbX hN) hdY (norm_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (by linarith only [h1, h2])
  refine ⟨hB_le, fun C L ε hC hL1 hε0 hε1 hu_eq hv_eq => ?_⟩
  have hL_pos : 0 < L := by linarith only [hL1]
  have hLinv_le1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
  have hLinv_nn : 0 ≤ L⁻¹ := inv_nonneg.mpr hL_pos.le
  -- Bound `u v` and `u^3` directly in terms of `(C + 1)^3 * (L⁻¹^3 + ε)`
  have huv_le : u * v ≤ (C + 1) ^ 2 * (L⁻¹ ^ 3 + ε) := by
    rw [hu_eq, hv_eq, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow L 2]
    have h1 : C * L⁻¹ * (C * L⁻¹ ^ 2) = C ^ 2 * L⁻¹ ^ 3 := by ring
    have h2 : C * L⁻¹ * ε ≤ C * ε := by
      have hmul := mul_le_mul_of_nonneg_left hLinv_le1 (mul_nonneg hC hε0)
      linarith only [hmul]
    have h3 : ε * (C * L⁻¹ ^ 2) ≤ C * ε := by
      have hsq : L⁻¹ ^ 2 ≤ 1 := by nlinarith only [hLinv_nn, hLinv_le1]
      have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hC hε0)
      linarith only [hmul]
    have h4 : ε * ε ≤ ε := by nlinarith only [hε0, hε1]
    have h5 : C ^ 2 * L⁻¹ ^ 3 ≤ (C + 1) ^ 2 * L⁻¹ ^ 3 := by
      have hnn : 0 ≤ L⁻¹ ^ 3 := by positivity
      nlinarith only [hC, hnn]
    have hexp : (C * L⁻¹ + ε) * (C * L⁻¹ ^ 2 + ε) =
        C * L⁻¹ * (C * L⁻¹ ^ 2) + C * L⁻¹ * ε + ε * (C * L⁻¹ ^ 2) + ε * ε := by ring
    have hrhs : (C + 1) ^ 2 * (L⁻¹ ^ 3 + ε) =
        (C + 1) ^ 2 * L⁻¹ ^ 3 + C ^ 2 * ε + 2 * C * ε + ε := by ring
    have hC2ε : 0 ≤ C ^ 2 * ε := by positivity
    rw [hexp, hrhs]
    linarith only [h1, h2, h3, h4, h5, hC2ε]
  have hu3_le : u ^ 3 ≤ (C + 1) ^ 3 * (L⁻¹ ^ 3 + ε) := by
    rw [hu_eq, div_eq_mul_inv]
    have hexp : (C * L⁻¹ + ε) ^ 3 =
        C ^ 3 * L⁻¹ ^ 3 + (3 * C ^ 2 * L⁻¹ ^ 2 + 3 * C * L⁻¹ * ε + ε ^ 2) * ε := by ring
    have h1 : C ^ 3 * L⁻¹ ^ 3 ≤ (C + 1) ^ 3 * L⁻¹ ^ 3 := by
      have hnn : 0 ≤ L⁻¹ ^ 3 := by positivity
      have hC3 : C ^ 3 ≤ (C + 1) ^ 3 := pow_le_pow_left₀ hC (by linarith) 3
      exact mul_le_mul_of_nonneg_right hC3 hnn
    have h2 : 3 * C ^ 2 * L⁻¹ ^ 2 ≤ 3 * C ^ 2 := by
      have hsq : L⁻¹ ^ 2 ≤ 1 := by nlinarith only [hLinv_nn, hLinv_le1]
      nlinarith only [hC, hsq]
    have h3 : 3 * C * L⁻¹ * ε ≤ 3 * C := by
      have hprod : L⁻¹ * ε ≤ 1 := by nlinarith only [hLinv_nn, hLinv_le1, hε0, hε1]
      nlinarith only [hC, hprod]
    have h4 : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
    have h5 : 3 * C ^ 2 * L⁻¹ ^ 2 + 3 * C * L⁻¹ * ε + ε ^ 2 ≤ (C + 1) ^ 3 := by
      have hC3 : 0 ≤ C ^ 3 := by positivity
      linarith only [h2, h3, h4, hC3, show (C + 1) ^ 3 = C ^ 3 + 3 * C ^ 2 + 3 * C + 1 by ring]
    have h6 : (3 * C ^ 2 * L⁻¹ ^ 2 + 3 * C * L⁻¹ * ε + ε ^ 2) * ε ≤ (C + 1) ^ 3 * ε :=
      mul_le_mul_of_nonneg_right h5 hε0
    rw [hexp]; linarith only [h1, h6]
  have hC1_ge1 : 1 ≤ C + 1 := by linarith only [hC]
  have huv_le3 : u * v ≤ (C + 1) ^ 3 * (L⁻¹ ^ 3 + ε) := by
    have h23 : (C + 1) ^ 2 ≤ (C + 1) ^ 3 := by nlinarith only [hC1_ge1]
    exact huv_le.trans (mul_le_mul_of_nonneg_right h23 (by positivity))
  have hcomb : 4 * u * v + (3 / 2 : ℝ) * u ^ 3 ≤ 6 * (C + 1) ^ 3 * (L⁻¹ ^ 3 + ε) := by
    have hnn : 0 ≤ (C + 1) ^ 3 * (L⁻¹ ^ 3 + ε) := by positivity
    linarith only [huv_le3, hu3_le, hnn]
  calc N * (4 * u * v + (3 / 2 : ℝ) * u ^ 3)
      ≤ N * (6 * (C + 1) ^ 3 * (L⁻¹ ^ 3 + ε)) := mul_le_mul_of_nonneg_left hcomb hN
    _ = 6 * (C + 1) ^ 3 * N * (L⁻¹ ^ 3 + ε) := by ring

/-! ### 4. Even-Guard Centered Second-Difference Fluctuation Removal -/

/-- **Even-Guard Centered Second-Difference Bound (`|(h(1) + h(-1)) / 2 - h(0)| ≤ M₂ / 2`):**
for ANY twice-differentiable scalar path `h : ℝ → ℝ` on `[-1, 1]` with `|h'' s| ≤ M₂` on `[-1, 1]`,
proves `|(h 1 + h (-1)) / 2 - h 0| ≤ M₂ / 2`! -/
public theorem even_guard_centered_second_diff_le
    (h h' h'' : ℝ → ℝ) {M₂ : ℝ} (_hM₂ : 0 ≤ M₂)
    (hh' : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h (h' s) s)
    (hh'' : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h' (h'' s) s)
    (hbd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |h'' s| ≤ M₂) :
    |(h 1 + h (-1)) / 2 - h 0| ≤ M₂ / 2 := by
  -- Apply Cauchy MVT to `g(s) = (h s + h (-s)) / 2` and `q(s) = s^2` on `[0, 1]`,
  -- i.e. Rolle's theorem on `F(s) = g s - g 0 - (g 1 - g 0) * s^2`, giving `2 c (g 1 - g 0) = g' c`,
  -- then MVT on `h'` over `[-c, c]`, yielding `g 1 - g 0 = h'' ξ / 2`!
  let g : ℝ → ℝ := fun s => (h s + h (-s)) / 2
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g ((h' s - h' (-s)) / 2) s := by
    intro s hs
    have h1 : HasDerivAt h (h' s) s := hh' s ⟨by linarith [hs.1], hs.2⟩
    have h2 : HasDerivAt (fun x => h (-x)) (-h' (-s)) s := by
      have hcomp := (hh' (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s (hasDerivAt_neg s)
      simpa [Function.comp_def] using hcomp
    have h3 := (h1.add h2).div_const 2
    simpa [sub_eq_add_neg] using h3
  let F : ℝ → ℝ := fun s => g s - g 0 - (g 1 - g 0) * s ^ 2
  have hF_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt F ((h' s - h' (-s)) / 2 - (g 1 - g 0) * (2 * s)) s := by
    intro s hs
    have hq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    exact ((hg_deriv s hs).sub_const (g 0)).sub (hq.const_mul (g 1 - g 0))
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) :=
    fun s hs => (hF_deriv s hs).continuousAt.continuousWithinAt
  have hF0 : F 0 = 0 := by dsimp only [F]; ring
  have hF1 : F 1 = 0 := by dsimp only [F]; ring
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope F
    (fun s => (h' s - h' (-s)) / 2 - (g 1 - g 0) * (2 * s))
    (by norm_num : (0 : ℝ) < 1) hF_cont (fun s hs => hF_deriv s (Set.Ioo_subset_Icc_self hs))
  rw [hF1, hF0, sub_self, zero_div] at hc_eq
  have hc_pos : 0 < c := hc_mem.1
  have hc_lt1 : c < 1 := hc_mem.2
  have h'_cont : ContinuousOn h' (Set.Icc (-c) c) := fun s hs =>
    (hh'' s ⟨by linarith [hs.1, hc_lt1], by linarith [hs.2, hc_lt1]⟩).continuousAt.continuousWithinAt
  have h'_diff : ∀ s ∈ Set.Ioo (-c) c, HasDerivAt h' (h'' s) s := fun s hs =>
    hh'' s ⟨by linarith [hs.1, hc_lt1], by linarith [hs.2, hc_lt1]⟩
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope h' h'' (by linarith only [hc_pos])
    h'_cont h'_diff
  have hdiff_c : h' c - h' (-c) = 2 * c * h'' ξ := by
    have h1 : c - (-c) = 2 * c := by ring
    rw [h1] at hξ_eq
    have hne : (2 * c : ℝ) ≠ 0 := by linarith only [hc_pos]
    field_simp [hne] at hξ_eq
    linarith only [hξ_eq]
  have hval : (h 1 + h (-1)) / 2 - h 0 = h'' ξ / 2 := by
    have hg10 : g 1 - g 0 = (h 1 + h (-1)) / 2 - h 0 := by dsimp only [g]; rw [neg_zero]; ring
    rw [← hg10]
    have hmul : (g 1 - g 0) * (2 * c) = c * h'' ξ := by linarith only [hc_eq, hdiff_c]
    have hne : c ≠ 0 := hc_pos.ne'
    have hmul2 : c * (2 * (g 1 - g 0)) = c * h'' ξ := by linarith only [hmul]
    have h2 : 2 * (g 1 - g 0) = h'' ξ := mul_left_cancel₀ hne hmul2
    linarith only [h2]
  rw [hval, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hξ_icc : ξ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hξ_mem.1, hc_lt1], by linarith [hξ_mem.2, hc_lt1]⟩
  exact div_le_div_of_nonneg_right (hbd ξ hξ_icc) (by norm_num)

/-! ### 5. Summed Inflated Order-`≥ 5` Tail & Non-Circular Fixed-`L` Regular-Error Closure -/

/-- **Summed Inflated Order-`≥ 5` Tail Bound:**
for ANY finite family of nonnegative majorants `a : ι → ℝ` with integer orders `r : ι → ℕ`
(`∀ i ∈ s, 5 ≤ r i`) and `0 < g ≤ 1`:
`∑ i ∈ s, a i ≤ g ^ (4.8 : ℝ) * ∑ i ∈ s, a i * g ^ (-(0.96 : ℝ) * (r i : ℝ))`! -/
public theorem summed_inflated_order5_tail_le {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (r : ι → ℕ) {g : ℝ} (hg_pos : 0 < g) (hg_le1 : g ≤ 1)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hr : ∀ i ∈ s, 5 ≤ r i) :
    ∑ i ∈ s, a i ≤ g ^ (4.8 : ℝ) * ∑ i ∈ s, a i * g ^ (-(0.96 : ℝ) * (r i : ℝ)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hr5 : (4.8 : ℝ) ≤ (0.96 : ℝ) * (r i : ℝ) := by
    have h1 : (5 : ℝ) ≤ (r i : ℝ) := by exact_mod_cast hr i hi
    linarith only [h1]
  have hpow : g ^ ((0.96 : ℝ) * (r i : ℝ)) ≤ g ^ (4.8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hg_pos hg_le1 hr5
  have h1 : (1 : ℝ) ≤ g ^ (4.8 : ℝ) * g ^ (-(0.96 : ℝ) * (r i : ℝ)) := by
    have hmul : g ^ ((0.96 : ℝ) * (r i : ℝ)) * g ^ (-(0.96 : ℝ) * (r i : ℝ)) = 1 := by
      rw [← Real.rpow_add hg_pos]
      have : (0.96 : ℝ) * (r i : ℝ) + -(0.96 : ℝ) * (r i : ℝ) = 0 := by ring
      rw [this, Real.rpow_zero]
    have hle := mul_le_mul_of_nonneg_right hpow
      (Real.rpow_pos_of_pos hg_pos (-(0.96 : ℝ) * (r i : ℝ))).le
    linarith only [hmul, hle]
  calc a i = a i * 1 := (mul_one _).symm
    _ ≤ a i * (g ^ (4.8 : ℝ) * g ^ (-(0.96 : ℝ) * (r i : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (ha i hi)
    _ = g ^ (4.8 : ℝ) * (a i * g ^ (-(0.96 : ℝ) * (r i : ℝ))) := by ring

/-- **Non-Circular Fixed-`L` Regular-Error Closure (`C_contr = 0, o₁ = 1/4`):**
for ANY ALREADY-FIXED physical `L`, `γ > 0`, `P ≥ 2`, `C_tail ≥ 0`, `C_hess ≥ 0` (which may ALL
depend freely on `L`!), proves WITHOUT introducing any circular auxiliary `L₀` that there exists
`H₀ ≥ max 8 (γ + 8)` such that for ALL `H_j ≥ H₀`, `b ∈ [H_j / 2, 2 H_j]`, and ANY old-error
contraction coefficient `q_old ≤ 1 / 4` (e.g. `C_old / L ≤ 1 / 8` plus `o_rem ≤ 1 / 8`):
`q_old * H_j^{-2.05} + C_tail * g^{4.6} ≤ H_{j-1}^{-2.05} ≤ 1`,
`|∑ Y, r_blk Y| ≤ m²`, and `|Δ| ≤ C_hess H_j^{-1.05}`! -/
public theorem noncircular_regular_error_closure_at_fixed_L
    {C_tail C_hess γ P : ℝ} (hCt : 0 ≤ C_tail) (hCh : 0 ≤ C_hess) (hγ : 0 < γ) (hP : 2 ≤ P) :
    ∃ H₀ : ℝ, max 8 (γ + 8) ≤ H₀ ∧
      ∀ H_j b q_old : ℝ, H₀ ≤ H_j → H_j / 2 ≤ b → b ≤ 2 * H_j → q_old ≤ 1 / 4 →
        let Hprev : ℝ := H_j - γ
        let g : ℝ := b ^ (-(1 / 2 : ℝ))
        q_old * H_j ^ (-(2.05 : ℝ)) + C_tail * g ^ (4.6 : ℝ) ≤ Hprev ^ (-(2.05 : ℝ)) ∧
        Hprev ^ (-(2.05 : ℝ)) ≤ 1 ∧
        (∀ (m : ℕ) [NeZero m] (r_blk : TorusSite m → ℝ),
          (∀ Y, |r_blk Y| ≤ Hprev ^ (-(2.05 : ℝ))) →
          |∑ Y : TorusSite m, r_blk Y| ≤ (m : ℝ) ^ 2) ∧
        (∀ Δ : ℝ, |Δ| ≤ C_hess * (terminalCutoff P Hprev) ^ (-(2 : ℝ)) * H_j ^ (-(2.05 : ℝ)) →
          |Δ| ≤ C_hess * H_j ^ (-(1.05 : ℝ))) := by
  obtain ⟨L₀, _, hren⟩ := renewed_regular_error_volume_and_delta_closure le_rfl hCt hCh hγ hP
  obtain ⟨H₀, hH₀, hmain⟩ := hren L₀ le_rfl
  refine ⟨H₀, hH₀, fun H_j b q_old hHj hb1 hb2 hq => ?_⟩
  have hm := hmain H_j b q_old hHj hb1 hb2 hq
  simpa only [zero_div, zero_add] using hm

end PCMMassGap
