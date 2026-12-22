-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.MandatoryCover30B
public import PCMMassGap.Proofs.OneStepRenewalClosure30B
public import PCMMassGap.Proofs.BulkCanonicalOrbit30B
public import PCMMassGap.Proofs.TorusPolymerClusterCover30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-Density Renewal: Finite Connected-Set Induction, Exact Finite-Support Möbius Removal & Two-Stage Mandatory Cover Cap

Pure-Lean formalization (standard axioms `propext`, `Classical.choice`, `Quot.sound`) of four core
Section 3 (`v1.tex:1132–1278`, `[SharpO4 (5.8)–(5.9), §5.6–5.8]`) renewal mechanisms feeding into
`BlockClosurePackaging30B.RenewedStepCoreData`:

1. **Finite Connected-Set Weight Induction Without Labeled Trees (`connected_subset_weight_sum_le`):**
   - For ANY finite vertex set `V : Finset ι` with site supports `supp : ι → Finset σ`, additive
     loads `s : ι → ℝ` (`0 ≤ s i`, `|(supp i)| ≤ K * s i`), nonnegative weights `a : ι → ℝ`, and
     site-hit parameter `q ≥ 0` obeying `K * q ≤ 1` and `∀ x, ∑_{i ∈ V, x ∈ supp i} a i exp(s i) ≤ q`:
     proves by strong induction on `|V|` (deleting root `i` and selecting the least neighbor in
     each connected component of `C \ {i}`):
     `connSubsetWeightSum supp a V i ≤ a i * Real.exp (s i)`,
     and hence for EVERY prescribed site `x : σ` (even a hit exclusively on a correction far from
     every seed!):
     `∑ i ∈ V with x ∈ supp i, connSubsetWeightSum supp a V i ≤ q`!
2. **Two-Stage Compulsory-Reserve Scalar Budget (`compulsory_reserve_payment_le`,
   `two_stage_connected_cover_renewal_cap`):**
   - Pays the seed multiplier `Y = exp(p_j^{3/10})` directly from halving `c_comp → c_comp / 2`
     once `p_j ≥ max 1 (2 / c_comp)` (zero additional exponent `P` cost).
   - Verifies the two-stage scalar parameter inequalities `K * q ≤ 7/12 ≤ 1` and
     `q / Y ≤ exp(-p_j^{3/10}) ≤ exp(-p_{j-1}^{1/4})` for `q = ε * (1 + exp ε)` with `K * ε ≤ 1/4`.
3. **Exact Finite-Support Möbius Cluster Removal Formula (`finsetMobius`,
   `finsetMobius_sum_eq`, `finite_support_mobius_removal_eq`):**
   - For any set function `f : Finset σ → ℝ` on a finite site universe `σ`, defines the exact finite
     Möbius inverse `J(S) = f(S) - ∑_{T ⊂ S} J(T)`, proving `f(T) = ∑_{S ⊆ T} J(S)` and the exact
     finite removal identity `f(T \ U) - f(T) = -∑_{S ⊆ T, ¬ Disjoint S U} J(S)`.
4. **Regular-Error Volume & Remainder Contraction (`renewed_regular_error_volume_and_delta_closure`):**
   - Combines `OneStepRenewalClosure30B.regular_error_one_step_closure_and_delta_bound` with the
     volume sum `|∑ Y : TorusSite m, r_blk Y| ≤ m²` (for `|r_blk Y| ≤ H_{j-1}^{-2.05} ≤ 1`) and
     the conditional remainder bound `|Δ| ≤ C_hess H_j^{-1.05}`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-! ### 1. Finite Connected-Set Weight Induction (Zero Labeled Trees) -/

/-- Support-overlap adjacency relation on polymer/correction labels. -/
def suppAdj {ι σ : Type*} [DecidableEq σ] (supp : ι → Finset σ) (u v : ι) : Prop :=
  ¬ Disjoint (supp u) (supp v)

instance suppAdj_decidable {ι σ : Type*} [DecidableEq σ] (supp : ι → Finset σ) :
    DecidableRel (suppAdj supp) :=
  fun _ _ => inferInstanceAs (Decidable (¬ Disjoint _ _))

/-- Reflexive-transitive reachability inside a finite subset `C : Finset ι` along `suppAdj supp`. -/
def InSetReach {ι σ : Type*} [DecidableEq σ] (supp : ι → Finset σ)
    (C : Finset ι) (u v : ι) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ C ∧ y ∈ C ∧ suppAdj supp x y) u v

/-- Connectedness of a finite set `C : Finset ι` with respect to `suppAdj supp`. -/
def IsSuppConnected {ι σ : Type*} [DecidableEq σ] (supp : ι → Finset σ) (C : Finset ι) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, InSetReach supp C u v

private lemma inSetReach_symm {ι σ : Type*} [DecidableEq σ] (supp : ι → Finset σ)
    (C : Finset ι) {u v : ι} (h : InSetReach supp C u v) : InSetReach supp C v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    have hrev : InSetReach supp C _ _ :=
      Relation.ReflTransGen.single ⟨hstep.2.1, hstep.1, fun hd => hstep.2.2 hd.symm⟩
    exact Relation.ReflTransGen.trans hrev ih

private lemma inSetReach_mono {ι σ : Type*} [DecidableEq σ] (supp : ι → Finset σ)
    {C₁ C₂ : Finset ι} (hsub : C₁ ⊆ C₂) {u v : ι} (h : InSetReach supp C₁ u v) :
    InSetReach supp C₂ u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih ⟨hsub hstep.1, hsub hstep.2.1, hstep.2.2⟩

/-- Connected component of `u` inside a finite subset `D : Finset ι` under `suppAdj supp`. -/
noncomputable def suppComp {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (supp : ι → Finset σ) (D : Finset ι) (u : ι) : Finset ι :=
  letI := Classical.decPred (InSetReach supp D u)
  D.filter (fun v => InSetReach supp D u v)

private lemma mem_suppComp_iff {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (supp : ι → Finset σ) (D : Finset ι) (u v : ι) :
    v ∈ suppComp supp D u ↔ v ∈ D ∧ InSetReach supp D u v := by
  unfold suppComp; simp

private lemma suppComp_subset {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (supp : ι → Finset σ) (D : Finset ι) (u : ι) : suppComp supp D u ⊆ D := by
  intro v hv; exact ((mem_suppComp_iff supp D u v).mp hv).1

private lemma self_mem_suppComp {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (supp : ι → Finset σ) {D : Finset ι} {u : ι} (hu : u ∈ D) :
    u ∈ suppComp supp D u :=
  (mem_suppComp_iff supp D u u).mpr ⟨hu, Relation.ReflTransGen.refl⟩

private lemma suppComp_eq_of_mem {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (supp : ι → Finset σ) {D : Finset ι} {u v : ι} (hv : v ∈ suppComp supp D u) :
    suppComp supp D v = suppComp supp D u := by
  have huv : InSetReach supp D u v := ((mem_suppComp_iff supp D u v).mp hv).2
  ext w
  rw [mem_suppComp_iff, mem_suppComp_iff]
  exact ⟨fun ⟨hw, hvw⟩ => ⟨hw, Relation.ReflTransGen.trans huv hvw⟩,
    fun ⟨hw, huw⟩ => ⟨hw, Relation.ReflTransGen.trans (inSetReach_symm supp D huv) huw⟩⟩

private lemma suppComp_isSuppConnected {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (supp : ι → Finset σ) (D : Finset ι) (u : ι) :
    IsSuppConnected supp (suppComp supp D u) := by
  intro x hx y hy
  have hreach : InSetReach supp D x y :=
    Relation.ReflTransGen.trans (inSetReach_symm supp D ((mem_suppComp_iff supp D u x).mp hx).2)
      ((mem_suppComp_iff supp D u y).mp hy).2
  -- Every vertex along a `D`-path starting from `x ∈ suppComp supp D u` stays inside `suppComp supp D u`!
  have hstay : ∀ z, InSetReach supp D x z → InSetReach supp (suppComp supp D u) x z := by
    intro z hz
    induction hz with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b hxa hab ih =>
      have ha_mem : a ∈ suppComp supp D u :=
        (mem_suppComp_iff supp D u a).mpr ⟨hab.1,
          Relation.ReflTransGen.trans ((mem_suppComp_iff supp D u x).mp hx).2 hxa⟩
      have hb_mem : b ∈ suppComp supp D u :=
        (mem_suppComp_iff supp D u b).mpr ⟨hab.2.1,
          Relation.ReflTransGen.trans ((mem_suppComp_iff supp D u x).mp hx).2
            (Relation.ReflTransGen.tail hxa hab)⟩
      exact Relation.ReflTransGen.tail ih ⟨ha_mem, hb_mem, hab.2.2⟩
  exact hstay y hreach

/-- Every connected component of `C.erase i` (for a connected set `C ∋ i`) contains at least one
neighbor of `i`! -/
private lemma suppComp_erase_has_neighbor {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (supp : ι → Finset σ) {C : Finset ι} {i u : ι}
    (hconn : IsSuppConnected supp C) (hi : i ∈ C) (hu : u ∈ C.erase i) :
    ∃ j ∈ suppComp supp (C.erase i) u, suppAdj supp i j := by
  have huC : u ∈ C := Finset.mem_of_mem_erase hu
  have hreach : InSetReach supp C i u := hconn i hi u huC
  -- Walk backward along `InSetReach supp C i u`: find the last exit from `i`!
  have hstep : ∀ v, v ≠ i → InSetReach supp C i v →
      ∃ j ∈ C.erase i, suppAdj supp i j ∧ InSetReach supp (C.erase i) j v := by
    intro v hvi hrv
    induction hrv with
    | refl => exact absurd rfl hvi
    | @tail a b hia hab ih =>
      by_cases hai : a = i
      · subst hai
        refine ⟨b, Finset.mem_erase.mpr ⟨hvi, hab.2.1⟩, hab.2.2, Relation.ReflTransGen.refl⟩
      · obtain ⟨j, hj, hij, hja⟩ := ih hai
        refine ⟨j, hj, hij, Relation.ReflTransGen.tail hja
          ⟨Finset.mem_erase.mpr ⟨hai, hab.1⟩, Finset.mem_erase.mpr ⟨hvi, hab.2.1⟩, hab.2.2⟩⟩
  obtain ⟨j, hj, hij, hju⟩ := hstep u (Finset.ne_of_mem_erase hu) hreach
  exact ⟨j, (mem_suppComp_iff supp (C.erase i) u j).mpr ⟨hj, inSetReach_symm supp (C.erase i) hju⟩, hij⟩

/-- Total weight of all connected subsets `C ⊆ V` containing root `i`:
`connSubsetWeightSum supp a V i = ∑_{C ⊆ V, i ∈ C, connected} ∏_{u ∈ C} a u`. -/
noncomputable def connSubsetWeightSum {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (supp : ι → Finset σ) (a : ι → ℝ) (V : Finset ι) (i : ι) : ℝ :=
  letI := Classical.decPred (IsSuppConnected supp)
  ∑ C ∈ V.powerset.filter (fun C => i ∈ C ∧ IsSuppConnected supp C), ∏ u ∈ C, a u

/-- **Finite Connected-Set Weight Induction (Zero Labeled Trees):**
for ANY finite universe `V : Finset ι` (`[Fintype ι]`), supports `supp : ι → Finset σ`,
additive loads `s : ι → ℝ` (`0 ≤ s i`, `(supp i).card ≤ K * s i`), nonnegative weights `a : ι → ℝ`,
and `q ≥ 0` with `K * q ≤ 1` and site-hit bound `∀ x, ∑_{i ∈ V, x ∈ supp i} a i * exp(s i) ≤ q`:
1. Root bound: for EVERY `i ∈ V`, `connSubsetWeightSum supp a V i ≤ a i * Real.exp (s i)`.
2. Site-hit bound: for EVERY site `x : σ`,
   `∑ i ∈ V.filter (fun i => x ∈ supp i), connSubsetWeightSum supp a V i ≤ q`! -/
public theorem connected_subset_weight_sum_le {ι σ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq σ]
    (supp : ι → Finset σ) (s a : ι → ℝ) {K q : ℝ}
    (_hK : 0 ≤ K) (hq : 0 ≤ q) (hKq : K * q ≤ 1)
    (hs_nn : ∀ i, 0 ≤ s i) (ha_nn : ∀ i, 0 ≤ a i)
    (hcard : ∀ i, ((supp i).card : ℝ) ≤ K * s i)
    (V : Finset ι)
    (hsite : ∀ x : σ, ∑ i ∈ V.filter (fun i => x ∈ supp i), a i * Real.exp (s i) ≤ q) :
    (∀ i ∈ V, connSubsetWeightSum supp a V i ≤ a i * Real.exp (s i)) ∧
    (∀ x : σ, ∑ i ∈ V.filter (fun i => x ∈ supp i), connSubsetWeightSum supp a V i ≤ q) := by
  classical
  -- Fix a total order on `ι` via `eOrd : ι ≃ Fin (Fintype.card ι)`
  let eOrd : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  -- Prove the root bound by strong induction on `n = V.card`!
  have hmain : ∀ (n : ℕ) (W : Finset ι), W.card ≤ n →
      (∀ x : σ, ∑ i ∈ W.filter (fun i => x ∈ supp i), a i * Real.exp (s i) ≤ q) →
      ∀ i ∈ W, connSubsetWeightSum supp a W i ≤ a i * Real.exp (s i) := by
    intro n
    induction n with
    | zero =>
      intro W hW _ i hi
      have h0 : W = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hW)
      subst h0; exact absurd hi (Finset.notMem_empty i)
    | succ m ih =>
      intro W hW hsiteW i hiW
      let W' : Finset ι := W.erase i
      have hW'_card : W'.card ≤ m := by
        have h1 : W'.card + 1 = W.card := Finset.card_erase_add_one hiW
        omega
      have hsiteW' : ∀ x : σ, ∑ j ∈ W'.filter (fun j => x ∈ supp j), a j * Real.exp (s j) ≤ q := by
        intro x
        have hsub : W'.filter (fun j => x ∈ supp j) ⊆ W.filter (fun j => x ∈ supp j) :=
          Finset.filter_subset_filter _ (Finset.erase_subset i W)
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun j _ _ => mul_nonneg (ha_nn j) (Real.exp_pos _).le)).trans (hsiteW x)
      let N_i : Finset ι := W'.filter (fun j => suppAdj supp i j)
      -- Step 1: Injection from connected `C ⊆ W` (`i ∈ C`) into `∏_{j ∈ N_i} (1 + connSubsetWeightSum W' j)`!
      let S_root : Finset (Finset ι) := W.powerset.filter (fun C => i ∈ C ∧ IsSuppConnected supp C)
      let choiceOf : (j : ι) → Finset (Finset ι) := fun j =>
        insert (∅ : Finset ι) (W'.powerset.filter (fun D => j ∈ D ∧ IsSuppConnected supp D))
      -- Weight of a choice `D ∈ choiceOf j` is `∏ u ∈ D, a u` (which equals `1` at `D = ∅`!)
      have hchoice_sum : ∀ j ∈ N_i,
          ∑ D ∈ choiceOf j, (∏ u ∈ D, a u) = 1 + connSubsetWeightSum supp a W' j := by
        intro j _
        have hnot : (∅ : Finset ι) ∉ W'.powerset.filter (fun D => j ∈ D ∧ IsSuppConnected supp D) := by
          simp
        dsimp only [choiceOf, connSubsetWeightSum]
        rw [Finset.sum_insert hnot, Finset.prod_empty]
      -- Expand `∏_{j ∈ N_i} (1 + connSubsetWeightSum W' j)` as sum over `f ∈ Fintype.piFinset choiceOf`
      let ChoiceTuple := ∀ j : N_i, Finset ι
      let tupleSet : Finset ChoiceTuple := Fintype.piFinset (fun j : N_i => choiceOf j.1)
      have hprod_expand : ∏ j ∈ N_i, (1 + connSubsetWeightSum supp a W' j) =
          ∑ f ∈ tupleSet, ∏ j : N_i, ∏ u ∈ f j, a u := by
        rw [← Finset.prod_coe_sort N_i (fun j => 1 + connSubsetWeightSum supp a W' j)]
        have hcongr : ∏ j : N_i, (1 + connSubsetWeightSum supp a W' j.1) =
            ∏ j : N_i, ∑ D ∈ choiceOf j.1, (∏ u ∈ D, a u) :=
          Finset.prod_congr rfl fun j _ => (hchoice_sum j.1 j.2).symm
        rw [hcongr, Finset.prod_univ_sum]
      -- Define the injection `φ : S_root → ChoiceTuple`:
      -- for each `j ∈ N_i`, if `j ∈ C.erase i` and `j` is the `eOrd`-minimum neighbor of `i` in `suppComp supp (C.erase i) j`,
      -- set `φ C j := suppComp supp (C.erase i) j`, else `∅`!
      let isMinNbr : Finset ι → ι → Prop := fun C j =>
        j ∈ C.erase i ∧
        ∀ k ∈ suppComp supp (C.erase i) j, suppAdj supp i k → (eOrd j).1 ≤ (eOrd k).1
      let φ : Finset ι → ChoiceTuple := fun C j =>
        if isMinNbr C j.1 then suppComp supp (C.erase i) j.1 else ∅
      have hφ_mem : ∀ C ∈ S_root, φ C ∈ tupleSet := by
        intro C hC
        have hC_sub : C ⊆ W := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
        rw [Fintype.mem_piFinset]
        intro j
        dsimp only [φ, choiceOf]
        split_ifs with hmin
        · refine Finset.mem_insert_of_mem ?_
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨(suppComp_subset supp (C.erase i) j.1).trans (Finset.erase_subset_erase i hC_sub),
            self_mem_suppComp supp hmin.1, suppComp_isSuppConnected supp (C.erase i) j.1⟩
        · exact Finset.mem_insert_self _ _
      -- Key recovery property: `C.erase i = biUnion univ (φ C)` AND the nonzero pieces are pairwise disjoint!
      have hφ_disj : ∀ C ∈ S_root,
          Set.PairwiseDisjoint ((Finset.univ : Finset N_i) : Set N_i) (φ C) := by
        intro C _ j₁ _ j₂ _ hne
        rw [Function.onFun]
        dsimp only [φ]
        split_ifs with h1 h2
        · rw [Finset.disjoint_left]
          intro u hu1 hu2
          have hcomp_eq : suppComp supp (C.erase i) j₁.1 = suppComp supp (C.erase i) j₂.1 := by
            rw [← suppComp_eq_of_mem supp hu1, suppComp_eq_of_mem supp hu2]
          have hj2_in1 : j₂.1 ∈ suppComp supp (C.erase i) j₁.1 := by
            rw [hcomp_eq]; exact self_mem_suppComp supp h2.1
          have hj1_in2 : j₁.1 ∈ suppComp supp (C.erase i) j₂.1 := by
            rw [← hcomp_eq]; exact self_mem_suppComp supp h1.1
          have hle1 : (eOrd j₁.1).1 ≤ (eOrd j₂.1).1 :=
            h1.2 j₂.1 hj2_in1 (Finset.mem_filter.mp j₂.2).2
          have hle2 : (eOrd j₂.1).1 ≤ (eOrd j₁.1).1 :=
            h2.2 j₁.1 hj1_in2 (Finset.mem_filter.mp j₁.2).2
          have heq_ord : eOrd j₁.1 = eOrd j₂.1 := Fin.ext (le_antisymm hle1 hle2)
          exact hne (Subtype.ext (eOrd.injective heq_ord))
        · exact Finset.disjoint_empty_right _
        · exact Finset.disjoint_empty_left _
        · exact Finset.disjoint_empty_left _
      have hφ_union : ∀ C ∈ S_root, Finset.univ.biUnion (φ C) = C.erase i := by
        intro C hC
        obtain ⟨hCW_p, hiC, hconnC⟩ := Finset.mem_filter.mp hC
        have hCW : C ⊆ W := Finset.mem_powerset.mp hCW_p
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj⟩
          dsimp only [φ] at hj
          split_ifs at hj with hmin
          · exact suppComp_subset supp (C.erase i) j.1 hj
          · exact absurd hj (Finset.notMem_empty u)
        · intro hu
          -- Pick the `eOrd`-minimum neighbor `j₀` of `i` inside `suppComp supp (C.erase i) u`!
          let Comp_u := suppComp supp (C.erase i) u
          let Nbr_u := Comp_u.filter (fun k => suppAdj supp i k)
          have hNbr_ne : Nbr_u.Nonempty := by
            obtain ⟨k, hk, hik⟩ := suppComp_erase_has_neighbor supp hconnC hiC hu
            exact ⟨k, Finset.mem_filter.mpr ⟨hk, hik⟩⟩
          obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image Nbr_u (fun k => (eOrd k).1) hNbr_ne
          have hj₀_comp : j₀ ∈ Comp_u := (Finset.mem_filter.mp hj₀_mem).1
          have hj₀_adj : suppAdj supp i j₀ := (Finset.mem_filter.mp hj₀_mem).2
          have hj₀_Cer : j₀ ∈ C.erase i := suppComp_subset supp (C.erase i) u hj₀_comp
          have hj₀_N : j₀ ∈ N_i := Finset.mem_filter.mpr ⟨Finset.erase_subset_erase i hCW hj₀_Cer, hj₀_adj⟩
          have hcomp_eq : suppComp supp (C.erase i) j₀ = Comp_u := suppComp_eq_of_mem supp hj₀_comp
          have hmin_j₀ : isMinNbr C j₀ := by
            refine ⟨hj₀_Cer, fun k hk hik => ?_⟩
            rw [hcomp_eq] at hk
            exact hj₀_min k (Finset.mem_filter.mpr ⟨hk, hik⟩)
          refine ⟨⟨j₀, hj₀_N⟩, ?_⟩
          dsimp only [φ]
          rw [ite_eq_left hmin_j₀, hcomp_eq]
          exact self_mem_suppComp supp hu
      have hφ_inj : Set.InjOn φ S_root := by
        intro C₁ hC₁ C₂ hC₂ heq
        have hi1 : i ∈ C₁ := (Finset.mem_filter.mp hC₁).2.1
        have hi2 : i ∈ C₂ := (Finset.mem_filter.mp hC₂).2.1
        have her : C₁.erase i = C₂.erase i := by
          rw [← hφ_union C₁ hC₁, ← hφ_union C₂ hC₂, heq]
        rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, her]
      have hφ_prod : ∀ C ∈ S_root,
          ∏ u ∈ C, a u = a i * ∏ j : N_i, ∏ u ∈ φ C j, a u := by
        intro C hC
        have hiC : i ∈ C := (Finset.mem_filter.mp hC).2.1
        rw [← Finset.mul_prod_erase C a hiC, ← hφ_union C hC, Finset.prod_biUnion (hφ_disj C hC)]
      -- Step 2: Conclude `connSubsetWeightSum W i ≤ a i * ∏_{j ∈ N_i} (1 + connSubsetWeightSum W' j)`
      have htree_le : connSubsetWeightSum supp a W i ≤
          a i * ∏ j ∈ N_i, (1 + connSubsetWeightSum supp a W' j) := by
        rw [hprod_expand, Finset.mul_sum]
        change ∑ C ∈ S_root, ∏ u ∈ C, a u ≤ _
        calc ∑ C ∈ S_root, ∏ u ∈ C, a u
            = ∑ C ∈ S_root, a i * ∏ j : N_i, ∏ u ∈ φ C j, a u :=
              Finset.sum_congr rfl fun C hC => hφ_prod C hC
          _ = ∑ f ∈ S_root.image φ, a i * ∏ j : N_i, ∏ u ∈ f j, a u := by
              rw [Finset.sum_image hφ_inj]
          _ ≤ ∑ f ∈ tupleSet, a i * ∏ j : N_i, ∏ u ∈ f j, a u :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hφ_mem)
                (fun f _ _ => mul_nonneg (ha_nn i) (Finset.prod_nonneg fun j _ =>
                  Finset.prod_nonneg fun u _ => ha_nn u))
      -- Step 3: Apply IH on `W'` + `1 + x ≤ exp x` + site-hit sum bound `≤ s i`!
      have hprod_exp : ∏ j ∈ N_i, (1 + connSubsetWeightSum supp a W' j) ≤ Real.exp (s i) := by
        have hstep1 : ∏ j ∈ N_i, (1 + connSubsetWeightSum supp a W' j) ≤
            ∏ j ∈ N_i, Real.exp (a j * Real.exp (s j)) := by
          refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j hj => ?_)
          · have hnn : 0 ≤ connSubsetWeightSum supp a W' j :=
              Finset.sum_nonneg fun C _ => Finset.prod_nonneg fun u _ => ha_nn u
            linarith only [hnn]
          · have hih_j := ih W' hW'_card hsiteW' j (Finset.mem_filter.mp hj).1
            have hexp := Real.add_one_le_exp (a j * Real.exp (s j))
            linarith only [hih_j, hexp]
        rw [← Real.exp_sum] at hstep1
        refine hstep1.trans (Real.exp_le_exp.mpr ?_)
        have hnbr_sum : ∑ j ∈ N_i, a j * Real.exp (s j) ≤
            ∑ x ∈ supp i, ∑ j ∈ W.filter (fun j => x ∈ supp j), a j * Real.exp (s j) := by
          have hswap : ∑ x ∈ supp i, ∑ j ∈ W.filter (fun j => x ∈ supp j), a j * Real.exp (s j) =
              ∑ j ∈ W, ((supp i ∩ supp j).card : ℝ) * (a j * Real.exp (s j)) := by
            calc ∑ x ∈ supp i, ∑ j ∈ W.filter (fun j => x ∈ supp j), a j * Real.exp (s j)
                = ∑ x ∈ supp i, ∑ j ∈ W, if x ∈ supp j then a j * Real.exp (s j) else 0 :=
                  Finset.sum_congr rfl fun x _ => Finset.sum_filter _ _
              _ = ∑ j ∈ W, ∑ x ∈ supp i, if x ∈ supp j then a j * Real.exp (s j) else 0 := Finset.sum_comm
              _ = ∑ j ∈ W, ((supp i ∩ supp j).card : ℝ) * (a j * Real.exp (s j)) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter]
          rw [hswap]
          have hN_sub : N_i ⊆ W := (Finset.filter_subset _ _).trans (Finset.erase_subset i W)
          refine (Finset.sum_le_sum fun j hj => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hN_sub fun j _ _ =>
              mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (ha_nn j) (Real.exp_pos _).le))
          have hadj : ¬ Disjoint (supp i) (supp j) := (Finset.mem_filter.mp hj).2
          have hne : (supp i ∩ supp j).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hadj
          have hcard1 : (1 : ℝ) ≤ ((supp i ∩ supp j).card : ℝ) := by
            exact_mod_cast Finset.Nonempty.card_pos hne
          have hnn := mul_nonneg (ha_nn j) (Real.exp_pos (s j)).le
          nlinarith only [hcard1, hnn]
        calc ∑ j ∈ N_i, a j * Real.exp (s j)
            ≤ ∑ x ∈ supp i, ∑ j ∈ W.filter (fun j => x ∈ supp j), a j * Real.exp (s j) := hnbr_sum
          _ ≤ ∑ _x ∈ supp i, q := Finset.sum_le_sum fun x _ => hsiteW x
          _ = ((supp i).card : ℝ) * q := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (K * s i) * q := mul_le_mul_of_nonneg_right (hcard i) hq
          _ = (K * q) * s i := by ring
          _ ≤ 1 * s i := mul_le_mul_of_nonneg_right hKq (hs_nn i)
          _ = s i := one_mul _
      exact htree_le.trans (mul_le_mul_of_nonneg_left hprod_exp (ha_nn i))
  have hroot : ∀ i ∈ V, connSubsetWeightSum supp a V i ≤ a i * Real.exp (s i) :=
    hmain V.card V le_rfl hsite
  refine ⟨hroot, fun x => ?_⟩
  calc ∑ i ∈ V.filter (fun i => x ∈ supp i), connSubsetWeightSum supp a V i
      ≤ ∑ i ∈ V.filter (fun i => x ∈ supp i), a i * Real.exp (s i) :=
        Finset.sum_le_sum fun i hi => hroot i (Finset.mem_filter.mp hi).1
    _ ≤ q := hsite x

/-! ### 2. Two-Stage Compulsory-Reserve Payment & Renewed Mandatory Cover Cap -/

/-- **Compulsory-Factor Seed Payment (`Y = exp(p_j^{3/10})` paid by halving `c_comp`):**
for ANY `c_comp > 0`, `p_j ≥ max 1 (2 / c_comp)`, and `r ≥ 1`:
`Real.exp (p_j ^ (3 / 10 : ℝ)) * Real.exp (-c_comp * p_j ^ 2 * r) ≤ Real.exp (-(c_comp / 2) * p_j ^ 2 * r)`
(with ZERO change to the exponent `P`!)! -/
public theorem compulsory_reserve_payment_le {c_comp p_j r : ℝ}
    (hc : 0 < c_comp) (hp1 : 1 ≤ p_j) (hp2 : 2 / c_comp ≤ p_j) (hr : 1 ≤ r) :
    Real.exp (p_j ^ (3 / 10 : ℝ)) * Real.exp (-c_comp * p_j ^ 2 * r) ≤
      Real.exp (-(c_comp / 2) * p_j ^ 2 * r) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hp_pow : p_j ^ (3 / 10 : ℝ) ≤ p_j := by
    calc p_j ^ (3 / 10 : ℝ) ≤ p_j ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      _ = p_j := Real.rpow_one p_j
  have hcp : 1 ≤ (c_comp / 2) * p_j := by
    have h1 : 2 ≤ p_j * c_comp := (div_le_iff₀ hc).mp hp2
    linarith only [h1]
  have hquad : p_j ≤ (c_comp / 2) * p_j ^ 2 * r := by
    have h1 : p_j ≤ (c_comp / 2) * p_j ^ 2 := by nlinarith only [hp1, hcp]
    have h2 : (c_comp / 2) * p_j ^ 2 ≤ (c_comp / 2) * p_j ^ 2 * r := by
      have hnn : 0 ≤ (c_comp / 2) * p_j ^ 2 := by positivity
      nlinarith only [hnn, hr]
    linarith only [h1, h2]
  linarith only [hp_pow, hquad]

/-- **Two-Stage Connected-Set Renewal Cap (`K q ≤ 7/12 ≤ 1`, `q / Y ≤ exp(-p_{j-1}^{1/4})`):**
given `K ≥ 1`, `ε ≥ 0` with `K * ε ≤ 1 / 4`, `P ≥ 2`, `γ > 0`, `Hprev ≥ 8`, `H_j = Hprev + γ`,
`p_j = (log H_j)^P`, `p_prev = (log Hprev)^P`, and `Y = exp(p_j^{3/10})`:
1. `q := ε * (1 + Real.exp ε)` satisfies `K * q ≤ 7 / 12 ≤ 1` (using `exp(1/4) ≤ 4/3`) AND `q ≤ 1`;
2. Consequently, Stage-2 connected-set induction produces final renewed mandatory-cover site-hit
   bound `q / Y ≤ Real.exp (-(p_j ^ (3 / 10 : ℝ))) ≤ Real.exp (-(p_prev ^ (1 / 4 : ℝ)))`! -/
public theorem two_stage_connected_cover_renewal_cap {K ε P γ Hprev : ℝ}
    (hK : 1 ≤ K) (hε : 0 ≤ ε) (hKε : K * ε ≤ 1 / 4)
    (hP : 2 ≤ P) (hγ : 0 < γ) (hHprev : 8 ≤ Hprev) :
    let H_j := Hprev + γ
    let p_prev := (Real.log Hprev) ^ P
    let p_j := (Real.log H_j) ^ P
    let Y := Real.exp (p_j ^ (3 / 10 : ℝ))
    let q := ε * (1 + Real.exp ε)
    K * q ≤ 7 / 12 ∧ K * q ≤ 1 ∧ q ≤ 1 ∧
    q / Y ≤ Real.exp (-(p_j ^ (3 / 10 : ℝ))) ∧
    q / Y ≤ Real.exp (-(p_prev ^ (1 / 4 : ℝ))) := by
  intro H_j p_prev p_j Y q
  have hε_le : ε ≤ 1 / 4 := by nlinarith only [hK, hε, hKε]
  -- Elementary bound `exp(1/4) ≤ 4/3` via `exp(-1/4) ≥ 1 - 1/4 = 3/4`!
  have hexp_le : Real.exp ε ≤ 4 / 3 := by
    have h1 : Real.exp ε ≤ Real.exp (1 / 4 : ℝ) := Real.exp_le_exp.mpr hε_le
    have hneg : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 4 : ℝ)); linarith only [this]
    have hinv : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have hmul : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
        rw [← Real.exp_add]; norm_num
      have h2 := mul_le_mul_of_nonneg_left hneg (Real.exp_pos (1 / 4 : ℝ)).le
      linarith only [hmul, h2]
    linarith only [h1, hinv]
  have hKq : K * q ≤ 7 / 12 := by
    dsimp only [q]
    have h1 : 1 + Real.exp ε ≤ 7 / 3 := by linarith only [hexp_le]
    have hKε_nn : 0 ≤ K * ε := mul_nonneg (by linarith only [hK]) hε
    have h2 : K * (ε * (1 + Real.exp ε)) = (K * ε) * (1 + Real.exp ε) := by ring
    rw [h2]
    nlinarith only [hKε, h1, hKε_nn]
  have hKq1 : K * q ≤ 1 := by linarith only [hKq]
  have hq_nn : 0 ≤ q := mul_nonneg hε (by positivity)
  have hq1 : q ≤ 1 := by nlinarith only [hK, hq_nn, hKq1]
  have hqY : q / Y ≤ Real.exp (-(p_j ^ (3 / 10 : ℝ))) := by
    dsimp only [Y]
    rw [div_eq_mul_inv, ← Real.exp_neg]
    have := mul_le_mul_of_nonneg_right hq1 (Real.exp_pos (-(p_j ^ (3 / 10 : ℝ)))).le
    simpa only [one_mul] using this
  have hcap := output_seeded_cover_cap_renewal hP hγ hHprev
  exact ⟨hKq, hKq1, hq1, hqY, hqY.trans hcap⟩

/-! ### 3. Exact Finite-Support Möbius Cluster Removal Formula -/

/-- Exact finite-support Möbius inverse `J(S) = f(S) - ∑_{T ⊂ S} J(T)` defined by strong
recursion on `S.card` for ANY function `f : Finset σ → ℝ`. -/
noncomputable def finsetMobius {σ : Type*} [DecidableEq σ] (f : Finset σ → ℝ) : Finset σ → ℝ
  | S => f S - ∑ T ∈ S.ssubsets.attach, finsetMobius f T.1
termination_by S => S.card
decreasing_by
  exact Finset.card_lt_card (Finset.mem_ssubsets.mp T.2)

/-- Exact Möbius inversion summation identity: `∑_{S ⊆ T} finsetMobius f S = f T` for EVERY
finite set `T : Finset σ`! -/
public theorem finsetMobius_sum_eq {σ : Type*} [DecidableEq σ] (f : Finset σ → ℝ)
    (T : Finset σ) :
    ∑ S ∈ T.powerset, finsetMobius f S = f T := by
  have hsplit : T.powerset = insert T T.ssubsets := by
    ext S; simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_ssubsets]
    exact ⟨fun h => eq_or_lt_of_le h, fun h => h.elim (fun he => he ▸ le_rfl) le_of_lt⟩
  have hnot : T ∉ T.ssubsets := by simp [Finset.mem_ssubsets]
  rw [hsplit, Finset.sum_insert hnot]
  have hdef : finsetMobius f T = f T - ∑ S ∈ T.ssubsets, finsetMobius f S := by
    rw [finsetMobius]
    congr 1
    exact Finset.sum_attach T.ssubsets (finsetMobius f)
  linarith only [hdef]

/-- **Exact Finite-Support Removal Identity:**
for ANY finite site set `Λ_sites` and ANY seed union `U : Finset σ`:
`f (Λ_sites \ U) - f Λ_sites = -∑_{S ∈ Λ_sites.powerset, ¬ Disjoint S U} finsetMobius f S`! -/
public theorem finite_support_mobius_removal_eq {σ : Type*} [DecidableEq σ]
    (f : Finset σ → ℝ) (Λ_sites U : Finset σ) :
    f (Λ_sites \ U) - f Λ_sites =
      -∑ S ∈ Λ_sites.powerset.filter (fun S => ¬ Disjoint S U), finsetMobius f S := by
  rw [← finsetMobius_sum_eq f (Λ_sites \ U), ← finsetMobius_sum_eq f Λ_sites]
  have hpart : (Λ_sites \ U).powerset = Λ_sites.powerset.filter (fun S => Disjoint S U) := by
    ext S
    simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_sdiff]
  rw [hpart]
  have hadd := Finset.sum_filter_add_sum_filter_not Λ_sites.powerset
    (fun S => Disjoint S U) (finsetMobius f)
  linarith only [hadd]

/-! ### 4. Renewed Regular-Error Contraction & Cover-Factor Band Closure -/

/-- **One-Step Regular-Error Contraction & Raw-Hessian Extraction (`v1.tex:1244–1255`):**
combines `OneStepRenewalClosure30B.regular_error_one_step_closure_and_delta_bound` with the
volume-summed `|R(V)| ≤ C_R m²` bound: if every coarse block `Y ∈ TorusSite m` carries a renewed
regular error bounded by `H_{j-1}^{-2.05} ≤ 1`, then `|R_{h+1}(V)| ≤ m²` and
`|Δ(h, H_j, b)| ≤ C_hess H_j^{-1.05}`! -/
public theorem renewed_regular_error_volume_and_delta_closure
    {C_contr C_tail C_hess γ P : ℝ}
    (hCc : 0 ≤ C_contr) (hCt : 0 ≤ C_tail) (hCh : 0 ≤ C_hess) (hγ : 0 < γ) (hP : 2 ≤ P) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L →
      ∃ H₀ : ℝ, max 8 (γ + 8) ≤ H₀ ∧
        ∀ H_j b o₁ : ℝ, H₀ ≤ H_j → H_j / 2 ≤ b → b ≤ 2 * H_j → o₁ ≤ 1 / 4 →
          let Hprev : ℝ := H_j - γ
          let g : ℝ := b ^ (-(1 / 2 : ℝ))
          (C_contr / (L : ℝ) + o₁) * H_j ^ (-(2.05 : ℝ)) + C_tail * g ^ (4.6 : ℝ) ≤
            Hprev ^ (-(2.05 : ℝ)) ∧
          Hprev ^ (-(2.05 : ℝ)) ≤ 1 ∧
          (∀ (m : ℕ) [NeZero m] (r_blk : TorusSite m → ℝ),
            (∀ Y, |r_blk Y| ≤ Hprev ^ (-(2.05 : ℝ))) →
            |∑ Y : TorusSite m, r_blk Y| ≤ (m : ℝ) ^ 2) ∧
          (∀ Δ : ℝ, |Δ| ≤ C_hess * (terminalCutoff P Hprev) ^ (-(2 : ℝ)) * H_j ^ (-(2.05 : ℝ)) →
            |Δ| ≤ C_hess * H_j ^ (-(1.05 : ℝ))) := by
  obtain ⟨L₀, hL₀, hstep⟩ := regular_error_one_step_closure_and_delta_bound hCc hCt hCh hγ hP
  refine ⟨L₀, hL₀, fun L hL => ?_⟩
  obtain ⟨H₀, hH₀, hmain⟩ := hstep L hL
  refine ⟨H₀, hH₀, fun H_j b o₁ hHj hb1 hb2 ho₁ => ?_⟩
  intro Hprev g
  have hm := hmain H_j b o₁ hHj hb1 hb2 ho₁
  have hHprev_ge8 : 8 ≤ Hprev := by
    have h1 : γ + 8 ≤ H_j := le_trans (le_trans (le_max_right _ _) hH₀) hHj
    dsimp only [Hprev]; linarith only [h1]
  have hHprev_le1 : Hprev ^ (-(2.05 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (by linarith only [hHprev_ge8])]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith only [hHprev_ge8]) (by norm_num))
  refine ⟨hm.2.2.1, hHprev_le1, fun m _ r_blk hr => ?_, hm.2.2.2⟩
  calc |∑ Y : TorusSite m, r_blk Y|
      ≤ ∑ Y : TorusSite m, |r_blk Y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _Y : TorusSite m, (1 : ℝ) := Finset.sum_le_sum fun Y _ => (hr Y).trans hHprev_le1
    _ = (m : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, mul_one]
        push_cast; ring

end PCMMassGap
