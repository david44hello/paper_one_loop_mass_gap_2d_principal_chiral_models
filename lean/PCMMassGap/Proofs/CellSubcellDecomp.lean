-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.PinnedCellExternalDefs
public import PCMMassGap.Proofs.PinnedCellHessian

/-!
# Section 2.1 Concrete Coarse-Ring & Subcell Factorization of Pinned Square Cells (`[Liu, (6.3)]`)

Proves directly in Lean, with ZERO external assumptions, the exact two-scale decomposition of
a concrete `(R * L) × (R * L)` pinned square cell `C : PinnedCellData M β (R * L)` into `L²`
pinned `R × R` subcells conditioned on the coarse ring sites `ringSites R L`:
1. **`subcellInterior_disjoint` & `subcellInterior_subset`**: the `L²` shifted subcell interiors
   `subcellInterior R L c` (`c : Fin L × Fin L`) are pairwise disjoint subsets of `cellInterior (R * L)`.
2. **`cellHorizEdges_subcell_sum` & `cellVertEdges_subcell_sum`**: exact halved-weight edge
   partition identity (`1/2 + 1/2 = 1` on shared interior ring lines; `1/2` preserved on outer boundary).
3. **`pinnedCellBoltzmann_subcell_factor`**: exact Boltzmann product factorization
   `pinnedCellBoltzmann M C (combineRingSubcells R L ω η) = ∏ c, pinnedCellBoltzmann M (restrictSubcell C ω c) (η c)`.
4. **`pinnedCellCurrent_subcell_avg` & `pinnedCellContact_subcell_avg`**: exact scaling identities
   `X_{RL} = L⁻¹ ∑_c X_c` and `K_{RL} = L⁻² ∑_c K_c`.
5. **`pinnedCellZ_eq_integral_ringWeight` & `pinnedCellHessian_eq_subcell_avg_sub_var_j`**:
   exact Fubini disintegration and `[Liu, (6.3)]` conditional law of total variance
   `H_{RL}(A, A) = E_ring[L⁻² ∑_c H_c(A, A)] - Var_ring(j_A)` on the concrete coarse-ring marginal!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Subcell Coordinates, Interiors, and Coarse Ring Sites -/

/-- Characterization of `cellInterior R`: strictly inside `(0, R) × (0, R)`. -/
public lemma mem_cellInterior_iff (R : ℕ) (p : LatticeSite) :
    p ∈ cellInterior R ↔ 0 < p.1 ∧ p.1 < (R : ℤ) ∧ 0 < p.2 ∧ p.2 < (R : ℤ) := by
  unfold cellInterior cellBoundary cellSites
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, hnot⟩
    have hneq : ¬ (p.1 = 0 ∨ p.1 = (R : ℤ) ∨ p.2 = 0 ∨ p.2 = (R : ℤ)) := fun h =>
      hnot ⟨⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩, h⟩
    omega
  · rintro ⟨h1l, h1u, h2l, h2u⟩
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
    rintro ⟨_, h | h | h | h⟩ <;> omega

/-- Every shifted subcell interior site lies in `cellInterior (R * L)`. -/
public lemma subcellInterior_subset {R L : ℕ} (c : Fin L × Fin L) :
    subcellInterior R L c ⊆ cellInterior (R * L) := by
  intro p hp
  rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩
  dsimp only [Function.Embedding.coeFn_mk]
  rw [mem_cellInterior_iff] at hq ⊢
  unfold subcellShiftSite
  dsimp only
  have hc1 : c.1.1 + 1 ≤ L := c.1.isLt
  have hc2 : c.2.1 + 1 ≤ L := c.2.isLt
  have h1 : ((c.1.1 * R : ℕ) : ℤ) + (R : ℤ) ≤ ((R * L : ℕ) : ℤ) := by
    have : c.1.1 * R + R ≤ R * L := by
      calc c.1.1 * R + R = (c.1.1 + 1) * R := by ring
        _ ≤ L * R := Nat.mul_le_mul_right R hc1
        _ = R * L := Nat.mul_comm L R
    exact_mod_cast this
  have h2 : ((c.2.1 * R : ℕ) : ℤ) + (R : ℤ) ≤ ((R * L : ℕ) : ℤ) := by
    have : c.2.1 * R + R ≤ R * L := by
      calc c.2.1 * R + R = (c.2.1 + 1) * R := by ring
        _ ≤ L * R := Nat.mul_le_mul_right R hc2
        _ = R * L := Nat.mul_comm L R
    exact_mod_cast this
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Distinct subcells `c₁ ≠ c₂` have disjoint interiors. -/
public lemma subcellInterior_disjoint {R L : ℕ} {c₁ c₂ : Fin L × Fin L} (hne : c₁ ≠ c₂) :
    Disjoint (subcellInterior R L c₁) (subcellInterior R L c₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rcases Finset.mem_map.mp hp₁ with ⟨q₁, hq₁, rfl⟩
  rcases Finset.mem_map.mp hp₂ with ⟨q₂, hq₂, heq⟩
  dsimp only [Function.Embedding.coeFn_mk] at heq
  rw [mem_cellInterior_iff] at hq₁ hq₂
  unfold subcellShiftSite at heq
  have hx : q₂.1 + ((c₂.1.1 * R : ℕ) : ℤ) = q₁.1 + ((c₁.1.1 * R : ℕ) : ℤ) := congrArg Prod.fst heq
  have hy : q₂.2 + ((c₂.2.1 * R : ℕ) : ℤ) = q₁.2 + ((c₁.2.1 * R : ℕ) : ℤ) := congrArg Prod.snd heq
  have hR_pos : 0 < R := by omega
  have hc1 : c₁.1.1 = c₂.1.1 := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have : c₁.1.1 + 1 ≤ c₂.1.1 := hlt
      have hmul : (c₁.1.1 + 1) * R ≤ c₂.1.1 * R := Nat.mul_le_mul_right R this
      have hmul' : ((c₁.1.1 * R : ℕ) : ℤ) + (R : ℤ) ≤ ((c₂.1.1 * R : ℕ) : ℤ) := by
        have : c₁.1.1 * R + R ≤ c₂.1.1 * R := by linarith
        exact_mod_cast this
      omega
    · have : c₂.1.1 + 1 ≤ c₁.1.1 := hgt
      have hmul : (c₂.1.1 + 1) * R ≤ c₁.1.1 * R := Nat.mul_le_mul_right R this
      have hmul' : ((c₂.1.1 * R : ℕ) : ℤ) + (R : ℤ) ≤ ((c₁.1.1 * R : ℕ) : ℤ) := by
        have : c₂.1.1 * R + R ≤ c₁.1.1 * R := by linarith
        exact_mod_cast this
      omega
  have hc2 : c₁.2.1 = c₂.2.1 := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have : c₁.2.1 + 1 ≤ c₂.2.1 := hlt
      have hmul : (c₁.2.1 + 1) * R ≤ c₂.2.1 * R := Nat.mul_le_mul_right R this
      have hmul' : ((c₁.2.1 * R : ℕ) : ℤ) + (R : ℤ) ≤ ((c₂.2.1 * R : ℕ) : ℤ) := by
        have : c₁.2.1 * R + R ≤ c₂.2.1 * R := by linarith
        exact_mod_cast this
      omega
    · have : c₂.2.1 + 1 ≤ c₁.2.1 := hgt
      have hmul : (c₂.2.1 + 1) * R ≤ c₁.2.1 * R := Nat.mul_le_mul_right R this
      have hmul' : ((c₂.2.1 * R : ℕ) : ℤ) + (R : ℤ) ≤ ((c₁.2.1 * R : ℕ) : ℤ) := by
        have : c₂.2.1 * R + R ≤ c₁.2.1 * R := by linarith
        exact_mod_cast this
      omega
  exact hne (Prod.ext (Fin.ext hc1) (Fin.ext hc2))

/-! ### 2. Exact Halved-Weight Edge Partition Identities -/

/-- 1D half-open interval partition: `∑_{x ∈ [0, R L)} f x = ∑_{c : Fin L} ∑_{q ∈ [0, R)} f (q + c R)`. -/
private lemma sum_Ico_mul_subcell {R L : ℕ} (hR : 1 ≤ R) (f : ℤ → ℝ) :
    (∑ x ∈ Finset.Ico (0 : ℤ) ((R * L : ℕ) : ℤ), f x) =
    ∑ c : Fin L, ∑ q ∈ Finset.Ico (0 : ℤ) (R : ℤ), f (q + ((c.1 * R : ℕ) : ℤ)) := by
  have h1 : (∑ c : Fin L, ∑ q ∈ Finset.Ico (0 : ℤ) (R : ℤ), f (q + ((c.1 * R : ℕ) : ℤ))) =
      ∑ p ∈ (Finset.univ : Finset (Fin L)) ×ˢ Finset.Ico (0 : ℤ) (R : ℤ),
        f (p.2 + ((p.1.1 * R : ℕ) : ℤ)) :=
    (Finset.sum_product (Finset.univ : Finset (Fin L)) (Finset.Ico (0 : ℤ) (R : ℤ))
      (fun p => f (p.2 + ((p.1.1 * R : ℕ) : ℤ)))).symm
  rw [h1]
  symm
  refine Finset.sum_bij (fun p _ => p.2 + ((p.1.1 * R : ℕ) : ℤ)) ?_ ?_ ?_ ?_
  · intro ⟨c, q⟩ hp
    rcases Finset.mem_product.mp hp with ⟨_, hq⟩
    rcases Finset.mem_Ico.mp hq with ⟨hq0, hqR⟩
    dsimp only
    have hc1 : c.1 + 1 ≤ L := c.isLt
    have hmul : c.1 * R + R ≤ R * L := by
      calc c.1 * R + R = (c.1 + 1) * R := by ring
        _ ≤ L * R := Nat.mul_le_mul_right R hc1
        _ = R * L := Nat.mul_comm L R
    have hmul' : ((c.1 * R : ℕ) : ℤ) + (R : ℤ) ≤ ((R * L : ℕ) : ℤ) := by exact_mod_cast hmul
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro ⟨c₁, q₁⟩ hp₁ ⟨c₂, q₂⟩ hp₂ heq
    rcases Finset.mem_Ico.mp (Finset.mem_product.mp hp₁).2 with ⟨h1l, h1u⟩
    rcases Finset.mem_Ico.mp (Finset.mem_product.mp hp₂).2 with ⟨h2l, h2u⟩
    dsimp only at heq
    have hc : c₁.1 = c₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : c₁.1 * R + R ≤ c₂.1 * R := by
          calc c₁.1 * R + R = (c₁.1 + 1) * R := by ring
            _ ≤ c₂.1 * R := Nat.mul_le_mul_right R hlt
        have hmul' : ((c₁.1 * R : ℕ) : ℤ) + (R : ℤ) ≤ ((c₂.1 * R : ℕ) : ℤ) := by exact_mod_cast hmul
        omega
      · have hmul : c₂.1 * R + R ≤ c₁.1 * R := by
          calc c₂.1 * R + R = (c₂.1 + 1) * R := by ring
            _ ≤ c₁.1 * R := Nat.mul_le_mul_right R hgt
        have hmul' : ((c₂.1 * R : ℕ) : ℤ) + (R : ℤ) ≤ ((c₁.1 * R : ℕ) : ℤ) := by exact_mod_cast hmul
        omega
    exact Prod.ext (Fin.ext hc) (by rw [hc] at heq; omega)
  · intro x hx
    rcases Finset.mem_Ico.mp hx with ⟨hx0, hxRL⟩
    have hxn_lt : x.toNat < R * L := by omega
    have hdiv_lt : x.toNat / R < L := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < R)]
      rwa [Nat.mul_comm]
    refine ⟨(⟨x.toNat / R, hdiv_lt⟩, ((x.toNat % R : ℕ) : ℤ)), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mpr ⟨by positivity, ?_⟩⟩
      dsimp only
      have hmod := Nat.mod_lt x.toNat (by omega : 0 < R)
      exact_mod_cast hmod
    · dsimp only
      have hdm := Nat.mod_add_div x.toNat R
      have hdm' : ((x.toNat % R : ℕ) : ℤ) + (((x.toNat / R) * R : ℕ) : ℤ) = (x.toNat : ℤ) := by
        have : x.toNat % R + (x.toNat / R) * R = x.toNat := by
          rw [Nat.mul_comm]; exact hdm
        exact_mod_cast this
      omega
  · intro _ _; rfl

/-- 1D halved-endpoint interval partition (`1/2 + 1/2 = 1` at shared interior knots `c R`):
for `1 ≤ R` and `1 ≤ L`,
`∑_{y ∈ [0, R L]} (if y = 0 ∨ y = R L then 1/2 else 1) * f y`
`= ∑_{c : Fin L} ∑_{q ∈ [0, R]} (if q = 0 ∨ q = R then 1/2 else 1) * f (q + c R)`. -/
private lemma sum_Icc_halved_subcell {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L) (f : ℤ → ℝ) :
    (∑ y ∈ Finset.Icc (0 : ℤ) ((R * L : ℕ) : ℤ),
      (if y = 0 ∨ y = ((R * L : ℕ) : ℤ) then (1 / 2 : ℝ) else 1) * f y) =
    ∑ c : Fin L, ∑ q ∈ Finset.Icc (0 : ℤ) (R : ℤ),
      (if q = 0 ∨ q = (R : ℤ) then (1 / 2 : ℝ) else 1) * f (q + ((c.1 * R : ℕ) : ℤ)) := by
  -- Express any halved `[0, N]` sum as `(1/2) f(0) + ∑_{0 < y < N} f(y) + (1/2) f(N) = ∑_{y ∈ [0, N)} f(y) + (1/2)(f(N) - f(0))`!
  have h1d : ∀ N : ℕ, 1 ≤ N → ∀ g : ℤ → ℝ,
      (∑ y ∈ Finset.Icc (0 : ℤ) (N : ℤ),
        (if y = 0 ∨ y = (N : ℤ) then (1 / 2 : ℝ) else 1) * g y) =
      (∑ y ∈ Finset.Ico (0 : ℤ) (N : ℤ), g y) + (1 / 2 : ℝ) * (g (N : ℤ) - g 0) := by
    intro N hN g
    have hsplit : Finset.Icc (0 : ℤ) (N : ℤ) = insert (N : ℤ) (Finset.Ico (0 : ℤ) (N : ℤ)) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hnotmem : (N : ℤ) ∉ Finset.Ico (0 : ℤ) (N : ℤ) := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have htop : (if (N : ℤ) = 0 ∨ (N : ℤ) = (N : ℤ) then (1 / 2 : ℝ) else 1) * g (N : ℤ) =
        (1 / 2 : ℝ) * g (N : ℤ) := by simp
    rw [htop]
    have h0mem : (0 : ℤ) ∈ Finset.Ico (0 : ℤ) (N : ℤ) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hIco :
        (∑ y ∈ Finset.Ico (0 : ℤ) (N : ℤ),
          (if y = 0 ∨ y = (N : ℤ) then (1 / 2 : ℝ) else 1) * g y) =
        (∑ y ∈ Finset.Ico (0 : ℤ) (N : ℤ), g y) - (1 / 2 : ℝ) * g 0 := by
      have hpt : ∀ y ∈ Finset.Ico (0 : ℤ) (N : ℤ),
          (if y = 0 ∨ y = (N : ℤ) then (1 / 2 : ℝ) else 1) * g y =
          g y - (if y = 0 then (1 / 2 : ℝ) * g 0 else 0) := by
        intro y hy
        rcases Finset.mem_Ico.mp hy with ⟨_, hyN⟩
        by_cases hy0 : y = 0
        · subst hy0; simp; ring
        · have hneN : y ≠ (N : ℤ) := by omega
          simp [hy0, hneN]
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
      have hs0 : (∑ y ∈ Finset.Ico (0 : ℤ) (N : ℤ), if y = 0 then (1 / 2 : ℝ) * g 0 else 0) =
          (1 / 2 : ℝ) * g 0 := by simp [h0mem]
      rw [hs0]
    rw [hIco]; ring
  have hRL : 1 ≤ R * L := Nat.mul_pos hR hL
  rw [h1d (R * L) hRL f, sum_Ico_mul_subcell hR f]
  have hrhs : ∀ c : Fin L,
      (∑ q ∈ Finset.Icc (0 : ℤ) (R : ℤ),
        (if q = 0 ∨ q = (R : ℤ) then (1 / 2 : ℝ) else 1) * f (q + ((c.1 * R : ℕ) : ℤ))) =
      (∑ q ∈ Finset.Ico (0 : ℤ) (R : ℤ), f (q + ((c.1 * R : ℕ) : ℤ))) +
        (1 / 2 : ℝ) * (f (((c.1 + 1) * R : ℕ) : ℤ) - f ((c.1 * R : ℕ) : ℤ)) := by
    intro c
    have hc := h1d R hR (fun q => f (q + ((c.1 * R : ℕ) : ℤ)))
    have hadd : (R : ℤ) + ((c.1 * R : ℕ) : ℤ) = (((c.1 + 1) * R : ℕ) : ℤ) := by
      have : R + c.1 * R = (c.1 + 1) * R := by ring
      exact_mod_cast this
    have hzero : (0 : ℤ) + ((c.1 * R : ℕ) : ℤ) = ((c.1 * R : ℕ) : ℤ) := zero_add _
    rwa [hadd, hzero] at hc
  simp_rw [hrhs, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Telescope `∑ c : Fin L, (f ((c+1) R) - f (c R)) = f (L R) - f 0`
  have htele :
      (∑ c : Fin L, (f (((c.1 + 1) * R : ℕ) : ℤ) - f ((c.1 * R : ℕ) : ℤ))) =
      f ((R * L : ℕ) : ℤ) - f 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => f (((k + 1) * R : ℕ) : ℤ) - f ((k * R : ℕ) : ℤ)) L]
    have hrec : ∀ k : ℕ,
        (∑ j ∈ Finset.range k, (f (((j + 1) * R : ℕ) : ℤ) - f ((j * R : ℕ) : ℤ))) =
        f ((k * R : ℕ) : ℤ) - f 0 := by
      intro k
      induction k with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]; ring
    rw [hrec L, Nat.mul_comm L R]
  rw [htele]

/-- Exact 2D horizontal halved-weight edge partition identity on `(R * L) × (R * L)`. -/
public theorem cellHorizEdges_subcell_sum {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (g : LatticeSite → ℝ) :
    (∑ p ∈ cellHorizEdges (R * L), horizEdgeWeight (R * L) p * g p) =
    ∑ c : Fin L × Fin L, ∑ q ∈ cellHorizEdges R,
      horizEdgeWeight R q * g (subcellShiftSite R c q) := by
  unfold cellHorizEdges horizEdgeWeight subcellShiftSite
  rw [Finset.sum_product]
  simp_rw [Finset.sum_product]
  rw [Fintype.sum_prod_type]
  rw [sum_Ico_mul_subcell hR (fun x =>
    ∑ y ∈ Finset.Icc (0 : ℤ) ((R * L : ℕ) : ℤ),
      (if y = 0 ∨ y = ((R * L : ℕ) : ℤ) then (1 / 2 : ℝ) else 1) * g (x, y))]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  have hswap : ∀ q₁ ∈ Finset.Ico (0 : ℤ) (R : ℤ),
      (∑ y ∈ Finset.Icc (0 : ℤ) ((R * L : ℕ) : ℤ),
        (if y = 0 ∨ y = ((R * L : ℕ) : ℤ) then (1 / 2 : ℝ) else 1) * g (q₁ + ((c₁.1 * R : ℕ) : ℤ), y)) =
      ∑ c₂ : Fin L, ∑ q₂ ∈ Finset.Icc (0 : ℤ) (R : ℤ),
        (if q₂ = 0 ∨ q₂ = (R : ℤ) then (1 / 2 : ℝ) else 1) *
          g (q₁ + ((c₁.1 * R : ℕ) : ℤ), q₂ + ((c₂.1 * R : ℕ) : ℤ)) := fun q₁ _ =>
    sum_Icc_halved_subcell hR hL (fun y => g (q₁ + ((c₁.1 * R : ℕ) : ℤ), y))
  rw [Finset.sum_congr rfl hswap, Finset.sum_comm]

/-- Exact 2D vertical halved-weight edge partition identity on `(R * L) × (R * L)`. -/
public theorem cellVertEdges_subcell_sum {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (g : LatticeSite → ℝ) :
    (∑ p ∈ cellVertEdges (R * L), vertEdgeWeight (R * L) p * g p) =
    ∑ c : Fin L × Fin L, ∑ q ∈ cellVertEdges R,
      vertEdgeWeight R q * g (subcellShiftSite R c q) := by
  unfold cellVertEdges vertEdgeWeight subcellShiftSite
  rw [Finset.sum_product]
  simp_rw [Finset.sum_product]
  have hpullL : ∀ x ∈ Finset.Icc (0 : ℤ) ((R * L : ℕ) : ℤ),
      (∑ y ∈ Finset.Ico (0 : ℤ) ((R * L : ℕ) : ℤ),
        (if x = 0 ∨ x = ((R * L : ℕ) : ℤ) then (1 / 2 : ℝ) else 1) * g (x, y)) =
      (if x = 0 ∨ x = ((R * L : ℕ) : ℤ) then (1 / 2 : ℝ) else 1) *
        ∑ y ∈ Finset.Ico (0 : ℤ) ((R * L : ℕ) : ℤ), g (x, y) := fun _ _ => (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_congr rfl hpullL]
  rw [Fintype.sum_prod_type]
  rw [sum_Icc_halved_subcell hR hL (fun x =>
    ∑ y ∈ Finset.Ico (0 : ℤ) ((R * L : ℕ) : ℤ), g (x, y))]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  have hinner : ∀ q₁ ∈ Finset.Icc (0 : ℤ) (R : ℤ),
      (if q₁ = 0 ∨ q₁ = (R : ℤ) then (1 / 2 : ℝ) else 1) *
        (∑ y ∈ Finset.Ico (0 : ℤ) ((R * L : ℕ) : ℤ), g (q₁ + ((c₁.1 * R : ℕ) : ℤ), y)) =
      ∑ c₂ : Fin L, ∑ q₂ ∈ Finset.Ico (0 : ℤ) (R : ℤ),
        (if q₁ = 0 ∨ q₁ = (R : ℤ) then (1 / 2 : ℝ) else 1) *
          g (q₁ + ((c₁.1 * R : ℕ) : ℤ), q₂ + ((c₂.1 * R : ℕ) : ℤ)) := by
    intro q₁ _
    rw [sum_Ico_mul_subcell hR (fun y => g (q₁ + ((c₁.1 * R : ℕ) : ℤ), y)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]

/-! ### 3. Concrete Subcell Restriction, Boltzmann Factorization & Current/Contact Averages -/

/-- Combine a coarse-ring assignment `ω_ring` and `L²` subcell interior assignments `η_sub`
into a full interior configuration on `cellInterior (R * L)`. -/
noncomputable def combineRingSubcells {M : PCMGroupRep} (R L : ℕ)
    (ω_ring : {x // x ∈ ringSites R L} → M.G)
    (η_sub : (c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G) :
    {x // x ∈ cellInterior (R * L)} → M.G :=
  fun x =>
    if hx : x.1 ∈ ringSites R L then
      ω_ring ⟨x.1, hx⟩
    else
      -- `x.1 ∈ Finset.univ.biUnion (subcellInterior R L)`, so uniquely in some subcell `c`
      let hmem : x.1 ∈ Finset.univ.biUnion (subcellInterior R L) := by
        have h1 := x.2
        unfold ringSites at hx
        rw [Finset.mem_sdiff] at hx
        by_contra hnot
        exact hx ⟨h1, hnot⟩
      let c : Fin L × Fin L :=
        (Finset.mem_biUnion.mp hmem).choose
      let hc : x.1 ∈ subcellInterior R L c :=
        (Finset.mem_biUnion.mp hmem).choose_spec.2
      let q : LatticeSite := (Finset.mem_map.mp hc).choose
      let hq : q ∈ cellInterior R := (Finset.mem_map.mp hc).choose_spec.1
      η_sub c ⟨q, hq⟩

/-- On every site `q ∈ cellSites R`, evaluating the combined `(R * L) × (R * L)` configuration
at `subcellShiftSite R c q` equals evaluating subcell `c`'s restricted configuration at `q`. -/
public lemma extendConfig_combineRingSubcells_subcell
    {M : PCMGroupRep} {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (ω_ring : {x // x ∈ ringSites R L} → M.G)
    (η_sub : (c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G)
    (c : Fin L × Fin L) {q : LatticeSite} (hq_site : q ∈ cellSites R) :
    C.extendConfig (combineRingSubcells R L ω_ring η_sub) (subcellShiftSite R c q) =
      (restrictSubcell C ω_ring c).extendConfig (η_sub c) q := by
  unfold PinnedCellData.extendConfig
  by_cases hq : q ∈ cellInterior R
  · have hp_sub : subcellShiftSite R c q ∈ subcellInterior R L c :=
      Finset.mem_map.mpr ⟨q, hq, rfl⟩
    have hp_int : subcellShiftSite R c q ∈ cellInterior (R * L) :=
      subcellInterior_subset c hp_sub
    have hp_nring : subcellShiftSite R c q ∉ ringSites R L := by
      unfold ringSites
      rw [Finset.mem_sdiff]
      rintro ⟨_, hnot⟩
      exact hnot (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hp_sub⟩)
    simp only [hp_int, hq, ↓reduceDIte]
    unfold combineRingSubcells
    simp only [hp_nring, ↓reduceDIte]
    have hchoose : ∀ (hmem : subcellShiftSite R c q ∈ Finset.univ.biUnion (subcellInterior R L)),
        let c' := (Finset.mem_biUnion.mp hmem).choose
        let hc' := (Finset.mem_biUnion.mp hmem).choose_spec.2
        let q' := (Finset.mem_map.mp hc').choose
        let hq' := (Finset.mem_map.mp hc').choose_spec.1
        η_sub c' ⟨q', hq'⟩ = η_sub c ⟨q, hq⟩ := by
      intro hmem
      dsimp only
      have hcc : (Finset.mem_biUnion.mp hmem).choose = c := by
        by_contra hne
        exact Finset.disjoint_left.mp (subcellInterior_disjoint hne)
          (Finset.mem_biUnion.mp hmem).choose_spec.2 hp_sub
      have hq'_eq : subcellShiftSite R c (Finset.mem_map.mp (Finset.mem_biUnion.mp hmem).choose_spec.2).choose =
          subcellShiftSite R c q := by
        have h := (Finset.mem_map.mp (Finset.mem_biUnion.mp hmem).choose_spec.2).choose_spec.2
        dsimp only [Function.Embedding.coeFn_mk] at h
        calc subcellShiftSite R c _ = subcellShiftSite R (Finset.mem_biUnion.mp hmem).choose _ :=
              congrArg (fun d => subcellShiftSite R d _) hcc.symm
          _ = subcellShiftSite R c q := h
      have hqq : (Finset.mem_map.mp (Finset.mem_biUnion.mp hmem).choose_spec.2).choose = q :=
        subcellShiftSite_injective R c hq'_eq
      have hsub : (⟨(Finset.mem_map.mp (Finset.mem_biUnion.mp hmem).choose_spec.2).choose,
          (Finset.mem_map.mp (Finset.mem_biUnion.mp hmem).choose_spec.2).choose_spec.1⟩ :
          {x // x ∈ cellInterior R}) = ⟨q, hq⟩ := Subtype.ext hqq
      rw [hsub, hcc]
    exact hchoose (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hp_sub⟩)
  · simp only [hq, ↓reduceDIte]
    unfold restrictSubcell ringExtendConfig
    dsimp only
    by_cases hp_int : subcellShiftSite R c q ∈ cellInterior (R * L)
    · have hbdry : q.1 = 0 ∨ q.1 = (R : ℤ) ∨ q.2 = 0 ∨ q.2 = (R : ℤ) := by
        unfold cellSites at hq_site
        simp only [Finset.mem_product, Finset.mem_Icc] at hq_site
        rw [mem_cellInterior_iff] at hq
        omega
      have hno_mult : ∀ (k : ℕ) (a : ℤ) (m : ℕ), 0 < a → a < (R : ℤ) →
          a + ((m * R : ℕ) : ℤ) ≠ ((k * R : ℕ) : ℤ) := by
        intro k a m ha0 haR heq
        rcases lt_or_ge k m with hlt | hge
        · have h1 : k * R ≤ m * R := Nat.mul_le_mul_right R hlt.le
          have h1' : ((k * R : ℕ) : ℤ) ≤ ((m * R : ℕ) : ℤ) := by exact_mod_cast h1
          omega
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · omega
          · have h1 : (m + 1) * R ≤ k * R := Nat.mul_le_mul_right R hgt
            have h1' : ((m * R : ℕ) : ℤ) + (R : ℤ) ≤ ((k * R : ℕ) : ℤ) := by
              have : m * R + R ≤ k * R := by linarith
              exact_mod_cast this
            omega
      have hp_not_any : subcellShiftSite R c q ∉ Finset.univ.biUnion (subcellInterior R L) := by
        rw [Finset.mem_biUnion]
        rintro ⟨c', _, hp_c'⟩
        rcases Finset.mem_map.mp hp_c' with ⟨q', hq', heq⟩
        dsimp only [Function.Embedding.coeFn_mk] at heq
        rw [mem_cellInterior_iff] at hq'
        unfold subcellShiftSite at heq
        have hx : q'.1 + ((c'.1.1 * R : ℕ) : ℤ) = q.1 + ((c.1.1 * R : ℕ) : ℤ) := congrArg Prod.fst heq
        have hy : q'.2 + ((c'.2.1 * R : ℕ) : ℤ) = q.2 + ((c.2.1 * R : ℕ) : ℤ) := congrArg Prod.snd heq
        rcases hbdry with h1 | h1 | h2 | h2
        · rw [h1, zero_add] at hx; exact hno_mult c.1.1 q'.1 c'.1.1 hq'.1 hq'.2.1 hx
        · have hr : (R : ℤ) + ((c.1.1 * R : ℕ) : ℤ) = (((c.1.1 + 1) * R : ℕ) : ℤ) := by
            have : R + c.1.1 * R = (c.1.1 + 1) * R := by ring
            exact_mod_cast this
          rw [h1, hr] at hx; exact hno_mult (c.1.1 + 1) q'.1 c'.1.1 hq'.1 hq'.2.1 hx
        · rw [h2, zero_add] at hy; exact hno_mult c.2.1 q'.2 c'.2.1 hq'.2.2.1 hq'.2.2.2 hy
        · have hr : (R : ℤ) + ((c.2.1 * R : ℕ) : ℤ) = (((c.2.1 + 1) * R : ℕ) : ℤ) := by
            have : R + c.2.1 * R = (c.2.1 + 1) * R := by ring
            exact_mod_cast this
          rw [h2, hr] at hy; exact hno_mult (c.2.1 + 1) q'.2 c'.2.1 hq'.2.2.1 hq'.2.2.2 hy
      have hp_ring : subcellShiftSite R c q ∈ ringSites R L :=
        Finset.mem_sdiff.mpr ⟨hp_int, hp_not_any⟩
      simp only [hp_int, hp_ring, ↓reduceDIte]
      unfold combineRingSubcells
      simp only [hp_ring, ↓reduceDIte]
    · have hp_nring : subcellShiftSite R c q ∉ ringSites R L := fun h =>
        hp_int (Finset.mem_sdiff.mp h).1
      simp only [hp_int, hp_nring, ↓reduceDIte]

/-- Exact Boltzmann weight factorization across the `L²` subcells conditioned on `ω_ring`! -/
public theorem pinnedCellBoltzmann_subcell_factor
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (ω_ring : {x // x ∈ ringSites R L} → M.G)
    (η_sub : (c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G) :
    pinnedCellBoltzmann M C (combineRingSubcells R L ω_ring η_sub) =
      ∏ c : Fin L × Fin L,
        pinnedCellBoltzmann M (restrictSubcell C ω_ring c) (η_sub c) := by
  unfold pinnedCellBoltzmann
  dsimp only
  rw [← Real.exp_sum]
  congr 1
  have hreH :
      (∑ p ∈ cellHorizEdges (R * L),
        horizEdgeWeight (R * L) p * C.horizCoupling p *
          M.interaction
            (C.extendConfig (combineRingSubcells R L ω_ring η_sub) p)
            (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (p.1 + 1, p.2))) =
      ∑ p ∈ cellHorizEdges (R * L),
        horizEdgeWeight (R * L) p * (C.horizCoupling p *
          M.interaction
            (C.extendConfig (combineRingSubcells R L ω_ring η_sub) p)
            (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (p.1 + 1, p.2))) :=
    Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  have hreV :
      (∑ p ∈ cellVertEdges (R * L),
        vertEdgeWeight (R * L) p * C.vertCoupling p *
          M.interaction
            (C.extendConfig (combineRingSubcells R L ω_ring η_sub) p)
            (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (p.1, p.2 + 1))) =
      ∑ p ∈ cellVertEdges (R * L),
        vertEdgeWeight (R * L) p * (C.vertCoupling p *
          M.interaction
            (C.extendConfig (combineRingSubcells R L ω_ring η_sub) p)
            (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (p.1, p.2 + 1))) :=
    Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [hreH, hreV, cellHorizEdges_subcell_sum hR hL, cellVertEdges_subcell_sum hR hL,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  · refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : q ∈ cellSites R := by
      unfold cellHorizEdges at hq; unfold cellSites
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hq ⊢; omega
    have hq2 : (q.1 + 1, q.2) ∈ cellSites R := by
      unfold cellHorizEdges at hq; unfold cellSites
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hq ⊢; omega
    have hsh : ((subcellShiftSite R c q).1 + 1, (subcellShiftSite R c q).2) =
        subcellShiftSite R c (q.1 + 1, q.2) := by unfold subcellShiftSite; ext <;> omega
    rw [hsh, extendConfig_combineRingSubcells_subcell C ω_ring η_sub c hq1,
      extendConfig_combineRingSubcells_subcell C ω_ring η_sub c hq2]
    unfold restrictSubcell; dsimp only; ring
  · refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : q ∈ cellSites R := by
      unfold cellVertEdges at hq; unfold cellSites
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hq ⊢; omega
    have hq2 : (q.1, q.2 + 1) ∈ cellSites R := by
      unfold cellVertEdges at hq; unfold cellSites
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hq ⊢; omega
    have hsh : ((subcellShiftSite R c q).1, (subcellShiftSite R c q).2 + 1) =
        subcellShiftSite R c (q.1, q.2 + 1) := by unfold subcellShiftSite; ext <;> omega
    rw [hsh, extendConfig_combineRingSubcells_subcell C ω_ring η_sub c hq1,
      extendConfig_combineRingSubcells_subcell C ω_ring η_sub c hq2]
    unfold restrictSubcell; dsimp only; ring

/-- Exact current scaling identity `X_{R L}(A) = L⁻¹ ∑_c X_c(A)` across the `L²` subcells! -/
public theorem pinnedCellCurrent_subcell_avg
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω_ring : {x // x ∈ ringSites R L} → M.G)
    (η_sub : (c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G) :
    pinnedCellCurrent M C A₁ A₂ (C.extendConfig (combineRingSubcells R L ω_ring η_sub)) =
      (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
        pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂
          ((restrictSubcell C ω_ring c).extendConfig (η_sub c)) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  unfold pinnedCellCurrent
  have hreH :
      (∑ p ∈ cellHorizEdges (R * L),
        horizEdgeWeight (R * L) p * C.horizCoupling p *
          ((M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) p))ᴴ * A₁ *
            M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (p.1 + 1, p.2))).trace.re) =
      ∑ p ∈ cellHorizEdges (R * L),
        horizEdgeWeight (R * L) p * (C.horizCoupling p *
          ((M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) p))ᴴ * A₁ *
            M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (p.1 + 1, p.2))).trace.re) :=
    Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  have hreV :
      (∑ p ∈ cellVertEdges (R * L),
        vertEdgeWeight (R * L) p * C.vertCoupling p *
          ((M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) p))ᴴ * A₂ *
            M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (p.1, p.2 + 1))).trace.re) =
      ∑ p ∈ cellVertEdges (R * L),
        vertEdgeWeight (R * L) p * (C.vertCoupling p *
          ((M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) p))ᴴ * A₂ *
            M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (p.1, p.2 + 1))).trace.re) :=
    Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [hreH, hreV, cellHorizEdges_subcell_sum hR hL, cellVertEdges_subcell_sum hR hL,
    ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 :
      (∑ q ∈ cellHorizEdges R, horizEdgeWeight R q *
        (C.horizCoupling (subcellShiftSite R c q) *
          ((M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (subcellShiftSite R c q)))ᴴ * A₁ *
            M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub)
              ((subcellShiftSite R c q).1 + 1, (subcellShiftSite R c q).2))).trace.re)) =
      ∑ q ∈ cellHorizEdges R, horizEdgeWeight R q * (restrictSubcell C ω_ring c).horizCoupling q *
        ((M.ρ ((restrictSubcell C ω_ring c).extendConfig (η_sub c) q))ᴴ * A₁ *
          M.ρ ((restrictSubcell C ω_ring c).extendConfig (η_sub c) (q.1 + 1, q.2))).trace.re := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : q ∈ cellSites R := by
      unfold cellHorizEdges at hq; unfold cellSites
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hq ⊢; omega
    have hq2 : (q.1 + 1, q.2) ∈ cellSites R := by
      unfold cellHorizEdges at hq; unfold cellSites
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hq ⊢; omega
    have hsh : ((subcellShiftSite R c q).1 + 1, (subcellShiftSite R c q).2) =
        subcellShiftSite R c (q.1 + 1, q.2) := by unfold subcellShiftSite; ext <;> omega
    rw [hsh, extendConfig_combineRingSubcells_subcell C ω_ring η_sub c hq1,
      extendConfig_combineRingSubcells_subcell C ω_ring η_sub c hq2]
    unfold restrictSubcell; dsimp only; ring
  have h2 :
      (∑ q ∈ cellVertEdges R, vertEdgeWeight R q *
        (C.vertCoupling (subcellShiftSite R c q) *
          ((M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (subcellShiftSite R c q)))ᴴ * A₂ *
            M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub)
              ((subcellShiftSite R c q).1, (subcellShiftSite R c q).2 + 1))).trace.re)) =
      ∑ q ∈ cellVertEdges R, vertEdgeWeight R q * (restrictSubcell C ω_ring c).vertCoupling q *
        ((M.ρ ((restrictSubcell C ω_ring c).extendConfig (η_sub c) q))ᴴ * A₂ *
          M.ρ ((restrictSubcell C ω_ring c).extendConfig (η_sub c) (q.1, q.2 + 1))).trace.re := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : q ∈ cellSites R := by
      unfold cellVertEdges at hq; unfold cellSites
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hq ⊢; omega
    have hq2 : (q.1, q.2 + 1) ∈ cellSites R := by
      unfold cellVertEdges at hq; unfold cellSites
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hq ⊢; omega
    have hsh : ((subcellShiftSite R c q).1, (subcellShiftSite R c q).2 + 1) =
        subcellShiftSite R c (q.1, q.2 + 1) := by unfold subcellShiftSite; ext <;> omega
    rw [hsh, extendConfig_combineRingSubcells_subcell C ω_ring η_sub c hq1,
      extendConfig_combineRingSubcells_subcell C ω_ring η_sub c hq2]
    unfold restrictSubcell; dsimp only; ring
  rw [h1, h2]
  push_cast
  field_simp [hRpos.ne', hLpos.ne']

/-- Exact contact scaling identity `K_{R L}(A) = L⁻² ∑_c K_c(A)` across the `L²` subcells! -/
public theorem pinnedCellContact_subcell_avg
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω_ring : {x // x ∈ ringSites R L} → M.G)
    (η_sub : (c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G) :
    pinnedCellContact M C A₁ A₂ (C.extendConfig (combineRingSubcells R L ω_ring η_sub)) =
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        pinnedCellContact M (restrictSubcell C ω_ring c) A₁ A₂
          ((restrictSubcell C ω_ring c).extendConfig (η_sub c)) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  unfold pinnedCellContact
  have hreH :
      (∑ p ∈ cellHorizEdges (R * L),
        horizEdgeWeight (R * L) p * C.horizCoupling p *
          ((M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) p))ᴴ * (A₁ * A₁) *
            M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (p.1 + 1, p.2))).trace.re) =
      ∑ p ∈ cellHorizEdges (R * L),
        horizEdgeWeight (R * L) p * (C.horizCoupling p *
          ((M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) p))ᴴ * (A₁ * A₁) *
            M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (p.1 + 1, p.2))).trace.re) :=
    Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  have hreV :
      (∑ p ∈ cellVertEdges (R * L),
        vertEdgeWeight (R * L) p * C.vertCoupling p *
          ((M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) p))ᴴ * (A₂ * A₂) *
            M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (p.1, p.2 + 1))).trace.re) =
      ∑ p ∈ cellVertEdges (R * L),
        vertEdgeWeight (R * L) p * (C.vertCoupling p *
          ((M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) p))ᴴ * (A₂ * A₂) *
            M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (p.1, p.2 + 1))).trace.re) :=
    Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [hreH, hreV, cellHorizEdges_subcell_sum hR hL, cellVertEdges_subcell_sum hR hL,
    ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 :
      (∑ q ∈ cellHorizEdges R, horizEdgeWeight R q *
        (C.horizCoupling (subcellShiftSite R c q) *
          ((M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (subcellShiftSite R c q)))ᴴ * (A₁ * A₁) *
            M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub)
              ((subcellShiftSite R c q).1 + 1, (subcellShiftSite R c q).2))).trace.re)) =
      ∑ q ∈ cellHorizEdges R, horizEdgeWeight R q * (restrictSubcell C ω_ring c).horizCoupling q *
        ((M.ρ ((restrictSubcell C ω_ring c).extendConfig (η_sub c) q))ᴴ * (A₁ * A₁) *
          M.ρ ((restrictSubcell C ω_ring c).extendConfig (η_sub c) (q.1 + 1, q.2))).trace.re := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : q ∈ cellSites R := by
      unfold cellHorizEdges at hq; unfold cellSites
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hq ⊢; omega
    have hq2 : (q.1 + 1, q.2) ∈ cellSites R := by
      unfold cellHorizEdges at hq; unfold cellSites
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hq ⊢; omega
    have hsh : ((subcellShiftSite R c q).1 + 1, (subcellShiftSite R c q).2) =
        subcellShiftSite R c (q.1 + 1, q.2) := by unfold subcellShiftSite; ext <;> omega
    rw [hsh, extendConfig_combineRingSubcells_subcell C ω_ring η_sub c hq1,
      extendConfig_combineRingSubcells_subcell C ω_ring η_sub c hq2]
    unfold restrictSubcell; dsimp only; ring
  have h2 :
      (∑ q ∈ cellVertEdges R, vertEdgeWeight R q *
        (C.vertCoupling (subcellShiftSite R c q) *
          ((M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub) (subcellShiftSite R c q)))ᴴ * (A₂ * A₂) *
            M.ρ (C.extendConfig (combineRingSubcells R L ω_ring η_sub)
              ((subcellShiftSite R c q).1, (subcellShiftSite R c q).2 + 1))).trace.re)) =
      ∑ q ∈ cellVertEdges R, vertEdgeWeight R q * (restrictSubcell C ω_ring c).vertCoupling q *
        ((M.ρ ((restrictSubcell C ω_ring c).extendConfig (η_sub c) q))ᴴ * (A₂ * A₂) *
          M.ρ ((restrictSubcell C ω_ring c).extendConfig (η_sub c) (q.1, q.2 + 1))).trace.re := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : q ∈ cellSites R := by
      unfold cellVertEdges at hq; unfold cellSites
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hq ⊢; omega
    have hq2 : (q.1, q.2 + 1) ∈ cellSites R := by
      unfold cellVertEdges at hq; unfold cellSites
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hq ⊢; omega
    have hsh : ((subcellShiftSite R c q).1, (subcellShiftSite R c q).2 + 1) =
        subcellShiftSite R c (q.1, q.2 + 1) := by unfold subcellShiftSite; ext <;> omega
    rw [hsh, extendConfig_combineRingSubcells_subcell C ω_ring η_sub c hq1,
      extendConfig_combineRingSubcells_subcell C ω_ring η_sub c hq2]
    unfold restrictSubcell; dsimp only; ring
  rw [h1, h2]
  push_cast
  field_simp [hRpos.ne', hLpos.ne']

end PCMMassGap
