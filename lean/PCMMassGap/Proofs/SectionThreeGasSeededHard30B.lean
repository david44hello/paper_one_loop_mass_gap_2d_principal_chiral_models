-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededFld30B
public import PCMMassGap.Proofs.SectionThreeGasSeededSup30B
public import PCMMassGap.Proofs.SectionThreeGasHits30B
public import PCMMassGap.Proofs.SectionThreeGasExactList30B
import Mathlib

/-!
# Section 3, families with seeds: letters with an alignment profile

The tails of the input energy, the affine remainder, the old errors and the old covering labels are a product of the
alignment profile and of a function `seeHard` of the spins.

* `see_hard_bound`: this function is at most the size of the letter for all spins. This follows from `letter_envelope` for the
  pattern in which every site is frozen: then the profile is `1` and the spins are arbitrary.
* `see_hard_congr`: it reads the spins on `seeAtt` only.
* `see_att_jet`: so with these spins held fixed only the profile moves.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- Letters with an alignment profile. -/
def SeeIsAtt : Atom m 𝒟.L → Prop
  | .inTail _ _ _ => True
  | .theta _ => True
  | .oldB _ _ _ => True
  | .oldW _ _ => True
  | .covB _ _ _ _ _ => True
  | .covW _ _ => True
  | _ => False

/-- The function of the spins in a letter with a profile. -/
noncomputable def seeHard (Pt : Finset (Seed m 𝒟.L)) (q : TorusConfig M (m * 𝒟.L)) : Atom m 𝒟.L → ℝ
  | .inTail f J far => Real.exp (-𝒟.inTailAt m Pt q f J far) - 1
  | .theta x => Real.exp (-(𝒟.latGate m Pt q x (latticeBall 1) *
        (𝒟.S.theta * compS M 𝒟.T (anchoredCfg q x)))) - 1
  | .oldB x X s => Real.exp (-(if IsShort (m * 𝒟.L) 𝒟.R s then
        𝒟.latGate m Pt q x X.1 * 𝒟.S.err.bulk X.1 s (anchoredCfg q x) else 0)) - 1
  | .oldW x X => Real.exp (-(𝒟.torGate m Pt q X * ∑' s : ℕ, 𝒟.S.err.wind (m * 𝒟.L) x X s q)) - 1
  | .covB x X D s _ => if IsShort (m * 𝒟.L) 𝒟.R s then 𝒟.S.cov.bulk X.1 D.1 s (anchoredCfg q x) / 8 else 0
  | .covW X D => ∑' s : ℕ, 𝒟.S.cov.wind (m * 𝒟.L) X D s q
  | _ => 0

lemma see_att_eq {α : Atom m 𝒟.L} (hα : 𝒟.SeeIsAtt m α) (τ : ℝ) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : Field M m 𝒟.L) :
    𝒟.atomVal m τ Pt V u tag Z α =
      𝒟.attach m Pt (𝒟.ang m Pt V u Z) (𝒟.seeAtt m α) * 𝒟.seeHard m Pt (𝒟.spins m Pt V u Z) α := by
  cases α <;> first | exact absurd hα not_false | rfl

/-! ### 1. The pattern in which every site is frozen -/

/-- The pattern `Pt` with a seed at every observation. -/
noncomputable def seeFull (Pt : Finset (Seed m 𝒟.L)) : Finset (Seed m 𝒟.L) :=
  Pt ∪ Finset.univ.image fun Y : TorusSite m => (.inr (.inl Y) : Seed m 𝒟.L)

lemma see_full_hole (Pt : Finset (Seed m 𝒟.L)) (x : TorusSite (m * 𝒟.L)) : x ∈ 𝒟.hole m (𝒟.seeFull m Pt) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr (.inl (blockOfFine m 𝒟.L x)), ?_, x,
    Finset.mem_singleton_self x, x, ?_, ?_⟩
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  · rw [torusL1Dist_self]; positivity

lemma see_full_inSeed (Pt : Finset (Seed m 𝒟.L)) (e : TorusBond (m * 𝒟.L)) :
    𝒟.inSeed m (𝒟.seeFull m Pt) e = 𝒟.inSeed m Pt e := by
  refine propext ⟨fun h => ?_, fun h => Finset.mem_union_left _ h⟩
  rcases Finset.mem_union.mp h with h1 | h1
  · exact h1
  · obtain ⟨Y, -, hY⟩ := Finset.mem_image.mp h1
    exact absurd hY (by simp)

lemma see_full_hard (Pt : Finset (Seed m 𝒟.L)) (q : TorusConfig M (m * 𝒟.L)) (α : Atom m 𝒟.L) :
    𝒟.seeHard m (𝒟.seeFull m Pt) q α = 𝒟.seeHard m Pt q α := by
  cases α <;> simp only [seeHard, inTailAt, latGate, torGate, see_full_inSeed]

lemma see_full_val {α : Atom m 𝒟.L} (hα : 𝒟.SeeIsAtt m α) (τ : ℝ) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (q : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : Field M m 𝒟.L) :
    𝒟.atomVal m τ (𝒟.seeFull m Pt) V q tag Z α = 𝒟.seeHard m Pt q α := by
  have h1 : 𝒟.spins m (𝒟.seeFull m Pt) V q Z = q := by
    funext x
    unfold spins
    rw [ite_eq_left (𝒟.see_full_hole m Pt x)]
  have h2 : ∀ ξ B, 𝒟.attach m (𝒟.seeFull m Pt) ξ B = 1 := by
    intro ξ B
    unfold attach cutOn
    have h3 : B \ 𝒟.hole m (𝒟.seeFull m Pt) = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr fun x _ => 𝒟.see_full_hole m Pt x
    rw [h3, Finset.prod_empty]
  rw [𝒟.see_att_eq m hα, h1, h2, one_mul, see_full_hard]

end GasData

/-- **The hard function is at most the size of the letter**, for all spins. -/
theorem see_hard_bound (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m → ∀ α : Atom m 𝒟.L, 𝒟.SeeIsAtt m α →
      ∀ (Pt : Finset (Seed m 𝒟.L)) (q : TorusConfig M (m * 𝒟.L)), |𝒟.seeHard m Pt q α| ≤ 𝒟.seeSize m α := by
  refine ((letter_envelope M hM T hT ch K hd0 hd0_lt hσ).and (see_reg hT)).mono ?_
  rintro 𝒟 ⟨hlet, hreg⟩ m _ hm α hα Pt q
  obtain ⟨-, -, -, -, -, -, ht'0, -, -⟩ := see_nums hreg
  let tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L := fun _ => (⟨0, NeZero.pos _⟩, ⟨0, NeZero.pos _⟩)
  have h0 := 𝒟.see_full_val m hα 𝒟.t' Pt (fun _ => 1) q tag 0
  rw [← h0]
  by_cases hcov : α.IsCov
  · have h1 := see_cov_val hreg m hm hcov 𝒟.t' (𝒟.seeFull m Pt) (fun _ => 1) q tag 0
    unfold GasData.seeSize
    rwa [ite_eq_left hcov]
  · have hns : ∀ s, α ≠ .seed s := by rintro s rfl; exact hα
    have hfree : 𝒟.Free m (𝒟.seeFull m Pt) α := by
      cases α <;> first | exact absurd hα not_false | exact trivial
    have h2 := (hlet m hm α hcov hns).1 𝒟.t' (Or.inl rfl) (𝒟.seeFull m Pt) hfree (fun _ => 1) (fun e _ _ _ => by
      have h3 : torusBondChord M m (fun _ => (1 : M.G)) e = 0 := by
        have h5 : M.chordDist 1 1 ^ 2 = 0 := by
          rw [chordDist_sq_def, sub_self]; simp [frobNormSq, frobInner]
        exact pow_eq_zero_iff two_ne_zero |>.mp h5
      rw [h3]; exact ht'0.le) q tag 0
    have h4 : 𝒟.fieldSq m α 0 = 0 := by unfold GasData.fieldSq; simp
    rw [h4, mul_zero, Real.exp_zero, mul_one] at h2
    unfold GasData.seeSize
    rwa [ite_eq_right hcov, ite_eq_right fun ⟨s, hs⟩ => hns s hs]

/-! ### 2. The sites that a hard function reads -/

/-- Far bonds always pass a mask. -/
theorem see_mask_big (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ k : ℕ, 𝒟.R / 4 ≤ k →
      2 * Real.sqrt (M.repDim : ℝ) ≤ 𝒟.t * Real.exp ((k : ℝ) / maskLen 𝒟.fam) := by
  refine ((see_reg hT).and ((see_const (fun 𝒟 => 2 * Real.sqrt (M.repDim : ℝ)) fun _ _ _ _ _ _ _ => rfl).and
    (see_const (fun 𝒟 => 8 * |maskLen 𝒟.fam|) fun _ _ _ _ _ _ _ => rfl))).mono ?_
  rintro 𝒟 ⟨hreg, h1, h2⟩ k hk
  obtain ⟨hl, -, hp1, -, -, ht0, -, -, -⟩ := see_nums hreg
  have hml : 0 < maskLen 𝒟.fam := by unfold maskLen; have := 𝒟.fam.hm_op; positivity
  rw [abs_of_pos hml] at h2
  have hk' : 𝒟.ell ^ 2 / 8 ≤ k := by
    have h3 : (𝒟.R : ℝ) < 4 * ((k : ℝ) + 1) := by
      have : 𝒟.R < 4 * (k + 1) := by omega
      exact_mod_cast this
    nlinarith [hreg.R_lo]
  have h4 : 𝒟.ell ≤ (k : ℝ) / maskLen 𝒟.fam := by
    rw [le_div_iff₀ hml]
    nlinarith
  calc 2 * Real.sqrt (M.repDim : ℝ) ≤ 𝒟.ell := h1
    _ ≤ Real.exp (𝒟.ell / 2) := by
        have := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ 𝒟.ell / 2)
        nlinarith
    _ ≤ 𝒟.p * Real.exp (𝒟.ell / 2) := le_mul_of_one_le_left (Real.exp_pos _).le hp1
    _ = 𝒟.t * Real.exp 𝒟.ell := by
        rw [hreg.t_eq, mul_comm (Real.exp _) 𝒟.p, mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h4) ht0.le

end PCMMassGap
