-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeStep30B
public import PCMMassGap.Proofs.SectionThreeC8Calculus30B
import Mathlib

/-!
# Section 3, the vacuum part: turns of the square, and what a regular family requires

* `vac_mul`, `vac_turn`: composition and inverses of the eight maps `squareAct κ g`.
* `vac_bulkWeight_turn`: the short labels of a family that satisfies `bulk_square` give a weight of supports
  that commutes with the turns of the torus, exactly and at every period.
* `vac_setWeight_turn`: for a regular family the full weight `setWeight` commutes with the turns up to
  `2 |X| cap exp(-A n / (64 R))`, where `n` is the period. A weight of supports that does not depend on
  the period and is represented by a regular family is therefore exactly invariant.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-! ### 1. The eight turns -/

/-- Composition table of the eight symmetries: first `g`, then `s`. -/
def vac_mul (s g : Fin 8) : Fin 8 :=
  (![![0, 1, 2, 3, 4, 5, 6, 7], ![1, 2, 3, 0, 5, 6, 7, 4], ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 0, 1, 2, 7, 4, 5, 6], ![4, 7, 6, 5, 0, 3, 2, 1], ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 5, 4, 7, 2, 1, 0, 3], ![7, 6, 5, 4, 3, 2, 1, 0]] : Fin 8 → Fin 8 → Fin 8) s g

/-- Inverse of a symmetry. -/
def vac_inv (g : Fin 8) : Fin 8 := (![0, 3, 2, 1, 4, 5, 6, 7] : Fin 8 → Fin 8) g

lemma vac_mul_inv (g : Fin 8) : vac_mul g (vac_inv g) = 0 := by revert g; decide
lemma vac_inv_mul (g : Fin 8) : vac_mul (vac_inv g) g = 0 := by revert g; decide
lemma vac_mul_assoc (s g k : Fin 8) : vac_mul (vac_mul s g) k = vac_mul s (vac_mul g k) := by
  revert s g k; decide
lemma vac_zero_mul (g : Fin 8) : vac_mul 0 g = g := by revert g; decide

section Turn

variable {A : Type*} [AddCommGroup A] (κ : A)

lemma vac_act_zero (x : A × A) : squareAct κ 0 x = x := rfl

lemma vac_act_mul (s g : Fin 8) (x : A × A) :
    squareAct κ s (squareAct κ g x) = squareAct κ (vac_mul s g) x := by
  rcases x with ⟨a, b⟩
  fin_cases s <;> fin_cases g <;> simp [squareAct, vac_mul]

/-- A turn as a permutation. -/
def vac_turn (g : Fin 8) : A × A ≃ A × A where
  toFun := squareAct κ g
  invFun := squareAct κ (vac_inv g)
  left_inv x := by rw [vac_act_mul, vac_inv_mul, vac_act_zero]
  right_inv x := by rw [vac_act_mul, vac_mul_inv, vac_act_zero]

@[simp] lemma vac_turn_apply (g : Fin 8) (x : A × A) : vac_turn κ g x = squareAct κ g x := rfl

/-- A turn about any point is additive up to the turn about the origin. -/
lemma vac_act_add (g : Fin 8) (x y : A × A) :
    squareAct κ g (x + y) = squareAct κ g x + squareAct 0 g y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  fin_cases g <;> simp [squareAct] <;> abel_nf <;> simp

/-- Composition of indices as a permutation. -/
def vac_mulEquiv (s : Fin 8) : Fin 8 ≃ Fin 8 where
  toFun := vac_mul s
  invFun := vac_mul (vac_inv s)
  left_inv g := by revert g s; decide
  right_inv g := by revert g s; decide

@[simp] lemma vac_mulEquiv_apply (s g : Fin 8) : vac_mulEquiv s g = vac_mul s g := rfl

end Turn

lemma vac_squareSym_eq (g : Fin 8) (z : LatticeSite) : squareSym g z = squareAct 0 g z := by
  rcases z with ⟨a, b⟩
  fin_cases g <;> simp [squareSym, squareAct]

lemma vac_proj_sym (n : ℕ) (g : Fin 8) (z : LatticeSite) :
    projTorus n (squareSym g z) = squareAct 0 g (projTorus n z) := by
  rcases z with ⟨a, b⟩
  fin_cases g <;> simp [squareSym, squareAct, projTorus]

/-- A turned configuration, seen from an anchor. -/
lemma vac_anchored_turn {M : PCMGroupRep} {n : ℕ} (κ : ZMod n) (q : TorusConfig M n) (g : Fin 8)
    (o : TorusSite n) :
    anchoredCfg (fun x => q (squareAct κ g x)) o =
      fun z => anchoredCfg q (squareAct κ g o) (squareSym g z) := by
  funext z
  simp only [anchoredCfg]
  rw [vac_act_add, vac_proj_sym]

/-! ### 2. Weights of supports of a regular family -/

/-- The part of `ErrFamily.setWeight` that comes from the short bulk labels. -/
noncomputable def vac_bulkWeight {M : PCMGroupRep} (F : ErrFamily M) (R n : ℕ) [NeZero n]
    (V : TorusConfig M n) (X : Finset (TorusSite n)) : ℝ :=
  ∑ o : TorusSite n, ∑' l : Finset LatticeSite × ℕ,
    if IsShort n R l.2 ∧ l.1.image (fun x => o + projTorus n x) = X then
      F.bulk l.1 l.2 (anchoredCfg V o) else 0

/-- The part of `ErrFamily.setWeight` that comes from the winding labels. -/
noncomputable def vac_windWeight {M : PCMGroupRep} (F : ErrFamily M) (n : ℕ) [NeZero n]
    (V : TorusConfig M n) (X : Finset (TorusSite n)) : ℝ :=
  ∑ o : TorusSite n, ∑' s : ℕ, F.wind n o X s V

lemma vac_setWeight_split {M : PCMGroupRep} (F : ErrFamily M) (R n : ℕ) [NeZero n]
    (V : TorusConfig M n) (X : Finset (TorusSite n)) :
    F.setWeight R n V X = vac_bulkWeight F R n V X + vac_windWeight F n V X := by
  unfold ErrFamily.setWeight vac_bulkWeight vac_windWeight
  rw [← Finset.sum_add_distrib]

/-- Turn of a finite set of `ℤ²`. -/
def vac_setTurn (g : Fin 8) : Finset LatticeSite ≃ Finset LatticeSite where
  toFun X := X.image (squareSym g)
  invFun X := X.image (squareSym (vac_inv g))
  left_inv X := by
    have h : ∀ z, squareSym (vac_inv g) (squareSym g z) = z := fun z => by
      rw [vac_squareSym_eq, vac_squareSym_eq, vac_act_mul, vac_inv_mul, vac_act_zero]
    ext z
    simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨w, hw, e⟩, e'⟩ => by rw [← e', ← e, h]; exact hw, fun hz => ⟨_, ⟨z, hz, rfl⟩, h z⟩⟩
  right_inv X := by
    have h : ∀ z, squareSym g (squareSym (vac_inv g) z) = z := fun z => by
      rw [vac_squareSym_eq, vac_squareSym_eq, vac_act_mul, vac_mul_inv, vac_act_zero]
    ext z
    simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨w, hw, e⟩, e'⟩ => by rw [← e', ← e, h]; exact hw, fun hz => ⟨_, ⟨z, hz, rfl⟩, h z⟩⟩

/-- The short labels of a family with `bulk_square` give a weight that commutes with the turns. -/
theorem vac_bulkWeight_turn {M : PCMGroupRep} (F : ErrFamily M)
    (hsq : ∀ X s (g : Fin 8) q,
      F.bulk (X.image (squareSym g)) s q = F.bulk X s (fun x => q (squareSym g x)))
    (R n : ℕ) [NeZero n] (g : Fin 8) (V : TorusConfig M n) (X : Finset (TorusSite n)) :
    vac_bulkWeight F R n (fun x => V (squareAct 0 g x)) X =
      vac_bulkWeight F R n V (X.image (squareAct 0 g)) := by
  unfold vac_bulkWeight
  conv_rhs => rw [← (vac_turn (0 : ZMod n) g).sum_comp]
  refine Finset.sum_congr rfl fun o _ => ?_
  conv_rhs => rw [← (Equiv.prodCongr (vac_setTurn g) (Equiv.refl ℕ)).tsum_eq]
  refine tsum_congr fun l => ?_
  have hinj : Function.Injective (squareAct (0 : ZMod n) g) := (vac_turn (0 : ZMod n) g).injective
  have himg : ((vac_setTurn g) l.1).image (fun x => squareAct 0 g o + projTorus n x) =
      (l.1.image fun x => o + projTorus n x).image (squareAct 0 g) := by
    change (l.1.image (squareSym g)).image _ = _
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun x _ => ?_
    simp only [Function.comp_apply]
    rw [vac_proj_sym, vac_act_add]
  have hcond : ((vac_setTurn g) l.1).image (fun x => squareAct 0 g o + projTorus n x) =
      X.image (squareAct 0 g) ↔ l.1.image (fun x => o + projTorus n x) = X := by
    rw [himg]
    exact ⟨fun h => Finset.image_injective hinj h, fun h => by rw [h]⟩
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst, Prod.map_snd, id, vac_turn_apply,
    hcond]
  refine if_congr Iff.rfl ?_ rfl
  rw [vac_anchored_turn]
  exact (hsq l.1 l.2 g _).symm

/-- The winding labels of a regular family are exponentially small in the period. -/
lemma vac_windWeight_le {M : PCMGroupRep}
    {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} {Cadm P H A cap : ℝ}
    {F : ErrFamily M} (hF : F.Reg T L Cadm P H A cap) (hA : 0 ≤ A) (n : ℕ) [NeZero n]
    (hn : LevelPeriod M L Cadm H n) (X : Finset (TorusSite n)) (V : TorusConfig M n)
    (hV : SmallOnTorus M n (4 * terminalCutoff P H) X V) :
    |vac_windWeight F n V X| ≤
      X.card * (cap * Real.exp (-(A * (n / (64 * levelRad H))))) := by
  have hone : ∀ o : TorusSite n, |∑' s : ℕ, F.wind n o X s V| ≤
      if o ∈ X then cap * Real.exp (-(A * (n / (64 * levelRad H)))) else 0 := by
    intro o
    obtain ⟨N, hN0, hN, hcap⟩ := hF.wind_bound n hn o
    have hle : ∀ s, |F.wind n o X s V| ≤ N (X, s) := fun s => (hN X s).abs_le hV
    have hzero : ∀ s, F.wind n o X s V ≠ 0 → o ∈ X ∧ (n : ℝ) / (64 * levelRad H) ≤ s := by
      intro s hs
      have hne : F.wind n o X s ≠ 0 := fun h => hs (by rw [h]; rfl)
      obtain ⟨-, h2, h3, -, -⟩ := hF.wind_shape n hn o X s hne
      refine ⟨h3, ?_⟩
      unfold IsShort at h2
      have h4 : (n : ℝ) ≤ 64 * s * levelRad H := by exact_mod_cast not_lt.mp h2
      rcases Nat.eq_zero_or_pos (levelRad H) with h0 | h0
      · rw [h0]; simp
      · have h5 : (0 : ℝ) < levelRad H := by exact_mod_cast h0
        rw [div_le_iff₀ (by positivity)]
        linarith
    have hterm : ∀ s, |F.wind n o X s V| ≤
        Real.exp (-(A * (n / (64 * levelRad H)))) * (Real.exp (A * s) * N (X, s)) := by
      intro s
      by_cases hs : F.wind n o X s V = 0
      · rw [hs, abs_zero]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hN0 _))
      · refine (hle s).trans ?_
        rw [← mul_assoc, ← Real.exp_add]
        refine le_mul_of_one_le_left (hN0 _) (Real.one_le_exp ?_)
        have := mul_le_mul_of_nonneg_left (hzero s hs).2 hA
        linarith
    have hsumm : Summable fun s : ℕ => Real.exp (A * s) * N (X, s) := by
      refine summable_of_sum_le (c := cap) (fun s => mul_nonneg (Real.exp_pos _).le (hN0 _)) ?_
      intro u
      have := hcap (u.image fun s => (X, s))
      rwa [Finset.sum_image fun a _ b _ h => (Prod.mk.inj h).2] at this
    have htsum : ∑' s : ℕ, Real.exp (A * s) * N (X, s) ≤ cap := by
      refine hsumm.tsum_le_of_sum_le fun u => ?_
      have := hcap (u.image fun s => (X, s))
      rwa [Finset.sum_image fun a _ b _ h => (Prod.mk.inj h).2] at this
    split_ifs with ho
    · have h1 := (hsumm.mul_left (Real.exp (-(A * (n / (64 * levelRad H))))))
      have h2 : |∑' s : ℕ, F.wind n o X s V| ≤ ∑' s : ℕ, |F.wind n o X s V| := by
        have h3 : Summable fun s => |F.wind n o X s V| :=
          Summable.of_nonneg_of_le (fun s => abs_nonneg _) hterm h1
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun s => F.wind n o X s V)
          (by simpa [Real.norm_eq_abs] using h3)
      refine h2.trans ((Summable.tsum_le_tsum hterm
        (Summable.of_nonneg_of_le (fun s => abs_nonneg _) hterm h1) h1).trans ?_)
      rw [tsum_mul_left, mul_comm]
      exact mul_le_mul_of_nonneg_right htsum (Real.exp_pos _).le
    · have h0 : ∀ s, F.wind n o X s V = 0 := fun s => by
        by_contra hs; exact ho (hzero s hs).1
      simp [h0]
  unfold vac_windWeight
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun o _ => hone o).trans ?_)
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- **What a regular family requires.** The weight of supports of a regular family commutes with every turn
`g` up to an error that is exponentially small in the period. -/
theorem vac_setWeight_turn {M : PCMGroupRep}
    {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} {Cadm P H A cap : ℝ}
    {F : ErrFamily M} (hF : F.Reg T L Cadm P H A cap) (hA : 0 ≤ A) (n : ℕ) [NeZero n]
    (hn : LevelPeriod M L Cadm H n) (g : Fin 8) (X : Finset (TorusSite n)) (V : TorusConfig M n)
    (hV : SmallOnTorus M n (4 * terminalCutoff P H) (X.image (squareAct 0 g)) V)
    (hV' : SmallOnTorus M n (4 * terminalCutoff P H) X fun x => V (squareAct 0 g x)) :
    |F.setWeight (levelRad H) n (fun x => V (squareAct 0 g x)) X -
        F.setWeight (levelRad H) n V (X.image (squareAct 0 g))| ≤
      2 * (X.card * (cap * Real.exp (-(A * (n / (64 * levelRad H)))))) := by
  have h1 := vac_windWeight_le hF hA n hn X _ hV'
  have h2 := vac_windWeight_le hF hA n hn _ V hV
  rw [Finset.card_image_of_injective _
    (show Function.Injective (squareAct (0 : ZMod n) g) from (vac_turn (0 : ZMod n) g).injective)] at h2
  rw [vac_setWeight_split, vac_setWeight_split, vac_bulkWeight_turn F hF.bulk_square, add_sub_add_left_eq_sub]
  refine (abs_sub _ _).trans ?_
  linarith

end PCMMassGap
