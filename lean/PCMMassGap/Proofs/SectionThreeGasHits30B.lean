-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasDefs30B
public import PCMMassGap.Proofs.SectionThreeGasData30B
public import PCMMassGap.Proofs.SectionThreeGasHitsTail30B
public import PCMMassGap.Proofs.SectionThreeGasHitsOld30B
public import PCMMassGap.Proofs.SectionThreeGasHitsScale30B
import Mathlib

/-!
# Section 3, the gas of one step: sums of the envelopes

`v1.tex` lines 1099-1130, `[SharpO4, end of the proof of Lemma 5.3, (5.29)]`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-- The atoms as a sum of their sixteen classes. -/
def hit_atomEquiv (m L : ℕ) : Atom m L ≃
    (Seed m L ⊕ StepModel.VacIdx m L ⊕ CoarseRow m ⊕ (FineRow m L × Finset (TorusSite (m * L)) × Bool)) ⊕
    ((CoarseRow m × Finset (TorusSite m) × Bool) ⊕
      TorusSite (m * L) ⊕ (TorusSite (m * L) × LatSub (m * L) × Fin (m * L))) ⊕
    ((TorusSite (m * L) × Finset (TorusSite (m * L))) ⊕ TorusSite (m * L) ⊕
      Finset (TorusSite (m * L)) ⊕ Finset (TorusSite (m * L))) ⊕
    (TorusBond (m * L) ⊕ TorusSite m ⊕ TorusSite (m * L)) ⊕
    ((TorusSite (m * L) × LatSub (m * L) × LatInv (m * L) × Fin (m * L) × Fin 8) ⊕
      (Finset (TorusSite (m * L)) × Finset (TorusBond (m * L)))) where
  toFun := Atom.toSum
  invFun
    | .inl (.inl s) => .seed s
    | .inl (.inr (.inl i)) => .vac i
    | .inl (.inr (.inr (.inl E))) => .defect E
    | .inl (.inr (.inr (.inr q))) => .inTail q.1 q.2.1 q.2.2
    | .inr (.inl (.inl q)) => .outTail q.1 q.2.1 q.2.2
    | .inr (.inl (.inr (.inl x))) => .theta x
    | .inr (.inl (.inr (.inr q))) => .oldB q.1 q.2.1 q.2.2
    | .inr (.inr (.inl (.inl q))) => .oldW q.1 q.2
    | .inr (.inr (.inl (.inr (.inl x)))) => .lin x
    | .inr (.inr (.inl (.inr (.inr (.inl J))))) => .quad J
    | .inr (.inr (.inl (.inr (.inr (.inr J))))) => .det J
    | .inr (.inr (.inr (.inl (.inl e)))) => .edge e
    | .inr (.inr (.inr (.inl (.inr (.inl Y))))) => .noise Y
    | .inr (.inr (.inr (.inl (.inr (.inr x))))) => .chart x
    | .inr (.inr (.inr (.inr (.inl q)))) => .covB q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
    | .inr (.inr (.inr (.inr (.inr q)))) => .covW q.1 q.2
  left_inv a := by cases a <;> rfl
  right_inv q := by
    rcases q with (s | i | E | q) | (q | x | q) | (q | x | J | J) | (e | Y | x) | (q | q) <;> rfl

/-- A sum over a sum type of sixteen types, in the shape of `Atom.toSum`. -/
lemma hit_sum16 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 : Type*} [Fintype A1] [Fintype A2]
    [Fintype A3] [Fintype A4] [Fintype A5] [Fintype A6] [Fintype A7] [Fintype A8] [Fintype A9] [Fintype A10]
    [Fintype A11] [Fintype A12] [Fintype A13] [Fintype A14] [Fintype A15] [Fintype A16]
    (f : (A1 ⊕ A2 ⊕ A3 ⊕ A4) ⊕ (A5 ⊕ A6 ⊕ A7) ⊕ (A8 ⊕ A9 ⊕ A10 ⊕ A11) ⊕ (A12 ⊕ A13 ⊕ A14) ⊕ (A15 ⊕ A16) → ℝ) :
    ∑ q, f q = (∑ a, f (.inl (.inl a)) + (∑ a, f (.inl (.inr (.inl a))) + (∑ a, f (.inl (.inr (.inr (.inl a)))) +
        ∑ a, f (.inl (.inr (.inr (.inr a))))))) +
      ((∑ a, f (.inr (.inl (.inl a))) + (∑ a, f (.inr (.inl (.inr (.inl a)))) +
        ∑ a, f (.inr (.inl (.inr (.inr a)))))) +
      ((∑ a, f (.inr (.inr (.inl (.inl a)))) + (∑ a, f (.inr (.inr (.inl (.inr (.inl a))))) +
        (∑ a, f (.inr (.inr (.inl (.inr (.inr (.inl a)))))) +
          ∑ a, f (.inr (.inr (.inl (.inr (.inr (.inr a))))))))) +
      ((∑ a, f (.inr (.inr (.inr (.inl (.inl a))))) + (∑ a, f (.inr (.inr (.inr (.inl (.inr (.inl a)))))) +
        ∑ a, f (.inr (.inr (.inr (.inl (.inr (.inr a)))))))) +
      (∑ a, f (.inr (.inr (.inr (.inr (.inl a))))) + ∑ a, f (.inr (.inr (.inr (.inr (.inr a))))))))) := by
  simp only [Fintype.sum_sum_type]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The sum over the atoms, class by class. -/
lemma hit_all {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m] (hf : 𝒟.HitFacts)
    (hs : 𝒟.HitState m) (Y : TorusSite m) :
    ∑ α, 𝒟.hitAt m Y α ≤ 16 * (200 * (𝒟.hitEps * 𝒟.hitLam)) := by
  rw [← (hit_atomEquiv m 𝒟.L).symm.sum_comp]
  rw [hit_sum16]
  have h1 := GasData.hit_seed m hf Y
  have h2 := GasData.hit_vac m hf Y
  have h3 := GasData.hit_defect m hf Y
  have h4 := GasData.hit_inTail m hf Y
  have h5 := GasData.hit_outTail m hf Y
  have h6 := GasData.hit_theta m hf Y
  have h7 := GasData.hit_oldB hf hs Y
  have h8 := GasData.hit_oldW hf hs Y
  have h9 := GasData.hit_lin m hf Y
  have h10 := GasData.hit_quad m hf Y
  have h11 := GasData.hit_det m hf Y
  have h12 := GasData.hit_edge m hf Y
  have h13 := GasData.hit_noise m hf Y
  have h14 := GasData.hit_chart m hf Y
  have h15 := GasData.hit_covB hf hs Y
  have h16 := GasData.hit_covW hf hs Y
  change (∑ s, 𝒟.hitAt m Y (.seed s) + (∑ i, 𝒟.hitAt m Y (.vac i) + (∑ E, 𝒟.hitAt m Y (.defect E) +
      ∑ q : FineRow m 𝒟.L × Finset (TorusSite (m * 𝒟.L)) × Bool, 𝒟.hitAt m Y (.inTail q.1 q.2.1 q.2.2)))) +
    ((∑ q : CoarseRow m × Finset (TorusSite m) × Bool, 𝒟.hitAt m Y (.outTail q.1 q.2.1 q.2.2) +
      (∑ x, 𝒟.hitAt m Y (.theta x) +
        ∑ q : TorusSite (m * 𝒟.L) × LatSub (m * 𝒟.L) × Fin (m * 𝒟.L), 𝒟.hitAt m Y (.oldB q.1 q.2.1 q.2.2))) +
    ((∑ q : TorusSite (m * 𝒟.L) × Finset (TorusSite (m * 𝒟.L)), 𝒟.hitAt m Y (.oldW q.1 q.2) +
      (∑ x, 𝒟.hitAt m Y (.lin x) + (∑ J, 𝒟.hitAt m Y (.quad J) + ∑ J, 𝒟.hitAt m Y (.det J)))) +
    ((∑ e, 𝒟.hitAt m Y (.edge e) + (∑ X, 𝒟.hitAt m Y (.noise X) + ∑ x, 𝒟.hitAt m Y (.chart x))) +
    (∑ q : TorusSite (m * 𝒟.L) × LatSub (m * 𝒟.L) × LatInv (m * 𝒟.L) × Fin (m * 𝒟.L) × Fin 8,
        𝒟.hitAt m Y (.covB q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) +
      ∑ q : Finset (TorusSite (m * 𝒟.L)) × Finset (TorusBond (m * 𝒟.L)),
        𝒟.hitAt m Y (.covW q.1 q.2))))) ≤ _
  linarith

/-- The class of the state in the regime of the constants. -/
lemma hit_state (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts) (d0 σ : ℝ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => InClass 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H 𝒟.S ∧
      𝒟.N.For 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H 𝒟.S :=
  ⟨1, 0, one_pos, fun _ _ _ _ _ _ _ => ⟨16, le_rfl, fun _ _ _ _ _ _ _ _ _ => ⟨0, 0, fun _ _ _ _ => ⟨0,
    fun _ _ _ _ _ _ _ _ _ _ hS _ hN => ⟨hS, hN⟩⟩⟩⟩⟩

/-- A consequence of a statement in the regime. -/
lemma GasRegime.hit_mono {M : PCMGroupRep} {hM : IsSimpleNonAbelianModel M}
    {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {ch : LieChart M T} {K : O4Consts}
    {d0 σ : ℝ} {Q Q' : GasData M σ → Prop} (h : GasRegime M hM T ch K d0 σ Q) (hQ : ∀ 𝒟, Q 𝒟 → Q' 𝒟) :
    GasRegime M hM T ch K d0 σ Q' := by
  obtain ⟨W₁, D₁, hW₁, h⟩ := h
  refine ⟨W₁, D₁, hW₁, fun W D hW hD δ hδ hδ_le => ?_⟩
  obtain ⟨L₁, h16, h⟩ := h W D hW hD δ hδ hδ_le
  refine ⟨L₁, h16, fun L hL neL hLL hdy fam hfam hr B => ?_⟩
  obtain ⟨C₁, P₁, h⟩ := h L hL neL hLL hdy fam hfam hr B
  refine ⟨C₁, P₁, fun Cadm P hC hP => ?_⟩
  obtain ⟨H₁, h⟩ := h Cadm P hC hP
  exact ⟨H₁, fun H' hH' h' lists hcap hinv b hb1 hb2 S hS N hN =>
    hQ _ (h H' hH' h' lists hcap hinv b hb1 hb2 S hS N hN)⟩

/-- **G5a. Sums of the envelopes at a support hit.** The envelopes, multiplied by the gains and by
`exp((gasExponent + 2) load)`, have a sum of at most `(16 R' + 1)⁻²` over all atoms whose complete support contains
a given site. This is the smallness in `[SharpO4, (5.29)]`. All envelopes are explicit, so this is counting:

* seeds, defaults, smooth letters: at most `C L² R²` atoms at a site;
* tails: the sum over all sets `J` is a product over sites, bounded by
  `exp(C_L ∑_y exp(-(2 d_y / R' + 4) (R^{3/4} - C)))`, and the winding ones have the same envelope;
* `quad`, `det`: at most `(C R²)^k` connected sets of `k` sites at a site, against `exp(-k R^{3/4})`;
* old errors and covers: `load ≤ 32 s / L + 32`, so `L ≥ 2^18` leaves `exp(32 s)` for the
  polynomials in `s`. The factor `R^D` is paid by `H^{19/10 - 2.05}`.

TeX: 1099-1130. O4: (5.4), (5.21), (5.29), end of the proof of Lemma 5.3, Appendix D.1 class 5.
Existing tools: `torusSiteDist_ball_card_le`, `appD_weighted_eighth_path_sum_small`, `TorusRecord.dist_le`. -/
theorem atom_hits (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m → ∀ Y : TorusSite m,
      ∑ α ∈ Finset.univ.filter (fun α : Atom m 𝒟.L => Y ∈ 𝒟.supp m α),
        𝒟.gain m α * 𝒟.maj m α * Real.exp ((gasExponent + 2) * (𝒟.load m α : ℝ)) ≤
          (((16 * 𝒟.R' + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  refine (((hit_facts M hM T ch K d0 σ).and (hit_period M hM T ch K d0 σ)).and
    (hit_state M hM T ch K d0 σ)).hit_mono ?_
  rintro 𝒟 ⟨⟨hf, hper⟩, hS, hN⟩ m _ hm Y
  rw [Finset.sum_filter]
  exact (hit_all hf ⟨hS, hN, hper m hm⟩ Y).trans (GasData.hit_budget hf)

end PCMMassGap
