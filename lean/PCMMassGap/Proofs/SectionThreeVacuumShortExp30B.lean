-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumFullExp30B
public import PCMMassGap.Proofs.SectionThreeVacuumAnchor30B
public import PCMMassGap.Proofs.SectionThreeOrbitPlaneCoef30B
import Mathlib

/-!
# Section 3, the vacuum part: connected expectations at the coupling of the step

The cut kernels do not annihilate constants, so the vertices of the short model contain the terms `κ² / (2 g²)` with
`κ` of size `exp(-c R)`. They have no expansion as `g → 0`. All comparisons are therefore made at the coupling of the
step.

* `VacData.torV`: the spins `exp(g y)` on a torus, for a field `y` on the ball.
* `VacData.cutAt`: the vertices with their cutoffs at one anchor. `VacData.polAt`: the polynomials of the vertices with
  complete kernels at one anchor.
* `VacData.cumAt`: the connected expectations of one anchor with at most three others in the ball.
* `CoefRegime`: the regime together with the coefficient families of the complete vertices.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter

variable {M : PCMGroupRep} {σ : ℝ}

/-! ### 1. The objects -/

namespace VacData

variable (𝒟 : VacData M σ) (m : ℕ) [NeZero m]

/-- The field `y` on the ball, read on the torus. -/
noncomputable def torY (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) : TorusSite m → Fin M.dim → ℝ :=
  fun x a => 𝒟.extTor m y (x, a)

/-- The spins `exp(g y)` on the torus. -/
noncomputable def torV (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) : TorusConfig M m :=
  fun x => expG M 𝒟.T fun a => 𝒟.g * 𝒟.torY m y x a

/-- The anchors that a cluster of at most four vertices through `0` can reach. They keep a distance of `56 R'` from the
edge of `ball`, where the fields are cut off. -/
noncomputable def nearBall : Finset LatticeSite := latticeBall (8 * 𝒟.R')

/-- The ball of radius `8 R'` around the anchor `0` on the torus. -/
noncomputable def nearTor : Finset (TorusSite m) := 𝒟.nearBall.image (projTorus m)

/-- The vertices with their cutoffs at the anchor `O`. -/
noncomputable def cutAt (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) (O : TorusSite m)
    (Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)) : ℝ :=
  ∑ i : StepModel.VacIdx m 𝒟.L, if StepModel.vacAnchor m i = O then 𝒟.cutV m (𝒟.torV m y) i Z else 0

/-- The polynomials through order four of the vertices at the anchor `O`, for the coefficient families `V`. -/
noncomputable def polAt (V : Fin 4 → Fam (Leg M.dim)) (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) (O : TorusSite m)
    (Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)) : ℝ :=
  ∑ j : Fin 4, 𝒟.g ^ ((j : ℕ) + 1) * ((V j).ev (shFld 𝒟.L (cen O) (zFld (L := 𝒟.L) (𝒟.torY m y) Z))).1

/-- Connected expectations of `f 0` with at most three factors `f O`, `O` in `nearTor`, with the signs and factorials of
the logarithm. -/
noncomputable def cumAt (μ : Measure (EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)))
    (f : TorusSite m → EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) → ℝ) : ℝ :=
  ∑ n ∈ Finset.range 4, ((-1) ^ n / ((n + 1).factorial : ℝ)) *
    ∑ O ∈ Fintype.piFinset fun _ : Fin n => 𝒟.nearTor m, cexp μ (Fin.cons (f 0) fun t => f (O t))

/-- The families `V` are the coefficients of the vertices with complete kernels at the depth of the step. -/
def IsCoef (β τ B r : ℝ) (V : Fin 4 → Fam (Leg M.dim)) : Prop :=
  ∃ s : DI M 𝒟.L σ β, s.h = 𝒟.h ∧ s.l = 𝒟.lists ∧ VertexOrders M 𝒟.T 𝒟.fam 𝒟.spec s τ B r V

/-- The error that one of the four comparisons may have. -/
noncomputable def quarter : ℝ := 1 / 8 * 𝒟.H' ^ (-(21 / 10 : ℝ))

end VacData

/-! ### 2. The regime with the coefficient families -/

/-- `Q` holds for all data of one step and all coefficient families of the vertices. The rate `τ`, the bound `B` and the
radius `r` of the families are fixed before `Cadm`, `P` and `H'`. -/
def CoefRegime (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (K : O4Consts) (d0 σ : ℝ)
    (Q : VacData M σ → (Fin 4 → Fam (Leg M.dim)) → Prop) : Prop :=
  ∃ L₀ : ℕ, ∀ fr : VacFrame M, fr.Ok hM T K d0 L₀ → ∀ β : ℝ, 1 ≤ β → ∀ τ B r : ℝ,
    TorCtx M fr.T fr.L fr.fam fr.spec τ → 0 ≤ B → 0 < r → r ≤ 1 → 7 * τ ≤ σ * fr.L → ∃ P₀ : ℝ, ∀ Cadm P : ℝ, P₀ ≤ P →
      ∀ᶠ H' : ℝ in atTop, ∀ (h : ℕ) (b : ℝ) (lists lists' : CanonLists M σ) (al ka : ℝ),
        (fr.data Cadm P H' h b lists lists' al ka).Depth β → ∀ V : Fin 4 → Fam (Leg M.dim),
          (fr.data Cadm P H' h b lists lists' al ka).IsCoef β τ B r V →
            Q (fr.data Cadm P H' h b lists lists' al ka) V

section Regime

variable {hM : IsSimpleNonAbelianModel M} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {K : O4Consts}
  {d0 : ℝ} {Q Q' : VacData M σ → (Fin 4 → Fam (Leg M.dim)) → Prop}

lemma VacFrame.Ok.mono {fr : VacFrame M} {L₀ L₁ : ℕ} (h : fr.Ok hM T K d0 L₁) (hL : L₀ ≤ L₁) : fr.Ok hM T K d0 L₀ :=
  { h with L_le := hL.trans h.L_le }

lemma CoefRegime.and (h : CoefRegime M hM T K d0 σ Q) (h' : CoefRegime M hM T K d0 σ Q') :
    CoefRegime M hM T K d0 σ fun 𝒟 V => Q 𝒟 V ∧ Q' 𝒟 V := by
  obtain ⟨L₀, h1⟩ := h
  obtain ⟨L₁, k1⟩ := h'
  refine ⟨max L₀ L₁, fun fr hfr β hβ τ B r H hB hr hr1 hσ => ?_⟩
  obtain ⟨P₀, h2⟩ := h1 fr (hfr.mono (le_max_left _ _)) β hβ τ B r H hB hr hr1 hσ
  obtain ⟨P₁, k2⟩ := k1 fr (hfr.mono (le_max_right _ _)) β hβ τ B r H hB hr hr1 hσ
  refine ⟨max P₀ P₁, fun Cadm P hP => ?_⟩
  filter_upwards [h2 Cadm P ((le_max_left _ _).trans hP), k2 Cadm P ((le_max_right _ _).trans hP)]
    with H' h3 k3 h b lists lists' al ka hD V hV
  exact ⟨h3 h b lists lists' al ka hD V hV, k3 h b lists lists' al ka hD V hV⟩

lemma CoefRegime.mono (h : CoefRegime M hM T K d0 σ Q) (hQ : ∀ 𝒟 V, Q 𝒟 V → Q' 𝒟 V) :
    CoefRegime M hM T K d0 σ Q' := by
  obtain ⟨L₀, h1⟩ := h
  refine ⟨L₀, fun fr hfr β hβ τ B r H hB hr hr1 hσ => ?_⟩
  obtain ⟨P₀, h2⟩ := h1 fr hfr β hβ τ B r H hB hr hr1 hσ
  refine ⟨P₀, fun Cadm P hP => ?_⟩
  filter_upwards [h2 Cadm P hP] with H' h3 h b lists lists' al ka hD V hV
  exact hQ _ _ (h3 h b lists lists' al ka hD V hV)

/-- Rates for which the data of a frame satisfy the hypotheses of the expansion. -/
theorem exists_torCtx (hT : IsLieFrame M T) (K : O4Consts) (hσ : 0 < σ) : ∃ L₀ : ℕ, ∀ fr : VacFrame M,
    fr.Ok hM T K d0 L₀ → ∃ τ : ℝ, TorCtx M fr.T fr.L fr.fam fr.spec τ ∧ 7 * τ ≤ σ * fr.L := by
  have hm := K.m_op_pos
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge (1350 * K.C_hist / K.m_op ^ 2)
  obtain ⟨ε₀, hε₀, -, -, hdec⟩ := torusC_decay_uniform K
  refine ⟨L₀, fun fr hfr => ?_⟩
  have hTe : fr.T = T := hfr.T_eq
  obtain ⟨hL, δ, hδ, hδ_le, hspec⟩ := hfr.spec_eq
  have hK := hfr.consts
  have hop : fr.fam.m_op = K.m_op := hK.1
  have hhc : fr.fam.C_hist = K.C_hist := hK.2.2.2.2.2.1
  have hLpos : (0 : ℝ) < fr.L := Nat.cast_pos.mpr (NeZero.pos fr.L)
  have hhist : fr.fam.C_hist / (fr.fam.m_op ^ 2 * (fr.L : ℝ)) ≤ 1 / 1350 := by
    rw [hop, hhc, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 1350 * K.C_hist / K.m_op ^ 2 ≤ fr.L := hL₀.trans (by exact_mod_cast hfr.L_le)
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  set τ : ℝ := min (ε₀ / 16) (min (K.m_op / 7) (σ / 7)) with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hτ1 : τ ≤ ε₀ / 16 := min_le_left _ _
  have hτ2 : τ ≤ K.m_op / 7 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ3 : τ ≤ σ / 7 := (min_le_right _ _).trans (min_le_right _ _)
  have hcs : 0 ≤ covSize fr.L := by unfold covSize; positivity
  have htor := fun (h m : ℕ) [NeZero m] (x y : TorusSite (m * fr.L)) => hdec hL fr.fam hK hhist h m x y
  obtain ⟨Kc, hKc, hpair⟩ := C_pair_le (fam := fr.fam) hL hcs
    (fun h x y => planeC_decay hL fr.fam (fun h m _ x y => htor h m x y) h x y) hε₀.le
  refine ⟨τ, { frame := by rw [hTe]; exact hT
               six := hL
               wt := fun p => by rw [hspec]; rfl
               τ_pos := hτ0
               τ_op := by rw [hop]; linarith
               cov := ⟨Kc, hKc, fun h A hA hh x y => (hpair h A hA hh x y).trans (mul_le_mul_of_nonneg_left
                 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith)
                   (div_nonneg (latDist_nonneg_oc _ _) hLpos.le))) (by linarith))⟩
               hhist := hhist
               proj := by
                 rw [hspec]
                 exact smoothL5GroupObsSpec_proj_meas M hM fr.L hL δ hδ _
               tor := ⟨max 1 (covSize fr.L), le_max_left _ _, fun h m _ x y => (htor h m x y).trans ?_⟩ }, ?_⟩
  · have hd : 0 ≤ torusL1Dist (m * fr.L) x y / fr.L := div_nonneg (torusL1Dist_nonneg _ _ _) hLpos.le
    refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hd))
      (Real.exp_pos _).le (le_trans zero_le_one (le_max_left _ _))
  · have h1 : (1 : ℝ) ≤ fr.L := by exact_mod_cast NeZero.pos fr.L
    nlinarith

/-- The coefficient families exist in the regime. -/
theorem CoefRegime.exists (hT : IsLieFrame M T) (hσ : 0 < σ) (h : CoefRegime M hM T K d0 σ Q) :
    VacRegime M hM T K d0 σ fun 𝒟 _ => ∃ V, Q 𝒟 V := by
  obtain ⟨L₀, h1⟩ := h
  obtain ⟨L₁, h2⟩ := exists_torCtx (hM := hM) (d0 := d0) hT K hσ
  refine VacRegime.of_frame (max L₀ L₁) fun fr hfr β hβ => ?_
  obtain ⟨τ, H, hτσ⟩ := h2 fr (hfr.mono (le_max_right _ _))
  obtain ⟨Bv, r, hBv, hr, hr1, hVall⟩ := exists_vertexOrders (σ := σ) (β := β) H.toStepCtx hτσ
  obtain ⟨P₀, h3⟩ := h1 fr (hfr.mono (le_max_left _ _)) β hβ τ Bv r H hBv hr hr1 hτσ
  refine ⟨0, P₀, fun Cadm P _ hP ε _ => ?_⟩
  filter_upwards [h3 Cadm P hP] with H' h4 h b lists lists' al ka hD
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka
  have hpc : ∀ {ι : Type} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (c : WeightedL1 ι w), weightedL1Norm c ≤ β →
      ∀ S : Finset ι, ∑ p ∈ S, pairNorm 0 (c.coeff p, c.coeff p) * w p ≤ β := fun hw c hc S => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) ((Extract.sum_coeff_le hw c S).trans hc)
    unfold pairNorm
    rw [zero_mul, add_zero, Prod.norm_mk, max_self, Real.norm_eq_abs]
  have hpw : ∀ {n : ℕ} (p : (Fin n → Fin M.dim) × (Fin n → LatticeSite)), 0 ≤ pathWeight σ (pathParam p.2) := fun p => by
    unfold pathWeight; positivity
  have hqw : ∀ p : LatticeSite × LatticeSite, 0 ≤ quadPacketWeight σ p := fun p => (quadPacketWeight_pos σ p).le
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ : 𝒟.lists.CapLe β := hD.cap
  let s : DI M fr.L σ β := ⟨h, 0, le_rfl, by simp, lists, lists, ⟨hpc hpw _ c1, hpc hqw _ c2, hpc hpw _ c3, hpc hpw _ c4,
    hpc hpw _ c5, hpc hpw _ c6, hpc hqw _ c7⟩⟩
  obtain ⟨V, hV⟩ := hVall s
  exact ⟨V, h4 h b lists lists' al ka hD V ⟨s, rfl, rfl, hV⟩⟩

end Regime

/-! ### 3. The four comparisons -/

end PCMMassGap
