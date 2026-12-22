-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexObs30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexLists30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexStat30B
import Mathlib

/-!
# Section 3, the gas of one step: every smooth vertex is of third order

`envv_vertex_jet` collects the classes of vertices that need a window: rows, projection error, stationary squares and
lists.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- The tail of the cut kernels in terms of the common rate. -/
lemma envv_cutTail_le {σ : ℝ} (𝒟 : GasData M σ) {c : ℝ} (hc : c ≤ 𝒟.fam.m_op / 𝒟.L) :
    cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L ≤ 𝒟.envTail c := by
  unfold cutTail GasData.envTail
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  calc c * (kernelRange 𝒟.R : ℝ) ≤ 𝒟.fam.m_op / 𝒟.L * (kernelRange 𝒟.R : ℝ) :=
        mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The square of a family of coordinates. -/
lemma envv_jet_sumSq {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ι → ℝ}
    {x : E} {D s : ℝ} (hD : 0 ≤ D) (h : EnvJet f x D s) :
    EnvJet (fun y => ∑ a, f y a ^ 2) x D (Fintype.card ι * (256 * s ^ 2)) := by
  have h1 := envv_jet_sum (Finset.univ : Finset ι) (f := fun a y => f y a * f y a) (s := fun _ => 256 * (s * s)) hD
    fun a _ => envv_jet_mul hD (envv_jet_coord hD h a) (envv_jet_coord hD h a)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← sq] at h1
  exact h1

/-- **Every vertex with a window is of third order.** -/
theorem envv_vertex_jet (hT : IsLieFrame M T) : ∃ r₁ C c : EnvConst M,
    (∀ (L : ℕ) [NeZero L] fam spec B, 0 < r₁ L fam spec B ∧ 1 ≤ C L fam spec B ∧ 0 < c L fam spec B) ∧
    ∀ {σ : ℝ}, 0 ≤ σ → ∀ (𝒟 : GasData M σ) {B s : ℝ}, 0 ≤ B →
      𝒟.EnvSmall T B (r₁ 𝒟.L 𝒟.fam 𝒟.spec B) (c 𝒟.L 𝒟.fam 𝒟.spec B) s →
    ∀ (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {V : E → TorusConfig M m} {q : E → TorusConfig M (m * 𝒟.L)} {ξ : E → TorusSite (m * 𝒟.L) → Fin M.dim → ℝ}
      (u : TorusConfig M (m * 𝒟.L)) {y : E → TorusSite m → Fin M.dim → ℝ} {Y₀ : TorusSite m} {θ₀ : E} {D : ℝ},
      EnvWin T V q ξ y Y₀ 𝒟.envRad θ₀ D s → 𝒟.EnvFar m Pt Y₀ →
      ∀ i : StepModel.VacIdx m 𝒟.L, (∀ x, i ≠ .inr (.inr (.inr (.inr x)))) → StepModel.vacAnchor m i = Y₀ →
      EnvJet (fun θ => 𝒟.vertexAt m (V θ) (𝒟.mean m Pt (V θ) u) (ξ θ) (q θ) i) θ₀ D
        (C 𝒟.L 𝒟.fam 𝒟.spec B * (𝒟.b * s ^ 3)) := by
  obtain ⟨rf, Cf, hrf, hCf, hfine⟩ := envv_fine hT
  obtain ⟨rl, Cl, hrl, hCl, hlists⟩ := envv_lists hT
  obtain ⟨rs, Cs, cs, hpos, hstat⟩ := envv_stat hT
  have hobs : ∀ (L : ℕ) [NeZero L] (spec : GroupObsSpec M L), ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧
      (6 ≤ L → (∀ p, spec.b_wt p = smoothL5BumpWeight L p) →
        (∀ {σ : ℝ} (𝒮 : StepModel M L σ), 𝒮.T = T → 𝒮.spec = spec → ∀ {rn : ℕ},
          (∀ d : ℝ, 𝒮.cut d ↔ d ≤ (rn : ℝ)) →
          ∀ {m : ℕ} [NeZero m] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → TorusConfig M m}
            {q : E → TorusConfig M (m * L)} {ξ : E → TorusSite (m * L) → Fin M.dim → ℝ}
            {y : E → TorusSite m → Fin M.dim → ℝ} {Y₀ : TorusSite m} {ρ : ℕ} {θ₀ : E} {D s : ℝ},
            EnvWin T V q ξ y Y₀ ρ θ₀ D s → 4 * rn + 4 * L ≤ ρ → s ≤ r → cutTail 𝒮.fam.m_op rn L ≤ s ^ 2 →
            (∀ o : ObsRow m, coarseTurn m o.1 o.2 = Y₀ →
              EnvJet (fun θ => frobNormSq (𝒮.resO m (V θ) (q θ) o) -
                ∑ a, (StepModel.linO (M := M) (L := L) m (ξ θ) o a + 𝒮.affO m (V θ) o a) ^ 2) θ₀ D
                  (C * opC 𝒮.fam ^ 4 * s ^ 3)) ∧
            ∀ F : CoarseRow m, coarseTurn m F.1 F.2.2 = Y₀ →
              EnvJet (fun θ => frobInner (𝒮.coarseStack m (V θ) F)
                (∑ Y : TorusSite m, (𝒮.kerMc m Y F.2 : ℂ) •
                  (((StepModel.rowWeight : ℝ) : ℂ) • 𝒮.projError m (q θ) (coarseTurn m F.1 Y)))) θ₀ D
                  (C * opC 𝒮.fam ^ 4 * s ^ 3))) := by
    intro L _ spec
    by_cases h6 : 6 ≤ L ∧ ∀ p, spec.b_wt p = smoothL5BumpWeight L p
    · obtain ⟨r1, C1, hr1, hC1, h1⟩ := envv_obs hT h6.1 spec h6.2
      obtain ⟨r2, C2, hr2, hC2, h2⟩ := envv_proj hT h6.1 spec h6.2
      refine ⟨min r1 r2, max C1 C2, lt_min hr1 hr2, le_max_of_le_left hC1, fun _ _ => ?_⟩
      intro σ 𝒮 hT' hsp rn hcut m _ E _ _ V q ξ y Y₀ ρ θ₀ D s hw hρ hs htail
      have hp : 0 ≤ opC 𝒮.fam ^ 4 * s ^ 3 := mul_nonneg (pow_nonneg (opC_pos _).le _) (pow_nonneg hw.s_pos.le _)
      refine ⟨fun o ho => ?_, fun F hF => ?_⟩
      · refine envv_jet_mono hw.D_nonneg le_rfl ?_ (h1 𝒮 hT' hsp hcut hw hρ (hs.trans (min_le_left _ _)) htail o ho)
        rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hp
      · refine envv_jet_mono hw.D_nonneg le_rfl ?_ (h2 𝒮 hT' hsp hcut hw hρ (hs.trans (min_le_right _ _)) htail F hF)
        rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hp
    · exact ⟨1, 1, one_pos, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ h6⟩
  choose ro Co hro hCo hobs using hobs
  let r₁ : EnvConst M := fun L _ fam spec B => min (min rf rl) (min (rs L fam spec B) (ro L spec))
  let C : EnvConst M := fun L _ fam spec B =>
    Cf * opC fam ^ 4 + Co L spec * opC fam ^ 4 + Cl * B + M.dim * (256 * Cs L fam spec B ^ 2) + 1
  let c : EnvConst M := fun L _ fam spec B => min (cs L fam spec B) (fam.m_op / L)
  refine ⟨r₁, fun L _ fam spec B => max 1 (C L fam spec B), c, fun L _ fam spec B => ⟨?_, le_max_left _ _, ?_⟩, ?_⟩
  · exact lt_min (lt_min hrf hrl) (lt_min (hpos L fam spec B).1 (hro L spec))
  · refine lt_min (hpos L fam spec B).2.2 (div_pos fam.hm_op ?_)
    exact_mod_cast NeZero.pos L
  intro σ hσ 𝒟 B s hB hS m _ Pt E _ _ V q ξ u y Y₀ θ₀ D hw hfar i hi hanchor
  have hs := hS.s_pos
  have hs1 := hS.s_le_one
  have hb := hS.b_pos
  have hD := hw.D_nonneg
  have hsr : s ≤ min (min rf rl) (min (rs 𝒟.L 𝒟.fam 𝒟.spec B) (ro 𝒟.L 𝒟.spec)) := hS.s_le
  have htail : cutTail 𝒟.model.fam.m_op (kernelRange 𝒟.R) 𝒟.L ≤ s ^ 2 :=
    (envv_cutTail_le 𝒟 (min_le_right _ _)).trans hS.tail
  have hcut : ∀ d : ℝ, 𝒟.model.cut d ↔ d ≤ ((kernelRange 𝒟.R : ℕ) : ℝ) := fun d => Iff.rfl
  have hrad : 4 * kernelRange 𝒟.R + 4 * 𝒟.L ≤ 𝒟.envRad := by
    unfold GasData.envRad kernelRange; omega
  have hTm : 𝒟.model.T = T := hS.T_eq
  have hC4 : 0 ≤ opC 𝒟.fam ^ 4 := pow_nonneg (opC_pos _).le _
  have hCo0 : 0 ≤ Co 𝒟.L 𝒟.spec := zero_le_one.trans (hCo _ _)
  have hCs0 : 0 ≤ Cs 𝒟.L 𝒟.fam 𝒟.spec B := zero_le_one.trans (hpos _ _ _ _).2.1
  have hbs : 0 ≤ 𝒟.b * s ^ 3 := by positivity
  have hCf0 : 0 ≤ Cf := zero_le_one.trans hCf
  have hCl0 : 0 ≤ Cl := zero_le_one.trans hCl
  have p1 : 0 ≤ Cf * opC 𝒟.fam ^ 4 := mul_nonneg hCf0 hC4
  have p2 : 0 ≤ Co 𝒟.L 𝒟.spec * opC 𝒟.fam ^ 4 := mul_nonneg hCo0 hC4
  have p3 : 0 ≤ Cl * B := mul_nonneg hCl0 hB
  have p4 : 0 ≤ (M.dim : ℝ) * (256 * Cs 𝒟.L 𝒟.fam 𝒟.spec B ^ 2) := by positivity
  have hClass : ∀ {X : ℝ}, X ≤ C 𝒟.L 𝒟.fam 𝒟.spec B → X * (𝒟.b * s ^ 3) ≤ max 1 (C 𝒟.L 𝒟.fam 𝒟.spec B) * (𝒟.b * s ^ 3) :=
    fun h => mul_le_mul_of_nonneg_right (h.trans (le_max_right _ _)) hbs
  have hhalf : ∀ {f : E → ℝ} {X : ℝ}, EnvJet f θ₀ D (X * s ^ 3) → 0 ≤ X → X ≤ C 𝒟.L 𝒟.fam 𝒟.spec B →
      EnvJet (fun θ => 𝒟.b / 2 * f θ) θ₀ D (max 1 (C 𝒟.L 𝒟.fam 𝒟.spec B) * (𝒟.b * s ^ 3)) := by
    intro f X hf hX0 hX
    have h1 := envv_jet_smul hD (𝒟.b / 2) hf
    refine envv_jet_mono hD le_rfl (le_trans ?_ (hClass hX)) h1
    rw [abs_of_pos (half_pos hb)]
    have : 0 ≤ X * s ^ 3 := mul_nonneg hX0 (by positivity)
    nlinarith
  have hsq : ∀ (k : GasData.Row m 𝒟.L), (∀ x ∈ GasData.rowCell k, blockOfFine m 𝒟.L x = Y₀) →
      EnvJet (fun θ => 𝒟.b / 2 * ∑ a, (𝒟.linRow m (𝒟.mean m Pt (V θ) u) k a + 𝒟.affRow m (V θ) k a) ^ 2) θ₀ D
        (max 1 (C 𝒟.L 𝒟.fam 𝒟.spec B) * (𝒟.b * s ^ 3)) := by
    intro k hk
    have hS' : 𝒟.EnvSmall T B (rs 𝒟.L 𝒟.fam 𝒟.spec B) (cs 𝒟.L 𝒟.fam 𝒟.spec B) s :=
      { hS with
        s_le := hsr.trans ((min_le_right _ _).trans (min_le_left _ _))
        tail := by
          refine le_trans ?_ hS.tail
          unfold GasData.envTail
          exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))) }
    have h1 := envv_jet_sumSq hD (hstat 𝒟 hS' m Pt u hw hfar k hk)
    refine hhalf (X := M.dim * (256 * Cs 𝒟.L 𝒟.fam 𝒟.spec B ^ 2)) (envv_jet_mono hD le_rfl ?_ h1) p4 ?_
    · rw [Fintype.card_fin]
      have h2 : s ^ 4 ≤ s ^ 3 := pow_le_pow_of_le_one hs.le hs1 (by norm_num)
      calc (M.dim : ℝ) * (256 * (Cs 𝒟.L 𝒟.fam 𝒟.spec B * s ^ 2) ^ 2)
          = M.dim * (256 * Cs 𝒟.L 𝒟.fam 𝒟.spec B ^ 2) * s ^ 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 p4
    · simp only [C]; linarith
  have hobs' := hobs 𝒟.L 𝒟.spec hS.six_le hS.weights 𝒟.model hTm rfl hcut hw hrad
    (hsr.trans ((min_le_right _ _).trans (min_le_right _ _))) htail
  rcases i with (f | o) | F | (f | o) | x | x
  · refine hhalf (X := Cf * opC 𝒟.fam ^ 4) (hfine 𝒟.model hTm hcut hw hrad (hsr.trans ((min_le_left _ _).trans (min_le_left _ _))) htail f
      hanchor) p1 ?_
    simp only [C]; linarith
  · refine hhalf (X := Co 𝒟.L 𝒟.spec * opC 𝒟.fam ^ 4) (hobs'.1 o ?_) p2 ?_
    · rw [← hanchor]; exact (blockOf_corner _).symm
    · simp only [C]; linarith
  · have h1 := hobs'.2 F (by rw [← hanchor]; exact (blockOf_corner _).symm)
    have h2 := envv_jet_smul hD 𝒟.b h1
    refine envv_jet_mono hD le_rfl (le_trans (le_of_eq ?_)
      (hClass (X := Co 𝒟.L 𝒟.spec * opC 𝒟.fam ^ 4) (by simp only [C]; linarith))) h2
    rw [abs_of_pos hb]
    change 𝒟.b * (Co 𝒟.L 𝒟.spec * opC 𝒟.fam ^ 4 * s ^ 3) = _
    ring
  · refine hsq (.inl f) fun x hx => ?_
    rw [Finset.mem_singleton.mp hx]; exact hanchor
  · refine hsq (.inr o) fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2, ← hanchor]; exact (blockOf_corner _).symm
  · have hR : 𝒟.R + 4 * 𝒟.L ≤ 𝒟.envRad := le_rfl
    have h1 := hlists hσ 𝒟.lists hS.lists hb hw hR (hsr.trans ((min_le_left _ _).trans (min_le_right _ _))) hs1
      hS.one_le hS.rad x hanchor
    have h2 := envv_jet_mono hD le_rfl (hClass (X := Cl * B) (by simp only [C]; linarith)) h1
    change EnvJet (fun θ => listsAt 𝒟.T 𝒟.lists 𝒟.b 𝒟.model.listCut (anchoredCfg (q θ) x)) θ₀ D _
    rw [hS.T_eq]
    exact h2
  · exact absurd rfl (hi x)

end PCMMassGap
