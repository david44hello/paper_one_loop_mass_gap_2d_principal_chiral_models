-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSpins30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexClose30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexMain30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexDefect30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexNums30B
import Mathlib

/-!
# Section 3, the gas of one step: envelopes of the smooth vertices and of the numerical defect

`v1.tex` lines 1023-1078. One class of letters of `letter_envelope`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

/-- The relations between the scales give the hypotheses of the single vertices, for the window of size `R¹⁰ t`. -/
lemma envv_small {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {σ : ℝ} (𝒟 : GasData M σ)
    {B A c : ℝ} {n : ℕ} (hN : 𝒟.EnvNums T B A c n) (hn : 10 ≤ n) {r₁ c₁ : ℝ} (hr : 0 < r₁) (hA : 1 / r₁ ≤ A)
    (hc : c ≤ c₁) : 𝒟.EnvSmall T B r₁ c₁ 𝒟.envSize := by
  have hR1 : (1 : ℝ) ≤ 𝒟.R := hN.one_le_A.trans hN.A_le_R
  have ht := hN.t_pos
  have hA0 : 0 < A := zero_lt_one.trans_le hN.one_le_A
  have h1 : 𝒟.envSize ≤ (𝒟.R : ℝ) ^ n * 𝒟.t :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR1 hn) ht.le
  have hs0 : 0 < 𝒟.envSize := by unfold GasData.envSize; positivity
  have h2 : 𝒟.t ≤ 𝒟.envSize := le_mul_of_one_le_left ht.le (one_le_pow₀ hR1)
  have h3 : A * 𝒟.envSize ≤ 1 := (mul_le_mul_of_nonneg_left h1 hA0.le).trans hN.small
  have h4 : 𝒟.t ^ 2 ≤ 𝒟.envSize ^ 2 := pow_le_pow_left₀ ht.le h2 2
  refine
    { T_eq := hN.T_eq, six_le := hN.six_le, hist := hN.hist, prec := hN.prec, weights := hN.weights
      lists := hN.lists, rng := hN.rng, b_pos := hN.b_pos, s_pos := hs0, s_le := ?_, s_le_one := ?_
      tail := ?_, one_le := ?_, rad := ?_ }
  · have h5 : 1 / r₁ * 𝒟.envSize ≤ 1 := (mul_le_mul_of_nonneg_right hA hs0.le).trans h3
    rwa [one_div, inv_mul_le_iff₀ hr, mul_one] at h5
  · exact (le_mul_of_one_le_left hs0.le hN.one_le_A).trans h3
  · refine le_trans ?_ (hN.tail.trans h4)
    have h5 : 𝒟.envTail c₁ ≤ 𝒟.envTail c := by
      unfold GasData.envTail
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)))
    have h6 : 0 < 𝒟.envTail c := Real.exp_pos _
    refine h5.trans ?_
    have h7 : 1 ≤ A * (𝒟.R : ℝ) ^ n := one_le_mul_of_one_le_of_one_le hN.one_le_A (one_le_pow₀ hR1)
    calc 𝒟.envTail c ≤ A * (𝒟.R : ℝ) ^ n * 𝒟.envTail c := le_mul_of_one_le_left h6.le h7
      _ = _ := by ring
  · exact hN.one_le.trans (mul_le_mul_of_nonneg_left h4 hN.b_pos.le)
  · exact hN.rad.trans (mul_le_mul_of_nonneg_left h2 hN.b_pos.le)

/-- **Smooth vertices and the defect of the coarse rows.** Rows and projection are of third order,
`b t³` up to powers of `R`. The stationary squares are of order `b t⁴`: to first order in the output spins the
affine problem has minimum zero, since the fine field of the block spins solves all rows (completion identity
`M* M + N* N = 1`, `N X = 0`), so `D μ + F` is of second order. For a general pattern a free stationary row is
farther than `8 R` from the seeds, and the effect of the frozen sites has decayed to `exp(-c R)`. The lists have
their own power of `b`. The defect vanishes for complete kernels, so it is at most `exp(-c R)`.

TeX: 1023-1078. O4: (5.18)-(5.22), Appendix D.1. -/
theorem env_vertex (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      (∀ i, 𝒟.LetterBound m (.vac i)) ∧ ∀ E, 𝒟.LetterBound m (.defect E) := by
  obtain ⟨A₀, r₂, hA₀, hr₂, hclose⟩ := envv_letterBound hT ch
  obtain ⟨rv, Cv, cv, hv, hvertex⟩ := envv_vertex_jet hT
  obtain ⟨rh, Ch, hrh, hCh, hhaar⟩ := envv_haar M T
  obtain ⟨rd, Cd, cd, hd, hdefect⟩ := envv_defect hT
  let A : EnvConst M := fun L _ fam spec B =>
    A₀ * (max Ch (Cv L fam spec B) + Cd L fam spec B) + A₀ + 1 / rh + 1 / rv L fam spec B + 1 / rd L fam spec B +
      (max Ch (Cv L fam spec B) + Cd L fam spec B) / r₂
  let c : EnvConst M := fun L _ fam spec B => min (cv L fam spec B) (cd L fam spec B)
  have hc : ∀ (L : ℕ) [NeZero L] fam spec B, 0 < c L fam spec B := fun L _ fam spec B =>
    lt_min (hv L fam spec B).2.2 (hd L fam spec B).2.2
  refine ((envv_nums M hM T ch K d0 σ 700 A c hc).and (mean_along M hM T hT ch K hd0 hd0_lt hσ)).mono ?_
  rintro 𝒟 ⟨⟨B, -, -, hB, hN⟩, hmean⟩ m _ hm
  have hmean' : 𝒟.MeanAlong m := hmean m hm
  obtain ⟨hv1, hv2, hv3⟩ := hv 𝒟.L 𝒟.fam 𝒟.spec B
  obtain ⟨hd1, hd2, hd3⟩ := hd 𝒟.L 𝒟.fam 𝒟.spec B
  set Cm := max Ch (Cv 𝒟.L 𝒟.fam 𝒟.spec B) with hCm
  have hCm1 : 1 ≤ Cm := le_max_of_le_left hCh
  have hAle : A₀ * (Cm + Cd 𝒟.L 𝒟.fam 𝒟.spec B) + A₀ + 1 / rh + 1 / rv 𝒟.L 𝒟.fam 𝒟.spec B +
      1 / rd 𝒟.L 𝒟.fam 𝒟.spec B + (Cm + Cd 𝒟.L 𝒟.fam 𝒟.spec B) / r₂ ≤ max 1 (A 𝒟.L 𝒟.fam 𝒟.spec B) := le_max_right _ _
  have q1 : 0 < 1 / rh := by positivity
  have q2 : 0 < 1 / rv 𝒟.L 𝒟.fam 𝒟.spec B := by positivity
  have q3 : 0 < 1 / rd 𝒟.L 𝒟.fam 𝒟.spec B := by positivity
  have q4 : 0 < (Cm + Cd 𝒟.L 𝒟.fam 𝒟.spec B) / r₂ := by positivity
  have q5 : 0 < A₀ * (Cm + Cd 𝒟.L 𝒟.fam 𝒟.spec B) := by positivity
  set A' := max 1 (A 𝒟.L 𝒟.fam 𝒟.spec B) with hA'
  have hA'0 : 0 < A' := zero_lt_one.trans_le hN.one_le_A
  have hR1 : (1 : ℝ) ≤ 𝒟.R := hN.one_le_A.trans hN.A_le_R
  have ht := hN.t_pos
  have hb := hN.b_pos
  have hS := envv_small 𝒟 hN (by norm_num) hv1 (by linarith) (min_le_left _ _)
  have hSd := envv_small 𝒟 hN (by norm_num) hd1 (by linarith) (min_le_right _ _)
  have hSh : 𝒟.envSize ≤ rh := (envv_small 𝒟 hN (by norm_num) hrh (by linarith) le_rfl).s_le
  have hs0 := hS.s_pos
  -- one bound for both sizes
  have hbound : ∀ {C x g : ℝ}, 0 < C → C ≤ Cm + Cd 𝒟.L 𝒟.fam 𝒟.spec B → 0 < x → g ≤ 1 →
      A' * ((𝒟.R : ℝ) ^ 700 * x) ≤ g → C * ((𝒟.R : ℝ) ^ 30 * x) ≤ r₂ ∧ A₀ * ((𝒟.R : ℝ) ^ 624 * (C * ((𝒟.R : ℝ) ^ 30 * x))) ≤ g := by
    intro C x g hC0 hC hx hg1 hg
    have h30 : (𝒟.R : ℝ) ^ 30 ≤ (𝒟.R : ℝ) ^ 700 := pow_le_pow_right₀ hR1 (by norm_num)
    have h654 : (𝒟.R : ℝ) ^ 654 ≤ (𝒟.R : ℝ) ^ 700 := pow_le_pow_right₀ hR1 (by norm_num)
    constructor
    · have h1 : C / r₂ ≤ A' := (div_le_div_of_nonneg_right hC hr₂.le).trans (by linarith)
      have h2 : C / r₂ * ((𝒟.R : ℝ) ^ 30 * x) ≤ 1 :=
        (mul_le_mul h1 (mul_le_mul_of_nonneg_right h30 hx.le) (by positivity) hA'0.le).trans (hg.trans hg1)
      rwa [div_mul_eq_mul_div, div_le_one hr₂] at h2
    · refine le_trans ?_ hg
      calc A₀ * ((𝒟.R : ℝ) ^ 624 * (C * ((𝒟.R : ℝ) ^ 30 * x))) = A₀ * C * ((𝒟.R : ℝ) ^ 654 * x) := by ring
        _ ≤ A' * ((𝒟.R : ℝ) ^ 700 * x) := by
            refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right h654 hx.le) (by positivity) hA'0.le
            have := mul_le_mul_of_nonneg_left hC (by linarith : (0 : ℝ) ≤ A₀)
            linarith
  constructor
  · intro i
    have hsz : 𝒟.b * 𝒟.envSize ^ 3 = (𝒟.R : ℝ) ^ 30 * (𝒟.b * 𝒟.t ^ 3) := by unfold GasData.envSize; ring
    have hH : 𝒟.H ^ (-(2 / 5 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN.one_le_H (by norm_num)
    obtain ⟨h1, h2⟩ := hbound (C := Cm) (x := 𝒟.b * 𝒟.t ^ 3) (by linarith) (by linarith) (by positivity) hH hN.vertex
    refine hclose 𝒟 hN (by linarith) (by norm_num) m hmean' (.vac i) (StepModel.vacAnchor m i) rfl rfl
      (a := Cm * ((𝒟.R : ℝ) ^ 30 * (𝒟.b * 𝒟.t ^ 3))) (by positivity) h1 h2
      (fun _ Pt V u _ Z => 𝒟.vertexAt m V (𝒟.mean m Pt V u) (𝒟.ang m Pt V u Z) (𝒟.spins m Pt V u Z) i)
      (fun τ Pt V u tag Z => rfl) (fun τ _ Pt hfree => ?_) ?_
    · intro r v V u tag Z D hD hang hwin
      rw [← hsz]
      by_cases hi : ∃ x, i = .inr (.inr (.inr (.inr x)))
      · obtain ⟨x, rfl⟩ := hi
        have hx : x ∈ 𝒟.blockBall m (StepModel.vacAnchor m (.inr (.inr (.inr (.inr x))) : StepModel.VacIdx m 𝒟.L))
            (2 * 𝒟.R) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl, by rw [torusSiteDist_self]; exact Nat.zero_le _⟩
        have h3 := hhaar hD hs0 hSh (hang x hx)
        have hbs1 : 1 ≤ 𝒟.b * 𝒟.envSize ^ 2 := hS.one_le
        have hle : Ch * 𝒟.envSize ≤ Cm * (𝒟.b * 𝒟.envSize ^ 3) := by
          refine mul_le_mul (le_max_left _ _) ?_ hs0.le (by linarith)
          calc 𝒟.envSize ≤ 𝒟.b * 𝒟.envSize ^ 2 * 𝒟.envSize := le_mul_of_one_le_left hs0.le hbs1
            _ = _ := by ring
        rw [← hN.T_eq] at h3 ⊢
        exact envv_jet_mono hD le_rfl hle h3
      · have hfar := 𝒟.envv_far_vac m hN.rng (fun x hx => hi ⟨x, hx⟩) hfree
        obtain ⟨⟨y, hy⟩, -⟩ := hwin hfar
        refine envv_jet_mono hD le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          (hvertex hσ.le 𝒟 hB hS m Pt u hy hfar i (fun x hx => hi ⟨x, hx⟩) rfl)
    · exact 𝒟.envv_free_empty m _
  · intro F
    have htiny : 𝒟.tiny 1 ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have htail0 : 0 < 𝒟.envTail (c 𝒟.L 𝒟.fam 𝒟.spec B) := Real.exp_pos _
    obtain ⟨h1, h2⟩ := hbound (C := Cd 𝒟.L 𝒟.fam 𝒟.spec B) (x := 𝒟.b * 𝒟.envTail (c 𝒟.L 𝒟.fam 𝒟.spec B))
      (by linarith) (by linarith) (by positivity) htiny hN.defect
    refine hclose 𝒟 hN (by linarith) (by norm_num) m hmean' (.defect F) (coarseTurn m F.1 F.2.2) rfl rfl
      (a := Cd 𝒟.L 𝒟.fam 𝒟.spec B * ((𝒟.R : ℝ) ^ 30 * (𝒟.b * 𝒟.envTail (c 𝒟.L 𝒟.fam 𝒟.spec B)))) (by positivity) h1 h2
      (fun τ Pt V u tag Z => 𝒟.defectAt m τ V (𝒟.spins m Pt V u Z) tag F) (fun τ Pt V u tag Z => rfl)
      (fun τ hτ Pt hfree => ?_) (𝒟.envv_free_empty m _)
    intro r v V u tag Z D hD _ hwin
    obtain ⟨⟨y, hy⟩, hchord⟩ := hwin (𝒟.envv_far_defect m hN.rng hfree)
    have hτ' : 𝒟.t' ≤ τ := by rcases hτ with h | h <;> rw [h] <;> linarith [hN.t'_pos]
    have hgood := hchord.mono fun θ hθ => fun (F' : CoarseRow m)
      (hF' : 2 * (𝒟.L * torusSiteDist m (coarseTurn m F'.1 F'.2.2) (coarseTurn m F.1 F.2.2)) ≤ 𝒟.R) =>
        envv_good 𝒟 hN.rng (hN.t'_pos.trans_le hτ')
          (hN.mask.trans (mul_le_mul_of_nonneg_right hτ' (Real.exp_pos _).le)) m hθ hF'
    refine envv_jet_mono hD le_rfl ?_ (hdefect 𝒟 hSd m τ tag hy hgood F rfl)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h3 : 𝒟.envTail (cd 𝒟.L 𝒟.fam 𝒟.spec B) ≤ 𝒟.envTail (c 𝒟.L 𝒟.fam 𝒟.spec B) := by
      unfold GasData.envTail
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
    calc 𝒟.b * 𝒟.envTail (cd 𝒟.L 𝒟.fam 𝒟.spec B) ≤ 𝒟.b * 𝒟.envTail (c 𝒟.L 𝒟.fam 𝒟.spec B) :=
          mul_le_mul_of_nonneg_left h3 hb.le
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hR1)

end PCMMassGap
