-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexMain30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexWindow30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexCut30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexNums30B
public import PCMMassGap.Proofs.SectionThreeGasVac30B
public import PCMMassGap.Proofs.SectionThreeVacuumLetters30B
public import PCMMassGap.Proofs.SectionThreeVacuumData30B
import Mathlib

/-!
# Section 3, the vacuum part: size of a vertex with its cutoffs

`vac_vertex_jet`: along moved output spins and a moved field, a vertex with its cutoffs has eight derivatives of size
`b t³` up to powers of `R`. The exponent is better than the envelope of the letters in the gas, because no power is
given away for the sums over families.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- Every vertex reads the general conditions on the scales with its own constants. -/
lemma vac_env_small {σ : ℝ} (𝒟 : GasData M σ) {B A c r₁ c₁ : ℝ} {n : ℕ} (hN : 𝒟.EnvNums T B A c n) (hn : 20 ≤ n)
    (hr₁ : 0 < r₁) (hA : 1 / r₁ ≤ A) (hc : c ≤ c₁) : 𝒟.EnvSmall T B r₁ c₁ 𝒟.envSize := by
  have hR1 : (1 : ℝ) ≤ 𝒟.R := hN.one_le_A.trans hN.A_le_R
  have ht := hN.t_pos
  have hA0 : 0 < 1 / r₁ := by positivity
  have h10 : (𝒟.R : ℝ) ^ 10 ≤ (𝒟.R : ℝ) ^ n := pow_le_pow_right₀ hR1 (by omega)
  have h1 : A * 𝒟.envSize ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h10 ht.le) (hA0.le.trans hA)).trans hN.small
  have hs : 0 < 𝒟.envSize := by unfold GasData.envSize; positivity
  have hts : 𝒟.t ≤ 𝒟.envSize := by
    unfold GasData.envSize; exact le_mul_of_one_le_left ht.le (one_le_pow₀ hR1)
  refine ⟨hN.T_eq, hN.six_le, hN.hist, hN.prec, hN.weights, hN.lists, hN.rng, hN.b_pos, hs, ?_, ?_, ?_, ?_, ?_⟩
  · have h2 := (mul_le_mul_of_nonneg_right hA hs.le).trans h1
    rwa [one_div, inv_mul_le_iff₀ hr₁, mul_one] at h2
  · exact (le_mul_of_one_le_left hs.le hN.one_le_A).trans h1
  · have h2 : 𝒟.envTail c₁ ≤ 𝒟.envTail c := by
      unfold GasData.envTail
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)))
    have h3 : 0 < 𝒟.envTail c := Real.exp_pos _
    have h4 : 𝒟.envTail c ≤ A * ((𝒟.R : ℝ) ^ n * 𝒟.envTail c) := by
      calc 𝒟.envTail c = 1 * (1 * 𝒟.envTail c) := by ring
        _ ≤ _ := mul_le_mul hN.one_le_A (mul_le_mul_of_nonneg_right (one_le_pow₀ hR1) h3.le) (by positivity)
          (zero_le_one.trans hN.one_le_A)
    exact h2.trans (h4.trans (hN.tail.trans (pow_le_pow_left₀ ht.le hts 2)))
  · exact hN.one_le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hts 2) hN.b_pos.le)
  · exact hN.rad.trans (mul_le_mul_of_nonneg_left hts hN.b_pos.le)

namespace GasData

variable {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- A vertex of the empty pattern with its cutoffs. -/
noncomputable def vacExp (i : StepModel.VacIdx m 𝒟.L) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (Z : GasData.Field M m 𝒟.L) : ℝ :=
  𝒟.cutOn m (𝒟.blockBall m (StepModel.vacAnchor m i) (2 * 𝒟.R)) (𝒟.ang m ∅ V u Z) *
    𝒟.vertexAt m V (𝒟.mean m ∅ V u) (𝒟.ang m ∅ V u Z) (𝒟.spins m ∅ V u Z) i

lemma vacExp_eq (i : StepModel.VacIdx m 𝒟.L) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (Z : GasData.Field M m 𝒟.L) : 𝒟.vacExp m i V u Z = 𝒟.model.cutVertex m 𝒟.R 𝒟.t 𝒟.b V i Z := by
  unfold vacExp
  rw [ang_empty, spins_empty, mean_empty, vertexAt_empty]
  rfl

end GasData

/-- **Size of a vertex with its cutoffs.** -/
theorem vac_vertex_jet (hT : IsLieFrame M T) (ch : LieChart M T) : ∃ A C c : EnvConst M,
    (∀ (L : ℕ) [NeZero L] fam spec B, 1 ≤ C L fam spec B ∧ 0 < c L fam spec B) ∧
    ∀ {σ : ℝ}, 0 ≤ σ → ∀ (𝒟 : GasData M σ) {B : ℝ}, 0 ≤ B →
      𝒟.EnvNums T B (max 1 (A 𝒟.L 𝒟.fam 𝒟.spec B)) (c 𝒟.L 𝒟.fam 𝒟.spec B) 700 →
    ∀ (m : ℕ) [NeZero m], 𝒟.MeanAlong m → ∀ (i : StepModel.VacIdx m 𝒟.L) {B' : ℝ}, 1 ≤ B' →
    ∀ (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ) (z : Fin r → GasData.Field M m 𝒟.L),
      (∀ j, ∀ Y ∈ 𝒟.supp m (.vac i), ∑ a, v j Y a ^ 2 ≤ (𝒟.t' * B') ^ 2) →
      (∀ j x, blockOfFine m 𝒟.L x ∈ 𝒟.supp m (.vac i) → ∑ a, z j (x, a) ^ 2 ≤ (𝒟.p * B') ^ 2) →
      ∀ V : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.t') (𝒟.supp m (.vac i)) V → ∀ u Z,
        ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => 𝒟.vacExp m i (moveCfg M T v θ V) u (Z + ∑ j, θ j • z j)) 0 ∧
        (r ≤ 8 → ∀ j ≤ 8, ‖iteratedFDeriv ℝ j
            (fun θ : Fin r → ℝ => 𝒟.vacExp m i (moveCfg M T v θ V) u (Z + ∑ j, θ j • z j)) 0‖ ≤
          C 𝒟.L 𝒟.fam 𝒟.spec B * (B' ^ 8 * ((𝒟.R : ℝ) ^ 654 * (𝒟.b * 𝒟.t ^ 3)))) := by
  obtain ⟨rv, Cv, cv, hv, hvertex⟩ := envv_vertex_jet hT
  obtain ⟨rh, Ch, hrh, hCh, hhaar⟩ := envv_haar M T
  obtain ⟨C₀, hC₀, hwin⟩ := envv_win hT ch
  obtain ⟨K, hK, hcut⟩ := envx_cut_jet M.dim
  refine ⟨fun L _ fam spec B => 100 * C₀ + K + 1 / rh + 1 / rv L fam spec B, fun L _ fam spec B =>
    256 * max Ch (Cv L fam spec B), cv, fun L _ fam spec B => ⟨?_, (hv L fam spec B).2.2⟩, ?_⟩
  · have := le_max_left Ch (Cv L fam spec B); linarith
  intro σ hσ 𝒟 B hB hN m _ hmean i B' hB' r v z hvb hzb V hV u Z
  obtain ⟨hv1, hv2, hv3⟩ := hv 𝒟.L 𝒟.fam 𝒟.spec B
  set A' := max 1 (100 * C₀ + K + 1 / rh + 1 / rv 𝒟.L 𝒟.fam 𝒟.spec B) with hA'
  have hAle : 100 * C₀ + K + 1 / rh + 1 / rv 𝒟.L 𝒟.fam 𝒟.spec B ≤ A' := le_max_right _ _
  set Cm := max Ch (Cv 𝒟.L 𝒟.fam 𝒟.spec B) with hCm
  have hCm1 : 1 ≤ Cm := le_max_of_le_left hCh
  have q1 : 0 < 1 / rh := by positivity
  have q2 : 0 < 1 / rv 𝒟.L 𝒟.fam 𝒟.spec B := by positivity
  have hR1 : (1 : ℝ) ≤ 𝒟.R := hN.one_le_A.trans hN.A_le_R
  have hR0 : (0 : ℝ) < 𝒟.R := by linarith
  have ht := hN.t_pos
  have hb := hN.b_pos
  have hRt : 0 < 𝒟.R * 𝒟.t := mul_pos hR0 ht
  have hKR : K ≤ 𝒟.R := by have := hN.A_le_R; linarith
  have hS := vac_env_small 𝒟 hN (by norm_num) hv1 (by linarith) le_rfl
  have hSh : 𝒟.envSize ≤ rh := (vac_env_small 𝒟 hN (by norm_num) hrh (by linarith) le_rfl).s_le
  have hs0 := hS.s_pos
  have hRnat : 1000000 * 𝒟.L ≤ 𝒟.R := by have := hN.rng; unfold kernelRange at this; omega
  have hLpos : 0 < 𝒟.L := NeZero.pos _
  set Y₀ := StepModel.vacAnchor m i with hY₀
  have hsupp : ∀ Y, Y ∈ 𝒟.supp m (.vac i) ↔ torusSiteDist m Y₀ Y ≤ 𝒟.R' := fun Y => 𝒟.envv_mem_supp m rfl
  have hnear : ∀ Y (d : Bool), 𝒟.L * torusSiteDist m Y Y₀ ≤ 𝒟.R + 100 * 𝒟.L →
      Y ∈ 𝒟.supp m (.vac i) ∧ Y + bondStep m d ∈ 𝒟.supp m (.vac i) := by
    intro Y d hY
    have h1 : 6 * torusSiteDist m Y Y₀ ≤ 𝒟.R + 100 * 𝒟.L := (Nat.mul_le_mul_right _ hN.six_le).trans hY
    have h2 := hN.R_le
    have h3 : torusSiteDist m Y Y₀ + 1 ≤ 𝒟.R' := by omega
    refine ⟨(hsupp Y).mpr ?_, (hsupp _).mpr ?_⟩
    · rw [torusSiteDist_symm]; omega
    · have h4 := torusSiteDist_triangle m Y₀ Y (Y + bondStep m d)
      have h5 := spin_dist_step m Y d
      rw [torusSiteDist_symm m Y₀ Y] at h4
      omega
  have hsize : 𝒟.envSize = (𝒟.R : ℝ) ^ 9 * (𝒟.R * 𝒟.t) := by unfold GasData.envSize; ring
  have hsz : 𝒟.b * 𝒟.envSize ^ 3 = (𝒟.R : ℝ) ^ 30 * (𝒟.b * 𝒟.t ^ 3) := by unfold GasData.envSize; ring
  obtain ⟨D, hD, hDC, hD8, hcont, hang⟩ := envv_ang 𝒟 hN (by linarith) hC₀ m hmean hsupp hB' r v z hvb hzb V hV u Z
  have hmv0 : moveCfg M T v 0 V = V := moveCfg_zero v V
  have hz0 : Z + ∑ j, (0 : Fin r → ℝ) j • z j = Z := by simp
  have hbig0 : 0 ≤ 𝒟.b * 𝒟.envSize ^ 3 := by positivity
  have hjet : EnvJet (fun θ : Fin r → ℝ => 𝒟.vacExp m i (moveCfg M T v θ V) u (Z + ∑ j, θ j • z j)) 0
      ((𝒟.R : ℝ) ^ 77 * D) (256 * (1 * (Cm * (𝒟.b * 𝒟.envSize ^ 3)))) := by
    have hrate : D ≤ (𝒟.R : ℝ) ^ 77 * D := le_mul_of_one_le_left hD (one_le_pow₀ hR1)
    have hD77 : 0 ≤ (𝒟.R : ℝ) ^ 77 * D := by positivity
    by_cases hall : ∀ x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R), ∑ a, 𝒟.ang m ∅ V u Z x a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2
    · have hangj := hang hall
      unfold GasData.vacExp
      refine envv_jet_mul hD77 ?_ (envv_jet_mono hD hrate le_rfl ?_)
      · -- the cutoffs
        have h1 := envv_jet_prod (𝒟.blockBall m Y₀ (2 * 𝒟.R))
          (f := fun x (θ : Fin r → ℝ) => StepModel.angleCut (𝒟.R * 𝒟.t)
            (𝒟.ang m ∅ (moveCfg M T v θ V) u (Z + ∑ j, θ j • z j) x)) (x := 0)
          fun x hx => hcut hD (one_le_pow₀ hR1 (n := 9)) hRt (by rw [← hsize]; exact hangj x hx) (by
            simp only [hmv0, hz0]; exact hall x hx)
        refine envv_jet_mono (by positivity) ?_ le_rfl h1
        have h2 : ((𝒟.blockBall m Y₀ (2 * 𝒟.R)).card : ℝ) + 1 ≤ (𝒟.R : ℝ) ^ 4 := by
          exact_mod_cast 𝒟.envv_ball_card m hN.rng
        calc ((𝒟.blockBall m Y₀ (2 * 𝒟.R)).card : ℝ) * (K * ((𝒟.R : ℝ) ^ 9) ^ 8 * D)
            ≤ (𝒟.R : ℝ) ^ 4 * (𝒟.R * ((𝒟.R : ℝ) ^ 9) ^ 8 * D) := by
              gcongr
              linarith
          _ = _ := by ring
      · -- the vertex
        by_cases hi : ∃ x, i = .inr (.inr (.inr (.inr x)))
        · obtain ⟨x, hxi⟩ := hi
          have hx : x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, by
            rw [hY₀, hxi]; rfl, by rw [torusSiteDist_self]; exact Nat.zero_le _⟩
          have h3 := hhaar hD hs0 hSh (hangj x hx)
          have hbs1 : 1 ≤ 𝒟.b * 𝒟.envSize ^ 2 := hS.one_le
          have hle : Ch * 𝒟.envSize ≤ Cm * (𝒟.b * 𝒟.envSize ^ 3) := by
            refine mul_le_mul (le_max_left _ _) ?_ hs0.le (by linarith)
            calc 𝒟.envSize ≤ 𝒟.b * 𝒟.envSize ^ 2 * 𝒟.envSize := le_mul_of_one_le_left hs0.le hbs1
              _ = _ := by ring
          subst hxi
          rw [← hN.T_eq] at h3 ⊢
          exact envv_jet_mono hD le_rfl hle h3
        · have hfar : 𝒟.EnvFar m ∅ Y₀ := 𝒟.envv_far_empty m
          obtain ⟨y, hy⟩ := hwin 𝒟 hN (by linarith) (by norm_num) m hfar r v V u _ (B' := B') (by linarith)
            (fun Y d hY => (hV (Y, d) (hnear Y d hY).1 (hnear Y d hY).2).le)
            (fun j Y a hY => by
              refine abs_le_of_sq_le_sq ?_ (mul_nonneg hN.t'_pos.le (by linarith))
              exact (Finset.single_le_sum (f := fun a => v j Y a ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a)).trans
                (hvb j Y (hnear Y false hY).1)) hDC hangj
          exact envv_jet_mono hD le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) hbig0)
            (hvertex hσ 𝒟 hB hS m ∅ u hy hfar i (fun x hx => hi ⟨x, hx⟩) rfl)
    · push Not at hall
      obtain ⟨x, hx, hbig⟩ := hall
      refine envv_jet_congr (envv_jet_const hD77 (0 : ℝ) (by rw [norm_zero]; positivity)) ?_
      have h1 : ContinuousAt (fun θ : Fin r → ℝ =>
          ∑ a, 𝒟.ang m ∅ (moveCfg M T v θ V) u (Z + ∑ j, θ j • z j) x a ^ 2) 0 :=
        tendsto_finsetSum _ fun a _ => ((continuousAt_pi.mp (hcont x hx) a).pow 2)
      have h2 : 2 * (𝒟.R * 𝒟.t) ^ 2 < ∑ a, 𝒟.ang m ∅ (moveCfg M T v 0 V) u (Z + ∑ j, (0 : Fin r → ℝ) j • z j) x a ^ 2 := by
        rw [hmv0, hz0]; exact hbig
      filter_upwards [h1.eventually (lt_mem_nhds h2)] with θ hθ
      have h3 : StepModel.angleCut (𝒟.R * 𝒟.t) (𝒟.ang m ∅ (moveCfg M T v θ V) u (Z + ∑ j, θ j • z j) x) = 0 := by
        unfold StepModel.angleCut
        refine Real.smoothTransition.zero_of_nonpos ?_
        have h4 : 2 ≤ (∑ a, 𝒟.ang m ∅ (moveCfg M T v θ V) u (Z + ∑ j, θ j • z j) x a ^ 2) / (𝒟.R * 𝒟.t) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]; exact hθ.le
        linarith
      unfold GasData.vacExp GasData.cutOn
      rw [Finset.prod_eq_zero hx h3, zero_mul]
  refine ⟨hjet.1, fun hr j hj => (hjet.2 j hj).trans ?_⟩
  have hbase : (𝒟.R : ℝ) ^ 77 * D ≤ (𝒟.R : ℝ) ^ 78 * B' := by
    calc (𝒟.R : ℝ) ^ 77 * D ≤ (𝒟.R : ℝ) ^ 77 * (𝒟.R * B') := mul_le_mul_of_nonneg_left (hD8 hr) (by positivity)
      _ = _ := by ring
  have hone : 1 ≤ (𝒟.R : ℝ) ^ 78 * B' := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR1) hB'
  have hpow : ((𝒟.R : ℝ) ^ 77 * D) ^ j ≤ (𝒟.R : ℝ) ^ 624 * B' ^ 8 := by
    calc _ ≤ ((𝒟.R : ℝ) ^ 78 * B') ^ j := pow_le_pow_left₀ (by positivity) hbase j
      _ ≤ ((𝒟.R : ℝ) ^ 78 * B') ^ 8 := pow_le_pow_right₀ hone hj
      _ = _ := by rw [mul_pow, ← pow_mul]
  rw [hsz]
  calc _ ≤ (𝒟.R : ℝ) ^ 624 * B' ^ 8 * (256 * (1 * (Cm * ((𝒟.R : ℝ) ^ 30 * (𝒟.b * 𝒟.t ^ 3))))) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by ring

end PCMMassGap
