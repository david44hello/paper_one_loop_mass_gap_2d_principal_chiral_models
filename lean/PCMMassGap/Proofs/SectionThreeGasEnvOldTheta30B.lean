-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvOldWind30B
public import PCMMassGap.Proofs.SectionThreeExtractPack30B
public import PCMMassGap.Proofs.SectionThreeExtractLabel30B
import Mathlib

/-!
# Section 3, the gas of one step: envelope of the term with theta
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

/-- The letter of the empty pattern along the family, in the form of `envo_old_D`. -/
lemma envo_theta_curve {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (x : TorusSite (m * 𝒟.L))
    (τ : ℝ) {r : ℕ} (v : Fin r → TorusSite m → Fin M.dim → ℝ)
    (z : Fin r → GasData.Field M m 𝒟.L) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : GasData.Field M m 𝒟.L) :
    (fun θ : Fin r → ℝ => 𝒟.atomVal m τ ∅ (moveCfg M 𝒟.T v θ V) u tag (Z + ∑ i, θ i • z i) (.theta x)) =
      fun θ => 𝒟.attach m ∅ (𝒟.envoAng m v z V u Z θ) (𝒟.fball m x 1) *
        (Real.exp (-((∏ b ∈ envoBonds (latticeBall 1), chordCut 𝒟.t
          (M.chordDist (𝒟.envoSpin m v z V u Z θ (x + projTorus (m * 𝒟.L) b.1))
            (𝒟.envoSpin m v z V u Z θ (x + projTorus (m * 𝒟.L) (latBondTip b))))) *
          (𝒟.S.theta * compS M 𝒟.T fun w => 𝒟.envoSpin m v z V u Z θ (x + projTorus (m * 𝒟.L) w)))) - 1) := by
  funext θ
  change _ * (Real.exp (-(𝒟.latGate m ∅ _ x (latticeBall 1) * _)) - 1) = _
  rw [GasData.envo_latGate_empty]
  rfl

/-- Constant of the term with theta. -/
noncomputable def envoThetaC (C₀ CS : ℝ) : ℝ :=
  2 * (envoE * ((8 : ℕ).factorial * (CS * (20 * C₀) ^ 8))) + (8 : ℕ).factorial * CS + 4 * CS

/-- The arithmetic of the term with theta: `ω = H⁻² t²`, and `h` is the envelope. -/
lemma envo_theta_num {C₀ CS R B ω h κ N : ℝ} {r : ℕ} (hC₀ : 1 ≤ C₀) (hCS : 1 ≤ CS) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (hω : 0 ≤ ω) (hκ0 : 0 ≤ κ) (hκ : κ ≤ CS * ω) (hr : r ≤ 8) (hN1 : 1 ≤ N) (hN : N ≤ 20) (hh1 : h ≤ 1)
    (hnum : envoThetaC C₀ CS * (R ^ 104 * ω) ≤ h) :
    (8 : ℕ).factorial * κ ≤ 1 ∧ 2 * κ ≤ h / 2 ∧
      envoE * ((8 : ℕ).factorial * κ) * (N * (C₀ * (R ^ 13 * B))) ^ r ≤ B ^ 8 * (h / 2) := by
  have hE := envo_one_le_E
  have h8 : (0 : ℝ) ≤ (8 : ℕ).factorial := Nat.cast_nonneg _
  have hR104 : (1 : ℝ) ≤ R ^ 104 := one_le_pow₀ hR
  set ω' := R ^ 104 * ω with hω'
  have h1 : ω ≤ ω' := le_mul_of_one_le_left hω hR104
  have hω'0 : 0 ≤ ω' := hω.trans h1
  have hκ' : κ ≤ CS * ω' := hκ.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  set a₁ : ℝ := envoE * ((8 : ℕ).factorial * (CS * (20 * C₀) ^ 8)) with ha₁
  have ha₁0 : 0 ≤ a₁ := by positivity
  have ha₂0 : 0 ≤ ((8 : ℕ).factorial : ℝ) * CS := by positivity
  have hsplit : 2 * (a₁ * ω') + (8 : ℕ).factorial * CS * ω' + 4 * CS * ω' ≤ h := by
    have : envoThetaC C₀ CS * ω' = 2 * (a₁ * ω') + (8 : ℕ).factorial * CS * ω' + 4 * CS * ω' := by
      unfold envoThetaC; rw [ha₁]; ring
    linarith
  have p1 : 0 ≤ a₁ * ω' := mul_nonneg ha₁0 hω'0
  have p2 : 0 ≤ ((8 : ℕ).factorial : ℝ) * CS * ω' := mul_nonneg ha₂0 hω'0
  have p3 : 0 ≤ 4 * CS * ω' := by positivity
  refine ⟨?_, by linarith, ?_⟩
  · have := mul_le_mul_of_nonneg_left hκ' h8
    linarith
  · have hP1 : 1 ≤ N * (C₀ * (R ^ 13 * B)) :=
      one_le_mul_of_one_le_of_one_le hN1 (one_le_mul_of_one_le_of_one_le hC₀
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) hB))
    have hP : (N * (C₀ * (R ^ 13 * B))) ^ r ≤ (20 * (C₀ * (R ^ 13 * B))) ^ 8 :=
      (pow_le_pow_right₀ hP1 hr).trans (pow_le_pow_left₀ (by linarith)
        (mul_le_mul_of_nonneg_right hN (by positivity)) 8)
    have hB8 : 0 ≤ B ^ 8 := by positivity
    calc envoE * ((8 : ℕ).factorial * κ) * (N * (C₀ * (R ^ 13 * B))) ^ r
        ≤ envoE * ((8 : ℕ).factorial * (CS * ω)) * (20 * (C₀ * (R ^ 13 * B))) ^ 8 := by gcongr
      _ = B ^ 8 * (a₁ * ω') := by rw [ha₁, hω']; ring
      _ ≤ B ^ 8 * (h / 2) := mul_le_mul_of_nonneg_left (by linarith) hB8

/-- **The term with theta.** Under the mask the quadratic `S_o` is at most `C t²`, and `|θ| ≤ H⁻²`. TeX: 1076-1080. -/
theorem envo_theta (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ x, 𝒟.LetterBound m (.theta x) := by
  obtain ⟨C₀, hC₀, hOld⟩ := envo_old_D hT ch
  obtain ⟨CS, hCS, hS⟩ := Extract.exists_c8_compS hT
  refine (((envo_curve M hM T hT ch K hd0 hd0_lt hσ).and (gas_nums M hM T ch K d0 σ 1 fun _ _ => 4)).and
    (envo_nums M hM T ch K d0 σ 104 (fun _ _ => envoThetaC C₀ CS) (fun _ _ => 1) fun _ _ _ => one_pos)).mono
    fun 𝒟 h m _ hm x => ?_
  obtain ⟨⟨hcur, hN⟩, hE⟩ := h
  have hR4 : (4 : ℝ) ≤ 𝒟.R := (le_max_right _ _).trans hN.A_le_R
  have hR1 : (1 : ℝ) ≤ 𝒟.R := by linarith
  have hR'4 : 4 ≤ 𝒟.R' := by exact_mod_cast (le_max_right _ _).trans hN.A_le_R'
  have ht := hN.t_pos
  have hRt : 0 < (𝒟.R : ℝ) * 𝒟.t := mul_pos (by linarith) ht
  have ht1 : 𝒟.t ≤ 1 := envo_t_le_one hN hR1
  -- the size
  set ω : ℝ := 𝒟.H ^ (-(2 : ℝ)) * 𝒟.t ^ 2 with hω
  have hH0 : 0 ≤ 𝒟.H := zero_le_one.trans hE.H_ge
  have hω0 : 0 ≤ ω := mul_nonneg (Real.rpow_nonneg hH0 _) (sq_nonneg _)
  set κ : ℝ := |𝒟.S.theta| * (CS * 𝒟.t ^ 2) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg (abs_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  have hκω : κ ≤ CS * ω := by
    have h1 := mul_le_mul_of_nonneg_right hE.cls.theta_le (mul_nonneg (by linarith : 0 ≤ CS) (sq_nonneg 𝒟.t))
    rw [hκ, hω]; linarith
  set h : ℝ := 𝒟.H ^ (-(5 / 2 : ℝ)) with hh
  have hh1 : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hE.H_ge (by norm_num)
  have hnum : envoThetaC C₀ CS * ((𝒟.R : ℝ) ^ 104 * ω) ≤ h :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (by positivity) hω0)).trans hE.theta
  have hmaj : 𝒟.maj m (.theta x) = h := rfl
  have hgrow : 𝒟.growth m (.theta x) = 0 := rfl
  obtain ⟨hκ1, hκ2, -⟩ := envo_theta_num (N := 1) (r := 0) hC₀ hCS hR1 le_rfl hω0 hκ0 hκω (Nat.zero_le _) le_rfl
    (by norm_num) hh1 hnum
  -- the function
  have hflat : C8Bound M T (fun _ => 0) 𝒟.t {q | SmallOn M (4 * 𝒟.t) (latticeBall 1) q}
      (fun q => 𝒟.S.theta * compS M T q) κ :=
    envo_flat ((hS 𝒟.t ht ht1 (latticeBall 1) subset_rfl).const_mul 𝒟.S.theta) ht fun y => by
      unfold latNorm; positivity
  have hloc : DependsOnSites (latticeBall 1) fun q : LatticeSite → M.G => 𝒟.S.theta * compS M T q :=
    fun q q' hq => congrArg _ (Extract.compS_local T hq)
  have hx0 : ∀ w ∈ latticeBall 1, x + projTorus (m * 𝒟.L) w ∈ 𝒟.fball m x 1 := fun w hw => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h1 := torusSiteDist_proj_le x (0, 0) w
    have h2 : x + projTorus (m * 𝒟.L) (0, 0) = x := by unfold projTorus; simp
    rw [h2] at h1
    refine h1.trans ?_
    have h3 := (mem_latticeBall_iff 1 w).mp hw
    have h4 := latDistNat_cast (0, 0) w
    simp only [zero_sub, abs_neg] at h4
    have h5 : ((latDistNat (0, 0) w : ℕ) : ℤ) ≤ ((1 : ℕ) : ℤ) := h4.trans_le h3
    exact_mod_cast h5
  constructor
  · -- size
    intro τ _ Pt _ V _ u tag Z
    rw [hmaj, hgrow, zero_mul, Real.exp_zero, mul_one]
    obtain ⟨g0, g1, g2⟩ := 𝒟.envo_latGate m ht Pt (𝒟.spins m Pt V u Z) x (latticeBall 1)
    obtain ⟨a0, a1⟩ := 𝒟.envo_attach_mem m Pt (𝒟.ang m Pt V u Z) (𝒟.fball m x 1)
    change |𝒟.attach m Pt (𝒟.ang m Pt V u Z) (𝒟.fball m x 1) * (Real.exp (-(𝒟.latGate m Pt (𝒟.spins m Pt V u Z) x
      (latticeBall 1) * (𝒟.S.theta * compS M 𝒟.T (anchoredCfg (𝒟.spins m Pt V u Z) x)))) - 1)| ≤ _
    rw [hN.T_eq]
    refine envo_size a0 a1 (K := κ) ?_ (by linarith) hκ2
    by_cases hg : 𝒟.latGate m Pt (𝒟.spins m Pt V u Z) x (latticeBall 1) = 0
    · rw [hg, zero_mul, abs_zero]; exact hκ0
    · rw [abs_mul, abs_of_nonneg g0]
      have h1 := hflat.abs_le (g2 hg)
      calc _ ≤ 1 * κ := mul_le_mul g1 h1 (abs_nonneg _) zero_le_one
        _ = κ := one_mul κ
  · -- derivatives
    intro B hB r v z hv hzB V hV u tag Z
    rw [envo_theta_curve 𝒟 m x (4 * 𝒟.t') v z V u tag Z]
    have hreg : ∀ y ∈ 𝒟.fball m x 1, ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L y) Y ≤ 𝒟.R' / 4 →
        Y ∈ 𝒟.supp m (.theta x) := fun y hy Y hY => by
      refine 𝒟.envo_mem_supp m (Finset.mem_singleton_self (blockOfFine m 𝒟.L x)) ?_
      have h1 := spin_block_dist 1 x y (Finset.mem_filter.mp hy).2
      have h2 := torusSiteDist_triangle m (blockOfFine m 𝒟.L x) (blockOfFine m 𝒟.L y) Y
      omega
    obtain ⟨⟨D₁, hD₁, hc1⟩, hc2⟩ := hcur m hm (𝒟.fball m x 1) _ hreg B hB r v z hv hzB V hV u Z
    have key := fun (D : ℝ) (hD : 0 ≤ D) (hc : ∀ y ∈ 𝒟.fball m x 1, 𝒟.EnvoCurve m v z V u Z y D) =>
      hOld 𝒟 hN.T_eq ht ht1 hRt m v z V u Z (fun w => x + projTorus (m * 𝒟.L) w) (𝒟.fball m x 1) (latticeBall 1)
        (envoBonds (latticeBall 1)) Prod.fst latBondTip hx0 (fun b hb => envoBonds_mem.mp hb)
        (fun q => 𝒟.S.theta * compS M T q) κ {q | SmallOn M (4 * 𝒟.t) (latticeBall 1) q} hκ0 hκ1 hflat hloc
        (fun q hq e he1 he2 => (hq e (envoBonds_mem.mpr ⟨he1, he2⟩)).trans_lt (by linarith)) D hD hc
    rw [hN.T_eq]
    refine envo_finish ⟨_, _, key D₁ (by linarith) hc1⟩ fun hr => ⟨_, _, key _ (by positivity) (hc2 hr), ?_⟩
    rw [hgrow, zero_mul, Real.exp_zero, mul_one, hmaj]
    have h1 : (0 : ℝ) ≤ (𝒟.fball m x 1).card := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (envoBonds (latticeBall 1)).card := Nat.cast_nonneg _
    have h3 : (𝒟.fball m x 1).card ≤ 9 := torusSiteDist_ball_card_le (m * 𝒟.L) x 1
    have h4 : (envoBonds (latticeBall 1)).card ≤ 10 := (envoBonds_card _).trans (by decide)
    have h5 : ((𝒟.fball m x 1).card : ℝ) ≤ 9 := by exact_mod_cast h3
    have h6 : ((envoBonds (latticeBall 1)).card : ℝ) ≤ 10 := by exact_mod_cast h4
    exact (envo_theta_num hC₀ hCS hR1 hB hω0 hκ0 hκω hr (by linarith) (by linarith) hh1 hnum).2.2

end PCMMassGap
