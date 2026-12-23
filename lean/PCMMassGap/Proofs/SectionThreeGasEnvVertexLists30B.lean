-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexGeom30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsCalc30B
public import PCMMassGap.Proofs.SectionThreeOrbitProj30B
public import PCMMassGap.Proofs.SectionThreeBoundsLists30B
public import PCMMassGap.Proofs.SectionThreeRecord30B
import Mathlib

/-!
# Section 3, the gas of one step: the lists and the Haar density

`v1.tex` lines 886-910 and 1040-1042.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-! ### 1. Relative coordinates -/

namespace LogCurve

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Coordinates of `exp ζ exp w exp(-ζ') - 1`. -/
noncomputable def envxRel (T : Fin M.dim → Mat M) (p : Three M) : Fin M.dim → ℝ :=
  coordL T (spinExp T p.1 * (spinExp T p.2.1 * spinExp T (-p.2.2)) - 1)

lemma envx_contDiff_rel (T : Fin M.dim → Mat M) : ContDiff ℝ 8 (envxRel T) :=
  (coordL T).contDiff.comp ((((spin_contDiff_exp T).comp contDiff_fst).mul
    (((spin_contDiff_exp T).comp (contDiff_fst.comp contDiff_snd)).mul
      ((spin_contDiff_exp T).comp (contDiff_snd.comp contDiff_snd).neg))).sub contDiff_const)

lemma envx_rel_zero (T : Fin M.dim → Mat M) : envxRel T 0 = 0 := by
  unfold envxRel
  simp only [Prod.fst_zero, Prod.snd_zero, neg_zero, spin_exp_zero, mul_one, sub_self, map_zero]

lemma envx_rel_eq (hT : IsLieFrame M T) (ζ w ζ' : Fin M.dim → ℝ) (U : M.G) (a : Fin M.dim) :
    frobInner (T a) (M.ρ (expG M T ζ * (expG M T w * U)) * (M.ρ (expG M T ζ' * U))ᴴ - 1) =
      envxRel T (ζ, w, ζ') a := by
  have h1 : expG M T ζ * (expG M T w * U) * (expG M T ζ' * U)⁻¹ = expG M T ζ * (expG M T w * (expG M T ζ')⁻¹) := by
    group
  rw [Extract.rho_rel, h1, map_mul, map_mul, rho_expG hT, rho_expG hT, rho_inv_expG hT]
  rfl

end LogCurve

/-- **Relative coordinates are of first order.** -/
lemma envx_relCoord (hT : IsLieFrame M T) : ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧
    ∀ {L m : ℕ} [NeZero L] [NeZero m] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → TorusConfig M m}
      {q : E → TorusConfig M (m * L)} {ξ : E → TorusSite (m * L) → Fin M.dim → ℝ}
      {y : E → TorusSite m → Fin M.dim → ℝ} {Y₀ : TorusSite m} {ρ : ℕ} {θ₀ : E} {D s : ℝ},
      EnvWin T V q ξ y Y₀ ρ θ₀ D s → s ≤ r₁ → ∀ x : TorusSite (m * L), blockOfFine m L x = Y₀ →
      ∀ (z : LatticeSite) (n : ℕ), latNorm z ≤ n → n + 2 * L ≤ ρ → ∀ a,
      EnvJet (fun θ => relCoord M T (anchoredCfg (q θ) x) z a) θ₀ D (C * s) := by
  obtain ⟨r₁, C, hr₁, hC, h⟩ := envv_jet_small1 (LogCurve.envx_contDiff_rel T).contDiffAt (LogCurve.envx_rel_zero T)
  refine ⟨r₁, C, hr₁, hC, ?_⟩
  intro L m _ _ E _ _ V q ξ y Y₀ ρ θ₀ D s hw hs x hx z n hz hn a
  have hx0 : x + projTorus (m * L) (0, 0) = x := by
    unfold projTorus; ext <;> simp
  have hd : torusSiteDist (m * L) x (x + projTorus (m * L) z) ≤ n := by
    have h1 := torusSiteDist_proj_le x (0, 0) z
    rw [hx0] at h1
    refine h1.trans ?_
    have h2 : ((latDistNat (0, 0) z : ℕ) : ℝ) = latNorm z := by
      have h3 := latDistNat_cast (0, 0) z
      unfold latNorm
      rw [← Int.cast_natCast, h3]
      simp
    rw [← h2] at hz
    exact_mod_cast hz
  have hbl := envv_block_dist (m := m) (L := L) (x + projTorus (m * L) z) x
  rw [torusSiteDist_symm (m * L), hx] at hbl
  have hself : torusSiteDist (m * L) x x ≤ ρ := by rw [torusSiteDist_self]; exact Nat.zero_le _
  have hu : EnvJet (fun θ => (ξ θ (x + projTorus (m * L) z), y θ (blockOfFine m L (x + projTorus (m * L) z)), ξ θ x))
      θ₀ D s :=
    envv_jet_prodMk (hw.ang_jet _ x hx (by omega)) (envv_jet_prodMk (hw.chart_jet _) (hw.ang_jet x x hx hself))
  have h2 := envv_jet_coord hw.D_nonneg (h hw.D_nonneg hw.s_pos hs hu) a
  refine envv_jet_congr h2 ?_
  filter_upwards [hw.spin (x + projTorus (m * L) z) x hx (by omega), hw.spin x x hx hself,
    hw.chart (blockOfFine m L (x + projTorus (m * L) z)) (by omega)] with θ e1 e2 e3
  change frobInner (T a) (M.ρ (q θ (x + projTorus (m * L) z)) * (M.ρ (q θ (x + projTorus (m * L) (0, 0))))ᴴ - 1) = _
  rw [hx0, e1, e3, e2, hx]
  exact LogCurve.envx_rel_eq hT _ _ _ _ a

/-! ### 2. Sums over a list -/

section Lists

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A list with a mask that leaves finitely many terms of a common size. -/
lemma envx_list_jet {ι : Type*} {wt : ι → ℝ} (c : WeightedL1 ι wt) (hwt : ∀ p, 1 ≤ wt p) {mask : ι → Prop}
    (hfin : {p | mask p}.Finite) {g : ι → E → ℝ} {θ₀ : E} {D K : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K)
    (h : ∀ p, mask p → EnvJet (g p) θ₀ D K) :
    EnvJet (fun θ => ∑' p, c.coeff p * if mask p then g p θ else 0) θ₀ D (K * weightedL1Norm c) := by
  have h1 : (fun θ => ∑' p, c.coeff p * if mask p then g p θ else 0) =
      fun θ => ∑ p ∈ hfin.toFinset, c.coeff p • g p θ := by
    funext θ
    rw [tsum_eq_sum (s := hfin.toFinset) fun p hp => by
      have hp' : ¬ mask p := fun h => hp (hfin.mem_toFinset.mpr h)
      rw [ite_eq_right hp', mul_zero]]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : mask p := hfin.mem_toFinset.mp hp
    rw [ite_eq_left hp', smul_eq_mul]
  rw [h1]
  refine envv_jet_mono hD le_rfl ?_ (envv_jet_sum _ hD fun p hp =>
    envv_jet_smul hD (c.coeff p) (h p (hfin.mem_toFinset.mp hp)))
  rw [← Finset.sum_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hK
  refine (Finset.sum_le_sum fun p _ => le_mul_of_one_le_right (abs_nonneg _) (hwt p)).trans ?_
  exact c.summable.sum_le_tsum _ fun p _ => mul_nonneg (abs_nonneg _) (zero_le_one.trans (hwt p))

/-- Product of `n` functions of a common size. -/
lemma envx_jet_finProd : ∀ (n : ℕ) {f : Fin n → E → ℝ} {θ₀ : E} {D K : ℝ}, 0 ≤ D →
    (∀ i, EnvJet (f i) θ₀ D K) → EnvJet (fun θ => ∏ i, f i θ) θ₀ D ((256 * K) ^ n)
  | 0, f, θ₀, D, K, hD, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero]
    exact envv_jet_const hD 1 (by rw [norm_one])
  | n + 1, f, θ₀, D, K, hD, h => by
    simp only [Fin.prod_univ_succ]
    refine envv_jet_mono hD le_rfl (le_of_eq ?_) (envv_jet_mul hD (h 0) (envx_jet_finProd n hD fun i => h i.succ))
    rw [pow_succ]; ring

lemma envx_ball_finite (R : ℕ) : {z : LatticeSite | latNorm z ≤ R}.Finite := by
  refine (Set.finite_Icc ((-(R : ℤ), -(R : ℤ)) : ℤ × ℤ) ((R : ℤ), (R : ℤ))).subset fun z hz => ?_
  have h1 : |z.1| + |z.2| ≤ (R : ℤ) := by
    have h2 : ((|z.1| + |z.2| : ℤ) : ℝ) ≤ (R : ℝ) := hz
    exact_mod_cast h2
  have h3 := abs_le.mp ((le_add_of_nonneg_right (abs_nonneg z.2)).trans h1)
  have h4 := abs_le.mp ((le_add_of_nonneg_left (abs_nonneg z.1)).trans h1)
  exact ⟨⟨h3.1, h4.1⟩, ⟨h3.2, h4.2⟩⟩

lemma envx_one_le_weight {σ u : ℝ} (hσ : 0 ≤ σ) (hu : 0 ≤ u) : 1 ≤ pathWeight σ u :=
  (Real.one_le_exp (mul_nonneg hσ hu)).trans (Bd.exp_le_pathWeight_bd σ hu)

/-- A list of degree `n` is of order `n`. -/
lemma envx_color_jet {n : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (c : ColorList M n σ) {Rl : ℕ} {cfg : E → LatticeSite → M.G} {θ₀ : E}
    {D K : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K)
    (h : ∀ z a, latNorm z ≤ Rl → EnvJet (fun θ => relCoord M T (cfg θ) z a) θ₀ D K) :
    EnvJet (fun θ => evalColor T c (fun u => u ≤ (Rl : ℝ)) (cfg θ)) θ₀ D ((256 * K) ^ n * weightedL1Norm c) := by
  have hz : ∀ p : (Fin n → Fin M.dim) × (Fin n → LatticeSite), pathParam p.2 ≤ Rl → ∀ i, latNorm (p.2 i) ≤ Rl :=
    fun p hp i => by linarith [Bd.le_pathParam_bd p.2 i]
  refine envx_list_jet c (mask := fun p => pathParam p.2 ≤ Rl)
    (g := fun p θ => ∏ i, relCoord M T (cfg θ) (p.2 i) (p.1 i))
    (fun p => envx_one_le_weight hσ (zero_le_one.trans (Bd.one_le_pathParam_bd p.2))) ?_ hD (by positivity)
    fun p hp => envx_jet_finProd n hD fun i => h _ _ (hz p hp i)
  exact (Set.finite_univ.prod (Set.Finite.pi' fun _ : Fin n => envx_ball_finite Rl)).subset
    fun p hp => ⟨Set.mem_univ _, hz p hp⟩

lemma envx_jet_sq {f : E → ℝ} {θ₀ : E} {D K : ℝ} (hD : 0 ≤ D) (h : EnvJet f θ₀ D K) :
    EnvJet (fun θ => f θ ^ 2) θ₀ D (256 * (K * K)) :=
  envv_jet_congr (envv_jet_mul hD h h) (Eventually.of_forall fun _ => sq _)

/-- A list of compensated packets is of second order. -/
lemma envx_quad_jet {σ : ℝ} (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) {Rl : ℕ} {cfg : E → LatticeSite → M.G} {θ₀ : E}
    {D K : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K)
    (h : ∀ z a, latNorm z ≤ Rl → EnvJet (fun θ => relCoord M T (cfg θ) z a) θ₀ D K) :
    EnvJet (fun θ => evalQuad T c (fun u => u ≤ (Rl : ℝ)) (cfg θ)) θ₀ D
      (M.dim * (256 * (K * K)) * (1 + (Rl : ℝ) ^ 2) * weightedL1Norm c) := by
  have hz : ∀ p : LatticeSite × LatticeSite, Bd.pairU p ≤ Rl → latNorm p.1 ≤ Rl ∧ latNorm p.2 ≤ Rl ∧ (1 : ℝ) ≤ Rl :=
    fun p hp => by
      rw [Bd.pairU_eq] at hp
      have n1 := Bd.latNorm_nn p.1
      have n2 := Bd.latNorm_nn p.2
      exact ⟨by linarith, by linarith, by linarith⟩
  have hu0 : ∀ p : LatticeSite × LatticeSite, 0 ≤ Bd.pairU p := fun p => by
    rw [Bd.pairU_eq]
    linarith [Bd.latNorm_nn p.1, Bd.latNorm_nn p.2]
  refine envx_list_jet c (mask := fun p => Bd.pairU p ≤ Rl) (g := fun p θ => quadPacket M T (cfg θ) p)
    (fun p => (envx_one_le_weight hσ (hu0 p)).trans (Bd.pathWeight_le_quad_bd p)) ?_ hD (by positivity) fun p hp => ?_
  · exact ((envx_ball_finite Rl).prod (envx_ball_finite Rl)).subset fun p hp => ⟨(hz p hp).1, (hz p hp).2.1⟩
  · obtain ⟨h1, h2, h3⟩ := hz p hp
    have hA : EnvJet (fun θ => (1 / 8 : ℝ) • ∑ g : Fin 8, ∑ a, relCoord M T (cfg θ) (squareSym g p.1) a *
        relCoord M T (cfg θ) (squareSym g p.2) a) θ₀ D
        (|(1 / 8 : ℝ)| * ∑ _g : Fin 8, ∑ _a : Fin M.dim, 256 * (K * K)) :=
      envv_jet_smul hD _ (envv_jet_sum _ hD fun g _ => envv_jet_sum _ hD fun a _ =>
        envv_jet_mul hD (h _ a (by rw [Bd.latNorm_square]; exact h1)) (h _ a (by rw [Bd.latNorm_square]; exact h2)))
    have hS : EnvJet (fun θ => (1 / 4 : ℝ) • ∑ e ∈ unitSteps2D, ∑ a, relCoord M T (cfg θ) e a ^ 2) θ₀ D
        (|(1 / 4 : ℝ)| * ∑ _e ∈ unitSteps2D, ∑ _a : Fin M.dim, 256 * (K * K)) :=
      envv_jet_smul hD _ (envv_jet_sum _ hD fun e he => envv_jet_sum _ hD fun a _ =>
        envx_jet_sq hD (h e a (by rw [Bd.unitSteps_norm he]; exact h3)))
    have hB := envv_jet_smul hD ((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ) hS
    refine envv_jet_mono hD le_rfl ?_ (envv_jet_sub hA hB)
    have hdot : |((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ)| ≤ (Rl : ℝ) ^ 2 := by
      have e1 : (|p.1.1 * p.2.1 + p.1.2 * p.2.2| : ℤ) ≤ (|p.1.1| + |p.1.2|) * (|p.2.1| + |p.2.2|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        nlinarith [mul_nonneg (abs_nonneg p.1.1) (abs_nonneg p.2.2), mul_nonneg (abs_nonneg p.1.2) (abs_nonneg p.2.1)]
      have e2 : |((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ)| ≤ latNorm p.1 * latNorm p.2 := by
        rw [← Int.cast_abs]
        unfold latNorm
        exact_mod_cast e1
      refine e2.trans ?_
      rw [sq]
      exact mul_le_mul h1 h2 (Bd.latNorm_nn _) (Nat.cast_nonneg _)
    have h5 : unitSteps2D.card = 4 := by decide
    have h6 : 0 ≤ (M.dim : ℝ) * (256 * (K * K)) := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h5]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    push_cast at hdot ⊢
    have h7 := mul_le_mul_of_nonneg_right hdot h6
    linarith

end Lists

/-! ### 3. The seven lists -/

/-- **The seven lists at one anchor.** Every relative coordinate is of first order, and the paths have length at
most `Rl`. The weight of the lists has to be at least one, so `0 ≤ σ`. -/
theorem envv_lists (hT : IsLieFrame M T) : ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧
    ∀ {L : ℕ} [NeZero L] {σ : ℝ}, 0 ≤ σ → ∀ (P : CanonLists M σ) {B b : ℝ} {Rl : ℕ}, P.CapLe B → 0 < b →
    ∀ {m : ℕ} [NeZero m] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → TorusConfig M m}
      {q : E → TorusConfig M (m * L)} {ξ : E → TorusSite (m * L) → Fin M.dim → ℝ}
      {y : E → TorusSite m → Fin M.dim → ℝ} {Y₀ : TorusSite m} {ρ : ℕ} {θ₀ : E} {D s : ℝ},
      EnvWin T V q ξ y Y₀ ρ θ₀ D s → Rl + 4 * L ≤ ρ → s ≤ r₁ → s ≤ 1 → 1 ≤ b * s ^ 2 → (Rl : ℝ) ^ 2 ≤ b * s →
      ∀ x : TorusSite (m * L), blockOfFine m L x = Y₀ →
      EnvJet (fun θ => listsAt T P b (fun u => u ≤ (Rl : ℝ)) (anchoredCfg (q θ) x)) θ₀ D (C * B * (b * s ^ 3)) := by
  obtain ⟨r₁, C₀, hr₁, hC₀, hrel⟩ := envx_relCoord hT
  have hC0 : 0 < C₀ := zero_lt_one.trans_le hC₀
  set A := 256 * C₀ with hA
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  have hA6 : 1 ≤ A ^ 6 := one_le_pow₀ hA1
  refine ⟨r₁, 5 * A ^ 6 + 2 * (512 * M.dim * C₀ ^ 2), hr₁, by nlinarith [show (0 : ℝ) ≤ M.dim * C₀ ^ 2 by positivity], ?_⟩
  intro L _ σ hσ P B b Rl hP hb m _ E _ _ V q ξ y Y₀ ρ θ₀ D s hw hρ hs hs1 hbs hRl x hx
  have hs0 := hw.s_pos
  have hD := hw.D_nonneg
  obtain ⟨c4, c2, c5, c3, c6, c4', c2'⟩ := hP
  have hB : 0 ≤ B := (weightedL1Norm_nonneg (fun r => (quadPacketWeight_pos σ r).le) P.I2).trans c2
  have hrel' : ∀ z a, latNorm z ≤ Rl → EnvJet (fun θ => relCoord M T (anchoredCfg (q θ) x) z a) θ₀ D (C₀ * s) :=
    fun z a hz => hrel hw hs x hx z Rl hz (by omega) a
  have hK : 0 ≤ C₀ * s := by positivity
  have hb1 : 1 ≤ b := by
    have h1 : b * s ^ 2 ≤ b * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hs0.le hs1) hb.le
    linarith
  have hbs1 : 1 ≤ b * s := by
    have h1 : s ^ 2 ≤ s := by nlinarith
    exact hbs.trans (mul_le_mul_of_nonneg_left h1 hb.le)
  set X := b * s ^ 3 with hX
  have hX0 : 0 ≤ X := by positivity
  have hs3 : 0 ≤ s ^ 3 := by positivity
  -- sizes of the lists of degree three to six
  have hcol : ∀ n : ℕ, 3 ≤ n → n ≤ 6 → ∀ N : ℝ, N ≤ B → (256 * (C₀ * s)) ^ n * N ≤ A ^ 6 * B * s ^ 3 := by
    intro n hn3 hn6 N hN
    have h1 : (256 * (C₀ * s)) ^ n = A ^ n * s ^ n := by rw [hA, ← mul_pow]; congr 1; ring
    rw [h1]
    calc A ^ n * s ^ n * N ≤ A ^ n * s ^ n * B := mul_le_mul_of_nonneg_left hN (by positivity)
      _ ≤ A ^ 6 * s ^ 3 * B := mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hA1 hn6)
          (pow_le_pow_of_le_one hs0.le hs1 hn3) (by positivity) (by positivity)) hB
      _ = _ := by ring
  have hAB : 0 ≤ A ^ 6 * B := by positivity
  have hcolb : ∀ {n : ℕ} (c : ColorList M n σ), 3 ≤ n → n ≤ 6 → weightedL1Norm c ≤ B →
      EnvJet (fun θ => b * evalColor T c (fun u => u ≤ (Rl : ℝ)) (anchoredCfg (q θ) x)) θ₀ D (A ^ 6 * B * X) := by
    intro n c hn3 hn6 hc
    refine envv_jet_mono hD le_rfl ?_ (envv_jet_smul hD b (envx_color_jet hσ c hD hK hrel'))
    rw [abs_of_pos hb]
    calc _ ≤ b * (A ^ 6 * B * s ^ 3) := mul_le_mul_of_nonneg_left (hcol n hn3 hn6 _ hc) hb.le
      _ = _ := by rw [hX]; ring
  have hcol1 : ∀ {n : ℕ} (c : ColorList M n σ), 3 ≤ n → n ≤ 6 → weightedL1Norm c ≤ B →
      EnvJet (fun θ => evalColor T c (fun u => u ≤ (Rl : ℝ)) (anchoredCfg (q θ) x)) θ₀ D (A ^ 6 * B * X) := by
    intro n c hn3 hn6 hc
    refine envv_jet_mono hD le_rfl ((hcol n hn3 hn6 _ hc).trans ?_) (envx_color_jet hσ c hD hK hrel')
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs3 hb1) hAB
  -- sizes of the packets
  have hquad : ∀ c : FullQuadCoeffSpace σ, weightedL1Norm c ≤ B →
      EnvJet (fun θ => evalQuad T c (fun u => u ≤ (Rl : ℝ)) (anchoredCfg (q θ) x)) θ₀ D
        (512 * M.dim * C₀ ^ 2 * B * X) := by
    intro c hc
    refine envv_jet_mono hD le_rfl ?_ (envx_quad_jet hσ c hD hK hrel')
    have h1 : s ^ 2 * (1 + (Rl : ℝ) ^ 2) ≤ 2 * X := by
      have h2 : s ^ 2 * 1 ≤ s ^ 2 * (b * s) := mul_le_mul_of_nonneg_left hbs1 (by positivity)
      have h3 : s ^ 2 * (Rl : ℝ) ^ 2 ≤ s ^ 2 * (b * s) := mul_le_mul_of_nonneg_left hRl (by positivity)
      have h4 : s ^ 2 * (b * s) = X := by rw [hX]; ring
      linarith
    have h5 : (0 : ℝ) ≤ M.dim * 256 * C₀ ^ 2 := by positivity
    calc M.dim * (256 * (C₀ * s * (C₀ * s))) * (1 + (Rl : ℝ) ^ 2) * weightedL1Norm c
        ≤ M.dim * (256 * (C₀ * s * (C₀ * s))) * (1 + (Rl : ℝ) ^ 2) * B := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = M.dim * 256 * C₀ ^ 2 * B * (s ^ 2 * (1 + (Rl : ℝ) ^ 2)) := by ring
      _ ≤ M.dim * 256 * C₀ ^ 2 * B * (2 * X) := mul_le_mul_of_nonneg_left h1 (mul_nonneg h5 hB)
      _ = _ := by ring
  have hQB : 0 ≤ 512 * M.dim * C₀ ^ 2 * B * X := by positivity
  have hJ : EnvJet (fun θ => b⁻¹ * evalQuad T P.J2 (fun u => u ≤ (Rl : ℝ)) (anchoredCfg (q θ) x)) θ₀ D
      (512 * M.dim * C₀ ^ 2 * B * X) := by
    refine envv_jet_mono hD le_rfl ?_ (envv_jet_smul hD b⁻¹ (hquad P.J2 c2'))
    rw [abs_of_pos (inv_pos.mpr hb)]
    exact mul_le_of_le_one_left hQB (inv_le_one_of_one_le₀ hb1)
  have hsum := envv_jet_add (envv_jet_add (envv_jet_add (envv_jet_add (envv_jet_add (envv_jet_add
    (hcolb P.P4 (by norm_num) (by norm_num) c4) (hquad P.I2 c2)) (hcolb P.P5 (by norm_num) (by norm_num) c5))
    (hcol1 P.I3 (by norm_num) (by norm_num) c3)) (hcolb P.P6 (by norm_num) (by norm_num) c6))
    (hcol1 P.I4 (by norm_num) (by norm_num) c4')) hJ
  refine envv_jet_mono hD le_rfl (le_of_eq ?_) hsum
  ring

/-! ### 4. The Haar density -/

/-- **The Haar density of one site** is of first order at least. -/
theorem envv_haar (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    ∃ r₁ C : ℝ, 0 < r₁ ∧ 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ζ : E → Fin M.dim → ℝ} {θ₀ : E} {D s : ℝ},
      0 ≤ D → 0 < s → s ≤ r₁ → EnvJet ζ θ₀ D s →
      EnvJet (fun θ => -Real.log (dexpBasisMat T (∑ a, (ζ θ a : ℂ) • T a) 1).det) θ₀ D (C * s) := by
  have h8 : (8 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr (le_top : (8 : ℕ∞) ≤ ⊤)
  obtain ⟨r₁, C, hr₁, hC, h⟩ := envv_jet_small1 ((contDiffAt_logHaar M T).of_le h8) (logHaar_zero M T)
  exact ⟨r₁, C, hr₁, hC, fun hD hs hsr hζ => h hD hs hsr hζ⟩

end PCMMassGap
