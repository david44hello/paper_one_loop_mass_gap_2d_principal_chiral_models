-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExpWin30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExp30B
public import PCMMassGap.Proofs.SectionThreeVacuumFamily30B
public import PCMMassGap.Proofs.SectionThreeVacuumSpin30B
public import PCMMassGap.Proofs.SectionThreeOrbitLow30B
public import PCMMassGap.Proofs.SectionThreeOrbitLiftEnd30B
import Mathlib

/-!
# Section 3, the vacuum part: inputs for the size of the predicted angles

* `vacu_mu`: the predicted angles over `ℤ²` are of first order in the field, uniformly in the depth. The field may grow
  exponentially.
* `vacu_log`: the logarithm of a ratio of two spins is at most a constant times the difference of the angles.
* `vacu_path`, `vacu_torY_diff`: on `jetDom` the normalized angles at two sites differ by at most the distance times
  `√R' (log H')^P`.
* `vacu_lift`: a fine site near the origin and the site of its block have representatives that are close.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open Classical Filter

variable {M : PCMGroupRep} {σ : ℝ}

/-! ### 1. The predicted angles over `ℤ²` -/

/-- **The predicted angles are of first order**, uniformly in the depth. -/
theorem vacu_mu {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
    {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ : ℝ}
    (H : StepCtx M T L fam spec τ) : ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r ≤ 1 ∧
      ∀ (h : ℕ) (x : LatticeSite) (ζ : Leg M.dim → ℝ) (s : ℝ), 0 ≤ s → s ≤ 1 → (∀ l, |ζ l| ≤ r) →
        (∀ l, |ζ l| ≤ s * lwt L τ x l) → ∀ a, |pMu M T fam spec h ζ x a| ≤ C * s := by
  have h1 : ∀ a : Fin M.dim, UO (fun _ : Leg M.dim → ℝ => True) (fun (p : ℕ × LatticeSite) l => lwt L τ p.2 l) 1
      fun p ζ => pMu M T fam spec p.1 ζ p.2 a := fun a =>
    UO.of_UT (uMu (σ := 0) (β := 0) H a) (fun x => by rw [pMu_zero, pMu_zero]; rfl)
      (fun p : ℕ × LatticeSite => (diZero M L p.1, p.2)) fun _ _ => le_rfl
  choose C r hC hr hr1 h2 using h1
  have hne : (Finset.univ : Finset (Fin M.dim)).Nonempty := ⟨⟨0, M.dim_pos⟩, Finset.mem_univ _⟩
  refine ⟨∑ a, C a, Finset.univ.inf' hne r, Finset.sum_nonneg fun a _ => hC a, (Finset.lt_inf'_iff _).mpr fun a _ => hr a,
    (Finset.inf'_le _ (Finset.mem_univ ⟨0, M.dim_pos⟩)).trans (hr1 _), fun h x ζ s hs hs1 h3 h4 a => ?_⟩
  have h5 := h2 a (h, x) ζ s trivial hs hs1 (fun l => (h3 l).trans (Finset.inf'_le _ (Finset.mem_univ a))) h4
  rw [pow_one] at h5
  exact h5.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun a _ => hC a) (Finset.mem_univ a)) hs)

/-! ### 2. The logarithm of a ratio -/

/-- **The logarithm of a ratio of two spins near the identity.** -/
theorem vacu_log {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T) :
    ∃ (G : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) → Fin M.dim → ℝ) (r C : ℝ), 0 < r ∧ 1 ≤ C ∧
      ∀ u v : Fin M.dim → ℝ, ‖u‖ ≤ r → ‖v‖ ≤ r →
        expG M T u = expG M T (G (u, v)) * expG M T v ∧ ‖G (u, v)‖ ≤ C * ‖u - v‖ := by
  obtain ⟨ch⟩ := exists_lieChart hT
  obtain ⟨G, rl, hrl, hGs, hG0, hGlog⟩ := vacx_exists_log hT ch
  obtain ⟨K, t, ht, hK⟩ := (hGs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 8)).exists_lipschitzOnWith
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp ht
  have hr₀ := ch.r₀_pos
  have hK0 : (0 : ℝ) ≤ K := K.2
  set r : ℝ := min (rl / 2) (min (ε / 2) (ch.r₀ / (2 * (K + 1)))) with hr
  have hr0 : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have q1 : r ≤ rl / 2 := min_le_left _ _
  have q2 : r ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have q3 : r ≤ ch.r₀ / (2 * (K + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hmem : ∀ u v : Fin M.dim → ℝ, ‖u‖ ≤ r → ‖v‖ ≤ r → (u, v) ∈ t := fun u v hu hv => hεt (by
    rw [mem_ball_zero_iff]
    exact (max_le hu hv).trans_lt (by linarith))
  have hz : expG M T (0 : Fin M.dim → ℝ) = 1 := expG_zero M T
  -- the logarithm vanishes on the diagonal
  have hdiag : ∀ v : Fin M.dim → ℝ, ‖v‖ ≤ r → G (v, v) = 0 := fun v hv => by
    have h1 := hGlog v v (by linarith) (by linarith)
    have h2 : expG M T (G (v, v)) = 1 := by
      have h3 : expG M T (G (v, v)) * expG M T v = 1 * expG M T v := by rw [one_mul]; exact h1.symm
      exact mul_right_cancel h3
    have h4 := hK.dist_le_mul _ (hmem v v hv hv) _ (hmem 0 0 (by rw [norm_zero]; exact hr0.le) (by rw [norm_zero]; exact hr0.le))
    have h5 : ((0 : Fin M.dim → ℝ), (0 : Fin M.dim → ℝ)) = 0 := rfl
    rw [h5, hG0, dist_zero_right, dist_zero_right] at h4
    have h6 : ‖G (v, v)‖ < ch.r₀ := by
      have h7 : ‖(v, v)‖ ≤ r := max_le hv hv
      calc ‖G (v, v)‖ ≤ K * r := h4.trans (mul_le_mul_of_nonneg_left h7 hK0)
        _ ≤ K * (ch.r₀ / (2 * (K + 1))) := mul_le_mul_of_nonneg_left q3 hK0
        _ < ch.r₀ := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
    have h8 := (ch.psi_exp _ (mem_ball_zero_iff.mpr h6)).2
    have h9 := (ch.psi_exp 0 (Metric.mem_ball_self hr₀)).2
    rw [h2] at h8
    rw [hz] at h9
    exact h8.symm.trans h9
  refine ⟨G, r, K + 1, hr0, by linarith, fun u v hu hv => ⟨hGlog u v (by linarith) (by linarith), ?_⟩⟩
  have h1 := hK.dist_le_mul _ (hmem u v hu hv) _ (hmem v v hv hv)
  rw [hdiag v hv, dist_zero_right, dist_eq_norm] at h1
  have h2 : ‖(u, v) - (v, v)‖ = ‖u - v‖ := by
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero]
    exact max_eq_left (norm_nonneg _)
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-! ### 3. Paths -/

/-- Along a path inside a ball the differences over the bonds add up. -/
lemma vacu_path {E : Type*} [NormedAddCommGroup E] {f : LatticeSite → E} {D : ℝ} {N : ℕ}
    (hf : ∀ e : LatticeBond, e.1 ∈ latticeBall N → latBondTip e ∈ latticeBall N → ‖f e.1 - f (latBondTip e)‖ ≤ D)
    (p : LatticeSite) : ∀ (n : ℕ) (q : LatticeSite), latDistNat p q = n → latDistNat p (0, 0) + n ≤ N →
      ‖f q - f p‖ ≤ n * D := by
  intro n
  induction n with
  | zero =>
    intro q hq _
    unfold latDistNat at hq
    have h1 : q = p := Prod.ext (by omega) (by omega)
    rw [h1, sub_self, norm_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    intro q hq hN
    have hball : ∀ z : LatticeSite, latDistNat p z ≤ n + 1 → z ∈ latticeBall N := fun z hz => by
      rw [mem_latticeBall_iff, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      unfold latDistNat at hz hN
      dsimp only at hN
      omega
    -- one step towards `p`
    have hstep : ∃ q' : LatticeSite, latDistNat p q' = n ∧ ‖f q - f q'‖ ≤ D := by
      unfold latDistNat at hq
      rcases lt_trichotomy q.1 p.1 with h1 | h1 | h1
      · refine ⟨(q.1 + 1, q.2), by unfold latDistNat; dsimp only; omega, ?_⟩
        refine hf (q, false) (hball q (by unfold latDistNat; omega)) (hball (q.1 + 1, q.2) ?_)
        unfold latDistNat; dsimp only; omega
      · rcases lt_trichotomy q.2 p.2 with h2 | h2 | h2
        · refine ⟨(q.1, q.2 + 1), by unfold latDistNat; dsimp only; omega, ?_⟩
          refine hf (q, true) (hball q (by unfold latDistNat; omega)) (hball (q.1, q.2 + 1) ?_)
          unfold latDistNat; dsimp only; omega
        · omega
        · refine ⟨(q.1, q.2 - 1), by unfold latDistNat; dsimp only; omega, ?_⟩
          have h3 : latBondTip ((q.1, q.2 - 1), true) = q := by
            unfold latBondTip; simp
          have h4 := hf ((q.1, q.2 - 1), true) (hball _ (by unfold latDistNat; dsimp only; omega))
            (hball _ (by rw [h3]; unfold latDistNat; omega))
          rwa [h3, norm_sub_rev] at h4
      · refine ⟨(q.1 - 1, q.2), by unfold latDistNat; dsimp only; omega, ?_⟩
        have h3 : latBondTip ((q.1 - 1, q.2), false) = q := by
          unfold latBondTip; simp
        have h4 := hf ((q.1 - 1, q.2), false) (hball _ (by unfold latDistNat; dsimp only; omega))
          (hball _ (by rw [h3]; unfold latDistNat; omega))
        rwa [h3, norm_sub_rev] at h4
    obtain ⟨q', h1, h2⟩ := hstep
    have h3 := ih q' h1 (by omega)
    calc ‖f q - f p‖ = ‖(f q - f q') + (f q' - f p)‖ := by rw [sub_add_sub_cancel]
      _ ≤ D + n * D := (norm_add_le _ _).trans (add_le_add h2 h3)
      _ = _ := by push_cast; ring

section Field

variable {𝒟 : VacData M σ} {m : ℕ} [NeZero m] {y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ}

omit [NeZero m] in
lemma vacu_torY_le (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) (x : TorusSite m) : ‖𝒟.torY m y x‖ ≤ ‖y‖ := by
  change ‖𝒟.extBall y (cellLift x)‖ ≤ ‖y‖
  unfold VacData.extBall
  split_ifs with h
  · exact norm_le_pi_norm y _
  · rw [norm_zero]; exact norm_nonneg y

/-- **Differences of the normalized angles on the torus.** -/
lemma vacu_torY_diff (hy : y ∈ 𝒟.jetDom) (hm : 2 ^ 12 * (𝒟.R' + 1) ≤ m) {p : LatticeSite}
    (hp : latDistNat p (0, 0) ≤ 10 * 𝒟.R') (Y : LatticeSite) :
    ‖𝒟.torY m y (projTorus m Y) - 𝒟.torY m y (projTorus m p)‖ ≤
      if latDistNat p Y ≤ 40 * 𝒟.R' then latDistNat p Y * (Real.sqrt 𝒟.R' * 𝒟.pn) else 2 * 𝒟.jetRad := by
  split_ifs with h
  · have hcell : ∀ z : LatticeSite, latDistNat p z ≤ 40 * 𝒟.R' → 𝒟.torY m y (projTorus m z) = 𝒟.extBall y z :=
      fun z hz => by
        have h1 := latDistNat_triangle (0, 0) p z
        rw [latDistNat_symm (0, 0) p] at h1
        change 𝒟.extBall y (cellLift (projTorus m z)) = _
        rw [VacData.cellLift_proj (by omega)]
    rw [hcell Y h, hcell p (by rw [show latDistNat p p = 0 by unfold latDistNat; simp]; exact Nat.zero_le _)]
    refine vacu_path (N := 𝒟.ballRad) (fun e h1 h2 => ?_) p _ Y rfl (by unfold VacData.ballRad; omega)
    have h3 := hy.2 e h1 h2
    unfold VacData.extBall
    rw [dite_eq_left (show e.1 ∈ 𝒟.ball from h1), dite_eq_left (show latBondTip e ∈ 𝒟.ball from h2)]
    exact h3.le
  · have h1 := (vacu_torY_le y (projTorus m Y)).trans hy.1.le
    have h2 := (vacu_torY_le y (projTorus m p)).trans hy.1.le
    exact (norm_sub_le _ _).trans (by linarith)

end Field

/-! ### 4. Representatives -/

/-- Representatives of a fine site and of its block. -/
lemma vacu_lift {m L : ℕ} [NeZero m] [NeZero L] (x : TorusSite (m * L)) : ∃ x' p : LatticeSite,
    projTorus (m * L) x' = x ∧ projTorus m p = blockOfFine m L x ∧ blk L x' = p ∧
      latDistNat p (0, 0) = torusSiteDist m 0 (blockOfFine m L x) := by
  set p := cen (blockOfFine m L x) with hp
  set z := cen x with hz
  have h1 : projTorus (m * L) z = x := projTorus_cen x
  have h2 : projTorus m p = blockOfFine m L x := projTorus_cen _
  have h3 : projTorus m (blk L z) = projTorus m p := by rw [h2, ← h1, block_proj]
  have hk : ∀ a b : ℤ, ((a : ℤ) : ZMod m) = (b : ZMod m) → ∃ k : ℤ, b = a + m * k := fun a b hab => by
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b m).mp hab
    exact ⟨k, by linarith⟩
  obtain ⟨k₁, hk₁⟩ := hk _ _ (congrArg Prod.fst h3)
  obtain ⟨k₂, hk₂⟩ := hk _ _ (congrArg Prod.snd h3)
  refine ⟨latAdd z (latScale ((m * L : ℕ) : ℤ) (k₁, k₂)), p, ?_, h2, ?_, ?_⟩
  · rw [proj_period, h1]
  · rw [latScale_mul, blk_add]
    exact Prod.ext hk₁.symm hk₂.symm
  · rw [torusSiteDist_symm]
    unfold latDistNat torusSiteDist
    have e1 := zmodDist_zero_eq m (blockOfFine m L x).1
    have e2 := zmodDist_zero_eq m (blockOfFine m L x).2
    change (p.1 - 0).natAbs + (p.2 - 0).natAbs = zmodDist m (blockOfFine m L x).1 0 + zmodDist m (blockOfFine m L x).2 0
    rw [e1, e2, sub_zero, sub_zero]
    rfl

end PCMMassGap
