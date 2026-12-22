-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExpAngleGeo30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpAngleCmp30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpJetV30B
import Mathlib

/-!
# Section 3, the vacuum part: size of the predicted angles

* `vacu_full_mean`: with complete kernels the predicted angles near the anchor are at most a constant times
  `g √R' (log H')^P`. The spins are taken relative to the block of the site.
* `vacu_mean_diff`: the predictions with cut kernels and with complete kernels differ by `exp(-c R)`.
* `vacx_angle_proof`: near the anchor the predicted angles are small against the cutoffs `R t`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open Classical Filter

variable {M : PCMGroupRep} {σ : ℝ}

/-! ### 1. Complete kernels -/

/-- The difference of the angles against the weight of the letters. -/
lemma vacu_weight {τ K S p r : ℝ} {n : ℕ} {R' : ℕ} (hτ : 0 < τ) (hK : Real.exp (2 * τ) / τ ≤ K) (hK1 : 1 ≤ K) (hS : 1 ≤ S)
    (hp : 0 < p) (hr : r = (R' : ℝ) ^ 2 * p) (hfar : 2 * (R' : ℝ) ^ 2 ≤ Real.exp (τ * (40 * R' - 2))) :
    (if n ≤ 40 * R' then (n : ℝ) * (S * p) else 2 * r) ≤ K * (S * p) * Real.exp (τ * (n - 2)) := by
  have hSp : 0 < S * p := by positivity
  split_ifs with h
  · have h1 : (n : ℝ) ≤ K * Real.exp (τ * (n - 2)) := by
      have h2 : τ * n ≤ Real.exp (τ * n) := by linarith [Real.add_one_le_exp (τ * n)]
      have h3 : Real.exp (2 * τ) / τ * Real.exp (τ * (n - 2)) = Real.exp (τ * n) / τ := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
      calc (n : ℝ) ≤ Real.exp (τ * n) / τ := by rw [le_div_iff₀ hτ]; linarith
        _ = Real.exp (2 * τ) / τ * Real.exp (τ * (n - 2)) := h3.symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
    calc (n : ℝ) * (S * p) ≤ K * Real.exp (τ * (n - 2)) * (S * p) := mul_le_mul_of_nonneg_right h1 hSp.le
      _ = _ := by ring
  · have h1 : (40 * R' : ℝ) ≤ n := by exact_mod_cast (not_le.mp h).le
    have h2 : Real.exp (τ * (40 * R' - 2)) ≤ Real.exp (τ * (n - 2)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hτ.le)
    have h3 : 1 ≤ K * S := one_le_mul_of_one_le_of_one_le hK1 hS
    rw [hr]
    calc 2 * ((R' : ℝ) ^ 2 * p) = 2 * (R' : ℝ) ^ 2 * p := by ring
      _ ≤ Real.exp (τ * (n - 2)) * p := mul_le_mul_of_nonneg_right (hfar.trans h2) hp.le
      _ = 1 * (p * Real.exp (τ * (n - 2))) := by ring
      _ ≤ K * S * (p * Real.exp (τ * (n - 2))) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring

/-- **The predicted angles with complete kernels**, at one period. -/
theorem vacu_full_mean {𝒟 : VacData M σ} {m : ℕ} [NeZero m] (hT : IsLieFrame M 𝒟.T) (hL : 6 ≤ 𝒟.L) {τ Cu ru r Cg K : ℝ}
    {G : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) → Fin M.dim → ℝ} (hτ : 0 < τ)
    (hmu : ∀ (h : ℕ) (x : LatticeSite) (ζ : Leg M.dim → ℝ) (s : ℝ), 0 ≤ s → s ≤ 1 → (∀ l, |ζ l| ≤ ru) →
      (∀ l, |ζ l| ≤ s * lwt 𝒟.L τ x l) → ∀ a, |pMu M 𝒟.T 𝒟.fam 𝒟.spec h ζ x a| ≤ Cu * s)
    (hlog : ∀ u v : Fin M.dim → ℝ, ‖u‖ ≤ r → ‖v‖ ≤ r →
      expG M 𝒟.T u = expG M 𝒟.T (G (u, v)) * expG M 𝒟.T v ∧ ‖G (u, v)‖ ≤ Cg * ‖u - v‖)
    (hCg : 1 ≤ Cg) (hK : Real.exp (2 * τ) / τ ≤ K) (hK1 : 1 ≤ K) (hR' : 1 ≤ 𝒟.R') (hp : 0 < 𝒟.pn) (hg : 0 < 𝒟.g)
    (hrad : 𝒟.g * 𝒟.jetRad ≤ r) (hsm : Cg * (𝒟.g * (2 * 𝒟.jetRad)) ≤ ru)
    (hs1 : Cg * K * (Real.sqrt 𝒟.R' * (𝒟.g * 𝒟.pn)) ≤ 1)
    (hfar : 2 * (𝒟.R' : ℝ) ^ 2 ≤ Real.exp (τ * (40 * 𝒟.R' - 2))) (hm : 2 ^ 12 * (𝒟.R' + 1) ≤ m)
    {y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ} (hy : y ∈ 𝒟.jetDom) {x : TorusSite (m * 𝒟.L)}
    (hx : torusSiteDist m 0 (blockOfFine m 𝒟.L x) ≤ 10 * 𝒟.R') (a : Fin M.dim) :
    |𝒟.full.predMean m (𝒟.torV m y) x a| ≤ Cu * (Cg * K * (Real.sqrt 𝒟.R' * (𝒟.g * 𝒟.pn))) := by
  obtain ⟨x', p, h1, h2, h3, h4⟩ := vacu_lift x
  set Y₀ := blockOfFine m 𝒟.L x with hY₀
  have hCg0 : 0 < Cg := by linarith
  have hL0 : (0 : ℝ) < 𝒟.L := Nat.cast_pos.mpr (NeZero.pos 𝒟.L)
  have hsq1 : 1 ≤ Real.sqrt 𝒟.R' := Real.one_le_sqrt.mpr (by exact_mod_cast hR')
  let u : TorusSite m → Fin M.dim → ℝ := fun Y => 𝒟.g • 𝒟.torY m y Y
  have hu : ∀ Y, ‖u Y‖ ≤ r := fun Y => by
    change ‖𝒟.g • 𝒟.torY m y Y‖ ≤ r
    rw [norm_smul, Real.norm_of_nonneg hg.le]
    exact (mul_le_mul_of_nonneg_left ((vacu_torY_le y Y).trans hy.1.le) hg.le).trans hrad
  have huV : ∀ Y, 𝒟.torV m y Y = expG M 𝒟.T (u Y) := fun Y => rfl
  have hud : ∀ Y, ‖u Y - u Y₀‖ = 𝒟.g * ‖𝒟.torY m y Y - 𝒟.torY m y Y₀‖ := fun Y => by
    change ‖𝒟.g • 𝒟.torY m y Y - 𝒟.g • 𝒟.torY m y Y₀‖ = _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hg.le]
  -- the spins relative to the block of `x`
  let y' : TorusSite m → Fin M.dim → ℝ := fun Y => G (u Y, u Y₀)
  have hV : twoS 1 (𝒟.torV m y Y₀)⁻¹ (𝒟.torV m y) = cfgOf 𝒟.T y' := by
    funext Y
    change 1 * 𝒟.torV m y Y * (𝒟.torV m y Y₀)⁻¹ = expG M 𝒟.T (G (u Y, u Y₀))
    rw [one_mul, huV Y, huV Y₀, (hlog (u Y) (u Y₀) (hu Y) (hu Y₀)).1, mul_inv_cancel_right]
  have hTf : IsLieFrame M 𝒟.full.T := hT
  have hpm : 𝒟.full.predMean m (𝒟.torV m y) x = 𝒟.full.predMean m (cfgOf 𝒟.T y') x := by
    have e1 := predMean_two 𝒟.full m 1 (𝒟.torV m y Y₀)⁻¹ (𝒟.torV m y) hTf x
    rw [adAct_one _ hTf, hV] at e1
    exact e1.symm
  have hpl : 𝒟.full.predMean m (cfgOf 𝒟.T y') x a =
      pMu M 𝒟.T 𝒟.fam 𝒟.spec 𝒟.h (perF (L := 𝒟.L) y' fun _ _ => 0) x' a := by
    rw [← h1]
    exact predMean_eq 𝒟.h 𝒟.lists m hT y' (fun _ _ => 0) hL x' a
  rw [hpm, hpl]
  -- the size of the relative angles
  set s : ℝ := Cg * K * (Real.sqrt 𝒟.R' * (𝒟.g * 𝒟.pn)) with hs
  have hs0 : 0 ≤ s := by positivity
  have hY' : ∀ Y, ‖y' Y‖ ≤ Cg * (𝒟.g * ‖𝒟.torY m y Y - 𝒟.torY m y Y₀‖) := fun Y => by
    rw [← hud Y]; exact (hlog (u Y) (u Y₀) (hu Y) (hu Y₀)).2
  have hru : 0 ≤ ru := le_trans (by
    have h5 : 0 ≤ 𝒟.jetRad := (norm_nonneg y).trans hy.1.le
    positivity) hsm
  refine hmu 𝒟.h x' _ s hs0 hs1 (fun l => ?_) (fun l => ?_) a
  · rcases l with ⟨Y, b⟩ | q
    · refine ((norm_le_pi_norm (y' (projTorus m Y)) b).trans (hY' _)).trans (le_trans ?_ hsm)
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hg.le) hCg0.le
      have h5 := (vacu_torY_le y (projTorus m Y)).trans hy.1.le
      have h6 := (vacu_torY_le y Y₀).trans hy.1.le
      exact (norm_sub_le _ _).trans (by linarith)
    · change |(0 : ℝ)| ≤ ru
      rwa [abs_zero]
  · rcases l with ⟨Y, b⟩ | q
    · have h5 := vacu_torY_diff hy hm (p := p) (by rw [h4]; exact hx) Y
      rw [h2] at h5
      have h6 := h5.trans (vacu_weight (n := latDistNat p Y) hτ hK hK1 hsq1 hp rfl hfar)
      have h7 : Real.exp (τ * ((latDistNat p Y : ℝ) - 2)) ≤ lwt 𝒟.L τ x' (Sum.inl (Y, b) : Leg M.dim) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hτ.le)
        change (latDistNat p Y : ℝ) - 2 ≤ latDist x' (latScale 𝒟.L Y) / 𝒟.L
        rw [le_div_iff₀ hL0]
        have e1 := latDist_scale_oc 𝒟.L p Y
        have e2 := latDist_triangle_oc (latScale 𝒟.L p) x' (latScale 𝒟.L Y)
        have e3 := latDist_blk_le (L := 𝒟.L) x'
        rw [h3, latDist_symm_oc] at e3
        rw [exa_latDist_nat p Y] at e1
        nlinarith
      refine ((norm_le_pi_norm (y' (projTorus m Y)) b).trans (hY' _)).trans ?_
      calc Cg * (𝒟.g * ‖𝒟.torY m y (projTorus m Y) - 𝒟.torY m y Y₀‖)
          ≤ Cg * (𝒟.g * (K * (Real.sqrt 𝒟.R' * 𝒟.pn) * Real.exp (τ * ((latDistNat p Y : ℝ) - 2)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 hg.le) hCg0.le
        _ = s * Real.exp (τ * ((latDistNat p Y : ℝ) - 2)) := by rw [hs]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h7 hs0
    · change |(0 : ℝ)| ≤ _
      rw [abs_zero]
      exact mul_nonneg hs0 (lwt_pos 𝒟.L τ x' _).le

/-! ### 2. Cut kernels against complete kernels -/

open scoped Matrix.Norms.Operator in
/-- **The predictions with cut kernels and with complete kernels.** -/
theorem vacu_mean_diff {fr : VacFrame M} {τ : ℝ} (H : TorCtx M fr.T fr.L fr.fam fr.spec τ) :
    ∃ E c R₀ : ℝ, 1 ≤ E ∧ 0 < c ∧ ∀ (Cadm P H' : ℝ) (h : ℕ) (b : ℝ) (lists lists' : CanonLists M σ) (al ka : ℝ),
      R₀ ≤ (fr.data Cadm P H' h b lists lists' al ka).R → ∀ (m : ℕ) [NeZero m] (V : TorusConfig M m)
        (x : TorusSite (m * (fr.data Cadm P H' h b lists lists' al ka).L)) (a : Fin M.dim),
        |(fr.data Cadm P H' h b lists lists' al ka).model.predMean m V x a -
          (fr.data Cadm P H' h b lists lists' al ka).full.predMean m V x a| ≤
            (E * ((fr.data Cadm P H' h b lists lists' al ka).R : ℝ) ^ 2) ^ 19 *
              Real.exp (-(c * (fr.data Cadm P H' h b lists lists' al ka).R)) := by
  have hL6 := H.six
  have hL0 : (0 : ℝ) < fr.L := Nat.cast_pos.mpr (NeZero.pos fr.L)
  have hmop := fr.fam.hm_op
  obtain ⟨Ec, cc, rc, hEc, hcc, hcov⟩ := vacu_cov_row hL6 fr.fam H.hhist H.τ_pos H.tor
  obtain ⟨Cr, hCr, hrho⟩ := vacu_rho_bound M
  obtain ⟨Cf, hCf, hfrob⟩ := vacu_frob_bound M.repDim
  have hop := (opC_pos fr.fam).le
  set Cn : ℝ := ∑ i, ‖(fr.T i : EMat M.repDim)‖ with hCn
  have hCn0 : 0 ≤ Cn := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set C1 : ℝ := ‖(1 : EMat M.repDim)‖ with hC1
  have hC10 : 0 ≤ C1 := norm_nonneg _
  have hdim : (0 : ℝ) ≤ M.dim := Nat.cast_nonneg _
  set E : ℝ := 2 + (opC fr.fam + 1) + Cr + C1 + Cf + Cn + M.dim + Ec with hE
  set c : ℝ := min cc (fr.fam.m_op / (2000 * fr.L)) with hc
  have hc0 : 0 < c := lt_min hcc (by positivity)
  refine ⟨E, c, max rc 2000, by linarith, hc0, fun Cadm P H' h b lists lists' al ka => ?_⟩
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka with h𝒟
  intro hR m _ V x i
  have hR1 : rc ≤ 𝒟.R := (le_max_left _ _).trans hR
  have hR2 : (2000 : ℝ) ≤ 𝒟.R := (le_max_right _ _).trans hR
  have hR2' : 2000 ≤ 𝒟.R := by exact_mod_cast hR2
  have hRsq : (1 : ℝ) ≤ (𝒟.R : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  have hE1 : 1 ≤ E := by linarith
  have hEa : E ≤ E * (𝒟.R : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith) hRsq
  have hcR : ∀ c' : ℝ, c ≤ c' → c * (𝒟.R : ℝ) ≤ c' * 𝒟.R := fun c' h1 => mul_le_mul_of_nonneg_right h1 (by linarith)
  set a : ℝ := E * (𝒟.R : ℝ) ^ 2 with ha
  have hbase : 𝒟.VacuCmp m (Real.exp (c * 𝒟.R)) a :=
    { A_pos := Real.exp_pos _
      two_le := by linarith
      six_le := hL6
      op_le := by change opC fr.fam + 1 ≤ a; linarith
      tail := by
        unfold cutTail
        rw [← Real.exp_add]
        refine Real.exp_le_one_iff.mpr ?_
        have h1 := hcR _ (min_le_right _ _ : c ≤ fr.fam.m_op / (2000 * fr.L))
        have h2 : (𝒟.R : ℝ) ≤ 2000 * (kernelRange 𝒟.R : ℝ) := by
          have h3 : 𝒟.R ≤ 2000 * kernelRange 𝒟.R := by unfold kernelRange; omega
          exact_mod_cast h3
        have h4 : fr.fam.m_op / (2000 * fr.L) * (𝒟.R : ℝ) ≤ fr.fam.m_op * ((kernelRange 𝒟.R : ℝ) / fr.L) := by
          calc fr.fam.m_op / (2000 * fr.L) * (𝒟.R : ℝ) ≤ fr.fam.m_op / (2000 * fr.L) * (2000 * (kernelRange 𝒟.R : ℝ)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = _ := by field_simp
        change c * (𝒟.R : ℝ) + -(fr.fam.m_op * ((kernelRange 𝒟.R : ℝ) / fr.L)) ≤ 0
        linarith
      cov := fun x => by
        have h1 := hcov h m 𝒟.R hR1 (by omega) (Real.exp (c * 𝒟.R)) (Real.exp_pos _)
          (Real.exp_le_exp.mpr (hcR _ (min_le_left _ _))) x
        have e1 : 𝒟.model.cov m x = windowCov fr.fam h m 𝒟.R x := by
          funext y
          change (if hm : m = 0 then 0 else _) = _
          rw [dite_eq_right (NeZero.ne m)]; rfl
        have e2 : 𝒟.full.cov m x = torusC fr.fam h m x := by
          funext y
          change (if hm : m = 0 then 0 else _) = _
          rw [dite_eq_right (NeZero.ne m)]; rfl
        rw [e1, e2]
        have h2 : Ec * (𝒟.R : ℝ) ^ 2 ≤ a := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        exact ⟨h1.left.trans h2, h1.right.trans h2, h1.dist.trans h2⟩
      rho := fun g => (hrho g).trans (by linarith)
      one := by change C1 ≤ a; linarith
      frob := fun X Y => (hfrob X Y).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      frame := fun i => by
        have h1 := Finset.single_le_sum (f := fun i => ‖(fr.T i : EMat M.repDim)‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ i)
        change ‖(fr.T i : EMat M.repDim)‖ ≤ a
        linarith
      dim := by linarith }
  have h1 := (hbase.mean V x).dist
  have h2 : |𝒟.model.predMean m V x i - 𝒟.full.predMean m V x i| ≤ ‖𝒟.model.predMean m V x - 𝒟.full.predMean m V x‖ :=
    norm_le_pi_norm (𝒟.model.predMean m V x - 𝒟.full.predMean m V x) i
  refine h2.trans ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h1

/-! ### 3. The regime -/

/-- **Size of the predicted angles.** On `jetDom` and near the anchor they are small against the cutoffs. -/
theorem vacx_angle_proof (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    CoefRegime M hM T K d0 σ fun 𝒟 _ => ∃ m₁ : ℕ, ∀ (m : ℕ) [NeZero m], m₁ ≤ m → ∀ y ∈ 𝒟.jetDom, ∀ O ∈ 𝒟.nearTor m,
      ∀ x ∈ 𝒟.regTor m O, ∀ a, |𝒟.model.predMean m (𝒟.torV m y) x a| ≤ 𝒟.R * 𝒟.t / (2 * (M.dim + 1)) := by
  refine ⟨0, fun fr hfr β hβ τ B r H hB hr hr1 hτσ => ⟨0, fun Cadm P hP => ?_⟩⟩
  have hτ := H.τ_pos
  obtain ⟨Cu, ru, hCu, hru, hru1, hmu⟩ := vacu_mu H.toStepCtx
  obtain ⟨G, rg, Cg, hrg, hCg, hlog⟩ := vacu_log H.frame
  obtain ⟨E, c, R₀, hE, hc, hdiff⟩ := vacu_mean_diff (σ := σ) H
  set K₁ : ℝ := 1 + Real.exp (2 * τ) / τ with hK₁
  have hK0 : 0 ≤ Real.exp (2 * τ) / τ := by positivity
  have hK1 : 1 ≤ K₁ := le_add_of_nonneg_right hK0
  set κ : ℝ := min rg ru with hκ
  have hκ0 : 0 < κ := lt_min hrg hru
  have hκ1 : κ ≤ 1 := (min_le_right _ _).trans hru1
  set N : ℝ := 4 * (M.dim + 1) with hN₀
  have hNpos : 0 < N := by positivity
  set X : ℝ := 2 * N * (Cu * (Cg * K₁)) with hX
  have hX0 : 0 ≤ X := by positivity
  have hshift : Tendsto (fun H' : ℝ => H' + blockGamma M fr.L) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have e1 := hshift.eventually (eventually_polylog_mul_le (4 * (Cg * K₁) / κ) 2 P (show (-(1 / 2 : ℝ)) < 0 by norm_num))
  have e2 := hshift.eventually (vacq_exp_small hc 1)
  have e3 := hshift.eventually (eventually_polylog_mul_le (N * E ^ 19) 38 P (show (-(1 : ℝ)) < -(1 / 2 : ℝ) by norm_num))
  filter_upwards [nums_of_frame (σ := σ) hfr hβ Cadm hP, e1, e2, e3, eventually_le_levelRad (max (X ^ 2) (12 / τ ^ 3)),
    eventually_le_levelRad R₀] with H' hnum e1 e2 e3 e4 e5 h b lists lists' al ka hD V hV
  have hN := hnum h b lists lists' al ka hD
  have hdiff' := hdiff Cadm P H' h b lists lists' al ka
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka with h𝒟
  have hS : 𝒟.VacuSc := vacu_sc hN hD.b_low hD.b_up hP
  have hH0 : 0 < 𝒟.H := by linarith [hS.H_one]
  have ht := hS.t_pos
  have hg := hS.g_pos
  have hR'1 : (1 : ℝ) ≤ 𝒟.R' := by exact_mod_cast hN.one_le_R'
  have hRR : (𝒟.R' : ℝ) ≤ 𝒟.R := by exact_mod_cast hN.R'_le
  have hR1 : (1 : ℝ) ≤ 𝒟.R := hR'1.trans hRR
  have hR2 : (𝒟.R : ℝ) ≤ (𝒟.R : ℝ) ^ 2 := le_self_pow₀ hR1 (by norm_num)
  have hCK : 1 ≤ Cg * K₁ := one_le_mul_of_one_le_of_one_le hCg hK1
  set q := Real.log 𝒟.H ^ 𝒟.P with hq
  have hq1 : 1 ≤ q := hS.q_one
  set v : ℝ := 𝒟.H ^ (-(1 / 2 : ℝ)) with hv
  have hv0 : 0 < v := Real.rpow_pos_of_pos hH0 _
  have hvt : v ≤ 𝒟.t := by rw [hS.t_eq]; exact le_mul_of_one_le_right hv0.le hq1
  -- the small number
  have hsmall : 4 * (Cg * K₁) * (𝒟.R : ℝ) ^ 2 * 𝒟.t ≤ κ := by
    have h1 : 4 * (Cg * K₁) / κ * ((𝒟.R : ℝ) ^ 2 * q ^ 2) * v ≤ 1 := by
      have h2 := e1
      rw [Real.rpow_zero] at h2
      exact h2
    have h2 : q ≤ q ^ 2 := le_self_pow₀ hq1 (by norm_num)
    have h4 : 0 ≤ 4 * (Cg * K₁) * (𝒟.R : ℝ) ^ 2 * v := by positivity
    calc _ = 4 * (Cg * K₁) * (𝒟.R : ℝ) ^ 2 * v * q := by rw [hS.t_eq]; ring
      _ ≤ 4 * (Cg * K₁) * (𝒟.R : ℝ) ^ 2 * v * q ^ 2 := mul_le_mul_of_nonneg_left h2 h4
      _ = κ * (4 * (Cg * K₁) / κ * ((𝒟.R : ℝ) ^ 2 * q ^ 2) * v) := by field_simp
      _ ≤ κ := mul_le_of_le_one_right hκ0.le h1
  have hRt0 : 0 ≤ (𝒟.R : ℝ) ^ 2 * 𝒟.t := by positivity
  have hrad : 𝒟.g * 𝒟.jetRad ≤ 2 * ((𝒟.R : ℝ) ^ 2 * 𝒟.t) := by
    unfold VacData.jetRad
    calc 𝒟.g * ((𝒟.R' : ℝ) ^ 2 * 𝒟.pn) = (𝒟.R' : ℝ) ^ 2 * (𝒟.g * 𝒟.pn) := by ring
      _ ≤ (𝒟.R : ℝ) ^ 2 * (2 * 𝒟.t) := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hRR 2) hS.gpn
          (mul_nonneg hg.le hN.pn_pos.le) (by positivity)
      _ = _ := by ring
  have hsqR : Real.sqrt 𝒟.R' ≤ 𝒟.R := (Real.sqrt_le_iff.mpr ⟨by linarith, le_self_pow₀ hR'1 (by norm_num)⟩).trans hRR
  have hsq0 : 0 ≤ Real.sqrt 𝒟.R' := Real.sqrt_nonneg _
  have n1 : 𝒟.g * 𝒟.jetRad ≤ rg := by
    refine hrad.trans (le_trans ?_ (hsmall.trans (min_le_left _ _)))
    nlinarith
  have n2 : Cg * (𝒟.g * (2 * 𝒟.jetRad)) ≤ ru := by
    refine le_trans ?_ (hsmall.trans (min_le_right _ _))
    have h1 : Cg ≤ Cg * K₁ := le_mul_of_one_le_right (by linarith) hK1
    calc Cg * (𝒟.g * (2 * 𝒟.jetRad)) = 2 * Cg * (𝒟.g * 𝒟.jetRad) := by ring
      _ ≤ 2 * (Cg * K₁) * (2 * ((𝒟.R : ℝ) ^ 2 * 𝒟.t)) := mul_le_mul (by linarith) hrad
          (mul_nonneg hg.le (by have := hN.pn_pos; unfold VacData.jetRad; positivity)) (by positivity)
      _ = _ := by ring
  have hsg : Real.sqrt 𝒟.R' * (𝒟.g * 𝒟.pn) ≤ Real.sqrt 𝒟.R' * (2 * 𝒟.t) := mul_le_mul_of_nonneg_left hS.gpn hsq0
  have n3 : Cg * K₁ * (Real.sqrt 𝒟.R' * (𝒟.g * 𝒟.pn)) ≤ 1 := by
    refine le_trans ?_ (hsmall.trans hκ1)
    calc Cg * K₁ * (Real.sqrt 𝒟.R' * (𝒟.g * 𝒟.pn)) ≤ Cg * K₁ * (Real.sqrt 𝒟.R' * (2 * 𝒟.t)) :=
          mul_le_mul_of_nonneg_left hsg (by linarith)
      _ ≤ Cg * K₁ * ((𝒟.R : ℝ) ^ 2 * (4 * 𝒟.t)) := mul_le_mul_of_nonneg_left
          (mul_le_mul (hsqR.trans hR2) (by linarith) (by positivity) (by positivity)) (by linarith)
      _ = _ := by ring
  have hR'big : max (X ^ 2) (12 / τ ^ 3) ≤ 𝒟.R' := e4
  have n4 : 2 * (𝒟.R' : ℝ) ^ 2 ≤ Real.exp (τ * (40 * 𝒟.R' - 2)) := by
    have h1 : 12 ≤ 𝒟.R' * τ ^ 3 := (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hR'big)
    have h2 : (τ * 𝒟.R') ^ 3 / (3 : ℕ).factorial ≤ Real.exp (τ * 𝒟.R') := Real.pow_div_factorial_le_exp _ (by positivity) 3
    have h3 : Real.exp (τ * 𝒟.R') ≤ Real.exp (τ * (40 * 𝒟.R' - 2)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hτ.le)
    refine le_trans ?_ (h2.trans h3)
    have h4 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h4, le_div_iff₀ (by norm_num)]
    calc 2 * (𝒟.R' : ℝ) ^ 2 * 6 = 12 * (𝒟.R' : ℝ) ^ 2 := by ring
      _ ≤ 𝒟.R' * τ ^ 3 * (𝒟.R' : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  -- the two parts of the bound
  have b1 : Cu * (Cg * K₁ * (Real.sqrt 𝒟.R' * (𝒟.g * 𝒟.pn))) ≤ 𝒟.R * 𝒟.t / N := by
    have h1 : X ≤ Real.sqrt 𝒟.R' := Real.le_sqrt_of_sq_le ((le_max_left _ _).trans hR'big)
    have h2 : X * Real.sqrt 𝒟.R' ≤ 𝒟.R := by
      calc X * Real.sqrt 𝒟.R' ≤ Real.sqrt 𝒟.R' * Real.sqrt 𝒟.R' := mul_le_mul_of_nonneg_right h1 hsq0
        _ = 𝒟.R' := Real.mul_self_sqrt (by linarith)
        _ ≤ _ := hRR
    rw [le_div_iff₀ hNpos]
    have h3 : 0 ≤ Cu * (Cg * K₁) := by positivity
    calc _ = Cu * (Cg * K₁) * N * (Real.sqrt 𝒟.R' * (𝒟.g * 𝒟.pn)) := by ring
      _ ≤ Cu * (Cg * K₁) * N * (Real.sqrt 𝒟.R' * (2 * 𝒟.t)) := mul_le_mul_of_nonneg_left hsg (by positivity)
      _ = X * Real.sqrt 𝒟.R' * 𝒟.t := by rw [hX]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 ht.le
  have b2 : (E * (𝒟.R : ℝ) ^ 2) ^ 19 * Real.exp (-(c * 𝒟.R)) ≤ 𝒟.R * 𝒟.t / N := by
    have h1 : N * E ^ 19 * ((𝒟.R : ℝ) ^ 38 * q ^ 38) * 𝒟.H ^ (-(1 : ℝ)) ≤ v := e3
    have h2 : Real.exp (-(c * 𝒟.R)) ≤ 𝒟.H ^ (-(1 : ℝ)) := e2
    have hE0 : 0 < E := by linarith
    have hu0 : 0 < 𝒟.H ^ (-(1 : ℝ)) := Real.rpow_pos_of_pos hH0 _
    rw [le_div_iff₀ hNpos]
    calc _ = N * E ^ 19 * (𝒟.R : ℝ) ^ 38 * 1 * Real.exp (-(c * 𝒟.R)) := by ring
      _ ≤ N * E ^ 19 * (𝒟.R : ℝ) ^ 38 * q ^ 38 * 𝒟.H ^ (-(1 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (one_le_pow₀ hq1) (by positivity)) h2 (Real.exp_pos _).le (by positivity)
      _ = N * E ^ 19 * ((𝒟.R : ℝ) ^ 38 * q ^ 38) * 𝒟.H ^ (-(1 : ℝ)) := by ring
      _ ≤ v := h1
      _ ≤ 1 * 𝒟.t := by rw [one_mul]; exact hvt
      _ ≤ _ := mul_le_mul_of_nonneg_right hR1 ht.le
  refine ⟨2 ^ 12 * (𝒟.R' + 1), fun m _ hm y hy O hO x hx a => ?_⟩
  -- the block of `x` is near the origin
  have hx0 : torusSiteDist m 0 (blockOfFine m 𝒟.L x) ≤ 10 * 𝒟.R' := by
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hO
    have h1 : latDistNat (0, 0) o ≤ 8 * 𝒟.R' := by
      have h2 := (mem_latticeBall_iff _ _).mp ho
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h2
      unfold latDistNat
      dsimp only
      omega
    have h2 : torusSiteDist m (projTorus m (0, 0)) (projTorus m o) ≤ latDistNat (0, 0) o := exa_dist_le_lat _ _
    have h3 : projTorus m (0, 0) = 0 := by unfold projTorus; ext <;> simp
    rw [h3] at h2
    have h4 : torusSiteDist m (projTorus m o) (blockOfFine m 𝒟.L x) ≤ 𝒟.R' := (Finset.mem_filter.mp hx).2
    have h5 := torusSiteDist_triangle m 0 (projTorus m o) (blockOfFine m 𝒟.L x)
    omega
  have h1 := vacu_full_mean (𝒟 := 𝒟) (m := m) H.frame H.six hτ hmu hlog hCg (le_add_of_nonneg_left zero_le_one) hK1
    hN.one_le_R' hN.pn_pos hg n1 n2 n3 n4 hm hy hx0 a
  have h2 := hdiff' (e5.trans hRR) m (𝒟.torV m y) x a
  have h3 : 𝒟.model.predMean m (𝒟.torV m y) x a = (𝒟.model.predMean m (𝒟.torV m y) x a -
      𝒟.full.predMean m (𝒟.torV m y) x a) + 𝒟.full.predMean m (𝒟.torV m y) x a := by ring
  rw [h3]
  refine ((abs_add_le _ _).trans (add_le_add (h2.trans b2) (h1.trans b1))).trans (le_of_eq ?_)
  rw [hN₀]
  field_simp
  ring

end PCMMassGap
