-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitNewDef30B
import Mathlib

/-!
# Section 3, the canonical orbit: the lists of the next depth are invariant

`v1.tex` lines 1190-1225. The functionals of the new lists are homogeneous polynomials of the coarse field with exponential decay
(`nid_R`) and they are invariant (`LstInv`). The rate falls by a factor of a little more than `7` each time a list enters a Taylor
coefficient: `1000 σ`, `142 σ`, `20 σ`.

* `nid_reps`: the seven functionals are polynomials with a rate larger than `σ`.
* `nid_invs`: they are invariant.
* `nxt_inv_proof`: the new lists are invariant.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Homogeneous polynomials with a rate -/

section Rep

variable {d : ℕ} {ρ ρ' : ℝ} {n : ℕ} {P Q : (CLeg d → ℝ) → ℝ}

/-- The functional is a homogeneous polynomial of degree `n` with decay rate `ρ`. -/
def nid_R (ρ : ℝ) (n : ℕ) (P : (CLeg d → ℝ) → ℝ) : Prop :=
  ∃ (B : ℝ) (P' : (CLeg d → ℝ) → ℝ), LstRep {n} 0 ρ B P P'

lemma nid_sing (hn : n ≤ 6) : ∀ k ∈ ({n} : Finset ℕ), k ≤ 6 := fun k hk => by
  rw [Finset.mem_singleton.mp hk]; exact hn

lemma nid_R_mono (h : nid_R ρ n P) (hρ : ρ' ≤ ρ) : nid_R ρ' n P := by
  obtain ⟨B, P', h⟩ := h
  exact ⟨B, P', lst_rep_mono le_rfl h (Finset.Subset.refl _) hρ le_rfl⟩

lemma nid_R_add (hρ : 0 ≤ ρ) (hn : n ≤ 6) (h : nid_R ρ n P) (h' : nid_R ρ n Q) : nid_R ρ n fun Y => P Y + Q Y := by
  obtain ⟨B, P', h⟩ := h
  obtain ⟨B', Q', h'⟩ := h'
  have h1 := lst_rep_add le_rfl hρ (nid_sing hn) (nid_sing hn) h h'
  rw [Finset.union_self] at h1
  exact ⟨_, _, h1⟩

lemma nid_R_sub (hρ : 0 ≤ ρ) (hn : n ≤ 6) (h : nid_R ρ n P) (h' : nid_R ρ n Q) : nid_R ρ n fun Y => P Y - Q Y := by
  obtain ⟨B, P', h⟩ := h
  obtain ⟨B', Q', h'⟩ := h'
  have h1 := lst_rep_sub le_rfl hρ (nid_sing hn) (nid_sing hn) h h'
  rw [Finset.union_self] at h1
  exact ⟨_, _, h1⟩

lemma nid_R_smul (hρ : 0 ≤ ρ) (hn : n ≤ 6) (h : nid_R ρ n P) (c : ℝ) : nid_R ρ n fun Y => c * P Y := by
  obtain ⟨B, P', h⟩ := h
  exact ⟨_, _, lst_rep_smul le_rfl hρ (nid_sing hn) h c c le_rfl⟩

/-- Taylor coefficients of a function with a uniform expansion. -/
lemma nid_R_of_UT {X : Type} {A : X → ℝ} {hA : ∀ x, 0 ≤ A x} {hρ : 0 ≤ ρ} {F : X → (CLeg d → ℝ) → RPair}
    (h : UT (cfr d A hA hρ) 6 F) {x : X} (hx : A x = 0) {G : (CLeg d → ℝ) → ℝ} (hG : HasT G)
    (hFG : ∀ Y, (F x Y).1 = G Y) {j : ℕ} (hj : j ≤ 6) : nid_R ρ j (tc G j) := by
  obtain ⟨B, r, hB, hr, hr1, h1⟩ := h
  obtain ⟨P, hP⟩ := h1 x
  have hN := hP.norm j hj
  refine ⟨B, fun Y => ((P j).ev Y).2, P j, ?_, fun i _ => Finset.mem_singleton.mpr (hP.homog j i), fun Y hY => ?_⟩
  · have h2 : (cfr d A hA hρ).A x = 0 := hx
    rw [h2] at hN
    exact hN
  · exact Prod.ext (tc_eq hP (fun y => one_le_cwt hρ y) hr hr1 (LinearMap.fst ℝ ℝ ℝ) abs_fst_le hG hFG hY.1 hj) rfl

end Rep

/-! ### 2. Lists inside a Taylor coefficient -/

section Lists

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {σ ρ ρ' : ℝ} {n m j : ℕ}
  {P K : (CLeg M.dim → ℝ) → ℝ}

/-- Taylor coefficients of the value of a color list. -/
lemma nid_R_color (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (hσρ : σ < ρ) (hρ' : 0 ≤ ρ') (h7 : 7 * ρ' < ρ) (hm : m ≤ 6)
    (h : nid_R ρ m P) (n : ℕ) (hj : j ≤ 6) : nid_R ρ' j (tc (nxtC T (lst_color M n σ P)) j) := by
  obtain ⟨B, P', h⟩ := h
  have hD := nid_sing hm
  have h0 : 0 ≤ 7 * ρ' := by positivity
  have hb := lst_bd_of_rep h0 h7 hD le_rfl h n
  have hc := lst_color_coeff hσ hσρ hD le_rfl h n
  refine nid_R_of_UT (uListC (T := T) (σ := σ) (β := lst_C (7 * ρ') ρ * B) (ρ₁ := 7 * ρ') hT hρ' le_rfl n)
    (x := ⟨0, le_rfl, lst_color M n σ P, lst_color M n σ P, fun S => ?_⟩) rfl
    (hasT_color hT hσ (lst_color M n σ P)) (fun Y => rfl) hj
  refine (Finset.sum_le_sum fun p _ => ?_).trans (hb.sum_let S)
  rw [hc, pairNorm_diag]
  have hr := rLen_nonneg p.2
  refine mul_le_mul ((norm_fst_le (lst_coef P (lst_let p), lst_coef P' (lst_let p))).trans (norm_le_pairNorm le_rfl _))
    ?_ (Real.exp_pos _).le (pairNorm_nonneg le_rfl _)
  rw [pathParam_eq]
  unfold pathWeight
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) h0)).trans
    (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ (by linarith)))

/-- The weight of a packet in the expansion is at most twice the weight of the norm. -/
lemma nid_qw_le (p : LatticeSite × LatticeSite) :
    (1 + |dotP p|) * Real.exp (ρ * (pLen p + 1)) ≤ 2 * quadPacketWeight ρ p := by
  have h1 : pLen p = latDist 0 p.1 + latDist 0 p.2 := by unfold pLen; rw [latDist_symm_oc p.1, latDist_symm_oc p.2]
  have h2 : |dotP p| ≤ (2 + (latDist 0 p.1 + latDist 0 p.2)) ^ 2 := lst_abs_dot_le p
  have hs : 0 ≤ latDist 0 p.1 + latDist 0 p.2 := add_nonneg (latDist_nonneg_oc _ _) (latDist_nonneg_oc _ _)
  rw [lst_qpw_eq, h1]
  set s := latDist 0 p.1 + latDist 0 p.2 with hsdef
  have h3 : 0 ≤ |lst_dot p| * pathWeight ρ 3 := mul_nonneg (abs_nonneg _) (pathWeight_pos (by norm_num)).le
  have h4 : pathWeight ρ (1 + s) = Real.exp (ρ * (s + 1)) * (2 + s) ^ 2 := by
    unfold pathWeight; rw [add_comm 1 s]; ring
  have h5 : (1 : ℝ) ≤ (2 + s) ^ 2 := one_le_pow₀ (by linarith)
  have h6 := mul_le_mul_of_nonneg_right (add_le_add h5 h2) (Real.exp_pos (ρ * (s + 1))).le
  rw [h4]
  linarith

/-- Taylor coefficients of the value of a list of packets. -/
lemma nid_R_pack (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (hσρ : σ < ρ) (hρ' : 0 ≤ ρ') (h7 : 7 * ρ' < ρ) (hm : m ≤ 6)
    (h : nid_R ρ m P) (hn : n ≤ 6) (hK : nid_R ρ n K) (hj : j ≤ 6) :
    nid_R ρ' j (tc (nxtQ T (lst_pack M σ K P)) j) := by
  obtain ⟨B, P', h⟩ := h
  obtain ⟨B', K', hK⟩ := hK
  have hD := nid_sing hm
  have hD' := nid_sing hn
  have h0 : 0 ≤ 7 * ρ' := by positivity
  have hb := lst_br_of_rep h0 h7 hD le_rfl h
  have hb' := lst_br_of_rep h0 h7 hD' le_rfl hK
  have hc := lst_pack_coeff ((lst_br_of_rep hσ hσρ hD le_rfl h).summable le_rfl).1
    ((lst_br_of_rep hσ hσρ hD' le_rfl hK).summable le_rfl).1
  refine nid_R_of_UT (uQuadC (T := T) (σ := σ) (β := 2 * (lst_Cq (7 * ρ') ρ * B) +
      2 * |lst_aff M P| * (lst_Cq (7 * ρ') ρ * B')) (ρ₁ := 7 * ρ') hT hρ' le_rfl)
    (x := ⟨0, le_rfl, lst_pack M σ K P, lst_pack M σ K P, fun S => ?_⟩) rfl
    (hasT_quad hT hσ (lst_pack M σ K P)) (fun Y => rfl) hj
  have hfst : ∀ x y : ℝ, |x| ≤ pairNorm 0 (x, y) := fun x y =>
    (norm_fst_le ((x, y) : RPair)).trans (norm_le_pairNorm le_rfl _)
  have h1 : ∀ p ∈ S, pairNorm 0 ((lst_pack M σ K P).coeff p, (lst_pack M σ K P).coeff p) *
      ((1 + |dotP p|) * Real.exp (7 * ρ' * (pLen p + 1))) ≤
        2 * (pairNorm 0 (lst_raw M P p, lst_raw M P' p) * quadPacketWeight (7 * ρ') p) +
          2 * |lst_aff M P| * (pairNorm 0 (lst_raw M K p, lst_raw M K' p) * quadPacketWeight (7 * ρ') p) := fun p _ => by
    rw [hc, pairNorm_diag]
    have hw := (quadPacketWeight_pos (7 * ρ') p).le
    have h2 : |lst_raw M P p - lst_aff M P * lst_raw M K p| ≤
        pairNorm 0 (lst_raw M P p, lst_raw M P' p) + |lst_aff M P| * pairNorm 0 (lst_raw M K p, lst_raw M K' p) := by
      refine (abs_sub _ _).trans (add_le_add (hfst _ _) ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hfst _ _) (abs_nonneg _)
    calc _ ≤ (pairNorm 0 (lst_raw M P p, lst_raw M P' p) + |lst_aff M P| * pairNorm 0 (lst_raw M K p, lst_raw M K' p)) *
          (2 * quadPacketWeight (7 * ρ') p) :=
          mul_le_mul h2 (nid_qw_le p) (mul_nonneg (by positivity) (Real.exp_pos _).le) ((abs_nonneg _).trans h2)
      _ = _ := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (hb S) (by norm_num)) (mul_le_mul_of_nonneg_left (hb' S) (by positivity))

/-! ### 3. Invariance of Taylor coefficients -/

/-- The Taylor coefficients inherit the symmetries. -/
lemma nid_inv_tc (hT : IsLieFrame M T) {F : (CLeg M.dim → ℝ) → ℝ} (hF : HasT F) (hj : j ≤ 6)
    (h1 : ∀ (u : M.G) Y, F (cAd T u Y) = F Y) (h2 : ∀ (g : Fin 8) Y, F (cSq g Y) = F Y) : LstInv T (tc F j) where
  ad u Y hY := tc_congr hF hY.1 (lst_cAd_fld hT u hY).1 (fun t => by
    have h3 : (fun y => t * cAd T u Y y) = cAd T u fun y => t * Y y := by
      funext y; exact (adAct_smul u t _ y.2).symm
    rw [h3, h1]) hj
  sq g Y hY := tc_congr hF hY.1 (lst_cSq_fld g hY).1 (fun t => h2 g fun y => t * Y y) hj

lemma nid_exp_ad (hT : IsLieFrame M T) (u : M.G) (Y : CLeg M.dim → ℝ) (z : LatticeSite) :
    expMat T (fun a => cAd T u Y (z, a)) = M.ρ u * expMat T (fun a => Y (z, a)) * M.ρ u⁻¹ := by
  rw [rho_inv_oc]
  exact expMat_adAct hT u fun a => Y (z, a)

lemma nid_cfg_ad (hT : IsLieFrame M T) (u : M.G) (Y : CLeg M.dim → ℝ) (z : LatticeSite) :
    M.ρ (cfgC T (cAd T u Y) z) = M.ρ u * M.ρ (cfgC T Y z) * M.ρ u⁻¹ := by
  have h3 : M.ρ (cfgC T (cAd T u Y) z) = expMat T fun a => cAd T u Y (z, a) := hT.rho_expG_eq _
  have h4 : M.ρ (cfgC T Y z) = expMat T fun a => Y (z, a) := hT.rho_expG_eq _
  rw [h3, h4]
  exact nid_exp_ad hT u Y z

lemma nid_inv_color (hT : IsLieFrame M T) (hσ : 0 ≤ σ) {c : ColorList M n σ} (hc : c.IsInvariant T) (hj : j ≤ 6) :
    LstInv T (tc (nxtC T c) j) :=
  nid_inv_tc hT (hasT_color hT hσ c) hj (fun u Y => tsEvalColor hT hσ hc (nid_cfg_ad hT u Y))
    fun g Y => evalColor_turn g hc (cfgC T Y)

lemma nid_inv_quad (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) (hj : j ≤ 6) :
    LstInv T (tc (nxtQ T c) j) :=
  nid_inv_tc hT (hasT_quad hT hσ c) hj (fun u Y => tsEvalQuad hT c (nid_cfg_ad hT u Y))
    fun g Y => evalQuad_turn g c (cfgC T Y)

/-- The list of an invariant polynomial. -/
lemma nid_list_inv (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (hσρ : σ < ρ) (hm : m ≤ 6) (h : nid_R ρ m P) (hP : LstInv T P)
    (n : ℕ) : (lst_color M n σ P).IsInvariant T := by
  obtain ⟨B, P', h⟩ := h
  exact lst_color_inv hT hσ hσρ (nid_sing hm) le_rfl h hP n

end Lists

/-! ### 4. The functionals of the step -/

section Step

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ ρ : ℝ} {j : ℕ}

lemma nid_R_kin (H : StepCtx M T L fam spec τ) (h : ℕ) (hρ : 0 ≤ ρ) (hρτ : ρ ≤ τ) (hj : j ≤ 6) :
    nid_R ρ j (tc (orbKin fam h T) j) :=
  nid_R_of_UT (uKinC H hρ hρτ) (x := ⟨h, 0, le_rfl, by norm_num⟩) rfl (hasT_kin H h) (fun Y => rfl) hj

lemma nid_R_lkin (H : StepCtx M T L fam spec τ) (h : ℕ) : nid_R τ 2 (lst_kin M fam h) := by
  obtain ⟨B', -, h1⟩ := lst_rep_kin H
  exact ⟨B', _, h1 h 0 le_rfl (by norm_num)⟩

lemma nid_inv_kin (H : StepCtx M T L fam spec τ) (h : ℕ) (hj : j ≤ 6) : LstInv T (tc (orbKin fam h T) j) :=
  nid_inv_tc H.frame (hasT_kin H h) hj (fun u Y => kinC_two_sided H.frame h (nid_exp_ad H.frame u Y))
    fun g Y => kinC_turn h g Y

/-- The homogeneous parts of the coefficients of the logarithm. -/
lemma nid_R_pkd (H : StepCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) (hρ : 0 ≤ ρ) (hρτ : 192 * ρ < τ) (h : ℕ)
    (l : CanonLists M σ) (k d : ℕ) : nid_R ρ d (Pkd T fam spec τ h l k d) := by
  obtain ⟨B, r, hB, hr, _, hV⟩ := chV_spec H hσ h l
  obtain ⟨B', hB', hn⟩ := exists_kFam_norm (σ := σ) (β := lBound l) H (B := B) hρ hρτ
  have h1 := hn (DI.diag L h l) _ hV.norm (fun j i => by have := (hV.len j i).1; omega) k
  exact ⟨B', fun Y => (((kFam L (planeCov fam h) (chV T fam spec τ h l) k).degF d).ev Y).2,
    (kFam L (planeCov fam h) (chV T fam spec τ h l) k).degF d, Fam.degF_normLe h1 d,
    fun i _ => Finset.mem_singleton.mpr i.2, fun Y _ => rfl⟩

lemma nid_inv_pkd (H : TorCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ) {l : CanonLists M σ}
    (hl : l.IsInvariant T) {k d : ℕ} (hd : d ≤ k + 2) : LstInv T (Pkd T fam spec τ h l k d) :=
  ⟨fun u _ hY => pkd_ad H hσ h hl u k hd hY.1, fun g _ hY => pkd_turn H hσ h hl g k hd hY.1⟩

/-- **The functionals of the new lists are polynomials** with a rate larger than `σ`. -/
theorem nid_reps (H : StepCtx M T L fam spec τ) (hσ0 : 0 < σ) (hστ : 200000 * σ ≤ τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ)
    (l : CanonLists M σ) :
    nid_R (142 * σ) 5 (nxtR5 T fam spec τ h l) ∧ nid_R (142 * σ) 3 (nxtR3 T fam spec τ h l) ∧
      nid_R (20 * σ) 6 (nxtR6 T fam spec τ h l) ∧ nid_R (20 * σ) 4 (nxtR4 T fam spec τ h l) := by
  have hT := H.frame
  have p := fun k d => nid_R_pkd (T := T) (ρ := 1000 * σ) H hσ (by positivity) (by linarith) h l k d
  have hK : nid_R (1000 * σ) 2 (lst_kin M fam (h + 1)) := nid_R_mono (nid_R_lkin H (h + 1)) (by linarith)
  have hk := fun {ρ : ℝ} (hρ : 0 ≤ ρ) (hρτ : ρ ≤ τ) {j : ℕ} (hj : j ≤ 6) => nid_R_kin (T := T) H h hρ hρτ hj
  have r1 : (0 : ℝ) ≤ 142 * σ := by positivity
  have r2 : (0 : ℝ) ≤ 20 * σ := by positivity
  have h5 : nid_R (142 * σ) 5 (nxtR5 T fam spec τ h l) :=
    nid_R_sub r1 (by norm_num) (nid_R_mono (p 3 5) (by linarith))
      (nid_R_color hT hσ0.le (by linarith) r1 (by linarith) (by norm_num) (p 2 4) 4 (by norm_num))
  have h3 : nid_R (142 * σ) 3 (nxtR3 T fam spec τ h l) :=
    nid_R_sub r1 (by norm_num) (nid_R_sub r1 (by norm_num) (nid_R_mono (p 3 3) (by linarith))
      (nid_R_pack hT hσ0.le (by linarith) r1 (by linarith) (by norm_num) (p 2 2) (by norm_num) hK (by norm_num)))
      (nid_R_smul r1 (by norm_num) (hk r1 (by linarith) (by norm_num)) _)
  have h6 : nid_R (20 * σ) 6 (nxtR6 T fam spec τ h l) :=
    nid_R_sub r2 le_rfl (nid_R_sub r2 le_rfl (nid_R_mono (p 4 6) (by linarith))
      (nid_R_color hT hσ0.le (by linarith) r2 (by linarith) (by norm_num) (p 2 4) 4 le_rfl))
      (nid_R_color hT hσ0.le (by linarith) r2 (by linarith) (by norm_num) h5 5 le_rfl)
  have h4 : nid_R (20 * σ) 4 (nxtR4 T fam spec τ h l) :=
    nid_R_sub r2 (by norm_num) (nid_R_sub r2 (by norm_num) (nid_R_sub r2 (by norm_num) (nid_R_mono (p 4 4) (by linarith))
      (nid_R_pack hT hσ0.le (by linarith) r2 (by linarith) (by norm_num) (p 2 2) (by norm_num) hK (by norm_num)))
      (nid_R_color hT hσ0.le (by linarith) r2 (by linarith) (by norm_num) h3 3 (by norm_num)))
      (nid_R_smul r2 (by norm_num) (nid_R_add r2 (by norm_num) (hk r2 (by linarith) (by norm_num))
        (nid_R_color hT hσ0.le (by linarith) r2 (by linarith) (by norm_num) (p 2 4) 4 (by norm_num))) _)
  exact ⟨h5, h3, h6, h4⟩

/-- **The functionals of the new lists are invariant.** -/
theorem nid_invs (H : TorCtx M T L fam spec τ) (hσ0 : 0 < σ) (hστ : 200000 * σ ≤ τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ)
    {l : CanonLists M σ} (hl : l.IsInvariant T) :
    LstInv T (nxtR5 T fam spec τ h l) ∧ LstInv T (nxtR3 T fam spec τ h l) ∧
      LstInv T (nxtR6 T fam spec τ h l) ∧ LstInv T (nxtR4 T fam spec τ h l) := by
  have hT := H.frame
  have H' := H.toStepCtx
  obtain ⟨r5, r3, -, -⟩ := nid_reps (T := T) H' hσ0 hστ hσ h l
  have p := fun k d => nid_R_pkd (T := T) (ρ := 1000 * σ) H' hσ (by positivity) (by linarith) h l k d
  have i := fun {k d : ℕ} (hd : d ≤ k + 2) => nid_inv_pkd (T := T) H hσ h hl hd
  have c4 : (nxtP4 T fam spec τ h l).IsInvariant T :=
    nid_list_inv hT hσ0.le (by linarith) (by norm_num) (p 2 4) (i (by norm_num)) 4
  have h5 : LstInv T (nxtR5 T fam spec τ h l) := (i (by norm_num)).sub (nid_inv_color hT hσ0.le c4 (by norm_num))
  have h3 : LstInv T (nxtR3 T fam spec τ h l) :=
    ((i (by norm_num)).sub (nid_inv_quad hT hσ0.le _ (by norm_num))).sub ((nid_inv_kin H' h (by norm_num)).smul _)
  have c5 : (nxtP5 T fam spec τ h l).IsInvariant T := nid_list_inv hT hσ0.le (by linarith) (by norm_num) r5 h5 5
  have c3 : (nxtI3 T fam spec τ h l).IsInvariant T := nid_list_inv hT hσ0.le (by linarith) (by norm_num) r3 h3 3
  have h6 : LstInv T (nxtR6 T fam spec τ h l) :=
    ((i (by norm_num)).sub (nid_inv_color hT hσ0.le c4 le_rfl)).sub (nid_inv_color hT hσ0.le c5 le_rfl)
  have h4 : LstInv T (nxtR4 T fam spec τ h l) :=
    (((i (by norm_num)).sub (nid_inv_quad hT hσ0.le _ (by norm_num))).sub (nid_inv_color hT hσ0.le c3 (by norm_num))).sub
      (((nid_inv_kin H' h (by norm_num)).add (nid_inv_color hT hσ0.le c4 (by norm_num))).smul _)
  exact ⟨h5, h3, h6, h4⟩

/-- **The new lists are invariant.** -/
theorem nxt_inv_proof (H : TorCtx M T L fam spec τ) (hσ0 : 0 < σ) (hστ : 200000 * σ ≤ τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ)
    {l : CanonLists M σ} (hl : l.IsInvariant T) : (nxt T fam spec τ h l).IsInvariant T := by
  have hT := H.frame
  obtain ⟨r5, r3, r6, r4⟩ := nid_reps (T := T) H.toStepCtx hσ0 hστ hσ h l
  obtain ⟨i5, i3, i6, i4⟩ := nid_invs H hσ0 hστ hσ h hl
  exact ⟨nid_list_inv hT hσ0.le (by linarith) (by norm_num)
      (nid_R_pkd (T := T) (ρ := 1000 * σ) H.toStepCtx hσ (by positivity) (by linarith) h l 2 4)
      (nid_inv_pkd H hσ h hl (by norm_num)) 4,
    nid_list_inv hT hσ0.le (by linarith) (by norm_num) r5 i5 5,
    nid_list_inv hT hσ0.le (by linarith) (by norm_num) r3 i3 3,
    nid_list_inv hT hσ0.le (by linarith) le_rfl r6 i6 6,
    nid_list_inv hT hσ0.le (by linarith) (by norm_num) r4 i4 4⟩

end Step

end PCMMassGap
