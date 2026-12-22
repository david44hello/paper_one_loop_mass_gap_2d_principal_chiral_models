-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededCoreJetRows30B
public import PCMMassGap.Proofs.SectionThreeGasSeededGeomRead30B
public import PCMMassGap.Proofs.SectionThreeGasSeededTests30B
import Mathlib

/-!
# Section 3, families with seeds: the profiles of the core along moved output spins

The factors of the input bonds read fixed spins only. The factors of the observations and the alignment factor are products of smooth
steps, each with size one, and only those near the pattern move.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology Matrix.Norms.Frobenius
open MeasureTheory Classical

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- The factor of the input bonds in the core. -/
noncomputable def seejBond (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)) (cb : Finset (TorusBond (m * 𝒟.L)))
    (q : TorusConfig M (m * 𝒟.L)) : ℝ :=
  ∏ e : TorusBond (m * 𝒟.L), if 𝒟.inSeed m Pt e then
      (1 - edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e)) * (if e ∈ cb ↔ 𝒟.t < torusBondChord M (m * 𝒟.L) q e then 1 else 0)
    else if 𝒟.near m Pt 14 (seedSites m 𝒟.L (.inl e)) then edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e) else 1

/-- The factor of one observation in the core. -/
noncomputable def seejObs (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (q : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Y : TorusSite m) : ℝ :=
  if (.inr (.inl Y) : Seed m 𝒟.L) ∈ Pt then 1 - obsProf 𝒟.W 𝒟.t (M.chordDist (V Y) (𝒟.model.obsCenter m q tag Y))
    else if 𝒟.near m Pt 14 (blockSites m 𝒟.L Y) then obsProf 𝒟.W 𝒟.t (M.chordDist (V Y) (𝒟.model.obsCenter m q tag Y)) else 1

/-- The core factor in terms of its parts. -/
lemma seej_core_eq (τ : ℝ) (Pt : Finset (Seed m 𝒟.L)) (cb : Finset (TorusBond (m * 𝒟.L))) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : GasData.Field M m 𝒟.L) :
    𝒟.coreVal m τ Pt cb V u tag Z = seejBond 𝒟 m Pt cb (𝒟.spins m Pt V u Z) *
      (∏ Y, seejObs 𝒟 m Pt V (𝒟.spins m Pt V u Z) tag Y) *
      𝒟.attach m Pt (𝒟.ang m Pt V u Z) (Finset.univ.filter fun x => 𝒟.near m Pt 24 {x}) * 𝒟.seeNorm m Pt *
      Real.exp (-(𝒟.seeEnergy m τ Pt V (𝒟.spins m Pt V u Z) tag (𝒟.ang m Pt V u Z) +
        𝒟.b / 2 * (∑ i : GasData.Row m 𝒟.L, if 𝒟.near m Pt 8 (GasData.rowCell i) then
          ∑ a, 𝒟.statRow m Pt V u i a ^ 2 else 0) + 𝒟.seeLists m Pt (𝒟.spins m Pt V u Z))) := by
  unfold GasData.coreVal seejBond seejObs GasData.seeNorm GasData.seeEnergy GasData.seeLists
  ring

/-- Sites of a seed are near the pattern. -/
lemma seej_seed_near {Pt : Finset (Seed m 𝒟.L)} {s : Seed m 𝒟.L} (hs : s ∈ Pt) {x : TorusSite (m * 𝒟.L)}
    (hx : x ∈ seedSites m 𝒟.L s) : SeejNear 𝒟 m Pt 0 x :=
  ⟨s, hs, x, Finset.mem_singleton_self x, x, hx, by rw [torusL1Dist_self]; positivity⟩

lemma seej_seed_block {Pt : Finset (Seed m 𝒟.L)} {Y : TorusSite m} (hY : (.inr (.inl Y) : Seed m 𝒟.L) ∈ Pt) :
    SeejNear 𝒟 m Pt 0 (blockCorner m 𝒟.L Y) :=
  seej_seed_near hY (Finset.mem_filter.mpr ⟨Finset.mem_univ _, blockOf_corner Y⟩)

/-- A bond with one end near the pattern lies near the pattern. -/
lemma seej_bond_near (sc : exa_Scales 𝒟) {Pt : Finset (Seed m 𝒟.L)} {e : TorusBond (m * 𝒟.L)}
    (h : 𝒟.near m Pt 14 (seedSites m 𝒟.L (.inl e))) : SeejNear 𝒟 m Pt 15 (bondEnd1 e) ∧ SeejNear 𝒟 m Pt 15 (bondEnd2 e) := by
  obtain ⟨x, hx, h1⟩ := seej_exists (k := 14) (by rw [Nat.cast_ofNat]; exact h)
  have hR : 1 ≤ 𝒟.R := by have := seej_LR sc; have := sc.L_ge; omega
  have hd := torusSiteDist_bondEnds_le_one (m * 𝒟.L) e
  rcases Finset.mem_insert.mp hx with rfl | h2
  · exact ⟨seej_mono (by norm_num) h1, seej_step1 (l := 1) h1 (by omega)⟩
  · rw [Finset.mem_singleton.mp h2] at h1
    exact ⟨seej_step1 (l := 1) h1 (by rw [torusSiteDist_symm]; omega), seej_mono (by norm_num) h1⟩

namespace SeejCtx

variable {Λ : ℝ} {Pt : Finset (Seed m 𝒟.L)} {X : Finset (TorusSite m)} {V : TorusConfig M m} {r : ℕ}
  {v : Fin r → TorusSite m → Fin M.dim → ℝ} {u : TorusConfig M (m * 𝒟.L)} {q : (Fin r → ℝ) → TorusConfig M (m * 𝒟.L)}
  (C : SeejCtx 𝒟 m Λ Pt X V v u q)
include C

/-- **The factors of the input bonds read fixed spins only.** -/
theorem bond_eq (cb : Finset (TorusBond (m * 𝒟.L))) :
    ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), seejBond 𝒟 m Pt cb (q θ) = seejBond 𝒟 m Pt cb u := by
  filter_upwards [C.fix] with θ hθ
  have hch : ∀ e : TorusBond (m * 𝒟.L), SeejNear 𝒟 m Pt 15 (bondEnd1 e) ∧ SeejNear 𝒟 m Pt 15 (bondEnd2 e) →
      torusBondChord M (m * 𝒟.L) (q θ) e = torusBondChord M (m * 𝒟.L) u e := by
    intro e he
    show M.chordDist (q θ (bondEnd1 e)) (q θ (bondEnd2 e)) = M.chordDist (u (bondEnd1 e)) (u (bondEnd2 e))
    rw [hθ 15 _ (by norm_num) he.1, hθ 15 _ (by norm_num) he.2]
  unfold seejBond
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases h1 : 𝒟.inSeed m Pt e
  · rw [ite_eq_left h1, ite_eq_left h1, hch e
      ⟨seej_mono (by norm_num) (seej_seed_near h1 (Finset.mem_insert_self _ _)),
        seej_mono (by norm_num) (seej_seed_near h1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : 𝒟.near m Pt 14 (seedSites m 𝒟.L (.inl e))
    · rw [ite_eq_left h2, ite_eq_left h2, hch e (seej_bond_near C.sc h2)]
    · rw [ite_eq_right h2, ite_eq_right h2]

/-- A smooth step of a tame function. -/
lemma step {C₁ : ℝ} (hC : 1 ≤ C₁) (hCΛ : C₁ ≤ Λ) (hstep : ∀ {f : (Fin r → ℝ) → ℝ} {a D : ℝ}, SeeJet f a D → 0 ≤ a → 0 ≤ D →
      SeeJet (fun θ => Real.smoothTransition (f θ)) 1 (C₁ * ((1 + a) * D)))
    {n : ℕ} {f : (Fin r → ℝ) → ℝ} (hf : SeejTame Λ n f) :
    SeeJet (fun θ => Real.smoothTransition (f θ)) 1 (Λ ^ (2 * n + 2)) := by
  have h0 := C.pos
  have h1 := C.one
  have h2 := C.two
  have hn : 1 ≤ Λ ^ n := one_le_pow₀ h1
  refine (hstep hf (by positivity) (by positivity)).mono zero_le_one le_rfl (by positivity) ?_
  calc C₁ * ((1 + Λ ^ n) * Λ ^ n) ≤ Λ * ((Λ * Λ ^ n) * Λ ^ n) := by
        refine mul_le_mul hCΛ (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)) (by positivity) h0
    _ = Λ ^ (2 * n + 2) := by ring

variable {C₁ : ℝ} (hC : 1 ≤ C₁) (hCΛ : C₁ ≤ Λ) (hstep : ∀ {f : (Fin r → ℝ) → ℝ} {a D : ℝ}, SeeJet f a D → 0 ≤ a → 0 ≤ D →
      SeeJet (fun θ => Real.smoothTransition (f θ)) 1 (C₁ * ((1 + a) * D)))
include hC hCΛ hstep

/-- One observation near the pattern. -/
lemma obsProf_jet (hWt : ((𝒟.W * 𝒟.t) ^ 2)⁻¹ ≤ Λ ^ 2) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) {Y : TorusSite m} {k : ℕ}
    (hk : k ≤ 23) (h : SeejNear 𝒟 m Pt k (blockCorner m 𝒟.L Y)) :
    SeeJet (fun θ : Fin r → ℝ => obsProf 𝒟.W 𝒟.t
      (M.chordDist (moveCfg M 𝒟.T v θ V Y) (𝒟.model.obsCenter m (q θ) tag Y))) 1 (Λ ^ 20) := by
  have h1 := SeejTame.sub C.two (C.rho _ (seej_mem0 C.sub (by omega) h))
    (SeejTame.const C.pos (M.ρ (𝒟.model.obsCenter m u tag Y)) (C.rho_norm _ le_rfl))
  have h2 := SeejTame.normSq C.two h1
  have h3 := SeejTame.smul_const C.one (((𝒟.W * 𝒟.t) ^ 2)⁻¹ / 3) (k := 2) (by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) (by norm_num)).trans hWt) h2
  have h4 := SeejTame.sub C.two (SeejTame.const C.pos (4 / 3 : ℝ) (n := 7) (by
    rw [Real.norm_of_nonneg (by norm_num)]
    have h5 := C.two
    have h6 : Λ ≤ Λ ^ 7 := le_self_pow₀ C.one (by norm_num)
    linarith)) (h3.mono C.one (by norm_num : 1 + 1 + (1 + 1) + 1 + 2 ≤ 7))
  have h5 := C.step hC hCΛ hstep h4
  have h6 := h5.mono zero_le_one le_rfl (by have := C.pos; positivity) (pow_le_pow_right₀ C.one (by norm_num : 2 * (7 + 1) + 2 ≤ 20))
  refine h6.congr ?_
  filter_upwards [C.center_eq tag hk h] with θ hθ
  unfold obsProf
  rw [hθ, chordDist_sq_def]
  congr 1
  simp only [smul_eq_mul]
  ring

/-- **The factors of the observations.** -/
theorem obs_jet (hWt : ((𝒟.W * 𝒟.t) ^ 2)⁻¹ ≤ Λ ^ 2) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) :
    SeeJet (fun θ : Fin r → ℝ => ∏ Y, seejObs 𝒟 m Pt (moveCfg M 𝒟.T v θ V) (q θ) tag Y) 1 (Λ ^ 25) := by
  have h0 := C.pos
  have h1 := C.one
  have hR : (0 : ℝ) ≤ 𝒟.R := Nat.cast_nonneg _
  have hterm : ∀ Y ∈ (Finset.univ : Finset (TorusSite m)),
      SeeJet (fun θ : Fin r → ℝ => seejObs 𝒟 m Pt (moveCfg M 𝒟.T v θ V) (q θ) tag Y) 1
        (if NearB Pt (14 * (𝒟.R : ℝ)) Y then Λ ^ 22 else 0) := by
    intro Y _
    by_cases h2 : (.inr (.inl Y) : Seed m 𝒟.L) ∈ Pt
    · have h3 := seej_seed_block h2
      have h4 : NearB Pt (14 * (𝒟.R : ℝ)) Y :=
        ⟨_, h2, blockCorner m 𝒟.L Y, corner_mem_blockSites Y, blockCorner m 𝒟.L Y, corner_mem_blockSites Y, by
          rw [torusL1Dist_self]; positivity⟩
      rw [ite_eq_left h4]
      have h5 := C.obsProf_jet hC hCΛ hstep hWt tag (by norm_num) h3
      have h6 := (SeeJet.const (r := r) (1 : ℝ) (D := Λ ^ 20) (by positivity) (by simp : ‖(1 : ℝ)‖ ≤ 1)).sub h5
      have h7 : (fun θ : Fin r → ℝ => seejObs 𝒟 m Pt (moveCfg M 𝒟.T v θ V) (q θ) tag Y) = fun θ => 1 - obsProf 𝒟.W 𝒟.t
          (M.chordDist (moveCfg M 𝒟.T v θ V Y) (𝒟.model.obsCenter m (q θ) tag Y)) := by
        funext θ; unfold seejObs; rw [ite_eq_left h2]
      rw [h7]
      have h8 : (2 : ℝ) * Λ ^ 20 ≤ Λ ^ 22 := by
        calc (2 : ℝ) * Λ ^ 20 ≤ Λ * Λ ^ 20 := mul_le_mul_of_nonneg_right C.two (by positivity)
          _ = Λ ^ 21 := by ring
          _ ≤ Λ ^ 22 := pow_le_pow_right₀ h1 (by norm_num)
      refine h6.resize ?_ (by norm_num) (by positivity) (by linarith) (pow_le_pow_right₀ h1 (by norm_num))
      have h9 : ∀ x, 0 ≤ obsProf 𝒟.W 𝒟.t x ∧ obsProf 𝒟.W 𝒟.t x ≤ 1 := fun x =>
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(h9 (M.chordDist (moveCfg M 𝒟.T v 0 V Y) (𝒟.model.obsCenter m (q 0) tag Y))).2],
        by linarith [(h9 (M.chordDist (moveCfg M 𝒟.T v 0 V Y) (𝒟.model.obsCenter m (q 0) tag Y))).1]⟩
    · by_cases h3 : 𝒟.near m Pt 14 (blockSites m 𝒟.L Y)
      · have h4 : NearB Pt (14 * (𝒟.R : ℝ)) Y := h3
        rw [ite_eq_left h4]
        have h5 := C.obsProf_jet hC hCΛ hstep hWt tag (k := 15) (by norm_num)
          (seej_block (k := 14) C.sc (by rw [Nat.cast_ofNat]; exact h3))
        have h7 : (fun θ : Fin r → ℝ => seejObs 𝒟 m Pt (moveCfg M 𝒟.T v θ V) (q θ) tag Y) = fun θ => obsProf 𝒟.W 𝒟.t
            (M.chordDist (moveCfg M 𝒟.T v θ V Y) (𝒟.model.obsCenter m (q θ) tag Y)) := by
          funext θ; unfold seejObs; rw [ite_eq_right h2, ite_eq_left h3]
        rw [h7]
        exact h5.mono zero_le_one le_rfl (by positivity) (pow_le_pow_right₀ h1 (by norm_num))
      · have h4 : ¬NearB Pt (14 * (𝒟.R : ℝ)) Y := h3
        rw [ite_eq_right h4]
        have h7 : (fun θ : Fin r → ℝ => seejObs 𝒟 m Pt (moveCfg M 𝒟.T v θ V) (q θ) tag Y) = fun _ => 1 := by
          funext θ; unfold seejObs; rw [ite_eq_right h2, ite_eq_right h3]
        rw [h7]
        exact SeeJet.const 1 le_rfl (by simp)
  have hprod := SeeJet.prod Finset.univ hterm (fun _ _ => zero_le_one) fun Y _ => by split_ifs <;> positivity
  refine hprod.mono (Finset.prod_nonneg fun _ _ => zero_le_one) (by simp)
    (Finset.sum_nonneg fun Y _ => by split_ifs <;> positivity) ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hρ0 : 0 ≤ 14 * (𝒟.R : ℝ) := by positivity
  have h2 : ((Finset.univ.filter (NearB Pt (14 * (𝒟.R : ℝ)))).card : ℝ) ≤ Λ ^ 1 := by
    refine (card_nearB_le (Cp := Pt) hρ0).trans ?_
    have := C.card_le hρ0 (by linarith : 14 * (𝒟.R : ℝ) ≤ 24 * 𝒟.R) (by norm_num : (1 : ℝ) ≤ 32)
    rwa [one_mul] at this
  calc _ ≤ Λ ^ 1 * Λ ^ 22 := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = Λ ^ 23 := by ring
    _ ≤ _ := pow_le_pow_right₀ h1 (by norm_num)

omit hC hCΛ hstep in
/-- **The alignment factor.** -/
theorem attach_jet {D : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ Λ ^ 2) {ξ : (Fin r → ℝ) → TorusSite (m * 𝒟.L) → Fin M.dim → ℝ}
    (hξ : ∀ x, 𝒟.near m Pt 24 {x} → x ∉ 𝒟.hole m Pt →
      SeeJet (fun θ => StepModel.angleCut (𝒟.R * 𝒟.t) (ξ θ x)) 1 D) :
    SeeJet (fun θ : Fin r → ℝ => 𝒟.attach m Pt (ξ θ) (Finset.univ.filter fun x => 𝒟.near m Pt 24 {x})) 1 (Λ ^ 3) := by
  have h0 := C.pos
  have h1 := C.one
  have hR : (0 : ℝ) ≤ 𝒟.R := Nat.cast_nonneg _
  unfold GasData.attach GasData.cutOn
  have hprod := SeeJet.prod ((Finset.univ.filter fun x => 𝒟.near m Pt 24 {x}) \ 𝒟.hole m Pt)
    (f := fun x (θ : Fin r → ℝ) => StepModel.angleCut (𝒟.R * 𝒟.t) (ξ θ x)) (k := fun _ => 1) (d := fun _ => D) (fun x hx => by
      obtain ⟨h2, h3⟩ := Finset.mem_sdiff.mp hx
      exact hξ x (Finset.mem_filter.mp h2).2 h3) (fun _ _ => zero_le_one) fun _ _ => hD0
  refine hprod.mono (Finset.prod_nonneg fun _ _ => zero_le_one) (by simp) (Finset.sum_nonneg fun _ _ => hD0) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hρ0 : 0 ≤ 24 * (𝒟.R : ℝ) := by positivity
  have h2 : (((Finset.univ.filter fun x => 𝒟.near m Pt 24 {x}) \ 𝒟.hole m Pt).card : ℝ) ≤ Λ ^ 1 := by
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) ?_
    refine (card_nearC_le (Cp := Pt) hρ0).trans ?_
    have := C.card_le hρ0 le_rfl (by norm_num : (1 : ℝ) ≤ 32)
    rwa [one_mul] at this
  calc _ ≤ Λ ^ 1 * Λ ^ 2 := mul_le_mul h2 hD hD0 (by positivity)
    _ = _ := by ring

end SeejCtx

end PCMMassGap
