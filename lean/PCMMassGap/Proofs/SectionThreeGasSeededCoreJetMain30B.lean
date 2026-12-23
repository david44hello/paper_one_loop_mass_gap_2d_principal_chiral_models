-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededCoreJetAng30B
public import PCMMassGap.Proofs.SectionThreeGasSeededCoreJetProf30B
import Mathlib

/-!
# Section 3, families with seeds: the core factor along moved output spins, at fixed scales

* `seej_tests`: if the core does not vanish near `0`, the closed tests hold at `0`. A test of a moving spin is a closed condition.
* `seej_core`: then the core is a product of steps of size one and of the exponential of a function with polynomial derivatives.
  So its size is the value of the exponential at `0`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology Matrix.Norms.Frobenius
open MeasureTheory Classical Filter

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- A closed condition that holds at points close to `0` holds at `0`. -/
lemma seej_closed {E : Type*} [TopologicalSpace E] [Zero E] {f : E → ℝ} (hf : Continuous f) {a : ℝ} :
    ((∃ᶠ θ in 𝓝 (0 : E), a ≤ f θ) → a ≤ f 0) ∧ ((∃ᶠ θ in 𝓝 (0 : E), f θ ≤ a) → f 0 ≤ a) := by
  constructor <;> intro h <;> by_contra hc
  · obtain ⟨θ, h1, h2⟩ := (h.and_eventually (hf.continuousAt.eventually (gt_mem_nhds (not_le.mp hc)))).exists
    exact absurd h1 (not_le.mpr h2)
  · obtain ⟨θ, h1, h2⟩ := (h.and_eventually (hf.continuousAt.eventually (lt_mem_nhds (not_le.mp hc)))).exists
    exact absurd h1 (not_le.mpr h2)

section Main

variable {K : O4Consts} {Λ : ℝ} {Pt : Finset (Seed m 𝒟.L)} {X : Finset (TorusSite m)} {V : TorusConfig M m} {r : ℕ}
  {v : Fin r → TorusSite m → Fin M.dim → ℝ} {u : TorusConfig M (m * 𝒟.L)} {Z : (Fin r → ℝ) → GasData.Field M m 𝒟.L}
  (C : SeejCtx 𝒟 m Λ Pt X V v u fun θ => 𝒟.spins m Pt (moveCfg M 𝒟.T v θ V) u (Z θ))
include C

/-- The tests of the output bonds hold for small output spins. -/
lemma seej_outOk (hout : ∀ e, (.inr (.inr e) : Seed m 𝒟.L) ∉ Pt) {V' : TorusConfig M m}
    (hV : SmallOnTorus M m (4 * 𝒟.t') X V') : 𝒟.SeeOutOk m (4 * 𝒟.t') Pt V' := by
  refine ⟨fun e he => absurd he (hout e), fun e _ hn => ?_⟩
  have hR : 1 ≤ 𝒟.R' / 2 := by have := C.sc.e_pos; unfold exa_e at this; omega
  have hd := torusSiteDist_bondEnds_le_one m e
  obtain ⟨x, hx, h1⟩ := seej_exists (k := 14) (by rw [Nat.cast_ofNat]; exact hn)
  have h2 : ∀ Y, blockOfFine m 𝒟.L x = Y → SeejNear 𝒟 m Pt 15 (blockCorner m 𝒟.L Y) := fun Y hY =>
    seej_same C.sc h1 (by rw [blockOf_corner, hY])
  rcases Finset.mem_union.mp hx with h3 | h3
  · have h4 := h2 _ (Finset.mem_filter.mp h3).2
    exact (hV e (seej_mem0 C.sub (by norm_num) h4) (seej_mem C.sub (by norm_num) h4 (by omega))).le
  · have h4 := h2 _ (Finset.mem_filter.mp h3).2
    exact (hV e (seej_mem C.sub (by norm_num) h4 (by rw [torusSiteDist_symm]; omega)) (seej_mem0 C.sub (by norm_num) h4)).le

/-- **The closed tests at `0`**, if the core does not vanish near `0`. -/
theorem seej_tests (h : SeeReg K 𝒟) {cb : Finset (TorusBond (m * 𝒟.L))} {tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L}
    (hout : ∀ e, (.inr (.inr e) : Seed m 𝒟.L) ∉ Pt)
    (hang : ∀ x, 𝒟.near m Pt 24 {x} → x ∉ 𝒟.hole m Pt → ∑ a, 𝒟.ang m Pt V u (Z 0) x a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2)
    (hne : ¬∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), 𝒟.coreVal m (4 * 𝒟.t') Pt cb (moveCfg M 𝒟.T v θ V) u tag (Z θ) = 0) :
    𝒟.SeeCoreTests m (4 * 𝒟.t') Pt V (𝒟.spins m Pt V u (Z 0)) tag (𝒟.ang m Pt V u (Z 0)) := by
  have hmv0 : moveCfg M 𝒟.T v 0 V = V := moveCfg_zero v V
  have hfr : ∃ᶠ θ in 𝓝 (0 : Fin r → ℝ), 𝒟.model.SectorTests m 𝒟.W 𝒟.t (4 * 𝒟.t') 𝒟.R (moveCfg M 𝒟.T v θ V)
      (𝒟.spins m Pt (moveCfg M 𝒟.T v θ V) u (Z θ)) tag Pt := by
    refine ((not_eventually.mp hne).and_eventually C.small).mono fun θ hθ => ?_
    exact (see_core_tests h m (seej_outOk C hout hθ.2) hθ.1).1
  have hfix0 := C.fix.self_of_nhds
  simp only [hmv0] at hfix0
  have hmove : ∀ Y, Continuous fun θ : Fin r → ℝ => moveCfg M 𝒟.T v θ V Y := fun Y => by
    unfold moveCfg
    exact (𝒟.chart.exp_cont.comp (by fun_prop)).mul continuous_const
  have hgap : ∀ Y, Continuous fun θ : Fin r → ℝ => M.chordDist (moveCfg M 𝒟.T v θ V Y) (𝒟.model.obsCenter m u tag Y) := fun Y =>
    seeh_chord_cont M (hmove Y) continuous_const
  have hcen0 : ∀ {Y : TorusSite m} {k : ℕ}, k ≤ 23 → SeejNear 𝒟 m Pt k (blockCorner m 𝒟.L Y) →
      𝒟.model.obsCenter m (𝒟.spins m Pt V u (Z 0)) tag Y = 𝒟.model.obsCenter m u tag Y := fun hk hY => by
    have h1 := (C.center_eq tag hk hY).self_of_nhds
    simpa only [hmv0] using h1
  have hch : ∀ (q : TorusConfig M (m * 𝒟.L)), (∀ (k : ℕ) (x), k ≤ 24 → SeejNear 𝒟 m Pt k x → q x = u x) →
      ∀ e : TorusBond (m * 𝒟.L), SeejNear 𝒟 m Pt 15 (bondEnd1 e) → SeejNear 𝒟 m Pt 15 (bondEnd2 e) →
      torusBondChord M (m * 𝒟.L) q e = torusBondChord M (m * 𝒟.L) u e := by
    intro q hq e h1 h2
    show M.chordDist (q (bondEnd1 e)) (q (bondEnd2 e)) = M.chordDist (u (bondEnd1 e)) (u (bondEnd2 e))
    rw [hq 15 _ (by norm_num) h1, hq 15 _ (by norm_num) h2]
  refine ⟨⟨fun e he => ?_, fun Y hY => ?_, fun e he => absurd he (hout e), fun s hs hn => ?_⟩, hang⟩
  · obtain ⟨θ, h1, h2⟩ := (hfr.and_eventually C.fix).exists
    have n1 : SeejNear 𝒟 m Pt 15 (bondEnd1 e) := seej_mono (by norm_num) (seej_seed_near he (Finset.mem_insert_self _ _))
    have n2 : SeejNear 𝒟 m Pt 15 (bondEnd2 e) :=
      seej_mono (by norm_num) (seej_seed_near he (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have h3 := h1.1 e he
    rwa [hch _ h2 e n1 n2, ← hch _ hfix0 e n1 n2] at h3
  · have h3 := seej_seed_block hY
    have h4 := (seej_closed (hgap Y)).1 ((hfr.and_eventually (C.center_eq tag (by norm_num) h3)).mono fun θ hθ => by
      have h5 := hθ.1.2.1 Y hY
      rwa [hθ.2] at h5)
    rw [hmv0] at h4
    rwa [hcen0 (by norm_num) h3]
  · rcases s with e | Y | e
    · obtain ⟨θ, h1, h2⟩ := (hfr.and_eventually C.fix).exists
      obtain ⟨n1, n2⟩ := seej_bond_near C.sc (e := e) hn
      have h3 : torusBondChord M (m * 𝒟.L) (𝒟.spins m Pt (moveCfg M 𝒟.T v θ V) u (Z θ)) e ≤ 𝒟.t / 2 := h1.2.2.2 (.inl e) hs hn
      show torusBondChord M (m * 𝒟.L) (𝒟.spins m Pt V u (Z 0)) e ≤ 𝒟.t / 2
      rwa [hch _ h2 e n1 n2, ← hch _ hfix0 e n1 n2] at h3
    · have h3 : SeejNear 𝒟 m Pt 15 (blockCorner m 𝒟.L Y) := seej_block (k := 14) C.sc (by rw [Nat.cast_ofNat]; exact hn)
      have h4 := (seej_closed (hgap Y)).2 ((hfr.and_eventually (C.center_eq tag (by norm_num) h3)).mono fun θ hθ => by
        have h5 : M.chordDist _ _ ≤ 2 * 𝒟.W * 𝒟.t := hθ.1.2.2.2 (.inr (.inl Y)) hs hn
        rwa [hθ.2] at h5)
      rw [hmv0] at h4
      show M.chordDist (V Y) (𝒟.model.obsCenter m (𝒟.spins m Pt V u (Z 0)) tag Y) ≤ 2 * 𝒟.W * 𝒟.t
      rwa [hcen0 (by norm_num) h3]
    · have h3 := C.small.self_of_nhds
      rw [hmv0] at h3
      exact (seej_outOk C hout h3).2 e hs hn

/-- **The core factor at fixed scales.** -/
theorem seej_core (hb0 : 0 ≤ 𝒟.b) (hb : 𝒟.b ≤ Λ) (hdim : (M.dim : ℝ) ≤ Λ) (hbig : 40320 ≤ Λ) (hPt : (Pt.card : ℝ) ≤ Λ)
    (haff : ∀ i : GasData.Row m 𝒟.L, (∀ z ∈ GasData.rowCell i, SeejNear 𝒟 m Pt 9 z) →
      SeejTame Λ 1 fun θ : Fin r → ℝ => 𝒟.affRow m (moveCfg M 𝒟.T v θ V) i)
    (hang0 : ∀ x, SeejNear 𝒟 m Pt 23 x → SeejTame Λ 1 fun θ : Fin r → ℝ => 𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u 0 x)
    (hang : ∀ x, SeejNear 𝒟 m Pt 23 x → SeejTame Λ 1 fun θ : Fin r → ℝ => 𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u (Z θ) x)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ Λ ^ 2) (hcut : ∀ x, 𝒟.near m Pt 24 {x} → x ∉ 𝒟.hole m Pt →
      SeeJet (fun θ : Fin r → ℝ => StepModel.angleCut (𝒟.R * 𝒟.t) (𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u (Z θ) x)) 1 D)
    {C₁ : ℝ} (hC : 1 ≤ C₁) (hCΛ : C₁ ≤ Λ) (hstep : ∀ {f : (Fin r → ℝ) → ℝ} {a D : ℝ}, SeeJet f a D → 0 ≤ a → 0 ≤ D →
      SeeJet (fun θ => Real.smoothTransition (f θ)) 1 (C₁ * ((1 + a) * D)))
    (hWt : ((𝒟.W * 𝒟.t) ^ 2)⁻¹ ≤ Λ ^ 2) (cb : Finset (TorusBond (m * 𝒟.L))) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (hN : 0 < 𝒟.seeNorm m Pt) (hlist : |𝒟.seeLists m Pt u| ≤ Pt.card) :
    SeeJet (fun θ : Fin r → ℝ => 𝒟.coreVal m (4 * 𝒟.t') Pt cb (moveCfg M 𝒟.T v θ V) u tag (Z θ))
      (𝒟.seeNorm m Pt * Real.exp (-(𝒟.seeEnergy m (4 * 𝒟.t') Pt V (𝒟.spins m Pt V u (Z 0)) tag (𝒟.ang m Pt V u (Z 0)) +
        𝒟.seeLists m Pt u))) (Λ ^ 41) := by
  have h0 := C.pos
  have h1 := C.one
  have h2 := C.two
  have hmv0 : moveCfg M 𝒟.T v 0 V = V := moveCfg_zero v V
  -- the exponent
  let stat : (Fin r → ℝ) → ℝ := fun θ => ∑ i : GasData.Row m 𝒟.L, if 𝒟.near m Pt 8 (GasData.rowCell i) then
    ∑ a, 𝒟.statRow m Pt (moveCfg M 𝒟.T v θ V) u i a ^ 2 else 0
  let en : (Fin r → ℝ) → ℝ := fun θ => 𝒟.seeEnergy m (4 * 𝒟.t') Pt (moveCfg M 𝒟.T v θ V)
    (𝒟.spins m Pt (moveCfg M 𝒟.T v θ V) u (Z θ)) tag (𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u (Z θ))
  let g : (Fin r → ℝ) → ℝ := fun θ => -(en θ + 𝒟.b / 2 * stat θ + 𝒟.seeLists m Pt u)
  have hen : SeejTame Λ 17 en := by
    have h3 := SeejTame.sub C.two (C.assigned tag) ((C.selected hdim haff hang).mono h1 (by norm_num : 12 ≤ 15))
    exact SeejTame.smul_const h1 𝒟.b (k := 1) (by rw [abs_of_nonneg hb0, pow_one]; exact hb) h3
  have hst : SeejTame Λ 17 fun θ => 𝒟.b / 2 * stat θ :=
    (SeejTame.smul_const h1 (𝒟.b / 2) (k := 1) (by
      rw [abs_of_nonneg (by linarith), pow_one]; linarith) (C.stationary hdim haff hang0)).mono h1 (by norm_num)
  have hli : SeejTame Λ 18 fun _ : Fin r → ℝ => 𝒟.seeLists m Pt u :=
    SeejTame.const h0 _ ((Real.norm_eq_abs _).trans_le (hlist.trans (hPt.trans (le_self_pow₀ h1 (by norm_num)))))
  have hg : SeejTame Λ 19 g := SeejTame.neg (SeejTame.add h2 (SeejTame.add h2 hen hst) hli)
  have hexp : SeeJet (fun θ => Real.exp (g θ)) (Real.exp (g 0)) (Λ ^ 40) := by
    refine (SeeJet.exp hg (by positivity) (by positivity)).mono (Real.exp_pos _).le le_rfl (by positivity) ?_
    have h3 : 1 ≤ Λ ^ 19 := one_le_pow₀ h1
    calc 40320 * (1 + Λ ^ 19) * Λ ^ 19 ≤ Λ * (Λ * Λ ^ 19) * Λ ^ 19 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul hbig ?_ (by positivity) h0) (by positivity)
          nlinarith
      _ = Λ ^ 40 := by ring
  -- the profiles
  have hbond : SeeJet (fun θ : Fin r → ℝ => seejBond 𝒟 m Pt cb (𝒟.spins m Pt (moveCfg M 𝒟.T v θ V) u (Z θ))) 1 0 := by
    refine (SeeJet.const (seejBond 𝒟 m Pt cb u) le_rfl ?_).congr (C.bond_eq cb)
    have h3 : ∀ x, 0 ≤ edgeProf 𝒟.t x ∧ edgeProf 𝒟.t x ≤ 1 := fun x =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have h4 := seeh_prod_unit (Finset.univ : Finset (TorusBond (m * 𝒟.L))) (fun e => if 𝒟.inSeed m Pt e then
      (1 - edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) u e)) * (if e ∈ cb ↔ 𝒟.t < torusBondChord M (m * 𝒟.L) u e then 1 else 0)
      else if 𝒟.near m Pt 14 (seedSites m 𝒟.L (.inl e)) then edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) u e) else 1) fun e _ => by
        have h5 := h3 (torusBondChord M (m * 𝒟.L) u e)
        split_ifs
        · rw [mul_one]; exact ⟨by linarith [h5.2], by linarith [h5.1]⟩
        · rw [mul_zero]; exact ⟨le_rfl, zero_le_one⟩
        · exact h5
        · exact ⟨zero_le_one, le_rfl⟩
    unfold seejBond
    rw [Real.norm_of_nonneg h4.1]; exact h4.2
  have hobs := C.obs_jet hC hCΛ hstep hWt tag
  have hatt := C.attach_jet hD0 hD hcut
  have hnorm : SeeJet (fun _ : Fin r → ℝ => 𝒟.seeNorm m Pt) (𝒟.seeNorm m Pt) 0 :=
    SeeJet.const _ le_rfl (Real.norm_of_nonneg hN.le).le
  have hall := (((hbond.mul hobs zero_le_one le_rfl).mul hatt (by norm_num) (by positivity)).mul hnorm (by norm_num)
    (by positivity)).mul hexp (by simpa using hN.le) (by positivity)
  have hstat0 : 0 ≤ stat 0 := Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact Finset.sum_nonneg fun a _ => sq_nonneg _
    · exact le_rfl
  refine (hall.congr ?_).mono (by simp only [one_mul]; exact mul_nonneg hN.le (Real.exp_pos _).le) ?_ (by positivity) ?_
  · filter_upwards [C.lists_eq] with θ hθ
    rw [seej_core_eq, hθ]
  · simp only [one_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hN.le
    have h3 : en 0 = 𝒟.seeEnergy m (4 * 𝒟.t') Pt V (𝒟.spins m Pt V u (Z 0)) tag (𝒟.ang m Pt V u (Z 0)) := by
      simp only [en, hmv0]
    have h4 : 0 ≤ 𝒟.b / 2 * stat 0 := mul_nonneg (by linarith) hstat0
    rw [← h3]; linarith
  · have h3 : Λ ^ 25 ≤ Λ ^ 39 := pow_le_pow_right₀ h1 (by norm_num)
    have h4 : Λ ^ 3 ≤ Λ ^ 39 := pow_le_pow_right₀ h1 (by norm_num)
    have h5 : 0 ≤ Λ ^ 39 := by positivity
    have h6 : 2 * Λ ^ 39 ≤ Λ ^ 40 := by rw [pow_succ Λ 39]; nlinarith
    have h7 : 2 * Λ ^ 40 ≤ Λ ^ 41 := by rw [pow_succ Λ 40]; nlinarith [pow_nonneg h0 40]
    linarith

end Main

end PCMMassGap
