-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvOldBulk30B
import Mathlib

/-!
# Section 3, the gas of one step: envelope of the old errors with a winding label
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

lemma envo_t_le_one {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ}
    {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {K : O4Consts} {C : ℝ} (hN : 𝒟.Nums T K (max 1 C) 1)
    (hR1 : (1 : ℝ) ≤ 𝒟.R) : 𝒟.t ≤ 1 := by
  have h1 := hN.small
  rw [pow_one] at h1
  have ht := hN.t_pos
  have h2 : 𝒟.t ≤ 𝒟.R * 𝒟.t := le_mul_of_one_le_left ht.le hR1
  have h3 : (𝒟.R : ℝ) * 𝒟.t ≤ max 1 C * (𝒟.R * 𝒟.t) :=
    le_mul_of_one_le_left (ht.le.trans h2) (le_max_left _ _)
  linarith

/-- Bonds inside a graph on the torus. -/
noncomputable def envoTorBonds {n : ℕ} [NeZero n] (X : Finset (TorusSite n)) : Finset (TorusBond n) :=
  Finset.univ.filter fun e : TorusBond n => bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X

lemma envoTorBonds_mem {n : ℕ} [NeZero n] {X : Finset (TorusSite n)} {e : TorusBond n} :
    e ∈ envoTorBonds X ↔ bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X := by
  unfold envoTorBonds
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma envoTorBonds_card {n : ℕ} [NeZero n] (X : Finset (TorusSite n)) : (envoTorBonds X).card ≤ 2 * X.card := by
  have h1 : envoTorBonds X ⊆ X ×ˢ (Finset.univ : Finset Bool) := fun e he =>
    Finset.mem_product.mpr ⟨(envoTorBonds_mem.mp he).1, Finset.mem_univ _⟩
  refine (Finset.card_le_card h1).trans (le_of_eq ?_)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

/-- The chord of two moved spins is a continuous function of the parameters. -/
lemma envo_chord_cont {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hE : Continuous (expG M T)) {S : Type*} {r : ℕ} (v : Fin r → S → Fin M.dim → ℝ) (q : S → M.G) (a b : S) :
    Continuous fun θ : Fin r → ℝ => M.chordDist (moveCfg M T v θ q a) (moveCfg M T v θ q b) := by
  have h1 : ∀ x, Continuous fun θ : Fin r → ℝ => moveCfg M T v θ q x := fun x => by
    have h2 : Continuous fun θ : Fin r → ℝ => expG M T (envoDir (fun i => v i x) θ) :=
      hE.comp (envoDir fun i => v i x).continuous
    have h3 : (fun θ : Fin r → ℝ => moveCfg M T v θ q x) =
        fun θ => expG M T (envoDir (fun i => v i x) θ) * q x := by
      funext θ; rw [envoDir_apply]; rfl
    rw [h3]
    exact h2.mul continuous_const
  exact Continuous.comp (g := fun p : M.G × M.G => M.chordDist p.1 p.2)
    (f := fun θ : Fin r → ℝ => (moveCfg M T v θ q a, moveCfg M T v θ q b)) (Extract.continuous_chord M)
    ((h1 a).prodMk (h1 b))

/-- The domain of a winding error is open along every finite number of directions. -/
lemma envo_tor_open {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hE : Continuous (expG M T)) {n : ℕ} [NeZero n] {ρ : ℝ} (X : Finset (TorusSite n)) (r : ℕ)
    (v : Fin r → TorusSite n → Fin M.dim → ℝ) (q : TorusConfig M n) (hq : SmallOnTorus M n ρ X q) :
    ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), SmallOnTorus M n ρ X (moveCfg M T v θ q) := by
  refine Filter.eventually_all.mpr fun e => ?_
  by_cases he : bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X
  · have h1 := hq e he.1 he.2
    have h2 := (envo_chord_cont hE v q (bondEnd1 e) (bondEnd2 e)).continuousAt (x := (0 : Fin r → ℝ))
    have h3 : M.chordDist (moveCfg M T v 0 q (bondEnd1 e)) (moveCfg M T v 0 q (bondEnd2 e)) < ρ := by
      rw [moveCfg_zero]; exact h1
    filter_upwards [h2.eventually (gt_mem_nhds h3)] with θ hθ _ _
    exact hθ
  · exact Filter.Eventually.of_forall fun θ h1 h2 => absurd ⟨h1, h2⟩ he

/-- Powers of the load are summable against the class exponent. -/
lemma envo_load_summable {k : ℕ → ℝ} (hk : ∀ s, 0 ≤ k s) {cap : ℝ}
    (h : ∀ Λ : Finset ℕ, ∑ s ∈ Λ, Real.exp (classExponent * s) * k s ≤ cap) (D : ℕ) :
    Summable k ∧ ∑' s, k s ≤ cap ∧ Summable fun s : ℕ => (1 + s : ℝ) ^ D * k s := by
  have h0 : Summable fun s : ℕ => Real.exp (classExponent * s) * k s :=
    summable_of_sum_le (fun s => mul_nonneg (Real.exp_pos _).le (hk s)) h
  have h1 : ∀ s : ℕ, k s ≤ Real.exp (classExponent * s) * k s := fun s =>
    le_mul_of_one_le_left (hk s) (Real.one_le_exp (by unfold classExponent; positivity))
  have h2 : Summable k := Summable.of_nonneg_of_le hk h1 h0
  refine ⟨h2, (h2.tsum_le_tsum h1 h0).trans (h0.tsum_le_of_sum_le h), ?_⟩
  refine Summable.of_nonneg_of_le (fun s => mul_nonneg (by positivity) (hk s)) (fun s => ?_)
    (h0.mul_left ((D.factorial : ℝ) * Real.exp 1))
  have h3 := Real.pow_div_factorial_le_exp (1 + (s : ℝ)) (by positivity) D
  rw [div_le_iff₀ (by positivity)] at h3
  have h4 : Real.exp (1 + (s : ℝ)) ≤ Real.exp 1 * Real.exp (classExponent * s) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    unfold classExponent; linarith
  calc (1 + (s : ℝ)) ^ D * k s ≤ (Real.exp 1 * Real.exp (classExponent * s) * D.factorial) * k s :=
        mul_le_mul_of_nonneg_right (h3.trans (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _))) (hk s)
    _ = _ := by ring

/-- The letter of the empty pattern along the family, in the form of `envo_old_D`. -/
lemma envo_oldW_curve {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (x : TorusSite (m * 𝒟.L))
    (X : Finset (TorusSite (m * 𝒟.L))) (τ : ℝ) {r : ℕ} (v : Fin r → TorusSite m → Fin M.dim → ℝ)
    (z : Fin r → GasData.Field M m 𝒟.L) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : GasData.Field M m 𝒟.L) :
    (fun θ : Fin r → ℝ => 𝒟.atomVal m τ ∅ (moveCfg M 𝒟.T v θ V) u tag (Z + ∑ i, θ i • z i) (.oldW x X)) =
      fun θ => 𝒟.attach m ∅ (𝒟.envoAng m v z V u Z θ) X *
        (Real.exp (-((∏ b ∈ envoTorBonds X, chordCut 𝒟.t
          (M.chordDist (𝒟.envoSpin m v z V u Z θ (bondEnd1 b)) (𝒟.envoSpin m v z V u Z θ (bondEnd2 b)))) *
          ∑' s : ℕ, 𝒟.S.err.wind (m * 𝒟.L) x X s fun w => 𝒟.envoSpin m v z V u Z θ w)) - 1) := by
  funext θ
  change _ * (Real.exp (-(𝒟.torGate m ∅ _ X * _)) - 1) = _
  rw [GasData.envo_torGate_empty]
  rfl

/-- **Old errors with a winding label.** One support carries all loads, so the errors are summed over the load first,
see `envo_tsum`. TeX: 1067-1075, O4: Appendix D.1. -/
theorem envo_oldW (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ x X, 𝒟.LetterBound m (.oldW x X) := by
  obtain ⟨C₀, hC₀, hOld⟩ := envo_old_D hT ch
  refine (((envo_curve M hM T hT ch K hd0 hd0_lt hσ).and (gas_nums M hM T ch K d0 σ 1 fun _ _ => envoOldC C₀)).and
    (envo_nums M hM T ch K d0 σ 0 (fun _ _ => envoOldC C₀) (fun _ _ => 1) fun _ _ _ => one_pos)).mono
    fun 𝒟 h m _ hm x X => ?_
  obtain ⟨⟨hcur, hN⟩, hE⟩ := h
  obtain ⟨hc4, hc8, -⟩ := envoOldC_ge hC₀
  have hRC : envoOldC C₀ ≤ 𝒟.R := (le_max_right _ _).trans hN.A_le_R
  have hR1 : (1 : ℝ) ≤ 𝒟.R := by linarith
  have hR1' : 1 ≤ 𝒟.R := by exact_mod_cast hR1
  have ht := hN.t_pos
  have hRt : 0 < (𝒟.R : ℝ) * 𝒟.t := mul_pos (by linarith) ht
  have ht1 : 𝒟.t ≤ 1 := envo_t_le_one hN hR1
  have hlev := (hE.per m hm).1
  -- the norms of the labels with support `X`
  set k : ℕ → ℝ := fun s => 𝒟.N.errW (m * 𝒟.L) x (X, s) with hkdef
  have hk0 : ∀ s, 0 ≤ k s := fun s => hE.nrm.errW_nonneg _ _ _
  obtain ⟨hk, hkcap, hkD⟩ := envo_load_summable hk0 (cap := errCap 𝒟.H) (fun Λ => by
    have h1 := hE.nrm.errW_sum (m * 𝒟.L) hlev x (Λ.image fun s => (X, s))
    rw [Finset.sum_image fun a _ b _ hab => (Prod.ext_iff.mp hab).2] at h1
    exact h1) 𝒟.D
  set κ : ℝ := ∑' s, k s with hκ
  have hκ0 : 0 ≤ κ := tsum_nonneg hk0
  set κ' : ℝ := ∑' s : ℕ, (1 + s : ℝ) ^ 𝒟.D * k s with hκ'
  have hmaj : 𝒟.maj m (.oldW x X) = (𝒟.R : ℝ) ^ 𝒟.D * κ' := rfl
  have hκκ' : κ ≤ κ' := hk.tsum_le_tsum (fun s => le_mul_of_one_le_left (hk0 s)
    (one_le_pow₀ (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]))) hkD
  have hκ1 : ((8 : ℕ).factorial : ℝ) * κ ≤ 1 := by
    have h0 : (0 : ℝ) ≤ (8 : ℕ).factorial := Nat.cast_nonneg _
    have h4 : ((8 : ℕ).factorial : ℝ) ≤ max 1 (envoOldC C₀) :=
      (by linarith : ((8 : ℕ).factorial : ℝ) ≤ envoOldC C₀).trans (le_max_right _ _)
    exact (mul_le_mul h4 hkcap hκ0 (h0.trans h4)).trans hE.cap
  have hκ2 : κ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (8 : ℕ).factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 8)
    exact (le_mul_of_one_le_left hκ0 h1).trans hκ1
  have hcard : ∀ s, k s ≠ 0 → X.card ≤ s * (16 * 𝒟.R + 1) ^ 2 := fun s hs => by
    have h1 : 𝒟.S.err.wind (m * 𝒟.L) x X s ≠ 0 := fun h => hs (hE.nrm.errW_zero _ _ _ _ h)
    exact (hE.cls.err_reg.wind_shape (m * 𝒟.L) hlev x X s h1).2.2.2.2.card_le
  -- the sum of the errors
  have hflat : C8Bound M T (fun _ => 0) 𝒟.t {q | SmallOnTorus M (m * 𝒟.L) (4 * 𝒟.t) X q}
      (fun q => ∑' s : ℕ, 𝒟.S.err.wind (m * 𝒟.L) x X s q) κ := by
    refine envo_tsum hT (X := X) ht ht1 (fun r v q hq => envo_tor_open ch.exp_cont X r v q hq) (fun s => ?_)
      (fun s => hE.cls.err_reg.wind_local (m * 𝒟.L) hlev x X s) hk0 hk
    have h1 := hE.nrm.errW_bound (m * 𝒟.L) hlev x X s
    rw [hN.T_eq] at h1
    exact envo_flat h1 ht fun y => Nat.cast_nonneg _
  have hloc : DependsOnSites X fun q : TorusConfig M (m * 𝒟.L) => ∑' s : ℕ, 𝒟.S.err.wind (m * 𝒟.L) x X s q :=
    fun q q' hq => tsum_congr fun s => hE.cls.err_reg.wind_local (m * 𝒟.L) hlev x X s q q' hq
  have hRD : (𝒟.R : ℝ) ≤ (𝒟.R : ℝ) ^ 𝒟.D := le_self_pow₀ hR1 (by have := hE.D_ge; omega)
  have hgrow : 𝒟.growth m (.oldW x X) = 0 := rfl
  constructor
  · -- size
    intro τ _ Pt _ V _ u tag Z
    rw [hmaj, hgrow, zero_mul, Real.exp_zero, mul_one]
    obtain ⟨g0, g1, g2⟩ := 𝒟.envo_torGate m ht Pt (𝒟.spins m Pt V u Z) X
    obtain ⟨a0, a1⟩ := 𝒟.envo_attach_mem m Pt (𝒟.ang m Pt V u Z) X
    change |𝒟.attach m Pt (𝒟.ang m Pt V u Z) X * (Real.exp (-(𝒟.torGate m Pt (𝒟.spins m Pt V u Z) X *
      ∑' s : ℕ, 𝒟.S.err.wind (m * 𝒟.L) x X s (𝒟.spins m Pt V u Z))) - 1)| ≤ _
    refine envo_size a0 a1 (K := κ) ?_ hκ2 ?_
    · by_cases hg : 𝒟.torGate m Pt (𝒟.spins m Pt V u Z) X = 0
      · rw [hg, zero_mul, abs_zero]; exact hκ0
      · rw [abs_mul, abs_of_nonneg g0]
        have h1 := hflat.abs_le (g2 hg)
        calc _ ≤ 1 * κ := mul_le_mul g1 h1 (abs_nonneg _) zero_le_one
          _ = κ := one_mul κ
    · have h1 : 4 * κ ≤ (𝒟.R : ℝ) ^ 𝒟.D * κ' :=
        mul_le_mul (by linarith) hκκ' hκ0 (by linarith)
      linarith
  · -- derivatives
    intro B hB r v z hv hzB V hV u tag Z
    rw [envo_oldW_curve 𝒟 m x X (4 * 𝒟.t') v z V u tag Z]
    have hreg : ∀ y ∈ X, ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L y) Y ≤ 𝒟.R' / 4 → Y ∈ 𝒟.supp m (.oldW x X) :=
      fun y hy Y hY => 𝒟.envo_mem_supp m (Finset.mem_image_of_mem (blockOfFine m 𝒟.L) hy)
        (hY.trans (Nat.div_le_self _ _))
    obtain ⟨⟨D₁, hD₁, hc1⟩, hc2⟩ := hcur m hm X _ hreg B hB r v z hv hzB V hV u Z
    have key := fun (D : ℝ) (hD : 0 ≤ D) (hc : ∀ y ∈ X, 𝒟.EnvoCurve m v z V u Z y D) =>
      hOld 𝒟 hN.T_eq ht ht1 hRt m v z V u Z (fun w => w) X X (envoTorBonds X) bondEnd1 bondEnd2 (fun w hw => hw)
        (fun b hb => envoTorBonds_mem.mp hb) (fun q => ∑' s : ℕ, 𝒟.S.err.wind (m * 𝒟.L) x X s q) κ
        {q | SmallOnTorus M (m * 𝒟.L) (4 * 𝒟.t) X q} hκ0 hκ1 hflat hloc
        (fun q hq e he1 he2 => (hq e (envoTorBonds_mem.mpr ⟨he1, he2⟩)).trans_lt (by linarith)) D hD hc
    refine envo_finish ⟨_, _, key D₁ (by linarith) hc1⟩ fun hr => ⟨_, _, key _ (by positivity) (hc2 hr), ?_⟩
    rw [hgrow, zero_mul, Real.exp_zero, mul_one, hmaj]
    -- term by term
    set P : ℝ := ((X.card + (envoTorBonds X).card + 1 : ℝ) * (C₀ * (𝒟.R ^ 13 * B))) ^ r with hP
    have hL : HasSum (fun s => envoE * ((8 : ℕ).factorial * k s) * P) (envoE * ((8 : ℕ).factorial * κ) * P) :=
      ((hk.hasSum.mul_left _).mul_left _).mul_right _
    have hRs : HasSum (fun s : ℕ => B ^ 8 * ((𝒟.R : ℝ) ^ 𝒟.D * ((1 + s : ℝ) ^ 𝒟.D * k s) / 2))
        (B ^ 8 * ((𝒟.R : ℝ) ^ 𝒟.D * κ' / 2)) := ((hkD.hasSum.mul_left _).div_const 2).mul_left _
    refine hasSum_le (fun s => ?_) hL hRs
    by_cases hs : k s = 0
    · rw [hs]; simp
    · have h1 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (envoTorBonds X).card := Nat.cast_nonneg _
      have h4 := envo_count hR1' (hcard s hs) (envoTorBonds_card _)
      have h5 := envo_old_num (r := r) hC₀ hRC hB (hk0 s) hE.D_ge (Nat.cast_nonneg s) hr (by linarith) h4
      rwa [mul_assoc ((𝒟.R : ℝ) ^ 𝒟.D)] at h5

end PCMMassGap
