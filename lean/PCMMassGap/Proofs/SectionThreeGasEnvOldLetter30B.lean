-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvOldCurve30B
import Mathlib

/-!
# Section 3, the gas of one step: letters with a mask and an attached profile

* sizes: the profiles and the masks lie between `0` and `1`, and a nonzero mask means that all bonds are short;
* `envo_old_D`: derivatives of the letter of a function with `C8Bound`, with its smooth mask and its attached profile;
* `envo_old_num`: the powers of `R` and of the load are paid by the envelope of an old error.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

/-! ### 1. Sizes -/

lemma envo_angleCut_mem {d : ℕ} (ρ : ℝ) (ξ : Fin d → ℝ) : 0 ≤ StepModel.angleCut ρ ξ ∧ StepModel.angleCut ρ ξ ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma envo_chordCut_mem (t r : ℝ) : 0 ≤ chordCut t r ∧ chordCut t r ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma envo_chordCut_ne {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (h : chordCut t r ≠ 0) : r < 4 * t := by
  by_contra hc
  push Not at hc
  refine h (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num)))
  rw [sub_nonpos, le_div_iff₀ (by positivity)]
  nlinarith

lemma envo_prod_mem {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ 1 :=
  ⟨Finset.prod_nonneg fun i _ => (h i).1, Finset.prod_le_one₀ (fun i _ => (h i).1) fun i _ => (h i).2⟩

/-- Size of a letter `a (exp(-g) - 1)`. -/
lemma envo_size {a g K E : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hg : |g| ≤ K) (hK : K ≤ 1) (hE : 2 * K ≤ E) :
    |a * (Real.exp (-g) - 1)| ≤ E := by
  rw [abs_mul, abs_of_nonneg ha0]
  have h1 : |-g| ≤ 1 := by rw [abs_neg]; exact hg.trans hK
  have h2 := Real.abs_exp_sub_one_le h1
  rw [abs_neg] at h2
  calc a * |Real.exp (-g) - 1| ≤ 1 * |Real.exp (-g) - 1| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
    _ ≤ E := by linarith

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

lemma envo_attach_mem (Pt : Finset (Seed m 𝒟.L)) (ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ)
    (B : Finset (TorusSite (m * 𝒟.L))) : 0 ≤ 𝒟.attach m Pt ξ B ∧ 𝒟.attach m Pt ξ B ≤ 1 :=
  envo_prod_mem _ _ fun _ => envo_angleCut_mem _ _

/-- A nonzero mask of a lattice graph means short bonds. -/
lemma envo_latGate (ht : 0 < 𝒟.t) (Pt : Finset (Seed m 𝒟.L)) (q : TorusConfig M (m * 𝒟.L))
    (x : TorusSite (m * 𝒟.L)) (X : Finset LatticeSite) : 0 ≤ 𝒟.latGate m Pt q x X ∧ 𝒟.latGate m Pt q x X ≤ 1 ∧
      (𝒟.latGate m Pt q x X ≠ 0 → SmallOn M (4 * 𝒟.t) X (anchoredCfg q x)) := by
  unfold latGate
  split_ifs with h1 h2
  · exact ⟨zero_le_one, le_rfl, fun _ e he1 he2 => (h2 e he1 he2).trans_lt (by linarith)⟩
  · exact ⟨le_rfl, zero_le_one, fun h => absurd rfl h⟩
  · have h3 := envo_prod_mem ((X ×ˢ (Finset.univ : Finset Bool)).filter fun e : LatticeBond => latBondTip e ∈ X)
      (fun e => chordCut 𝒟.t (latBondChord M (anchoredCfg q x) e)) fun e => envo_chordCut_mem _ _
    refine ⟨h3.1, h3.2, fun hne e he1 he2 => ?_⟩
    have h4 := Finset.prod_ne_zero_iff.mp hne e
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he1, Finset.mem_univ _⟩, he2⟩)
    exact envo_chordCut_ne ht (Real.sqrt_nonneg _) h4

/-- A nonzero mask of a graph on the torus means short bonds. -/
lemma envo_torGate (ht : 0 < 𝒟.t) (Pt : Finset (Seed m 𝒟.L)) (q : TorusConfig M (m * 𝒟.L))
    (X : Finset (TorusSite (m * 𝒟.L))) : 0 ≤ 𝒟.torGate m Pt q X ∧ 𝒟.torGate m Pt q X ≤ 1 ∧
      (𝒟.torGate m Pt q X ≠ 0 → SmallOnTorus M (m * 𝒟.L) (4 * 𝒟.t) X q) := by
  unfold torGate
  split_ifs with h1 h2
  · exact ⟨zero_le_one, le_rfl, fun _ e he1 he2 => (h2 e he1 he2).trans_lt (by linarith)⟩
  · exact ⟨le_rfl, zero_le_one, fun h => absurd rfl h⟩
  · have h3 := envo_prod_mem (Finset.univ.filter fun e : TorusBond (m * 𝒟.L) => bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X)
      (fun e => chordCut 𝒟.t (torusBondChord M (m * 𝒟.L) q e)) fun e => envo_chordCut_mem _ _
    refine ⟨h3.1, h3.2, fun hne e he1 he2 => ?_⟩
    have h4 := Finset.prod_ne_zero_iff.mp hne e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1, he2⟩)
    exact envo_chordCut_ne ht (Real.sqrt_nonneg _) h4

/-- Without seeds the masks are the smooth cutoffs. -/
lemma envo_latGate_empty (q : TorusConfig M (m * 𝒟.L)) (x : TorusSite (m * 𝒟.L)) (X : Finset LatticeSite) :
    𝒟.latGate m ∅ q x X = latCut M 𝒟.t X (anchoredCfg q x) := by
  unfold latGate
  refine ite_eq_right ?_
  rintro ⟨e, -, -, h⟩
  exact Finset.notMem_empty _ h

lemma envo_torGate_empty (q : TorusConfig M (m * 𝒟.L)) (X : Finset (TorusSite (m * 𝒟.L))) :
    𝒟.torGate m ∅ q X = torCut M (m * 𝒟.L) 𝒟.t X q := by
  unfold torGate
  refine ite_eq_right ?_
  rintro ⟨e, -, -, h⟩
  exact Finset.notMem_empty _ h

/-- A block near a site that the atom reads lies in the support. -/
lemma envo_mem_supp {α : Atom m 𝒟.L} {y Y : TorusSite m} (hy : y ∈ 𝒟.raw m α) (h : torusSiteDist m y Y ≤ 𝒟.R') :
    Y ∈ 𝒟.supp m α := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, h⟩

/-- A letter that vanishes everywhere. -/
lemma envo_bound_zero {α : Atom m 𝒟.L} (hmaj : 0 ≤ 𝒟.maj m α)
    (h : ∀ τ Pt V u tag Z, 𝒟.atomVal m τ Pt V u tag Z α = 0) : 𝒟.LetterBound m α := by
  refine ⟨fun τ _ Pt _ V _ u tag Z => ?_, fun B hB r v z _ _ V _ u tag Z => ?_⟩
  · rw [h, abs_zero]; positivity
  · simp only [h]
    refine envo_finish ⟨0, 0, envo_D_const 0 (by simp) le_rfl⟩ fun _ => ⟨0, 0, envo_D_const 0 (by simp) le_rfl, ?_⟩
    rw [zero_mul]; positivity

end GasData

/-! ### 2. Derivatives of an old error with its mask and its profile -/

/-- A function with `C8Bound` along curves of spins. -/
lemma envo_along_D {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {S : Type} {X : Finset S}
    {t K D : ℝ} {dom : Set (S → M.G)} {f : (S → M.G) → ℝ} (hf : C8Bound M T (fun _ => 0) t dom f K)
    (hX : DependsOnSites X f) (ht : 0 < t) (hD : 0 ≤ D) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ₀ : E}
    {q : S → M.G} {Q : E → S → M.G} {y : S → E → EuclideanSpace ℝ (Fin M.dim)} (hq : q ∈ dom)
    (hy : ∀ x ∈ X, EnvoY (y x) θ₀ D t ∧ ∀ᶠ θ in 𝓝 θ₀, Q θ x = expG M T (y x θ) * q x) :
    EnvoD (fun θ => f (Q θ)) θ₀ ((8 : ℕ).factorial * K) D := by
  obtain ⟨h1, h2⟩ := hf.along hX ht (fun _ _ => le_rfl) hq (y := fun θ x => y x θ) (θ₀ := θ₀)
    (fun x hx => (hy x hx).1.1) (fun x hx => (hy x hx).1.2.1) hD
    (fun x hx i hi1 hi => by simpa using (hy x hx).1.2.2 i hi1 hi)
  have hK := hf.nonneg hq
  have h3 : EnvoD (fun θ => f fun x => expG M T (y x θ) * q x) θ₀ ((8 : ℕ).factorial * K) D :=
    ⟨h1, fun j hj => (h2 j hj).trans (by
      have h8 : (j.factorial : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.factorial_le hj
      gcongr)⟩
  refine h3.congr ?_
  filter_upwards [(Filter.eventually_all_finset X).mpr fun x hx => (hy x hx).2] with θ hθ
  exact hX _ _ hθ

lemma envo_cost_le {a x b C₁ C₂ D : ℝ} (hax : a ≤ x) (_ha : 0 ≤ a) (hx : 0 ≤ x) (hb : 0 ≤ b) (hC₁ : 1 ≤ C₁)
    (hC₂ : 1 ≤ C₂) (hD : 0 ≤ D) :
    a * (C₂ * D) + (b * (C₁ * D) + D) ≤ (x + b + 1) * ((C₁ + C₂) * D) := by
  have h9 : D ≤ (C₁ + C₂) * D := le_mul_of_one_le_left hD (by linarith)
  have h10 : C₂ * D ≤ (C₁ + C₂) * D := mul_le_mul_of_nonneg_right (by linarith) hD
  have h11 : C₁ * D ≤ (C₁ + C₂) * D := mul_le_mul_of_nonneg_right (by linarith) hD
  calc a * (C₂ * D) + (b * (C₁ * D) + D)
      ≤ x * ((C₁ + C₂) * D) + (b * ((C₁ + C₂) * D) + (C₁ + C₂) * D) := by gcongr
    _ = _ := by ring

/-- The curves of the spins over the sites of `X`, if all angles are small at the base point. -/
lemma envo_choose_curve {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {σ : ℝ}
    (𝒟 : GasData M σ) (hTe : 𝒟.T = T) (m : ℕ) [NeZero m] {r : ℕ} (v : Fin r → TorusSite m → Fin M.dim → ℝ)
    (z : Fin r → GasData.Field M m 𝒟.L) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (Z : GasData.Field M m 𝒟.L) {S : Type} (φ : S → TorusSite (m * 𝒟.L)) (X : Finset S) (D : ℝ)
    (hcurve : ∀ w ∈ X, 𝒟.EnvoCurve m v z V u Z (φ w) D)
    (hsmall : ∀ w ∈ X, ∑ a, 𝒟.envoAng m v z V u Z 0 (φ w) a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2) :
    ∃ y : S → (Fin r → ℝ) → EuclideanSpace ℝ (Fin M.dim), ∀ w ∈ X, EnvoY (y w) 0 D 𝒟.t ∧
      ∀ᶠ θ in 𝓝 0, 𝒟.envoSpin m v z V u Z θ (φ w) = expG M T (y w θ) * 𝒟.envoSpin m v z V u Z 0 (φ w) := by
  have hyex : ∀ w, ∃ y : (Fin r → ℝ) → EuclideanSpace ℝ (Fin M.dim), w ∈ X → EnvoY y 0 D 𝒟.t ∧
      ∀ᶠ θ in 𝓝 0, 𝒟.envoSpin m v z V u Z θ (φ w) = expG M T (y θ) * 𝒟.envoSpin m v z V u Z 0 (φ w) := by
    intro w
    by_cases hw : w ∈ X
    · obtain ⟨y, h3, h4⟩ := (hcurve w hw).2.2 (hsmall w hw)
      rw [hTe] at h4
      exact ⟨y, fun _ => ⟨h3, h4⟩⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose y hy using hyex
  exact ⟨y, hy⟩

/-! ### 3. Numbers -/

/-- Constant of the old errors. -/
noncomputable def envoOldC (C₀ : ℝ) : ℝ := 2 * (envoE * ((8 : ℕ).factorial * (1200 * C₀) ^ 8)) + 2 * (8 : ℕ).factorial + 4

lemma envoOldC_ge {C₀ : ℝ} (hC₀ : 1 ≤ C₀) : 4 ≤ envoOldC C₀ ∧ 2 * ((8 : ℕ).factorial : ℝ) ≤ envoOldC C₀ ∧
    2 * (envoE * ((8 : ℕ).factorial * (1200 * C₀) ^ 8)) ≤ envoOldC C₀ := by
  have hE := envo_one_le_E
  have h1 : 0 ≤ 2 * (envoE * ((8 : ℕ).factorial * (1200 * C₀) ^ 8)) := by positivity
  have h2 : (0 : ℝ) ≤ 2 * (8 : ℕ).factorial := by positivity
  unfold envoOldC
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **The envelope pays for the powers of `R` and of the load.** -/
lemma envo_old_num {C₀ R B K N s : ℝ} {D r : ℕ} (hC₀ : 1 ≤ C₀) (hR : envoOldC C₀ ≤ R) (hB : 1 ≤ B) (hK : 0 ≤ K)
    (hD : 300 ≤ D) (hs : 0 ≤ s) (hr : r ≤ 8) (hN1 : 1 ≤ N) (hN : N ≤ 1200 * R ^ 2 * (1 + s)) :
    envoE * ((8 : ℕ).factorial * K) * (N * (C₀ * (R ^ 13 * B))) ^ r ≤ B ^ 8 * (R ^ D * (1 + s) ^ D * K / 2) := by
  obtain ⟨h4, -, hRc⟩ := envoOldC_ge hC₀
  have hR1 : 1 ≤ R := by linarith
  have hE := envo_one_le_E
  have hs1 : 1 ≤ 1 + s := by linarith
  have h1 : 1 ≤ N * (C₀ * (R ^ 13 * B)) := by
    have := one_le_pow₀ (n := 13) hR1
    exact one_le_mul_of_one_le_of_one_le hN1 (one_le_mul_of_one_le_of_one_le hC₀ (one_le_mul_of_one_le_of_one_le this hB))
  have h2 : (N * (C₀ * (R ^ 13 * B))) ^ r ≤ (1200 * R ^ 2 * (1 + s) * (C₀ * (R ^ 13 * B))) ^ 8 := by
    refine (pow_le_pow_right₀ h1 hr).trans (pow_le_pow_left₀ (by linarith) ?_ 8)
    exact mul_le_mul_of_nonneg_right hN (by positivity)
  have h3 : R ^ 120 * R ≤ R ^ D := by
    rw [← pow_succ]; exact pow_le_pow_right₀ hR1 (by omega)
  have h5 : (1 + s) ^ 8 ≤ (1 + s) ^ D := pow_le_pow_right₀ hs1 (by omega)
  have hP : 0 ≤ envoE * ((8 : ℕ).factorial * K) := by positivity
  calc envoE * ((8 : ℕ).factorial * K) * (N * (C₀ * (R ^ 13 * B))) ^ r
      ≤ envoE * ((8 : ℕ).factorial * K) * (1200 * R ^ 2 * (1 + s) * (C₀ * (R ^ 13 * B))) ^ 8 :=
        mul_le_mul_of_nonneg_left h2 hP
    _ = B ^ 8 * (R ^ 120 * (2 * (envoE * ((8 : ℕ).factorial * (1200 * C₀) ^ 8))) * (1 + s) ^ 8 * K / 2) := by ring
    _ ≤ B ^ 8 * (R ^ 120 * R * (1 + s) ^ 8 * K / 2) := by
        gcongr
        exact hRc.trans hR
    _ ≤ B ^ 8 * (R ^ D * (1 + s) ^ D * K / 2) := by gcongr

/-- Number of sites and bonds of a label. -/
lemma envo_count {X b s R : ℕ} (hR : 1 ≤ R) (hX : X ≤ s * (16 * R + 1) ^ 2) (hb : b ≤ 2 * X) :
    (X + b + 1 : ℝ) ≤ 1200 * (R : ℝ) ^ 2 * (1 + s) := by
  have h1 : (16 * R + 1) ^ 2 ≤ 289 * R ^ 2 := by nlinarith
  have h2 : X ≤ s * (289 * R ^ 2) := hX.trans (Nat.mul_le_mul_left _ h1)
  have h3 : 1 ≤ R ^ 2 := Nat.one_le_pow _ _ hR
  have h4 : X + b + 1 ≤ 1200 * R ^ 2 * (1 + s) := by nlinarith
  exact_mod_cast h4

end PCMMassGap
