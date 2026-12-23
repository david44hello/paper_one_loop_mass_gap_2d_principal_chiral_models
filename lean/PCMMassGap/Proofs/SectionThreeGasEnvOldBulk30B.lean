-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvOldMask30B
import Mathlib

/-!
# Section 3, the gas of one step: envelope of the old errors with a bulk label
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

/-- Bonds inside a lattice graph. -/
noncomputable def envoBonds (X : Finset LatticeSite) : Finset LatticeBond :=
  (X ×ˢ (Finset.univ : Finset Bool)).filter fun e : LatticeBond => latBondTip e ∈ X

lemma envoBonds_mem {X : Finset LatticeSite} {e : LatticeBond} : e ∈ envoBonds X ↔ e.1 ∈ X ∧ latBondTip e ∈ X := by
  unfold envoBonds
  rw [Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Finset.mem_univ _⟩, h.2⟩⟩

lemma envoBonds_card (X : Finset LatticeSite) : (envoBonds X).card ≤ 2 * X.card := by
  refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

/-- Directions of the size `t` at every site are allowed in `C8Bound`. -/
lemma envo_flat {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {S : Type} {dist : S → ℝ}
    {t K : ℝ} {dom : Set (S → M.G)} {f : (S → M.G) → ℝ} (h : C8Bound M T dist t dom f K) (ht : 0 < t)
    (hd : ∀ x, 0 ≤ dist x) : C8Bound M T (fun _ => 0) t dom f K :=
  h.mono subset_rfl le_rfl fun x => by
    have h1 : (1 : ℝ) ≤ (1 + dist x) ^ 8 := one_le_pow₀ (by linarith [hd x])
    rw [add_zero, one_pow, mul_one]
    exact ⟨ht.le, le_mul_of_one_le_right ht.le h1⟩

section Label

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

lemma envo_oldB_val {x : TorusSite (m * 𝒟.L)} {X : LatSub (m * 𝒟.L)} {s : Fin (m * 𝒟.L)}
    (hs : IsShort (m * 𝒟.L) 𝒟.R s) (τ : ℝ) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : GasData.Field M m 𝒟.L) :
    𝒟.atomVal m τ Pt V u tag Z (.oldB x X s) =
      𝒟.attach m Pt (𝒟.ang m Pt V u Z) (X.1.image fun z => x + projTorus (m * 𝒟.L) z) *
        (Real.exp (-(𝒟.latGate m Pt (𝒟.spins m Pt V u Z) x X.1 *
          𝒟.S.err.bulk X.1 s (anchoredCfg (𝒟.spins m Pt V u Z) x))) - 1) := by
  change _ * (Real.exp (-(if IsShort (m * 𝒟.L) 𝒟.R s then _ else 0)) - 1) = _
  rw [ite_eq_left hs]

lemma envo_oldB_zero {x : TorusSite (m * 𝒟.L)} {X : LatSub (m * 𝒟.L)} {s : Fin (m * 𝒟.L)}
    (hs : ¬IsShort (m * 𝒟.L) 𝒟.R s ∨ 𝒟.S.err.bulk X.1 s = 0) (τ : ℝ) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : GasData.Field M m 𝒟.L) :
    𝒟.atomVal m τ Pt V u tag Z (.oldB x X s) = 0 := by
  by_cases h : IsShort (m * 𝒟.L) 𝒟.R s
  · rw [envo_oldB_val 𝒟 m h, hs.resolve_left fun h1 => h1 h]
    simp
  · change _ * (Real.exp (-(if IsShort (m * 𝒟.L) 𝒟.R s then _ else 0)) - 1) = _
    rw [ite_eq_right h, neg_zero, Real.exp_zero, sub_self, mul_zero]

/-- The letter of the empty pattern along the family, in the form of `envo_old_D`. -/
lemma envo_oldB_curve {x : TorusSite (m * 𝒟.L)} {X : LatSub (m * 𝒟.L)} {s : Fin (m * 𝒟.L)}
    (hs : IsShort (m * 𝒟.L) 𝒟.R s) (τ : ℝ) {r : ℕ} (v : Fin r → TorusSite m → Fin M.dim → ℝ)
    (z : Fin r → GasData.Field M m 𝒟.L) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : GasData.Field M m 𝒟.L) :
    (fun θ : Fin r → ℝ => 𝒟.atomVal m τ ∅ (moveCfg M 𝒟.T v θ V) u tag (Z + ∑ i, θ i • z i) (.oldB x X s)) =
      fun θ => 𝒟.attach m ∅ (𝒟.envoAng m v z V u Z θ) (X.1.image fun w => x + projTorus (m * 𝒟.L) w) *
        (Real.exp (-((∏ b ∈ envoBonds X.1, chordCut 𝒟.t
          (M.chordDist (𝒟.envoSpin m v z V u Z θ (x + projTorus (m * 𝒟.L) b.1))
            (𝒟.envoSpin m v z V u Z θ (x + projTorus (m * 𝒟.L) (latBondTip b))))) *
          𝒟.S.err.bulk X.1 s fun w => 𝒟.envoSpin m v z V u Z θ (x + projTorus (m * 𝒟.L) w))) - 1) := by
  funext θ
  rw [envo_oldB_val 𝒟 m hs, GasData.envo_latGate_empty]
  rfl

end Label

/-- **Old errors with a bulk label.** The error has `C8Bound`, its mask and the attached profile cost powers of `R` and of
the load. TeX: 1067-1075, O4: Appendix D.1. -/
theorem envo_oldB (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ x X s, 𝒟.LetterBound m (.oldB x X s) := by
  obtain ⟨C₀, hC₀, hOld⟩ := envo_old_D hT ch
  refine (((envo_curve M hM T hT ch K hd0 hd0_lt hσ).and (gas_nums M hM T ch K d0 σ 1 fun _ _ => envoOldC C₀)).and
    (envo_nums M hM T ch K d0 σ 0 (fun _ _ => envoOldC C₀) (fun _ _ => 1) fun _ _ _ => one_pos)).mono
    fun 𝒟 h m _ hm x X s => ?_
  obtain ⟨⟨hcur, hN⟩, hE⟩ := h
  obtain ⟨hc4, hc8, -⟩ := envoOldC_ge hC₀
  have hRC : envoOldC C₀ ≤ 𝒟.R := (le_max_right _ _).trans hN.A_le_R
  have hR1 : (1 : ℝ) ≤ 𝒟.R := by linarith
  have hR1' : 1 ≤ 𝒟.R := by exact_mod_cast hR1
  have ht := hN.t_pos
  have hRt : 0 < (𝒟.R : ℝ) * 𝒟.t := mul_pos (by linarith) ht
  have ht1 : 𝒟.t ≤ 1 := by
    have h1 := hN.small
    rw [pow_one] at h1
    have h2 : 𝒟.t ≤ 𝒟.R * 𝒟.t := le_mul_of_one_le_left ht.le hR1
    have h3 : (𝒟.R : ℝ) * 𝒟.t ≤ max 1 (envoOldC C₀) * (𝒟.R * 𝒟.t) := le_mul_of_one_le_left hRt.le (le_max_left _ _)
    linarith
  -- the norm of the label
  set κ : ℝ := 𝒟.N.errB (X.1, s) with hκ
  have hκ0 : 0 ≤ κ := hE.nrm.errB_nonneg _
  have hs0 : (0 : ℝ) ≤ ((s : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmaj : 𝒟.maj m (.oldB x X s) = (𝒟.R : ℝ) ^ 𝒟.D * (1 + (s : ℕ) : ℝ) ^ 𝒟.D * κ := rfl
  have hpow : (1 : ℝ) ≤ (1 + ((s : ℕ) : ℝ)) ^ 𝒟.D := one_le_pow₀ (by linarith)
  have hRD : (𝒟.R : ℝ) ≤ (𝒟.R : ℝ) ^ 𝒟.D := le_self_pow₀ hR1 (by have := hE.D_ge; omega)
  have hmaj0 : 0 ≤ 𝒟.maj m (.oldB x X s) := by rw [hmaj]; positivity
  by_cases hz : ¬IsShort (m * 𝒟.L) 𝒟.R s ∨ 𝒟.S.err.bulk X.1 s = 0
  · exact 𝒟.envo_bound_zero m hmaj0 fun τ Pt V u tag Z => envo_oldB_zero 𝒟 m hz τ Pt V u tag Z
  push Not at hz
  obtain ⟨hsh, hne⟩ := hz
  have hκ1 : ((8 : ℕ).factorial : ℝ) * κ ≤ 1 := by
    have h1 := hE.nrm.errB_sum {(X.1, (s : ℕ))}
    rw [Finset.sum_singleton] at h1
    have h2 : (1 : ℝ) ≤ Real.exp (classExponent * ((X.1, (s : ℕ)) : Finset LatticeSite × ℕ).2) :=
      Real.one_le_exp (by unfold classExponent; positivity)
    have h3 : κ ≤ errCap 𝒟.H := (le_mul_of_one_le_left hκ0 h2).trans h1
    have h4 : ((8 : ℕ).factorial : ℝ) ≤ max 1 (envoOldC C₀) := by
      have : (0 : ℝ) ≤ (8 : ℕ).factorial := Nat.cast_nonneg _
      exact (by linarith : ((8 : ℕ).factorial : ℝ) ≤ envoOldC C₀).trans (le_max_right _ _)
    exact (mul_le_mul h4 h3 hκ0 (by linarith [Nat.cast_nonneg (α := ℝ) (8 : ℕ).factorial])).trans hE.cap
  have hκ2 : κ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (8 : ℕ).factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 8)
    exact (le_mul_of_one_le_left hκ0 h1).trans hκ1
  have hbd := hE.nrm.errB_bound X.1 s
  rw [hN.T_eq] at hbd
  have hflat : C8Bound M T (fun _ => 0) 𝒟.t {q | SmallOn M (4 * 𝒟.t) X.1 q} (𝒟.S.err.bulk X.1 s) κ :=
    envo_flat hbd ht fun y => by unfold latNorm; positivity
  have hrec : X.1.card ≤ (s : ℕ) * (16 * 𝒟.R + 1) ^ 2 := (hE.cls.err_reg.bulk_shape X.1 s hne).2.2.2.card_le
  constructor
  · -- size
    intro τ _ Pt _ V _ u tag Z
    rw [envo_oldB_val 𝒟 m hsh, hmaj]
    have hgrow : 𝒟.growth m (.oldB x X s) = 0 := rfl
    rw [hgrow, zero_mul, Real.exp_zero, mul_one]
    obtain ⟨g0, g1, g2⟩ := 𝒟.envo_latGate m ht Pt (𝒟.spins m Pt V u Z) x X.1
    obtain ⟨a0, a1⟩ := 𝒟.envo_attach_mem m Pt (𝒟.ang m Pt V u Z) (X.1.image fun z => x + projTorus (m * 𝒟.L) z)
    refine envo_size a0 a1 (K := κ) ?_ hκ2 ?_
    · by_cases hg : 𝒟.latGate m Pt (𝒟.spins m Pt V u Z) x X.1 = 0
      · rw [hg, zero_mul, abs_zero]; exact hκ0
      · rw [abs_mul, abs_of_nonneg g0]
        have h1 := hflat.abs_le (g2 hg)
        calc _ ≤ 1 * κ := mul_le_mul g1 h1 (abs_nonneg _) zero_le_one
          _ = κ := one_mul κ
    · have h1 : 4 ≤ (𝒟.R : ℝ) ^ 𝒟.D * (1 + ((s : ℕ) : ℝ)) ^ 𝒟.D := by
        have h2 : (𝒟.R : ℝ) ^ 𝒟.D ≤ (𝒟.R : ℝ) ^ 𝒟.D * (1 + ((s : ℕ) : ℝ)) ^ 𝒟.D :=
          le_mul_of_one_le_right (by linarith) hpow
        linarith
      have h3 := mul_le_mul_of_nonneg_right h1 hκ0
      linarith
  · -- derivatives
    intro B hB r v z hv hzB V hV u tag Z
    rw [envo_oldB_curve 𝒟 m hsh (4 * 𝒟.t') v z V u tag Z]
    set X' : Finset (TorusSite (m * 𝒟.L)) := X.1.image fun w => x + projTorus (m * 𝒟.L) w with hX'
    have hreg : ∀ y ∈ X', ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L y) Y ≤ 𝒟.R' / 4 → Y ∈ 𝒟.supp m (.oldB x X s) := by
      intro y hy Y hY
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      exact 𝒟.envo_mem_supp m (Finset.mem_image_of_mem (fun w => blockOfFine m 𝒟.L (x + projTorus (m * 𝒟.L) w)) hw)
        (hY.trans (Nat.div_le_self _ _))
    obtain ⟨⟨D₁, hD₁, hc1⟩, hc2⟩ := hcur m hm X' _ hreg B hB r v z hv hzB V hV u Z
    have key := fun (D : ℝ) (hD : 0 ≤ D) (hc : ∀ y ∈ X', 𝒟.EnvoCurve m v z V u Z y D) =>
      hOld 𝒟 hN.T_eq ht ht1 hRt m v z V u Z (fun w => x + projTorus (m * 𝒟.L) w) X' X.1 (envoBonds X.1) Prod.fst
        latBondTip (fun w hw => Finset.mem_image_of_mem _ hw) (fun b hb => envoBonds_mem.mp hb) (𝒟.S.err.bulk X.1 s) κ {q | SmallOn M (4 * 𝒟.t) X.1 q} hκ0 hκ1 hflat
        (hE.cls.err_reg.bulk_local X.1 s)
        (fun q hq e he1 he2 => (hq e (envoBonds_mem.mpr ⟨he1, he2⟩)).trans_lt (by linarith)) D hD hc
    refine envo_finish ⟨_, _, key D₁ (by linarith) hc1⟩ fun hr => ⟨_, _, key _ (by positivity) (hc2 hr), ?_⟩
    have hgrow : 𝒟.growth m (.oldB x X s) = 0 := rfl
    rw [hgrow, zero_mul, Real.exp_zero, mul_one, hmaj]
    have h1 : (0 : ℝ) ≤ X'.card := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (envoBonds X.1).card := Nat.cast_nonneg _
    have h3 : (X'.card : ℝ) ≤ X.1.card := Nat.cast_le.mpr Finset.card_image_le
    have h4 := envo_count hR1' hrec (envoBonds_card _)
    exact envo_old_num hC₀ hRC hB hκ0 hE.D_ge hs0 hr (by linarith) (by linarith)

end PCMMassGap
