-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexWindow30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexCut30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexChord30B
import Mathlib

/-!
# Section 3, the gas of one step: from a small exponent to the envelope of a letter

`envv_letterBound`: a letter `exp(-χ w) - 1` at one coarse site satisfies `LetterBound`, if its exponent `w` has eight
derivatives of size `a` in the window. A general pattern is the case of no directions.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- No directions: the configuration does not move. -/
lemma envv_move_none {S : Type*} (v : Fin 0 → S → Fin M.dim → ℝ) (θ : Fin 0 → ℝ) (V : S → M.G) :
    moveCfg M T v θ V = V := by
  funext x
  have h : (fun a => ∑ i : Fin 0, θ i * v i x a) = (0 : Fin M.dim → ℝ) := by
    funext a; rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
  unfold moveCfg
  rw [h, expG_zero, one_mul]

/-- What an exponent has to satisfy: eight derivatives of size `a` as soon as the angles near the block are small, and,
for patterns whose seeds are far, the spins there form a window and the chords are at most the cutoff. -/
def GasData.ExpJet {σ : ℝ} (𝒟 : GasData M σ) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (m : ℕ)
    [NeZero m] (Y₀ : TorusSite m) (Pt : Finset (Seed m 𝒟.L)) (τ a : ℝ) (w : TorusConfig M m → TorusConfig M (m * 𝒟.L) →
      (TorusSite m → Fin 𝒟.L × Fin 𝒟.L) → GasData.Field M m 𝒟.L → ℝ) : Prop :=
  ∀ (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : (Fin r → ℝ) → GasData.Field M m 𝒟.L) (D : ℝ), 0 ≤ D →
    (∀ x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R), EnvJet (fun θ => 𝒟.ang m Pt (moveCfg M T v θ V) u (Z θ) x) 0 D 𝒟.envSize) →
    (𝒟.EnvFar m Pt Y₀ → (∃ y, EnvWin T (fun θ => moveCfg M T v θ V)
        (fun θ => 𝒟.spins m Pt (moveCfg M T v θ V) u (Z θ)) (fun θ => 𝒟.ang m Pt (moveCfg M T v θ V) u (Z θ))
          y Y₀ 𝒟.envRad 0 D 𝒟.envSize) ∧
      ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), ∀ Y d, 𝒟.L * torusSiteDist m Y Y₀ ≤ 𝒟.R + 100 * 𝒟.L →
        torusBondChord M m (moveCfg M T v θ V) (Y, d) ≤ τ) →
    EnvJet (fun θ => w (moveCfg M T v θ V) u tag (Z θ)) 0 D a

/-- **From exponents to letters.** -/
theorem envv_letterBound (hT : IsLieFrame M T) (ch : LieChart M T) : ∃ A₀ r₂ : ℝ, 1 ≤ A₀ ∧ 0 < r₂ ∧
    ∀ {σ : ℝ} (𝒟 : GasData M σ) {B A c : ℝ} {n : ℕ}, 𝒟.EnvNums T B A c n → A₀ ≤ A → 10 ≤ n →
    ∀ (m : ℕ) [NeZero m], 𝒟.MeanAlong m → ∀ (α : Atom m 𝒟.L) (Y₀ : TorusSite m), 𝒟.raw m α = {Y₀} →
      𝒟.growth m α = 0 → ∀ {a : ℝ}, 0 < a → a ≤ r₂ → A₀ * ((𝒟.R : ℝ) ^ 624 * a) ≤ 𝒟.maj m α →
      ∀ w : ℝ → Finset (Seed m 𝒟.L) → TorusConfig M m → TorusConfig M (m * 𝒟.L) →
          (TorusSite m → Fin 𝒟.L × Fin 𝒟.L) → GasData.Field M m 𝒟.L → ℝ,
        (∀ τ Pt V u tag Z, 𝒟.atomVal m τ Pt V u tag Z α =
          Real.exp (-(𝒟.cutOn m (𝒟.blockBall m Y₀ (2 * 𝒟.R)) (𝒟.ang m Pt V u Z) * w τ Pt V u tag Z)) - 1) →
        (∀ τ, τ = 𝒟.t' ∨ τ = 4 * 𝒟.t' → ∀ Pt, 𝒟.Free m Pt α → 𝒟.ExpJet T m Y₀ Pt τ a (w τ Pt)) →
        𝒟.Free m ∅ α → 𝒟.LetterBound m α := by
  obtain ⟨C₀, hC₀, hwin⟩ := envv_win hT ch
  obtain ⟨r₂, Cl, hr₂, hCl, hlet⟩ := envv_letter M
  refine ⟨2 * Cl + 100 * C₀, r₂, by linarith, hr₂, ?_⟩
  intro σ 𝒟 B A c n hN hA hn m _ hmean α Y₀ hraw hgrow a ha har hmaj w hval hexp hfree₀
  have hR1 : (1 : ℝ) ≤ 𝒟.R := hN.one_le_A.trans hN.A_le_R
  have hR0 : (0 : ℝ) < 𝒟.R := by linarith
  have ht := hN.t_pos
  have hRt : 0 < 𝒟.R * 𝒟.t := mul_pos hR0 ht
  have hClR : Cl ≤ 𝒟.R := by have := hN.A_le_R; linarith
  have hsupp : ∀ Y, Y ∈ 𝒟.supp m α ↔ torusSiteDist m Y₀ Y ≤ 𝒟.R' := fun Y => 𝒟.envv_mem_supp m hraw
  have hRnat : 1000000 * 𝒟.L ≤ 𝒟.R := by have := hN.rng; unfold kernelRange at this; omega
  have hLpos : 0 < 𝒟.L := NeZero.pos _
  have hnear : ∀ Y (d : Bool), 𝒟.L * torusSiteDist m Y Y₀ ≤ 𝒟.R + 100 * 𝒟.L →
      Y ∈ 𝒟.supp m α ∧ Y + bondStep m d ∈ 𝒟.supp m α := by
    intro Y d hY
    have h1 : 6 * torusSiteDist m Y Y₀ ≤ 𝒟.R + 100 * 𝒟.L := (Nat.mul_le_mul_right _ hN.six_le).trans hY
    have h2 := hN.R_le
    have h3 : torusSiteDist m Y Y₀ + 1 ≤ 𝒟.R' := by omega
    refine ⟨(hsupp Y).mpr ?_, (hsupp _).mpr ?_⟩
    · rw [torusSiteDist_symm]; omega
    · have h4 := torusSiteDist_triangle m Y₀ Y (Y + bondStep m d)
      have h5 := spin_dist_step m Y d
      rw [torusSiteDist_symm m Y₀ Y] at h4
      omega
  have hsize : 𝒟.envSize = (𝒟.R : ℝ) ^ 9 * (𝒟.R * 𝒟.t) := by unfold GasData.envSize; ring
  -- the letter as soon as the angles are controlled
  have key : ∀ {r : ℕ} (ξ : (Fin r → ℝ) → TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) (w' : (Fin r → ℝ) → ℝ) (D : ℝ), 0 ≤ D →
      (∀ x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R), ContinuousAt (fun θ => ξ θ x) 0) →
      ((∀ x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R), ∑ a, ξ 0 x a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2) →
        (∀ x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R), EnvJet (fun θ => ξ θ x) 0 D 𝒟.envSize) ∧ EnvJet w' 0 D a) →
      EnvJet (fun θ => Real.exp (-(𝒟.cutOn m (𝒟.blockBall m Y₀ (2 * 𝒟.R)) (ξ θ) * w' θ)) - 1) 0
        ((𝒟.R : ℝ) ^ 77 * D) (Cl * a) := by
    intro r ξ w' D hD hcont hjet
    have hrate : Cl * ((𝒟.R : ℝ) ^ 9) ^ 8 * ((𝒟.blockBall m Y₀ (2 * 𝒟.R)).card + 1) * D ≤ (𝒟.R : ℝ) ^ 77 * D := by
      refine mul_le_mul_of_nonneg_right ?_ hD
      have h1 : ((𝒟.blockBall m Y₀ (2 * 𝒟.R)).card : ℝ) + 1 ≤ (𝒟.R : ℝ) ^ 4 := by
        exact_mod_cast 𝒟.envv_ball_card m hN.rng
      calc Cl * ((𝒟.R : ℝ) ^ 9) ^ 8 * ((𝒟.blockBall m Y₀ (2 * 𝒟.R)).card + 1)
          ≤ 𝒟.R * ((𝒟.R : ℝ) ^ 9) ^ 8 * (𝒟.R : ℝ) ^ 4 := by gcongr
        _ = _ := by ring
    by_cases hall : ∀ x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R), ∑ a, ξ 0 x a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2
    · obtain ⟨h1, h2⟩ := hjet hall
      refine envv_jet_mono (by positivity) hrate le_rfl
        (hlet 𝒟 m _ 0 ξ w' D ((𝒟.R : ℝ) ^ 9) a hD (one_le_pow₀ hR1) hRt (fun x hx => ?_) hall ha har h2)
      rw [← hsize]; exact h1 x hx
    · push Not at hall
      obtain ⟨x, hx, hbig⟩ := hall
      refine envv_jet_mono (by positivity) le_rfl (by positivity)
        (envv_letter_zero 𝒟 m _ 0 ξ w' (D := (𝒟.R : ℝ) ^ 77 * D) (by positivity) hRt hx (hcont x hx) hbig)
  have hfin : Cl * a ≤ 𝒟.maj m α / 2 := by
    have h1 : (1 : ℝ) ≤ (𝒟.R : ℝ) ^ 624 := one_le_pow₀ hR1
    have h2 : 2 * (Cl * a) ≤ (2 * Cl + 100 * C₀) * ((𝒟.R : ℝ) ^ 624 * a) := by
      calc 2 * (Cl * a) = 2 * Cl * (1 * a) := by ring
        _ ≤ 2 * Cl * ((𝒟.R : ℝ) ^ 624 * a) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  constructor
  · -- a general pattern of seeds
    intro τ hτ Pt hfree V hV u tag Z
    let v₀ : Fin 0 → TorusSite m → Fin M.dim → ℝ := fun i => i.elim0
    have hτ4 : τ ≤ 4 * 𝒟.t' := by rcases hτ with h | h <;> rw [h] <;> linarith [hN.t'_pos]
    have hmv : ∀ θ : Fin 0 → ℝ, moveCfg M T v₀ θ V = V := fun θ => envv_move_none v₀ θ V
    have hangle : (∀ x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R), ∑ a, 𝒟.ang m Pt V u Z x a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2) →
        ∀ x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R),
          EnvJet (fun θ : Fin 0 → ℝ => 𝒟.ang m Pt (moveCfg M T v₀ θ V) u Z x) 0 1 𝒟.envSize := by
      intro hall x hx
      simp only [hmv]
      refine envv_jet_const zero_le_one _ ?_
      have h1 : ‖𝒟.ang m Pt V u Z x‖ ≤ 2 * (𝒟.R * 𝒟.t) := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
        rw [Real.norm_eq_abs]
        refine abs_le_of_sq_le_sq ?_ (by positivity)
        have h2 := Finset.single_le_sum (f := fun a => 𝒟.ang m Pt V u Z x a ^ 2) (fun a _ => sq_nonneg _)
          (Finset.mem_univ a)
        nlinarith [hall x hx, sq_nonneg (𝒟.R * 𝒟.t)]
      refine h1.trans ?_
      rw [hsize]
      refine mul_le_mul_of_nonneg_right ?_ hRt.le
      have h3 : (2 : ℝ) ≤ 𝒟.R := by have := hN.A_le_R; linarith
      exact h3.trans (le_self_pow₀ hR1 (by norm_num))
    have h := key (r := 0) (fun θ => 𝒟.ang m Pt (moveCfg M T v₀ θ V) u Z)
      (fun θ => w τ Pt (moveCfg M T v₀ θ V) u tag Z) 1 zero_le_one
      (fun x _ => by simp only [hmv]; exact continuousAt_const) (fun hall => by
        simp only [hmv] at hall
        refine ⟨hangle hall, hexp τ hτ Pt hfree 0 v₀ V u tag (fun _ => Z) 1 zero_le_one (hangle hall) fun hfar => ?_⟩
        have hch : ∀ Y d, 𝒟.L * torusSiteDist m Y Y₀ ≤ 𝒟.R + 100 * 𝒟.L → torusBondChord M m V (Y, d) ≤ τ :=
          fun Y d hY => hV (Y, d) (hnear Y d hY).1 (hnear Y d hY).2 (𝒟.envv_bond_notMem m hN.rng hfar hY d)
        refine ⟨hwin 𝒟 hN (by linarith) hn m hfar 0 v₀ V u (fun _ => Z) (B' := 0) le_rfl
          (fun Y d hY => (hch Y d hY).trans hτ4) (fun i => i.elim0) (by simp) (hangle hall), ?_⟩
        refine Eventually.of_forall fun θ Y d hY => ?_
        rw [hmv]; exact hch Y d hY)
    have h1 := envv_jet_size h
    simp only [hmv, Real.norm_eq_abs] at h1
    rw [hval, hgrow, zero_mul, Real.exp_zero, mul_one]
    exact h1.trans hfin
  · -- derivatives for the empty pattern
    intro B' hB' r v z hv hz V hV u tag Z
    rw [hN.T_eq]
    obtain ⟨D, hD, hDC, hD8, hcont, hang⟩ := envv_ang 𝒟 hN (by linarith) hC₀ m hmean hsupp hB' r v z hv hz V hV u Z
    have hmv0 : moveCfg M T v 0 V = V := moveCfg_zero v V
    have hz0 : Z + ∑ i, (0 : Fin r → ℝ) i • z i = Z := by simp
    have hstrict : ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), ∀ e ∈ {e : TorusBond m | bondEnd1 e ∈ 𝒟.supp m α ∧ bondEnd2 e ∈ 𝒟.supp m α},
        torusBondChord M m (moveCfg M T v θ V) e ≤ 4 * 𝒟.t' :=
      envv_chord_moved ch v V _ fun e he => hV e he.1 he.2
    have h := key (r := r) (fun θ => 𝒟.ang m ∅ (moveCfg M T v θ V) u (Z + ∑ i, θ i • z i))
      (fun θ => w (4 * 𝒟.t') ∅ (moveCfg M T v θ V) u tag (Z + ∑ i, θ i • z i)) D hD hcont (fun hall => by
        simp only [hmv0, hz0] at hall
        refine ⟨hang hall, hexp _ (Or.inr rfl) ∅ hfree₀ r v V u tag _ D hD (hang hall) fun hfar => ⟨?_, ?_⟩⟩
        · refine hwin 𝒟 hN (by linarith) hn m hfar r v V u _ (B' := B') (by linarith) (fun Y d hY => ?_)
            (fun i Y a hY => ?_) hDC (hang hall)
          · exact (hV (Y, d) (hnear Y d hY).1 (hnear Y d hY).2).le
          · refine abs_le_of_sq_le_sq ?_ (mul_nonneg hN.t'_pos.le (by linarith))
            exact (Finset.single_le_sum (f := fun a => v i Y a ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a)).trans
              (hv i Y (hnear Y false hY).1)
        · filter_upwards [hstrict] with θ hθ Y d hY
          exact hθ (Y, d) ⟨(hnear Y d hY).1, (hnear Y d hY).2⟩)
    have hfun : (fun θ : Fin r → ℝ => 𝒟.atomVal m (4 * 𝒟.t') ∅ (moveCfg M T v θ V) u tag (Z + ∑ i, θ i • z i) α) =
        fun θ => Real.exp (-(𝒟.cutOn m (𝒟.blockBall m Y₀ (2 * 𝒟.R))
          (𝒟.ang m ∅ (moveCfg M T v θ V) u (Z + ∑ i, θ i • z i)) *
            w (4 * 𝒟.t') ∅ (moveCfg M T v θ V) u tag (Z + ∑ i, θ i • z i))) - 1 := funext fun θ => hval _ _ _ _ _ _
    rw [hfun]
    refine ⟨h.1, fun hr => ?_⟩
    rw [hgrow, zero_mul, Real.exp_zero, mul_one]
    refine (envv_jet_mixed hr h).trans ?_
    have hbase : (𝒟.R : ℝ) ^ 77 * D ≤ (𝒟.R : ℝ) ^ 78 * B' := by
      calc (𝒟.R : ℝ) ^ 77 * D ≤ (𝒟.R : ℝ) ^ 77 * (𝒟.R * B') := mul_le_mul_of_nonneg_left (hD8 hr) (by positivity)
        _ = _ := by ring
    have hone : 1 ≤ (𝒟.R : ℝ) ^ 78 * B' := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR1) hB'
    have hpow : ((𝒟.R : ℝ) ^ 77 * D) ^ r ≤ (𝒟.R : ℝ) ^ 624 * B' ^ 8 := by
      calc _ ≤ ((𝒟.R : ℝ) ^ 78 * B') ^ r := pow_le_pow_left₀ (by positivity) hbase r
        _ ≤ ((𝒟.R : ℝ) ^ 78 * B') ^ 8 := pow_le_pow_right₀ hone hr
        _ = _ := by rw [mul_pow, ← pow_mul]
    have hB8 : 0 ≤ B' ^ 8 := by positivity
    calc _ ≤ (𝒟.R : ℝ) ^ 624 * B' ^ 8 * (Cl * a) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = B' ^ 8 * (Cl * ((𝒟.R : ℝ) ^ 624 * a)) := by ring
      _ ≤ B' ^ 8 * (𝒟.maj m α / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hB8
          have h2 : 2 * Cl * ((𝒟.R : ℝ) ^ 624 * a) ≤ (2 * Cl + 100 * C₀) * ((𝒟.R : ℝ) ^ 624 * a) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith

end PCMMassGap
