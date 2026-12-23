-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitCoarse30B
import Mathlib

/-!
# Section 3, the canonical orbit: packets and kinetic energy as functions of the coarse field

Expansions of the lists of packets and of the output kinetic energy in the coarse field, with their quadratic leading parts.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

section Packets

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {σ : ℝ}

/-- Affine weight `r . s` of a pair of displacements. -/
def dotP (p : LatticeSite × LatticeSite) : ℝ := ((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ)

/-- Length of a pair of displacements. -/
noncomputable def pLen (p : LatticeSite × LatticeSite) : ℝ := latDist p.1 0 + latDist p.2 0

lemma pLen_nonneg (p : LatticeSite × LatticeSite) : 0 ≤ pLen p := add_nonneg (latDist_nonneg_oc _ _) (latDist_nonneg_oc _ _)

/-- Two lists of packets with a pair norm and a decay rate `ρ`. -/
structure QI (σ β ρ : ℝ) where
  A : ℝ
  hA : 0 ≤ A
  c : FullQuadCoeffSpace σ
  c' : FullQuadCoeffSpace σ
  cap : ∀ S : Finset (LatticeSite × LatticeSite),
    ∑ p ∈ S, pairNorm A (c.coeff p, c'.coeff p) * ((1 + |dotP p|) * Real.exp (ρ * (pLen p + 1))) ≤ β

/-- Frame of one packet. -/
noncomputable def cfrQ (σ β ρ₁ : ℝ) (d : ℕ) {ρ : ℝ} (_hρ : 0 ≤ ρ) :
    Frame (QI σ β ρ₁ × (LatticeSite × LatticeSite)) (CLeg d) where
  A x := x.1.A
  w x y := max 1 (cwt ρ y * Real.exp (-(ρ * (pLen x.2 + 1))))
  hA x := x.1.hA
  hw _ _ := le_max_left _ _

/-- A relative coordinate at a displacement that is not longer than the packet. -/
lemma uRelQC (hT : IsLieFrame M T) {β ρ₁ ρ : ℝ} (hρ : 0 ≤ ρ)
    (z : LatticeSite × LatticeSite → LatticeSite) (hz : ∀ p, latDist 0 (z p) ≤ pLen p + 1) (a : Fin M.dim) :
    UT (cfrQ σ β ρ₁ M.dim hρ) 6 fun x Y =>
      (relCoord M T (cfgC T Y) (z x.2) a, relCoord M T (cfgC T Y) (z x.2) a) := by
  have hexp : ∀ z : LatticeSite × LatticeSite → LatticeSite, (∀ p, latDist 0 (z p) ≤ pLen p + 1) →
      UM (cfrQ σ β ρ₁ M.dim hρ) 6 fun x Y =>
        (expMat T fun a => Y (z x.2, a), expMat T fun a => Y (z x.2, a)) := fun z hz k =>
    UT.comp (hasPoly_expMat T 6 k) (fun a => UT.leg (K := 1) (by norm_num)
      (l := fun x : QI σ β ρ₁ × (LatticeSite × LatticeSite) => ((z x.2, a) : CLeg M.dim)) fun x => by
        refine max_le le_rfl ?_
        unfold cwt
        rw [← Real.exp_add]
        refine Real.exp_le_one_iff.mpr ?_
        have := mul_le_mul_of_nonneg_left (hz x.2) hρ
        change ρ * latDist 0 (z x.2) + _ ≤ 0
        linarith) fun a x => rfl
  have h1 := hexp z hz
  have h0 := hexp (fun _ => (0, 0)) fun p => by
    have : latDist 0 (0, 0) = 0 := latDist_self_oc 0
    rw [this]; linarith [pLen_nonneg p]
  have h2 := (h1.mul h0.conjTranspose).sub (UM.const (1 : MatM M))
  refine (UM.frobInner (UM.const (T a)) h2).congr fun x Y => ?_
  unfold relCoord cfgC
  simp only [hT.rho_expG_eq]

lemma latDist_zero_squareSym (g : Fin 8) (r : LatticeSite) : latDist 0 (squareSym g r) = latDist r 0 := by
  rw [latDist_symm_oc, latDist_squareSym]

/-- One packet, divided by its affine weight. -/
lemma uPacketC (hT : IsLieFrame M T) {β ρ₁ ρ : ℝ} (hρ : 0 ≤ ρ) :
    UT (cfrQ σ β ρ₁ M.dim hρ) 6 fun x Y =>
      ((1 + |dotP x.2|)⁻¹ * quadPacket M T (cfgC T Y) x.2, (1 + |dotP x.2|)⁻¹ * quadPacket M T (cfgC T Y) x.2) := by
  have hr := fun (g : Fin 8) a => uRelQC (T := T) (σ := σ) (β := β) (ρ₁ := ρ₁) hT hρ (fun p => squareSym g p.1)
    (fun p => by rw [latDist_zero_squareSym]; unfold pLen; linarith [latDist_nonneg_oc p.2 0]) a
  have hs := fun (g : Fin 8) a => uRelQC (T := T) (σ := σ) (β := β) (ρ₁ := ρ₁) hT hρ (fun p => squareSym g p.2)
    (fun p => by rw [latDist_zero_squareSym]; unfold pLen; linarith [latDist_nonneg_oc p.1 0]) a
  have he := fun (e : {e // e ∈ unitSteps2D}) a => uRelQC (T := T) (σ := σ) (β := β) (ρ₁ := ρ₁) hT hρ (fun _ => e.1)
    (fun p => by
      have h1 : latDist 0 e.1 ≤ 1 := by
        have : ∀ e ∈ unitSteps2D, latDist 0 e ≤ 1 := by
          intro e he
          have h2 : |e.1| + |e.2| ≤ 1 := by revert e; decide
          unfold latDist
          simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, abs_neg]
          exact_mod_cast h2
        exact this e.1 e.2
      linarith [pLen_nonneg p]) a
  have h1 := (UT.fsum fun g : Fin 8 => UT.fsum fun a : Fin M.dim => (hr g a).mul (hs g a)).rmul (1 / 8)
  have h2 := (UT.fsum fun e : {e // e ∈ unitSteps2D} => UT.fsum fun a : Fin M.dim => (he e a).mul (he e a)).rmul (1 / 4)
  have hk : ∀ p : LatticeSite × LatticeSite, 0 < 1 + |dotP p| := fun p => by have := abs_nonneg (dotP p); linarith
  have h3 := (h1.cmul (c := fun x => ((1 + |dotP x.2|)⁻¹, (1 + |dotP x.2|)⁻¹)) (K := 1) fun x => by
    rw [pairNorm_diag, abs_of_pos (inv_pos.mpr (hk x.2))]
    exact inv_le_one_of_one_le₀ (by have := abs_nonneg (dotP x.2); linarith)).sub
    (h2.cmul (c := fun x => ((1 + |dotP x.2|)⁻¹ * dotP x.2, (1 + |dotP x.2|)⁻¹ * dotP x.2)) (K := 1) fun x => by
      rw [pairNorm_diag, abs_mul, abs_of_pos (inv_pos.mpr (hk x.2)), inv_mul_le_iff₀ (hk x.2)]
      linarith)
  refine h3.congr fun x Y => ?_
  have hsum : ∀ f : LatticeSite → ℝ, ∑ e : {e // e ∈ unitSteps2D}, f e.1 = ∑ e ∈ unitSteps2D, f e := fun f =>
    Finset.sum_coe_sort unitSteps2D f
  unfold quadPacket compS
  ext
  · simp only [Prod.fst_sub, Prod.fst_mul, Prod.fst_sum]
    rw [hsum fun e => ∑ a, relCoord M T (cfgC T Y) e a * relCoord M T (cfgC T Y) e a]
    simp only [sq, dotP]; ring
  · simp only [Prod.snd_sub, Prod.snd_mul, Prod.snd_sum]
    rw [hsum fun e => ∑ a, relCoord M T (cfgC T Y) e a * relCoord M T (cfgC T Y) e a]
    simp only [sq, dotP]; ring

/-- **Expansion of a list of packets.** -/
theorem uQuadC (hT : IsLieFrame M T) {β ρ₁ ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : 7 * ρ ≤ ρ₁) :
    UT (cfr M.dim (fun x : QI σ β ρ₁ => x.A) (fun x => x.hA) hρ) 6 fun x Y =>
      (evalQuad T x.c (fun _ => True) (cfgC T Y), evalQuad T x.c' (fun _ => True) (cfgC T Y)) := by
  have h2 := UT.ksum' (Φ := cfr M.dim (fun x : QI σ β ρ₁ => x.A) (fun x => x.hA) hρ)
    (uPacketC (T := T) (σ := σ) (β := β) (ρ₁ := ρ₁) hT hρ)
    (fun x (p : LatticeSite × LatticeSite) => (x, p))
    (fun x p => x.c.coeff p * (1 + |dotP p|)) (fun x p => x.c'.coeff p * (1 + |dotP p|))
    (fun x p => Real.exp (ρ * (pLen p + 1))) (fun x p => rfl)
    (fun x p => Real.one_le_exp (mul_nonneg hρ (by linarith [pLen_nonneg p])))
    (fun x p l => by
      change cwt ρ l ≤ Real.exp (ρ * (pLen p + 1)) * max 1 (cwt ρ l * Real.exp (-(ρ * (pLen p + 1))))
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le)
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
    (K := β) (fun x S => by
      refine le_trans (Finset.sum_le_sum fun p _ => ?_) (x.cap S)
      have e : (((x.c.coeff p * (1 + |dotP p|), x.c'.coeff p * (1 + |dotP p|)) : RPair)) =
          (1 + |dotP p|) • ((x.c.coeff p, x.c'.coeff p) : RPair) := by ext <;> simp [mul_comm]
      have hk : 0 ≤ 1 + |dotP p| := by have := abs_nonneg (dotP p); linarith
      change pairNorm x.A _ * _ ≤ _
      rw [e, pairNorm_smul, abs_of_nonneg hk, exp_pow_seven, mul_comm (1 + |dotP p|), mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hk) (pairNorm_nonneg x.hA _)
      have := mul_le_mul_of_nonneg_right hρ₁ (show 0 ≤ pLen p + 1 by linarith [pLen_nonneg p])
      linarith)
  refine h2.congr fun x Y => ?_
  have hκ : ∀ p : LatticeSite × LatticeSite, (1 + |dotP p|) ≠ 0 := fun p => by have := abs_nonneg (dotP p); positivity
  unfold evalQuad
  refine Prod.ext (tsum_congr fun p => ?_) (tsum_congr fun p => ?_)
  · simp only [ite_true]
    rw [mul_assoc, mul_inv_cancel_left₀ (hκ p)]
  · simp only [ite_true]
    rw [mul_assoc, mul_inv_cancel_left₀ (hκ p)]

/-! ### Leading parts -/

/-- Leading part of a packet. -/
noncomputable def dPacket (Y : CLeg M.dim → ℝ) (p : LatticeSite × LatticeSite) : ℝ :=
  (1 / 8 : ℝ) * ∑ g : Fin 8, ∑ a, dY Y (squareSym g p.1) a * dY Y (squareSym g p.2) a -
    dotP p * ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, ∑ a, dY Y e a ^ 2)

/-- Leading part of a list of packets. -/
noncomputable def leadQ (c : FullQuadCoeffSpace σ) (Y : CLeg M.dim → ℝ) : ℝ := ∑' p, c.coeff p * dPacket Y p

lemma leadQ_smul (c : FullQuadCoeffSpace σ) (t : ℝ) (Y : CLeg M.dim → ℝ) :
    leadQ c (fun y => t * Y y) = t ^ 2 * leadQ c Y := by
  unfold leadQ
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  have h1 : ∀ z a, dY (fun y => t * Y y) z a = t * dY Y z a := fun z a => by unfold dY; ring
  have h2 : dPacket (fun y => t * Y y) p = t ^ 2 * dPacket Y p := by
    unfold dPacket
    simp only [h1, mul_pow, ← Finset.mul_sum]
    have h3 : ∀ x y : ℝ, t * x * (t * y) = t ^ 2 * (x * y) := fun x y => by ring
    simp only [h3, ← Finset.mul_sum]; ring
  rw [h2]; ring

variable {D : (CLeg M.dim → ℝ) → Prop}

/-- Product rule for two factors that agree to first order. -/
lemma UO.mul_sub {Λ Y : Type} {D : (Λ → ℝ) → Prop} {w : Y → Λ → ℝ} {f g f' g' : Y → (Λ → ℝ) → ℝ}
    (hf : UO D w 1 f) (hg' : UO D w 1 g') (hff : UO D w 2 fun y ζ => f y ζ - f' y ζ)
    (hgg : UO D w 2 fun y ζ => g y ζ - g' y ζ) : UO D w 3 fun y ζ => f y ζ * g y ζ - f' y ζ * g' y ζ :=
  ((hf.mul hgg).add ((hff.mul hg').mono (by norm_num))).congr fun y ζ _ _ => by ring

/-- **Lowest order of a list of packets.** -/
theorem quadC_lead (hT : IsLieFrame M T) (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) :
    UO D w1 3 fun (_ : Unit) Y => evalQuad T c (fun _ => True) (cfgC T Y) - leadQ c Y := by
  have hrel := fun a => relC_first (D := D) hT a
  have hR := fun a => ord_relC (D := D) hT a
  have hL := fun a => ord_dY (D := D) a
  -- one packet, divided by its affine weight
  have hprod : ∀ (z z' : LatticeSite × LatticeSite → LatticeSite) a, UO D w1 3
      fun (p : LatticeSite × LatticeSite) Y => relCoord M T (cfgC T Y) (z p) a * relCoord M T (cfgC T Y) (z' p) a -
        dY Y (z p) a * dY Y (z' p) a := fun z z' a =>
    UO.mul_sub ((hR a).move1 z) ((hL a).move1 z') ((hrel a).move1 z) ((hrel a).move1 z')
  have h1 : UO D w1 3 fun (p : LatticeSite × LatticeSite) Y =>
      (1 / 8 : ℝ) * ∑ g : Fin 8, ∑ a, (relCoord M T (cfgC T Y) (squareSym g p.1) a *
        relCoord M T (cfgC T Y) (squareSym g p.2) a - dY Y (squareSym g p.1) a * dY Y (squareSym g p.2) a) :=
    (UO.fsum Finset.univ fun g _ => UO.fsum Finset.univ fun a _ =>
      hprod (fun p => squareSym g p.1) (fun p => squareSym g p.2) a).smul _
  have h2 : UO D w1 3 fun (_ : LatticeSite × LatticeSite) Y =>
      (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, ∑ a, (relCoord M T (cfgC T Y) e a * relCoord M T (cfgC T Y) e a -
        dY Y e a * dY Y e a) :=
    (UO.fsum unitSteps2D fun e _ => UO.fsum Finset.univ fun a _ => hprod (fun _ => e) (fun _ => e) a).smul _
  have hK1 : ∀ S : Finset (LatticeSite × LatticeSite), ∑ p ∈ S, |c.coeff p| ≤ weightedL1Norm c := fun S =>
    (Finset.sum_le_sum fun p _ => le_mul_of_one_le_right (abs_nonneg _) (by
      have := abs_nonneg ((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ); linarith)).trans (quadList_sum_le hσ c S)
  have hK2 : ∀ S : Finset (LatticeSite × LatticeSite), ∑ p ∈ S, |c.coeff p * dotP p| ≤ weightedL1Norm c := fun S =>
    (Finset.sum_le_sum fun p _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by unfold dotP; linarith) (abs_nonneg _)).trans
        (quadList_sum_le hσ c S)
  have h3 := h1.ksum1 (Y := Unit) (fun _ p => p) (fun _ p => c.coeff p) fun _ S => hK1 S
  have h4 := h2.ksum1 (Y := Unit) (fun _ p => p) (fun _ p => c.coeff p * dotP p) fun _ S => hK2 S
  -- summability of the two sums at small fields
  obtain ⟨C, r, hC, hr, _, hb⟩ := h1.bound
  obtain ⟨C', r', hC', hr', _, hb'⟩ := h2.bound
  obtain ⟨Bp, hBp⟩ := quadPacket_bdd (M := M) (T := T) hT
  have hs0 : Summable fun p : LatticeSite × LatticeSite => |c.coeff p| * (1 + |dotP p|) :=
    summable_of_sum_le (fun p => mul_nonneg (abs_nonneg _) (by have := abs_nonneg (dotP p); linarith))
      (quadList_sum_le hσ c)
  have hs1 : Summable fun p => |c.coeff p| := summable_of_sum_le (fun _ => abs_nonneg _) hK1
  have hs2 : Summable fun p => |c.coeff p * dotP p| := summable_of_sum_le (fun _ => abs_nonneg _) hK2
  refine (h3.sub h4).congr_ev (lt_min hr hr') fun _ Y hD hY => ?_
  have e1 : Summable fun p => c.coeff p * ((1 / 8 : ℝ) * ∑ g : Fin 8, ∑ a, (relCoord M T (cfgC T Y) (squareSym g p.1) a *
      relCoord M T (cfgC T Y) (squareSym g p.2) a - dY Y (squareSym g p.1) a * dY Y (squareSym g p.2) a)) :=
    Summable.of_norm_bounded (hs1.mul_right C) fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb p Y hD fun l => (hY l).trans (min_le_left _ _)) (abs_nonneg _)
  have e2 : Summable fun p => c.coeff p * dotP p * ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, ∑ a,
      (relCoord M T (cfgC T Y) e a * relCoord M T (cfgC T Y) e a - dY Y e a * dY Y e a)) :=
    hs2.of_abs.mul_right _
  have e3 : Summable fun p => c.coeff p * quadPacket M T (cfgC T Y) p :=
    Summable.of_norm_bounded (hs0.mul_right Bp) fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ |c.coeff p| * (Bp * (1 + |dotP p|)) := mul_le_mul_of_nonneg_left (hBp _ p) (abs_nonneg _)
        _ = _ := by ring
  have e4 : ∀ p, c.coeff p * dPacket Y p = c.coeff p * quadPacket M T (cfgC T Y) p -
      (c.coeff p * ((1 / 8 : ℝ) * ∑ g : Fin 8, ∑ a, (relCoord M T (cfgC T Y) (squareSym g p.1) a *
        relCoord M T (cfgC T Y) (squareSym g p.2) a - dY Y (squareSym g p.1) a * dY Y (squareSym g p.2) a)) -
      c.coeff p * dotP p * ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, ∑ a,
        (relCoord M T (cfgC T Y) e a * relCoord M T (cfgC T Y) e a - dY Y e a * dY Y e a))) := fun p => by
    unfold dPacket quadPacket compS
    simp only [Finset.sum_sub_distrib, sq, dotP]; ring
  unfold evalQuad leadQ
  simp only [ite_true, e4]
  rw [e3.tsum_sub (e1.sub e2), e1.tsum_sub e2]
  ring

end Packets

end PCMMassGap
