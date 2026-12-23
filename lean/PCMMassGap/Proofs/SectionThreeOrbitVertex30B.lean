-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitEnergy30B
import Mathlib

/-!
# Section 3, the canonical orbit: expansion of the anchored vertex

`uE`, `uI`, `uJ`: the three parts of the vertex with output anchor `0` have uniform Taylor expansions through
order six around the origin.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

section Vertex

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ : ℝ} {σ β : ℝ}

/-- Frame of a quadratic packet at the site `x` with displacements `r`, `s`. -/
noncomputable def quadFrm (M : PCMGroupRep) (L : ℕ) (σ β : ℝ) {τ : ℝ} (_hτ : 0 ≤ τ) :
    Frame (DI M L σ β × (LatticeSite × (LatticeSite × LatticeSite))) (Leg M.dim) where
  A x := x.1.A
  w x l := max 1 (lwt L τ x.2.1 l *
    Real.exp (-(τ * ((latDist x.2.2.1 0 + latDist x.2.2.2 0 + 1) / L))))
  hA x := x.1.hA
  hw _ _ := le_max_left _ _

lemma quadFrm_le (H : StepCtx M T L fam spec τ)
    (x : DI M L σ β × (LatticeSite × (LatticeSite × LatticeSite))) {r : LatticeSite}
    (hr : latDist r 0 ≤ latDist x.2.2.1 0 + latDist x.2.2.2 0 + 1) (l : Leg M.dim) :
    (quadFrm M L σ β H.τ_pos.le).w x l ≤ 1 * lwt L τ (latAdd x.2.1 r) l := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hτ := H.τ_pos
  rw [one_mul]
  refine max_le (one_le_lwt L hτ.le _ l) ?_
  have h1 := lwt_le_mul L hτ.le x.2.1 (latAdd x.2.1 r) l
  have h2 : latDist x.2.1 (latAdd x.2.1 r) = latDist r 0 := by
    have h3 := latDist_add_oc 0 r x.2.1
    rw [latAdd_comm_oc r x.2.1, show latAdd 0 x.2.1 = x.2.1 by simp [latAdd]] at h3
    rw [h3, latDist_symm_oc]
  rw [h2] at h1
  set D := latDist x.2.2.1 0 + latDist x.2.2.2 0 + 1
  calc _ ≤ (Real.exp (τ * (latDist r 0 / L)) * lwt L τ (latAdd x.2.1 r) l) *
        Real.exp (-(τ * (D / L))) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (τ * (latDist r 0 / L) + -(τ * (D / L))) * lwt L τ (latAdd x.2.1 r) l := by
        rw [Real.exp_add]; ring
    _ ≤ 1 * lwt L τ (latAdd x.2.1 r) l := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr ?_) (lwt_pos L τ _ l).le
        have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr hL.le) hτ.le
        linarith
    _ = _ := one_mul _

set_option maxHeartbeats 800000 in
/-- One relative coordinate in the frame of a packet. The displacement may depend on the packet. -/
lemma uRelQ (H : StepCtx M T L fam spec τ) (ρ : LatticeSite × LatticeSite → LatticeSite)
    (hρ : ∀ rs, latDist (ρ rs) 0 ≤ latDist rs.1 0 + latDist rs.2 0 + 1) (a : Fin M.dim) :
    UT (quadFrm M L σ β H.τ_pos.le) 6 fun x ζ =>
      (relCoord M T (pCfg M T fam spec x.1.h ζ x.2.1) (ρ x.2.2) a,
        relCoord M T (pCfg M T fam spec (x.1.h + 1) ζ x.2.1) (ρ x.2.2) a) := by
  have hQ1 : UM (quadFrm M L σ β H.τ_pos.le) 6 fun x ζ =>
      qF (σ := σ) (β := β) T fam spec x.1 ζ (latAdd x.2.1 (ρ x.2.2)) :=
    UM.move (uQ H) (fun x : DI M L σ β × (LatticeSite × (LatticeSite × LatticeSite)) =>
      (x.1, latAdd x.2.1 (ρ x.2.2))) (fun x => rfl) (c := 1) le_rfl
      fun x l => quadFrm_le H x (hρ x.2.2) l
  have hQ0 : UM (quadFrm M L σ β H.τ_pos.le) 6 fun x ζ =>
      qF (σ := σ) (β := β) T fam spec x.1 ζ (latAdd x.2.1 (0, 0)) :=
    UM.move (uQ H) (fun x : DI M L σ β × (LatticeSite × (LatticeSite × LatticeSite)) =>
      (x.1, latAdd x.2.1 (0, 0))) (fun x => rfl) (c := 1) le_rfl
      fun x l => quadFrm_le H x (by
        have : latDist (0, 0) 0 = 0 := latDist_self_oc 0
        rw [this]
        have := latDist_nonneg_oc x.2.2.1 0
        have := latDist_nonneg_oc x.2.2.2 0
        linarith) l
  have h1 := (hQ1.mul hQ0.conjTranspose).sub (UM.const (1 : MatM M))
  have h3 := UM.frobInner (UM.const (T a)) h1
  refine h3.congr fun x ζ => ?_
  have hρ' : ∀ (h : ℕ) (y : LatticeSite), M.ρ (pG M T fam spec h ζ y) = pQ M T fam spec h ζ y :=
    fun h y => by unfold pG pQ pV; rw [map_mul, H.frame.rho_expG_eq, H.frame.rho_expG_eq]
  unfold relCoord pCfg qF
  simp only [hρ']

omit [NeZero L] in
lemma latDist_squareSym (g : Fin 8) (r : LatticeSite) : latDist (squareSym g r) 0 = latDist r 0 := by
  unfold latDist
  fin_cases g <;> simp [squareSym, add_comm]

/-- The compensated packet, divided by a bound of its compensating coefficient. -/
lemma uPacket (H : StepCtx M T L fam spec τ) :
    UT (quadFrm M L σ β H.τ_pos.le) 6 fun x ζ =>
      ((1 + |((x.2.2.1.1 * x.2.2.2.1 + x.2.2.1.2 * x.2.2.2.2 : ℤ) : ℝ)|)⁻¹ *
          quadPacket M T (pCfg M T fam spec x.1.h ζ x.2.1) x.2.2,
        (1 + |((x.2.2.1.1 * x.2.2.2.1 + x.2.2.1.2 * x.2.2.2.2 : ℤ) : ℝ)|)⁻¹ *
          quadPacket M T (pCfg M T fam spec (x.1.h + 1) ζ x.2.1) x.2.2) := by
  have hr1 : ∀ (g : Fin 8) (rs : LatticeSite × LatticeSite),
      latDist (squareSym g rs.1) 0 ≤ latDist rs.1 0 + latDist rs.2 0 + 1 := fun g rs => by
    rw [latDist_squareSym]; have := latDist_nonneg_oc rs.2 0; linarith
  have hr2 : ∀ (g : Fin 8) (rs : LatticeSite × LatticeSite),
      latDist (squareSym g rs.2) 0 ≤ latDist rs.1 0 + latDist rs.2 0 + 1 := fun g rs => by
    rw [latDist_squareSym]; have := latDist_nonneg_oc rs.1 0; linarith
  have h1 := (UT.fsum fun g : Fin 8 => UT.fsum fun a : Fin M.dim =>
    (uRelQ (σ := σ) (β := β) H (fun rs => squareSym g rs.1) (hr1 g) a).mul
      (uRelQ (σ := σ) (β := β) H (fun rs => squareSym g rs.2) (hr2 g) a)).rmul (1 / 8)
  have hu : ∀ e : {e // e ∈ unitSteps2D}, ∀ rs : LatticeSite × LatticeSite,
      latDist e.1 0 ≤ latDist rs.1 0 + latDist rs.2 0 + 1 := fun e rs => by
    have h2 : latDist e.1 0 = 1 := by
      obtain ⟨e, he⟩ := e
      simp only [unitSteps2D, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [latDist]
    rw [h2]
    have := latDist_nonneg_oc rs.1 0
    have := latDist_nonneg_oc rs.2 0
    linarith
  have h2 := (UT.fsum fun e : {e // e ∈ unitSteps2D} => UT.fsum fun a : Fin M.dim =>
    (uRelQ (σ := σ) (β := β) H (fun _ => e.1) (hu e) a).mul
      (uRelQ (σ := σ) (β := β) H (fun _ => e.1) (hu e) a)).rmul (1 / 4)
  -- the two coefficients are at most one
  let κ : LatticeSite × LatticeSite → ℝ := fun rs => ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)
  have hκ : ∀ rs, 0 < 1 + |κ rs| := fun rs => by have := abs_nonneg (κ rs); linarith
  have h3 := h1.cmul (c := fun x => ((1 + |κ x.2.2|)⁻¹, (1 + |κ x.2.2|)⁻¹)) (K := 1) fun x => by
    refine (pairNorm_diag _).trans_le ?_
    rw [abs_of_pos (inv_pos.mpr (hκ _))]
    exact inv_le_one_of_one_le₀ (by have := abs_nonneg (κ x.2.2); linarith)
  have h4 := h2.cmul (c := fun x => ((1 + |κ x.2.2|)⁻¹ * κ x.2.2, (1 + |κ x.2.2|)⁻¹ * κ x.2.2)) (K := 1)
    fun x => by
      refine (pairNorm_diag _).trans_le ?_
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hκ _)), inv_mul_le_iff₀ (hκ _)]
      have := abs_nonneg (κ x.2.2); linarith
  refine (h3.sub h4).congr fun x ζ => ?_
  have hsum : ∀ f : LatticeSite → ℝ, ∑ e : {e // e ∈ unitSteps2D}, f e.1 = ∑ e ∈ unitSteps2D, f e :=
    fun f => Finset.sum_coe_sort unitSteps2D f
  unfold quadPacket compS
  ext
  · simp only [Prod.fst_sub, Prod.fst_mul, Prod.fst_sum]
    rw [hsum fun e => ∑ a, relCoord M T (pCfg M T fam spec x.1.h ζ x.2.1) e a *
      relCoord M T (pCfg M T fam spec x.1.h ζ x.2.1) e a]
    simp only [sq, κ]; ring
  · simp only [Prod.snd_sub, Prod.snd_mul, Prod.snd_sum]
    rw [hsum fun e => ∑ a, relCoord M T (pCfg M T fam spec (x.1.h + 1) ζ x.2.1) e a *
      relCoord M T (pCfg M T fam spec (x.1.h + 1) ζ x.2.1) e a]
    simp only [sq, κ]; ring

/-- A list of packets, evaluated at the fine spins around a site. -/
lemma uQuad (H : StepCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) (c c' : DI M L σ β → FullQuadCoeffSpace σ)
    (hc : ∀ s S, ∑ p ∈ S, pairNorm s.A ((c s).coeff p, (c' s).coeff p) * quadPacketWeight σ p ≤ β) :
    UT (frm M L σ β H.τ_pos.le fun x : LatticeSite => x) 6 fun x ζ =>
      (evalQuad T (c x.1) (fun _ => True) (pCfg M T fam spec x.1.h ζ x.2),
        evalQuad T (c' x.1) (fun _ => True) (pCfg M T fam spec (x.1.h + 1) ζ x.2)) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  let κ : LatticeSite × LatticeSite → ℝ := fun rs => ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)
  let D : LatticeSite × LatticeSite → ℝ := fun rs => latDist rs.1 0 + latDist rs.2 0
  have hD0 : ∀ rs, 0 ≤ D rs := fun rs => add_nonneg (latDist_nonneg_oc _ _) (latDist_nonneg_oc _ _)
  have hκD : ∀ rs, |κ rs| ≤ D rs ^ 2 := fun rs => by
    have h1 : |rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2| ≤
        (|rs.1.1| + |rs.1.2| + (|rs.2.1| + |rs.2.2|)) ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg rs.1.1, abs_nonneg rs.1.2, abs_nonneg rs.2.1, abs_nonneg rs.2.2,
        mul_nonneg (abs_nonneg rs.1.1) (abs_nonneg rs.1.2), mul_nonneg (abs_nonneg rs.1.1) (abs_nonneg rs.2.2),
        mul_nonneg (abs_nonneg rs.1.2) (abs_nonneg rs.2.1), mul_nonneg (abs_nonneg rs.2.1) (abs_nonneg rs.2.2),
        mul_nonneg (abs_nonneg rs.1.1) (abs_nonneg rs.2.1), mul_nonneg (abs_nonneg rs.1.2) (abs_nonneg rs.2.2),
        sq_nonneg (|rs.1.1|), sq_nonneg (|rs.1.2|), sq_nonneg (|rs.2.1|), sq_nonneg (|rs.2.2|)]
    simp only [κ, D, latDist, Prod.fst_zero, Prod.snd_zero, sub_zero]
    exact_mod_cast h1
  have h2 := UT.ksum' (Φ := frm M L σ β H.τ_pos.le fun x : LatticeSite => x)
    (uPacket (T := T) (fam := fam) (spec := spec) (σ := σ) (β := β) H)
    (fun x (p : LatticeSite × LatticeSite) => (x.1, (x.2, p)))
    (fun x p => (c x.1).coeff p * (1 + |κ p|)) (fun x p => (c' x.1).coeff p * (1 + |κ p|))
    (fun x p => Real.exp (τ * ((D p + 1) / L))) (fun x p => rfl)
    (fun x p => Real.one_le_exp (mul_nonneg H.τ_pos.le (div_nonneg (by linarith [hD0 p]) hL.le)))
    (fun x p l => by
      change lwt L τ x.2 l ≤ Real.exp (τ * ((D p + 1) / L)) *
        max 1 (lwt L τ x.2 l * Real.exp (-(τ * ((D p + 1) / L))))
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le)
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
    (K := Real.exp (7 * τ) * β) (fun x S => by
      refine le_trans (Finset.sum_le_sum fun p _ => ?_) (le_trans (le_of_eq (Finset.mul_sum _ _ _).symm)
        (mul_le_mul_of_nonneg_left (hc x.1 S) (Real.exp_pos (7 * τ)).le))
      have hpn : pairNorm x.1.A ((c x.1).coeff p * (1 + |κ p|), (c' x.1).coeff p * (1 + |κ p|)) ≤
          pairNorm x.1.A ((c x.1).coeff p, (c' x.1).coeff p) * (1 + |κ p|) := by
        have e : (((c x.1).coeff p * (1 + |κ p|), (c' x.1).coeff p * (1 + |κ p|)) : RPair) =
            (1 + |κ p|) • ((c x.1).coeff p, (c' x.1).coeff p) := by
          ext <;> simp [mul_comm]
        rw [e, pairNorm_smul, abs_of_nonneg (by have := abs_nonneg (κ p); linarith)]
        exact le_of_eq (mul_comm _ _)
      have hw : (1 + |κ p|) * Real.exp (τ * ((D p + 1) / L)) ^ (6 + 1) ≤
          Real.exp (7 * τ) * quadPacketWeight σ p := by
        have e1 : Real.exp (τ * ((D p + 1) / L)) ^ (6 + 1) ≤
            Real.exp (7 * τ) * Real.exp (τ * (D p / L)) ^ (6 + 1) := by
          rw [exp_pow_seven, exp_pow_seven, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h5 : τ * (1 / L) ≤ τ := mul_le_of_le_one_right H.τ_pos.le (by
            rw [div_le_one₀ hL]; exact hL1)
          have h6 : τ * ((D p + 1) / L) = τ * (D p / L) + τ * (1 / L) := by ring
          rw [h6]; linarith
        have e2 := pathWeight_ge (L := L) (σ := σ) H.τ_pos hσ (hD0 p)
        have e3 : 1 + |κ p| ≤ (1 + (1 + D p)) ^ 2 := by nlinarith [hκD p, hD0 p]
        have e4 : pathWeight σ (1 + D p) ≤ quadPacketWeight σ p := by
          unfold quadPacketWeight
          have e5 : (1 : ℝ) + ((|p.1.1| + |p.1.2| + |p.2.1| + |p.2.2| : ℤ) : ℝ) = 1 + D p := by
            simp only [D, latDist, Prod.fst_zero, Prod.snd_zero, sub_zero]; push_cast; ring
          rw [e5]
          exact le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast abs_nonneg _)
            (pathWeight_pos (by norm_num)).le)
        calc _ ≤ (1 + (1 + D p)) ^ 2 * (Real.exp (7 * τ) * Real.exp (τ * (D p / L)) ^ (6 + 1)) :=
              mul_le_mul e3 e1 (by positivity) (by positivity)
          _ = Real.exp (7 * τ) * (Real.exp (τ * (D p / L)) ^ (6 + 1) * (1 + (1 + D p)) ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (e2.trans e4) (Real.exp_pos _).le
      calc _ ≤ (pairNorm x.1.A ((c x.1).coeff p, (c' x.1).coeff p) * (1 + |κ p|)) *
            Real.exp (τ * ((D p + 1) / L)) ^ (6 + 1) :=
            mul_le_mul_of_nonneg_right hpn (by positivity)
        _ = pairNorm x.1.A ((c x.1).coeff p, (c' x.1).coeff p) *
            ((1 + |κ p|) * Real.exp (τ * ((D p + 1) / L)) ^ (6 + 1)) := by ring
        _ ≤ pairNorm x.1.A ((c x.1).coeff p, (c' x.1).coeff p) *
            (Real.exp (7 * τ) * quadPacketWeight σ p) :=
            mul_le_mul_of_nonneg_left hw (pairNorm_nonneg x.1.hA _)
        _ = _ := by ring)
  refine h2.congr fun x ζ => ?_
  have hκ : ∀ rs, (1 + |κ rs|) ≠ 0 := fun rs => by have := abs_nonneg (κ rs); positivity
  unfold evalQuad
  refine Prod.ext (tsum_congr fun p => ?_) (tsum_congr fun p => ?_)
  · simp only [ite_true]
    change (c x.1).coeff p * (1 + |κ p|) * ((1 + |κ p|)⁻¹ * _) = _
    rw [mul_assoc, mul_inv_cancel_left₀ (hκ p)]
  · simp only [ite_true]
    change (c' x.1).coeff p * (1 + |κ p|) * ((1 + |κ p|)⁻¹ * _) = _
    rw [mul_assoc, mul_inv_cancel_left₀ (hκ p)]

/-! ### The anchored vertex -/

/-- The frame at the origin. -/
noncomputable abbrev frm0 (M : PCMGroupRep) (L : ℕ) (σ β : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Frame (DI M L σ β × Unit) (Leg M.dim) := frm M L σ β hτ fun _ : Unit => 0

lemma blk_bSite (Y : LatticeSite) (p : Fin L × Fin L) : blk L (bSite L Y p) = Y := by
  have hL : (0 : ℤ) < L := by exact_mod_cast NeZero.pos L
  have h1 : (p.1.val : ℤ) < L := by exact_mod_cast p.1.isLt
  have h2 : (p.2.val : ℤ) < L := by exact_mod_cast p.2.isLt
  unfold blk coarseOfFine bSite latAdd latScale
  simp only
  rw [add_comm, Int.add_mul_ediv_left _ _ hL.ne', Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) h1,
    add_comm ((L : ℤ) * Y.2), Int.add_mul_ediv_left _ _ hL.ne',
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) h2, zero_add, zero_add]

/-- Functions that sit at a turned site of the block over `0`. -/
lemma uAt (H : StepCtx M T L fam spec τ) (θ : LatticeSite → LatticeSite)
    {F : DI M L σ β × LatticeSite → (Leg M.dim → ℝ) → RPair}
    (hF : UT (frm M L σ β H.τ_pos.le θ) 6 F) (y : LatticeSite) (hy : blk L (θ y) = 0) :
    UT (frm0 M L σ β H.τ_pos.le) 6 fun x ζ => F (x.1, y) ζ := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  refine UT.move hF (fun x : DI M L σ β × Unit => (x.1, y)) (fun x => rfl) (c := Real.exp (τ * 2))
    (Real.one_le_exp (by have := H.τ_pos; positivity)) fun x l => lwt_move H.τ_pos.le ?_ l
  rw [div_le_iff₀ hL]
  have h1 := latDist_blk_le (L := L) (θ y)
  rw [hy, latScale_zero_oc, latDist_symm_oc] at h1
  exact h1

/-- **The part of the anchored vertex with the prefactor `b`.** -/
theorem uE (H : StepCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) :
    UT (frm0 M L σ β H.τ_pos.le) 6 fun x ζ =>
      (pE M T fam spec x.1.h x.1.l ζ, pE M T fam spec (x.1.h + 1) x.1.l' ζ) := by
  have h1 := UT.fsum fun g : Fin 8 => UT.fsum fun e : Fin 4 => UT.fsum fun p : Fin L × Fin L =>
    uAt H _ (uEF (σ := σ) (β := β) H g e) (bSite L 0 p) (by rw [blk_tF, blk_bSite, tC_zero])
  have hz : ∀ g : Fin 8, blk L (latScale L (tC g 0)) = 0 := fun g => by
    rw [tC_zero, latScale_zero_oc]; unfold blk coarseOfFine; simp
  have h2 := UT.fsum fun g : Fin 8 => uAt H _ (uEO (σ := σ) (β := β) H g) 0 (hz g)
  have h3 := UT.fsum fun g : Fin 8 => UT.fsum fun e : Fin 4 =>
    uAt H _ (uEC (σ := σ) (β := β) H g e) 0 (hz g)
  have h4 := UT.fsum fun p : Fin L × Fin L =>
    ((uAt H _ (uColor (fam := fam) (spec := spec) (σ := σ) (β := β) H hσ 4 (fun s => s.l.P4) (fun s => s.l'.P4)
      fun s S => s.cap.P4 S) (bSite L 0 p) (blk_bSite 0 p)).add
    (uAt H _ (uColor (fam := fam) (spec := spec) (σ := σ) (β := β) H hσ 5 (fun s => s.l.P5) (fun s => s.l'.P5)
      fun s S => s.cap.P5 S) (bSite L 0 p) (blk_bSite 0 p))).add
    (uAt H _ (uColor (fam := fam) (spec := spec) (σ := σ) (β := β) H hσ 6 (fun s => s.l.P6) (fun s => s.l'.P6)
      fun s S => s.cap.P6 S) (bSite L 0 p) (blk_bSite 0 p))
  refine (((h1.add h2).add h3).add h4).congr fun x ζ => ?_
  ext <;> simp [pE, Prod.fst_sum, Prod.snd_sum]

/-- **The part of the anchored vertex without prefactor.** -/
theorem uI (H : StepCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) :
    UT (frm0 M L σ β H.τ_pos.le) 6 fun x ζ =>
      (pI M T fam spec x.1.h x.1.l ζ, pI M T fam spec (x.1.h + 1) x.1.l' ζ) := by
  have h4 := UT.fsum fun p : Fin L × Fin L =>
    (((uAt H _ (uQuad (fam := fam) (spec := spec) (σ := σ) (β := β) H hσ (fun s => s.l.I2) (fun s => s.l'.I2)
      fun s S => s.cap.I2 S) (bSite L 0 p) (blk_bSite 0 p)).add
    (uAt H _ (uColor (fam := fam) (spec := spec) (σ := σ) (β := β) H hσ 3 (fun s => s.l.I3) (fun s => s.l'.I3)
      fun s S => s.cap.I3 S) (bSite L 0 p) (blk_bSite 0 p))).add
    (uAt H _ (uColor (fam := fam) (spec := spec) (σ := σ) (β := β) H hσ 4 (fun s => s.l.I4) (fun s => s.l'.I4)
      fun s S => s.cap.I4 S) (bSite L 0 p) (blk_bSite 0 p))).add
    (uAt H _ (uHaar (σ := σ) (β := β) H) (bSite L 0 p) (blk_bSite 0 p))
  refine h4.congr fun x ζ => ?_
  ext <;> simp [pI, Prod.fst_sum, Prod.snd_sum]

/-- **The part of the anchored vertex with the prefactor `b⁻¹`.** -/
theorem uJ (H : StepCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) :
    UT (frm0 M L σ β H.τ_pos.le) 6 fun x ζ =>
      (pJ M T fam spec x.1.h x.1.l ζ, pJ M T fam spec (x.1.h + 1) x.1.l' ζ) := by
  have h4 := UT.fsum fun p : Fin L × Fin L =>
    uAt H _ (uQuad (fam := fam) (spec := spec) (σ := σ) (β := β) H hσ (fun s => s.l.J2) (fun s => s.l'.J2)
      fun s S => s.cap.J2 S) (bSite L 0 p) (blk_bSite 0 p)
  refine h4.congr fun x ζ => ?_
  ext <;> simp [pJ, Prod.fst_sum, Prod.snd_sum]

end Vertex

end PCMMassGap
