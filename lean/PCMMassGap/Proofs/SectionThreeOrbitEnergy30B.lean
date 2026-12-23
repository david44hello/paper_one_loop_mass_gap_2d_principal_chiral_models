-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitZero30B
import Mathlib

/-!
# Section 3, the canonical orbit: expansions of the energies and of the old lists

`uE`, `uI`, `uJ`: the three parts of the anchored vertex have uniform expansions around the block over `0`. The
lists enter with a path weight in fine units, which is much stronger than the weight of the fields in
coarse units. This is the reason why no rate is lost in the recursion.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

namespace UT

variable {X Y Λ : Type} {Φ : Frame X Λ} {Ψ : Frame Y Λ} {J : ℕ}

/-- A choice among finitely many functions that depends on the index. -/
lemma choose {κ : Type} [Fintype κ] {F : κ → X → (Λ → ℝ) → RPair} (h : ∀ k, UT Φ J (F k))
    (θ : X → κ) : UT Φ J fun x => F (θ x) x := by
  classical
  have h1 := UT.fsum fun k => (h k).cmul (c := fun x => if θ x = k then 1 else 0) (K := 1) fun x => by
    split_ifs
    · rw [pairNorm_one]
    · rw [pairNorm_zero]; exact zero_le_one
  refine h1.congr fun x ζ => ?_
  simp

end UT

section Energy

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ : ℝ} {σ β : ℝ}

/-- Angle families. -/
abbrev AFam (M : PCMGroupRep) (L : ℕ) (σ β : ℝ) :=
  DI M L σ β → (Leg M.dim → ℝ) → LatticeSite → Fin M.dim → ℝ

/-- Linear part of a fine row. -/
lemma uLinF (H : StepCtx M T L fam spec τ) {ξ ξ' : AFam M L σ β} {a : Fin M.dim}
    (hξ : UT (frm M L σ β H.τ_pos.le fun x : LatticeSite => x) 6
      fun x ζ => (ξ x.1 ζ x.2 a, ξ' x.1 ζ x.2 a)) (g : Fin 8) (e : Fin 4) :
    UT (frm M L σ β H.τ_pos.le fun x : LatticeSite => tF L g x) 6 fun x ζ =>
      (pLinF M fam x.1.h (ξ x.1 ζ) g e x.2 a, pLinF M fam (x.1.h + 1) (ξ' x.1 ζ) g e x.2 a) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have h1 := UT.ksum' (Φ := frm M L σ β H.τ_pos.le fun x : LatticeSite => tF L g x) hξ
    (fun x (y : LatticeSite) => (x.1, tF L g y)) (fun x y => fam.X_ker x.1.h (e, x.2) y)
    (fun x y => fam.X_ker (x.1.h + 1) (e, x.2) y) (fun x y => Real.exp (τ * (latDist x.2 y / L)))
    (fun x y => rfl)
    (fun x y => Real.one_le_exp (mul_nonneg H.τ_pos.le (div_nonneg (latDist_nonneg_oc _ _) hL.le)))
    (fun x y l => lwt_move H.τ_pos.le (le_of_eq (by rw [latDist_tF])) l)
    (fun x S => X_pair_sum_fine H x.1.h x.1.hA x.1.hist1 e x.2 S)
  exact h1.rmul StepModel.rowWeight

/-- Linear part of an observation row. -/
lemma uLinO (H : StepCtx M T L fam spec τ) {ξ ξ' : AFam M L σ β} {a : Fin M.dim}
    (hξ : UT (frm M L σ β H.τ_pos.le fun x : LatticeSite => x) 6
      fun x ζ => (ξ x.1 ζ x.2 a, ξ' x.1 ζ x.2 a)) (g : Fin 8) :
    UT (frm M L σ β H.τ_pos.le fun Y : LatticeSite => latScale L (tC g Y)) 6 fun x ζ =>
      (pLinO M L (ξ x.1 ζ) g x.2 a, pLinO M L (ξ' x.1 ζ) g x.2 a) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have h1 : ∀ p : Fin L × Fin L, UT (frm M L σ β H.τ_pos.le fun Y : LatticeSite => latScale L (tC g Y)) 6
      fun x ζ => (ξ x.1 ζ (bSite L (tC g x.2) p) a, ξ' x.1 ζ (bSite L (tC g x.2) p) a) := fun p =>
    UT.move hξ (fun x : DI M L σ β × LatticeSite => (x.1, bSite L (tC g x.2) p)) (fun x => rfl)
      (c := Real.exp (τ * 2)) (Real.one_le_exp (by have := H.τ_pos; positivity))
      fun x l => lwt_move H.τ_pos.le (by rw [div_le_iff₀ hL]; exact latDist_bSite_le _ p) l
  refine ((UT.fsum fun p : Fin L × Fin L =>
    (h1 p).rmul (smoothL5BumpWeight L p)).rmul StepModel.rowWeight).neg.congr fun x ζ => ?_
  ext <;> simp [pLinO, Prod.fst_sum, Prod.snd_sum]

/-- Squares summed over the colors. -/
lemma uSq {Y : Type} {pos : Y → LatticeSite} {hτ : 0 ≤ τ}
    {u v : Fin M.dim → DI M L σ β × Y → (Leg M.dim → ℝ) → RPair}
    (hu : ∀ a, UT (frm M L σ β hτ pos) 6 (u a)) (hv : ∀ a, UT (frm M L σ β hτ pos) 6 (v a)) :
    UT (frm M L σ β hτ pos) 6 fun x ζ => (∑ a, ((u a x ζ).1 + (v a x ζ).1) ^ 2,
      ∑ a, ((u a x ζ).2 + (v a x ζ).2) ^ 2) := by
  refine (UT.fsum fun a => ((hu a).add (hv a)).mul ((hu a).add (hv a))).congr fun x ζ => ?_
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, sq]

/-- Energy vertices of the fine rows. -/
lemma uEF (H : StepCtx M T L fam spec τ) (g : Fin 8) (e : Fin 4) :
    UT (frm M L σ β H.τ_pos.le fun x : LatticeSite => tF L g x) 6 fun x ζ =>
      (pEF M T fam spec x.1.h ζ g e x.2, pEF M T fam spec (x.1.h + 1) ζ g e x.2) := by
  have h1 := uResF H (q := qF (σ := σ) (β := β) T fam spec) (uQ H) g e
  have h2 := UM.frobInner h1 h1
  have h3 := uSq (fun a => uLinF H (ξ := fun s ζ => pAng M T fam spec s.h ζ)
    (ξ' := fun s ζ => pAng M T fam spec (s.h + 1) ζ) (uAng (σ := σ) (β := β) H a) g e)
    fun a => uAffF (σ := σ) (β := β) H g e a
  have h4 := uSq (fun a => uLinF H (ξ := fun s ζ => pMu M T fam spec s.h ζ)
    (ξ' := fun s ζ => pMu M T fam spec (s.h + 1) ζ) (uMu (σ := σ) (β := β) H a) g e)
    fun a => uAffF (σ := σ) (β := β) H g e a
  exact ((h2.sub h3).rmul (1 / 2)).add (h4.rmul (1 / 2))

/-- Energy vertices of the observation rows. -/
lemma uEO (H : StepCtx M T L fam spec τ) (g : Fin 8) :
    UT (frm M L σ β H.τ_pos.le fun Y : LatticeSite => latScale L (tC g Y)) 6 fun x ζ =>
      (pEO M T fam spec x.1.h ζ g x.2, pEO M T fam spec (x.1.h + 1) ζ g x.2) := by
  have h1 := uResO H (q := qF (σ := σ) (β := β) T fam spec) (uQ H) qF_zero g
  have h2 := UM.frobInner h1 h1
  have h3 := uSq (fun a => uLinO H (ξ := fun s ζ => pAng M T fam spec s.h ζ)
    (ξ' := fun s ζ => pAng M T fam spec (s.h + 1) ζ) (uAng (σ := σ) (β := β) H a) g)
    fun a => uAffO (σ := σ) (β := β) H g a
  have h4 := uSq (fun a => uLinO H (ξ := fun s ζ => pMu M T fam spec s.h ζ)
    (ξ' := fun s ζ => pMu M T fam spec (s.h + 1) ζ) (uMu (σ := σ) (β := β) H a) g)
    fun a => uAffO (σ := σ) (β := β) H g a
  exact ((h2.sub h3).rmul (1 / 2)).add (h4.rmul (1 / 2))

set_option maxHeartbeats 800000 in
/-- Vertices of the projection error. -/
lemma uEC (H : StepCtx M T L fam spec τ) (g : Fin 8) (e : Fin 4) :
    UT (frm M L σ β H.τ_pos.le fun Y : LatticeSite => latScale L (tC g Y)) 6 fun x ζ =>
      (pEC M T fam spec x.1.h ζ g e x.2, pEC M T fam spec (x.1.h + 1) ζ g e x.2) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h1 := ((uMean (spec := spec) H (q := qF (σ := σ) (β := β) T fam spec) (uQ H)).sub
    (uProj (spec := spec) H (q := qF (σ := σ) (β := β) T fam spec) (uQ H) qF_zero)).smul
      StepModel.rowWeight
  have h2 := UM.ksM (Φ := frm M L σ β H.τ_pos.le fun Y : LatticeSite => latScale L (tC g Y)) h1
    (fun x (Z : LatticeSite) => (x.1, tC g Z)) (fun x Z => fam.X_ker (x.1.h + 1) (e, x.2) Z)
    (fun x Z => fam.X_ker (x.1.h + 1 + 1) (e, x.2) Z) (fun x Z => Real.exp (τ * latDist x.2 Z))
    (fun x Z => rfl) (fun x Z => Real.one_le_exp (mul_nonneg H.τ_pos.le (latDist_nonneg_oc _ _)))
    (fun x Z l => by
      refine lwt_move H.τ_pos.le (le_of_eq ?_) l
      rw [latDist_scale_oc, latDist_tC, mul_div_cancel_left₀ _ hL])
    (fun x S => X_pair_sum H (x.1.h + 1) x.1.hA x.1.hist2 e x.2 S)
  have h3 := UM.frobInner (uCoarse (σ := σ) (β := β) H g e) h2
  exact h3

/-- The Haar density. -/
lemma uHaar (H : StepCtx M T L fam spec τ) :
    UT (frm M L σ β H.τ_pos.le fun x : LatticeSite => x) 6 fun x ζ =>
      (logHaar M T (pAng M T fam spec x.1.h ζ x.2), logHaar M T (pAng M T fam spec (x.1.h + 1) ζ x.2)) := by
  have h1 := UT.comp (hasPoly_logHaar M T 6)
    (F := fun (a : Fin M.dim) (x : DI M L σ β × LatticeSite) (ζ : Leg M.dim → ℝ) =>
      (pAng M T fam spec x.1.h ζ x.2 a, pAng M T fam spec (x.1.h + 1) ζ x.2 a))
    (fun a => uAng H a) fun a x => by rw [pAng_zero, pAng_zero]; rfl
  exact h1

/-! ### The old lists -/

/-- Length of a tuple of displacements. -/
noncomputable def rLen {n : ℕ} (r : Fin n → LatticeSite) : ℝ := ∑ i, latDist (r i) 0

lemma rLen_nonneg {n : ℕ} (r : Fin n → LatticeSite) : 0 ≤ rLen r :=
  Finset.sum_nonneg fun i _ => latDist_nonneg_oc _ _

lemma pathParam_eq {n : ℕ} (r : Fin n → LatticeSite) : pathParam r = 1 + rLen r := by
  unfold pathParam rLen latDist; simp

/-- The frame of a product of `n` relative charts at the site `x` with displacements `r`. Its weight is lower than
the weight at `x`, by an amount that depends on the length of `r`. -/
noncomputable def listFrm (M : PCMGroupRep) (L : ℕ) (σ β : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) :
    Frame (DI M L σ β × (LatticeSite × ((Fin n → Fin M.dim) × (Fin n → LatticeSite)))) (Leg M.dim) where
  A x := x.1.A
  w x l := max 1 (lwt L τ x.2.1 l * Real.exp (-(τ * (rLen x.2.2.2 / L))))
  hA x := x.1.hA
  hw _ _ := le_max_left _ _

set_option maxHeartbeats 800000 in
/-- One relative coordinate in the frame of a list. -/
lemma uRel (H : StepCtx M T L fam spec τ) (n : ℕ) (i : Fin n) :
    UT (listFrm M L σ β H.τ_pos.le n) 6 fun x ζ =>
      (relCoord M T (pCfg M T fam spec x.1.h ζ x.2.1) (x.2.2.2 i) (x.2.2.1 i),
        relCoord M T (pCfg M T fam spec (x.1.h + 1) ζ x.2.1) (x.2.2.2 i) (x.2.2.1 i)) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hτ := H.τ_pos
  -- the two spins
  have hle : ∀ (x : DI M L σ β × (LatticeSite × ((Fin n → Fin M.dim) × (Fin n → LatticeSite))))
      (r : LatticeSite), latDist r 0 ≤ rLen x.2.2.2 → ∀ l,
      (listFrm M L σ β H.τ_pos.le n).w x l ≤ 1 * lwt L τ (latAdd x.2.1 r) l := fun x r hr l => by
    rw [one_mul]
    refine max_le (one_le_lwt L hτ.le _ l) ?_
    have h1 := lwt_le_mul L hτ.le x.2.1 (latAdd x.2.1 r) l
    have h2 : latDist x.2.1 (latAdd x.2.1 r) = latDist r 0 := by
      have h3 := latDist_add_oc 0 r x.2.1
      rw [latAdd_comm_oc r x.2.1, show latAdd 0 x.2.1 = x.2.1 by simp [latAdd]] at h3
      rw [h3, latDist_symm_oc]
    rw [h2] at h1
    calc _ ≤ (Real.exp (τ * (latDist r 0 / L)) * lwt L τ (latAdd x.2.1 r) l) *
          Real.exp (-(τ * (rLen x.2.2.2 / L))) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (τ * (latDist r 0 / L) + -(τ * (rLen x.2.2.2 / L))) * lwt L τ (latAdd x.2.1 r) l := by
          rw [Real.exp_add]; ring
      _ ≤ 1 * lwt L τ (latAdd x.2.1 r) l := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr ?_) (lwt_pos L τ _ l).le
          have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr hL.le) hτ.le
          linarith
      _ = _ := one_mul _
  have hQ1 : UM (listFrm M L σ β H.τ_pos.le n) 6 fun x ζ =>
      qF (σ := σ) (β := β) T fam spec x.1 ζ (latAdd x.2.1 (x.2.2.2 i)) :=
    UM.move (uQ H) (fun x : DI M L σ β × (LatticeSite × ((Fin n → Fin M.dim) × (Fin n → LatticeSite))) =>
      (x.1, latAdd x.2.1 (x.2.2.2 i))) (fun x => rfl) (c := 1) le_rfl
      fun x l => hle x _ (Finset.single_le_sum (f := fun i => latDist (x.2.2.2 i) 0)
        (fun i _ => latDist_nonneg_oc _ _) (Finset.mem_univ i)) l
  have hQ0 : UM (listFrm M L σ β H.τ_pos.le n) 6 fun x ζ =>
      qF (σ := σ) (β := β) T fam spec x.1 ζ (latAdd x.2.1 (0, 0)) :=
    UM.move (uQ H) (fun x : DI M L σ β × (LatticeSite × ((Fin n → Fin M.dim) × (Fin n → LatticeSite))) =>
      (x.1, latAdd x.2.1 (0, 0))) (fun x => rfl) (c := 1) le_rfl
      fun x l => hle x _ (by
        have : latDist (0, 0) 0 = 0 := latDist_self_oc 0
        rw [this]; exact rLen_nonneg _) l
  have h1 := (hQ1.mul hQ0.conjTranspose).sub (UM.const (1 : MatM M))
  have h2 : ∀ a : Fin M.dim, UT (listFrm M L σ β H.τ_pos.le n) 6 fun x ζ =>
      (relCoord M T (pCfg M T fam spec x.1.h ζ x.2.1) (x.2.2.2 i) a,
        relCoord M T (pCfg M T fam spec (x.1.h + 1) ζ x.2.1) (x.2.2.2 i) a) := fun a => by
    have h3 := UM.frobInner (UM.const (T a)) h1
    refine h3.congr fun x ζ => ?_
    have hρ : ∀ (h : ℕ) (y : LatticeSite), M.ρ (pG M T fam spec h ζ y) = pQ M T fam spec h ζ y :=
      fun h y => by unfold pG pQ pV; rw [map_mul, H.frame.rho_expG_eq, H.frame.rho_expG_eq]
    unfold relCoord pCfg qF
    simp only [hρ]
  exact UT.choose h2 fun x => x.2.2.1 i

/-- Exponential weight of a list in coarse units. -/
lemma pathWeight_ge {σ τ : ℝ} (hτ : 0 < τ) (hσ : 7 * τ ≤ σ * L) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (τ * (u / L)) ^ (6 + 1) * (1 + (1 + u)) ^ 2 ≤ pathWeight σ (1 + u) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hσ0 : 0 < σ := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hL.le]
  unfold pathWeight
  rw [exp_pow_seven]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  have h1 : 7 * (τ * (u / L)) = (7 * τ) * u / L := by ring
  have h2 : (7 * τ) * u / L ≤ (σ * L) * u / L :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hσ hu) hL.le
  have h3 : (σ * L) * u / L = σ * u := by field_simp
  linarith

/-- A list of degree `n`, evaluated at the fine spins around a site. -/
lemma uColor (H : StepCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) (n : ℕ)
    (c c' : DI M L σ β → ColorList M n σ)
    (hc : ∀ s S, ∑ p ∈ S, pairNorm s.A ((c s).coeff p, (c' s).coeff p) *
      pathWeight σ (pathParam p.2) ≤ β) :
    UT (frm M L σ β H.τ_pos.le fun x : LatticeSite => x) 6 fun x ζ =>
      (evalColor T (c x.1) (fun _ => True) (pCfg M T fam spec x.1.h ζ x.2),
        evalColor T (c' x.1) (fun _ => True) (pCfg M T fam spec (x.1.h + 1) ζ x.2)) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have h1 := UT.fprod fun i : Fin n => uRel (σ := σ) (β := β) H n i
  have h2 := UT.ksum' (Φ := frm M L σ β H.τ_pos.le fun x : LatticeSite => x) h1
    (fun x (p : (Fin n → Fin M.dim) × (Fin n → LatticeSite)) => (x.1, (x.2, p)))
    (fun x p => (c x.1).coeff p) (fun x p => (c' x.1).coeff p)
    (fun x p => Real.exp (τ * (rLen p.2 / L))) (fun x p => rfl)
    (fun x p => Real.one_le_exp (mul_nonneg H.τ_pos.le (div_nonneg (rLen_nonneg _) hL.le)))
    (fun x p l => by
      change lwt L τ x.2 l ≤ Real.exp (τ * (rLen p.2 / L)) *
        max 1 (lwt L τ x.2 l * Real.exp (-(τ * (rLen p.2 / L))))
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le)
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
    (K := β) (fun x S => by
      refine le_trans (Finset.sum_le_sum fun p _ => ?_) (hc x.1 S)
      refine mul_le_mul_of_nonneg_left ?_ (pairNorm_nonneg x.1.hA _)
      rw [pathParam_eq]
      refine le_trans ?_ (pathWeight_ge (L := L) H.τ_pos hσ (rLen_nonneg p.2))
      refine le_mul_of_one_le_right (by positivity) (one_le_pow₀ ?_)
      have := rLen_nonneg p.2; linarith)
  refine h2.congr fun x ζ => ?_
  unfold evalColor
  ext <;> simp [Prod.fst_prod, Prod.snd_prod]

end Energy

end PCMMassGap
