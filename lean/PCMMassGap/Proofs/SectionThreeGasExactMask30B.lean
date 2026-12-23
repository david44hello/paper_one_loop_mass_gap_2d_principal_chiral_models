-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactAng30B
import Mathlib

/-!
# Section 3, the gas of one step: transport of the masks and of the energy rows

The printed mask tests all bonds, but a chord is bounded, so bonds beyond a fixed radius pass the test at every
configuration (`exa_Scales.maskC`, `exa_Scales.maskF`). So the masks are local as well.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-! ### 1. The printed mask -/

lemma exa_dist_zero {n : ℕ} [NeZero n] {x y : TorusSite n} (h : torusSiteDist n x y = 0) : x = y := by
  unfold torusSiteDist zmodDist at h
  have key : ∀ a b : ZMod n, min (a - b).val (b - a).val = 0 → a = b := by
    intro a b h
    rcases min_choice (a - b).val (b - a).val with h1 | h1
    · rw [h1, ZMod.val_eq_zero, sub_eq_zero] at h; exact h
    · rw [h1, ZMod.val_eq_zero, sub_eq_zero] at h; exact h.symm
  exact Prod.ext (key _ _ (by omega)) (key _ _ (by omega))

lemma exa_chord {M : PCMGroupRep} {n : ℕ} [NeZero n] (W : TorusConfig M n) (f : TorusBond n) :
    torusBondChord M n W f = M.chordDist (W (bondEnd1 f)) (W (bondEnd2 f)) := rfl

/-- The mask is transported by a map that is an isometry near the bond, if the chords are and if far bonds
always pass. -/
lemma exa_mask_tr {M : PCMGroupRep} {n n' : ℕ} [NeZero n] [NeZero n'] (r : TorusSite n → TorusSite n')
    (K : TorusSite n → Prop) (e : ℕ) (he : 2 ≤ e) {τ Rs : ℝ}
    (hbig : ∀ k : ℕ, e ≤ k → 2 * Real.sqrt (M.repDim : ℝ) ≤ τ * Real.exp ((k : ℝ) / Rs))
    {W : TorusConfig M n} {W' : TorusConfig M n'} (y₀ : TorusSite n) (b : Bool)
    (hK : ∀ w, torusSiteDist n y₀ w ≤ e + 1 → K w)
    (hsurj : ∀ w', torusSiteDist n' (r y₀) w' ≤ e → ∃ w, torusSiteDist n y₀ w ≤ e ∧ r w = w')
    (hdist : ∀ x y, K x → K y → torusSiteDist n' (r x) (r y) = torusSiteDist n x y)
    (hstep : ∀ w c, K w → K (w + projTorus n (exa_unit c)) →
      r (w + projTorus n (exa_unit c)) = r w + projTorus n' (exa_unit c))
    (hW : ∀ w, K w → W' (r w) = W w) :
    printedBondMask M n' τ Rs W' (r y₀, b) = printedBondMask M n τ Rs W (y₀, b) := by
  have hends : ∀ {n : ℕ} [NeZero n] (y₀ w : TorusSite n) (b c : Bool), symmBondDist n (y₀, b) (w, c) < e →
      torusSiteDist n y₀ w ≤ e ∧ torusSiteDist n y₀ (w + projTorus n (exa_unit c)) ≤ e := by
    intro n _ y₀ w b c h
    have h1 := torusSiteDist_bondEnds_le_one n ((y₀, b) : TorusBond n)
    have h2 := torusSiteDist_bondEnds_le_one n ((w, c) : TorusBond n)
    have h0 : bondEnd2 ((w, c) : TorusBond n) = w + projTorus n (exa_unit c) := exa_step_eq _
    rw [← h0]
    unfold symmBondDist at h
    split_ifs at h with heq
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 heq
      exact ⟨(torusSiteDist_self _ _).trans_le (Nat.zero_le _), h1.trans (by omega)⟩
    · unfold endpointMinDist at h
      have t1 := torusSiteDist_triangle n y₀ (bondEnd2 ((y₀, b) : TorusBond n)) (bondEnd2 ((w, c) : TorusBond n))
      have t2 := torusSiteDist_triangle n y₀ (bondEnd2 ((y₀, b) : TorusBond n)) (bondEnd1 ((w, c) : TorusBond n))
      have t3 := torusSiteDist_triangle n y₀ (bondEnd1 ((w, c) : TorusBond n)) (bondEnd2 ((w, c) : TorusBond n))
      have t4 := torusSiteDist_triangle n y₀ (bondEnd2 ((w, c) : TorusBond n)) (bondEnd1 ((w, c) : TorusBond n))
      rw [torusSiteDist_symm n (bondEnd2 ((w, c) : TorusBond n))] at t4
      simp only [bondEnd1] at *
      omega
  have hy₀ : K y₀ := hK _ ((torusSiteDist_self _ _).trans_le (Nat.zero_le _))
  have hy₁ : ∀ b, K (y₀ + projTorus n (exa_unit b)) := fun b => by
    have h1 := torusSiteDist_bondEnds_le_one n ((y₀, b) : TorusBond n)
    rw [exa_step_eq] at h1
    exact hK _ (h1.trans (by omega))
  -- the bonds `(w, c)` and `(r w, c)` have the same chord and the same distance
  have hsame : ∀ w c, K w → K (w + projTorus n (exa_unit c)) →
      torusBondChord M n' W' (r w, c) = torusBondChord M n W (w, c) ∧
      symmBondDist n' (r y₀, b) (r w, c) = symmBondDist n (y₀, b) (w, c) := by
    intro w c hw hw'
    have e1 : bondEnd2 ((r w, c) : TorusBond n') = r (w + projTorus n (exa_unit c)) := by
      rw [exa_step_eq, hstep w c hw hw']
    have e2 : bondEnd2 ((r y₀, b) : TorusBond n') = r (y₀ + projTorus n (exa_unit b)) := by
      rw [exa_step_eq, hstep y₀ b hy₀ (hy₁ b)]
    have e3 : bondEnd2 ((w, c) : TorusBond n) = w + projTorus n (exa_unit c) := exa_step_eq _
    have e4 : bondEnd2 ((y₀, b) : TorusBond n) = y₀ + projTorus n (exa_unit b) := exa_step_eq _
    constructor
    · rw [exa_chord, exa_chord, e1, e3, hW _ hw']
      exact congrArg (M.chordDist · _) (hW _ hw)
    · unfold symmBondDist endpointMinDist
      rw [e1, e2, e3, e4]
      simp only [bondEnd1]
      rw [hdist _ _ hy₀ hw, hdist _ _ hy₀ hw', hdist _ _ (hy₁ b) hw, hdist _ _ (hy₁ b) hw']
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        have h3 := hdist _ _ hy₀ hw
        simp only at h1 h2
        rw [h1, torusSiteDist_self] at h3
        exact Prod.ext (exa_dist_zero h3.symm) h2
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        simp only at h1 h2
        rw [h1, h2]
  unfold printedBondMask
  refine decide_eq_decide.2 ⟨fun h f => ?_, fun h f' => ?_⟩
  · rcases Nat.lt_or_ge (symmBondDist n (y₀, b) f) e with hf | hf
    · obtain ⟨w, c⟩ := f
      have h1 := hends y₀ w b c hf
      obtain ⟨h2, h3⟩ := hsame w c (hK _ (by omega)) (hK _ (by omega))
      rw [← h2, ← h3]
      exact h _
    · exact (torusBondChord_le_diam M _ _ _).trans (hbig _ hf)
  · rcases Nat.lt_or_ge (symmBondDist n' (r y₀, b) f') e with hf | hf
    · obtain ⟨w', c⟩ := f'
      have h1 := hends (r y₀) w' b c hf
      obtain ⟨w, hw, rfl⟩ := hsurj w' h1.1
      have hw3 : K (w + projTorus n (exa_unit c)) := by
        have h4 := torusSiteDist_bondEnds_le_one n ((w, c) : TorusBond n)
        rw [exa_step_eq] at h4
        exact hK _ ((torusSiteDist_triangle n y₀ w _).trans (Nat.add_le_add hw h4))
      obtain ⟨h2, h3⟩ := hsame w c (hK _ (by omega)) hw3
      rw [h2, h3]
      exact h _
    · exact (torusBondChord_le_diam M _ _ _).trans (hbig _ hf)

namespace exa_Sim

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m m' : ℕ} [NeZero m] [NeZero m'] {S : exa_Sim 𝒟 m m'}
  {V : TorusConfig M m} {V' : TorusConfig M m'} {q : TorusConfig M (m * 𝒟.L)} {q' : TorusConfig M (m' * 𝒟.L)}

/-- The mask of a coarse row. -/
lemma exa_coarseMask {j : ℕ} (hV : S.AgC j V V') {τ : ℝ} (hτ : 𝒟.t' ≤ τ) {E : CoarseRow m}
    (hE : S.In (j + 1) (coarseTurn m E.1 E.2.2)) :
    𝒟.model.coarseMask m' τ V' (S.cr E) ↔ 𝒟.model.coarseMask m τ V E := by
  have he := S.exa_epos
  have hR := S.exa_Rpos
  refine iff_of_eq (congrArg (· = true) ?_)
  refine exa_mask_tr (S.rC E.1) (fun w => S.In j (coarseTurn m E.1 w)) (exa_e 𝒟 - 1) (by omega) (fun k hk => ?_)
    E.2.2 _ (fun w hw => S.exa_stepRC hE (by omega)) (fun w' hw' => ?_)
    (fun x y hx hy => S.exa_rC_dist hx hy) (fun w c hw hw' => ?_) (fun w hw => ?_)
  · exact (S.sc.maskC k (by omega)).trans (mul_le_mul_of_nonneg_right hτ (Real.exp_pos _).le)
  · obtain ⟨w, hw, rfl⟩ := S.exa_rC_surj hE (hw'.trans (by omega))
    exact ⟨w, by rwa [S.exa_rC_dist (S.exa_mono (by omega) hE) hw] at hw', rfl⟩
  · have hu : latDistNat (exa_unit c) (0, 0) ≤ 16 * 𝒟.R := by rw [exa_unit_dist]; omega
    have h1 := S.addC E.1 (exa_unit c) (S.exa_mono (Nat.zero_le _) hw) (S.exa_mono (Nat.zero_le _) hw')
      (exa_small S.per S.sc hu).2 (exa_small S.per' S.sc hu).2
    rw [← S.exa_turn_rC] at h1
    exact (vac_turn (0 : ZMod m') (vac_mul S.s E.1)).injective h1
  · exact (congrArg V' (S.exa_turn_rC _ _)).trans (hV _ hw)

/-- The mask of a fine row. -/
lemma exa_fineMask {j : ℕ} (hq : S.AgF j q q') {f : FineRow m 𝒟.L}
    (hf : S.D (j + 1) (fineTurn m 𝒟.L f.1 f.2.2)) :
    𝒟.model.fineMask m' 𝒟.t q' (S.fr f) ↔ 𝒟.model.fineMask m 𝒟.t q f := by
  have hR := S.exa_Rpos
  have hR' := S.sc.R_ge
  have hL := S.sc.L_ge
  refine iff_of_eq (congrArg (· = true) ?_)
  refine exa_mask_tr (S.rF f.1) (fun w => S.D j (fineTurn m 𝒟.L f.1 w)) 𝒟.R (by omega) (fun k hk => S.sc.maskF k hk)
    f.2.2 _ (fun w hw => S.exa_stepR hf (by omega)) (fun w' hw' => ?_)
    (fun x y hx hy => S.exa_rF_dist hx hy) (fun w c hw hw' => ?_) (fun w hw => ?_)
  · obtain ⟨w, hw, rfl⟩ := S.exa_rF_surj hf (hw'.trans (by omega))
    exact ⟨w, by rwa [S.exa_rF_dist (S.exa_Dmono (by omega) hf) hw] at hw', rfl⟩
  · have hu : latDistNat (exa_unit c) (0, 0) ≤ 16 * 𝒟.R := by rw [exa_unit_dist]; omega
    have h1 := S.addF f.1 (exa_unit c) (S.exa_mono (Nat.zero_le _) hw) (S.exa_mono (Nat.zero_le _) hw')
      (exa_small S.per S.sc hu).1 (exa_small S.per' S.sc hu).1
    rw [← S.exa_turn_rF] at h1
    exact (vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m' * 𝒟.L)) (vac_mul S.s f.1)).injective h1
  · exact (congrArg q' (S.exa_turn_rF _ _)).trans (hq _ hw)

/-! ### 2. The energy rows -/

/-- Tags agree along the similarity, the offsets are turned. -/
def AgT (S : exa_Sim 𝒟 m m') (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (tag' : TorusSite m' → Fin 𝒟.L × Fin 𝒟.L) :
    Prop := ∀ Y, S.In 0 Y → tag' (S.C Y) = vac_blk S.s (tag Y)

variable {τ : ℝ} (hτ : 𝒟.t' ≤ τ) (hV : S.AgC 0 V V')

include hτ hV in
lemma exa_zeta : S.AgCr 1 (𝒟.model.zeta m τ V) (𝒟.model.zeta m' τ V') := by
  intro E hE
  unfold StepModel.zeta
  rw [S.exa_coarseStack hV E hE]
  simp only [exa_coarseMask hV hτ hE]
  rfl

include hτ hV in
lemma exa_rowC (d0 : ℝ) : S.AgCr 1 (𝒟.model.rowC m d0 τ V) (𝒟.model.rowC m' d0 τ V') := by
  intro E hE
  unfold StepModel.rowC
  rw [S.exa_coarseStack hV E hE, exa_zeta hτ hV E hE, propext (exa_coarseMask hV hτ hE)]
  rfl

/-- Agreement of everything that depends on the output cutoff. The two cutoffs may be different, see
`exa_tauAg_good`. -/
structure TauAg (S : exa_Sim 𝒟 m m') (τ τ' : ℝ) (V : TorusConfig M m) (V' : TorusConfig M m') : Prop where
  zeta : S.AgCr 1 (𝒟.model.zeta m τ V) (𝒟.model.zeta m' τ' V')
  rowC : ∀ d0, S.AgCr 1 (𝒟.model.rowC m d0 τ V) (𝒟.model.rowC m' d0 τ' V')
  mask : ∀ E : CoarseRow m, 2 ≤ (E.2.1 : ℕ) → S.In 1 (coarseTurn m E.1 E.2.2) →
    (𝒟.model.coarseMask m' τ' V' (S.cr E) ↔ 𝒟.model.coarseMask m τ V E)

include hτ hV in
lemma exa_tauAg : S.TauAg τ τ V V' where
  zeta := exa_zeta hτ hV
  rowC := exa_rowC hτ hV
  mask := fun _ _ hE => exa_coarseMask hV hτ hE

variable {τ' : ℝ} (hT : S.TauAg τ τ' V V')

include hT in
lemma exa_rowN : S.AgCr 3 (𝒟.model.rowN m τ V) (𝒟.model.rowN m' τ' V') := by
  intro E hE
  unfold StepModel.rowN
  rw [hT.zeta E (S.exa_mono (by omega) hE),
    S.exa_adjOf (S.exa_nuOf hT.zeta) (S.exa_wOf hT.zeta) E hE]

variable (hwt : ∀ (g : Fin 8) (p : Fin 𝒟.L × Fin 𝒟.L), 𝒟.spec.b_wt (vac_blk g p) = 𝒟.spec.b_wt p)
  {tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L} {tag' : TorusSite m' → Fin 𝒟.L × Fin 𝒟.L} (ht : S.AgT tag tag')
  {j : ℕ} (hq : S.AgF j q q')

include hwt ht hq in
lemma exa_obsCenter : S.AgC j (𝒟.model.obsCenter m q tag) (𝒟.model.obsCenter m' q' tag') := by
  intro Y hY
  have h1 : 𝒟.model.blockMean m' q' (S.C Y) = 𝒟.model.blockMean m q Y := S.exa_blockMean hwt hq Y hY
  have h2 : readTorusBlock m' 𝒟.L (S.C Y) q' (tag' (S.C Y)) = readTorusBlock m 𝒟.L Y q (tag Y) := by
    rw [ht Y (S.exa_mono (Nat.zero_le _) hY)]
    exact S.exa_read hq hY _
  unfold StepModel.obsCenter
  rw [h1, h2]
  exact if_congr (S.exa_inObsTube hwt hq hY) rfl rfl

include hV hwt ht hq in
lemma exa_obsStack : S.AgOb j (𝒟.model.obsStack m V q tag) (𝒟.model.obsStack m' V' q' tag') := by
  intro o ho
  have h3 : coarseTurn m' (S.ob o).1 (S.ob o).2 = S.C (coarseTurn m o.1 o.2) := S.exa_turn_rC _ _
  unfold StepModel.obsStack
  rw [h3, hV _ (S.exa_mono (Nat.zero_le _) ho), exa_obsCenter hwt ht hq _ ho]

include hT hq in
lemma exa_rowF (hj : 1 ≤ j) (d0 : ℝ) :
    S.AgFr (j + 1) (𝒟.model.rowF m d0 𝒟.t τ V q) (𝒟.model.rowF m' d0 𝒟.t τ' V' q') := by
  intro f hf
  unfold StepModel.rowF
  rw [S.exa_fineStack hq f hf, S.exa_nuOf hT.zeta f (S.exa_Dmono (by omega) hf),
    propext (exa_fineMask hq hf)]
  rfl

include hT hV hwt ht hq in
lemma exa_rowB (hj : 1 ≤ j) :
    S.AgOb (j + 1) (𝒟.model.rowB m τ V q tag) (𝒟.model.rowB m' τ' V' q' tag') := by
  intro o ho
  unfold StepModel.rowB
  rw [exa_obsStack hV hwt ht hq o (S.exa_mono (by omega) ho),
    S.exa_wOf hT.zeta o (S.exa_mono (by omega) ho)]

include hT hV hwt ht hq in
lemma exa_rowU : S.AgCr (j + 2) (𝒟.model.rowU m τ V q tag) (𝒟.model.rowU m' τ' V' q' tag') := by
  intro E hE
  have h1 : S.AgFr (j + 1) (𝒟.model.fineStack m q) (𝒟.model.fineStack m' q') := S.exa_fineStack hq
  have h2 : S.AgOb (j + 1) (𝒟.model.obsStack m V q tag) (𝒟.model.obsStack m' V' q' tag') := fun o ho =>
    exa_obsStack hV hwt ht hq o (S.exa_mono (by omega) ho)
  unfold StepModel.rowU
  rw [hT.zeta E (S.exa_mono (by omega) hE), S.exa_coarseStack hV E (S.exa_mono (by omega) hE),
    S.exa_adjOf h1 h2 E hE]

end exa_Sim

end PCMMassGap
