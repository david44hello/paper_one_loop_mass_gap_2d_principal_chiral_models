-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeBoundsWeight30B
public import PCMMassGap.Proofs.SectionThreeTests30B
import Mathlib

/-!
# Section 3, bounds of the parts: the first layer

`v1.tex` lines 1280-1286, `[SharpO4, Section 7.1]`. At depth zero the Boltzmann weight is the exponential of the
retained energy times a product over the connected components of the bad bonds. The component weights have the
exact properties and the norm that `lift_cov` asks for, so they are the weights of one regular family of
covering labels.

* `layerW_exact`, `layerW_bound`: the properties of the component weights.
* `mandatorySum_components`: the cover sum of these weights is the product over the components.
* `initial_state_aux`: the first layer.
-/

@[expose] public section

namespace PCMMassGap

namespace Bd

open scoped BigOperators Matrix
open MeasureTheory Classical

variable {M : PCMGroupRep}

/-! ### 1. The exact properties -/

section Exact

variable {r m : ℕ} [NeZero m] {X : Finset (TorusSite m)} {D : Finset (TorusBond m)} {s : ℕ}

lemma TorCond.bonds (h : TorCond r X D s) : ∀ e ∈ D, bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X := by
  intro e he
  rw [h.2.2.1]
  unfold paddedSpinSupp
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inl (by rw [torusSiteDist_self]; exact Nat.zero_le _)⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inr (by rw [torusSiteDist_self]; exact Nat.zero_le _)⟩⟩

lemma TorCond.sub (h : TorCond r X D s) : D ⊆ torB X := fun e he => mem_torB.mpr (h.bonds e he)

lemma end_dist_le (c d : TorusBond m) :
    torusSiteDist m (bondEnd1 c) (bondEnd1 d) ≤ endpointMinDist m c d + 2 := by
  have h1 := torusSiteDist_triangle m (bondEnd1 c) (bondEnd2 c) (bondEnd1 d)
  have h2 := torusSiteDist_triangle m (bondEnd1 c) (bondEnd2 d) (bondEnd1 d)
  have h3 := torusSiteDist_triangle m (bondEnd1 c) (bondEnd2 c) (bondEnd2 d)
  have h4 := torusSiteDist_bondEnds_le_one m c
  have h5 := torusSiteDist_bondEnds_le_one m d
  rw [torusSiteDist_symm] at h5
  unfold endpointMinDist
  omega

/-- The ball around a component with `s` bonds has a record of load `s`: the centers are the first ends of the
bonds. -/
lemma TorCond.record {R : ℕ} (hr : r + 1 ≤ 8 * R) (h : TorCond r X D s) : TorusRecord m R X s := by
  obtain ⟨-, hc, hX, hs⟩ := h
  refine ⟨D.image bondEnd1, Finset.card_image_le.trans hs.ge, fun x hx => ?_, fun u hu v hv => ?_⟩
  · rw [hX] at hx
    obtain ⟨f, hf, h⟩ := (Finset.mem_filter.mp hx).2
    refine ⟨bondEnd1 f, Finset.mem_image_of_mem _ hf, ?_⟩
    rcases h with h | h
    · omega
    · have h1 := torusSiteDist_triangle m x (bondEnd2 f) (bondEnd1 f)
      have h2 := torusSiteDist_bondEnds_le_one m f
      rw [torusSiteDist_symm] at h2
      omega
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    refine (hc a ha b hb).lift bondEnd1 fun c d hcd =>
      ⟨Finset.mem_image_of_mem _ hcd.1, Finset.mem_image_of_mem _ hcd.2.1, ?_⟩
    have h1 := end_dist_le c d
    have h2 := hcd.2.2
    omega

omit [NeZero m] in
lemma torusSiteDist_add (x y a : TorusSite m) : torusSiteDist m (x + a) (y + a) = torusSiteDist m x y := by
  unfold torusSiteDist zmodDist
  simp only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]

/-- Translation of bonds on the torus. -/
def shB (a : TorusSite m) (e : TorusBond m) : TorusBond m := (e.1 + a, e.2)

omit [NeZero m] in
lemma shB_injective (a : TorusSite m) : Function.Injective (shB a) := fun e f h => by
  have h1 : (shB a e).1 = (shB a f).1 := by rw [h]
  have h2 : (shB a e).2 = (shB a f).2 := by rw [h]
  exact Prod.ext (add_right_cancel h1) h2

omit [NeZero m] in
lemma shB_surj (a : TorusSite m) (e : TorusBond m) : ∃ f, shB a f = e :=
  ⟨(e.1 - a, e.2), Prod.ext (sub_add_cancel _ _) rfl⟩

omit [NeZero m] in
lemma shB_end1 (a : TorusSite m) (e : TorusBond m) : bondEnd1 (shB a e) = bondEnd1 e + a := rfl

omit [NeZero m] in
lemma shB_end2 (a : TorusSite m) (e : TorusBond m) : bondEnd2 (shB a e) = bondEnd2 e + a := by
  unfold bondEnd2 shB; exact add_right_comm _ _ _

omit [NeZero m] in
lemma shB_endDist (a : TorusSite m) (e f : TorusBond m) :
    endpointMinDist m (shB a e) (shB a f) = endpointMinDist m e f := by
  unfold endpointMinDist
  simp only [shB_end1, shB_end2, torusSiteDist_add]

lemma layerW_transl {c0 d0 t Rs β : ℝ} (a : TorusSite m) (V : TorusConfig M m) :
    layerW M c0 d0 t Rs β r m (X.image fun x => x + a) (D.image (shB a)) s V =
      layerW M c0 d0 t Rs β r m X D s fun x => V (x + a) := by
  have hia : Function.Injective fun x : TorusSite m => x + a := add_left_injective a
  have hpad : paddedSpinSupp r (D.image (shB a)) = (paddedSpinSupp r D).image fun x => x + a := by
    ext y
    obtain ⟨x, rfl⟩ : ∃ x, x + a = y := ⟨y - a, sub_add_cancel _ _⟩
    rw [hia.mem_finset_image]
    unfold paddedSpinSupp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.exists_mem_image, shB_end1, shB_end2,
      torusSiteDist_add]
  have hc : TorCond r (X.image fun x => x + a) (D.image (shB a)) s ↔ TorCond r X D s := by
    unfold TorCond
    rw [Finset.image_nonempty, connectedFinset_image (adj := fun a b => endpointMinDist m a b ≤ 2 * r)
      (adj' := fun a b => endpointMinDist m a b ≤ 2 * r) (shB a) (shB_injective a).injOn
      (fun e _ f _ => by rw [shB_endDist]), hpad, (Finset.image_injective hia).eq_iff,
      Finset.card_image_of_injective _ (shB_injective a)]
  unfold layerW
  by_cases h : TorCond r X D s
  · rw [ite_eq_left h, ite_eq_left (hc.mpr h)]
    have hE : torB (X.image fun x => x + a) = (torB X).image (shB a) := by
      ext e
      obtain ⟨f, rfl⟩ := shB_surj a e
      rw [(shB_injective a).mem_finset_image, mem_torB, mem_torB, shB_end1, shB_end2, hia.mem_finset_image,
        hia.mem_finset_image]
    rw [hE]
    refine genW_map (shB a) h.sub (shB_injective a).injOn (fun e _ => ?_) fun e _ f _ => ?_
    · change M.chordDist (V (bondEnd1 (shB a e))) (V (bondEnd2 (shB a e))) = _
      rw [shB_end1, shB_end2]; rfl
    · unfold symmBondDist
      rw [shB_endDist]
      exact if_congr (shB_injective a).eq_iff rfl rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hc.mp h')]

omit [NeZero m] in
lemma torMap_zero_fun : torMap (0 : TorusSite m) = projTorus m := funext fun _ => zero_add _

omit [NeZero m] in
lemma torBond_zero_fun : torBond (0 : TorusSite m) = fun e => (projTorus m e.1, e.2) :=
  funext fun _ => Prod.ext (zero_add _) rfl

lemma latDist_of_abs {x : LatticeSite} {k : ℕ} (h : |x.1| + |x.2| ≤ (k : ℤ)) : latDistNat x (0, 0) ≤ k := by
  rw [← latDistNat_le_iff]; simpa only [sub_zero] using h

end Exact

/-- **The component weights have the exact properties of `lift_cov`.** -/
theorem layerW_exact {c0 d0 t Rs β : ℝ} {r : ℕ} (L : ℕ) (Cadm H : ℝ) (hr : r + 1 ≤ 8 * levelRad H) :
    (layerW M c0 d0 t Rs β r).Exact L Cadm H where
  shape m _ _ X D s V h := by
    have hc : TorCond r X D s := by
      by_contra h'; exact h (by unfold layerW; rw [ite_eq_right h'])
    obtain ⟨e, he⟩ := hc.1
    exact ⟨by rw [hc.2.2.2]; exact Finset.card_pos.mpr hc.1, ⟨_, (hc.bonds e he).1⟩, hc.1, hc.bonds, hc.record hr⟩
  fin m _ _ := ⟨Fintype.card (TorusBond m), fun X D s V hs => by
    unfold layerW
    rw [ite_eq_right]
    intro h
    have h1 := Finset.card_le_univ D
    rw [h.2.2.2] at hs
    omega⟩
  loc m _ _ X D s V V' h := by
    unfold layerW
    split_ifs with hc
    · refine genW_congr hc.sub fun e he => ?_
      obtain ⟨h1, h2⟩ := mem_torB.mp he
      change M.chordDist (V (bondEnd1 e)) (V (bondEnd2 e)) = M.chordDist (V' (bondEnd1 e)) (V' (bondEnd2 e))
      rw [h _ h1, h _ h2]
    · rfl
  meas m _ _ X D s := by
    unfold layerW
    by_cases hc : TorCond r X D s
    · simp only [hc, ite_true]
      have h1 : ∀ e : TorusBond m, Measurable fun V : TorusConfig M m => torusBondChord M m V e := fun e =>
        measurable_chordDist_cov M (measurable_pi_apply (bondEnd1 e)) (measurable_pi_apply (bondEnd2 e))
      exact genW_measurable _ _ _ _ _ h1 _ _ _
    · simp only [hc, ite_false]; exact measurable_const
  spin m _ _ X D s _ u v V := by
    have h1 : torusBondChord M m (fun x => u * V x * v) = torusBondChord M m V := funext fun e => by
      unfold torusBondChord torusEdgeChord
      rw [chordDist_mul_right, chordDist_mul_left]
    unfold layerW
    rw [h1]
  transl m _ _ X D s _ a V := layerW_transl a V
  period m m' _ _ hm hm' X D s hs hs' _ hX hD V V' h := by
    have hr' : r ≤ 8 * levelRad H := by omega
    have hX' : ∀ x ∈ X, latDistNat x (0, 0) ≤ 16 * levelRad H * s := fun x hx => latDist_of_abs (hX x hx)
    have h1 := layer_bridge (c0 := c0) (d0 := d0) (t := t) (Rs := Rs) (β := β) (levelPeriod_four_le hm) hr' hs 0 hX' hD V
    have h2 := layer_bridge (c0 := c0) (d0 := d0) (t := t) (Rs := Rs) (β := β) (levelPeriod_four_le hm') hr' hs' 0 hX' hD V'
    rw [torMap_zero_fun, torBond_zero_fun] at h1 h2
    rw [h1, h2]
    refine latW_local hD fun x hx => ?_
    unfold anchoredCfg
    rw [zero_add, zero_add]
    exact h x hx
  square m _ hm X D s hs _ hX hD g V := by
    have hr' : r ≤ 8 * levelRad H := by omega
    have hX' : ∀ x ∈ X, latDistNat x (0, 0) ≤ 16 * levelRad H * s := fun x hx => latDist_of_abs (hX x hx)
    have hgX : ∀ x ∈ X.image (squareSym g), latDistNat x (0, 0) ≤ 16 * levelRad H * s := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [← squareSym_zero g, latDistNat_sq]; exact hX' y hy
    have hgD : BondsIn (D.image (squareBond g)) (X.image (squareSym g)) := fun e he => by
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨h1, h2⟩ := hD f hf
      rcases squareBond_ends g f with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
      · exact ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩
      · exact ⟨Finset.mem_image_of_mem _ h2, Finset.mem_image_of_mem _ h1⟩
    have h1 := layer_bridge (c0 := c0) (d0 := d0) (t := t) (Rs := Rs) (β := β) (levelPeriod_four_le hm) hr' hs 0 hgX hgD V
    have h2 := layer_bridge (c0 := c0) (d0 := d0) (t := t) (Rs := Rs) (β := β) (levelPeriod_four_le hm) hr' hs 0 hX' hD
      fun x => V (coarseTurn m g x)
    rw [torMap_zero_fun, torBond_zero_fun] at h1 h2
    rw [h1, h2, latW_sq g hD]
    refine latW_local hD fun x _ => ?_
    unfold anchoredCfg coarseTurn
    rw [zero_add, zero_add, vac_proj_sym]

/-! ### 2. The norm -/

/-- On a component the weight is the guarded weight of the bad bonds. -/
lemma layerW_eq {c0 d0 t Rs β : ℝ} {r m : ℕ} [NeZero m] {X : Finset (TorusSite m)} {D : Finset (TorusBond m)} {s : ℕ}
    (h : TorCond r X D s) (V : TorusConfig M m) :
    layerW M c0 d0 t Rs β r m X D s V = printedH0GuardedCompWeight M m c0 d0 t Rs β r V D := by
  have h1 : deletedGoodRowsOfComp M m t Rs r V D = (torB X).filter fun e => torusBondChord M m V e ≤ t ∧
      ∃ f ∈ D, t * Real.exp ((symmBondDist m e f : ℝ) / Rs) < torusBondChord M m V f := by
    ext e
    unfold deletedGoodRowsOfComp
    rw [Finset.mem_filter, Finset.mem_filter, mem_torB, ← h.2.2.1]
    unfold isDeletedBy
    simp only [Finset.mem_univ, true_and, and_assoc]
  unfold layerW printedH0GuardedCompWeight printedH0CompWeight genW
  rw [ite_eq_left h, h1]
  congr!

/-- **The norm of the component weights.** A component with `k` bad bonds weighs at most `exp(-c p² k)`, against
the number of components at a site and the price of the load. -/
theorem layerW_bound {c0 d0 Rs β P H : ℝ} (hc0 : c0 ≤ 1) (hd0 : 0 ≤ d0) (hd0_lt : d0 < 1 / 2) (hH : 1 < H)
    (hβ : H / 2 ≤ β) {r : ℕ} (L : ℕ) (Cadm : ℝ)
    (hhit : ∀ (m : ℕ) [NeZero m] (x₀ : TorusSite m),
      (∑ C ∈ Finset.univ.filter (fun C : Finset (TorusBond m) =>
          C.Nonempty ∧ IsConnectedFinset (fun a b => endpointMinDist m a b ≤ 2 * r) C ∧ x₀ ∈ paddedSpinSupp r C),
        Real.exp (classExponent * (C.card : ℝ)) *
          Real.exp (-((1 / 2 - d0) / 2) * ((Real.log H) ^ P) ^ 2 * (C.card : ℝ))) ≤ covCap P H) :
    (layerW M c0 d0 (terminalCutoff P H) Rs β r).Bound L Cadm H classExponent (covCap P H) := by
  intro m _ _
  let F : Finset (TorusBond m) → ℝ := fun C =>
    Real.exp (-((1 / 2 - d0) / 2) * ((Real.log H) ^ P) ^ 2 * (C.card : ℝ))
  let N : (Finset (TorusSite m) × Finset (TorusBond m)) × ℕ → ℝ := fun l =>
    if TorCond r l.1.1 l.1.2 l.2 then F l.1.2 else 0
  have hF : ∀ C, 0 < F C := fun C => Real.exp_pos _
  refine ⟨N, fun l => ?_, fun X D s V => ?_, fun x Λ => ?_⟩
  · simp only [N]; split_ifs; exacts [(hF _).le, le_rfl]
  · simp only [N]
    by_cases h : TorCond r X D s
    · rw [ite_eq_left h, layerW_eq h]
      obtain ⟨h1, h2⟩ := (printedH0GuardedCompWeight_global_band_decay M m (c0 := c0) (d0 := d0) (R_star := Rs)
        (β := β) (H_j := H) (p_j := (Real.log H) ^ P) hc0 hd0 hd0_lt (by linarith) hβ
        (Real.rpow_pos_of_pos (Real.log_pos hH) _) r D).1 V
      rw [abs_of_nonneg (show 0 ≤ printedH0GuardedCompWeight M m c0 d0 (terminalCutoff P H) Rs β r V D from h1)]
      exact h2
    · rw [ite_eq_right h]
      unfold layerW
      rw [ite_eq_right h, abs_zero]
  · have h1 : ∑ l ∈ Λ.filter (fun l => x ∈ l.1.1), Real.exp (classExponent * l.2) * N l =
        ∑ l ∈ (Λ.filter fun l => x ∈ l.1.1).filter (fun l => TorCond r l.1.1 l.1.2 l.2),
          Real.exp (classExponent * (l.1.2.card : ℝ)) * F l.1.2 := by
      rw [Finset.sum_filter (fun l : (Finset (TorusSite m) × Finset (TorusBond m)) × ℕ => TorCond r l.1.1 l.1.2 l.2)]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [N]
      split_ifs with h
      · rw [← h.2.2.2]
      · rw [mul_zero]
    have hinj : Set.InjOn (fun l : (Finset (TorusSite m) × Finset (TorusBond m)) × ℕ => l.1.2)
        ↑((Λ.filter fun l => x ∈ l.1.1).filter fun l => TorCond r l.1.1 l.1.2 l.2) := by
      intro l hl l' hl' h
      have c1 := (Finset.mem_filter.mp hl).2
      have c2 := (Finset.mem_filter.mp hl').2
      have h' : l.1.2 = l'.1.2 := h
      refine Prod.ext (Prod.ext ?_ h') ?_
      · rw [c1.2.2.1, c2.2.2.1, h']
      · rw [c1.2.2.2, c2.2.2.2, h']
    rw [h1, ← Finset.sum_image (f := fun C : Finset (TorusBond m) =>
      Real.exp (classExponent * (C.card : ℝ)) * F C) hinj]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun C hC => ?_) fun C _ _ =>
      mul_nonneg (Real.exp_pos _).le (hF C).le) (hhit m x)
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨hl1, c1⟩ := Finset.mem_filter.mp hl
    have hx := (Finset.mem_filter.mp hl1).2
    rw [c1.2.2.1] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c1.1, c1.2.1, hx⟩

/-! ### 3. The cover sum of the component weights -/

/-- Between two sites of distance at most `2 r` there is a site within `r` of both. -/
lemma exists_mid {m r : ℕ} [NeZero m] {x y : TorusSite m} (h : torusSiteDist m x y ≤ 2 * r) :
    ∃ z, torusSiteDist m z x ≤ r ∧ torusSiteDist m z y ≤ r := by
  obtain ⟨u, hu, hd⟩ := exists_torMap_eq x y
  have half : ∀ a : ℤ, ∃ b : ℤ, b.natAbs = a.natAbs / 2 ∧ (b - a).natAbs = a.natAbs - a.natAbs / 2 := by
    intro a
    rcases le_total 0 a with h | h
    · exact ⟨a / 2, by omega, by omega⟩
    · exact ⟨-((-a) / 2), by omega, by omega⟩
  obtain ⟨b, hb, hb'⟩ := half u.1
  obtain ⟨c, hc, hc'⟩ := half u.2
  rw [← hd] at h
  unfold latDistNat at h
  simp only [sub_zero] at h
  refine ⟨torMap x (b, u.2 - c), ?_, ?_⟩
  · have h1 := torusSiteDist_proj_le x (b, u.2 - c) (0, 0)
    change torusSiteDist m (torMap x (b, u.2 - c)) (torMap x (0, 0)) ≤ _ at h1
    rw [torMap_zero] at h1
    refine h1.trans ?_
    unfold latDistNat
    simp only [sub_zero]
    omega
  · have h1 := torusSiteDist_proj_le x (b, u.2 - c) u
    change torusSiteDist m (torMap x (b, u.2 - c)) (torMap x u) ≤ _ at h1
    rw [hu] at h1
    refine h1.trans ?_
    unfold latDistNat
    simp only
    omega

/-- If the balls around two bonds do not meet, the bonds are farther than `2 r`. -/
lemma far_of_disjoint {m r : ℕ} [NeZero m] {C₁ C₂ : Finset (TorusBond m)}
    (h : Disjoint (paddedSpinSupp r C₁) (paddedSpinSupp r C₂)) :
    ¬∃ f₁ ∈ C₁, ∃ f₂ ∈ C₂, endpointMinDist m f₁ f₂ ≤ 2 * r := by
  rintro ⟨f₁, h1, f₂, h2, hd⟩
  have key : ∀ x y : TorusSite m, (x = bondEnd1 f₁ ∨ x = bondEnd2 f₁) → (y = bondEnd1 f₂ ∨ y = bondEnd2 f₂) →
      torusSiteDist m x y ≤ 2 * r → False := by
    intro x y hx hy hxy
    obtain ⟨z, hz1, hz2⟩ := exists_mid hxy
    refine Finset.disjoint_left.mp h (Finset.mem_filter.mpr ⟨Finset.mem_univ z, f₁, h1, ?_⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ z, f₂, h2, ?_⟩)
    · rcases hx with rfl | rfl; exacts [Or.inl hz1, Or.inr hz1]
    · rcases hy with rfl | rfl; exacts [Or.inl hz2, Or.inr hz2]
  unfold endpointMinDist at hd
  rcases min_le_iff.mp hd with hd | hd <;> rcases min_le_iff.mp hd with hd | hd
  · exact key _ _ (Or.inl rfl) (Or.inl rfl) hd
  · exact key _ _ (Or.inl rfl) (Or.inr rfl) hd
  · exact key _ _ (Or.inr rfl) (Or.inl rfl) hd
  · exact key _ _ (Or.inr rfl) (Or.inr rfl) hd

lemma paddedComponents_connected {m : ℕ} (Bad : Finset (TorusBond m)) (d : ℕ) {C : Finset (TorusBond m)}
    (hC : C ∈ paddedComponents Bad d) : IsConnectedFinset (fun a b => endpointMinDist m a b ≤ d) C := by
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hC
  intro u hu v hv
  have huv : paddedReachable Bad d u v :=
    paddedReachable_trans Bad d (paddedReachable_symm Bad d (Finset.mem_filter.mp hu).2) (Finset.mem_filter.mp hv).2
  have key : ∀ w, paddedReachable Bad d u w → w ∈ paddedComp Bad d f ∧ Relation.ReflTransGen
      (fun a b => a ∈ paddedComp Bad d f ∧ b ∈ paddedComp Bad d f ∧ endpointMinDist m a b ≤ d) u w := by
    intro w hw
    induction hw with
    | refl => exact ⟨hu, Relation.ReflTransGen.refl⟩
    | tail _ hs ih =>
      have h1 := Finset.mem_filter.mpr ⟨hs.2.1, paddedReachable_trans Bad d (Finset.mem_filter.mp ih.1).2
        (Relation.ReflTransGen.single hs)⟩
      exact ⟨h1, ih.2.tail ⟨ih.1, h1, hs.2.2⟩⟩
  exact (key v huv).2

/-- A mandatory sum with one family that has a nonzero product. -/
lemma mandatorySum_single {Site Bond : Type*} [Fintype Site] [DecidableEq Site] [Fintype Bond] [DecidableEq Bond]
    (k : Finset Site → Finset Bond → ℝ) (Bad : Finset Bond) (Γ₀ : Finset (Finset Site × Finset Bond))
    (h₀ : (∀ γ ∈ Γ₀, γ.1.Nonempty ∧ γ.2.Nonempty) ∧
      (↑Γ₀ : Set (Finset Site × Finset Bond)).PairwiseDisjoint Prod.fst ∧
      (↑Γ₀ : Set (Finset Site × Finset Bond)).PairwiseDisjoint Prod.snd ∧ Γ₀.biUnion Prod.snd = Bad)
    (h : ∀ Γ : Finset (Finset Site × Finset Bond),
      (↑Γ : Set (Finset Site × Finset Bond)).PairwiseDisjoint Prod.fst →
      (↑Γ : Set (Finset Site × Finset Bond)).PairwiseDisjoint Prod.snd → Γ.biUnion Prod.snd = Bad →
      Γ ≠ Γ₀ → ∏ γ ∈ Γ, k γ.1 γ.2 = 0) :
    mandatorySum k Bad = ∏ γ ∈ Γ₀, k γ.1 γ.2 := by
  unfold mandatorySum
  refine Finset.sum_eq_single_of_mem Γ₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩) fun Γ hΓ hne => ?_
  obtain ⟨-, -, h1, h2, h3⟩ := Finset.mem_filter.mp hΓ
  exact h Γ h1 h2 h3 hne

/-- **The cover sum.** If a label has weight `w D` when `D` is connected and `X` is its ball, and zero otherwise, the
mandatory sum is the product over the components of the bad bonds. -/
theorem mandatorySum_components {m : ℕ} [NeZero m] (r : ℕ) (Bad : Finset (TorusBond m))
    (w : Finset (TorusBond m) → ℝ) (k : Finset (TorusSite m) → Finset (TorusBond m) → ℝ)
    (hk : ∀ X D, k X D = if D.Nonempty ∧ IsConnectedFinset (fun a b => endpointMinDist m a b ≤ 2 * r) D ∧
      X = paddedSpinSupp r D then w D else 0) :
    mandatorySum k Bad = ∏ C ∈ paddedComponents Bad (2 * r), w C := by
  obtain ⟨hne, -, hdisj, hdisjC, hun⟩ := paddedComponents_properties Bad r
  let pr : Finset (TorusBond m) → Finset (TorusSite m) × Finset (TorusBond m) := fun C => (paddedSpinSupp r C, C)
  have hpr : Function.Injective pr := fun _ _ h => congrArg Prod.snd h
  have hsupp : ∀ C : Finset (TorusBond m), C.Nonempty → (paddedSpinSupp r C).Nonempty := fun C ⟨f, hf⟩ =>
    ⟨bondEnd1 f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, Or.inl (by
      rw [torusSiteDist_self]; exact Nat.zero_le _)⟩⟩
  rw [mandatorySum_single k Bad ((paddedComponents Bad (2 * r)).image pr)]
  · rw [Finset.prod_image hpr.injOn]
    refine Finset.prod_congr rfl fun C hC => ?_
    simp only [pr]
    rw [hk, ite_eq_left ⟨(hne C hC).1, paddedComponents_connected Bad _ hC, rfl⟩]
  · refine ⟨fun γ hγ => ?_, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_, ?_⟩
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hγ
      exact ⟨hsupp C (hne C hC).1, (hne C hC).1⟩
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      exact hdisj C hC C' hC' fun h => hab (by rw [h])
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      exact hdisjC C hC C' hC' fun h => hab (by rw [h])
    · rw [Finset.image_biUnion]
      exact hun
  · intro Γ hΓ2 hΓ3 hΓ4 hne'
    by_contra h0
    refine hne' ?_
    have hall : ∀ γ ∈ Γ, γ.2.Nonempty ∧ IsConnectedFinset (fun a b => endpointMinDist m a b ≤ 2 * r) γ.2 ∧
        γ.1 = paddedSpinSupp r γ.2 := fun γ hγ => by
      have h1 := Finset.prod_ne_zero_iff.mp h0 γ hγ
      by_contra h2
      exact h1 (by rw [hk, ite_eq_right h2])
    have hF : Γ.image Prod.snd = paddedComponents Bad (2 * r) := by
      refine mandatory_cover_unique_eq_paddedComponents Bad r _ (fun C hC => ?_) (fun C hC => ?_) ⟨?_, ?_, ?_⟩
      · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hC
        exact (hall γ hγ).1
      · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hC
        exact (hall γ hγ).2.1
      · intro C₁ h1 C₂ h2 h12
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.mp h2
        refine far_of_disjoint ?_
        have h3 : Disjoint γ.1 γ'.1 := hΓ2 hγ hγ' fun h => h12 (by rw [h])
        rwa [(hall γ hγ).2.2, (hall γ' hγ').2.2] at h3
      · intro C₁ h1 C₂ h2 h12
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.mp h2
        exact hΓ3 hγ hγ' fun h => h12 (by rw [h])
      · rw [Finset.image_biUnion]
        exact hΓ4
    rw [← hF]
    ext γ
    constructor
    · intro hγ
      exact Finset.mem_image.mpr ⟨γ.2, Finset.mem_image_of_mem _ hγ, Prod.ext (hall γ hγ).2.2.symm rfl⟩
    · intro hγ
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hγ
      obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.mp hC
      have h1 : pr γ'.2 = γ' := Prod.ext (hall γ' hγ').2.2.symm rfl
      rwa [h1]

/-- The cover sum of the component weights is the cover of the first layer. -/
theorem layer_cover (c0 d0 t Rs β : ℝ) (r : ℕ) {m : ℕ} [NeZero m] (V : TorusConfig M m) :
    mandatorySum (fun X D => ∑' s : ℕ, layerW M c0 d0 t Rs β r m X D s V) (badBonds M m t V) =
      printedH0Cover M m c0 d0 t Rs β r V := by
  unfold printedH0Cover
  refine mandatorySum_components r _ _ _ fun X D => ?_
  rw [tsum_eq_single D.card fun s hs => by
    unfold layerW
    exact ite_eq_right fun h => hs h.2.2.2]
  by_cases h : D.Nonempty ∧ IsConnectedFinset (fun a b => endpointMinDist m a b ≤ 2 * r) D ∧ X = paddedSpinSupp r D
  · rw [ite_eq_left h, layerW_eq ⟨h.1, h.2.1, h.2.2, rfl⟩]
  · rw [ite_eq_right h]
    unfold layerW
    exact ite_eq_right fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩

/-! ### 4. The first layer -/

/-- For large `H` the reading radius of the masks is smaller than the radius `R`: it is of order `log H`. -/
lemma exists_readingRadius_le (M : PCMGroupRep) {Rs P : ℝ} (hRs : 0 < Rs) (hP : 0 ≤ P) :
    ∃ H₀ : ℝ, 8 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      maskReadingRadius M (terminalCutoff P H) Rs + 1 ≤ 8 * levelRad H ∧ 1 ≤ levelRad H := by
  set a : ℝ := Real.log (2 * Real.sqrt M.repDim + 1) with ha
  have hs0 : 0 ≤ Real.sqrt (M.repDim : ℝ) := Real.sqrt_nonneg _
  have ha0 : 0 ≤ a := Real.log_nonneg (by linarith)
  refine ⟨max 8 (Real.exp (Rs * (a + 1) + 2)), le_max_left _ _, fun H hH => ?_⟩
  have h8 : 8 ≤ H := (le_max_left _ _).trans hH
  have h0 : 0 < H := by linarith
  set u := Real.log H with hu
  have hu1 : Rs * (a + 1) + 2 ≤ u := by
    have h1 := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hH)
    rwa [Real.log_exp] at h1
  have hRa : 0 ≤ Rs * (a + 1) := by positivity
  have hu2 : 2 ≤ u := by linarith
  have hp1 : 1 ≤ u ^ P := Real.one_le_rpow (by linarith) hP
  have hrt : 0 < H ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos h0 _
  have hrt1 : H ^ (1 / 2 : ℝ) ≤ H := by
    calc H ^ (1 / 2 : ℝ) ≤ H ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = H := Real.rpow_one H
  have ht : terminalCutoff P H = (H ^ (1 / 2 : ℝ))⁻¹ * u ^ P := by
    unfold terminalCutoff; rw [Real.rpow_neg h0.le]
  have h1 : max 1 (2 * Real.sqrt (M.repDim : ℝ) / terminalCutoff P H) ≤ (2 * Real.sqrt M.repDim + 1) * H := by
    refine max_le (by nlinarith) ?_
    rw [ht]
    have h2 : 2 * Real.sqrt (M.repDim : ℝ) / ((H ^ (1 / 2 : ℝ))⁻¹ * u ^ P) =
        2 * Real.sqrt M.repDim * H ^ (1 / 2 : ℝ) / u ^ P := by field_simp
    rw [h2]
    calc 2 * Real.sqrt M.repDim * H ^ (1 / 2 : ℝ) / u ^ P ≤ 2 * Real.sqrt M.repDim * H ^ (1 / 2 : ℝ) :=
          div_le_self (by positivity) hp1
      _ ≤ 2 * Real.sqrt M.repDim * H := mul_le_mul_of_nonneg_left hrt1 (by positivity)
      _ ≤ _ := by nlinarith
  have h2 : Real.log (max 1 (2 * Real.sqrt (M.repDim : ℝ) / terminalCutoff P H)) ≤ a + u := by
    refine (Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) h1).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) h0.ne']
  have h3 : (maskReadingRadius M (terminalCutoff P H) Rs : ℝ) ≤ Rs * (a + u) + 1 := by
    unfold maskReadingRadius
    refine (Nat.ceil_lt_add_one (mul_nonneg hRs.le (Real.log_nonneg (le_max_left _ _)))).le.trans ?_
    linarith [mul_le_mul_of_nonneg_left h2 hRs.le]
  have h4 : u ^ 2 ≤ (levelRad H : ℝ) := Nat.le_ceil _
  have h5 : Rs * (a + u) + 2 ≤ u ^ 2 := by
    have e1 : Rs * a ≤ Rs * a * u := le_mul_of_one_le_right (by positivity) (by linarith)
    have e2 : (Rs * (a + 1) + 2) * u ≤ u * u := mul_le_mul_of_nonneg_right hu1 (by linarith)
    nlinarith
  constructor
  · have h6 : ((maskReadingRadius M (terminalCutoff P H) Rs + 1 : ℕ) : ℝ) ≤ ((8 * levelRad H : ℕ) : ℝ) := by
      push_cast
      nlinarith [sq_nonneg u]
    exact_mod_cast h6
  · have h6 : (1 : ℝ) ≤ (levelRad H : ℝ) := by nlinarith
    exact_mod_cast h6

/-- **The first layer.** At depth zero the Boltzmann weight is in the class, with zero lists, zero errors and the
connected cover of the bad bonds. TeX: 1280-1286, `[SharpO4, Section 7.1]`. -/
theorem initial_state_aux (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (σ : ℝ)
    {L : ℕ} (hL : 2 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) {d0 : ℝ}
    (hd0 : 0 < d0) (hd0_lt : d0 < fam.c0 / 16) (Cadm P : ℝ) (hP : 2 ≤ P) :
    ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H → ∀ b : ℝ, H / 2 ≤ b → b ≤ 2 * H →
      ∃ S : ClassState M, InClass T L Cadm P H S ∧
        ∀ (n : ℕ) [NeZero n], LevelPeriod M L Cadm H n → ∀ V : TorusConfig M n,
          classWeight T fam d0 (CanonLists.zero M σ) P 0 H b S n V = torusBoltzmannWeight M n b V := by
  have hc1 := fam.hc0_le_one
  have hd : d0 < 1 / 2 := by linarith
  have hRs : 0 < maskLen fam := div_pos (by norm_num) fam.hm_op
  have hA : (0 : ℝ) ≤ classExponent := by norm_num [classExponent]
  obtain ⟨H₁, h8, hrad⟩ := exists_readingRadius_le M hRs (show 0 ≤ P by linarith)
  obtain ⟨H₂, -, hhit⟩ := printedH0_spin_site_hit_sum_le_exp_neg_quarter M (d0 := d0) (R_star := maskLen fam) (P := P)
    (C_load := classExponent) hd0.le hd hRs hP hA
  refine ⟨max H₁ H₂, fun H hH b hb1 hb2 => ?_⟩
  have hH1 := (le_max_left _ _).trans hH
  have hH8 : 8 ≤ H := h8.trans hH1
  obtain ⟨hr, hR⟩ := hrad H hH1
  have ht : 0 < terminalCutoff P H :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)
  set r := maskReadingRadius M (terminalCutoff P H) (maskLen fam) with hrdef
  have hw := layerW_exact (M := M) (c0 := fam.c0) (d0 := d0) (t := terminalCutoff P H) (Rs := maskLen fam) (β := b)
    L Cadm H hr
  have hbd := layerW_bound (M := M) (c0 := fam.c0) (Rs := maskLen fam) (P := P) hc1 hd0.le hd (by linarith) hb1
    (r := r) L Cadm fun m _ x₀ => hhit m H ((le_max_right _ _).trans hH) x₀
  obtain ⟨G, hG, hGw⟩ := lift_cov M hL (Real.exp_pos _).le hR hA _ hw hbd
  have h0 := ClassState.zero_inClass (M := M) T L Cadm P (show 0 ≤ H by linarith)
  refine ⟨⟨0, ErrFamily.zero M, G⟩, ⟨h0.theta_le, h0.err_reg, h0.err_square, h0.err_normalized, hG⟩,
    fun n _ hn V => ?_⟩
  have e1 : kinEnergy (M := M) fam d0 0 n (terminalCutoff P H) =
      printedH0Energy M n fam.c0 d0 (terminalCutoff P H) (maskLen fam) :=
    funext fun V => kinEnergy_zero fam d0 n _ V
  have e2 : ClassState.regularPart ⟨0, ErrFamily.zero M, G⟩ T (CanonLists.zero M σ) P H b n = fun _ => 0 := by
    funext V
    unfold ClassState.regularPart ErrFamily.anchorSum
    simp [listsAt_zero, ErrFamily.zero]
  have e3 : ClassState.coverPart ⟨0, ErrFamily.zero M, G⟩ P H n =
      printedH0Cover M n fam.c0 d0 (terminalCutoff P H) (maskLen fam) b r := by
    funext V
    rw [← layer_cover]
    unfold ClassState.coverPart
    exact congrArg (fun k => mandatorySum k _) (funext fun X => funext fun D => hGw n hn V X D)
  unfold classWeight
  rw [e1, e2, e3]
  exact printedH0_exact_boltzmann_factorization M n ht hRs le_rfl V

end Bd

end PCMMassGap
