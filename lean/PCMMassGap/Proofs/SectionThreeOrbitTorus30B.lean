-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitKernel30B
public import PCMMassGap.Proofs.KineticCompensationAndBulkDrift30B
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib

/-!
# Section 3, the canonical orbit: finite periods

On a torus of coarse side `m` the connected contraction uses the folded pair values and sums over the
translations of the torus. At a periodic coarse field that is bounded by `R` it differs from the
contraction on `ℤ²` by at most `B exp(-c m)` (`torus_compare`). This is the error allowed in
`IsCanonicalStep`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

variable {d r : ℕ}

/-! ### 1. Centered representatives -/

/-- The representative of a torus site with coordinates in `(-m/2, m/2]`. -/
def cen {m : ℕ} (z : TorusSite m) : LatticeSite := (z.1.valMinAbs, z.2.valMinAbs)

lemma projTorus_cen {m : ℕ} (z : TorusSite m) : projTorus m (cen z) = z :=
  Prod.ext z.1.coe_valMinAbs z.2.coe_valMinAbs

lemma cen_injective {m : ℕ} : Function.Injective (cen (m := m)) := fun a b h => by
  rw [← projTorus_cen a, h, projTorus_cen]

/-- A site that is not a centered representative is far from the origin. -/
lemma far_of_ne_cen {m : ℕ} [NeZero m] {x : LatticeSite} (h : cen (projTorus m x) ≠ x) :
    (m : ℝ) / 2 ≤ latDist x 0 := by
  have key : (m : ℤ) ≤ 2 * (|x.1| + |x.2|) := by
    by_contra hcon
    push Not at hcon
    refine h (Prod.ext ?_ ?_)
    · refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_, ?_⟩
      · have := neg_abs_le x.1; have := abs_nonneg x.2; omega
      · have := le_abs_self x.1; have := abs_nonneg x.2; omega
    · refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_, ?_⟩
      · have := neg_abs_le x.2; have := abs_nonneg x.1; omega
      · have := le_abs_self x.2; have := abs_nonneg x.1; omega
  have h2 : (m : ℝ) ≤ 2 * latDist x 0 := by
    unfold latDist
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
    exact_mod_cast key
  linarith

lemma zmodDist_zero_eq (n : ℕ) [NeZero n] (a : ZMod n) : zmodDist n a 0 = a.valMinAbs.natAbs := by
  unfold zmodDist
  rw [sub_zero, zero_sub, ZMod.valMinAbs_natAbs_eq_min]
  by_cases h : a = 0
  · subst h; simp
  · rw [ZMod.neg_val, if_neg h]

lemma zmodDist_scale (m L : ℕ) [NeZero m] [NeZero L] (a : ZMod m) :
    zmodDist (m * L) ((L * a.valMinAbs : ℤ) : ZMod (m * L)) 0 = L * a.valMinAbs.natAbs := by
  rw [zmodDist_zero_eq]
  have h := a.valMinAbs_mem_Ioc
  have hL : (0 : ℤ) < L := by exact_mod_cast NeZero.pos L
  have h1 : ((L * a.valMinAbs : ℤ) : ZMod (m * L)).valMinAbs = L * a.valMinAbs := by
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_, ?_⟩
    · push_cast; nlinarith [h.1]
    · push_cast; nlinarith [h.2]
  rw [h1, Int.natAbs_mul, Int.natAbs_natCast]

/-- The torus distance of the center of a block from the origin. -/
lemma torusL1Dist_cen {m L : ℕ} [NeZero m] [NeZero L] (z : TorusSite m) :
    torusL1Dist (m * L) (projTorus (m * L) (latScale L (cen z))) (projTorus (m * L) 0) =
      L * latDist (cen z) 0 := by
  unfold torusL1Dist projTorus latScale cen latDist
  simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero, sub_zero]
  rw [zmodDist_scale, zmodDist_scale]
  push_cast
  rw [Nat.cast_natAbs, Nat.cast_natAbs]
  push_cast
  ring

lemma torusL1Dist_proj_le {n : ℕ} [NeZero n] (x y : LatticeSite) :
    torusL1Dist n (projTorus n x) (projTorus n y) ≤ latDist x y := by
  have h := torusL1Dist_le_latDist_lift n (projTorus n x) (projTorus n y)
    ((y.1 / (n : ℤ), y.2 / (n : ℤ)) - (x.1 / (n : ℤ), x.2 / (n : ℤ)))
  refine h.trans (le_of_eq ?_)
  have e : ∀ u : LatticeSite, u = latAdd (liftSite (projTorus n u))
      (latScale (n : ℤ) (u.1 / (n : ℤ), u.2 / (n : ℤ))) := fun u =>
    ((torusLatticeEquiv n).apply_symm_apply u).symm
  conv_rhs => rw [e x, e y]
  rw [← latDist_add_oc _ _ (latScale (n : ℤ) (x.1 / (n : ℤ), x.2 / (n : ℤ)))]
  congr 1
  unfold latAdd latScale
  ext <;> simp <;> ring

/-! ### 2. The connected contraction on the torus -/

/-- One term of the contraction on the torus, at a choice of lifts of the translations. -/
noncomputable def torTerm (L : ℕ) (C' : FLeg d → FLeg d → ℝ) (V : Fin (r + 1) → Fam (Leg d))
    (Y : CLeg d → ℝ) (i : ∀ t, (V t).ι) (O : Fin r → LatticeSite) : ℝ :=
  (∏ t, ((V t).a (i t)).1) * conn C' (fLists L (fun t => (V t).m (i t)) O) *
    mprod Y (cList (fun t => (V t).m (i t)) O)

lemma prod_fst {T : Type} [Fintype T] (f : T → RPair) : (∏ t, f t).1 = ∏ t, (f t).1 :=
  map_prod (RingHom.fst ℝ ℝ) f Finset.univ

lemma conn_fst {X : Type} (C : X → X → RPair) (l : Fin (r + 1) → List X) :
    (conn C l).1 = conn (fun x y => (C x y).1) l := map_conn (RingHom.fst ℝ ℝ) C l

/-- The first component of a term of the contraction on `ℤ²`. -/
lemma connFam_term_fst (L : ℕ) (C : FLeg d → FLeg d → RPair) (V : Fin (r + 1) → Fam (Leg d))
    (Y : CLeg d → ℝ) (p : (connFam L C V).ι) :
    ((connFam L C V).term Y p).1 = torTerm L (fun x y => (C x y).1) V Y p.1 p.2 := by
  change (mprod Y (cList (fun t => (V t).m (p.1 t)) p.2) •
    ((∏ t, (V t).a (p.1 t)) * conn C (fLists L (fun t => (V t).m (p.1 t)) p.2))).1 = _
  rw [Prod.smul_fst, Prod.fst_mul, prod_fst, conn_fst, smul_eq_mul]
  unfold torTerm; ring

lemma abs_mprod_cList_le {R : ℝ} (hR : 1 ≤ R) {Y : CLeg d → ℝ} (hY : ∀ y, |Y y| ≤ R) {D : ℕ}
    {l : Fin (r + 1) → List (Leg d)} (hl : ∀ t, (l t).length ≤ D) (O : Fin r → LatticeSite) :
    |mprod Y (cList l O)| ≤ R ^ ((r + 1) * D) := by
  rw [abs_mprod]
  refine (mprod_le_mprod (fun _ => abs_nonneg _) hY _).trans ?_
  rw [mprod_const]
  refine pow_le_pow_right₀ hR ?_
  unfold cList
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  calc ∑ t, ((List.length ∘ fun t => (cPart (l t)).map (shC (shifts O t))) t)
      ≤ ∑ _t : Fin (r + 1), D := Finset.sum_le_sum fun t _ => by
        simp only [Function.comp_apply, List.length_map]
        have := length_cPart_add_fPart (l t)
        have := hl t
        omega
    _ = _ := by simp

/-- The terms of the contraction on `ℤ²` are summable at every bounded coarse field. -/
lemma connFam_term_summable {L D : ℕ} [NeZero L] {K β ε τ R : ℝ} (C : FLeg d → FLeg d → RPair)
    (hC : ∀ x y, pairNorm 0 (C x y) ≤ K * Real.exp (-ε * (latDist x.1 y.1 / L)))
    (V : Fin (r + 1) → Fam (Leg d)) (hV : ∀ t, (V t).NormLe 0 (lwt L τ 0) β)
    (hD : ∀ t i, ((V t).m i).length ≤ D) (hετ : ε ≤ τ) (hK : 1 ≤ K) (hε : 0 < ε) (Y : CLeg d → ℝ)
    (hR : 1 ≤ R) (hY : ∀ y, |Y y| ≤ R) : Summable ((connFam L C V).term Y) := by
  obtain ⟨B, hB, h⟩ := connFam_normLe r D (β := β) (σ := 0) hK hε.le le_rfl hετ (hε.le.trans hετ)
    (by rw [mul_zero]; positivity)
  have hs := (h le_rfl C hC V hV hD).summable le_rfl fun y => (cwt_pos 0 y).le
  refine Summable.of_norm_bounded (hs.mul_left (R ^ ((r + 1) * D))) fun p => ?_
  unfold Fam.term
  rw [norm_smul, Real.norm_eq_abs]
  have h1 : |mprod Y ((connFam L C V).m p)| ≤ R ^ ((r + 1) * D) :=
    abs_mprod_cList_le hR hY (fun t => hD t (p.1 t)) p.2
  have h2 : 1 ≤ mprod (cwt 0) ((connFam L C V).m p) := one_le_mprod (fun y => one_le_cwt le_rfl y) _
  have h3 := pairNorm_nonneg le_rfl ((connFam L C V).a p)
  refine mul_le_mul h1 ((norm_le_pairNorm le_rfl _).trans (le_mul_of_one_le_right h3 h2))
    (norm_nonneg _) (by positivity)

set_option maxHeartbeats 800000 in
/-- **Finite periods.** The contraction with folded pair values, summed over the torus, agrees with the
contraction on `ℤ²` up to an exponentially small error. -/
theorem torus_compare (r D : ℕ) {K β ε τ c₀ R : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) (hετ : 2 * ε ≤ τ)
    (hc₀ : 0 < c₀) (hR : 1 ≤ R) :
    ∃ B c : ℝ, 0 ≤ B ∧ 0 < c ∧ ∀ {d L m : ℕ} [NeZero L] [NeZero m] (C : FLeg d → FLeg d → RPair)
      (C' : FLeg d → FLeg d → ℝ),
      (∀ x y, pairNorm 0 (C x y) ≤ K * Real.exp (-ε * (latDist x.1 y.1 / L))) →
      (∀ x y, |C' x y| ≤ K * Real.exp (-ε *
        (torusL1Dist (m * L) (projTorus (m * L) x.1) (projTorus (m * L) y.1) / L))) →
      (∀ x y, latDist x.1 y.1 / L ≤ m / 2 → |C' x y - (C x y).1| ≤ K * Real.exp (-c₀ * m)) →
      ∀ V : Fin (r + 1) → Fam (Leg d), (∀ t, (V t).NormLe 0 (lwt L τ 0) β) →
        (∀ t i, ((V t).m i).length ≤ D) → ∀ Y : CLeg d → ℝ, (∀ y, |Y y| ≤ R) →
        (∀ O, Summable fun i => torTerm L C' V Y i O) ∧
        |∑ z : Fin r → TorusSite m, ∑' i, torTerm L C' V Y i (fun t => cen (z t)) -
          ((connFam L C V).ev Y).1| ≤ B * Real.exp (-c * m) := by
  obtain ⟨K₁, hK₁, hdec⟩ := conn_shift_decay r D hK
  obtain ⟨K₂, hK₂, hlip⟩ := conn_lipschitz r ((r + 1) * D) hK
  set κ : ℝ := ε / (r + 1) ^ 2 with hκ
  have hr1 : (1 : ℝ) ≤ (r + 1) ^ 2 := one_le_pow₀ (by have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith)
  have hκ0 : 0 < κ := by positivity
  have hκε : κ ≤ ε := div_le_self hε.le hr1
  set c : ℝ := min (c₀ / 2) (κ / 16) with hc
  set κ' : ℝ := min (4 * c₀) (κ / 2) with hκ'
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hκ'0 : 0 < κ' := lt_min (by positivity) (by positivity)
  obtain ⟨G, hG, hGs⟩ := exists_lattice_exp_bound hκ'0
  set M : ℝ := 2 * K₁ + K₂ * K with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M * R ^ ((r + 1) * D) * (|β| ^ (r + 1) * G ^ r), c, by positivity, hc0,
    fun {d L m} _ _ C C' hC hC' hCC V hV hD Y hY => ?_⟩
  classical
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  -- the two metrics
  let δ : LatticeSite → LatticeSite → ℝ := fun a b => latDist a b / L
  let δ' : LatticeSite → LatticeSite → ℝ := fun a b =>
    torusL1Dist (m * L) (projTorus (m * L) a) (projTorus (m * L) b) / L
  have hscale : ∀ O : LatticeSite, latDist (latScale L O) 0 / L = latDist O 0 := fun O => by
    have := latDist_scale_oc L O 0
    rw [latScale_zero_oc] at this
    rw [this, mul_div_cancel_left₀ _ hL.ne']
  let Cp : FLeg d → FLeg d → RPair := fun x y => ((C x y).1, (C x y).1)
  let Cp' : FLeg d → FLeg d → RPair := fun x y => (C' x y, C' x y)
  have hdiag : ∀ a : ℝ, pairNorm 0 (a, a) = |a| := fun a => pairNorm_diag a
  have hCp : ∀ x y, pairNorm 0 (Cp x y) ≤ K * Real.exp (-ε * δ x.1 y.1) := fun x y => by
    rw [hdiag]
    exact ((norm_fst_le (C x y)).trans (norm_le_pairNorm le_rfl _)).trans (hC x y)
  have hCp' : ∀ x y, pairNorm 0 (Cp' x y) ≤ K * Real.exp (-ε * δ' x.1 y.1) := fun x y => by
    rw [hdiag]; exact hC' x y
  -- decay of the coefficients
  have hd1 : ∀ (i : ∀ t, (V t).ι) (O : Fin r → LatticeSite),
      |conn (fun x y => (C x y).1) (fLists L (fun t => (V t).m (i t)) O)| ≤
        K₁ * Real.exp (ε * ∑ t, fRad L ((V t).m (i t))) *
          Real.exp (-κ * ∑ t, latDist (O t) 0) := fun i O => by
    have h := hdec le_rfl hε.le (d := d) (L := L) δ
      (fun a b => div_nonneg (latDist_nonneg_oc _ _) hL.le)
      (fun a => by simp only [δ]; rw [latDist_self_oc, zero_div])
      (fun a b => by simp only [δ]; rw [latDist_symm_oc])
      (fun a b c => by
        simp only [δ]; rw [← add_div]
        exact div_le_div_of_nonneg_right (latDist_triangle_oc a b c) hL.le)
      (fun _ _ => le_rfl) Cp hCp (fun t => (V t).m (i t)) O (fun t => hD t (i t)) fun t => hscale (O t)
    have h2 : (conn Cp (fLists L (fun t => (V t).m (i t)) O)).1 =
        conn (fun x y => (C x y).1) (fLists L (fun t => (V t).m (i t)) O) := conn_fst _ _
    rw [← h2]
    exact ((norm_fst_le _).trans (norm_le_pairNorm le_rfl _)).trans h
  have hd2 : ∀ (i : ∀ t, (V t).ι) (O : Fin r → LatticeSite),
      (∀ t, cen (projTorus m (O t)) = O t) →
      |conn C' (fLists L (fun t => (V t).m (i t)) O)| ≤
        K₁ * Real.exp (ε * ∑ t, fRad L ((V t).m (i t))) *
          Real.exp (-κ * ∑ t, latDist (O t) 0) := fun i O hO => by
    have h := hdec le_rfl hε.le (d := d) (L := L) δ'
      (fun a b => div_nonneg (torusL1Dist_nonneg _ _ _) hL.le)
      (fun a => by simp only [δ']; rw [torusL1Dist_self, zero_div])
      (fun a b => by simp only [δ']; rw [torusL1Dist_symm])
      (fun a b c => by
        simp only [δ']; rw [← add_div]
        exact div_le_div_of_nonneg_right (torusL1Dist_triangle _ _ _ _) hL.le)
      (fun a b => div_le_div_of_nonneg_right (torusL1Dist_proj_le a b) hL.le)
      Cp' hCp' (fun t => (V t).m (i t)) O (fun t => hD t (i t)) fun t => by
        simp only [δ']
        have h3 := torusL1Dist_cen (L := L) (projTorus m (O t))
        rw [hO t] at h3
        rw [h3, mul_div_cancel_left₀ _ hL.ne']
    have h2 : (conn Cp' (fLists L (fun t => (V t).m (i t)) O)).1 =
        conn C' (fLists L (fun t => (V t).m (i t)) O) := conn_fst _ _
    rw [← h2]
    exact ((norm_fst_le _).trans (norm_le_pairNorm le_rfl _)).trans h
  -- the difference near the diagonal
  have hd3 : ∀ (i : ∀ t, (V t).ι) (O : Fin r → LatticeSite),
      ∑ t, latDist (O t) 0 + ∑ t, fRad L ((V t).m (i t)) ≤ m / 8 →
      |conn C' (fLists L (fun t => (V t).m (i t)) O) -
        conn (fun x y => (C x y).1) (fLists L (fun t => (V t).m (i t)) O)| ≤
          K₂ * (K * Real.exp (-c₀ * m)) := fun i O hS => by
    have hbd : ∀ x y, pairNorm 0 (Cp x y) ≤ K := fun x y => (hCp x y).trans
      (mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.mpr (by
        have : 0 ≤ ε * δ x.1 y.1 := mul_nonneg hε.le (div_nonneg (latDist_nonneg_oc _ _) hL.le)
        linarith)))
    have hbd' : ∀ x y, pairNorm 0 (Cp' x y) ≤ K := fun x y => (hCp' x y).trans
      (mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.mpr (by
        have : 0 ≤ ε * δ' x.1 y.1 := mul_nonneg hε.le (div_nonneg (torusL1Dist_nonneg _ _ _) hL.le)
        linarith)))
    have hrad : ∀ t, latDist (shifts O t) 0 + fRad L ((V t).m (i t)) ≤ m / 8 := fun t => by
      have h1 : latDist (shifts O t) 0 ≤ ∑ t, latDist (shifts O t) 0 :=
        Finset.single_le_sum (f := fun t => latDist (shifts O t) 0)
          (fun t _ => latDist_nonneg_oc _ _) (Finset.mem_univ t)
      rw [sum_shifts] at h1
      have h2 : fRad L ((V t).m (i t)) ≤ ∑ t, fRad L ((V t).m (i t)) :=
        Finset.single_le_sum (f := fun t => fRad L ((V t).m (i t)))
          (fun t _ => fRad_nonneg L _) (Finset.mem_univ t)
      linarith
    have hnear : ∀ t, ∀ x ∈ fLists L (fun t => (V t).m (i t)) O t, latDist x.1 0 / L ≤ m / 8 :=
      fun t x hx => by
        have h1 := dist_fLists_le L hx
        have h2 := latDist_triangle_oc x.1 (latScale L (shifts O t)) 0
        have h3 := div_le_div_of_nonneg_right h2 hL.le
        rw [add_div, hscale] at h3
        linarith [hrad t]
    have h := (hlip le_rfl (η := K * Real.exp (-c₀ * m)) (by positivity)
      (fLists L (fun t => (V t).m (i t)) O) Cp' Cp
      (sum_length_fLists_le L (fun t => hD t (i t)) O) (fun _ _ x _ y _ => hbd' x y)
      (fun _ _ x _ y _ => hbd x y) fun s t x hx y hy => by
        have e : Cp' x y - Cp x y = (C' x y - (C x y).1, C' x y - (C x y).1) := rfl
        rw [e, hdiag]
        refine hCC x y ?_
        have h1 := latDist_triangle_oc x.1 0 y.1
        have h2 := div_le_div_of_nonneg_right h1 hL.le
        rw [add_div, latDist_symm_oc 0 y.1] at h2
        linarith [hnear s x hx, hnear t y hy]).2
    have h2 : (conn Cp' (fLists L (fun t => (V t).m (i t)) O) -
        conn Cp (fLists L (fun t => (V t).m (i t)) O)).1 =
        conn C' (fLists L (fun t => (V t).m (i t)) O) -
          conn (fun x y => (C x y).1) (fLists L (fun t => (V t).m (i t)) O) := by
      rw [Prod.fst_sub, conn_fst, conn_fst]
    rw [← h2]
    exact ((norm_fst_le _).trans (norm_le_pairNorm le_rfl _)).trans h
  -- the comparison of one term
  let Rg : (Fin r → LatticeSite) → Prop := fun O => ∀ t, cen (projTorus m (O t)) = O t
  let W : (∀ t, (V t).ι) → ℝ := fun i =>
    ∏ t, pairNorm 0 ((V t).a (i t)) * mprod (lwt L τ 0) ((V t).m (i t))
  let E : (Fin r → LatticeSite) → ℝ := fun O => ∏ t, Real.exp (-κ' * latDist 0 (O t))
  have hW0 : ∀ i, 0 ≤ W i := fun i => Finset.prod_nonneg fun t _ => mul_nonneg
    (pairNorm_nonneg le_rfl _) (mprod_nonneg (fun y => (lwt_pos L τ 0 y).le) _)
  have hE0 : ∀ O, 0 ≤ E O := fun O => Finset.prod_nonneg fun t _ => (Real.exp_pos _).le
  have hcoef : ∀ i : ∀ t, (V t).ι,
      |∏ t, ((V t).a (i t)).1| * Real.exp (2 * ε * ∑ t, fRad L ((V t).m (i t))) ≤ W i := fun i => by
    rw [Finset.abs_prod, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    simp only [W]
    gcongr with t _
    · exact pairNorm_nonneg le_rfl _
    · exact (norm_fst_le _).trans (norm_le_pairNorm le_rfl _)
    · rw [mprod_eq_parts (lwt L τ 0), mprod_fine_lwt]
      have h1 : 1 ≤ mprod (fun y => lwt L τ 0 (.inl y)) (cPart ((V t).m (i t))) :=
        one_le_mprod (fun y => one_le_lwt L (by linarith) 0 _) _
      have h2 : Real.exp (2 * ε * fRad L ((V t).m (i t))) ≤ Real.exp (τ * fRad L ((V t).m (i t))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hετ (fRad_nonneg L _))
      nlinarith [Real.exp_pos (2 * ε * fRad L ((V t).m (i t))),
        Real.exp_pos (τ * fRad L ((V t).m (i t)))]
  have hEeq : ∀ O, E O = Real.exp (-κ' * ∑ t, latDist (O t) 0) := fun O => by
    simp only [E]
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun t _ => by rw [latDist_symm_oc]
  -- decay gained from the length of the period
  have hfar : ∀ (O : Fin r → LatticeSite) (ρ : ℝ), 0 ≤ ρ → m / 8 ≤ ∑ t, latDist (O t) 0 + ρ →
      Real.exp (ε * ρ) * Real.exp (-κ * ∑ t, latDist (O t) 0) ≤
        Real.exp (-c * m) * (Real.exp (2 * ε * ρ) * E O) := fun O ρ hρ hS => by
    rw [hEeq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h0 : 0 ≤ ∑ t, latDist (O t) 0 := Finset.sum_nonneg fun t _ => latDist_nonneg_oc _ _
    have h1 : c ≤ κ / 16 := min_le_right _ _
    have h2 : κ' ≤ κ / 2 := min_le_right _ _
    have h3 : c * m ≤ κ / 16 * m := mul_le_mul_of_nonneg_right h1 hm.le
    have h4 : κ' * ∑ t, latDist (O t) 0 ≤ κ / 2 * ∑ t, latDist (O t) 0 :=
      mul_le_mul_of_nonneg_right h2 h0
    have h5 : κ / 2 * (m / 8) ≤ κ / 2 * (∑ t, latDist (O t) 0 + ρ) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    have h6 : κ * ρ ≤ ε * ρ := mul_le_mul_of_nonneg_right hκε hρ
    have h7 : 0 ≤ κ * ρ := by positivity
    nlinarith
  have hrad0 : ∀ i : ∀ t, (V t).ι, 0 ≤ ∑ t, fRad L ((V t).m (i t)) := fun i =>
    Finset.sum_nonneg fun t _ => fRad_nonneg L _
  have hY' : ∀ (i : ∀ t, (V t).ι) (O : Fin r → LatticeSite),
      |mprod Y (cList (fun t => (V t).m (i t)) O)| ≤ R ^ ((r + 1) * D) := fun i O =>
    abs_mprod_cList_le hR hY (fun t => hD t (i t)) O
  have hmain : ∀ (i : ∀ t, (V t).ι) (O : Fin r → LatticeSite),
      |(if Rg O then torTerm L C' V Y i O else 0) - torTerm L (fun x y => (C x y).1) V Y i O| ≤
        (M * R ^ ((r + 1) * D) * Real.exp (-c * m)) * (W i * E O) := fun i O => by
    -- it suffices to bound the difference of the connected parts
    have hred : ∀ a b : ℝ, |a - b| ≤ M * (Real.exp (-c * m) *
          (Real.exp (2 * ε * ∑ t, fRad L ((V t).m (i t))) * E O)) →
        |(∏ t, ((V t).a (i t)).1) * a * mprod Y (cList (fun t => (V t).m (i t)) O) -
          (∏ t, ((V t).a (i t)).1) * b * mprod Y (cList (fun t => (V t).m (i t)) O)| ≤
        (M * R ^ ((r + 1) * D) * Real.exp (-c * m)) * (W i * E O) := fun a b hab => by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
      calc _ ≤ |∏ t, ((V t).a (i t)).1| * (M * (Real.exp (-c * m) *
              (Real.exp (2 * ε * ∑ t, fRad L ((V t).m (i t))) * E O))) * R ^ ((r + 1) * D) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hab (abs_nonneg _)) (hY' i O) (abs_nonneg _)
              (mul_nonneg (abs_nonneg _) (mul_nonneg hM0 (mul_nonneg (Real.exp_pos _).le
                (mul_nonneg (Real.exp_pos _).le (hE0 O)))))
        _ = (M * R ^ ((r + 1) * D) * Real.exp (-c * m)) * ((|∏ t, ((V t).a (i t)).1| *
              Real.exp (2 * ε * ∑ t, fRad L ((V t).m (i t)))) * E O) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcoef i) (hE0 O))
            (by positivity)
    have hexp0 : 0 ≤ Real.exp (-c * m) *
        (Real.exp (2 * ε * ∑ t, fRad L ((V t).m (i t))) * E O) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hE0 O))
    by_cases hO : Rg O
    · rw [ite_eq_left hO]
      unfold torTerm
      refine hred _ _ ?_
      by_cases hS : ∑ t, latDist (O t) 0 + ∑ t, fRad L ((V t).m (i t)) ≤ m / 8
      · refine (hd3 i O hS).trans ?_
        have h1 : Real.exp (-c₀ * m) ≤ Real.exp (-c * m) *
            (Real.exp (2 * ε * ∑ t, fRad L ((V t).m (i t))) * E O) := by
          rw [hEeq, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h0 : 0 ≤ ∑ t, latDist (O t) 0 := Finset.sum_nonneg fun t _ => latDist_nonneg_oc _ _
          have e1 : c * m ≤ c₀ / 2 * m := mul_le_mul_of_nonneg_right (min_le_left _ _) hm.le
          have e2 : κ' * ∑ t, latDist (O t) 0 ≤ 4 * c₀ * ∑ t, latDist (O t) 0 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) h0
          have e3 : 4 * c₀ * ∑ t, latDist (O t) 0 ≤ 4 * c₀ * (m / 8) :=
            mul_le_mul_of_nonneg_left (by linarith [hrad0 i]) (by positivity)
          have e4 : 0 ≤ 2 * ε * ∑ t, fRad L ((V t).m (i t)) := mul_nonneg (by positivity) (hrad0 i)
          linarith
        calc K₂ * (K * Real.exp (-c₀ * m)) = (K₂ * K) * Real.exp (-c₀ * m) := by ring
          _ ≤ M * _ := mul_le_mul (by rw [hM]; linarith) h1 (Real.exp_pos _).le hM0
      · push Not at hS
        have h1 := hfar O _ (hrad0 i) hS.le
        refine (abs_sub _ _).trans ((add_le_add (hd2 i O hO) (hd1 i O)).trans ?_)
        calc _ = (2 * K₁) * (Real.exp (ε * ∑ t, fRad L ((V t).m (i t))) *
              Real.exp (-κ * ∑ t, latDist (O t) 0)) := by ring
          _ ≤ M * _ := mul_le_mul (by rw [hM]; nlinarith) h1 (by positivity) hM0
    · rw [ite_eq_right hO]
      have hz : (0 : ℝ) = (∏ t, ((V t).a (i t)).1) * 0 *
          mprod Y (cList (fun t => (V t).m (i t)) O) := by ring
      rw [hz]
      unfold torTerm
      refine hred _ _ ?_
      rw [zero_sub, abs_neg]
      have h2 : m / 8 ≤ ∑ t, latDist (O t) 0 + ∑ t, fRad L ((V t).m (i t)) := by
        simp only [Rg, not_forall] at hO
        obtain ⟨t, ht⟩ := hO
        have h3 := far_of_ne_cen ht
        have h4 : latDist (O t) 0 ≤ ∑ t, latDist (O t) 0 :=
          Finset.single_le_sum (f := fun t => latDist (O t) 0)
            (fun t _ => latDist_nonneg_oc _ _) (Finset.mem_univ t)
        linarith [hrad0 i]
      have h1 := hfar O _ (hrad0 i) h2
      refine (hd1 i O).trans ?_
      calc _ = K₁ * (Real.exp (ε * ∑ t, fRad L ((V t).m (i t))) *
            Real.exp (-κ * ∑ t, latDist (O t) 0)) := by ring
        _ ≤ M * _ := mul_le_mul (by rw [hM]; nlinarith) h1 (by positivity) hM0
  -- absolute summability over the monomials and the shifts
  have hWs : ∀ S : Finset (∀ t, (V t).ι), ∑ i ∈ S, W i ≤ |β| ^ (r + 1) := fun S =>
    (sum_pi_le_of_le (f := fun t i => pairNorm 0 ((V t).a i) * mprod (lwt L τ 0) ((V t).m i))
      (fun t i => mul_nonneg (pairNorm_nonneg le_rfl _)
        (mprod_nonneg (fun y => (lwt_pos L τ 0 y).le) _))
      (b := fun _ => |β|) (fun t S'' => (hV t S'').trans (le_abs_self β)) S).trans (by simp)
  have hEs : ∀ S : Finset (Fin r → LatticeSite), ∑ O ∈ S, E O ≤ G ^ r := fun S =>
    (sum_pi_le_of_le (f := fun (_ : Fin r) (y : LatticeSite) => Real.exp (-κ' * latDist 0 y))
      (fun _ _ => (Real.exp_pos _).le) (b := fun _ => G) (fun _ S'' => hGs 0 S'') S).trans (by simp)
  have hWsum : Summable W := summable_of_sum_le hW0 hWs
  have hsumO : ∀ O, Summable fun i => torTerm L C' V Y i O := fun O => by
    -- the pair values are bounded, so the coefficients are bounded
    refine Summable.of_norm_bounded (g := fun i => (K₂ * R ^ ((r + 1) * D)) * W i)
      (hWsum.mul_left _) fun i => ?_
    have hbd' : ∀ x y, pairNorm 0 (Cp' x y) ≤ K := fun x y => (hCp' x y).trans
      (mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.mpr (by
        have : 0 ≤ ε * δ' x.1 y.1 := mul_nonneg hε.le (div_nonneg (torusL1Dist_nonneg _ _ _) hL.le)
        linarith)))
    have h1 := (hlip le_rfl (η := 0) le_rfl (fLists L (fun t => (V t).m (i t)) O) Cp' Cp'
      (sum_length_fLists_le L (fun t => hD t (i t)) O) (fun _ _ x _ y _ => hbd' x y)
      (fun _ _ x _ y _ => hbd' x y) fun _ _ x _ y _ => by rw [sub_self, pairNorm_zero]).1
    have h2 : |conn C' (fLists L (fun t => (V t).m (i t)) O)| ≤ K₂ := by
      have h3 : (conn Cp' (fLists L (fun t => (V t).m (i t)) O)).1 =
          conn C' (fLists L (fun t => (V t).m (i t)) O) := conn_fst _ _
      rw [← h3]
      exact ((norm_fst_le _).trans (norm_le_pairNorm le_rfl _)).trans h1
    have h4 : |∏ t, ((V t).a (i t)).1| ≤ W i := by
      refine (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp ?_)).trans (hcoef i)
      exact mul_nonneg (by positivity) (hrad0 i)
    unfold torTerm
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc _ ≤ W i * K₂ * R ^ ((r + 1) * D) := mul_le_mul (mul_le_mul h4 h2 (abs_nonneg _) (hW0 i))
          (hY' i O) (abs_nonneg _) (mul_nonneg (hW0 i) (by linarith))
      _ = _ := by ring
  refine ⟨hsumO, ?_⟩
  -- the two sums over monomials and shifts
  let U : (∀ t, (V t).ι) × (Fin r → LatticeSite) → ℝ := fun p =>
    if Rg p.2 then torTerm L C' V Y p.1 p.2 else 0
  let T : (∀ t, (V t).ι) × (Fin r → LatticeSite) → ℝ := fun p =>
    torTerm L (fun x y => (C x y).1) V Y p.1 p.2
  have hWE : ∀ S : Finset ((∀ t, (V t).ι) × (Fin r → LatticeSite)),
      ∑ p ∈ S, W p.1 * E p.2 ≤ |β| ^ (r + 1) * G ^ r :=
    sum_prod_le_of_le hW0 hE0 hWs hEs
  have hWEsum : Summable fun p : (∀ t, (V t).ι) × (Fin r → LatticeSite) => W p.1 * E p.2 :=
    summable_of_sum_le (fun p => mul_nonneg (hW0 _) (hE0 _)) hWE
  have hUT : ∀ p, ‖U p - T p‖ ≤ (M * R ^ ((r + 1) * D) * Real.exp (-c * m)) * (W p.1 * E p.2) :=
    fun p => hmain p.1 p.2
  have hUTs : Summable fun p => U p - T p := Summable.of_norm_bounded (hWEsum.mul_left _) hUT
  have hTs : Summable T := by
    refine Summable.of_norm_bounded (g := fun p => (M * R ^ ((r + 1) * D)) * (W p.1 * E p.2))
      (hWEsum.mul_left _) fun p => ?_
    -- the bound of the coefficients on `ℤ²`
    have h1 := hd1 p.1 p.2
    have h2 : Real.exp (ε * ∑ t, fRad L ((V t).m (p.1 t))) *
        Real.exp (-κ * ∑ t, latDist (p.2 t) 0) ≤
        Real.exp (2 * ε * ∑ t, fRad L ((V t).m (p.1 t))) * E p.2 := by
      rw [hEeq, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h0 : 0 ≤ ∑ t, latDist (p.2 t) 0 := Finset.sum_nonneg fun t _ => latDist_nonneg_oc _ _
      have e1 : κ' * ∑ t, latDist (p.2 t) 0 ≤ κ / 2 * ∑ t, latDist (p.2 t) 0 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) h0
      have e2 : 0 ≤ κ * ∑ t, latDist (p.2 t) 0 := by positivity
      have e3 : 0 ≤ ε * ∑ t, fRad L ((V t).m (p.1 t)) := mul_nonneg hε.le (hrad0 _)
      linarith
    simp only [T]
    unfold torTerm
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc _ ≤ |∏ t, ((V t).a (p.1 t)).1| * (K₁ * (Real.exp (2 * ε * ∑ t, fRad L ((V t).m (p.1 t))) *
            E p.2)) * R ^ ((r + 1) * D) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (hY' p.1 p.2) (abs_nonneg _)
            (mul_nonneg (abs_nonneg _) (mul_nonneg (by linarith)
              (mul_nonneg (Real.exp_pos _).le (hE0 _))))
          refine h1.trans ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = (K₁ * R ^ ((r + 1) * D)) * ((|∏ t, ((V t).a (p.1 t)).1| *
            Real.exp (2 * ε * ∑ t, fRad L ((V t).m (p.1 t)))) * E p.2) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (by rw [hM]; nlinarith) (by positivity))
          (mul_le_mul_of_nonneg_right (hcoef p.1) (hE0 _))
          (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (hE0 _)) (by positivity)
  have hUs : Summable U := by
    have := hUTs.add hTs
    simpa using this
  have hev : ((connFam L C V).ev Y).1 = ∑' p, T p := by
    have h1 : ∀ p, ((connFam L C V).term Y p).1 = T p := fun p => connFam_term_fst L C V Y p
    have hs := connFam_term_summable C hC V hV hD (by linarith) hK hε Y hR hY
    calc ((connFam L C V).ev Y).1 = ∑' p, ((connFam L C V).term Y p).1 :=
          (hs.hasSum.map (AddMonoidHom.fst ℝ ℝ) continuous_fst).tsum_eq.symm
      _ = _ := tsum_congr h1
  have hUsum : ∑' p, U p = ∑ z : Fin r → TorusSite m, ∑' i, torTerm L C' V Y i (fun t => cen (z t)) := by
    let e := Equiv.prodComm (Fin r → LatticeSite) (∀ t, (V t).ι)
    have hUs' : Summable fun q : (Fin r → LatticeSite) × (∀ t, (V t).ι) => U (e q) :=
      e.summable_iff.mpr hUs
    rw [← e.tsum_eq U, hUs'.tsum_prod]
    let j : (Fin r → TorusSite m) → Fin r → LatticeSite := fun z t => cen (z t)
    have hj : Function.Injective j := fun a b h => funext fun t => cen_injective (congrFun h t)
    have hsupp : ∀ O ∉ Finset.univ.image j, ∑' i, U (e (O, i)) = 0 := fun O hO => by
      have hO' : ¬ Rg O := fun h => hO (Finset.mem_image.mpr
        ⟨fun t => projTorus m (O t), Finset.mem_univ _, funext h⟩)
      refine (tsum_congr fun i => ?_).trans tsum_zero
      change (if Rg O then _ else 0) = 0
      rw [ite_eq_right hO']
    rw [tsum_eq_sum hsupp, Finset.sum_image fun a _ b _ h => hj h]
    refine Finset.sum_congr rfl fun z _ => tsum_congr fun i => ?_
    have hz : Rg (j z) := fun t => by simp only [j]; rw [projTorus_cen]
    exact (ite_eq_left hz : (if Rg (j z) then torTerm L C' V Y i (j z) else 0) =
      torTerm L C' V Y i (j z))
  rw [← hUsum, hev, ← hUs.tsum_sub hTs, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded (hWEsum.mul_left _).hasSum hUT).trans ?_
  rw [tsum_mul_left]
  calc _ ≤ (M * R ^ ((r + 1) * D) * Real.exp (-c * m)) * (|β| ^ (r + 1) * G ^ r) :=
        mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le
          (fun p => mul_nonneg (hW0 _) (hE0 _)) hWE) (by positivity)
    _ = _ := by ring

end PCMMassGap
