-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitPk30B
import Mathlib

/-!
# Section 3, the canonical orbit: lists and kinetic energy as functions of the coarse field

For the configuration `exp Y` on `ℤ²` the value of a list has a Taylor expansion in `Y` with coefficients in the pair norm. A list with
decay rate `7 ρ` gives letters with the rate `ρ`. The lowest coefficient is the list itself, applied to `Y z - Y 0`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Lowest coefficient of an expansion -/

/-- A function that equals the homogeneous function `G` of degree `n` up to order `n + 1` has this lowest coefficient. -/
lemma TayAt.lead {Λ : Type} {A r B : ℝ} {w : Λ → ℝ} {F : (Λ → ℝ) → RPair} {P : ℕ → Fam Λ}
    (h : TayAt A w 6 r B F P) (hA : 0 ≤ A) (hw : ∀ x, 1 ≤ w x) (hr : 0 < r) (π : RPair →ₗ[ℝ] ℝ)
    (hπ : ∀ x, |π x| ≤ ‖x‖) {n : ℕ} (hn : n ≤ 6) {G : (Λ → ℝ) → ℝ} (hG : ∀ t ζ, G (fun x => t * ζ x) = t ^ n * G ζ)
    (ho : UO (fun _ => True) w1 (n + 1) fun (_ : Unit) ζ => π (F ζ) - G ζ) {ζ : Λ → ℝ}
    (hζ : ∃ S : ℝ, ∀ x, |ζ x| ≤ S) : (∀ j < n, π ((P j).ev ζ) = 0) ∧ π ((P n).ev ζ) = G ζ := by
  obtain ⟨C, r', hC, hr', hr1', h1⟩ := ho
  obtain ⟨S, hS⟩ := hζ
  have hw0 : ∀ x, 0 ≤ w x := fun x => zero_le_one.trans (hw x)
  have hS1 : 0 < |S| + 1 := by positivity
  set t₀ : ℝ := min r r' / (|S| + 1) with ht₀
  have ht₀0 : 0 < t₀ := div_pos (lt_min hr hr') hS1
  have hsize : ∀ t, 0 ≤ t → t ≤ t₀ → ∀ x, |t * ζ x| ≤ min r r' := fun t ht htt x => by
    rw [abs_mul, abs_of_nonneg ht]
    calc t * |ζ x| ≤ t₀ * (|S| + 1) := mul_le_mul htt
          ((hS x).trans ((le_abs_self S).trans (by linarith))) (abs_nonneg _) ht₀0.le
      _ = _ := div_mul_cancel₀ _ hS1.ne'
  have hsize1 : ∀ t, 0 ≤ t → ∀ x, |t * ζ x| ≤ (t * (|S| + 1)) * 1 := fun t ht x => by
    rw [abs_mul, abs_of_nonneg ht, mul_one]
    exact mul_le_mul_of_nonneg_left ((hS x).trans ((le_abs_self S).trans (by linarith))) ht
  set c : ℕ → ℝ := fun j => π ((P j).ev ζ) - if j = n then G ζ else 0 with hc
  have key := coeffs_zero_of_order (J := 6) (k := n + 1) c (t₀ := t₀)
    (C := (C + B) * (|S| + 1) ^ 7) ht₀0 (fun t ht htt => ?_)
  · refine ⟨fun j hj => ?_, ?_⟩
    · have := key j (by omega) (by omega)
      simp only [hc] at this
      rwa [ite_eq_right hj.ne, sub_zero] at this
    · have := key n (by omega) hn
      simp only [hc, ite_true] at this
      exact sub_eq_zero.mp this
  have hs1 : t * (|S| + 1) ≤ 1 := by
    calc t * (|S| + 1) ≤ t₀ * (|S| + 1) := mul_le_mul_of_nonneg_right htt hS1.le
      _ = min r r' := div_mul_cancel₀ _ hS1.ne'
      _ ≤ 1 := (min_le_right _ _).trans hr1'
  have hs0 : 0 ≤ t * (|S| + 1) := by positivity
  have h2 := h.rem (fun x => t * ζ x) (t * (|S| + 1)) hs0 hs1
    (fun x => (hsize t ht.le htt x).trans (min_le_left _ _))
    fun x => (hsize1 t ht.le x).trans (mul_le_mul_of_nonneg_left (hw x) hs0)
  have h3 := h1 () (fun x => t * ζ x) (t * (|S| + 1)) trivial hs0 hs1
    (fun x => (hsize t ht.le htt x).trans (min_le_right _ _)) fun x => hsize1 t ht.le x
  have h4 := (hπ _).trans h2
  rw [map_sub, map_sum] at h4
  have h5 : ∑ j ∈ Finset.range (6 + 1), t ^ j * c j =
      (π (F fun x => t * ζ x) - G fun x => t * ζ x) -
        (π (F fun x => t * ζ x) - ∑ j ∈ Finset.range (6 + 1), π ((P j).ev fun x => t * ζ x)) := by
    have e1 : ∀ j ∈ Finset.range (6 + 1), π ((P j).ev fun x => t * ζ x) = t ^ j * π ((P j).ev ζ) := fun j _ => by
      rw [Fam.ev_smul_field (h.homog j), map_smul, smul_eq_mul]
    rw [Finset.sum_congr rfl e1, hG, sub_sub_sub_cancel_left]
    simp only [hc, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' (Finset.range (6 + 1)) n, ite_eq_left (Finset.mem_range.mpr (by omega))]
  rw [h5]
  have ht1 : t ≤ 1 := by
    have : t * 1 ≤ t * (|S| + 1) := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg S]) ht.le
    linarith
  have hpow : (|S| + 1) ^ (n + 1) ≤ (|S| + 1) ^ 7 := pow_le_pow_right₀ (by linarith [abs_nonneg S]) (by omega)
  have hB : 0 ≤ B := h.nonneg
  calc _ ≤ C * (t * (|S| + 1)) ^ (n + 1) + B * (t * (|S| + 1)) ^ (6 + 1) := (abs_sub _ _).trans (add_le_add h3 h4)
    _ ≤ C * (t ^ (n + 1) * (|S| + 1) ^ 7) + B * (t ^ (n + 1) * (|S| + 1) ^ 7) := by
        rw [mul_pow, mul_pow]
        refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) hC)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hB)
        exact pow_le_pow_of_le_one ht.le ht1 (by omega)
    _ = _ := by ring

/-- Products of factors that agree to first order. -/
lemma UO.fprod_sub {Λ Y κ : Type} {D : (Λ → ℝ) → Prop} {w : Y → Λ → ℝ} (S : Finset κ)
    {f g : κ → Y → (Λ → ℝ) → ℝ} (hf : ∀ i ∈ S, UO D w 1 (f i)) (hg : ∀ i ∈ S, UO D w 1 (g i))
    (hfg : ∀ i ∈ S, UO D w 2 fun y ζ => f i y ζ - g i y ζ) :
    UO D w (S.card + 1) fun y ζ => (∏ i ∈ S, f i y ζ) - ∏ i ∈ S, g i y ζ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (UO.zero _).congr fun y ζ _ _ => by simp
  | insert i S hi ih =>
    have h1 := (hfg i (Finset.mem_insert_self i S)).mul
      (UO.fprod S fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have h2 := (hg i (Finset.mem_insert_self i S)).mul (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hg j (Finset.mem_insert_of_mem hj)) fun j hj => hfg j (Finset.mem_insert_of_mem hj))
    rw [Finset.card_insert_of_notMem hi]
    refine ((h1.mono (show S.card + 1 + 1 ≤ 2 + S.card by omega)).add
      (h2.mono (show S.card + 1 + 1 ≤ 1 + (S.card + 1) by omega))).congr fun y ζ _ _ => ?_
    rw [Finset.prod_insert hi, Finset.prod_insert hi]; ring

section Coarse

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {σ : ℝ}

/-- The configuration `exp Y`. -/
noncomputable def cfgC (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (Y : CLeg M.dim → ℝ)
    (z : LatticeSite) : M.G := expG M T fun a => Y (z, a)

/-- Two lists of degree `n` with a pair norm and a decay rate `ρ`. -/
structure CI (M : PCMGroupRep) (n : ℕ) (σ β ρ : ℝ) where
  A : ℝ
  hA : 0 ≤ A
  c : ColorList M n σ
  c' : ColorList M n σ
  cap : ∀ S : Finset ((Fin n → Fin M.dim) × (Fin n → LatticeSite)),
    ∑ p ∈ S, pairNorm A (c.coeff p, c'.coeff p) * Real.exp (ρ * rLen p.2) ≤ β

/-- Frame of the coarse letters over an index set with a pair parameter. -/
noncomputable def cfr {X : Type} (d : ℕ) (A : X → ℝ) (hA : ∀ x, 0 ≤ A x) {ρ : ℝ} (hρ : 0 ≤ ρ) : Frame X (CLeg d) where
  A := A
  w _ := cwt ρ
  hA := hA
  hw _ y := one_le_cwt hρ y

/-- Frame of one factor of a list. -/
noncomputable def cfrL (M : PCMGroupRep) (n : ℕ) (σ β ρ₁ : ℝ) {ρ : ℝ} (_hρ : 0 ≤ ρ) :
    Frame (CI M n σ β ρ₁ × ((Fin n → Fin M.dim) × (Fin n → LatticeSite))) (CLeg M.dim) where
  A x := x.1.A
  w x y := max 1 (cwt ρ y * Real.exp (-(ρ * rLen x.2.2)))
  hA x := x.1.hA
  hw _ _ := le_max_left _ _

/-- One relative coordinate as a function of the coarse field. -/
lemma uRelC (hT : IsLieFrame M T) {β ρ₁ ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) (i : Fin n) :
    UT (cfrL M n σ β ρ₁ hρ) 6 fun x Y =>
      (relCoord M T (cfgC T Y) (x.2.2 i) (x.2.1 i), relCoord M T (cfgC T Y) (x.2.2 i) (x.2.1 i)) := by
  -- the letters
  have hleg : ∀ (z : CI M n σ β ρ₁ × ((Fin n → Fin M.dim) × (Fin n → LatticeSite)) → LatticeSite),
      (∀ x, latDist 0 (z x) ≤ rLen x.2.2) → ∀ a : Fin M.dim,
        UT (cfrL M n σ β ρ₁ hρ) 6 fun x Y => (Y (z x, a), Y (z x, a)) := fun z hz a =>
    UT.leg (K := 1) (by norm_num) (l := fun x => ((z x, a) : CLeg M.dim)) fun x => by
      refine max_le le_rfl ?_
      unfold cwt
      rw [← Real.exp_add]
      refine Real.exp_le_one_iff.mpr ?_
      have := mul_le_mul_of_nonneg_left (hz x) hρ
      change ρ * latDist 0 (z x) + _ ≤ 0
      linarith
  have hexp : ∀ (z : CI M n σ β ρ₁ × ((Fin n → Fin M.dim) × (Fin n → LatticeSite)) → LatticeSite),
      (∀ x, latDist 0 (z x) ≤ rLen x.2.2) → UM (cfrL M n σ β ρ₁ hρ) 6 fun x Y =>
        (expMat T fun a => Y (z x, a), expMat T fun a => Y (z x, a)) := fun z hz k =>
    UT.comp (hasPoly_expMat T 6 k) (fun a => hleg z hz a) fun a x => rfl
  have h1 := hexp (fun x => x.2.2 i) fun x => by
    rw [latDist_symm_oc]
    exact Finset.single_le_sum (f := fun i => latDist (x.2.2 i) 0) (fun i _ => latDist_nonneg_oc _ _) (Finset.mem_univ i)
  have h0 := hexp (fun _ => (0, 0)) fun x => by
    have : latDist 0 (0, 0) = 0 := latDist_self_oc 0
    rw [this]; exact rLen_nonneg _
  have h2 := (h1.mul h0.conjTranspose).sub (UM.const (1 : MatM M))
  have h3 : ∀ a : Fin M.dim, UT (cfrL M n σ β ρ₁ hρ) 6 fun x Y =>
      (relCoord M T (cfgC T Y) (x.2.2 i) a, relCoord M T (cfgC T Y) (x.2.2 i) a) := fun a => by
    refine (UM.frobInner (UM.const (T a)) h2).congr fun x Y => ?_
    unfold relCoord cfgC
    simp only [hT.rho_expG_eq]
  exact UT.choose h3 fun x => x.2.1 i

/-- **Expansion of a list.** -/
theorem uListC (hT : IsLieFrame M T) {β ρ₁ ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : 7 * ρ ≤ ρ₁) (n : ℕ) :
    UT (cfr M.dim (fun x : CI M n σ β ρ₁ => x.A) (fun x => x.hA) hρ) 6 fun x Y =>
      (evalColor T x.c (fun _ => True) (cfgC T Y), evalColor T x.c' (fun _ => True) (cfgC T Y)) := by
  have h1 := UT.fprod fun i : Fin n => uRelC (T := T) (σ := σ) (β := β) (ρ₁ := ρ₁) hT hρ n i
  have h2 := UT.ksum' (Φ := cfr M.dim (fun x : CI M n σ β ρ₁ => x.A) (fun x => x.hA) hρ) h1
    (fun x (p : (Fin n → Fin M.dim) × (Fin n → LatticeSite)) => (x, p))
    (fun x p => x.c.coeff p) (fun x p => x.c'.coeff p) (fun x p => Real.exp (ρ * rLen p.2)) (fun x p => rfl)
    (fun x p => Real.one_le_exp (mul_nonneg hρ (rLen_nonneg _)))
    (fun x p l => by
      change cwt ρ l ≤ Real.exp (ρ * rLen p.2) * max 1 (cwt ρ l * Real.exp (-(ρ * rLen p.2)))
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le)
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
    (K := β) (fun x S => by
      refine le_trans (Finset.sum_le_sum fun p _ => ?_) (x.cap S)
      refine mul_le_mul_of_nonneg_left ?_ (pairNorm_nonneg x.hA _)
      rw [exp_pow_seven]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right hρ₁ (rLen_nonneg p.2)
      linarith)
  refine h2.congr fun x Y => ?_
  unfold evalColor
  ext <;> simp only [ite_true, Prod.fst_prod, Prod.snd_prod]

/-! ### 2. Lowest order of a list -/

/-- Leading part of one relative coordinate. -/
def dY (Y : CLeg M.dim → ℝ) (z : LatticeSite) (a : Fin M.dim) : ℝ := Y (z, a) - Y ((0, 0), a)

/-- Leading part of a list. -/
noncomputable def leadC {n : ℕ} (c : ColorList M n σ) (Y : CLeg M.dim → ℝ) : ℝ :=
  ∑' p : (Fin n → Fin M.dim) × (Fin n → LatticeSite), c.coeff p * ∏ i, dY Y (p.2 i) (p.1 i)

lemma leadC_smul {n : ℕ} (c : ColorList M n σ) (t : ℝ) (Y : CLeg M.dim → ℝ) :
    leadC c (fun y => t * Y y) = t ^ n * leadC c Y := by
  unfold leadC
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  have h1 : ∀ i, dY (fun y => t * Y y) (p.2 i) (p.1 i) = t * dY Y (p.2 i) (p.1 i) := fun i => by unfold dY; ring
  simp only [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

variable {D : (CLeg M.dim → ℝ) → Prop}

lemma ord_dY (a : Fin M.dim) : UO D w1 1 fun (z : LatticeSite) Y => dY Y z a :=
  (UO.leg1 fun z : LatticeSite => ((z, a) : CLeg M.dim)).sub (UO.leg1 fun _ : LatticeSite => (((0, 0), a) : CLeg M.dim))

/-- Relative coordinates to first order. -/
lemma relC_first (hT : IsLieFrame M T) (a : Fin M.dim) :
    UO D w1 2 fun (z : LatticeSite) Y => relCoord M T (cfgC T Y) z a - dY Y z a := by
  have h1 : Tan T D (fun (z : LatticeSite) Y => expMat T (fun a => Y (z, a)) - 1) fun z Y a => Y (z, a) :=
    Tan.expMat fun a => UO.leg1 fun z : LatticeSite => ((z, a) : CLeg M.dim)
  have h2 : Tan T D (fun (z : LatticeSite) Y => expMat T (fun a => -Y ((0, 0), a)) - 1) fun _ Y a => -Y ((0, 0), a) :=
    Tan.expMat fun a => (UO.leg1 fun _ : LatticeSite => (((0, 0), a) : CLeg M.dim)).neg
  have h3 := (h1.mul_one_add h2).inner hT.orth a
  refine h3.congr fun z Y _ _ => ?_
  have h4 : (expMat T fun a => Y ((0, 0), a))ᴴ = expMat T fun a => -Y ((0, 0), a) := by
    unfold expMat
    rw [← Matrix.exp_conjTranspose]
    congr 1
    unfold lieElt
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.conjTranspose_smul, hT.skew, Complex.star_def, Complex.conj_ofReal]
    push_cast; rw [smul_neg, neg_smul]
  unfold relCoord cfgC dY
  rw [hT.rho_expG_eq, hT.rho_expG_eq, h4]
  ring

lemma ord_relC (hT : IsLieFrame M T) (a : Fin M.dim) :
    UO D w1 1 fun (z : LatticeSite) Y => relCoord M T (cfgC T Y) z a :=
  (((relC_first hT a).mono (by norm_num)).add (ord_dY a)).congr fun z Y _ _ => by ring

/-- **Lowest order of a list.** -/
theorem listC_lead (hT : IsLieFrame M T) (hσ : 0 ≤ σ) {n : ℕ} (c : ColorList M n σ) :
    UO D w1 (n + 1) fun (_ : Unit) Y => evalColor T c (fun _ => True) (cfgC T Y) - leadC c Y := by
  have hf : ∀ i : Fin n, UO D w1 1 fun (x : (Fin n → Fin M.dim) × (Fin n → LatticeSite)) Y =>
      relCoord M T (cfgC T Y) (x.2 i) (x.1 i) := fun i =>
    UO.choose (fun a => (ord_relC (D := D) hT a).move1
      fun x : (Fin n → Fin M.dim) × (Fin n → LatticeSite) => x.2 i) fun x => x.1 i
  have hg : ∀ i : Fin n, UO D w1 1 fun (x : (Fin n → Fin M.dim) × (Fin n → LatticeSite)) Y =>
      dY Y (x.2 i) (x.1 i) := fun i =>
    UO.choose (fun a => (ord_dY (D := D) a).move1
      fun x : (Fin n → Fin M.dim) × (Fin n → LatticeSite) => x.2 i) fun x => x.1 i
  have hfg : ∀ i : Fin n, UO D w1 2 fun (x : (Fin n → Fin M.dim) × (Fin n → LatticeSite)) Y =>
      relCoord M T (cfgC T Y) (x.2 i) (x.1 i) - dY Y (x.2 i) (x.1 i) := fun i =>
    UO.choose (fun a => (relC_first (D := D) hT a).move1
      fun x : (Fin n → Fin M.dim) × (Fin n → LatticeSite) => x.2 i) fun x => x.1 i
  have h1 := UO.fprod_sub (D := D) Finset.univ (fun i _ => hf i) (fun i _ => hg i) fun i _ => hfg i
  have h2 := (UO.fprod (D := D) Finset.univ fun i _ => hf i).mono (Nat.zero_le _)
  have h3 := (UO.fprod (D := D) Finset.univ fun i _ => hg i).mono (Nat.zero_le _)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h4 := h1.ksum_sub h2 h3 (Y := Unit) (κ := (Fin n → Fin M.dim) × (Fin n → LatticeSite))
    (fun _ p => p) (fun _ p => c.coeff p) (fun _ S => colorList_sum_le hσ c S)
  refine h4.congr fun _ Y _ _ => ?_
  unfold evalColor leadC
  simp only [ite_true]

/-- At fields that vanish at the anchor the leading part is the list itself. -/
lemma leadC_zero {n : ℕ} (c : ColorList M n σ) {Y : CLeg M.dim → ℝ} (h0 : ∀ a, Y ((0, 0), a) = 0) :
    leadC c Y = ∑' p : (Fin n → Fin M.dim) × (Fin n → LatticeSite), c.coeff p * ∏ i, Y (p.2 i, p.1 i) := by
  unfold leadC dY
  simp only [h0, sub_zero]

end Coarse

end PCMMassGap
