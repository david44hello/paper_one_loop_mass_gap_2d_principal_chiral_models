-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitTangent30B
import Mathlib

/-!
# Section 3, the canonical orbit: lowest orders of the rows and of the predicted angles

At bounded fields the rows of the block step are Lie algebra elements up to second order. The predicted angles are
`P_h Y - Ŷ` up to second order, and all rows vanish there up to second order (`v1.tex` lines 1175-1185).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

namespace UO

variable {Λ X Y : Type} {D : (Λ → ℝ) → Prop} {k k' : ℕ}

/-- Smallness at small fields. -/
lemma small {f : Y → (Λ → ℝ) → ℝ} (h : UO D w1 k f) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ y ζ, D ζ → (∀ l, |ζ l| ≤ r) → |f y ζ| < ε := by
  obtain ⟨C, r, hC, hr, hr1, h1⟩ := h.mono hk
  set s : ℝ := min r (ε / (C + 1)) with hs
  have hs0 : 0 < s := lt_min hr (div_pos hε (by linarith))
  refine ⟨s, hs0, (min_le_left _ _).trans hr1, fun y ζ hD hζ => ?_⟩
  have h2 := h1 y ζ s hD hs0.le ((min_le_left _ _).trans hr1) (fun l => (hζ l).trans (min_le_left _ _))
    fun l => by unfold w1; rw [mul_one]; exact hζ l
  rw [pow_one] at h2
  calc _ ≤ C * s := h2
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith

lemma ksum_sub {κ : Type} {f g : X → (Λ → ℝ) → ℝ} (h : UO D w1 k fun x ζ => f x ζ - g x ζ)
    (hf : UO D w1 0 f) (hg : UO D w1 0 g) (t : Y → κ → X) (a : Y → κ → ℝ) {K : ℝ}
    (hK : ∀ y (S : Finset κ), ∑ j ∈ S, |a y j| ≤ K) :
    UO D w1 k fun y ζ => (∑' j, a y j * f (t y j) ζ) - ∑' j, a y j * g (t y j) ζ := by
  obtain ⟨C, r, hC, hr, _, h1⟩ := hf.bound
  obtain ⟨C', r', hC', hr', _, h1'⟩ := hg.bound
  have hsum : ∀ y, Summable fun j => |a y j| := fun y => summable_of_sum_le (fun _ => abs_nonneg _) (hK y)
  refine (h.ksum1 t a hK).congr_ev (lt_min hr hr') fun y ζ hD hζ => ?_
  rw [← Summable.tsum_sub]
  · exact tsum_congr fun j => by rw [mul_sub]
  · refine Summable.of_norm_bounded ((hsum y).mul_right C) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (h1 _ ζ hD fun l => (hζ l).trans (min_le_left _ _)) (abs_nonneg _)
  · refine Summable.of_norm_bounded ((hsum y).mul_right C') fun j => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (h1' _ ζ hD fun l => (hζ l).trans (min_le_right _ _)) (abs_nonneg _)

/-- Kernel sums are additive at small fields. -/
lemma ksum_add {κ : Type} {f g : X → (Λ → ℝ) → ℝ} (hf : UO D w1 0 f) (hg : UO D w1 0 g) (t : Y → κ → X)
    (a : Y → κ → ℝ) {K : ℝ} (hK : ∀ y (S : Finset κ), ∑ j ∈ S, |a y j| ≤ K) (k : ℕ) :
    UO D w1 k fun y ζ => (∑' j, a y j * (f (t y j) ζ + g (t y j) ζ)) -
      ((∑' j, a y j * f (t y j) ζ) + ∑' j, a y j * g (t y j) ζ) := by
  obtain ⟨C, r, hC, hr, _, h1⟩ := hf.bound
  obtain ⟨C', r', hC', hr', _, h1'⟩ := hg.bound
  have hsum : ∀ y, Summable fun j => |a y j| := fun y => summable_of_sum_le (fun _ => abs_nonneg _) (hK y)
  refine (zero k).congr_ev (lt_min hr hr') fun y ζ hD hζ => ?_
  rw [← Summable.tsum_add]
  · simp only [mul_add, sub_self]
  · refine Summable.of_norm_bounded ((hsum y).mul_right C) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (h1 _ ζ hD fun l => (hζ l).trans (min_le_left _ _)) (abs_nonneg _)
  · refine Summable.of_norm_bounded ((hsum y).mul_right C') fun j => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (h1' _ ζ hD fun l => (hζ l).trans (min_le_right _ _)) (abs_nonneg _)

/-- One of finitely many functions, chosen by the index. -/
lemma choose {κ : Type} [Fintype κ] {f : κ → Y → (Λ → ℝ) → ℝ} (h : ∀ i, UO D w1 k (f i)) (c : Y → κ) :
    UO D w1 k fun y => f (c y) y := by
  classical
  choose C r hC hr hr1 h1 using h
  rcases isEmpty_or_nonempty κ with he | hne
  · exact ⟨0, 1, le_rfl, one_pos, le_rfl, fun y => (IsEmpty.false (c y)).elim⟩
  · refine ⟨∑ i, C i, Finset.univ.inf' Finset.univ_nonempty r, Finset.sum_nonneg fun i _ => hC i,
      (Finset.lt_inf'_iff _).mpr fun i _ => hr i, ?_, fun y ζ s hD hs hs1 h2 h3 => ?_⟩
    · obtain ⟨i⟩ := hne
      exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (hr1 i)
    · refine (h1 (c y) y ζ s hD hs hs1 (fun l => (h2 l).trans (Finset.inf'_le _ (Finset.mem_univ _))) h3).trans ?_
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ (c y)))
        (pow_nonneg hs _)

end UO

lemma Tan.adjust {Λ Y : Type} {d N : ℕ} {T : Fin d → Matrix (Fin N) (Fin N) ℂ} {D : (Λ → ℝ) → Prop}
    {R : Y → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ} {v v' : Y → (Λ → ℝ) → Fin d → ℝ} (h : Tan T D R v)
    (hv : ∀ a, UO D w1 2 fun y ζ => v y ζ a - v' y ζ a) : Tan T D R v' := by
  refine ⟨fun a => ((h.1 a).sub ((hv a).mono (by norm_num))).congr fun y ζ _ _ => by ring, ?_⟩
  refine (h.2.add (UOM.lieElt T hv)).congr fun y ζ _ _ => ?_
  have h1 : lieElt T (v y ζ) = lieElt T (fun a => v y ζ a - v' y ζ a) + lieElt T (v' y ζ) := by
    rw [← lieElt_add]; congr 1; funext a; ring
  rw [h1]; abel

lemma sub_err_oc {A : Type} [AddCommGroup A] (m p l e : A) : m - e - l - (m - p) = p - e - l := by abel

section Rows

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ : ℝ} (h : ℕ)
  {D : (Leg M.dim → ℝ) → Prop}

/-- One color of the coarse field. -/
def uf (ζ : Leg M.dim → ℝ) (a : Fin M.dim) (Y : LatticeSite) : ℝ := ζ (.inl (Y, a))

omit [NeZero L] in
lemma uf_le {ζ : Leg M.dim → ℝ} (hζ : ∀ l, |ζ l| ≤ 1) (a : Fin M.dim) (Y : LatticeSite) : |uf ζ a Y| ≤ 1 :=
  hζ _

omit [NeZero L] in
lemma tanV : Tan T D (fun (Y : LatticeSite) ζ => pV M T ζ Y - 1) fun Y ζ a => uf ζ a Y :=
  Tan.expMat fun a => UO.leg1 fun Y => (Sum.inl (Y, a) : Leg M.dim)

lemma tanCoarse (g : Fin 8) (e : Fin 4) : Tan T D (fun (Y : LatticeSite) ζ => pCoarse M T fam h ζ g e Y)
    fun Y ζ a => StepModel.rowWeight * lCoarse fam h (uf ζ a) g e Y :=
  (tanV.ksM_one (fun _ Z => tC g Z) (fun Y Z => fam.X_ker (h + 1) (e, Y) Z) (X_rowB fam (h + 1) e)
    (X_row_sum_zero fam (h + 1) e)).smul StepModel.rowWeight

/-- Linear part of `M_h X'` in the fine rows. -/
noncomputable def lNu (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (u : LatticeSite → ℝ)
    (g : Fin 8) (e : Fin 4) (x : LatticeSite) : ℝ :=
  ∑ e' : Fin 4, ∑' Z, fam.M_fine h (e, x) (e', Z) * lCoarse fam h u g e' Z

lemma tanNu (g : Fin 8) (e : Fin 4) : Tan T D (fun (x : LatticeSite) ζ => pNu M T fam h ζ g e x)
    fun x ζ a => StepModel.rowWeight * lNu fam h (uf ζ a) g e x := by
  have h1 := Tan.fsum (T := T) (D := D) Finset.univ fun (e' : Fin 4) _ =>
    (tanCoarse (T := T) (fam := fam) (D := D) h g e').ksM (fun _ Z => Z)
      (fun x Z => fam.M_fine h (e, x) (e', Z)) (M_rowB fam h e e')
  refine h1.congr (fun x ζ => rfl) fun x ζ a => ?_
  unfold lNu
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun Z => by ring

lemma tanW (g : Fin 8) : Tan T D (fun (Y : LatticeSite) ζ => pW M T fam h ζ g Y)
    fun Y ζ a => -(StepModel.rowWeight * lAffO fam h (uf ζ a) g Y) := by
  have h1 := Tan.fsum (T := T) (D := D) Finset.univ fun (e' : Fin 4) _ =>
    (tanCoarse (T := T) (fam := fam) (D := D) h g e').ksM (fun _ Z => Z)
      (fun Y Z => fam.X_ker (h + 1) (e', Z) Y) (X_colB fam (h + 1) e')
  refine h1.congr (fun x ζ => rfl) fun x ζ a => ?_
  unfold lAffO
  rw [mul_neg, neg_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun Z => by ring

/-- The inverse of the reference spin is the identity to lowest order. -/
lemma ordVinv {Y : Type} (θ : Y → LatticeSite) : UOM D w1 1 fun y ζ => (pV M T ζ (θ y))ᴴ - 1 :=
  ((tanV (T := T) (D := D)).order.conjTranspose.move1 θ).congr fun y ζ _ _ => by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]

variable {q : (Leg M.dim → ℝ) → LatticeSite → MatM M} {ξ : LatticeSite → (Leg M.dim → ℝ) → Fin M.dim → ℝ}

lemma tanResF (hq : Tan T D (fun y ζ => q ζ y - 1) ξ) (g : Fin 8) (e : Fin 4) :
    Tan T D (fun (x : LatticeSite) ζ => pResF M T fam h ζ (q ζ) g e x) fun x ζ a =>
      StepModel.rowWeight * (∑' y, fam.X_ker h (e, x) y * ξ (tF L g y) ζ a) -
        StepModel.rowWeight * lNu fam h (uf ζ a) g e x := by
  have h1 := (hq.ksM_one (fun _ y => tF L g y) (fun x y => fam.X_ker h (e, x) y) (X_rowB fam h e)
    (X_row_sum_zero fam h e)).smul StepModel.rowWeight
  exact (h1.sub (tanNu h g e)).mul_right (ordVinv fun x => blk L (tF L g x))

omit [NeZero L] in
lemma tanMean (hq : Tan T D (fun y ζ => q ζ y - 1) ξ) :
    Tan T D (fun (Y : LatticeSite) ζ => pMean M spec (q ζ) Y - 1) fun Y ζ a =>
      ∑ p : Fin L × Fin L, spec.b_wt p * ξ (bSite L Y p) ζ a := by
  refine (Tan.fsum Finset.univ fun (p : Fin L × Fin L) _ =>
    (hq.move fun Y => bSite L Y p).smul (spec.b_wt p)).congr (fun Y ζ => ?_) fun Y ζ a => rfl
  simp only [smul_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, spec.hb_sum, Complex.ofReal_one, one_smul]

lemma abs_matCoord_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (j : MatIdx N) :
    |matCoord A j| ≤ Real.sqrt (frobNormSq A) := by
  refine Real.abs_le_sqrt ?_
  change _ ≤ frobInner A A
  rw [UM.frobInner_eq_matCoord]
  have := Finset.single_le_sum (f := fun j => matCoord A j * matCoord A j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ j)
  simpa [sq] using this

omit [NeZero L] in
/-- The projected mean differs from the mean in second order. -/
lemma tanProj (hT : IsLieFrame M T) (hq : Tan T D (fun y ζ => q ζ y - 1) ξ) :
    UOM D w1 2 (fun (Y : LatticeSite) ζ => pMean M spec (q ζ) Y - pProj M spec (q ζ) Y) ∧
    (∃ r : ℝ, 0 < r ∧ ∀ (Y : LatticeSite) ζ, D ζ → (∀ l, |ζ l| ≤ r) →
      ∃ g : M.G, frobNormSq (pMean M spec (q ζ) Y - M.ρ g) < spec.δ ^ 2) ∧
    Tan T D (fun (Y : LatticeSite) ζ => pProj M spec (q ζ) Y - 1) fun Y ζ a =>
      ∑ p : Fin L × Fin L, spec.b_wt p * ξ (bSite L Y p) ζ a := by
  have h1 := tanMean (spec := spec) hq
  set v : LatticeSite → (Leg M.dim → ℝ) → Fin M.dim → ℝ := fun Y ζ a =>
    ∑ p : Fin L × Fin L, spec.b_wt p * ξ (bSite L Y p) ζ a with hv
  have h2 := Tan.expMat (T := T) h1.1
  -- the mean and a group element near it
  have h3 : UOM D w1 2 fun (Y : LatticeSite) ζ => pMean M spec (q ζ) Y - expMat T (v Y ζ) :=
    (h1.2.sub h2.2).congr fun Y ζ _ _ => by rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  have h4 : UO D w1 4 fun (Y : LatticeSite) ζ => frobNormSq (pMean M spec (q ζ) Y - expMat T (v Y ζ)) :=
    UOM.frobInner h3 h3
  obtain ⟨r, hr, _, hsmall⟩ := h4.small (by norm_num) (pow_pos spec.hδ_pos 2)
  have h5 : ∀ (Y : LatticeSite) ζ, D ζ → (∀ l, |ζ l| ≤ r) →
      ∃ g : M.G, frobNormSq (pMean M spec (q ζ) Y - M.ρ g) < spec.δ ^ 2 := fun Y ζ hD hζ =>
    ⟨expG M T (v Y ζ), by rw [hT.rho_expG_eq]; exact (le_abs_self _).trans_lt (hsmall Y ζ hD hζ)⟩
  have h6 : UOM D w1 2 (fun (Y : LatticeSite) ζ => pMean M spec (q ζ) Y - pProj M spec (q ζ) Y) := fun j => by
    obtain ⟨C, r', hC, hr', hr1', h7⟩ := h4
    refine ⟨Real.sqrt C, min r r', Real.sqrt_nonneg _, lt_min hr hr', (min_le_right _ _).trans hr1',
      fun Y ζ s hD hs hs1 h8 h9 => ?_⟩
    refine (abs_matCoord_le _ j).trans ?_
    have h10 := spec.proj_nearest _ (h5 Y ζ hD fun l => (h8 l).trans (min_le_left _ _)) (expG M T (v Y ζ))
    rw [hT.rho_expG_eq] at h10
    have h11 := h7 Y ζ s hD hs hs1 (fun l => (h8 l).trans (min_le_right _ _)) h9
    calc _ ≤ Real.sqrt (C * s ^ 4) := Real.sqrt_le_sqrt (h10.trans ((le_abs_self _).trans h11))
      _ = Real.sqrt C * s ^ 2 := by
        rw [Real.sqrt_mul hC, show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg s)]
  refine ⟨h6, ⟨r, hr, h5⟩, h1.1, (h1.2.sub h6).congr fun Y ζ _ _ => sub_err_oc _ _ _ _⟩

omit [NeZero L] in
/-- The projection error has a small tangent part. -/
lemma projErr_tangent (hT : IsLieFrame M T) (hq : Tan T D (fun y ζ => q ζ y - 1) ξ) (a : Fin M.dim) :
    UO D w1 3 fun (Y : LatticeSite) ζ =>
      frobInner (T a) (pMean M spec (q ζ) Y - pProj M spec (q ζ) Y) := by
  obtain ⟨h1, ⟨r, hr, h2⟩, h3⟩ := tanProj (spec := spec) hT hq
  have h4 : UOM D w1 1 fun (Y : LatticeSite) ζ => T a * (1 - pProj M spec (q ζ) Y) := by
    have := (UOM.const (D := D) (w := w1) (T a)).mul (h3.order.smul (-1))
    rw [zero_add] at this
    refine this.congr fun Y ζ _ _ => ?_
    push_cast
    rw [neg_one_smul, neg_sub]
  refine (UOM.frobInner h4 h1).congr_ev hr fun Y ζ hD hζ => ?_
  have h5 := proj_orthogonal M hT spec (h2 Y ζ hD hζ) a
  rw [mul_sub, mul_one, frobInner_comm_oc, frobInner_sub_right_oc, frobInner_comm_oc _ (T a),
    frobInner_comm_oc _ (T a * _)]
  change _ - frobInner (T a * M.ρ _) (_ - M.ρ _) = _
  rw [h5, sub_zero]

lemma tanResO (H : StepCtx M T L fam spec τ) (hq : Tan T D (fun y ζ => q ζ y - 1) ξ) (g : Fin 8) :
    Tan T D (fun (Y : LatticeSite) ζ => pResO M T fam spec h ζ (q ζ) g Y) fun Y ζ a =>
      StepModel.rowWeight * (uf ζ a (tC g Y) -
        ∑ p : Fin L × Fin L, smoothL5BumpWeight L p * ξ (bSite L (tC g Y) p) ζ a) +
        StepModel.rowWeight * lAffO fam h (uf ζ a) g Y := by
  have h1 := (tanProj (spec := spec) H.frame hq).2.2
  have h2 := ((tanV (T := T) (D := D)).sub h1).move fun Y : LatticeSite => tC g Y
  have h3 := ((h2.smul StepModel.rowWeight).sub (tanW (fam := fam) h g)).mul_right
    (ordVinv (T := T) (D := D) fun Y : LatticeSite => tC g Y)
  refine h3.congr (fun Y ζ => ?_) fun Y ζ a => ?_
  · unfold pResO
    rw [sub_sub_sub_cancel_right]
  · simp only [H.wt]; ring

/-- The spins of the configuration with all angles zero. -/
lemma tanBase : Tan T D (fun y ζ => pBase M T L ζ y - 1) fun y ζ a => uf ζ a (blk L y) :=
  tanV.move fun y => blk L y

lemma w_le_frm {σ β : ℝ} (hτ : 0 ≤ τ) {Y : Type} (pos : Y → LatticeSite) (s : DI M L σ β) (y : Y)
    (l : Leg M.dim) : w1 y l ≤ (frm M L σ β hτ pos).w (s, y) l := one_le_lwt L hτ _ l

/-- The seven zero lists. -/
noncomputable def diZero (M : PCMGroupRep) (L h : ℕ) : DI M L 0 0 where
  h := h
  A := 0
  hA := le_rfl
  hist := by norm_num
  l := CanonLists.zero M 0
  l' := CanonLists.zero M 0
  cap := by
    constructor <;> intro S <;> refine Finset.sum_nonpos fun p _ => ?_ <;>
    · change pairNorm 0 ((0 : ℝ), (0 : ℝ)) * _ ≤ 0
      rw [pairNorm_diag, abs_zero, zero_mul]

lemma ordAng (H : StepCtx M T L fam spec τ) (a : Fin M.dim) :
    UO D w1 1 fun (x : LatticeSite) ζ => pAng M T fam spec h ζ x a :=
  UO.of_UT (uAng (σ := 0) (β := 0) H a) (fun x => by rw [pAng_zero, pAng_zero]; rfl)
    (fun x : LatticeSite => (diZero M L h, x)) fun x l => w_le_frm H.τ_pos.le _ _ x l

lemma ordMu (H : StepCtx M T L fam spec τ) (a : Fin M.dim) :
    UO D w1 1 fun (x : LatticeSite) ζ => pMu M T fam spec h ζ x a :=
  UO.of_UT (uMu (σ := 0) (β := 0) H a) (fun x => by rw [pMu_zero, pMu_zero]; rfl)
    (fun x : LatticeSite => (diZero M L h, x)) fun x l => w_le_frm H.τ_pos.le _ _ x l

lemma ordGrad (H : StepCtx M T L fam spec τ) (a : Fin M.dim) :
    UO D w1 1 fun (x : LatticeSite) ζ => pGrad M T fam spec h ζ x a :=
  UO.of_UT (uGrad (σ := 0) (β := 0) H a) (fun x => by rw [pGrad_zero, pGrad_zero]; rfl)
    (fun x : LatticeSite => (diZero M L h, x)) fun x l => w_le_frm H.τ_pos.le _ _ x l

/-- The fine spins. -/
lemma tanQ (H : StepCtx M T L fam spec τ) : Tan T D (fun y ζ => pQ M T fam spec h ζ y - 1)
    fun y ζ a => pAng M T fam spec h ζ y a + uf ζ a (blk L y) :=
  (Tan.expMat (ordAng h H)).mul_one_add tanBase

/-! ### The affine rows and the predicted angles -/

lemma loAffF (H : StepCtx M T L fam spec τ) (g : Fin 8) (e : Fin 4) (a : Fin M.dim) :
    UO D w1 1 (fun (x : LatticeSite) ζ => StepModel.rowWeight * lAffF fam h (uf ζ a) g e x) ∧
    UO D w1 2 fun (x : LatticeSite) ζ => pAffF M T fam h ζ g e x a -
      StepModel.rowWeight * lAffF fam h (uf ζ a) g e x := by
  have h1 : Tan T D (fun (x : LatticeSite) ζ => pResF M T fam h ζ (pBase M T L ζ) g e x) fun x ζ a =>
      StepModel.rowWeight * lAffF fam h (uf ζ a) g e x :=
    (tanResF h tanBase g e).congr (fun _ _ => rfl) fun x ζ a => by unfold lAffF lNu; ring
  exact ⟨h1.1 a, h1.inner H.frame.orth a⟩

lemma loAffO (H : StepCtx M T L fam spec τ) (g : Fin 8) (a : Fin M.dim) :
    UO D w1 1 (fun (Y : LatticeSite) ζ => StepModel.rowWeight * lAffO fam h (uf ζ a) g Y) ∧
    UO D w1 2 fun (Y : LatticeSite) ζ => pAffO M T fam spec h ζ g Y a -
      StepModel.rowWeight * lAffO fam h (uf ζ a) g Y := by
  have h1 : Tan T D (fun (Y : LatticeSite) ζ => pResO M T fam spec h ζ (pBase M T L ζ) g Y) fun Y ζ a =>
      StepModel.rowWeight * lAffO fam h (uf ζ a) g Y :=
    (tanResO h H tanBase g).congr (fun _ _ => rfl) fun Y ζ a => by
      simp only [blk_bSite]
      have hsum : ∑ p : Fin L × Fin L, smoothL5BumpWeight L p = 1 := by
        rw [← spec.hb_sum]; exact Finset.sum_congr rfl fun p _ => (H.wt p).symm
      rw [← Finset.sum_mul, hsum]; ring
  exact ⟨h1.1 a, h1.inner H.frame.orth a⟩

lemma rowWeight_sq : StepModel.rowWeight * StepModel.rowWeight = 1 / 8 := by
  unfold StepModel.rowWeight
  exact Real.mul_self_sqrt (by norm_num)

lemma loGrad (H : StepCtx M T L fam spec τ) (a : Fin M.dim) :
    UO D w1 2 fun (x : LatticeSite) ζ => pGrad M T fam spec h ζ x a - lGrad fam h (uf ζ a) x := by
  have h1 : ∀ (g : Fin 8) (e : Fin 4), UO D w1 2 fun (x : LatticeSite) ζ =>
      (∑' y, fam.X_ker h (e, y) (tF L (gInv g) x) * pAffF M T fam h ζ g e y a) -
        ∑' y, fam.X_ker h (e, y) (tF L (gInv g) x) *
          (StepModel.rowWeight * lAffF fam h (uf ζ a) g e y) := fun g e => by
    obtain ⟨h2, h3⟩ := loAffF (D := D) h H g e a
    have h4 : UO D w1 0 fun (x : LatticeSite) ζ => pAffF M T fam h ζ g e x a :=
      ((h3.mono (Nat.zero_le _)).add (h2.mono (Nat.zero_le _))).congr fun x ζ _ _ => by ring
    exact h3.ksum_sub h4 (h2.mono (Nat.zero_le _)) (fun (x y : LatticeSite) => y)
      (fun x y => fam.X_ker h (e, y) (tF L (gInv g) x)) fun x S => X_colB fam h e (tF L (gInv g) x) S
  have h5 : ∀ g : Fin 8, UO D w1 2 fun (x : LatticeSite) ζ =>
      blockAvgKernel smoothL5Profile1D L (blk L x) x * (pAffO M T fam spec h ζ g (tC (gInv g) (blk L x)) a -
        StepModel.rowWeight * lAffO fam h (uf ζ a) g (tC (gInv g) (blk L x))) := fun g => by
    refine (((loAffO (D := D) h H g a).2.move1 fun x : LatticeSite => tC (gInv g) (blk L x)).ksum1
      (κ := Unit) (fun x _ => x) (fun x _ => blockAvgKernel smoothL5Profile1D L (blk L x) x)
      (K := 1) fun x S => ?_).congr fun x ζ _ _ => by simp [tsum_fintype]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => abs_nonneg _).trans ?_
    simpa using blockAvgKernel_le_one H.six x
  refine (((UO.fsum Finset.univ fun g _ => UO.fsum Finset.univ fun e _ => h1 g e).smul
    StepModel.rowWeight).sub ((UO.fsum Finset.univ fun g _ => h5 g).smul StepModel.rowWeight)).congr
      fun x ζ _ _ => ?_
  have h6 : ∀ (g : Fin 8) (e : Fin 4), ∑' y, fam.X_ker h (e, y) (tF L (gInv g) x) *
      (StepModel.rowWeight * lAffF fam h (uf ζ a) g e y) = StepModel.rowWeight *
        ∑' y, fam.X_ker h (e, y) (tF L (gInv g) x) * lAffF fam h (uf ζ a) g e y := fun g e => by
    rw [← tsum_mul_left]; exact tsum_congr fun y => by ring
  have e1 : ∑ g : Fin 8, ∑ e : Fin 4,
      ((∑' y, fam.X_ker h (e, y) (tF L (gInv g) x) * pAffF M T fam h ζ g e y a) -
        ∑' y, fam.X_ker h (e, y) (tF L (gInv g) x) *
          (StepModel.rowWeight * lAffF fam h (uf ζ a) g e y)) =
      (∑ g : Fin 8, ∑ e : Fin 4, ∑' y, fam.X_ker h (e, y) (tF L (gInv g) x) * pAffF M T fam h ζ g e y a) -
        StepModel.rowWeight * ∑ g : Fin 8, ∑ e : Fin 4,
          ∑' y, fam.X_ker h (e, y) (tF L (gInv g) x) * lAffF fam h (uf ζ a) g e y := by
    simp only [h6, Finset.sum_sub_distrib, Finset.mul_sum]
  have e2 : ∑ g : Fin 8, blockAvgKernel smoothL5Profile1D L (blk L x) x *
      (pAffO M T fam spec h ζ g (tC (gInv g) (blk L x)) a -
        StepModel.rowWeight * lAffO fam h (uf ζ a) g (tC (gInv g) (blk L x))) =
      (∑ g : Fin 8, blockAvgKernel smoothL5Profile1D L (blk L x) x *
        pAffO M T fam spec h ζ g (tC (gInv g) (blk L x)) a) -
        StepModel.rowWeight * ∑ g : Fin 8, blockAvgKernel smoothL5Profile1D L (blk L x) x *
          lAffO fam h (uf ζ a) g (tC (gInv g) (blk L x)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  rw [e1, e2]
  unfold pGrad lGrad
  linear_combination (-(∑ g : Fin 8, ∑ e : Fin 4,
    ∑' y, fam.X_ker h (e, y) (tF L (gInv g) x) * lAffF fam h (uf ζ a) g e y) +
      ∑ g : Fin 8, blockAvgKernel smoothL5Profile1D L (blk L x) x *
        lAffO fam h (uf ζ a) g (tC (gInv g) (blk L x))) * rowWeight_sq

lemma C_rowB (H : StepCtx M T L fam spec τ) : ∃ K : ℝ, RowB (fam.C_ker h) K := by
  obtain ⟨K, hK⟩ := C_pair_sum H
  refine ⟨K, fun x S => le_trans (Finset.sum_le_sum fun y _ => ?_) (hK h 0 le_rfl (by norm_num) x S)⟩
  have h1 : |fam.C_ker h x y| ≤ pairNorm 0 (fam.C_ker h x y, fam.C_ker (h + 1) x y) :=
    (norm_fst_le (fam.C_ker h x y, fam.C_ker (h + 1) x y)).trans (norm_le_pairNorm le_rfl _)
  refine h1.trans (le_mul_of_one_le_right (pairNorm_nonneg le_rfl _) (one_le_pow₀ (Real.one_le_exp ?_)))
  exact mul_nonneg H.τ_pos.le (div_nonneg (latDist_nonneg_oc _ _) (Nat.cast_nonneg _))

/-- The predicted angles are `P_h Y - Ŷ` up to second order. -/
lemma loMu (H : StepCtx M T L fam spec τ) (a : Fin M.dim) :
    UO D w1 2 fun (x : LatticeSite) ζ => pMu M T fam spec h ζ x a - lPhi fam h (uf ζ a) x := by
  obtain ⟨K, hK⟩ := C_rowB h H
  have h1 := loGrad (D := D) h H a
  have h2 := (ordGrad (D := D) h H a).mono (Nat.zero_le 1)
  have h3 : UO D w1 0 fun (x : LatticeSite) ζ => lGrad fam h (uf ζ a) x :=
    (h2.sub (h1.mono (Nat.zero_le _))).congr fun x ζ _ _ => by ring
  refine (h1.ksum_sub h2 h3 (fun (x y : LatticeSite) => y) (fun x y => fam.C_ker h x y) hK).neg.congr
    fun x ζ _ hζ => ?_
  rw [← lMu_eq fam h H.six (uf_le hζ a) x]
  unfold pMu
  ring

lemma ordPhi (H : StepCtx M T L fam spec τ) (a : Fin M.dim) :
    UO D w1 1 fun (x : LatticeSite) ζ => lPhi fam h (uf ζ a) x :=
  ((ordMu h H a).sub ((loMu h H a).mono (by norm_num))).congr fun x ζ _ _ => by ring

/-- The fine rows vanish at the predicted angles up to second order. -/
lemma loStF (H : StepCtx M T L fam spec τ) (g : Fin 8) (e : Fin 4) (a : Fin M.dim) :
    UO D w1 2 fun (x : LatticeSite) ζ =>
      pLinF M fam h (pMu M T fam spec h ζ) g e x a + pAffF M T fam h ζ g e x a := by
  have h1 := ((loMu (D := D) h H a).ksum_sub ((ordMu h H a).mono (Nat.zero_le 1))
    ((ordPhi h H a).mono (Nat.zero_le 1)) (fun (_ y : LatticeSite) => tF L g y)
    (fun x y => fam.X_ker h (e, x) y) (X_rowB fam h e)).smul StepModel.rowWeight
  refine (h1.add (loAffF (D := D) h H g e a).2).congr fun x ζ _ hζ => ?_
  rw [lAffF_eq fam h H.six (uf_le hζ a) g e x]
  unfold pLinF
  ring

/-- The observation rows vanish at the predicted angles up to second order. -/
lemma loStO (H : StepCtx M T L fam spec τ) (g : Fin 8) (a : Fin M.dim) :
    UO D w1 2 fun (Y : LatticeSite) ζ =>
      pLinO M L (pMu M T fam spec h ζ) g Y a + pAffO M T fam spec h ζ g Y a := by
  have h1 := (UO.fsum Finset.univ fun (p : Fin L × Fin L) _ => ((loMu (D := D) h H a).move1
    fun Y : LatticeSite => bSite L (tC g Y) p).smul (smoothL5BumpWeight L p)).smul (-StepModel.rowWeight)
  refine (h1.add (loAffO (D := D) h H g a).2).congr fun Y ζ _ hζ => ?_
  rw [lAffO_eq fam h H.six (uf_le hζ a) g Y, Q_sum_eq H.six]
  unfold pLinO
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

end Rows

end PCMMassGap
