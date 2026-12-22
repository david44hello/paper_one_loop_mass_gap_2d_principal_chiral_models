-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitMeas30B
public import PCMMassGap.Proofs.SectionThreeOrbitAnchor30B
public import PCMMassGap.Proofs.SectionThreeOrbitLaplaceEnd30B
public import PCMMassGap.Proofs.SectionThreeOrbitCovModel30B
import Mathlib

/-!
# Section 3, the canonical orbit: expansion of the anchored logarithm on a torus

`anchorLog_expansion`: through order `g⁴` the anchored logarithm is given by connected expectations of the coefficient
families. The range of the angles does not depend on the period. The constant of the error may depend on it, but not on the
coarse field.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Families with countably many monomials -/

namespace Fam

variable {Λ : Type} {A B : ℝ} {w : Λ → ℝ}

/-- The monomials with a coefficient. -/
def core (P : Fam Λ) : Fam Λ := ⟨{i : P.ι // P.a i ≠ 0}, fun i => P.a i, fun i => P.m i⟩

lemma core_ev (P : Fam Λ) (ζ : Λ → ℝ) : P.core.ev ζ = P.ev ζ := by
  unfold ev
  refine tsum_subtype_eq_of_support_subset (f := P.term ζ) (s := {i | P.a i ≠ 0}) fun i hi => ?_
  intro h0
  exact hi (by unfold term; rw [h0, smul_zero])

lemma core_normLe {P : Fam Λ} (h : P.NormLe A w B) : P.core.NormLe A w B := fun S => by
  classical
  have h1 := h (S.map (Function.Embedding.subtype fun i : P.ι => P.a i ≠ 0))
  have h2 := Finset.sum_map S (Function.Embedding.subtype fun i : P.ι => P.a i ≠ 0)
    fun i => pairNorm A (P.a i) * mprod w (P.m i)
  exact (le_of_eq h2.symm).trans h1

lemma core_countable {P : Fam Λ} (hA : 0 ≤ A) (hw : ∀ x, 1 ≤ w x) (h : P.NormLe A w B) :
    Countable P.core.ι := by
  have h1 := h.summable hA fun x => zero_le_one.trans (hw x)
  have h2 := h1.countable_support
  refine (h2.mono fun i hi => ?_).to_subtype
  have h3 : 0 < pairNorm A (P.a i) := by
    have := norm_le_pairNorm hA (P.a i)
    have : 0 < ‖P.a i‖ := norm_pos_iff.mpr hi
    linarith
  exact (mul_pos h3 (zero_lt_one.trans_le (one_le_mprod hw _))).ne'

/-- Size of a polynomial of bounded degree, not necessarily homogeneous. -/
lemma NormLe.norm_ev_le_deg {P : Fam Λ} {n : ℕ} (hA : 0 ≤ A) (hw : ∀ x, 1 ≤ w x) (h : P.NormLe A w B)
    (hn : ∀ i, (P.m i).length ≤ n) {ζ : Λ → ℝ} {s : ℝ} (hs : 1 ≤ s) (hζ : ∀ x, |ζ x| ≤ s * w x) :
    Summable (P.term ζ) ∧ ‖P.ev ζ‖ ≤ B * s ^ n := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hw0 : ∀ x, 0 ≤ w x := fun x => zero_le_one.trans (hw x)
  have h1 : ∀ i, ‖P.term ζ i‖ ≤ (pairNorm A (P.a i) * mprod w (P.m i)) * s ^ n := fun i => by
    unfold term
    rw [norm_smul, Real.norm_eq_abs]
    have h2 : |mprod ζ (P.m i)| ≤ s ^ n * mprod w (P.m i) := (abs_mprod_le hζ _).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (hn i)) (mprod_nonneg hw0 _))
    calc _ ≤ (s ^ n * mprod w (P.m i)) * pairNorm A (P.a i) :=
          mul_le_mul h2 (norm_le_pairNorm hA _) (norm_nonneg _) (by
            have := mprod_nonneg hw0 (P.m i); positivity)
      _ = _ := by ring
  have hsum := (h.summable hA hw0).mul_right (s ^ n)
  refine ⟨Summable.of_norm_bounded hsum h1, ?_⟩
  refine (tsum_of_norm_bounded hsum.hasSum h1).trans ?_
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (Real.tsum_le_of_sum_le
    (fun i => mul_nonneg (pairNorm_nonneg hA _) (mprod_nonneg hw0 _)) h) (by positivity)

end Fam

lemma measurable_mprod {Ω Λ : Type} [MeasurableSpace Ω] {ζ : Ω → Λ → ℝ} (hζ : ∀ x, Measurable fun ω => ζ ω x)
    (l : List Λ) : Measurable fun ω => mprod (ζ ω) l := by
  induction l with
  | nil => simp only [mprod_nil]; exact measurable_const
  | cons x l ih => simp only [mprod_cons]; exact (hζ x).mul ih

/-! ### 2. Sums over the torus -/

lemma torusL1Dist_eq_cen {n : ℕ} [NeZero n] (x y : TorusSite n) :
    torusL1Dist n x y = latDist (cen (x - y)) 0 := by
  have key : ∀ a b : ZMod n, zmodDist n a b = (a - b).valMinAbs.natAbs := fun a b => by
    rw [← zmodDist_zero_eq n (a - b)]
    unfold zmodDist
    rw [sub_zero, zero_sub, neg_sub]
  unfold torusL1Dist latDist cen
  rw [key, key]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, Prod.fst_sub, Prod.snd_sub]
  push_cast
  rw [Nat.cast_natAbs, Nat.cast_natAbs]
  push_cast; rfl

/-- The anchors seen from a site, with exponential weight. The bound does not depend on the period. -/
lemma exists_anchor_sum_bound (L : ℕ) [NeZero L] {c : ℝ} (hc : 0 < c) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (m : ℕ) [NeZero m] (p : TorusSite (m * L)),
      ∑ O : TorusSite m, Real.exp (-c * torusL1Dist (m * L) p (projTorus (m * L) (latScale L (cen O)))) ≤ G := by
  obtain ⟨G, hG, hGs⟩ := exists_lattice_exp_bound hc
  refine ⟨G, zero_le_one.trans hG, fun m _ p => ?_⟩
  classical
  let f : TorusSite m → LatticeSite := fun O => cen (p - projTorus (m * L) (latScale L (cen O)))
  have hinj : Function.Injective f := fun O O' h => by
    have h1 : p - projTorus (m * L) (latScale L (cen O)) = p - projTorus (m * L) (latScale L (cen O')) :=
      cen_injective h
    have h2 : projTorus (m * L) (latScale L (cen O)) = projTorus (m * L) (latScale L (cen O')) :=
      sub_right_injective h1
    have hL : (L : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne L
    have h3 : ∀ a b : ℤ, (((L : ℤ) * a : ℤ) : ZMod (m * L)) = (((L : ℤ) * b : ℤ) : ZMod (m * L)) →
        (a : ZMod m) = b := fun a b hab => by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hab ⊢
      obtain ⟨k, hk⟩ := hab
      refine ⟨k, ?_⟩
      have : (L : ℤ) * (b - a) = L * ((m : ℤ) * k) := by push_cast at hk; linarith
      exact mul_left_cancel₀ hL this
    rw [← projTorus_cen O, ← projTorus_cen O']
    exact Prod.ext (h3 _ _ (congrArg Prod.fst h2)) (h3 _ _ (congrArg Prod.snd h2))
  have h1 := hGs 0 (Finset.univ.image f)
  rw [Finset.sum_image fun a _ b _ h => hinj h] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun O _ => ?_)) h1
  rw [torusL1Dist_eq_cen, latDist_symm_oc]

/-! ### 3. The data of the expansion -/

section Data

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β : ℝ}

/-- Coarse field and fluctuation, unfolded. -/
def zFld {m : ℕ} (Y : TorusSite m → Fin M.dim → ℝ)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) : Leg M.dim → ℝ :=
  perF (L := L) Y fun x a => Z (x, a)

omit [NeZero L] in
lemma fldOf_eq {m : ℕ} (g : ℝ) (Y : TorusSite m → Fin M.dim → ℝ)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) :
    fldOf (L := L) g Y Z = fun x => g * zFld (L := L) Y Z x := by
  funext x; rcases x with p | p <;> rfl

/-- Size of a field and of its fluctuation. -/
noncomputable def zN {m : ℕ} [NeZero m] (R₀ : ℝ) (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) : ℝ :=
  R₀ + 1 + ∑ p, |Z p|

lemma zFld_le {m : ℕ} [NeZero m] {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {Y : TorusSite m → Fin M.dim → ℝ}
    (hY : ∀ x a, |Y x a| ≤ R₀) (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) (O : LatticeSite)
    (x : Leg M.dim) : |shFld L O (zFld (L := L) Y Z) x| ≤ zN (L := L) R₀ Z := by
  have h0 : 0 ≤ ∑ p, |Z p| := Finset.sum_nonneg fun p _ => abs_nonneg _
  unfold zN
  rcases x with p | p
  · have := hY (projTorus m (shC O p).1) p.2
    change |Y (projTorus m (shC O p).1) p.2| ≤ _
    linarith
  · have := Finset.single_le_sum (f := fun p => |Z p|) (fun p _ => abs_nonneg _)
      (Finset.mem_univ (projTorus (m * L) (shF L O p).1, p.2))
    change |Z (projTorus (m * L) (shF L O p).1, p.2)| ≤ _
    linarith

/-- Coefficients of the anchored vertex and of the total vertex. -/
noncomputable def vCo {m : ℕ} (V : Fin 4 → Fam (Leg M.dim)) (Y : TorusSite m → Fin M.dim → ℝ) (j : Fin 4)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) : ℝ := ((V j).ev (zFld (L := L) Y Z)).1

/-- Coefficients of the total vertex. -/
noncomputable def wCo {m : ℕ} [NeZero m] (V : Fin 4 → Fam (Leg M.dim)) (Y : TorusSite m → Fin M.dim → ℝ)
    (j : Fin 4) (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) : ℝ :=
  ∑ O : TorusSite m, ((V j).ev (shFld L (cen O) (zFld (L := L) Y Z))).1

lemma measurable_zFld {m : ℕ} [NeZero m] (Y : TorusSite m → Fin M.dim → ℝ) (O : LatticeSite) (x : Leg M.dim) :
    Measurable fun Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) =>
      shFld L O (zFld (L := L) Y Z) x := by
  rcases x with p | p
  · exact measurable_const
  · exact (measurable_pi_apply (projTorus (m * L) (shF L O p).1, p.2)).comp
      (PiLp.continuous_ofLp 2 _).measurable

lemma shFld_zero {d : ℕ} (ζ : Leg d → ℝ) : shFld L 0 ζ = ζ := by
  funext x
  rcases x with p | p
  · change ζ (.inl (latAdd p.1 0, p.2)) = _; simp [latAdd]
  · change ζ (.inr (latAdd p.1 (latScale L 0), p.2)) = _; rw [latScale_zero_oc]; simp [latAdd]

variable {s : DI M L σ β} {B r : ℝ} {V : Fin 4 → Fam (Leg M.dim)}

/-- Norm and degree of the four families. -/
structure VBound {d : ℕ} (L : ℕ) (A τ B : ℝ) (V : Fin 4 → Fam (Leg d)) : Prop where
  hA : 0 ≤ A
  norm : ∀ j, (V j).NormLe A (lwt L τ 0) B
  len : ∀ j i, ((V j).m i).length ≤ j + 3 ∧ ((V j).m i).length % 2 = (j + 1) % 2

omit [NeZero L] in
lemma VertexOrders.bd (h : VertexOrders M T fam spec s τ B r V) : VBound L s.A τ B V := ⟨s.hA, h.norm, h.len⟩

lemma VBound.core {A : ℝ} (hτ : 0 ≤ τ) (h : VBound L A τ B V) :
    VBound L A τ B (fun j => (V j).core) ∧ ∀ j, Countable (V j).core.ι :=
  ⟨⟨h.hA, fun j => Fam.core_normLe (h.norm j), fun j i => h.len j i.1⟩,
    fun j => Fam.core_countable h.hA (fun x => one_le_lwt L hτ 0 x) (h.norm j)⟩

/-- The orders with countably many monomials. -/
lemma VertexOrders.core (hτ : 0 ≤ τ) (h : VertexOrders M T fam spec s τ B r V) :
    VertexOrders M T fam spec s τ B r (fun j => (V j).core) ∧ ∀ j, Countable (V j).core.ι := by
  refine ⟨⟨fun j => Fam.core_normLe (h.norm j), fun j i => h.len j i.1, fun ζ g S hg hg1 hS h1 h2 h3 => ?_,
    h.size, fun ζ h1 h2 t => ?_⟩, fun j => Fam.core_countable s.hA (fun x => one_le_lwt L hτ 0 x) (h.norm j)⟩
  · simp only [Fam.core_ev]; exact h.exp ζ g S hg hg1 hS h1 h2 h3
  · simp only [Fam.core_ev]; exact h.first ζ h1 h2 t

lemma measurable_ev {A : ℝ} {m : ℕ} [NeZero m] (hτ : 0 ≤ τ) (h : VBound L A τ B V)
    (hc : ∀ j, Countable (V j).ι) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {Y : TorusSite m → Fin M.dim → ℝ}
    (hY : ∀ x a, |Y x a| ≤ R₀) (j : Fin 4) (O : LatticeSite) :
    Measurable fun Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) =>
      ((V j).ev (shFld L O (zFld (L := L) Y Z))).1 := by
  have := hc j
  have hN1 : ∀ Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim), 1 ≤ zN (L := L) R₀ Z := fun Z => by
    unfold zN; have := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => abs_nonneg (Z p); linarith
  have hw : ∀ x, 1 ≤ lwt (d := M.dim) L τ 0 x := fun x => one_le_lwt L hτ 0 x
  have hs : ∀ Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim),
      Summable fun i => ((V j).term (shFld L O (zFld (L := L) Y Z)) i).1 := fun Z =>
    ((h.norm j).norm_ev_le_deg h.hA hw (n := 6) (fun i => by have := (h.len j i).1; omega) (hN1 Z)
      fun x => (zFld_le hR₀ hY Z O x).trans (le_mul_of_one_le_right (zero_le_one.trans (hN1 Z)) (hw x))).1.map
        (AddMonoidHom.fst ℝ ℝ) continuous_fst
  have he : ∀ Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim),
      ((V j).ev (shFld L O (zFld (L := L) Y Z))).1 =
        ∑' i, ((V j).term (shFld L O (zFld (L := L) Y Z)) i).1 := fun Z =>
    (((h.norm j).norm_ev_le_deg h.hA hw (n := 6) (fun i => by have := (h.len j i).1; omega) (hN1 Z)
      fun x => (zFld_le hR₀ hY Z O x).trans
        (le_mul_of_one_le_right (zero_le_one.trans (hN1 Z)) (hw x))).1.hasSum.map
          (AddMonoidHom.fst ℝ ℝ) continuous_fst).tsum_eq.symm
  simp only [he]
  refine measurable_tsum_oc (fun i => ?_) hs
  unfold Fam.term
  simp only [Prod.smul_fst, smul_eq_mul]
  exact (measurable_mprod (measurable_zFld Y O) _).mul_const _

/-! ### 4. Domination on small angles -/

/-- Sum of the squares of the fluctuation, seen from an anchor. -/
noncomputable def zQ {m : ℕ} [NeZero m] (τ : ℝ) (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim))
    (O : TorusSite m) : ℝ :=
  ∑ p : TorusSite (m * L) × Fin M.dim,
    Z p ^ 2 * Real.exp (-(2 * τ / L) * torusL1Dist (m * L) p.1 (projTorus (m * L) (latScale L (cen O))))

lemma zQ_nonneg {m : ℕ} [NeZero m] (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) (O : TorusSite m) :
    0 ≤ zQ (L := L) τ Z O := Finset.sum_nonneg fun p _ => by positivity

/-- The field seen from an anchor, below the weight. -/
lemma zFld_weight {m : ℕ} [NeZero m] (hτ : 0 ≤ τ) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {Y : TorusSite m → Fin M.dim → ℝ}
    (hY : ∀ x a, |Y x a| ≤ R₀) (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) (O : TorusSite m)
    (x : Leg M.dim) : |shFld L (cen O) (zFld (L := L) Y Z) x| ≤
      (R₀ + Real.sqrt (zQ (L := L) τ Z O)) * lwt L τ 0 x := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hw := one_le_lwt (d := M.dim) L hτ 0 x
  have hs0 := Real.sqrt_nonneg (zQ (L := L) τ Z O)
  rcases x with p | p
  · have h1 := hY (projTorus m (shC (cen O) p).1) p.2
    change |Y (projTorus m (shC (cen O) p).1) p.2| ≤ _
    refine (h1.trans (by linarith : R₀ ≤ R₀ + Real.sqrt (zQ (L := L) τ Z O))).trans ?_
    exact le_mul_of_one_le_right (by linarith) hw
  · set P : TorusSite (m * L) × Fin M.dim := (projTorus (m * L) (shF L (cen O) p).1, p.2) with hP
    change |Z P| ≤ _
    set t := torusL1Dist (m * L) P.1 (projTorus (m * L) (latScale L (cen O))) with ht
    have h1 : Z P ^ 2 * Real.exp (-(2 * τ / L) * t) ≤ zQ (L := L) τ Z O :=
      Finset.single_le_sum (f := fun p : TorusSite (m * L) × Fin M.dim => Z p ^ 2 *
        Real.exp (-(2 * τ / L) * torusL1Dist (m * L) p.1 (projTorus (m * L) (latScale L (cen O)))))
        (fun p _ => by positivity) (Finset.mem_univ P)
    have h2 : t ≤ latDist 0 p.1 := by
      have h3 := torusL1Dist_proj_le (n := m * L) (shF L (cen O) p).1 (latScale L (cen O))
      refine h3.trans (le_of_eq ?_)
      change latDist (latAdd p.1 (latScale L (cen O))) (latScale L (cen O)) = _
      have h4 := latDist_add_oc p.1 0 (latScale L (cen O))
      rw [show latAdd 0 (latScale L (cen O)) = latScale L (cen O) by simp [latAdd]] at h4
      rw [h4, latDist_symm_oc]
    have h5 : |Z P| ≤ Real.sqrt (zQ (L := L) τ Z O) * Real.exp (τ / L * t) := by
      have h6 : |Z P| * Real.exp (-(τ / L * t)) ≤ Real.sqrt (zQ (L := L) τ Z O) := by
        refine Real.le_sqrt_of_sq_le ?_
        refine le_trans (le_of_eq ?_) h1
        rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      calc |Z P| = (|Z P| * Real.exp (-(τ / L * t))) * Real.exp (τ / L * t) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
    have h7 : Real.exp (τ / L * t) ≤ lwt L τ 0 (.inr p : Leg M.dim) := by
      change _ ≤ Real.exp (τ * (latDist 0 p.1 / L))
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left h2 (div_nonneg hτ hL.le)
      calc _ ≤ τ / L * latDist 0 p.1 := this
        _ = _ := by ring
    calc |Z P| ≤ Real.sqrt (zQ (L := L) τ Z O) * lwt L τ 0 (.inr p : Leg M.dim) :=
          h5.trans (mul_le_mul_of_nonneg_left h7 hs0)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hw)

/-- The weighted squares of all anchors add up to a multiple of the square of the fluctuation. -/
lemma exists_zQ_sum (hτ : 0 < τ) : ∃ G : ℝ, 0 ≤ G ∧ ∀ (m : ℕ) [NeZero m]
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)),
      ∑ O : TorusSite m, zQ (L := L) τ Z O ≤ G * ∑ p, Z p ^ 2 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  obtain ⟨G, hG, h⟩ := exists_anchor_sum_bound L (show 0 < 2 * τ / L by positivity)
  refine ⟨G, hG, fun m _ Z => ?_⟩
  unfold zQ
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← Finset.mul_sum, mul_comm G]
  exact mul_le_mul_of_nonneg_left (h m p.1) (sq_nonneg _)

/-- Powers of the size are dominated by a Gaussian weight. -/
lemma zN_pow_le {m : ℕ} [NeZero m] {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, ∀ Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim),
      zN (L := L) R₀ Z ^ k ≤ C * Real.exp (ε * ∑ p, Z p ^ 2) := by
  set K : ℝ := R₀ + 1 + Fintype.card (TorusSite (m * L) × Fin M.dim) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K ^ k * (k.factorial / ε ^ k * Real.exp ε), fun Z => ?_⟩
  set Q := ∑ p, Z p ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun p _ => sq_nonneg _
  have h1 : ∑ p, |Z p| ≤ Fintype.card (TorusSite (m * L) × Fin M.dim) + Q := by
    calc ∑ p, |Z p| ≤ ∑ p, (1 + Z p ^ 2) := Finset.sum_le_sum fun p _ => by
          nlinarith [sq_nonneg (|Z p| - 1), sq_abs (Z p), abs_nonneg (Z p)]
      _ = _ := by rw [Finset.sum_add_distrib]; simp [hQ]
  have h2 : zN (L := L) R₀ Z ≤ K * (1 + Q) := by
    unfold zN
    have hc : (0 : ℝ) ≤ Fintype.card (TorusSite (m * L) × Fin M.dim) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hR₀ hQ0, mul_nonneg hc hQ0]
  have h3 : 0 ≤ zN (L := L) R₀ Z := by
    unfold zN; have := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => abs_nonneg (Z p); linarith
  have h4 : (1 + Q) ^ k ≤ k.factorial / ε ^ k * Real.exp (ε * (1 + Q)) := by
    have h5 := Real.pow_div_factorial_le_exp (ε * (1 + Q)) (by positivity) k
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    rw [div_le_iff₀ hf, mul_pow] at h5
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hε k)]
    linarith
  calc _ ≤ (K * (1 + Q)) ^ k := pow_le_pow_left₀ h3 h2 k
    _ = K ^ k * (1 + Q) ^ k := mul_pow _ _ _
    _ ≤ K ^ k * (k.factorial / ε ^ k * Real.exp (ε * (1 + Q))) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by rw [mul_add, mul_one, Real.exp_add]; ring

/-- The anchored vertex of the model at the anchor `O`. -/
lemma anchorAt_aFun (hT : IsLieFrame M T) (hL : 6 ≤ L) (h : ℕ) (l : CanonLists M σ) (m : ℕ) [NeZero m]
    {g : ℝ} (hg : 0 < g) (Y : TorusSite m → Fin M.dim → ℝ)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) (O : TorusSite m) :
    anchorAt m (fullModel T fam spec h l) (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z O =
      aFun M T fam spec h l g (shFld L (cen O) (zFld (L := L) Y Z)) := by
  have h1 := anchorAt_eq (fam := fam) (spec := spec) (T := T) h l m hT hL hg Y Z (cen O)
  rw [projTorus_cen] at h1
  rw [h1, fldOf_eq, inv_inv]
  unfold aFun
  have h2 : shFld L (cen O) (fun x => g * zFld (L := L) Y Z x) =
      fun x => g * shFld L (cen O) (zFld (L := L) Y Z) x := by
    funext x; rcases x with p | p <;> rfl
  rw [h2]

/-! ### 5. The expansion -/

lemma law_full (h : ℕ) (l : CanonLists M σ) (m : ℕ) [NeZero m] :
    (fullModel T fam spec h l).law m = ProbabilityTheory.multivariateGaussian 0
      (Matrix.of fun p p' : TorusSite (m * L) × Fin M.dim =>
        if p.2 = p'.2 then torusC fam h m p.1 p'.1 else 0) := by
  unfold StepModel.law fullModel
  simp only [NeZero.ne m, dite_false]

lemma measurable_zN {m : ℕ} [NeZero m] (R₀ : ℝ) :
    Measurable (zN (L := L) (M := M) (m := m) R₀) := by
  unfold zN
  refine measurable_const.add (Finset.measurable_sum _ fun p _ => ?_)
  exact ((measurable_pi_apply p).comp (PiLp.continuous_ofLp 2 _).measurable).abs

lemma one_le_zN {m : ℕ} [NeZero m] {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) : 1 ≤ zN (L := L) R₀ Z := by
  unfold zN; have := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => abs_nonneg (Z p); linarith

lemma cen_zero {m : ℕ} : cen (0 : TorusSite m) = 0 := by
  unfold cen; simp

lemma bdd_shFld {m : ℕ} [NeZero m] {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {Y : TorusSite m → Fin M.dim → ℝ}
    (hY : ∀ x a, |Y x a| ≤ R₀) (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) (O : LatticeSite) :
    ∃ R : ℝ, ∀ x, |shFld L O (zFld (L := L) Y Z) x| ≤ R := ⟨_, fun x => zFld_le hR₀ hY Z O x⟩

lemma small_shFld {m : ℕ} [NeZero m] {R₀ r₁ g : ℝ} (hg : 0 < g) (hgR : g * R₀ ≤ r₁)
    {Y : TorusSite m → Fin M.dim → ℝ} (hY : ∀ x a, |Y x a| ≤ R₀)
    {Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)} (hZ : ∀ p, |g * Z p| ≤ r₁) (O : LatticeSite)
    (x : Leg M.dim) : |g * shFld L O (zFld (L := L) Y Z) x| ≤ r₁ := by
  rcases x with p | p
  · change |g * Y (projTorus m (shC O p).1) p.2| ≤ _
    rw [abs_mul, abs_of_pos hg]
    exact (mul_le_mul_of_nonneg_left (hY _ _) hg.le).trans hgR
  · exact hZ (projTorus (m * L) (shF L O p).1, p.2)

/-- Expansion of the anchored vertex at one anchor. -/
lemma VertexOrders.anchor_exp (h : VertexOrders M T fam spec s τ B r V) (hτ : 0 ≤ τ) {m : ℕ} [NeZero m]
    {R₀ g : ℝ} (hR₀ : 0 ≤ R₀) (hg : 0 < g) (hg1 : g ≤ 1) {Y : TorusSite m → Fin M.dim → ℝ}
    (hY : ∀ x a, |Y x a| ≤ R₀) (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) (O : LatticeSite)
    (hsm : ∀ x, |g * shFld L O (zFld (L := L) Y Z) x| ≤ r) :
    |aFun M T fam spec s.h s.l g (shFld L O (zFld (L := L) Y Z)) -
      ∑ j : Fin 4, g ^ ((j : ℕ) + 1) * ((V j).ev (shFld L O (zFld (L := L) Y Z))).1| ≤
        B * (g ^ 5 * zN (L := L) R₀ Z ^ 7) := by
  have hN := one_le_zN (L := L) hR₀ Z
  have h1 := h.exp _ g _ hg hg1 hN hsm (fun x => (zFld_le hR₀ hY Z O x).trans
    (le_mul_of_one_le_right (zero_le_one.trans hN) (one_le_lwt L hτ 0 x))) (bdd_shFld hR₀ hY Z O)
  refine le_trans ?_ h1
  refine le_trans (le_of_eq ?_) (norm_fst_le _)
  rw [Real.norm_eq_abs, Prod.fst_sub, Prod.fst_sum]
  rfl

lemma VBound.coef_le {A : ℝ} (h : VBound L A τ B V) (hB : 0 ≤ B) (hτ : 0 ≤ τ) {m : ℕ}
    [NeZero m] {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {Y : TorusSite m → Fin M.dim → ℝ} (hY : ∀ x a, |Y x a| ≤ R₀)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) (O : LatticeSite) (j : Fin 4) :
    |((V j).ev (shFld L O (zFld (L := L) Y Z))).1| ≤ B * zN (L := L) R₀ Z ^ 7 := by
  have hN := one_le_zN (L := L) hR₀ Z
  have h1 := ((h.norm j).norm_ev_le_deg h.hA (fun x => one_le_lwt L hτ 0 x) (n := 7)
    (fun i => by have := (h.len j i).1; omega) hN (fun x => (zFld_le hR₀ hY Z O x).trans
      (le_mul_of_one_le_right (zero_le_one.trans hN) (one_le_lwt L hτ 0 x)))).2
  exact (norm_fst_le _).trans h1

open StepModel in
/-- **Expansion of the anchored logarithm through order four.** -/
theorem anchorLog_expansion (H : StepCtx M T L fam spec τ) (hσ : 0 ≤ σ)
    (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (hproj : Measurable fun cfg : (Fin L × Fin L) → M.G => spec.proj (blockMatrixMean M spec cfg))
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hB : 0 ≤ B) (hr : 0 < r) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (s : DI M L σ β) (V : Fin 4 → Fam (Leg M.dim)), VertexOrders M T fam spec s τ B r V →
      ∀ r₁, 0 < r₁ → r₁ ≤ r₀ → ∀ (m : ℕ) [NeZero m], ∃ C' g₁ : ℝ, 0 ≤ C' ∧ 0 < g₁ ∧
        ∀ Y : TorusSite m → Fin M.dim → ℝ, (∀ x a, |Y x a| ≤ R₀) → ∀ g, 0 < g → g ≤ g₁ →
          |(fullModel T fam spec s.h s.l).anchorLog m r₁ g Y - ∑ k ∈ Finset.Icc 1 4,
            g ^ k * expCoef ((fullModel T fam spec s.h s.l).law m) (vCo (L := L) V Y) (wCo (L := L) V Y) k| ≤
              C' * g ^ 5 := by
  have hτ := H.τ_pos
  set c := holePrecLowerConst L with hc
  have hc0 : 0 < c := holePrecLowerConst_pos H.six
  obtain ⟨G, hG, hGs⟩ := exists_zQ_sum (M := M) (L := L) hτ
  refine ⟨min r (min 1 (c / (16 * (B * G + 1)))), lt_min hr (lt_min one_pos (by positivity)),
    fun s V₀ hV₀ r₁ hr₁ hr₁0 m _ => ?_⟩
  obtain ⟨hV, hcount⟩ := hV₀.core hτ.le
  set V : Fin 4 → Fam (Leg M.dim) := fun j => (V₀ j).core with hVdef
  have hvco : ∀ Y, vCo (L := L) (m := m) V₀ Y = vCo (L := L) V Y := fun Y => by
    funext j Z; unfold vCo; rw [hVdef]; simp only [Fam.core_ev]
  have hwco : ∀ Y, wCo (L := L) (m := m) V₀ Y = wCo (L := L) V Y := fun Y => by
    funext j Z; unfold wCo; rw [hVdef]; simp only [Fam.core_ev]
  have hr₁r : r₁ ≤ r := hr₁0.trans (min_le_left _ _)
  have hr₁1 : r₁ ≤ 1 := hr₁0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₁c : 2 * B * r₁ * G ≤ c / 8 := by
    have h1 : r₁ ≤ c / (16 * (B * G + 1)) := hr₁0.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg hB hG]
  set 𝒮 := fullModel T fam spec s.h s.l with h𝒮
  set μ := 𝒮.law m with hμ
  have hμ' : μ = _ := law_full (T := T) (fam := fam) (spec := spec) s.h s.l m
  have hprec := isPrec_colorCov H.six fam hhist s.h m M.dim
  have : IsProbabilityMeasure μ := by rw [hμ']; infer_instance
  set n : ℝ := ((Fintype.card (TorusSite m) : ℕ) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set C : ℝ := (n + 1) * (2 * B + 2 * B * R₀ ^ 2) with hC
  have hC0 : 0 ≤ C := by positivity
  have hBC : B ≤ C := by
    rw [hC]
    nlinarith [mul_nonneg hB (sq_nonneg R₀), mul_nonneg hn0 hB, mul_nonneg hn0 (mul_nonneg hB (sq_nonneg R₀))]
  have hnBC : n * B ≤ C := by
    rw [hC]
    nlinarith [mul_nonneg hB (sq_nonneg R₀), mul_nonneg hn0 hB, mul_nonneg hn0 (mul_nonneg hB (sq_nonneg R₀))]
  set g₀ : ℝ := min 1 (r₁ / R₀) with hg₀
  have hg₀0 : 0 < g₀ := lt_min one_pos (div_pos hr₁ hR₀)
  let N : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) → ℝ := zN (L := L) R₀
  let q : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) → ℝ := fun Z => c / 8 * ∑ p, Z p ^ 2
  let sm : ℝ → Set (EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) := fun g => {Z | ∀ p, |g * Z p| ≤ r₁}
  let v : (TorusSite m → Fin M.dim → ℝ) → ℝ → EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) → ℝ :=
    fun Y g Z => 𝒮.anchorVertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z
  let w : (TorusSite m → Fin M.dim → ℝ) → ℝ → EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) → ℝ :=
    fun Y g Z => 𝒮.totalVertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z
  have hN1 : ∀ Z, 1 ≤ N Z := fun Z => one_le_zN hR₀.le Z
  have hN0 : ∀ Z, 0 ≤ N Z := fun Z => zero_le_one.trans (hN1 Z)
  have hcoord : ∀ p, Measurable fun Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) => Z p := fun p =>
    (measurable_pi_apply p).comp (PiLp.continuous_ofLp 2 _).measurable
  have hqm : Measurable q := (Finset.measurable_sum _ fun p _ => (hcoord p).pow_const 2).const_mul _
  -- values at the anchors
  have hat : ∀ Y g Z O, 0 < g → anchorAt m 𝒮 (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z O =
      aFun M T fam spec s.h s.l g (shFld L (cen O) (zFld (L := L) Y Z)) := fun Y g Z O hg =>
    anchorAt_aFun H.frame H.six s.h s.l m hg Y Z O
  have hgR : ∀ g, g ≤ g₀ → g * R₀ ≤ r₁ := fun g hg => by
    have := hg.trans (min_le_right _ _)
    rwa [le_div_iff₀ hR₀] at this
  have hdata : ∀ Y : TorusSite m → Fin M.dim → ℝ, (∀ x a, |Y x a| ≤ R₀) →
      LaplaceData μ N q 7 C g₀ (1 / r₁) sm (v Y) (w Y) (vCo (L := L) V Y) (wCo (L := L) V Y) := fun Y hY => {
    N_one := hN1
    q_nonneg := fun Z => mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => sq_nonneg _)
    int := fun k => by
      obtain ⟨C₁, hC₁⟩ := zN_pow_le (M := M) (L := L) (m := m) hR₀.le (show 0 < c / 8 by positivity) k
      have h1 := hprec.integrable_exp_sq (a := c / 4) (by linarith)
      rw [← hμ'] at h1
      refine (h1.const_mul C₁).mono' (((measurable_zN R₀).pow_const k).mul
        (Real.measurable_exp.comp hqm)).aestronglyMeasurable (Filter.Eventually.of_forall fun Z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (hN0 Z) k) (Real.exp_pos _).le)]
      calc _ ≤ (C₁ * Real.exp (c / 8 * ∑ p, Z p ^ 2)) * Real.exp (q Z) :=
            mul_le_mul_of_nonneg_right (hC₁ Z) (Real.exp_pos _).le
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [q]; ring
    N_meas := (measurable_zN R₀).aestronglyMeasurable
    C_nonneg := hC0
    g₀_pos := hg₀0
    g₀_le := min_le_left _ _
    R_nonneg := by positivity
    sm_meas := fun g => by
      have : sm g = ⋂ p, {Z | |g * Z p| ≤ r₁} := by ext Z; simp [sm]
      rw [this]
      exact MeasurableSet.iInter fun p => measurableSet_le ((hcoord p).const_mul g).abs measurable_const
    sm_far := fun g hg hgg Z hZ => by
      simp only [sm, Set.mem_setOf_eq, not_forall, not_le] at hZ
      obtain ⟨p, hp⟩ := hZ
      rw [abs_mul, abs_of_pos hg] at hp
      have h1 : |Z p| ≤ N Z := by
        have := Finset.single_le_sum (f := fun p => |Z p|) (fun p _ => abs_nonneg _) (Finset.mem_univ p)
        change _ ≤ R₀ + 1 + _
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hg.le
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hr₁]
      linarith
    v_meas := fun g hg hgg =>
      (measurable_anchorAt s.h s.l m H.frame hσ hproj _ _ 0).aestronglyMeasurable
    w_meas := fun g hg hgg => (Finset.measurable_sum _ fun i _ =>
      measurable_vertex s.h s.l m H.frame hσ hproj _ _ i).aestronglyMeasurable
    vc_meas := fun j => by
      have h1 := measurable_ev hτ.le hV.bd hcount hR₀.le hY j 0
      simp only [shFld_zero] at h1
      exact h1.aestronglyMeasurable
    wc_meas := fun j => (Finset.measurable_sum _ fun O _ =>
      measurable_ev hτ.le hV.bd hcount hR₀.le hY j (cen O)).aestronglyMeasurable
    vc_le := fun j Z => by
      have h1 := hV.bd.coef_le hB hτ.le hR₀.le hY Z 0 j
      rw [shFld_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hBC (pow_nonneg (hN0 Z) 7))
    wc_le := fun j Z => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _O : TorusSite m, B * N Z ^ 7 := Finset.sum_le_sum fun O _ =>
            hV.bd.coef_le hB hτ.le hR₀.le hY Z (cen O) j
        _ = n * B * N Z ^ 7 := by simp [hn]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hnBC (pow_nonneg (hN0 Z) 7)
    v_exp := fun g hg hgg Z hZ => by
      have h1 := hV.anchor_exp hτ.le hR₀.le hg (hgg.trans (min_le_left _ _)) hY Z 0 fun x =>
        (small_shFld hg (hgR g hgg) hY hZ 0 x).trans hr₁r
      have h2 : v Y g Z = aFun M T fam spec s.h s.l g (shFld L 0 (zFld (L := L) Y Z)) := by
        have := hat Y g Z 0 hg
        rw [cen_zero] at this
        exact this
      rw [h2]
      rw [shFld_zero] at h1 ⊢
      exact h1.trans (mul_le_mul_of_nonneg_right hBC (by have := hN0 Z; positivity))
    w_exp := fun g hg hgg Z hZ => by
      have h2 : w Y g Z = ∑ O : TorusSite m,
          aFun M T fam spec s.h s.l g (shFld L (cen O) (zFld (L := L) Y Z)) := by
        change 𝒮.totalVertex m _ _ Z = _
        rw [totalVertex_eq]
        exact Finset.sum_congr rfl fun O _ => hat Y g Z O hg
      have h3 : ∑ j : Fin 4, g ^ ((j : ℕ) + 1) * wCo (L := L) V Y j Z = ∑ O : TorusSite m, ∑ j : Fin 4,
          g ^ ((j : ℕ) + 1) * ((V j).ev (shFld L (cen O) (zFld (L := L) Y Z))).1 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by unfold wCo; rw [Finset.mul_sum]
      rw [h2, h3, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _O : TorusSite m, B * (g ^ 5 * N Z ^ 7) := Finset.sum_le_sum fun O _ =>
            hV.anchor_exp hτ.le hR₀.le hg (hgg.trans (min_le_left _ _)) hY Z (cen O) fun x =>
              (small_shFld hg (hgR g hgg) hY hZ (cen O) x).trans hr₁r
        _ = n * B * (g ^ 5 * N Z ^ 7) := by simp [hn]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hnBC (by have := hN0 Z; positivity)
    w_le := fun g hg hgg Z hZ => by
      have h2 : w Y g Z = ∑ O : TorusSite m,
          aFun M T fam spec s.h s.l g (shFld L (cen O) (zFld (L := L) Y Z)) := by
        change 𝒮.totalVertex m _ _ Z = _
        rw [totalVertex_eq]
        exact Finset.sum_congr rfl fun O _ => hat Y g Z O hg
      rw [h2]
      have h3 : ∀ O : TorusSite m, |aFun M T fam spec s.h s.l g (shFld L (cen O) (zFld (L := L) Y Z))| ≤
          2 * B * r₁ * zQ (L := L) τ Z O + (2 * B * R₀ ^ 2 + B) := fun O => by
        set S := R₀ + Real.sqrt (zQ (L := L) τ Z O) with hS
        have hS0 : 0 ≤ S := add_nonneg hR₀.le (Real.sqrt_nonneg _)
        set t := min r₁ (g * S) with ht
        have ht0 : 0 ≤ t := le_min hr₁.le (mul_nonneg hg.le hS0)
        have hsm := small_shFld hg (hgR g hgg) hY hZ (cen O)
        have h4 := hV.size _ g t hg (hgg.trans (min_le_left _ _)) ht0 ((min_le_left _ _).trans hr₁1)
          (fun x => (hsm x).trans hr₁r) (fun x => by
            have hw1 := one_le_lwt (d := M.dim) L hτ.le 0 x
            rw [ht, min_mul_of_nonneg _ _ (zero_le_one.trans hw1)]
            refine le_min ((hsm x).trans (le_mul_of_one_le_right hr₁.le hw1)) ?_
            rw [abs_mul, abs_of_pos hg, mul_assoc]
            exact mul_le_mul_of_nonneg_left (zFld_weight hτ.le hR₀.le hY Z O x) hg.le)
          (bdd_shFld hR₀.le hY Z (cen O))
        have h5 : |aFun M T fam spec s.h s.l g (shFld L (cen O) (zFld (L := L) Y Z))| ≤
            B * ((g ^ 2)⁻¹ * t ^ 3) + B * t := (norm_fst_le (vFun M T fam spec s g _)).trans h4
        have h6 : (g ^ 2)⁻¹ * t ^ 3 ≤ r₁ * S ^ 2 := by
          have h7 : t ^ 3 ≤ r₁ * (g * S) ^ 2 := by
            calc t ^ 3 = t * t ^ 2 := by ring
              _ ≤ r₁ * (g * S) ^ 2 := mul_le_mul (min_le_left _ _)
                  (pow_le_pow_left₀ ht0 (min_le_right _ _) 2) (by positivity) hr₁.le
          rw [inv_mul_le_iff₀ (by positivity)]
          calc _ ≤ _ := h7
            _ = _ := by ring
        have h8 : S ^ 2 ≤ 2 * R₀ ^ 2 + 2 * zQ (L := L) τ Z O := by
          have h9 := Real.sq_sqrt (zQ_nonneg (L := L) (τ := τ) Z O)
          rw [hS]
          nlinarith [sq_nonneg (R₀ - Real.sqrt (zQ (L := L) τ Z O))]
        have h10 : B * ((g ^ 2)⁻¹ * t ^ 3) ≤ B * (r₁ * (2 * R₀ ^ 2 + 2 * zQ (L := L) τ Z O)) :=
          mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left h8 hr₁.le)) hB
        have h11 : B * t ≤ B := mul_le_of_le_one_right hB ((min_le_left _ _).trans hr₁1)
        have h12 : B * (r₁ * (2 * R₀ ^ 2)) ≤ 2 * B * R₀ ^ 2 := by
          have : B * R₀ ^ 2 * r₁ ≤ B * R₀ ^ 2 := mul_le_of_le_one_right (by positivity) hr₁1
          linarith
        calc _ ≤ _ := h5
          _ ≤ B * (r₁ * (2 * R₀ ^ 2 + 2 * zQ (L := L) τ Z O)) + B := add_le_add h10 h11
          _ = B * (r₁ * (2 * R₀ ^ 2)) + 2 * B * r₁ * zQ (L := L) τ Z O + B := by ring
          _ ≤ _ := by linarith
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun O _ => h3 O).trans ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      have h13 : 2 * B * r₁ * ∑ O : TorusSite m, zQ (L := L) τ Z O ≤ q Z := by
        calc _ ≤ 2 * B * r₁ * (G * ∑ p, Z p ^ 2) := mul_le_mul_of_nonneg_left (hGs m Z) (by positivity)
          _ = (2 * B * r₁ * G) * ∑ p, Z p ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hr₁c (Finset.sum_nonneg fun p _ => sq_nonneg _)
      have h14 : n * (2 * B * R₀ ^ 2 + B) ≤ C := by
        rw [hC]
        nlinarith [mul_nonneg hB (sq_nonneg R₀), mul_nonneg hn0 hB, mul_nonneg hn0 (mul_nonneg hB (sq_nonneg R₀))]
      exact add_le_add h13 h14 }
  obtain ⟨C', g₁, hC', hg₁, hg₁0, hexp⟩ := (hdata (fun _ _ => 0) fun _ _ => by simpa using hR₀.le).laplace_expansion
  refine ⟨C', g₁, hC', hg₁, fun Y hY g hg hgg => ?_⟩
  have h1 := hexp (hdata Y hY) g hg hgg
  rw [hvco, hwco]
  exact h1

end Data

end PCMMassGap
